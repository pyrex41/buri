"""Capture the pinned RV64 ELF primitive records. No semantic proof judgments."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_text())


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def source(repo, path):
    return subprocess.check_output(['git','-C',str(repo),'cat-file','blob',
                                    LOCK['commit']+':src/runtime/'+path],timeout=20)


def source_rows(ops, prims):
    header = re.sub(r'/\*.*?\*/','',ops.decode(),flags=re.S)
    block = header.split('enum Prim {',1)[1].split('};',1)[0]
    ids = [item.strip() for item in block.split(',')]
    require(ids.pop()=='P_COUNT' and len(ids)==len(set(ids)), 'unexpected enum')
    require(re.search(r'typedef\s+struct\s*\{\s*const char \*name;\s*unsigned arity;\s*\}\s*Primitive;',header),
            'Primitive layout changed')
    body = prims.decode().split('const Primitive primitive_table[] = {',1)[1].split('};',1)[0]
    rows = {}
    for line in body.strip().splitlines():
        m=re.fullmatch(r'\s*\[([A-Z_0-9]+)\] = \{"([^"\\]+)", ([0-9]+)\},',line)
        require(m and m[1] not in rows,'unexpected or duplicate initializer '+line)
        rows[m[1]]=(m[2],int(m[3]))
    require(set(ids)==set(rows) and len(set(n for n,a in rows.values()))==len(rows),'ambiguous primitive table')
    return [(key,*rows[key]) for key in ids]


def historical(raw):
    body=raw.decode().split('Definition prim_table :',1)[1].split(':=',1)[1].split('].',1)[0]
    found=[]
    for part in body.strip().removeprefix('[').split(';'):
        match=re.fullmatch(r'\("([^"]+)",(P\w+),(\d+)\)',part.strip())
        require(match,'unparsed historical row '+part)
        found.append((match[1],match[2],int(match[3])))
    require(len({n for n,_,_ in found})==len(found),'duplicate historical name')
    return found


def table(raw,rows):
    def unpack(fmt,off):
        return struct.unpack_from('<'+fmt,raw,off)
    require(raw[:7]==b'\x7fELF\x02\x01\x01' and unpack('HH',16)==(2,243),'expected RV64 executable')
    ph,sh=unpack('QQ',32)
    ps,pn,ss,sn=unpack('HHHH',54)
    require(ps==56 and ss==64 and 0<pn<256 and 0<sn<4096,'unexpected header sizes')
    loads=[]
    for i in range(pn):
        tag,flags,off,va,_,size,mem,_=unpack('IIQQQQQQ',ph+ps*i)
        if tag==1:
            require(size<=mem and off+size<=len(raw),'invalid load segment')
            loads.append((va,off,size))
    def offset(addr,size):
        matches=[off+addr-va for va,off,n in loads if va<=addr and addr+size<=va+n]
        require(len(matches)==1,'ambiguous or unmapped address')
        return matches[0]
    sections=[unpack('IIQQQQIIQQ',sh+ss*i) for i in range(sn)]
    symbols=[]
    for sec in sections:
        if sec[1]!=2:
            continue
        strings=sections[sec[6]]
        require(strings[1]==3 and sec[9]==24 and sec[5]%24==0 and sec[4]+sec[5]<=len(raw),'invalid symbol table')
        for pos in range(sec[4],sec[4]+sec[5],24):
            name,info,_,index,addr,size=unpack('IBBHQQ',pos)
            if raw.startswith(b'primitive_table\0',strings[4]+name):
                require(info==17 and 0<index<sn and name+16<=strings[5],'invalid table symbol')
                symbols.append((addr,size))
    require(len(symbols)==1,'missing or duplicate table symbol')
    addr,size=symbols[0]
    require(size==16*len(rows),'unexpected table size')
    base=offset(addr,size)
    records=[]
    for slot,(key,name,arity) in enumerate(rows):
        pos=base+16*slot
        ptr,number=unpack('QI',pos)
        expected=name.encode('ascii')+b'\0'
        start=offset(ptr,len(expected))
        require(number==arity and raw[start:start+len(expected)]==expected,'ELF mismatch at '+key)
        records.append(dict(slot=slot,id=key,name=name,arity=arity,offset=pos,name_offset=start))
    return dict(address=addr,offset=base,size=size,sha256=digest(raw[base:base+size])),records


def capture(repo,elf):
    raw=elf.read_bytes()
    require(digest(raw)==LOCK['binary_sha256'],'wrong executable')
    ops,prims=source(repo,'ops.h'),source(repo,'prims.c')
    hist=(ROOT/'rocq/JitBytecode.v').read_bytes()
    layout,records=table(raw,source_rows(ops,prims))
    old={n:(i,p,a) for i,(n,p,a) in enumerate(historical(hist))}
    for record in records:
        prev=old.pop(record['name'],None)
        record['historical']=prev
        record['comparison']=('added' if prev is None else 'arity_changed' if prev[2]!=record['arity']
                              else 'moved' if prev[0]!=record['slot'] else 'same_slot')
    return dict(kind='static_ELF_observation',proof='UNKNOWN',revision=LOCK['commit'],
                executable=digest(raw),ops=digest(ops),prims=digest(prims),historical_source=digest(hist),
                layout=layout,records=records,removed=old)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo',type=Path)
    p.add_argument('elf',type=Path)
    p.add_argument('--check', action='store_true')
    args=p.parse_args()
    result=capture(args.repo,args.elf)
    encoded=json.dumps(result,indent=2)+'\n'
    if not args.check:
        print(encoded,end='')
    else:
        require(encoded==(ROOT/'migration/rv64-primitives.json').read_text(),'capture drift')
        rows=[(r['id'],r['name'],r['arity']) for r in result['records']]
        raw=bytearray(args.elf.read_bytes())
        layout=result['layout']
        start=layout['offset']
        table_hex=raw[start:start+layout['size']].hex()+'\n'
        require(table_hex==(ROOT/'migration/rv64-primitive-table.hex').read_text(),
                'primitive table byte drift')
        first=result['records'][0]
        for index in (0,first['offset'],first['offset']+8,first['name_offset']):
            raw[index]^=1
            try:
                table(raw,rows)
            except ValueError:
                pass
            else:
                raise ValueError('accepted mutation at '+str(index))
            finally:
                raw[index]^=1
        print(len(rows),'static ELF records matched, four mutations rejected. Proof UNKNOWN.')
