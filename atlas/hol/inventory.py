"""Join reloaded HOL statements to the release inventory. No proof authority."""
import csv, collections, io
from deep import Path, one, parse, require, readstage
from proof.check import validate

def inventory():
    online=Path('out/online.core')
    yield 'generator',Path('out/generator'),online
    yield 'compiler',Path('out/system-compiler'),online
    for f in sorted(Path('build').glob('*/out/member*.cert')):
        yield f.parents[1].name+'_'+f.stem[6:], f.with_suffix(''), Path('out/system.core')
    for name,prefix in [('identity','id'),('closure','clo'),('recursive','loop'),('factory','fixed')]:
        shared=name=='factory'
        src=Path('proof/shared/shared.src') if shared else Path('out/'+name+'.core')
        f=Path('proof/shared/shared') if shared else Path('out/'+name)
        c=Path('proof/shared/sharedCompiler') if shared else Path('out/'+name+'-compiler')
        validate(one(online),one(src),c,'fixed.c' if shared else prefix+'.compiler')
        validate(one(src),7,f,'fixed.dst' if shared else prefix+'.run')
        yield name+'F2',c,online
        yield name,f,src

def records():
    proofs={}
    for group in ['higher','named']:
        lines=Path('hol/build/'+group+'-audit.log').read_text().splitlines()
        require(group.upper()+' AUDIT PASS' in lines,'incomplete audit')
        for line in lines:
            if line.startswith('ROW '):
                _,label,src,kind=line.split()
                require(label not in proofs,'duplicate theorem')
                proofs[label]=(int(src),kind)
    seen=set()
    for name,stem,path in inventory():
        cert=stem.with_suffix('.cert')
        seen.add(cert)
        _,entry,rows=one(cert)
        readstage(stem)
        src=[f for f,_,_ in one(path)]
        defs=parse(stem.with_suffix('.kl').read_text())
        for j,((fn,(source,ps),links),(op,dst,params,_)) in enumerate(zip(rows,defs,strict=True)):
            label=f'{name}_row_{j}'
            i,kind=proofs.pop(label)
            require(op=='defun' and dst==fn and src[i]==source,'wrong source or destination '+label)
            higher=kind=='heap'
            theory='HigherReplay' if higher else 'NamedRows'
            yield [theory+'.'+label,kind,str(cert),j,fn,source,len(params),len(links)]
    require(not proofs,'unclaimed HOL rows')
    for n in range(1,4):
        for ext in ['cert','ir','kl','shen']:
            f=Path(f'out/member{n}.{ext}')
            require(f.read_bytes()==(Path('build/fast')/f).read_bytes(),'duplicate release differs')
        seen.add(Path(f'out/member{n}.cert'))
    # Historical, deliberately rejected split lambda is tested by proof/negative.py.
    actual={p for root in ('out','build','proof') for p in Path(root).rglob('*.cert')}
    require(actual==seen|{Path('proof/split/split.cert')},'unexpected certificate '+str(actual^seen))

if __name__=='__main__':
    rows=list(records())
    out=io.StringIO()
    w=csv.writer(out,delimiter='\t',lineterminator='\n')
    w.writerow(['theorem','scope','artifact','index','residual','source','arity','edges'])
    w.writerows(rows)
    Path('results/rows.tsv').write_text(out.getvalue())
    print('AUDITED',len(rows),'rows in',len(set(r[2] for r in rows)),'artifacts',dict(collections.Counter(r[1] for r in rows)))
