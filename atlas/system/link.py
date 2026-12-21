"""Link the static plans returned by the projected member functions."""
import json, re, sys, shutil, os, subprocess, ipaddress
from pathlib import Path
out=Path('out')
target=Path(sys.argv[1]).resolve()
target.mkdir(parents=True,exist_ok=True)
def read(i):
    s=(out/f'plan{i}').read_text().strip()
    if not re.fullmatch(r'[a-z0-9 ()]+',s): raise ValueError(s)
    return json.loads(re.sub('[a-z]+',lambda m:json.dumps(m[0]),s.replace('(', '[').replace(')',']').replace(' ',',')))
_,peers,quorum,repl,store,codec,send,deploy=read(1)
mode,base,tick,delay,jitter,*hosts=deploy
members=sorted([1]+peers)
n=len(members)
assert members==list(range(1,n+1)) and n in (3,5,7) and quorum==n//2
assert mode in ('local','hosts') and 1024<=base<=65510 and 10<=tick and delay>=3*tick and jitter>0
assert all(read(i)==[i,[j for j in members if j!=i],quorum,repl,store,codec,send,deploy] for i in members)
if mode=='hosts':
    if len(hosts)!=1 or len(hosts[0])!=n:
        raise ValueError("provide one IPv4 address per member")
    ips=[str(ipaddress.IPv4Address(bytes(octets))) for octets in hosts[0]]
    if len(set(ips))!=n:
        raise ValueError("duplicate host")
else:
    if hosts: raise ValueError("local profile does not accept hosts")
    ips=['127.0.0.1']*n

def write(file,s):
    p=target/file
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_text(s)
    if s.startswith('#!'): p.chmod(0o755)
(target/'out').mkdir(exist_ok=True)
for i in members:
    for ext in ('shen','kl','trace','cert','ir'):
        shutil.copy(out/f'member{i}.{ext}',target/'out')
    shutil.copy(out/f'plan{i}', target/'out')
write('out/step.shen','(define port.step\n'+''.join(f' {i} Frame -> (sys.member{i} Frame)\n' for i in members)+')\n')
files=['effects.shen']+[f'out/member{i}.shen' for i in members]+['out/step.shen','port.shen']
write('node.shenmod','(shen.module (version 1) (name atlas) (main port.main) (sources tc- '+' '.join(map(json.dumps,files))+'))\n')
for p in ['base/effects.shen','system/port.shen','system/atlas_effects.erl','system/atlas_log.erl','system/nova_member.erl','base/raft/nova_sup.erl','system/storage.hrl','system/transport.hrl']:
    shutil.copy(p,target)
def macro(k,v): return f'-define({k}, {v}).\n'
hr=''.join(macro(k,v) for k,v in {'SIZE':n,'TICK':tick,'DELAY':delay,'JITTER':jitter,'PROFILE':f'{{{n},{store}}}','DEFAULT_IPS':json.dumps(','.join(ips))}.items())
hr+=''.join(macro(k.upper(),'true') for k in (repl,store,codec,send))
hr+=''.join(f'peers({i}) -> {read(i)[1]}'+(';' if i<n else '.')+'\n' for i in members)
write('profile.hrl',hr)
plan=dict(members=members,majority=quorum+1,replication=repl,storage=store,wire=codec,handler=send,deployment=deploy)
write('plan.json',json.dumps(plan,indent=2)+'\n')
kv=Path('base/raft/kv').read_text().replace('MEMBERS = (1,2,3)',f'MEMBERS = {tuple(members)}').replace('default=18400',f'default={base}').replace('member ID 1, 2 or 3','valid member ID')
write('raft/kv',kv)
write('raft/node',Path('base/raft/node').read_text())
for i in members:
    write(f'launch-{i}',f'''#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec ./raft/node {i} {base} "${{DATA_ROOT:-raft-data}}/{i}"
''')
    write(f'service-{i}.service',f'''[Unit]
Description=Atlas Raft {i}
After=network-online.target
[Service]
WorkingDirectory=/opt/atlas
DynamicUser=yes
StateDirectory=atlas-{i}
Environment=DATA_ROOT=/var/lib/atlas-{i}
ExecStart=/opt/atlas/launch-{i}
Restart=on-failure
[Install]
WantedBy=multi-user.target
''')
jit=Path(os.environ.get('JIT_ROOT','.tools/shen-jit')).resolve()/'build/shen-jit'
subprocess.run([jit,'build','node.shenmod','--closed','-o','out/reducer'],cwd=target,check=True)
subprocess.run(['erlc','-Werror','-o','out','atlas_effects.erl','atlas_log.erl','nova_member.erl','nova_sup.erl'],cwd=target,check=True)
print(plan)
