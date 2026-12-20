#!/usr/bin/env python3
"""From a clean extraction run: python3 replay.py [--archives /path/to/archives]."""
import datetime, hashlib, os, pathlib, shlex, subprocess, sys, tomllib
from pathlib import Path

root=Path(__file__).resolve().parent
os.chdir(root)
os.environ['LEAN_NUM_THREADS']='1'
outputs=root/'logs'
outputs.mkdir(exist_ok=False)
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def now():
    return datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=9))).isoformat(timespec='seconds')
def step(label,cmd):
    log=outputs/(label+'.log')
    print(f"{now()} {label}: {shlex.join(cmd)}",flush=True)
    start=now()
    with log.open('wb') as f:
        p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
    with (outputs/'commands.tsv').open('a') as f:
        print(start,now(),p.returncode,log.name,sha(log),shlex.join(cmd),sep='\t',file=f)
    if p.returncode:
        print(log.read_text(errors='replace')[-2000:])
        raise SystemExit(f"{label} failed (exit {p.returncode})")
    print(f"{label} exit 0",flush=True)
    return log.read_text()
step('01_manifest',['sha256sum','-c','SHA256SUMS.txt'])
step('02_lean',['lean','--version'])
step('03_lake',['lake','--version'])
if (root/'.lake/build').exists():
    raise SystemExit('Fresh extraction required')
modules=tomllib.loads((root/'lakefile.toml').read_text())['lean_lib'][0]['roots']
step('04_setup',['python3','setup.py',*sys.argv[1:]])
if any((root/f'.lake/build/lib/lean/{m}.olean').exists() for m in modules):
    raise SystemExit('Unexpected project module before strict build')
build=step('05_build',['lake','build','--wfail'])
if not all((root/f'.lake/build/lib/lean/{m}.olean').is_file() for m in modules):
    raise SystemExit('Missing project module after build')
audit=step('06_audit',['lake','env','lean','-DwarningAsError=true','Audit.lean'])
if not all(f'MODULE {m} declarations=' in audit for m in modules) or 'projectAxioms=0 forbidden=0' not in audit:
    raise SystemExit('Audit did not report all required modules or did not pass')
step('07_statements',['lake','env','lean','-DwarningAsError=true','Statements.lean'])
for m in modules:
    out=step('08_kernel_'+m,['lake','env','leanchecker','--verbose',m])
    if 'replaying '+m not in out:
        raise SystemExit('No replay confirmation for '+m)
step('09_manifest_after',['sha256sum','-c','SHA256SUMS.txt'])
(outputs/'summary.txt').write_text(build.splitlines()[-1]+'\n'+audit.splitlines()[-1]+'\nKernel replay passed for '+str(len(modules))+' project modules\n'+now()+'\n')
files=sorted(f for f in outputs.iterdir() if f.is_file())
(outputs/'SHA256SUMS.txt').write_text(''.join(f'{sha(f)}  {f.name}\n' for f in files))
print((outputs/'summary.txt').read_text())
