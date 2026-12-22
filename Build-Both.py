"""Run with Python from PowerShell on the Windows machine with prepared caches."""
import os, sys, subprocess, hashlib, time
from pathlib import Path
base=Path.home()/'AppData/Local'/'Temp/pubF21'
release=Path(__file__).resolve().parent
env=os.environ.copy()
env.pop('LEAN_PATH',None)
env.update(LEAN_NUM_THREADS='3',PYTHONUTF8='1',GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
binpath=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'
env['PATH']=str(binpath)+os.pathsep+env['PATH']
if '--check' not in sys.argv:
 print('Builds may be quiet for several minutes. Press Ctrl+C to pause.',flush=True)
results=[]
for name in ('Standalone','Google'):
 r=base/name
 published=release/('Nonautomaticity-'+name)
 sums=(published/'SHA256SUMS').read_bytes()
 def hashes(data):
  return {n:h for h,n in (line.split('  ',1) for line in data.decode().splitlines())}
 public=hashes(sums)
 staged=hashes((r/'SHA256SUMS').read_bytes())
 if public.keys()!=staged.keys():sys.exit('Manifest differs: '+name)
 docs={'README.md','THIRD_PARTY_NOTICES.md','LICENSE.md'}
 for path,digest in public.items():
  if path not in docs and digest!=staged[path]:sys.exit('Build input differs: '+path)
  for root,h in ((published,digest),(r,staged[path])):
   if hashlib.sha256((root/path).read_bytes()).hexdigest()!=h:sys.exit('Changed file: '+path)
 print(name,'sources match.',flush=True)
 if '--check' in sys.argv:continue
 log=base/(name+'-verification.log')
 print(time.ctime(),name,log,flush=True)
 with log.open('w',encoding='utf8') as out:
  run=subprocess.Popen([sys.executable,'-u','verify.py'],cwd=r,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
  passed=False
  for line in run.stdout:
   out.write(line);out.flush()
   if line.startswith('Passed 12 audits covering 401 declarations'):passed=True
   if not passed and ('Built ' in line or 'error:' in line or 'warning:' in line or 'Build completed' in line):print(line.strip().encode('ascii','replace').decode()[:200],flush=True)
  ok=run.wait()==0 and passed
 status='Build and 401 axiom reports passed.' if ok else 'Verification did not complete successfully. Check the log.'
 print(time.ctime(),name,status,flush=True)
 results.append('- '+name+' — '+status)
if results:
 report=release/'Release-Report.md'
 text=report.read_text(encoding='utf8').split('## PowerShell results')[0].replace('**Release build results pending.**','').rstrip()
 report.write_text(text+'\n\n## PowerShell results\n\n'+time.ctime()+'\n\n'+'\n'.join(results)+'\n',encoding='utf8')
 if not all('passed.' in line for line in results):sys.exit(1)

