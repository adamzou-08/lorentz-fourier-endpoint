#!/usr/bin/env python3
"""Isolated replay using a prepared Lean and Mathlib installation."""
from pathlib import Path
import sys, argparse, subprocess as sp, os, hashlib, re, concurrent.futures as futures, tempfile, shutil, json
base = Path(__file__).resolve().parent
src = base / 'Lean'
pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
lean_pin = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
flags = ["-j1","--tstack=131072","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DwarningAsError=true"]
def deps(roots):
    graph = {}
    def add(m):
        if m in graph: return
        t = (src/(m+'.lean')).read_text()
        req = [name for name in re.findall(r'^import\s+(\S+)',t,re.M) if not name.startswith('Mathlib.')]
        for x in req: add(x)
        graph[m] = set(req)
    for m in roots: add(m)
    return graph

def run(opt,wd):
    def tell(*args): print(*args,flush=True)
    graph = deps(opt.modules)
    tell('Modules',len(graph))
    env = os.environ.copy()
    if opt.path_file:
        path = opt.path_file.read_text().strip()
    else:
        def lake(k): return sp.check_output(['lake','env','printenv',k],cwd=opt.project,text=True).strip()
        env['PATH'] = lake('PATH')
        path = lake('LEAN_PATH')
    path = [Path(p).resolve() if Path(p).is_absolute() else (opt.project/p).resolve() for p in path.split(os.pathsep) if p]
    math = [p for p in path if (p/'Mathlib').is_dir() and p.name=='lean']
    if len(math)!=1: sys.exit('Expected exactly one Mathlib in LEAN_PATH')
    checkout=math[0].parents[3]
    if (checkout/'.git').exists():
        rev = sp.check_output(['git','rev-parse','HEAD'],cwd=checkout,text=True).strip()
        if rev!=pin: sys.exit('Wrong Mathlib revision')
        tell('Mathlib git revision',rev)
    else:
        data = json.loads((opt.project/'lake-manifest.json').read_text())
        if not any(x['name']=='mathlib' and x.get('rev')==pin for x in data['packages']):
            sys.exit('Unexpected Mathlib manifest')
        tell('Mathlib manifest',pin)
    v = sp.check_output(['lean','--version'],env=env,text=True).strip()
    tell(v)
    if lean_pin not in v: sys.exit('Unexpected Lean version')
    env['LEAN_PATH']=os.pathsep.join([str(wd)]+[str(p) for p in path if p!=(opt.project/'.lake/build/lib/lean').resolve()])
    env['LEAN_NUM_THREADS']='1'
    tell('Options',*flags)
    def build(m):
        fname=m+'.lean'
        data=(src/fname).read_bytes()
        sha=hashlib.sha256(data).hexdigest()
        f=wd/fname
        cache=wd/(m+'.sig')
        sig=hashlib.sha256((sha+''.join((wd/(x+'.sig')).read_text() for x in sorted(graph[m]))).encode()).hexdigest()
        if opt.resume and cache.exists() and cache.read_text()==sig and (wd/(m+'.olean')).exists():
            tell('Reused',m,sha)
            return
        f.write_bytes(data)
        proc=sp.run(['lean',*flags,'-o',m+'.olean',fname],cwd=wd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if proc.stdout: tell(proc.stdout.strip())
        if proc.returncode!=0: sys.exit('Lean failure: '+m)
        cache.write_text(sig)
        tell('PASS',m,sha)
    done=set()
    with futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        running={}
        while len(done)<len(graph):
            for m,req in graph.items():
                if len(running)>=opt.jobs: break
                if m not in done and m not in running.values() and req<=done:
                    running[pool.submit(build,m)]=m
            if not running: sys.exit("Dependency cycle")
            for job in futures.wait(running,return_when=futures.FIRST_COMPLETED).done:
                job.result()
                done.add(running.pop(job))
    tell("PASS strict Lean replay",len(graph))
    if 'Audit' in done:
        names=re.findall(r'^#print axioms (Lorentz\.[\w.]+)',(src/'Audit.lean').read_text(),re.M)
        if not names: sys.exit('Missing audited declarations')
        # Reimport into a new module, so the axiom check also runs on an incremental build.
        (wd/'CheckRoots.lean').write_text('import Audit\n'+''.join('#print axioms '+n+'\n' for n in names))
        results=sp.check_output(['lean',*flags,'CheckRoots.lean'],cwd=wd,env=env,text=True)
        entries = {n:set(v.replace(' ', '').split(',')) for n,v in
                   re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",results)}
        for name in names:
            if entries.get(name) != {'propext','Classical.choice','Quot.sound'}:
                sys.exit('Check axiom list for '+name+'\n'+results)
        tell("PASS axiom whitelist",len(names))
    if not opt.kernels: return
    roots=re.findall(r'^#print axioms (Lorentz\.[\w.]+)',(src/'Audit.lean').read_text(),re.M)
    if not roots or 'Audit' not in done: sys.exit('Missing audit roots')
    tell('Kernel replay roots',*roots)
    with (wd/'proofs.jsonl').open('wb') as stream:
        sp.run(['leanexport','Audit','--',*roots],env=env,cwd=wd,stdout=stream,check=True)
    tell('Export bytes',(wd/'proofs.jsonl').stat().st_size)
    sp.run(['leanchecker','--from-export','proofs.jsonl'],cwd=wd,env=env,check=True)
    tell('PASS leanchecker')
    with (wd/'proofs.jsonl').open('rb') as stream:
        sp.run(['nanoda_bin',str(base/'Audit.json')],cwd=wd,env=env,stdin=stream,check=True)
    tell('PASS Nanoda')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project',type=Path,default=base)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--kernels',action='store_true')
    ap.add_argument('--modules',nargs='+',default=['Audit'])
    ap.add_argument('--resume',type=Path,help='Optional incremental work directory. Omit for a fresh verification.')
    ap.add_argument('--path-file',type=Path,help='Optional LEAN_PATH file from a prepared environment.')
    opt=ap.parse_args()
    if opt.resume:
        opt.resume.mkdir(exist_ok=True,parents=True)
        run(opt,opt.resume.resolve())
    else:
        with tempfile.TemporaryDirectory() as wd: run(opt,Path(wd))
