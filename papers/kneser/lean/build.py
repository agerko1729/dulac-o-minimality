"""Incremental builder for the workspace's pinned cached Lean and Mathlib.

Use 'lake build' on a clean machine. This script does not write to the
dependency cache. Module hashes include all local transitive dependencies.
"""
from pathlib import Path
import argparse, os, re, json, subprocess, hashlib, time, sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

root=Path(__file__).resolve().parent
base=root.parents[1]
lib=root/'.lake/build/lib/lean'
logs=root/'.lake/logs'
packages=base/'dulac-o-minimality/.lake/packages'
lean=base/'tmp/lean435/lean-4.35.0-windows/bin/lean.exe'
prefixes=('AbelFormalization.','Ordinary.','Short.')
deps={}
hashes={}

def path(m): return Path(*m.split('.'))

def read(m):
    if m in deps: return
    data = (root/path(m)).with_suffix('.lean').read_bytes()
    ds = set()
    for line in data.decode('utf-8').splitlines():
        if re.match(r'^\s*(?:(?:meta|public|private) )*import\s',line):
            ds.update(t for t in line.split() if t.startswith(prefixes))
    digest=hashlib.sha256(data)
    for d in sorted(ds):
        read(d)
        digest.update(bytes.fromhex(hashes[d]))
    hashes[m]=digest.hexdigest()
    deps[m]=ds

def valid(m):
    f = (lib/path(m)).with_suffix('.sha256')
    return (f.is_file() and f.read_text().strip()==hashes[m] and
            f.with_suffix('.olean').is_file())

def build(m):
    import msvcrt
    with (logs/(m+'.lock')).open('a+b') as handle:
        handle.seek(0)
        while True:
            try:
                msvcrt.locking(handle.fileno(),msvcrt.LK_NBLCK,1)
                break
            except OSError:
                time.sleep(1)
        return 0 if valid(m) else build_unlocked(m)

def build_unlocked(m):
    f = (lib/path(m)).with_suffix('.olean')
    f.parent.mkdir(exist_ok=True, parents=True)
    log = logs/(m+'.txt')
    with log.open('wb') as out:
        p=subprocess.run([str(lean),'-o',str(f.relative_to(root)),str(path(m).with_suffix('.lean'))],
                         cwd=root,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode==0:
        f.with_suffix('.sha256').write_text(hashes[m]+'\n',encoding='ascii')
    else:
        print('ERROR',m,p.returncode,flush=True)
    return p.returncode

def setup():
    manifest=json.loads((root/'lake-manifest.json').read_text())
    paths=[lib]
    for p in manifest['packages']:
        folder=packages/p['name']
        assert subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD']).decode().strip()==p['rev']
        paths.append(folder/'.lake/build/lib/lean')
    assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in subprocess.check_output(
        [str(lean),'--version']).decode()
    os.environ.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="2")
    logs.mkdir(exist_ok=True,parents=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('modules',nargs='*',default=['Short'])
    ap.add_argument('-j',type=int,default=4)
    ns=ap.parse_args()
    os.chdir(root)
    setup()
    for m in ns.modules:read(m)
    done=set(m for m in deps if valid(m))
    todo=dict((m,d) for m,d in deps.items() if m not in done)
    print(f'{len(todo)} to build of {len(deps)} modules',flush=True)
    errs=set()
    start=time.monotonic()
    with ThreadPoolExecutor(ns.j) as pool:
        doing={}
        while todo or doing:
            for m in list(todo):
                if len(doing)==ns.j: break
                if todo[m]<=done:
                    doing[pool.submit(build,m)]=m
                    del todo[m]
            if not doing:break
            for fut in wait(doing,return_when=FIRST_COMPLETED)[0]:
                m=doing.pop(fut)
                if fut.result():errs.add(m)
                else:
                    done.add(m)
                    if len(done)%10==0:print(f'{len(done)} of {len(deps)} in {time.monotonic()-start:.1f}s',flush=True)
    print(f'{len(done)} succeeded, {len(errs)} failed, {len(todo)} skipped.',flush=True)
    sys.exit(bool(errs or todo))

if __name__=='__main__':main()
