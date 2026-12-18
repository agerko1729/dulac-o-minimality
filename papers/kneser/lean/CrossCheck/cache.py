from pathlib import Path
import re,subprocess,os,sys
roots=sorted({s for d in ['Short','AbelFormalization'] for f in Path(d).rglob('*.lean') for s in re.findall(r'(?:^|\n)\s*(?:(?:public|meta|private) )*import\s+(Mathlib\S*)',f.read_text('utf-8'))})
print("Unpacking",len(roots),"pinned Mathlib roots from dependency cache.",flush=True)
subprocess.run(["lake","--no-cache","exe","cache","get",*roots],check=True)
