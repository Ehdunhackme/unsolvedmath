import importlib.util
spec=importlib.util.spec_from_file_location('theta_native_pilot',str(__import__('pathlib').Path(__file__).with_name('theta-native-pilot.py')))
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
calc=mod.calc
import json
import pathlib
import time

start=time.perf_counter()
sieve=bytearray([1])*100000
sieve[0:2]=b'\0\0'
for d in range(2,317):
    if sieve[d]:
        sieve[d*d:100000:d]=b'\0'*len(sieve[d*d:100000:d])
rows=[]
for p in range(3120,100000):
    if not sieve[p]: continue
    r=calc(p)
    rows.append([p,r['g'],r['S']])
    if r['margin']<=0: print('COUNTEREXAMPLE',r,flush=True)
    if len(rows)%1000==0: print(len(rows),p,round(time.perf_counter()-start,2),flush=True)
out={'native_only':True,'method':'GMP packed cyclic parity correlation; prior identity from PR7053; no Lean proof claimed','count':len(rows),'elapsed_s':time.perf_counter()-start,'minimum_margin':min(s-3*p for p,g,s in rows),'rows':rows}
pathlib.Path(__file__).with_name('theta-native-range.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print({k:v for k,v in out.items() if k!='rows'},flush=True)
