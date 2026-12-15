import itertools as it, json
from collections import Counter
from k3 import setup
from k3_crit import critK3
P=(0,2,1); le=lambda a,b:a==0 or a==b
pts,s,bot,pairs,covers,funcs=setup(2); N=9
vle=lambda a,b: all(le(x,y) for x,y in zip(a,b))
comp=lambda a,b: all(x==0 or y==0 or x==y for x,y in zip(a,b))
def ext_set(cfg):
    C=[(i,j) for i in range(N) for j in range(N) if vle(cfg[i],cfg[j])]
    K=[(i,j) for i in range(N) for j in range(N) if comp(cfg[i],cfg[j])]
    return frozenset(f for f in funcs if all(le(f[i],f[j]) for i,j in C) and not any(f[i]==1 and f[j]==2 for i,j in K))
IG=lambda g,h: tuple(h[i] if g[i]==0 else g[i] for i in range(N))
X=[tuple(p) for p in pts]
base=ext_set(X)                         # zero-gate K3 circuits = monotone equivariant
cost={f:0 for f in base}
# level-by-level: state = tuple of gate outputs so far (sequential circuits)
states={()}; t=0
while len(cost)<len(funcs) and t<4:
    t+=1; new=set()
    for st in states:
        cfg=[X[i]+tuple(r[i] for r in st) for i in range(N)]
        A=ext_set(cfg)                   # functions computable from (x, previous gate outputs) with no new gate
        for g in A:
            for h in A:
                new.add(st+(IG(g,h),))
    new={tuple(sorted(st)) for st in new}   # gate outputs as a set (order irrelevant for extension)
    states=new
    for st in states:
        for f in ext_set([X[i]+tuple(r[i] for r in st) for i in range(N)]):
            cost.setdefault(f,t)
    print(f'level {t}: states {len(states)}, covered {len(cost)}/81',flush=True)
pres={}
import k3_matched
for f in funcs: pres[f]=k3_matched.NUK[f]
tab=Counter((pres[f],cost.get(f,'>4')) for f in funcs)
print('(preservation cost, circuit cost) ->',dict(tab))
crit=Counter((critK3(f)[0],cost[f]<=1) for f in funcs)
print('H_c1 (CritK3, circuit<=1) ->',dict(crit))
gap=[f for f in funcs if cost.get(f,99)!=pres[f]]
print('gap functions:',len(gap), gap[:5])
json.dump({str(f):[pres[f],cost.get(f)] for f in funcs},open('k3_circuit_cost.json','w'))
