import itertools as it
from collections import Counter
P={0:0,1:2,2:1}
le=lambda a,b: a==0 or a==b
def setup(n):
    pts=list(it.product(range(3),repeat=n)); idx={p:i for i,p in enumerate(pts)}
    s=[idx[tuple(P[v] for v in p)] for p in pts]; bot=idx[(0,)*n]
    pairs=[(i,j) for i,p in enumerate(pts) for j,q in enumerate(pts) if i!=j and all(le(a,b) for a,b in zip(p,q))]
    covers=[(i,j) for (i,j) in pairs if sum(1 for a,b in zip(pts[i],pts[j]) if a!=b)==1]
    reps=[]; seen=set()
    for i in range(len(pts)):
        if i==bot or i in seen: continue
        reps.append(i); seen|={i,s[i]}
    funcs=[]
    for vals in it.product(range(3),repeat=len(reps)):
        f=[0]*len(pts)
        for r,v in zip(reps,vals): f[r]=v; f[s[r]]=P[v]
        funcs.append(tuple(f))
    return pts,s,bot,pairs,covers,funcs
def deck(f,pts,covers):
    order=sorted(range(len(pts)),key=lambda i:sum(1 for v in pts[i] if v))
    best={}
    for x in order:
        best[x]=max([best[y]+(0 if le(f[y],f[x]) else 1) for (y,z) in covers if z==x] or [0])
    return max(best.values())
def run(n):
    pts,s,bot,pairs,covers,funcs=setup(n); PI={p:k for k,p in enumerate(pairs)}
    full=(1<<len(pairs))-1
    def dmask(f): return sum(1<<PI[(x,z)] for (x,z) in pairs if not le(f[x],f[z]))
    D={f:dmask(f) for f in funcs}
    nu={}; states={full}; t=0
    while True:
        for f in funcs:
            if f not in nu and any(D[f]&S==0 for S in states): nu[f]=t
        if len(nu)==len(funcs) or t==4: break
        new=set()
        for S in states:
            av=[f for f in funcs if D[f]&S==0]
            for g in av:
                for h in av:
                    r=[h[i] if g[i]==0 else g[i] for i in range(len(pts))]
                    cut=sum(1<<PI[(x,z)] for (x,z) in pairs if not le(r[x],r[z]))
                    new.add(S&~cut)
        # keep inclusion-minimal states
        new=sorted(new,key=lambda v:bin(v).count('1')); keep=[]
        for v in new:
            if not any(k&v==k for k in keep): keep.append(v)
        states=set(keep); t+=1
        print(f'  n={n} level {t}: minimal states {len(states)}',flush=True)
    tab=Counter((deck(f,pts,covers),nu.get(f,'unreached')) for f in funcs)
    return tab,len(funcs)
if __name__=='__main__':
    tab,N=run(2)
    print('K3 n=2: equivariant functions',N,' (dec_k, nu) ->',dict(sorted(tab.items(),key=str)))
