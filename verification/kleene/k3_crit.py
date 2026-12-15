import itertools as it, json
from collections import Counter
import k3
from k3_matched import NUK, pts, s, funcs, covers
le=k3.le; N=len(pts); P=k3.P
PS={(i,j) for i in range(N) for j in range(N) if i!=j and all(le(a,b) for a,b in zip(pts[i],pts[j]))}
rel=lambda x,z: x==z or (x,z) in PS
def plus(v): return v==1        # T has plus rail; F minus; U none
def critK3(f, want_cycle=False):
    dec=[(y,z) for y in range(N) for z in range(N) if rel(y,z) and plus(f[y]) and not plus(f[z])]
    Y={y for y,_ in dec}; Z={z for _,z in dec}; ZS=Z|{s[z] for z in Z}; YS=Y|{s[y] for y in Y}
    upZ={w for w in range(N) if any(rel(a,w) for a in ZS)}; upY={w for w in range(N) if any(rel(a,w) for a in YS)}
    if any(rel(a,y) for a in ZS for y in Y): return False, ('part_i',)
    # combined graph on nodes ('Z',w),('Y',w) with parity edges
    nodes=[('Z',w) for w in upZ]+[('Y',w) for w in upY]
    edges=[]
    for tag,S in (('Z',upZ),('Y',upY)):
        for w in S:
            for w2 in S:
                if w!=w2 and rel(w,w2): edges.append(((tag,w),(tag,w2),0,('rel',w,w2)))
            edges.append(((tag,w),(tag,s[w]),1,('flip',w)))
    for y,z in dec: edges.append((('Y',y),('Z',z),1,('couple',y,z)))
    adj={n:[] for n in nodes}
    for a,b,p,why in edges: adj[a].append((b,p,why)); adj[b].append((a,p,why))
    col={}; parent={}
    for n0 in nodes:
        if n0 in col: continue
        col[n0]=0; parent[n0]=None; q=[n0]
        while q:
            u=q.pop(0)
            for v,p,why in adj[u]:
                c=col[u]^p
                if v not in col: col[v]=c; parent[v]=(u,p,why); q.append(v)
                elif col[v]!=c:
                    return False, ('odd', u, v, p, why, parent, col)
    return True, None
if __name__ == "__main__":
    c=Counter(); odd=[]
    for i,f in enumerate(funcs):
        ok,w=critK3(f); c[(NUK[f],ok)]+=1
        if not ok and NUK[f]==2 and w[0]=='odd': odd.append(i)
    print('H_exact: (nu_K3, CritK3) ->',dict(c))
    json.dump([funcs[i] for i in odd],open('k3_sep_candidates.json','w')); print('separation candidates:',len(odd))
