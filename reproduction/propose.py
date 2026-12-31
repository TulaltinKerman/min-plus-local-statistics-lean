"""Generate primal tours and dual k-window weights with SciPy.
Generation uses floating point as a search tool. verify.py independently
certifies feasibility and matching objective values over exact rationals.
"""
from model import BASE,Machine,graph,dump,F,lcm,need,words,json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def propose(M,k):
    V,E=graph(M,k)
    labels=list(words(M.A,k))
    nv,ne,nz=len(V),len(E),len(labels)
    idx={z:i for i,z in enumerate(labels)}
    # -cost(x) + cost(y), equal total masses, balanced flows, identical k-counts
    A=lil_matrix((2*nv+nz+2,2*ne))
    b=np.zeros(A.shape[0])
    b[-2:]=1
    cost=np.zeros(2*ne)
    for i,(u,v,z,h) in enumerate(E):
        for side in (0,1):
            j=side*ne+i
            s=1-2*side
            A[side*nv+u,j]+=1
            A[side*nv+v,j]-=1
            A[2*nv+idx[z],j]=s
            A[2*nv+nz+side,j]=1
            cost[j]=-s*float(h)
    result=linprog(cost,A_eq=A.tocsr(),b_eq=b,bounds=(0,None),method="highs")
    need(result.success)
    def rat(x):
        return F(float(x)).limit_denominator(10**6)
    vals=list(map(rat,result.x))
    N=lcm(*(x.denominator for x in vals))
    need(N<=50000)
    lam=list(map(rat,result.eqlin.marginals))
    mid=(lam[-1]-lam[-2])/2
    weights={z:mid-lam[2*nv+i] for i,z in enumerate(labels)}
    def compact(a):
        return [[i,int(x*N)] for i,x in enumerate(a) if x]
    return dict(k=k,vertices=nv,edges=ne,D=rat(-result.fun),N=N,
                x=compact(vals[:ne]),y=compact(vals[ne:]),theta=weights)

if __name__=="__main__":
    data=json.loads((BASE/"machines.json").read_text())
    cert=[]
    for d in data:
        M=Machine(d)
        entry=dict(semigroup=M.cert(),LP=[])
        for k in range(1,7):
            entry["LP"].append(propose(M,k))
        print(M.name,M.s,len(M.bad),M.K,M.idem,[str(c["D"]) for c in entry["LP"]],flush=True)
        cert.append(entry)
    (BASE/"certificates.json").write_text(dump(cert),encoding="utf-8")
