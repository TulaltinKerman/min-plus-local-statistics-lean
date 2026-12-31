"""A1. Exact reference constructions. Python 3.10+, standard library only.
The matrix search and simple-cycle enumeration target small independent tests.
All quantities used as proof certificates are integers or Fractions.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent

def need(cond, why="exact check failed"):
    if not cond:
        raise ValueError(why)

def dump(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, indent=1, default=str) + "\n"

def words(A,n):
    return map("".join,product(A,repeat=n))

def raw(A,B):
    if A is None: return B
    if B is None: return A
    cols = tuple(zip(*B))
    return tuple(tuple(min(x+y for x,y in zip(row,col)) for col in cols) for row in A)

def norm(A):
    if A is None: return None,0
    v=min(map(min,A))
    return tuple(tuple(x-v for x in r) for r in A),v

def cycle(A):
    if A is None: return F(0)
    d=len(A)
    return min(F(sum(A[a][b] for a,b in zip(P,P[1:]+P[:1])),l)
               for l in range(1,d+1) for P in permutations(range(d),l)
               if P[0]==min(P))

def osc(row):
    return max(row)-min(row)

def factors(w,k):
    return Counter(w[i:i+j] for j in range(1,k+1) for i in range(len(w)-j+1))

def tail(w,m):
    return w[-m:] if m else ""

class Machine:
    def __init__(self,data):
        self.name=data['name']
        self.M={a:tuple(tuple(map(F,r)) for r in M) for a,M in data['M'].items()}
        self.A=tuple(sorted(self.M))
        self.alpha=tuple(map(F,data["alpha"]))
        self.beta=tuple(map(F,data["beta"]))
        d=self.d=len(self.alpha)
        need(d>0 and len(self.beta)==d and self.A and all(len(a)==1 for a in self.A))
        need(all(len(A)==d and all(len(r)==d for r in A) for A in self.M.values()))
        entries=[x for A in self.M.values() for r in A for x in r]
        self.q=lcm(*(x.denominator for x in entries))
        self.R=max(osc(tuple(col)) for A in self.M.values() for col in zip(*A))
        self.T=max(osc(r) for A in self.M.values() for r in A)
        self.C=min(self.R,self.T)
        self.H=osc(self.alpha)+osc(self.beta)
        self.E=max(map(abs,self.alpha))+max(map(abs,self.beta))
        self.H0=max(map(abs,entries))
        # Breadth first, empty product is a separate formal unit even when d = 1.
        self.obj=[None]
        self.ids={None:0}
        self.rep=[""]
        self.goto={}
        for i,X in enumerate(self.obj):
            for a in self.A:
                Y,v=norm(raw(X,self.M[a]))
                if Y not in self.ids:
                    need(max(map(max,Y))<=self.R+self.T)
                    self.ids[Y]=len(self.obj)
                    self.obj.append(Y)
                    self.rep.append(self.rep[i]+a)
                self.goto[i,a]=(self.ids[Y],v)
        self.s=len(self.obj)
        self.mu=list(map(cycle,self.obj))
        self.tab={}
        self.bad={}
        for i,X in enumerate(self.obj):
            for j,Y in enumerate(self.obj):
                Z,g=norm(raw(X,Y))
                self.tab[i,j]=(self.ids[Z],g)
        for z in range(self.s):
            pre={}
            for i in range(self.s):
                pre.setdefault(self.mul(i,z),i)
            for x,y in product(pre,repeat=2):
                delta=self.Delta(x,y)
                if delta:
                    need(abs(delta)>=F(1,self.q*d**3))
                    self.bad[z]=(pre[x],pre[y],delta)
                    break
        # A bad nonempty idempotent is equivalent to an infinite bad language.
        self.idem=next((z for z in self.bad if z and self.mul(z,z)==z),None)
        self.K=None
        if self.idem is None:
            layer={0} & self.bad.keys()
            m=0
            while layer:
                layer={self.goto[z,a][0] for z in layer for a in self.A} & self.bad.keys()
                m+=1
                need(m<self.s)
            self.K=m+1
        for x,y in product(range(self.s),repeat=2):
            if self.mul(x,y) in self.bad:
                need(x in self.bad and y in self.bad,"bad factor property")

    def mul(self,i,j):
        return self.tab[i,j][0]

    def Delta(self,i,j):
        z,h=self.tab[i,j]
        return h+self.mu[z]-self.mu[i]-self.mu[j]

    def walk(self,w,z=0):
        gain=F(0)
        for a in w:
            z,g=self.goto[z,a]
            gain+=g
        return z,gain

    def phi(self,w):
        z,h=self.walk(w)
        return h+self.mu[z]

    def direct(self,w):
        # Deliberately independent of products, normalizations and cycle means.
        v=self.alpha
        for a in w:
            v=tuple(min(c+p for c,p in zip(col,v)) for col in zip(*self.M[a]))
        return min(x+y for x,y in zip(v,self.beta))

    def weights(self,k):
        b=self.A[0]*(k-1)
        return {w:self.phi(w+b)-self.phi(w[:-1]+b) for w in words(self.A,k)}

    def cert(self):
        return dict(name=self.name,q=self.q,d=self.d,s=self.s,R=self.R,T=self.T,C=self.C,
                    osc_end=self.H,K=self.K,bad_idempotent=self.idem,bad=self.bad,
                    weights=(self.weights(self.K) if self.K else None),
                    states=[dict(rep=w,Z=X,mu=y,
                             edges={a:self.goto[i,a] for a in self.A})
                            for i,(w,X,y) in enumerate(zip(self.rep,self.obj,self.mu))])

def traverse(graph,root):
    seen={root}
    todo=[root]
    for i in todo:
        for j in graph[i]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen

def graph(M,k):
    """One deterministic bottom component. Distinct labels keep separate arcs."""
    m=k-1
    vertices=list(product(range(M.s),list(words(M.A,m))))
    out={v:[] for v in vertices}
    back={v:[] for v in vertices}
    E=[]
    for u in vertices:
        z,p=u
        for a in M.A:
            t,g=M.goto[z,a]
            v=(t,tail(p+a,m))
            E.append((u,v,p+a,g))
            out[u].append(v)
            back[v].append(u)
    root=vertices[0]
    while True:
        fwd=traverse(out,root)
        un=fwd-traverse(back,root)
        if not un: break
        root=min(un)
    V=sorted(fwd)
    ids={v:i for i,v in enumerate(V)}
    E=[(ids[u],ids[v],pa,g) for u,v,pa,g in E if u in fwd]
    need(len(E)==len(V)*len(M.A))
    return V,E

def full_flow(V,E):
    out=[[] for z in V]
    for i,(u,v,_,_) in enumerate(E):
        out[u].append((v,i))
    J=[0]*len(E)
    for i,(u,v,*_) in enumerate(E):
        J[i]+=1
        if u==v: continue
        prev={v:None}
        todo=deque([v])
        while u not in prev:
            t=todo.popleft()
            for b,j in out[t]:
                if b not in prev:
                    prev[b]=j
                    todo.append(b)
        t=u
        while t!=v:
            j=prev[t]
            J[j]+=1
            t=E[j][0]
    return J

def tour(V,E,x):
    out=[[] for z in V]
    for i,n in enumerate(x):
        out[E[i][0]].extend([i]*n)
    stack=[(0,None)]
    ans=[]
    while stack:
        v=stack[-1][0]
        if out[v]:
            e=out[v].pop()
            stack.append((E[e][1],e))
        else:
            _,e=stack.pop()
            if e is not None: ans.append(e)
    need(len(ans)==sum(x))
    letters=[]
    v=0
    for i in reversed(ans):
        a,b,z,g=E[i]
        need(v==a)
        v=b
        letters.append(z[-1])
    need(v==0)
    return "".join(letters)

