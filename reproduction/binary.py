"""Audit all 256 ordered pairs of binary 2x2 matrices.
An exact row-state consistency test does not use the normalized matrix
monoid, spectral radii, or k-suffix defects. The latter algorithm is called
only to supply the independent prediction being tested.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import csv,io,sys
from pathlib import Path

def consistent(rows):
    # sparse Gaussian elimination, index -1 for the right hand side
    piv={}
    for eq in rows:
        eq={i:F(c) for i,c in eq.items() if c}
        while True:
            j=max(eq,default=-1)
            if j==-1:
                if eq.get(-1,0): return False
                break
            c=eq[j]
            if j not in piv:
                piv[j]={i:q/c for i,q in eq.items()}
                break
            for i,q in piv[j].items():
                eq[i]=eq.get(i,0)-c*q
                if eq[i]==0: del eq[i]
    return True

def children(A,v,m):
    (a,b),p=v
    for i,(x,y,z,t) in enumerate(A):
        c=min(a+x,b+z)
        d=min(a+y,b+t)
        h=min(c,d)
        yield (((c-h,d-h),(2*p+i)%(1<<m)),2*p+i,h)

def row_test(A,k):
    m=k-1
    seed=((0,0),0)
    # Find closed SCC by taking the smallest forward closure.
    def closure(v):
        todo=[v]
        found={v}
        for t in todo:
            for u,_,_ in children(A,t,m):
                if u not in found:
                    found.add(u)
                    todo.append(u)
        return sorted(found)
    T=min(map(closure,closure(seed)),key=len)
    ix={t:i+(1<<k) for i,t in enumerate(T)}
    equations=[]
    for v in T:
        for u,w,h in children(A,v,m):
            # theta[w] + potential[u] - potential[v] = h
            eq=Counter({w:1,-1:h})
            eq[ix[u]]+=1
            eq[ix[v]]-=1
            equations.append(eq)
    return consistent(equations)

def main():
    from model import Machine
    out=io.StringIO()
    writer=csv.writer(out,lineterminator="\n")
    writer.writerow(["A_row_major","B_row_major","s","K","row_test_k1_to_k5"])
    tally=Counter()
    for a,b in product(product(range(2),repeat=4),repeat=2):
        data={"name":"binary","M":{"A":[a[:2],a[2:]],"B":[b[:2],b[2:]]},
              "alpha":[0,0],"beta":[0,0]}
        M=Machine(data)
        bits=[row_test((a,b),k) for k in range(1,6)]
        if bits!=[M.K is not None and k>=M.K for k in range(1,6)]:
            raise ArithmeticError((a,b,M.K,bits))
        tally[M.K]+=1
        writer.writerow(["".join(map(str,t)) for t in (a,b)]+[M.s,M.K,"".join(str(int(t)) for t in bits)])
    p=Path(__file__).resolve().with_name("binary.csv")
    if "--record" in sys.argv:
        p.write_text(out.getvalue(),encoding="utf-8")
    elif out.getvalue()!=p.read_text(encoding="utf-8"):
        raise ArithmeticError("binary.csv mismatch")
    print("PASS 256 ordered pairs x 5 orders = 1280 exact comparisons.",dict(tally))
if __name__=="__main__":
    main()

