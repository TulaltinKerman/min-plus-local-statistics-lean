"""A1 exact checking. Run python3 -B verify.py. No third-party import.
No numerical LP solver is required. Optional --record writes audit.json/summary.csv.
"""
from model import (Machine,BASE,F,need,words,factors,graph,full_flow,tour,
                   dump,cycle,raw,product,Counter,json)
import csv,sys,io

def check_potential(n,E,theta,D,sign):
    # Difference constraints. Work with integers by clearing denominators.
    from math import lcm
    arc=[(u,v,sign*(g-theta[z])-D/2) for u,v,z,g in E]
    scale=lcm(*(t.denominator for _,_,t in arc))
    arc=[(u,v,int(t*scale)) for u,v,t in arc]
    P=[0]*n
    for _ in range(n):
        any_change=False
        for u,v,t in arc:
            if P[u]+t>P[v]:
                P[v]=P[u]+t
                any_change=True
        if not any_change: break
    need(all(P[v]-P[u]>=t for u,v,t in arc),"dual infeasible: positive cycle")
    return F(max(P)-min(P),scale)

def check_flow(V,E,x,N):
    b=[0]*len(V)
    s=[0]*len(E)
    counts=Counter()
    gain=F()
    for i,j in x:
        need(type(i)==type(j)==int and 0<=i<len(E) and not s[i] and j>0)
        u,v,z,c=E[i]
        b[u]-=j
        b[v]+=j
        s[i]=j
        counts[z]+=j
        gain+=c*j
    need(sum(s)==N and not any(b),"balance")
    return s,counts,gain

def check_lp(M,item):
    k=item["k"]
    V,E=graph(M,k)
    need((len(V),len(E))==(item['vertices'],item['edges']))
    D=F(item["D"])
    N=item["N"]
    need(type(N)==int and N>0 and D>=0)
    x,X,px=check_flow(V,E,item["x"],N)
    y,Y,py=check_flow(V,E,item["y"],N)
    need(X==Y and px-py==D*N,"unmatched projected flow")
    th={z:F(g) for z,g in item["theta"].items()}
    need(set(th)==set(words(M.A,k)))
    U=max(check_potential(len(V),E,th,D,s) for s in (1,-1))
    need(D<=M.C/k)
    need((D==0)==(M.K is not None and M.K<=k))
    if D:
        need(D>=F(1,2*M.q*M.d**3*(k+M.s-2)))
    if M.name=="odd": need(D==F(1,k+1))
    if M.name=="frac": need(D==F(1,3*(k+1)))
    if M.name=="switch": need(D==int(k==1))
    if M.name=="runs4": need(D==F(max(4-k,0),4))
    # Realize an integral perturbation and check actual, noncyclic factor counts.
    J=full_flow(V,E)
    r=2
    s,p=V[0]
    def realize(x):
        w=tour(V,E,[r*j+h for j,h in zip(x,J)])
        t,c=M.walk(w,s)
        # Short tours can be shorter than the remembered suffix; test the full text.
        need(t==s and (p+w).endswith(p))
        return p+w,c
    a,ga=realize(x)
    b,gb=realize(y)
    need(ga-gb==D*r*N)
    need(len(a)==len(b)==len(p)+sum(J)+r*N and factors(a,k)==factors(b,k))
    pad=M.A[-1]*(N-1)
    need(factors(a+pad,k)==factors(b+pad,k))
    gap=M.direct(a+pad)-M.direct(b+pad)
    need(abs(gap-D*r*N)<=2*M.C+M.H)
    return dict(name=M.name,k=k,states=M.s,K=M.K,bad=len(M.bad),idempotent=M.idem,
                D=str(D),vertices=len(V),edges=len(E),common_mass=N,cover=sum(J),
                dual_potential_span=str(U),length=len(a+pad),finite_gap=str(gap))

def formula(M,w):
    if M.name in ("odd","frac"):
        f=sum(len(t)%2 for t in w.split("B")[:-1])
        if M.name=="frac":
            return F(f,3)-F(2,5)*w.count("A")+F(1,7)*w.count("B")
        return F(f)
    if M.name=="tail": return len(w.split("B")[-1])%2
    if M.name=="switch": return sum(a!=b for a,b in zip(w,w[1:]))
    if M.name=="runs4": return sum(w[i:i+4]=="AAAA" for i in range(len(w)))
    if M.name=="one": return -F(len(w),2)-2
    return None

def check_semigroup(M,record):
    # Separately compare the pair recursion, with no bad-graph shortcut.
    need(json.loads(dump(M.cert()))==record)
    pairs=set(product(range(M.s),repeat=2))
    first=None
    for m in range(M.s*M.s+1):
        bad=any(M.Delta(x,y) for x,y in pairs)
        if not bad and first is None: first=m+1
        nxt={(M.goto[x,a][0],M.goto[y,a][0]) for x,y in pairs for a in M.A}
        need(nxt<=pairs)
        if nxt==pairs: break
        pairs=nxt
    else: raise ValueError("pair layer failed to stabilize")
    need(first==M.K)
    if M.K is not None: need(M.K<=M.s)
    # Independent cycle check on unnormalized products and same-suffix witnesses.
    for z,p in enumerate(M.rep):
        if not z: continue
        X=None
        for a in p:
            X=raw(X,M.M[a])
        need(cycle(X)==M.phi(p))
    for z,(i,j,delta) in M.bad.items():
        p=M.rep[z]
        t,u=M.rep[i]+p,M.rep[j]+p
        need(t and u and M.phi(t+u)-M.phi(t)-M.phi(u)==delta)
        r=int((3*M.C+M.H)/abs(delta))+1
        a,b=p+(t+u)*r,p+t*r+u*r
        need(factors(a,len(p)+1)==factors(b,len(p)+1))
        diff=M.direct(a)-M.direct(b)
        need(abs(diff-r*delta)<=3*M.C+M.H and diff*delta>0)
    return m

def sweep(M):
    # Finite words: no inference from this enumeration to an n->infinity limit.
    total=0
    record=[F(0)]*6
    checks=0
    for n in range(10):
        boxes=[{} for i in range(6)]
        for w in words(M.A,n):
            total+=1
            f=M.direct(w)
            z,g=M.walk(w)
            lo=min(M.alpha)+min(M.beta)
            need(lo<=f-g<=lo+M.H and g<=M.phi(w)<=g+M.C)
            target=formula(M,w)
            if target is not None: need(f==target,"closed form")
            if M.K is not None:
                k=M.K
                b=M.A[0]*(k-1)
                theta=M.weights(k)
                v=sum(theta[w[i:i+k]] for i in range(n-k+1))
                if n>=k-1: need(v==M.phi(w+b)-M.phi(w[:k-1]+b))
                need(abs(f-v)<=M.E+(k-1)*M.H0+2*M.C)
            data=[]
            for k in range(1,7):
                data.extend(sorted(Counter(w[i:i+k] for i in range(n-k+1)).items()))
                key=tuple(data)
                box=boxes[k-1]
                if key not in box: box[key]=[f,f]
                box[key]=[min(f,box[key][0]),max(f,box[key][1])]
        for k,box in enumerate(boxes,1):
            checks+=len(box)
            a=max(hi-lo for lo,hi in box.values())
            need(a<=M.C*max(0,n-1)/k+M.H)
            if n>0: record[k-1]=max(record[k-1],F(a,n))
    return dict(words=total,classes=checks,max_finite_ratios=[str(x) for x in record])

def extra(M):
    if M.name in ("odd","tail"):
        for k in range(1,25):
            if M.name=="odd":
                m=k-1
                a=("B"+"A"*m+"B"+"A"*(m+2))*3+"B"
                b=("B"+"A"*(m+1)+"B"+"A"*(m+1))*3+"B"
                gap=6
            else:
                a="A"*k+"B"+"A"*(k+1)
                b="A"*(k+1)+"B"+"A"*k
                gap=1
            need(factors(a,k)==factors(b,k) and abs(M.direct(a)-M.direct(b))==gap)
        return 24
    if M.name=="runs4":
        for k in range(1,4):
            for r in (2,5,11):
                a=("B"+"A"*3)*r+"B"
                b="B"+"A"*(r*(4-k)+k-1)+("B"+"A"*(k-1))*(r-1)+"B"
                need(factors(a,k)==factors(b,k) and M.direct(b)-M.direct(a)==(r-1)*(4-k))
        return 9
    return 0

def reject_corruption():
    from copy import deepcopy
    M=Machine(json.loads((BASE/"machines.json").read_text(encoding="utf-8"))[0])
    c=json.loads((BASE/"certificates.json").read_text(encoding="utf-8"))[0]["LP"][1]
    for case in ("value","flow","dual"):
        z=deepcopy(c)
        if case=="value": z["D"]="1/4"
        if case=="flow": z["x"][0][1]+=1
        if case=="dual": z["theta"]["AA"]="-23/4"
        try: check_lp(M,z)
        except ValueError: continue
        raise ValueError("failed to reject corrupt "+case+" certificate")
    print("PASS rejected corrupted value, flow, and dual weight (in-memory copies).")

def main(record):
    cases=json.loads((BASE/"machines.json").read_text(encoding="utf-8"))
    cert=json.loads((BASE/"certificates.json").read_text(encoding="utf-8"))
    need(len(cases)==len(cert)==8)
    stats={}
    rows=[]
    for data,proof in zip(cases,cert):
        M=Machine(data)
        layers=check_semigroup(M,proof['semigroup'])
        d=sweep(M)
        d.update(pair_stabilized=layers,explicit_families=extra(M))
        stats[M.name]=d
        need([c['k'] for c in proof['LP']]==list(range(1,7)))
        for c in proof["LP"]: rows.append(check_lp(M,c))
        print("OK",M.name,M.s,"K",M.K,"D",[r["D"] for r in rows[-6:]],flush=True)
    out=io.StringIO()
    wr=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator="\n")
    wr.writeheader()
    wr.writerows(rows)
    for n,t in [("audit.json",dump(stats)),("summary.csv",out.getvalue())]:
        if record: (BASE/n).write_text(t,encoding="utf-8")
        else: need((BASE/n).read_text(encoding="utf-8")==t,"summary mismatch: "+n)
    reject_corruption()
    print("PASS",len(rows),"exact paired LP certificates,",
          sum(t["words"] for t in stats.values()),"words,",
          sum(t["classes"] for t in stats.values()),"stratified equivalence classes.")
if __name__=="__main__":
    need(sys.argv[1:] in [[],["--record"]])
    main("--record" in sys.argv)

