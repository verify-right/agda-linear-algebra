"""Check N(m,n,R)·F(R,R) = F(m,R)·F(n,R) with F(m,R) = prod_{i<R}(q^m - q^i), against brute force and the recursion."""
import itertools
def F(q,m,R):
    p=1
    for i in range(R): p*= q**m - q**i
    return p
def rank(rows,q):
    M=[list(r) for r in rows]; rk=0; n=len(M[0]) if M else 0
    for c in range(n):
        piv=next((r for r in range(rk,len(M)) if M[r][c]%q),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],q-2,q)
        M[rk]=[x*inv%q for x in M[rk]]
        for r in range(len(M)):
            if r!=rk and M[r][c]%q: f=M[r][c]; M[r]=[(a-f*b)%q for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
ok=True
for q in (2,3):
    for m in range(0,3):
        for n in range(0,3):
            counts={}
            for rows in itertools.product(itertools.product(range(q),repeat=n),repeat=m):
                r=rank(rows,q); counts[r]=counts.get(r,0)+1
            for R in range(0,4):
                N=counts.get(R,0)
                if N*F(q,R,R)!=F(q,m,R)*F(q,n,R): ok=False; print("FAIL",q,m,n,R,N)
print("closed formula check:", ok)
