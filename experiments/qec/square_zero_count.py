"""Count square-zero M×M matrices of rank L over F_q; compare with F(M,L)F(M−L,L)/F(L,L) and the report's
|GL_M| / (|GL_H||GL_L| q^{L²+2LH}), H = M − 2L."""
import itertools
def F(q,m,R):
    p=1
    for i in range(R): p*=q**m-q**i
    return p
def GL(q,n): return F(q,n,n)
def mul(A,B,q,n): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(n))%q for j in range(n)) for i in range(n))
def rank(A,q):
    M=[list(r) for r in A]; rk=0; n=len(M)
    for c in range(n):
        p=next((r for r in range(rk,n) if M[r][c]%q),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; inv=pow(M[rk][c],q-2,q); M[rk]=[x*inv%q for x in M[rk]]
        for r in range(n):
            if r!=rk and M[r][c]%q: f=M[r][c]; M[r]=[(a-f*b)%q for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
ok=True
for q,Mx in ((2,3),(3,2),(2,4)):
    for M in range(1,Mx+1):
        zero=tuple(tuple(0 for _ in range(M)) for _ in range(M)); cnt={}
        for flat in itertools.product(range(q),repeat=M*M):
            A=tuple(tuple(flat[i*M:(i+1)*M]) for i in range(M))
            if mul(A,A,q,M)==zero: r=rank(A,q); cnt[r]=cnt.get(r,0)+1
        for L in range(0,M//2+1):
            H=M-2*L
            ours=F(q,M,L)*F(q,M-L,L)//F(q,L,L)
            report=GL(q,M)//(GL(q,H)*GL(q,L)*q**(L*L+2*L*H))
            if not (cnt.get(L,0)==ours==report): ok=False; print("FAIL",q,M,L,cnt.get(L,0),ours,report)
print("square-zero count check:", ok)
