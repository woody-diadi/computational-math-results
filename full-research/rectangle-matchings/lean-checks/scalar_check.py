from math import comb
for m in range(1,16):
    L=2*m
    D=lambda i,j:int(min(i,j)%2==0 and max(i,j)%2==1)
    C=lambda j,k:int(k==j or k+1==j)
    q=[sum(D(i,j) for j in range(L)) for i in range(L)]
    coeff=[1]
    for k in range(1,63):
        coeff.append(sum((-1)**(l+1)*comb(m,l)*(sum(coeff[j] for j in (k-2*l+1,k-2*l) if j>=0)) for l in range(1,m+1)))
    for k in range(61):
        assert sum(q)==coeff[k+2],(m,k)
        cq=[sum(C(i,j)*q[j] for j in range(L)) for i in range(L)]
        q=[sum(D(i,j)*cq[j] for j in range(L)) for i in range(L)]
print('915 coefficient matches against actual D(CD)^k, 1<=m<=15, 0<=k<=60')
