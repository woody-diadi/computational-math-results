"""Independent exact arithmetic replay of the five differential certificates.
Only the Python standard library is used. This does not substitute for the kernel.
"""
import json
from pathlib import Path

def vals(x, y):
    s, p, q = x+y+1, x*y+x+y, x*y
    g = 2*s**6-14*s**4*p+7*s**3*q+28*s**2*p**2-14*s*p*q-14*p**3-14*q*q
    gs = 12*s**5-56*s**3*p+21*s**2*q+56*s*p*p-14*p*q
    gp, gq = -14*s**4+56*s*s*p-14*s*q-42*p*p, 7*s**3-14*s*p-28*q
    return g, gs+gp*(y+1)+gq*y, gs+gp*(x+1)+gq*x

def check():
    d=json.loads(Path(__file__).with_name("nodes-and-weights.json").read_text())
    rows, weights=d["nodes"],d["out"]
    assert len(set(map(tuple,rows)))==len(rows)==41 and len(weights)==5
    checks=0
    for k, ((c, w), m) in enumerate(zip(weights,(-2,3,-4,5,-6)),1):
        assert c!=0 and len(w)==len(rows)
        for i in range(6):
            for j in range(6-i):
                a=b=0
                for (x,y),t in zip(rows,w):
                    g,gx,gy=vals(x,y)
                    f=x**i*y**j; fx=i*x**max(i-1,0)*y**j; fy=j*x**i*y**max(j-1,0)
                    a+=t*(g*fy-gy*f); b+=t*(gx*f-g*fx)
                expect=c*(int(i==k and j==0)-m*int(i==j==0))
                assert (a,b)==(expect,0);checks+=2
    print(f"PASS: {len(rows)} nodes, 5 nonzero integer scales, {checks} exact monomial identities.")
if __name__=="__main__":check()
