"""Exact arithmetic companion to M15 central-slope optimal remainders.
No floating point is used in the assertions. Analytic justification: accompanying proof.
"""
from fractions import Fraction as F
from math import factorial, comb, isqrt
from functools import lru_cache

P, T = 30, 2048
B = [F(1)]
for m in range(1, 101):
    B.append(-sum(F(comb(m+1,k))*B[k] for k in range(m))/(m+1))
beta = {l: abs(B[2*l])*F(2**(2*l),2*l*factorial(2*l)) for l in range(2,51)}
assert beta[2] == F(1,180)
lam = {l: 6**l*beta[l] for l in beta}
@lru_cache(None)
def G(r):
    return F(factorial(2*r+1),4**r*factorial(r))
p = [{0:F(1)}]
for j in range(1,P+1):
    q = {}
    for k in range(1,j+1):
        for r,v in p[j-k].items():
            q[r+k+1] = q.get(r+k+1,F(0))-F(k,j)*lam[k+1]*v
    p.append(q)
c = [sum(v*G(r) for r,v in q.items()) for q in p]
def binom(a,m):
    z=F(1)
    for i in range(m):
        z *= (a-i)/(i+1)
    return z
def coeff(j,b,a):
    return sum(c[k]*binom(-a-k,j-k)*b**(j-k) for k in range(j+1))
d=[coeff(j,2,F(3,2)) for j in range(P+1)]
e=[coeff(j,3,F(5,2)) for j in range(P+1)]
assert c[:4] == [1,F(-3,4),F(29,160),F(351,3200)]
assert d[:3] == [1,F(-15,4),F(1829,160)]
assert e[:4] == [1,F(-33,4),F(7589,160),F(-744579,3200)]
# f(1) upper bound: zeta(2l)<2 and pi>3.
U=sum(beta.values())+F(2,8*9**50)
poly={0:F(1)}
A=F(0)
for k in range(1,P+1):
    nxt={}
    for i,v in poly.items():
        for l,b in beta.items():
            if i+l<P+k:
                nxt[i+l]=nxt.get(i+l,F(0))+v*b
    poly=nxt
    tail=U**k-sum(poly.values())
    assert tail>0
    A+=tail*6**(P+k)*G(P+k)/factorial(k)
D=F(5)+sum(abs(v)*G(r)*2**(r+2)/T**j
            for j,q in enumerate(p[:P]) for r,v in q.items())
C,L=5*10**37,10
assert D<L
for a,b,alpha in [(d,2,F(3,2)),(e,3,F(5,2))]:
    H=sum(abs(c[k])*abs(binom(-alpha-k,P-k))*b**(P-k)
          for k in range(P))
    assert A+H<C
    for j in range(1,22):
        assert a[j]*a[j-1]<0
        err=sum(abs(a[k])/T**(k-j) for k in range(j+1,P))
        err+=F(C,T**(P-j))+F(L*factorial(170)*12**170,T**(170-j))
        assert err<abs(a[j]),(b,j)
print("42/42 tail inequalities, both analytic constants verified exactly")
# Machin pi enclosure, exact alternating rational sums.
def atan_bounds(q,m=100):
    s=sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(m))
    t=s+F((-1)**m,(2*m+1)*q**(2*m+1))
    return min(s,t),max(s,t)
a,b=atan_bounds(5)
u,v=atan_bounds(239)
pl,ph=16*a-4*v,16*b-4*u
assert 3<pl<ph<4
S=10**120
row=[1]
fact=1
best={(b,j):None for b in (0,1) for j in range(1,21)}
others={k:F(0) for k in best}
fail={k:[] for k in best}
wrong={k:[] for k in best}
count=0
for n in range(2,T):
    row=[(k+1)*(row[k] if k<len(row) else 0)+
         (n-k)*(row[k-1] if k else 0) for k in range(n)]
    fact*=n
    if n<3:
        continue
    N=n+1
    m=n//2
    parity=n%2
    a=d if parity else e
    diff=row[m]-row[m-1] if parity else row[m-1]-row[m-2]
    slope=F(N*diff,fact)
    assert slope>0
    r=slope*slope*F(N,216 if parity else 864)
    x,y=r*pl*S*S,r*ph*S*S
    lo=F(isqrt(x.numerator//x.denominator),S)
    hi=F(isqrt(y.numerator//y.denominator)+1,S)
    pol=F(1)
    for j in range(1,21):
        powN=N**j
        l,h=(lo-pol)*powN/a[j],(hi-pol)*powN/a[j]
        l,h=min(l,h),max(l,h)
        k=parity,j
        if l>1 or h<0:
            fail[k].append(n)
        else:
            assert 0<l<=h<1,(n,j)
        if h<0:
            wrong[k].append(n)
            l,h=-h,-l
        assert l>0
        old=best[k]
        if old is None or l>old[1]:
            if old is not None:
                others[k]=max(others[k],old[2])
            best[k]=(n,l,h)
        else:
            others[k]=max(others[k],h)
        pol+=a[j]/powN
        count+=1
assert count==40900
odd=[None]*9+[7,7,7,9,9,9,11,11,11,13,13]
even=[None]*17+[12,12,12]
for parity,expected in [(1,odd),(0,even)]:
    for j,n0 in enumerate(expected,1):
        k=parity,j
        n,l,h=best[k]
        if n0 is None:
            assert max(h,others[k])<1
        else:
            assert n==n0 and l>1 and l>others[k],(parity,j,n)
        print("parity",parity,"J",j,"maximizer",n0 or "infinity",
              "envelope failures",len(fail[k]),"wrong signs",len(wrong[k]))
assert fail[1,10]==[5,7,9,11]
print("40900 exact finite comparisons; all 40 optimal constants identified")
