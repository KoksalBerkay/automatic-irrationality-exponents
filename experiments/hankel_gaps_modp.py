"""Linear-complexity profiles (Berlekamp-Massey) of integer sequences modulo the prime 2^61-1.

The jumps of the profile are the indices of nonzero Hankel determinants modulo p. A Hankel
determinant that is nonzero mod p is nonzero over Q, so the largest jump mod p bounds the
largest Pade gap over Q from above. Usage: python3 hankel_gaps_modp.py [length]
"""
import sys, math
P = (1<<61)-1
def bm(s):
    # Berlekamp-Massey mod P; returns list of linear complexity jumps (n, L)
    C=[1];B=[1];L=0;m=1;b=1;jumps=[]
    for n in range(len(s)):
        d=s[n]
        for i in range(1,L+1): d=(d+C[i]*s[n-i])%P
        if d==0: m+=1; continue
        T=C[:]; coef=d*pow(b,P-2,P)%P
        if len(C)<len(B)+m: C+= [0]*(len(B)+m-len(C))
        for i in range(len(B)): C[i+m]=(C[i+m]-coef*B[i])%P
        if 2*L<=n:
            L=n+1-L; B=T; b=d; m=1; jumps.append((n,L))
        else: m+=1
    return jumps
def report(name, s):
    j=bm(s); Ls=[L for _,L in j]
    ratios=[Ls[i+1]/Ls[i] for i in range(len(Ls)-1) if Ls[i]>=20]
    gaps=[Ls[i+1]-Ls[i] for i in range(len(Ls)-1)]
    print(f"{name:28s} M={len(s)} final L={Ls[-1] if Ls else 0} maxratio(L>=20)={max(ratios) if ratios else None:.4} maxgap={max(gaps) if gaps else None} lastjumps={Ls[-6:]}")
M=int(sys.argv[1]) if len(sys.argv)>1 else 3000
cubes=set(n**3 for n in range(200)); sq=set(n*n for n in range(2000))
report("cubes", [1 if k in cubes else 0 for k in range(M)])
report("squares", [1 if k in sq else 0 for k in range(M)])
report("n^2+n (triangular*2)", [1 if k in set(n*n+n for n in range(2000)) else 0 for k in range(M)])
report("floor(n^1.5)", [1 if k in set(int(n**1.5) for n in range(5000)) else 0 for k in range(M)])
report("2^n", [1 if k in set(2**n for n in range(30)) else 0 for k in range(M)])
report("2^n+3^n supports", [ (1 if k in set(2**n for n in range(30)) else 0)+(1 if k in set(3**n for n in range(30)) else 0) for k in range(M)])
tm=[bin(k).count('1')%2 for k in range(M)]
report("Thue-Morse 0/1", tm)
rs=[(bin(k).count('11') ) for k in range(M)]
def rsv(k):
    c=0;x=k
    while x: 
        if x&3==3: c+=1
        x>>=1
    return c%2
report("Rudin-Shapiro 0/1",[rsv(k) for k in range(M)])
def bs(k):
    # Baum-Sweet: 1 if no block of odd length of 0s in binary
    if k==0: return 1
    s=bin(k)[2:]; import re
    return 0 if any(len(z)%2 for z in re.findall('0+',s)) else 1
report("Baum-Sweet",[bs(k) for k in range(M)])
def pf(k):
    k+=1
    while k%2==0: k//=2
    return 1 if k%4==1 else 0
report("paperfolding 0/1",[pf(k) for k in range(M)])
def pd(k):
    k+=1;v=0
    while k%2==0: k//=2; v+=1
    return v%2
report("period-doubling",[pd(k) for k in range(M)])
def s_k(n, k):
    t = 0
    while n: t += n % k; n //= k
    return t
report("char{3^n}", [1 if k in set(3**n for n in range(20)) else 0 for k in range(M)])
report("s_6(n) mod 2", [s_k(k, 6) % 2 for k in range(M)])
report("s_10(n) mod 2", [s_k(k, 10) % 2 for k in range(M)])
from decimal import Decimal, getcontext
getcontext().prec=M+50
x=Decimal(2).sqrt()-1
d=[];
for i in range(M):
    x*=2; t=int(x); d.append(t); x-=t
report("sqrt2 binary digits", d)
