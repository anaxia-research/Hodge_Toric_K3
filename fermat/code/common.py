# Neron-Severi lattices of the Fermat quartic X and of the resolved quotients Y = X/sigma
# for the three conjugacy classes of symplectic involutions in the projective group.
import itertools, sympy as sp
from sympy import Matrix, Rational
z8=sp.exp(sp.I*sp.pi/4)
roots=[sp.nsimplify(z8**k) for k in (1,3,5,7)]   # zeta^4 = -1
pairings=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
lines=[]
for (a,b),(c,d) in pairings:
    for z1 in roots:
        for z2 in roots:
            v1=[0]*4; v1[a]=z1; v1[b]=1
            v2=[0]*4; v2[c]=z2; v2[d]=1
            lines.append(Matrix([v1,v2]))
assert len(lines)==48
def F(v): return sp.simplify(sum(c**4 for c in v))
for L in lines:
    s,t=sp.symbols('s t'); p=s*L[0,:]+t*L[1,:]; assert sp.expand(sum(c**4 for c in p))==0
def same(L1,L2): return Matrix.vstack(L1,L2).rank(simplify=True)==2
def meet(L1,L2): return Matrix.vstack(L1,L2).rank(simplify=True)<=3
def onl(p,L): return Matrix.vstack(L,p.T).rank(simplify=True)==2
n=48
Gx=[[(-2 if i==j else (1 if meet(lines[i],lines[j]) else 0)) for j in range(n)] for i in range(n)]

I=sp.I
reps={'C3 diag(1,1,-1,-1)':Matrix([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]),
      'C4 (x1,x0,x3,x2)':Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]),
      'C5 (x0,-x1,x3,x2)':Matrix([[1,0,0,0],[0,-1,0,0],[0,0,0,1],[0,0,1,0]])}
