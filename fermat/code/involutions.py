# Involutions in the projective automorphism group of the Fermat quartic
import itertools, sympy as sp
from collections import defaultdict
I=sp.I
x=sp.symbols('x0:4'); F=sum(v**4 for v in x)
perms=list(itertools.permutations(range(4)))
def norm(p,e): return (tuple(p),tuple((a-e[0])%4 for a in e))
G=set(norm(p,e) for p in perms for e in itertools.product(range(4),repeat=4))
assert len(G)==1536
def mul(g,h):
    p1,e1=g;p2,e2=h
    q=[p2[p1[i]] for i in range(4)]; e=[e1[i]+e2[p1[i]] for i in range(4)]
    return norm(q,e)
def inv(g):
    for h in G:
        if mul(g,h)==ID: return h
ID=norm(range(4),(0,0,0,0))
def mat(g):
    p,e=g; M=sp.zeros(4)
    for i in range(4): M[i,p[i]]=I**e[i]
    return M
invols=[g for g in G if g!=ID and mul(g,g)==ID]
print('involutions',len(invols))
# conjugacy classes
INV={g:inv(g) for g in G}
classes=[];seen=set()
for g in invols:
    if g in seen: continue
    cl={mul(mul(h,g),INV[h]) for h in G}; seen|=cl; classes.append(sorted(cl))
print('classes',len(classes),[len(c) for c in classes])
t=sp.symbols('t0:3')
def analyse(g):
    M=mat(g)
    xs=sp.Matrix(x); Fm=sp.expand(F.subs(dict(zip(x,list(M*xs))),simultaneous=True))
    lam=sp.simplify(Fm/F); assert lam.free_symbols==set()
    symp=sp.simplify(M.det()/lam)
    res=[]
    for ev,mult,vecs in M.eigenvects():
        B=sp.Matrix.hstack(*vecs); k=B.shape[1]
        pt=B*sp.Matrix(t[:k]); G_=sp.expand(F.subs(dict(zip(x,list(pt))),simultaneous=True))
        if k==1:
            res.append(('pt', G_==0))
        elif k==2:
            if G_==0: res.append(('line_in_X',))
            else:
                P=sp.Poly(G_.subs(t[1],1),t[0]); d=P.degree()
                sq=sp.Poly(sp.sqf_part(P.as_expr()),t[0]).degree()+(4-d>0)
                res.append(('line_pts',sq))
        else:
            res.append(('plane',k))
    return symp,res
summary=[]
for c in classes:
    g=c[0]; s,r=analyse(g)
    chi=0;desc=[]
    for item in r:
        if item[0]=='pt': chi+=int(item[1]); desc.append('point on X' if item[1] else 'point off X')
        elif item[0]=='line_in_X': chi+=2; desc.append('line in X')
        elif item[0]=='line_pts': chi+=item[1]; desc.append(f'line meeting X in {item[1]} pts')
        else: chi+=-4; desc.append('plane section: plane quartic curve')
    print(len(c),'symp' if s==1 else 'nonsymp',chi,desc,g)
    summary.append((len(c),s,chi,desc))
