import os
# T_Y for Nikulin quotients of the Fermat quartic via M = {t in T_X : t.x even for x in H^2(X)^sigma}
import itertools, sympy as sp
from sympy import Matrix
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'common.py')).read())
# Z-basis of NS(X) among lines
G48=Matrix(Gx)
B=[]
for i in range(48):
    T=B+[i]
    if G48.extract(T,T).rank()==len(T): B=T
    if len(B)==20: break
GB=G48.extract(B,B)
d=GB.det(); print('det of 20 chosen lines',d)
assert abs(d)==64, 'chosen lines are not a Z-basis; disc of NS is -64'
inv=GB.inv()
def coords(i): return inv*G48.extract(B,[i])   # line i in basis B
for i in range(48): assert all(c.is_integer for c in coords(i))
# discriminant group A = G^{-1}Z^20 / Z^20, dual vectors in basis coords: y = inv*z
from sympy.matrices.normalforms import smith_normal_form
print('SNF of Gram', [smith_normal_form(GB)[i,i] for i in range(20)][-3:])
def qform(y): return (y.T*GB*y)[0]
for name,M in reps.items():
    img=[]
    for L in lines:
        LM=(M*L.T).T
        img.append([j for j in range(48) if same(LM,lines[j])][0])
    S=Matrix.hstack(*[coords(img[i]) for i in B])   # action on basis coords
    assert S*S==sp.eye(20)
    # invariant sublattice of NS^vee: y = inv*z with S y = y  <=> (S-1) inv z = 0
    K=((S-sp.eye(20))*inv)
    # integer kernel of K
    ker=K.nullspace()
    den=[sp.ilcm(*[sp.fraction(c)[1] for c in v]) for v in ker]
    ker=[ (v*dd).applyfunc(sp.Integer) for v,dd in zip(ker,den)]
    # saturate the integer kernel: Z^20 ∩ span
    Kmat=Matrix.hstack(*ker)
    # saturation via solving: use HNF of the lattice of integer points in span -> use LLL-free approach: rational basis then project
    # integer points of span = kernel lattice; compute via sympy's nullspace over ZZ using Smith
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    Kz=DomainMatrix.from_Matrix((K*sp.ilcm(*[sp.fraction(c)[1] for c in K]))).convert_to(ZZ)
    # brute: lattice of z in Z^20 with K z = 0 -> compute via hermite on transpose trick
    import itertools
    # elements of A: reps y = inv*z mod Z^20; enumerate A via SNF generators
    # Simpler: A has order 64; enumerate z in a set of reps by searching e_i images
    reps_A={}
    for z in itertools.product(range(8),repeat=2):
        pass
    # generic approach: map invariant dual lattice to A and compute subgroup size
    # invariant dual = {inv*z : z in Z^20, K z = 0}; its image in A.
    # compute a Z-basis of {z in Z^20 : K z = 0} via sympy's integer nullspace of the integer matrix
    Ki=(K*sp.ilcm(*[sp.fraction(c)[1] for c in K])).applyfunc(sp.Integer)
    # integer kernel via Smith/Hermite: use column-style HNF of [Ki; I]
    aug=Matrix.vstack(Ki,sp.eye(20))
    # column operations to put Ki part in echelon form
    from sympy.matrices.normalforms import hermite_normal_form
    # Use transposed row reduction with unimodular tracking
    A_=Matrix.hstack(Ki.T, sp.eye(20))   # rows = e_j with their K-image
    # integer row reduction (simple Euclid) on first Ki.rows columns
    A_=A_.as_mutable(); rows=A_.shape[0]; ncol=Ki.shape[0]; r=0
    for c in range(ncol):
        while True:
            nz=[i for i in range(r,rows) if A_[i,c]!=0]
            if not nz: break
            p=min(nz,key=lambda i:abs(A_[i,c]))
            A_.row_swap(r,p)
            done=True
            for i in range(r+1,rows):
                if A_[i,c]!=0:
                    qq=A_[i,c]//A_[r,c]; A_[i,:]=A_[i,:]-qq*A_[r,:]
                    if A_[i,c]!=0: done=False
            if done: r+=1; break
    kerbasis=[A_[i,ncol:].T for i in range(r,rows)]
    for v in kerbasis: assert (Ki*v).is_zero_matrix
    ys=[inv*v for v in kerbasis]
    # image subgroup in A: generate
    def red(y): return tuple(sp.Rational(c)%1 for c in y)
    H={red(sp.zeros(20,1))}
    frontier=list(H)
    gens=[red(y) for y in ys]
    while frontier:
        new=[]
        for h in frontier:
            for g in gens:
                s=tuple((a+b)%1 for a,b in zip(h,g))
                if s not in H: H.add(s); new.append(s)
        frontier=new
    # values of q mod 1/2 on H
    qs=sorted(set(sp.Rational(qform(Matrix(h)))%sp.Rational(1,2) for h in H))
    print(name,'|H|=',len(H),'index in A:',64//len(H),'q mod 1/2 on H:',qs)
