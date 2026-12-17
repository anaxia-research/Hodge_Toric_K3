import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'common.py')).read())
I=sp.I

reps={'C3 diag(1,1,-1,-1)':Matrix([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]),
      'C4 (x1,x0,x3,x2)':Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]),
      'C5 (x0,-x1,x3,x2)':Matrix([[1,0,0,0],[0,-1,0,0],[0,0,0,1],[0,0,1,0]])}

for name,M in reps.items():
    pts=[]
    for ev,mult,vecs in M.eigenvects():
        P=Matrix.hstack(*vecs); s,t=sp.symbols('s t')
        f=sp.expand(sum(c**4 for c in (P*Matrix([s,1]))))
        for rt in sp.roots(sp.Poly(f,s)).keys(): pts.append(P*Matrix([rt,1]))
    img=[[j for j in range(n) if same((M*L.T).T,lines[j])][0] for L in lines]
    on=[[onl(p,L) for p in pts] for L in lines]
    def dot(i,j): return Gx[i][j]-sum(1 for k in range(8) if on[i][k] and on[j][k])
    gens=n+8; G=[[0]*gens for _ in range(gens)]
    for i in range(n):
        for j in range(n): G[i][j]=dot(i,j)+dot(img[i],j)
        for k in range(8):
            v=int(on[i][k])+int(on[img[i]][k]); G[i][n+k]=v; G[n+k][i]=v
    for k in range(8): G[n+k][n+k]=-2
    G=Matrix(G)
    for i in range(n):
        if img[i]==i:
            G[i,:]=G[i,:]/2; G[:,i]=G[:,i]/2
    Nh=sum((G[:,n+k] for k in range(8)),sp.zeros(gens,1))/2
    nn=(sum((Nh[n+k] for k in range(8)),0))/2
    G=G.row_join(Nh).col_join(Nh.T.row_join(Matrix([[nn]])))
    gens=gens+1
    G=[[G[a,b] for b in range(gens)] for a in range(gens)]
    print('   invariant lines',sum(1 for i in range(n) if img[i]==i))
    Gm=Matrix(G); print(name,'rank',Gm.rank(),'sym',Gm==Gm.T, 'pts per line',sorted(set(sum(o) for o in on)))
    from sympy.matrices.normalforms import smith_normal_form
    Bi=[]
    for i in range(gens):
        T=Bi+[i]
        if Gm.extract(T,list(range(gens))).rank()==len(T): Bi=T
        if len(Bi)==20: break
    GB=Gm.extract(Bi,Bi); iv=GB.inv()
    C=Matrix.hstack(*[iv*Gm.extract(Bi,[k]) for k in range(gens)]).T
    # consistency: C*GB*C^T == Gm
    Dif=C*GB*C.T-Gm; print("   maxdiff",max(abs(x) for x in Dif), len(Bi))
    den=sp.ilcm(*[sp.fraction(c)[1] for c in C])
    D=(C*den).applyfunc(lambda e: sp.Integer(e))
    S=smith_normal_form(D)
    prod=1
    for i in range(20): prod*=S[i,i]
    print('   disc(Lambda_Y)=',GB.det()*(sp.Rational(prod,den**20))**2)
