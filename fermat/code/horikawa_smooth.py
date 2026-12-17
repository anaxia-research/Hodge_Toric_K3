import sympy as sp
x,y=sp.symbols('x y')
for c in [1,3]:
    f=(x**4+1)*(y**4+1)+c*x**2*y**2
    G=sp.groebner([f,sp.diff(f,x),sp.diff(f,y)],x,y,order='lex')
    print(c,'affine sing ideal:',list(G))
    # charts at infinity: x=1/u, y=1/v etc.
    u,v=sp.symbols('u v')
    for sub,vars_ in [({x:1/u},(u,y)),({y:1/v},(x,v)),({x:1/u,y:1/v},(u,v))]:
        g=sp.together(f.subs(sub)); g=sp.numer(g); g=sp.expand(g)
        G=sp.groebner([g]+[sp.diff(g,w) for w in vars_],*vars_,order='lex')
        print('  chart',vars_,list(G)[:1])
