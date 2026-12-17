import sympy as sp
t,a=sp.symbols('t a')
def jq(P):
    # j-invariant of y^2 = quartic in a
    P=sp.Poly(sp.expand(P),a); c=[P.coeff_monomial(a**k) for k in range(4,-1,-1)]
    A,B,C,D,E=c
    I_=12*A*E-3*B*D+C**2
    J=72*A*C*E+9*B*C*D-27*A*D**2-27*E*B**2-2*C**3
    return sp.factor(sp.simplify(1728*4*I_**3/(4*I_**3-J**2)))
q=t**4+1
print('C3', jq(a**4-q**2))
print('C4', jq((a**2-6*t**2*a+8*q)*(a**2-6*a-8*q)))
p=1-t**4  # v=1, x0=t
c1=sp.sqrt(8)/(2*sp.I)
print('C5', jq((a**2+p)*(c1*(a**2-p)-3*a)))

def IJ(P):
    P=sp.Poly(sp.expand(P),a); A,B,C,D,E=[P.coeff_monomial(a**k) for k in range(4,-1,-1)]
    return sp.factor(sp.expand(12*A*E-3*B*D+C**2)), sp.factor(sp.expand(72*A*C*E+9*B*C*D-27*A*D**2-27*E*B**2-2*C**3))
c1=sp.sqrt(8)/(2*sp.I)
p=1-t**4
print('C3',IJ(a**4-(t**4+1)**2))
print('C5',IJ((a**2+p)*(c1*(a**2-p)-3*a)))
q=t**4+1
print('C4',IJ((a**2-6*t**2*a+8*q)*(a**2-6*a-8*q)))
