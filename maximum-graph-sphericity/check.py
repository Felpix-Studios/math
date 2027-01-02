"""Optional exact checks of the scalar comparisons in Section 4. Requires SymPy."""
from sympy import Poly, Rational as Q, cancel, symbols

p, x, t = symbols("p x t")


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def identical(left, right, label):
    require(cancel(left - right) == 0, label)


def positive(expr, label):
    # A constant lower bound on 0 <= p <= 1/12.
    poly = Poly(cancel(expr), p, domain="QQ")
    bound = poly.nth(0) + sum(min(0, poly.nth(j)) * Q(1, 12)**j
                              for j in range(1, poly.degree()+1))
    require(bound > 0, label)


def nonnegative(expr, label):
    require(all(a >= 0 for a in Poly(cancel(expr), p, domain="QQ").all_coeffs()),
            label)


def quadratic(expr):
    a, b, c = Poly(cancel(expr), p, domain="QQ").all_coeffs()
    disc = 4*a*c - b*b
    require(a > 0 and disc > 0, (expr, disc))
    return int(a), int(disc)


d = 1/(2*p)
L, C, n = 2+p, 1+2*p, 2*d+1
v, a, A = 1+L/d, Q(7, 4), 4+22*p
alpha = Q(3, 2)+p+14*p*p
b, e = Q(17, 24)+Q(33, 16)*p, Q(4, 5)+2*p
T, D, H = 6-Q(99, 2)*p-109*p**2, Q(7, 15)+Q(39, 20)*p+5*p**2, Q(9, 8)+9*p


def F(u):
    return (u**2-1)**2-(A-2)*(u**2-1)


def phi0(r):
    return A-1-(A+r)**2/8


def phi1(r):
    return A-1-2*r**2-(A-2*r)**2/4


# Cubic trace and spectral tangent.
for j in range(1, 6):
    value = ((1-1/d**2)*L**2-3*L/d-3).subs(p, Q(1, 2*j))
    require(value < 0, j)
identical((1-4*p**2)*L**2-6*p*L-3, 1-8*p-21*p**2-16*p**3-4*p**4,
          "small dimensions")
w = 1+Q(5, 2)*p
gap = (a-w)**2*(a+2*w)
budget = d+L**3-3*w**2*(d+L)+2*d*w**3
identical(gap-budget, Q(7, 64)+Q(3, 8)*p+Q(569, 16)*p**2+49*p**3,
          "second cubic tangent")
positive(gap-budget, "seven quarters by the second tangent")
# Independent comparison by separating the largest term.
excess = a**3+(d+L-a)**3/(d-1)**2-d-L**3
positive(64*(1-2*p)**2*excess-2000*p**2, "seven quarters")
positive(A-3*v*v, "monotone ratio")
positive((alpha-a)*(a+2*v)-(3*v*v-A), "ratio at seven quarters")
tangent = F(v) + F(x).diff(x).subs(x, v)*(x-v)
identical(F(x)-tangent, (x-v)**2*(x*(x+2*v)+3*v**2-A), "quartic")
identical(F(L)-F(x), (L-x)*(L+x)*(L**2+x**2-A), "quartic secant")
identical(F(x).diff(x)+8, 4*(x-1)**2*(x+2)+2*(6-A)*x, "derivative")
E = F(L)+d*F(v)+alpha*(d+L**3-d*v**3)

# Row costs and the two endpoint comparisons.
row = (t-1)**2-(A-2)*(t-1)
identical(row+t*(t-x), phi0(x)+2*(t-(A+x)/4)**2, "row zero")
identical(row+2*x*(t-x), phi1(x)+(t-A/2+x)**2, "row one")
positive((b-p)**2-C*(1+p)/2, "disjoint matching")
positive(e-b, "interval order")
f = phi1(C*C)
nonnegative(T-E+n*f, "spectral bound")
slack = cancel(phi0(b*b)-f-D)
low = slack.subs(p, 0) + p*slack.diff(p).subs(p, 0)
nonnegative(low, "unmatched constant and linear")
positive((slack-low)/p**2, "unmatched remaining terms")
minor = Q(24, 10000)-Q(211, 1000)*p+8*p*p
nonnegative(b*D-H*(C-b)-minor, "lower endpoint")
quadratic(minor)
minor = Q(22, 1000)-Q(57, 100)*p+5*p*p
slack = cancel(e*(phi0(e*e)-f)-H*(C-e)-minor)
low = slack.subs(p, 0) + p*slack.diff(p).subs(p, 0)
nonnegative(low, "upper endpoint low terms")
positive((slack-low)/p**2, "upper endpoint high terms")
quadratic(minor)
identical(phi1(x*x)-f, (C*C-x*x)*(3*(C*C+x*x)-A), "row one ratio")
slack = Poly(e*(C+e)*(3*(C*C+e*e)-A)-H, p)
minor = sum(slack.nth(i)*p**i for i in range(3))
quadratic(minor)
nonnegative(slack.as_expr()-minor, "increasing ratio")

# Midpoint comparison and the final table.
table = []
for m in range(1, 12, 2):
    k = (m+1)//2
    gamma, M = p*k/(1-m*p), (n-m)/2
    identical(p*(1+2*gamma)*(M+x)/C, Q(1, 2) + (1+p)*p*x/(C*(1-m*p))
              + k*p*p/(C*(1-m*p)), "first radicand")
    R = 6*H*(1-m*p)/35-(k+Q(2, 5))*p*(T-m*D)-4*k*H*p**2/5
    cubic = Poly(R, p).nth(3)
    require(cubic > 0, m)
    table.append(quadratic(R-cubic*(p**3-p/300+Q(1, 13500))))
require(table == [(69, 15), (126, 3), (191, 13), (263, 59), (343, 131),
                  (431, 196)], table)
print("PASS. Exact scalar checks and all six discriminants.")
for m, pair in zip(range(1, 12, 2), table):
    print(m, *pair)

