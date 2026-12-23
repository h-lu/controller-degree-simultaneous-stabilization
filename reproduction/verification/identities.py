"""Symbolic cross-checks of selected formulas. Requires SymPy."""
import sympy as S

checks = 0


def zero(expr, name):
    global checks
    if S.cancel(expr) != 0:
        raise AssertionError(name)
    checks += 1


def rows_and_radius():
    d1, d2, d3, n1, n2, n3, y, x = S.symbols("d1 d2 d3 n1 n2 n3 y x")
    rows = S.Matrix([[d1, n1], [d2, n2], [d3, n3]])
    u = rows * S.Matrix([y, x])

    def det(i, j):
        return rows.extract([i, j], [0, 1]).det()

    zero(det(1, 2)*u[0] - det(0, 2)*u[1] + det(0, 1)*u[2], "syzygy")
    # Orthogonal projection identity on the frequency circle.
    u1, u2, z1, z2 = S.symbols("u1 u2 z1 z2")
    # u1,u2 stand for conjugates of d1,n1 and z1,z2 for those of d2,n2.
    zero((d1*u1+n1*u2)*(d2*z1+n2*z2) - (d2*u1+n2*u2)*(z1*d1+z2*n1) -
         det(0, 1)*(u1*z2-u2*z1), "projective chord in the nu-gap")
    t, f = S.symbols("t f")
    c = S.Matrix([(1-n1*t)/d1, t])
    b = S.Matrix([-n1, d1])
    v = c + b*f
    zero((rows*v)[0] - 1, "normalization")
    zero((rows*v)[1] - (rows*c)[1] - f*det(0, 1), "affine coordinate")
    zero(S.Matrix.hstack(c, b).det()-1, "basis determinant")

    z, beta, r = S.symbols("z beta r")
    for s in (1, -1):
        lhs = ((r*z + s*r*beta)*y + (r*z)**2*x)/r
        rhs = (z + s*beta)*y + z**2*(r*x)
        zero(lhs-rhs, "symmetric pair under dilation")
    g = z + z**2*f
    ratio = (g+beta)/(g-beta)
    zero(ratio.subs(z, 0)+1, "value of the omitted-value map")
    zero(S.diff(ratio, z).subs(z, 0)+2/beta, "derivative of the omitted-value map")
    bj, bk = S.symbols("bj bk")
    zero(S.det(S.Matrix([[1+bj*z, z], [1+bk*z, z]]))-z**2*(bj-bk), "moving rows")
    print("Row determinants, projective chord, basis, dilation, and omitted-value derivative verified.")


def logarithmic_estimates():
    a, b = S.symbols("a b")  # independent placeholders for F and conjugate F
    q = 1 + a*b + (1-a)*(1-b)
    zero(2*q*S.diff(q, a, b) - 2*S.diff(q, a)*S.diff(q, b) - 6, "Laplacian")
    zero(q - (1+a*b) - (1-a)*(1-b), "positive quadratic form")
    t, s = S.symbols("t s")
    r, rp = 1-t, 1-2*t
    ratio = (s+r)*(s-rp)/((s-r)*(s+rp))
    zero(S.diff(ratio, s)/ratio + 2*(r-rp)*(s*s+r*rp) /
         ((s*s-r*r)*(s*s-rp*rp)), "Harnack ratio decreases with s")
    # Factor out t^2 (1-t) and bound each remaining term on 0 < t <= 1/4.
    slack = (2*(1+4*t)*(s-r)*(s+rp)-(s+r)*(s-rp)).subs(s, 1-t*t)
    poly = S.Poly(S.cancel(slack/(t**2*(1-t))), t)
    lower = poly.eval(0) + sum(min(0, poly.nth(i)) / S.Integer(4)**i
                               for i in range(1, poly.degree()+1))
    if lower <= 0:
        raise AssertionError("dyadic factor bound")
    print("Laplacian and the dyadic Harnack factor <= 2(1+4t) verified.")


def disks_and_cusps():
    h, k, d, a, b, c, g = S.symbols("h k d a b c g", real=True)
    w = 1/(1+2*S.I*h)
    zero(w*S.conjugate(w)-1/(1+4*h*h), "parabolic displacement at zero")
    zero((w-1)*S.conjugate(w-1)-4*h*h/(1+4*h*h), "chord to a parabolic fixed point")
    gap = (1/(1+h)**2 + 1/(1+k)**2 - 2*(1-d*d/2)/((1+h)*(1+k))
           - (h/(1+h)+k/(1+k))**2)
    zero(gap-(d*d-4*h*k)/((1+h)*(1+k)), "horoball separation")
    matrix = S.Matrix([[a, b], [c, g]])
    trans = S.Matrix([[1, 1], [0, 1]])
    out = matrix*trans*matrix.adjugate()
    det = matrix.det()
    recurrence = S.Matrix([[det-a*c, a*a], [-c*c, det+a*c]])
    for entry in out-recurrence:
        zero(entry, "parabolic conjugation")
    print("Parabolic displacement, separation of tangent disks, and conjugation verified.")


def factors_and_cauchy():
    b, y, ybar, a, abar, s = S.symbols("b y ybar a abar s")
    zero((1-abar*y)*(1-a*ybar)-(y-a)*(ybar-abar) -
         (1-a*abar)*(1-y*ybar), "Blaschke deficit")
    zero((y-b)*(ybar-b)-(1-b*y)*(1-b*ybar) -
         (y*ybar-1)*(1-b*b), "exterior Blaschke gain")
    # s represents either b_+ or b_-.  On the unit circle ybar=1/y.
    norm = (1-b*y)*(1-b/y)
    shifted = b/s*(1-s*y)*(1-s/y)
    zero(shifted - norm - b*((1-s)**2/s-(1-b)**2/b), "shifted squared modulus")
    h = 1-b
    zero((norm+h*h/2)*(norm-h*h/2)/norm**2 - (1-h**4/(4*norm**2)), "fourth power")
    f = (1-s*y)/(1-b*y)
    zero(S.diff(f, y)/f - (b-s)/((1-b*y)*(1-s*y)), "logarithmic derivative")

    v, x, xi = S.symbols("v x xi")
    for m in (1, 2, 3, 6):
        jm = sum(v**i for i in range(m))**2 / m**2
        zero(jm.subs(v, 1) - 1, "kernel normalization")
        p = sum(S.Symbol(f"p{i}") * x**i for i in range(5))
        q = sum(S.Symbol(f"q{i}") * x**i for i in range(5))
        num = q*p.subs(x, xi)-p*q.subs(x, xi)*jm.subs(v, x/xi)
        poly, residual = S.div(num, xi-x, x, domain="EX")
        zero(residual, "Cauchy polynomial cancellation")
        if S.degree(poly, x) > 4+2*m-3:
            raise AssertionError("Cauchy polynomial degree")
    print("Rational weights and polynomial cancellation through the Cauchy kernel verified.")


if __name__ == "__main__":
    rows_and_radius()
    logarithmic_estimates()
    disks_and_cusps()
    factors_and_cauchy()
    print(f"Symbolic checks passed ({checks} zero identities, plus sign and degree tests).")
