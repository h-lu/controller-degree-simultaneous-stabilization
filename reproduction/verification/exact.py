"""Exact checks for the disk model. All coefficient lists are in ascending order."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def trim(values):
    p = list(values)
    while p and p[-1] == 0:
        p.pop()
    return p


def plus(p, q):
    out = [0] * max(len(p), len(q))
    for v in (p, q):
        for i, a in enumerate(v):
            out[i] += a
    return trim(out)


def times(p, q):
    out = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a * b
    return trim(out)


def power(p, n):
    out = [1]
    for _ in range(n):
        out = times(out, p)
    return out


def scale(p, a):
    return trim(a * x for x in p)


def radial(p, r):
    return trim(a * r**i for i, a in enumerate(p))


def value(p, x):
    result = 0
    for a in reversed(p):
        result = result * x + a
    return result


def divide_exact(p, q):
    """Divide in Q[z] and reject any nonzero remainder."""
    p, q = trim(p), trim(q)
    require(bool(q), "zero divisor")
    out = [0] * max(0, len(p) + 1 - len(q))
    while len(p) >= len(q):
        i = len(p) - len(q)
        out[i] = Q(p[-1], q[-1])
        p = plus(p, [0] * i + scale(q, -out[i]))
    require(not p, "nonzero remainder")
    return trim(out)


def primitive(p):
    p = trim(p)
    if not p:
        return []
    common = lcm(*(x.denominator for x in p))
    integers = [int(x * common) for x in p]
    divisor = gcd(*integers)
    return [a // divisor for a in integers]


def schur(p):
    """True precisely when p has no root in the closed unit disk."""
    a = primitive(p)
    while len(a) > 1:
        if abs(a[0]) <= abs(a[-1]):
            return False
        a = primitive([a[0] * x - a[-1] * y for x, y in zip(a, reversed(a))])
    return bool(a)


def positive_minors(matrix):
    """Bareiss elimination without pivoting. Stop at the first nonpositive minor."""
    a = [row[:] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                entry = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(entry, previous)
                require(remainder == 0, "inexact Bareiss division")
        previous = pivot
    return True


def continuous_coeffs(p, n):
    """Return (s+1)^n p((s-1)/(s+1)) in ascending powers of s."""
    require(len(trim(p)) <= n+1, "degree exceeds the clearing exponent")
    poly = []
    for i, a in enumerate(p):
        term = times(power([-1, 1], i), power([1, 1], n-i))
        poly = plus(poly, scale(term, a))
    return poly


def hurwitz(p):
    """Independent closed-disk test by a Cayley transform and Hurwitz determinants."""
    p = primitive(p)
    if not p or not sum(p):  # includes the point z=1, omitted by the transform
        return False
    n = len(p)-1
    poly = continuous_coeffs(p, n)
    require(len(poly) == n+1, "unexpected loss of degree")
    coeff = scale(poly, 1 if poly[-1] > 0 else -1)[::-1]
    matrix = [[coeff[2*j+1-i] if 0 <= 2*j+1-i <= n else 0
               for j in range(n)] for i in range(n)]
    return positive_minors(matrix)


def closed_disk(p):
    first = schur(p)
    require(first == hurwitz(p), "two exact root tests disagree")
    return first


def row_products(rows, y, x):
    return [plus(times(d, y), times(n, x)) for d, n in rows]


def row_certificate(rows, y, x, e):
    """Condition (1.1), also at trial radii where a plant may be improper."""
    tests = [closed_disk(p) for p in row_products(rows, y, x)]
    return all(tests) and value(y, e) != 0


def strict(rows, y, x, e):
    """Raw certificate for proper plants, with e=1 or e=0 in the disk model."""
    return row_certificate(rows, y, x, e) and all(value(d, e) != 0 for d, _ in rows)


def test_boundaries():
    checks = [
        ([], False), ([1], True), ([0, 1], False), ([1, -1], False),
        ([1, 1], False), ([1, 0, 1], False), ([4, 4, 1], True),
        (times([2, -1], [1, 0, 1]), False), ([2, -5, 2], False),
        ([10**50 + 1, -(10**50)], True), ([10**50, -(10**50 + 1)], False),
    ]
    for polynomial, expected in checks:
        require(closed_disk(polynomial) == expected, "boundary test failed")
    count = 0
    for coeff in product(range(-2, 3), repeat=5):
        closed_disk(coeff)
        count += 1
    # Each denominator is constant. The controller pole at e alone disqualifies it.
    rows = [([1], [i]) for i in (1, 2, 3)]
    for e in (0, 1):
        y = [-e, 1]
        x = [4]
        require(all(closed_disk(p) for p in row_products(rows, y, x)), "product failure")
        require(not strict(rows, y, x, e), "improper controller accepted")
        require(strict(rows, y, x, 1-e), "proper controller rejected")
    print(f"Closed disk: {len(checks)} specified answers and {count} paired polynomial tests.")
    print("Properness at e = 0 and e = 1: both distinctions verified.")


def symmetric_rows(beta):
    return [([1], []), ([-beta, 1], [0, 0, 1]), ([beta, 1], [0, 0, 1])]


def test_constant():
    """Enclose 4*pi^2/Gamma(1/4)^4 using rational integrations and tail bounds."""
    def atan_sum(d, n):
        return sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n+1))

    # Machin identity. Odd partial sums lie below the value, even above.
    pi_low = 16*atan_sum(5, 21) - 4*atan_sum(239, 20)
    pi_high = 16*atan_sum(5, 20) - 4*atan_sum(239, 21)
    # Gamma(1/4) = 4 integral_0^infinity exp(-x^4) dx. Integrate on [0,3].
    term, integral = Q(1), Q(0)
    for k in range(321):
        if k:
            term *= Q(-81, k)
        integral += 12*term/(4*k+1)
        if k == 319:
            gamma_low = integral
    gamma_high = integral + Q(4, 108*2**81)
    require(3 < pi_low < pi_high < 4, "pi enclosure")
    require(3 < gamma_low < gamma_high < 4, "gamma enclosure")
    low = 4*pi_low**2 / gamma_high**4
    high = 4*pi_high**2 / gamma_low**4
    require(Q(1, 5) < low < high < Q(1, 4), "density normalization")
    unit = 10**12
    a, b = int(unit*low), int(unit*high)+1
    require(b == a+1 and Q(a, unit) < low and high < Q(b, unit), "decimal enclosure")
    print(f"Density: {a}/10^12 < beta_* < {b}/10^12 (outward rational bounds).")


def regenerate_witness():
    """Construct the candidate by formal inversion and one [9/9] Pade solve."""
    n = 18

    def coefficients(parity):
        # Solution of 4(1-x^2)^2 y'' + (3+x^2)y = 0, leading term x^parity.
        v = [Q(1)]
        for i in range(n):
            k = 2*i+parity
            prev = v[-2] if i else 0
            v.append(((8*k*(k-1)-3)*v[-1] - (4*(k-2)*(k-3)+1)*prev) /
                     (4*(k+1)*(k+2)))
        return v

    even, odd = coefficients(0), coefficients(1)
    quotient = []
    for i in range(n+1):
        quotient.append(even[i] - sum(odd[i-j]*quotient[j] for j in range(i)))
    # The inverse of x*odd(x^2)/even(x^2) is x*series(x^2).
    series, current = [], [Q(1)]
    for k in range(1, 2*n+2):
        current = times(current, quotient)[:n+1]
        if k % 2:
            series.append(current[k//2]/k)
    # Solve for q_1,...,q_9 with q_0=1 and [t^k](q*series)=0 for k=10,...,18.
    system = [[series[k-j] for j in range(1, 10)] + [-series[k]]
              for k in range(10, 19)]
    for j in range(9):
        pivot = next(i for i in range(j, 9) if system[i][j])
        system[j], system[pivot] = system[pivot], system[j]
        system[j] = [x/system[j][j] for x in system[j]]
        for i in range(9):
            if i != j:
                system[i] = [a-system[i][j]*b for a, b in zip(system[i], system[j])]
    q = [Q(1)] + [row[-1] for row in system]
    p = times(q, series)[:10]
    require(not trim(times(q, series)[10:19]), "Pade matching")
    b = [round(2**15*c*3**(2*i)) for i, c in enumerate(q)]
    a = [round(2**15*c*3**(2*i+1)) for i, c in enumerate(p)]
    return b, a


def test_symmetric_pair():
    y, x = [2, 0, 1], [0, -1]
    for beta, answer in [(Q(2, 3), False), (Q(3, 4), True)]:
        rows = symmetric_rows(beta)
        require(strict(rows, y, x, 1) == answer, "symmetric boundary test")
        if not answer:
            _, left, right = row_products(rows, y, x)
            require(value(left, 1) == value(right, -1) == 0, "missing endpoints")
    print("Symmetric pair: degree-2 witness rejected at 2/3, accepted at 3/4.")

    # A fixed certificate, not a minimal-degree assertion.
    b = [32768, 101018, 119236, 83576, 66145, 52802, 25607, 10923, 6576, 1984]
    a = [98304, 81869, 107149, 103681, 36361, 41361, 16730, 13468, 447, 1264]
    require(regenerate_witness() == (b, a), "regenerated coefficients")
    print("Formal reversion and [9/9] Pade solve: both integer arrays regenerated.")
    y = [3*b[i//2] if i % 2 == 0 else 0 for i in range(19)]
    x = [a[(i+1)//2]-3*b[(i+1)//2] if i % 2 else 0 for i in range(18)]
    rows = symmetric_rows(Q(1, 3))
    u0, minus, plus_row = row_products(rows, y, x)
    require(u0 == y and len(y) == 19 and len(x) == 18, "column dimensions")
    for row, sign in [(minus, -1), (plus_row, 1)]:
        require(row[::2] == scale(b, sign) and row[1::2] == a, "even/odd product")
    require(strict(rows, y, x, 1), "integer certificate at 1/3")
    lengths = [max((abs(c)+1).bit_length() for c in p) for p in (y, x)]
    print("Symmetric pair at 1/3: degree at most 18, all three products strict.")
    print(f"Product degrees {[len(p)-1 for p in (u0, minus, plus_row)]}, "
          f"maximum bit lengths (Y,X) = {tuple(lengths)}.")

    # Verify the two substitutions at n+1 distinct points, without floating point.
    degree = 18
    for input_poly in (y, x):
        cont = continuous_coeffs(input_poly, degree)
        disc = list(reversed(input_poly + [0]*(degree+1-len(input_poly))))
        cap = (degree+1)*2**degree*max(map(abs, input_poly))
        require(max(map(abs, cont)) <= cap, "continuous-time coefficient growth")
        for i in range(1, degree+2):
            require(value(cont, i) == (i+1)**degree * value(input_poly, Q(i-1, i+1)),
                    "continuous-time substitution")
            require(value(disc, i) == i**degree * value(input_poly, Q(1, i)),
                    "discrete-time substitution")
    print("Two changes of variable: column identities at 19 points and coefficient cap verified.")


def test_boundary_collision():
    # Section 2.5. At r=1 the second product for a stable K normalized by Y=1
    # takes opposite endpoint signs. Inside this radius a constant K works.
    source = [([1], []), ([0, 1], [-1, 0, 1]), ([2, 1], [-1, 0, 1])]
    for endpoint in (-1, 1):
        d, n = source[1]
        require(value(d, endpoint) == endpoint and value(n, endpoint) == 0,
                "sign conflict")
    # Before contraction the products of (1-z^2,-2) are zero-free on
    # the open disk, but have endpoint zeros on the closed disk.
    y0, x0 = [1, 0, -1], [-2]
    products = row_products(source, y0, x0)
    require(products == [y0, times(y0, [2, 1]), times(y0, [4, 1])], "open products")
    require(not row_certificate(source, y0, x0, 1), "endpoint zeros accepted")
    for k in (1, 2, 10, 40, 160):
        r = 1-Q(1, 2**k)
        rows = [(radial(d, r), radial(n, r)) for d, n in source]
        y, x = [1], [-2/(1-r*r)]
        u1, u2, u3 = row_products(rows, y, x)
        require(u1 == [1] and u3 == plus([2], u2), "linear relation")
        require(u2[0]-sum(abs(c) for c in u2[1:]) == 2-r, "real-part bound")
        require(strict(rows, y, x, 1), "constant controller with boundary collision")
        # Clear 1-r^2 with r=(n-1)/n. Reversing the sign of the entire
        # column keeps the controller and reverses the three signs at zero.
        n = 2**k
        for sign in (-1, 1):
            yy, xx = [sign*(2*n-1)], [-sign*2*n*n]
            require(Q(xx[0], yy[0]) == x[0], "different controller")
            require(max((abs(c)+1).bit_length() for c in yy+xx) <= 2*k+2, "bit bound")
            require(row_certificate(rows, yy, xx, 1), "integer contraction")
            require(all(sign*p[0] > 0 for p in row_products(rows, yy, xx)), "wrong signs")
    print("Section 2.5: endpoint conflict and five exact contractions through 1 - 2^-160.")
    print("Proposition 3.2: open products, endpoint zeros and ten signed integer columns.")


def test_trial_radius():
    # At r=beta=1/3 the minus row of (V^beta)_r has d(1)=0.
    r = Q(1, 3)
    rows = [(radial(d, r), radial(n, r)) for d, n in symmetric_rows(r)]
    y, x = [2, 0, 1], [0, -3]
    require(value(rows[1][0], 1) == 0, "trial row is proper")
    require(row_products(rows, y, x) == [y, scale([-2, 2, -1], r), scale([2, 2, 1], r)],
            "trial products")
    require(row_certificate(rows, y, x, 1), "trial row certificate")
    require(not strict(rows, y, x, 1), "improper plant accepted")
    print("Theorem 1.3: (1.1) passes for the trial rows at r = beta = 1/3 with d_2(1) = 0.")


def test_moving_rows():
    for p in range(3, 9):
        rows = []
        for j in range(1, p+1):
            d = [1, j-1]
            if p >= 4 and j == p:
                d += [Q(1, 100)]
            r = Q(1, 2*p)
            rows.append((radial(d, r), [0, r]))
        require(strict(rows, [1], [], 1), "moving family")
    print("Example 2.4: K = 0 checked at R = 1/(2p) for p = 3,...,8.")


def test_interpolation():
    # Blaschke product P/Q with repeated nodes, applied to 1/(b-z).
    nodes = [Q(-2, 3), Q(-2, 3), Q(1, 4), Q(1, 4), Q(1, 4), Q(0)]
    p, q = [1], [1]
    for a in nodes:
        p, q = times(p, [-a, 1]), times(q, [1, -a])
    require(closed_disk(q), "interpolant denominator")
    for b in [Q(6, 5), Q(3, 2)]:
        c = Q(value(q, b), value(p, b))
        numerator = divide_exact(plus(q, scale(p, -c)), [b, -1])
        require(len(numerator) <= len(nodes), "interpolation degree")
        residual = plus(q, scale(times(numerator, [b, -1]), -1))
        require(residual == scale(p, c), "interpolation residual")
        for a in nodes:
            residual = divide_exact(residual, [-a, 1])
        require(residual == [c], "interpolation multiplicity")
    print("Common denominator: two rational inputs, all six Hermite conditions verified.")


def main():
    test_boundaries()
    test_constant()
    test_symmetric_pair()
    test_boundary_collision()
    test_trial_radius()
    test_moving_rows()
    test_interpolation()
    print("Exact certificate checks passed.")


if __name__ == "__main__":
    main()
