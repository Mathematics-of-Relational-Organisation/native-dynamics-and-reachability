"""Reproduce the finite examples in Volume III with the Python standard library."""
from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import acos, asin, atan2, atanh, cos, log, log10, pi, sin, sqrt, tanh


def close(a, b, tolerance=1e-12):
    if abs(a - b) > tolerance:
        raise AssertionError((a, b))


def matrix(d, entry):
    return [[entry(i, j) for j in range(d)] for i in range(d)]


def multiply(a, b):
    return matrix(len(a), lambda i, j: sum(a[i][k]*b[k][j] for k in range(len(a))))


def combine(*terms):
    return matrix(len(terms[0][1]), lambda i, j: sum(x*a[i][j] for x, a in terms))


def bracket(a, b):
    return combine((1j, multiply(a, b)), (-1j, multiply(b, a)))


def reading(rho, effect):
    d = range(len(rho))
    return sum(rho[i][j]*effect[j][i] for i in d for j in d)


def marginals(amplitudes):
    for a in (amplitudes, list(zip(*amplitudes))):
        rho = matrix(2, lambda i, j: sum(x*y.conjugate() for x, y in zip(a[i], a[j])))
        close(rho[0][0] + rho[1][1], 1)
        yield rho


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def bloch(rho):
    return (2*rho[0][1].real, -2*rho[0][1].imag, (rho[0][0]-rho[1][1]).real)


def rank_opening():
    # Example 2.2a. Rotate to the Z or G basis and recompute the weights at each act.
    def rotate(psi, angle):
        x, y = psi
        c, s = cos(angle), sin(angle)
        return c*x+s*y, -s*x+c*y

    def evolve(time, steps, axes):
        h = time/steps
        psi = (1, 0)
        for _ in range(steps):
            for angle in axes:
                amplitudes = rotate(psi, angle)
                w = [z*exp(1j*h*log(abs(z)**2)) if z else 0 for z in amplitudes]
                psi = rotate(w, -angle)
        close(sum(abs(z)**2 for z in psi), 1)
        return psi

    def total_entropy(psi):
        return -sum(abs(z)**2*log(abs(z)**2) for angle in (0, pi/8)
                    for z in rotate(psi, angle) if z)

    b = atanh(1/sqrt(2))
    for axes in ((0, pi/8), (pi/8, 0)):
        for t in (-5e-4, 5e-4):
            x, y = evolve(t, 1024, axes)
            close((y*x.conjugate()/t).imag, b/sqrt(2), 1e-5)
            close(abs(y)**2/t**2, b*b/2, 3e-6)
        # Finite alternating words approximate the simultaneous conserved cost.
        initial = total_entropy((1, 0))
        errors = [abs(total_entropy(evolve(.25, n, axes))-initial) for n in (128, 512, 2048)]
        assert errors[2] < errors[1] < errors[0]
        close(errors[-1], 0, 5e-5)
    print("2.2a  Quadratic opening and cost balance in both splitting orders")


def stability():
    # Proposition 2.3. For a diagonal family the coherence picks up the gap phase.
    time = pi/log(2)
    ratios = []
    for epsilon in (1e-2, 1e-4, 1e-6, 1e-8):
        def output(a):
            p = a*epsilon
            assert p*(1-p) > epsilon/4
            return sqrt(epsilon)*exp(1j*time*log((1-p)/p))/2
        # Half the trace norm of a traceless 2x2 matrix is its positive eigenvalue.
        distance = sqrt(epsilon**2 + abs(output(1)-output(2))**2)
        ratios.append(distance/sqrt(epsilon))
    close(ratios[-1], 1, 1e-8)
    assert all(abs(b-1) < abs(a-1) for a, b in zip(ratios, ratios[1:]))
    print("2.3   Square-root scale of the output distance near a singular input")


def inversion():
    # Proposition 4.11. Hide the weight and matching after preparing the rates.
    pauli = ([[1, 0], [0, 1]], [[0, 1], [1, 0]],
             [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])
    basis = [combine((1/sqrt(2), q)) for q in pauli]
    def tensor(a, b):
        return matrix(4, lambda i, j: a[i//2][j//2]*b[i % 2][j % 2])
    identity = tensor(pauli[0], pauli[0])
    # X on the second site conjugates the standard swap to a different matching.
    swap = matrix(4, lambda i, j: int(i == (2*(j % 2)+j//2)))
    rotation = tensor(pauli[0], pauli[1])
    products = [tensor(x, y) for x, y in product(basis[1:], repeat=2)]
    eps = .2
    for f, weight in product((swap, multiply(rotation, multiply(swap, rotation))), (0., .7)):
        recovered = combine((0, identity))
        for q0 in basis:
            q = tensor(q0, pauli[0])
            y = combine((0, identity))
            for x in products:
                rates = []
                for sign in (1, -1):
                    rho = combine((.25, identity), (sign*eps/4, x))
                    k = combine((weight*atanh(reading(rho, f).real), f))
                    v = sign*4*reading(bracket(k, rho), q)/eps
                    rates.append(v.real)
                plus, minus = rates
                if abs(plus)+abs(minus) < 1e-13:
                    continue
                lo, hi = -eps, eps
                for _ in range(60):
                    z = (lo+hi)/2
                    if atanh(.5+z)/atanh(.5-z) < plus/minus:
                        lo = z
                    else:
                        hi = z
                y = combine((1, y), (plus/atanh(.5+z), x))
            recovered = combine((1, recovered), (-.25, bracket(q, y)))
        close(sqrt(reading(recovered, recovered).real/3), weight)
        for i, j in product(range(4), repeat=2):
            close(recovered[i][j], weight*(f[i][j]-identity[i][j]/2))
    print("4.11  Inversion from rates for two qubit matchings, with positive and zero weights")


def exchange():
    # Proposition 4.9.  Start from |0> tensor (sqrt(s),sqrt(1-s)).
    for s, t in product((.01, .25, .5, .8, .99), (0., .125, 1., pi, 11.)):
        w = log((1+s)/(1-s))
        a = t*w/2
        joint = [[sqrt(s)*exp(1j*a), sqrt(1-s)*cos(a)], [1j*sqrt(1-s)*sin(a), 0j]]
        hi = (1+sqrt(1-(1-s)**2*sin(t*w)**2))/2
        for rho in marginals(joint):
            close(hi*(1-hi), det(rho))
    print("4.9   Both partial traces at 25 input and extent pairs")


def orientation():
    # Section 4.7. Construct the three swaps in the computational basis.
    def swap(x, y):
        def permute(j):
            return j ^ (x+y) if bool(j & x) != bool(j & y) else j
        return matrix(8, lambda i, j: int(i == permute(j)))

    def z(bit):
        return matrix(8, lambda i, j: (i == j)*(-1 if i & bit else 1))

    a, b, c = swap(4, 2), swap(4, 1), swap(2, 1)
    identity = matrix(8, lambda i, j: int(i == j))
    t, w, v = bracket(a, b), bracket(z(4), a), bracket(z(1), b)
    for op, norm in ((t, 12), (w, 16), (v, 16)):
        close(reading(op, op), norm)
    g = atanh(.5)
    for sign in (-1, 1):
        rho = combine((5/24, identity), (-1/12, b), (-1/12, c),
                      (1/128, w), (1/128, v), (sign/768, t))
        for op, value in ((identity, 1), (a, .5), (b, 0), (c, 0), (t, sign/64)):
            close(reading(rho, op), value)
        k = combine((g, a))
        drho = bracket(k, rho)
        # Derivative of the recomputed generator, including k'(a)=1/(1-a^2).
        dk = combine(*((reading(drho, op)/(1-reading(rho, op)**2), op)
                       for op in (a, b, c)))
        ddrho = combine((1, bracket(dk, rho)), (1, bracket(k, drho)))
        close(reading(drho, z(1)), 0)
        close(reading(ddrho, z(1)), -g*sign/(8*64))

    # Proposition 4.12. All comparisons below use exact rational arithmetic.
    cap = F(1, 4) + F(1, 64)**2/2
    assert cap == F(2049, 8192)
    cross = 3*(cap-F(1, 4))/(1-cap)
    assert cross == F(3, 6143) < (F(1, 4)-F(1, 500))/500
    assert F('.49')**2 < F(124, 500) and cap < F('.501')**2

    def remainder(x):
        return x**3/(3*(1-x*x))

    assert F('.501')+remainder(F('.501')) < F('.56')
    assert F(1, 500) < F('.045')**2 and F('.045')+remainder(F('.045')) < F('.05')
    small = F('.61')/64
    assert small + remainder(small) < F('.01') and remainder(small) < F('.000001')
    assert 2*(F('.06')*F('.02') + 2*F('.511')*F('.000001')) < F('.0025')
    assert F(1, 64)-F('.0025')/2 > F('.014') and F('.014')*F('.48') > F('.0067')
    assert 2*F('.0025')**2 < F('.004')**2
    assert (1-F('.56')**2/2)**2/8-F('.004') > F('.081')
    assert F('.56')**2/8+F('.004') < F('.044')
    assert (F('.0067')*F('.081')-F('.01')*F('.044'))/4 > F(1, 40000)
    print("4.12  Recomputed acceleration for both signs and rational bounds through 1/40000")


def encounters():
    # Theorem 4.13. Compare the original two local top projections.
    def pair(theta):
        amp = [[exp(1j*theta)/sqrt(2), cos(theta)/sqrt(2)], [1j*sin(theta)/sqrt(2), 0]]
        return list(marginals(amp))

    for rho, first, second in zip(pair(pi/12), pair(pi/6), pair(pi/3)):
        close(det(rho), 1/64)
        direction = bloch(rho)
        length = sqrt(sum(x*x for x in direction))
        p = []
        for endpoint in (first, second):
            close(det(endpoint), 3/64)
            p.append((1+sum(x*y for x, y in zip(direction, bloch(endpoint)))/length)/2)
        close(p[0], .5+(8+3*sqrt(3))/(8*sqrt(15)))
        close(p[1], .5+(8-sqrt(3))/(8*sqrt(15)))
        close(p[0]-p[1], 1/(2*sqrt(5)))

    # Figure III.2. These different reflections share the entire scalar history.
    a = [[2, 0], [0, 1]]
    b1, b2 = [[1, sqrt(10)], [sqrt(10), 1]], [[3, 2], [0, -3]]
    for n in range(101):
        gamma = n*pi/200
        c, s = cos(gamma), sin(gamma)
        spectra, probabilities = [], []
        for b, q in ((b1, 1/11), (b2, 9/11)):
            joint = combine((c/sqrt(5), a), (1j*s/sqrt(22), b))
            rho, other = marginals(joint)
            close(det(rho), det(other))
            assert det(rho).real > 0
            spectra.append(det(rho))
            p = sum(abs(joint[j][j])**2 for j in (0, 1))
            close(p, c*c+q*s*s)
            probabilities.append(p)
            x, y, z = bloch(rho)
            if b == b1:
                close(x, 2*sqrt(10)*s*s/11)
                close(y+z, .6*c*c+sin(2*gamma)/sqrt(11))
            else:
                close(x, -6*s*s/11)
                close(y+z, .6*c*c+2*s*s/11-2*sin(2*gamma)/sqrt(110))
        close(*spectra)
        close(probabilities[1]-probabilities[0], 8*s*s/11)
    print("4.13–4.14  Two endpoint tests and 101 samples of the matched histories in Figure III.2")


def speed_and_extent():
    # Solve the critical equation directly in u, then test the z substitution.
    for d in [*range(2, 257), 1024, 10**6]:
        a = log(d-1)/2
        lo, hi = 0., 1.
        for _ in range(60):
            u = (lo+hi)/2
            if u*(a+atanh(u)) < 1:
                lo = u
            else:
                hi = u
        z = atanh(u)
        close(a, 1/tanh(z)-z)
        q = (1+u)/2
        variance = q*(1-q)*log(q*(d-1)/(1-q))**2
        close(variance, (a+z)**2-1)
        assert a*a < variance < a*a+1
        if d == 2:
            qubit = u, variance
    u, variance = qubit
    theta = .5
    limit = theta/sqrt(variance)
    coefficient = theta**3/(6*variance**1.5)
    # Vertical coordinate in Figure III.3 has its origin at 10^(-5).
    points = [4.08456, 3.29419, 2.66043, 2.05097, 1.44709, .84457, .2424]
    for j in range(11):
        n = 2**j
        t = u*asin(sin(theta/n)/sqrt(1-u*u))
        excess = n*t-limit
        assert excess > 0
        if j < len(points):
            close(5+log10(excess), points[j], 5.1e-6)
    close(excess*n*n/coefficient, 1, 2e-6)
    print("5.6–5.7  257 variance extrema, the plotted extents and the quadratic coefficient")


def latitude():
    # Rotate a density directly using the binary unitary and project onto a reader.
    r, m = .8, .6
    a = sqrt(1-m*m)
    for theta in (0., acos(1/16), pi, 2*pi):
        zeta = m*m+a*a*cos(theta)
        radius = r*sqrt(max(0, 1-zeta*zeta))
        origin = -atan2(sin(theta), m*(1-cos(theta)))
        for n in range(32):
            alpha = n*pi/16
            phi = alpha+origin
            c, s = cos(theta/2), sin(theta/2)
            unitary = [[c+1j*s*m, 1j*s*a*exp(-1j*phi)],
                       [1j*s*a*exp(1j*phi), c-1j*s*m]]
            amp = matrix(2, lambda i, j: unitary[i][j]*sqrt((1+(-1)**j*r)/2))
            rho = next(marginals(amp))
            x, y, z = bloch(rho)
            close(z, r*zeta)
            close(x, radius*cos(alpha))
            close(y, radius*sin(alpha))
            close(reading(rho, [[.6, .2], [.2, .4]]), .5+.1*r*zeta+.2*radius*cos(alpha))
    print("5.8   128 binary rotations, including both interval ends and recurrence")


def trace_and_cut():
    # Theorem 6.1. Embed M2 + (M2 tensor I2) in M6. Flip each block in turn.
    mult = (1, 1, 2, 2, 2, 2)
    reader = (1, 0, 1, 1, 0, 0)
    embedded = [q/2 for q in reader]
    ambient = [d/m for d, m in zip(embedded, mult)]
    for pairs, spurious in [([(0, 1)], 1), ([(2, 4), (3, 5)], .5)]:
        proj = matrix(6, lambda i, j: .5 if any(i in pair and j in pair for pair in pairs) else 0)
        p = sum(proj[i][i]*ambient[i] for i in range(6))
        close(p, .25)
        phase = exp(1j*pi/log(3)*log(p/(1-p)))
        unitary = matrix(6, lambda i, j: (i == j)+(phase-1)*proj[i][j])

        def diagonal(density):
            return [sum(abs(u)**2*d for u, d in zip(row, density)) for row in unitary]

        own_out, ambient_out = diagonal(embedded), diagonal(ambient)
        close(sum(d*q/m for d, q, m in zip(own_out, reader, mult)), .5)
        close(sum(d*q for d, q in zip(ambient_out, reader)), .5)
        close(sum(d*q for d, q in zip(own_out, reader)), spurious)

    # Evolve AE, leaving B in |0>. AB is a product and ABE is pure.
    b = atanh(1/sqrt(2))
    for t in (0, pi/(4*b), pi/(2*b)):
        z = 1j*sin(b*t)/sqrt(2)
        a, e = marginals([[cos(b*t)+z, 0], [0, z]])

        def entropy(rho):
            close(rho[0][1], 0)
            return -sum(p*log(p) for p in (rho[0][0].real, rho[1][1].real) if p)

        ha, he = entropy(a), entropy(e)
        hab = ha  # B is pure and independent.
        delta_a, delta_b, delta_e = -ha, 0, -he
        i_ab, i_ab_e = ha-hab, hab+he
        close(delta_a+delta_b+i_ab, -hab)
        close(delta_a+delta_b+i_ab+delta_e+i_ab_e, 0)
    close(-hab, -log(2))
    close(i_ab_e, 2*log(2))
    print("6.1   Unequal trace multiplicities and a cut coupled to an exterior qubit")


def split_apparatus():
    # Proposition 6.6. Test the same ready projection after a native R1 act.
    weights = (.8, .2)
    t = pi/log(4)
    overlap = sum(p*exp(1j*t*log(p)) for p in weights)
    close(abs(overlap)**2, 9/25)
    print("6.6   Ready probability when the apparatus consists of two named factors")


def local_laws():
    # Construction 6.9. Evolve the four-by-four matrix entry by entry.
    delta = log(1.5)
    z = (1, 1, -1, -1)
    rho = matrix(4, lambda i, j: ((i == j)*(5+z[i]+(1 if i % 2 == 0 else -1)) +
                                   (j == (i ^ 3))+z[i]*(j == (i ^ 1)))/20)
    effect = matrix(4, lambda i, j: ((i == j)+z[i]*(j == (i ^ 1)))/2)
    for c, extent in product((1/6, 1/4, .5, .8), (0., 1., pi/delta)):
        k = [((1-c)*z[i]+c*(1 if i % 2 == 0 else -1))*delta/2 for i in range(4)]
        state = matrix(4, lambda i, j: rho[i][j]*exp(1j*(k[i]-k[j])*extent))
        for i, j in product((0, 1), repeat=2):
            value = (i == j)*(.6 if i == 0 else .4)
            close(sum(state[2*i+b][2*j+b] for b in (0, 1)), value)
            close(sum(state[2*b+i][2*b+j] for b in (0, 1)), value)
        p = reading(state, effect)
        close(p, .5+.1*cos(c*delta*extent))
        speed2 = sum(abs((k[i]-k[j])*state[i][j])**2 for i, j in product(range(4), repeat=2))
        close(speed2, delta**2*((1-c)**2+2*c*c)/100)
        if c in (1/6, .5) and extent == pi/delta:
            close(speed2, 3*delta**2/400)
            close(p, .5+sqrt(3)/20 if c == 1/6 else .5)
    print("6.9   Fixed marginals, equal speeds and distinct joint probabilities")


if __name__ == "__main__":
    rank_opening()
    stability()
    exchange()
    inversion()
    orientation()
    encounters()
    speed_and_extent()
    latitude()
    trace_and_cut()
    split_apparatus()
    local_laws()
