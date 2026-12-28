"""Tests of the height theorem and of the bound for Funk balls.

1. Exact second moments in dimensions 1 to 4. For the gap density e = c k_d - h_P the theorem gives
       integral of (2z-1)^2 e(z) dz >= 2 D / ((d+1)(d+2)),   D = c - |P| |(P-P)^o|,
   and e = 0 for faces of Hanner polytopes.
2. Densities of polygons at many heights by Gauss quadrature, against 2 c H(z) with
   H(z) = -z log z - (1-z) log(1-z).
3. Volumes of Funk balls of symmetric polygons, computed directly from translated polars,
   against the formula with h_P and against the flag bound.
Part 1 is exact. Parts 2 and 3 use floating point.
"""
import random
from fractions import Fraction
from itertools import product
from math import atan2, atanh, cos, factorial, log, pi, sin

from equality import hanner_face
from polytope import Polytope, det, difference, dot, polar


def second_moment(p):
    """Integral of (2z-1)^2 over x in P and u in Q = (P-P)^o, where z is the relative height."""
    d = p.dim
    diff = difference(p)
    q, normals = polar(diff)
    at = {tuple(v): i for i, v in enumerate(q.vertices)}
    pairs = {}
    for v in p.vertices:
        for w in p.vertices:
            pairs.setdefault(tuple(a - b for a, b in zip(v, w)), []).append((v, w))
    total = Fraction(0)
    for i, x in enumerate(diff.vertices):
        (v, w), = pairs[x]  # a vertex of P-P is a difference of vertices in one way
        face = sum(1 << at[n] for n, (_, _, m) in zip(normals, diff.facets) if m >> i & 1)
        for s in q.simplices(face):
            us = [(Fraction(0),) * d] + [q.vertices[j] for j in s]
            vu = abs(volume_factor(us))
            for t in p.simplices():
                xs = [p.vertices[j] for j in t]
                vx = p.simplex_volume(t)
                # chi = u.(2x - v - w) is bilinear in barycentric coordinates
                b = [[dot(u, [2 * a - c - e for a, c, e in zip(y, v, w)]) for u in us] for y in xs]
                rows = [sum(r) for r in b]
                cols = [sum(c) for c in zip(*b)]
                sq = (sum(rows) ** 2 + sum(r * r for r in rows) + sum(c * c for c in cols)
                      + sum(y * y for r in b for y in r))
                total += vu * vx * sq / Fraction(((d + 1) * (d + 2)) ** 2)
    # chi = w(u)(2z-1), and the width contributes d/(d+2)
    return total * Fraction(d + 2, d)


def volume_factor(us):
    return det([[a - b for a, b in zip(u, us[0])] for u in us[1:]]) / factorial(len(us) - 1)


def moment_test(p, name):
    d = p.dim
    c = Fraction(p.flags(), factorial(d) ** 2)
    q, _ = polar(difference(p))
    gap = c - p.volume() * q.volume()
    have = c * Fraction(2, 3 * (d + 1)) - second_moment(p)
    assert gap >= 0 and have >= gap * Fraction(2, (d + 1) * (d + 2)), name
    good = hanner_face(p.vertices)
    assert (gap == 0) == (have == 0) == good, name
    return gap, have, good


def gauss(n):
    """Nodes and weights on [0,1]."""
    out = []
    for i in range(n):
        x = cos(pi * (i + 0.75) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            step = p1 / dp
            x -= step
            if abs(step) < 1e-16:
                break
        out.append(((1 + x) / 2, 1 / ((1 - x * x) * dp * dp)))
    return out


GAUSS = gauss(40)


def density(poly, z):
    """h_P(z) for a polygon with vertices in cyclic order: half the integral of a_u(z)/w(u)^2 over directions."""
    n = len(poly)
    # the section meets fixed edges between directions where two vertices are at equal height,
    # or where a vertex passes the level z
    cuts = set()
    trip = [(i, j) for i in range(n) for j in range(i)]
    for i, j in trip:
        dx, dy = poly[i][0] - poly[j][0], poly[i][1] - poly[j][1]
        a = atan2(dx, -dy) % pi
        cuts.add(a)
    for i, j in product(range(n), repeat=2):
        if i == j:
            continue
        gx = (1 - z) * poly[i][0] + z * poly[j][0]
        gy = (1 - z) * poly[i][1] + z * poly[j][1]
        for k in range(n):
            dx, dy = poly[k][0] - gx, poly[k][1] - gy
            if abs(dx) + abs(dy) > 1e-12:
                cuts.add(atan2(dx, -dy) % pi)
    cuts = sorted(cuts)
    cuts = [c for i, c in enumerate(cuts) if i == 0 or c - cuts[i - 1] > 1e-11]
    cuts.append(cuts[0] + pi)
    total = 0.0
    for a, b in zip(cuts, cuts[1:]):
        for t, weight in GAUSS:
            th = a + (b - a) * t
            for sgn in (1, -1):
                ux, uy = sgn * cos(th), sgn * sin(th)
                h = [ux * x + uy * y for x, y in poly]
                lo, hi = min(h), max(h)
                w = hi - lo
                lev = lo + z * w
                ends = []
                for i in range(n):
                    s, e = h[i], h[(i + 1) % n]
                    if (s - lev) * (e - lev) < 0:
                        f = (lev - s) / (e - s)
                        x = poly[i][0] + f * (poly[(i + 1) % n][0] - poly[i][0])
                        y = poly[i][1] + f * (poly[(i + 1) % n][1] - poly[i][1])
                        ends.append(-uy * x + ux * y)
                if len(ends) == 2:
                    total += weight * (b - a) * 0.5 * w * abs(ends[0] - ends[1]) / (w * w)
    return total


def entropy(z):
    return -z * log(z) - (1 - z) * log(1 - z)


def cyclic(points):
    cx = sum(p[0] for p in points) / len(points)
    cy = sum(p[1] for p in points) / len(points)
    return sorted(points, key=lambda p: atan2(p[1] - cy, p[0] - cx))


def translated_polar(poly, x, y):
    """Area of (P-(x,y))^o for a polygon in cyclic order around the point."""
    n = len(poly)
    v = []
    for i in range(n):
        (a, b), (c, d) = poly[i], poly[(i + 1) % n]
        nx, ny = d - b, a - c
        h = nx * (a - x) + ny * (b - y)
        v.append((nx / h, ny / h))
    return abs(sum(v[i][0] * v[(i + 1) % n][1] - v[(i + 1) % n][0] * v[i][1] for i in range(n))) / 2


def funk_direct(poly, tau):
    """Integral of |(P-x)^o| over tau P, on the triangles with apex 0."""
    n = len(poly)
    total = 0.0
    for i in range(n):
        (a, b), (c, d) = poly[i], poly[(i + 1) % n]
        jac = abs(a * d - b * c) * tau * tau
        for s, ws in GAUSS:
            for t, wt in GAUSS:
                x, y = tau * s * ((1 - t) * a + t * c), tau * s * ((1 - t) * b + t * d)
                total += ws * wt * s * jac * translated_polar(poly, x, y)
    return total


def funk_heights(poly, tau):
    """4 tau^2 times the integral of h_P(z) (1 - tau (2z-1))^(-2), after z = s^2(3-2s) to smooth the ends."""
    total = 0.0
    for s, w in GAUSS:
        z = s * s * (3 - 2 * s)
        total += w * 6 * s * (1 - s) * density(poly, z) / (1 - tau * (2 * z - 1)) ** 2
    return 4 * tau * tau * total


def random_polytope(rng, d, n, size):
    while True:
        pts = [tuple(rng.randint(-size, size) for _ in range(d)) for _ in range(n)]
        try:
            return Polytope(pts)
        except AssertionError:
            continue


def main():
    rng = random.Random(28)
    cube = lambda d: list(product((-1, 1), repeat=d))
    cross = lambda d: [tuple(s * (i == j) for j in range(d)) for i in range(d) for s in (1, -1)]
    simplex = lambda d: [(0,) * d] + [tuple(int(i == j) for j in range(d)) for i in range(d)]
    named = []
    for d in range(1, 5):
        named += [(f"cube {d}", cube(d)), (f"cross-polytope {d}", cross(d)), (f"simplex {d}", simplex(d))]
    named += [
        ("trapezoid", [(-2, 0), (2, 0), (-1, 1), (1, 1)]),
        ("hexagon", [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]),
        ("prism over a triangle", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1)]),
        ("square pyramid", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]),
        ("cube with a corner cut", [p for p in cube(3) if p != (1, 1, 1)] + [(1, 1, 0), (1, 0, 1), (0, 1, 1)]),
        ("hypersimplex (2,5)", [v for v in product((0, 1), repeat=4) if sum(v) in (1, 2)]),
        ("prism over the octahedron", [v + (s,) for v in cross(3) for s in (1, -1)]),
        ("free sum of cube and segment", [v + (0,) for v in cube(3)] + [(0, 0, 0, 1), (0, 0, 0, -1)]),
    ]
    print("Second moments, exact: name, flags, D, second moment of the gap, equality")
    for name, pts in named:
        p = Polytope(pts)
        gap, have, good = moment_test(p, name)
        print(f"  {name}: {p.flags()}, {gap}, {have}, {'yes' if good else 'no'}")
    count = 0
    for d, n, size, reps in ((2, 7, 5, 60), (3, 7, 3, 40), (4, 7, 2, 6)):
        for _ in range(reps):
            moment_test(random_polytope(rng, d, n, size), "random")
            count += 1
    print(f"  {count} random polytopes in dimensions 2 to 4: the bound holds, equality only for faces of Hanner polytopes")

    print("Densities of polygons: worst relative error for equality, least ratio gap otherwise")
    grid = [i / 40 for i in range(1, 40)]
    err = 0.0
    for pts in ([(0, 0), (1, 0), (0, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)], [(0, 0), (3, 1), (4, 5), (1, 4)]):
        poly = cyclic([(float(a), float(b)) for a, b in pts])
        c = len(pts) / 2
        err = max(err, max(abs(density(poly, z) / (2 * c * entropy(z)) - 1) for z in grid))
    assert err < 1e-9
    print("  triangle and parallelograms: relative error below 1e-9 at 39 heights")
    least = 1.0
    for _ in range(12):
        while True:
            p = random_polytope(rng, 2, 6, 6)
            if not hanner_face(p.vertices):
                break
        poly = cyclic([(float(a), float(b)) for a, b in p.vertices])
        c = len(poly) / 2
        r = min(1 - density(poly, z) / (2 * c * entropy(z)) for z in grid)
        assert r > 0
        least = min(least, r)
    print(f"  12 random polygons: strict at 39 heights, least relative gap {least:.4f}")

    print("Funk balls of symmetric polygons: tau, volume divided by the flag bound")
    shapes = {"square": cube(2), "hexagon": [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)], "octagon": [(2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)]}
    for name, pts in shapes.items():
        poly = cyclic([(float(a), float(b)) for a, b in pts])
        out = []
        for tau in (0.1, 0.5, 0.9):
            v = funk_direct(poly, tau)
            assert abs(v / funk_heights(poly, tau) - 1) < 1e-5
            bound = 2 * len(poly) * (2 * atanh(tau)) ** 2 / 4
            assert v <= bound * (1 + 1e-9)
            out.append(f"{tau}: {v / bound:.6f}")
        print(f"  {name}: " + ", ".join(out))


if __name__ == "__main__":
    main()
