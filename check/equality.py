"""The four conditions of the equality theorem on all 0/1-polytopes of dimension at most 4.

(i)   |P| |(P-P)^o| = flags/(d!)^2, by exact volumes
(ii)  (P-P) meets the direction space of every face X in X-X
(iii) P is a face of a Hanner polytope, by splitting into products, joins and free sums
(iv)  disjoint faces lie in opposite parallel supporting hyperplanes

Every two-level polytope has a 0/1 realization, so up to affine equivalence
the list contains every polytope satisfying (ii) or (iii) in these dimensions.
"""
import sys
from fractions import Fraction
from itertools import permutations, product

from polytope import Polytope, deficit, difference, echelon, extreme_rays, rank


def classes(d):
    """One vertex set for each full-dimensional 0/1-polytope up to cube symmetry."""
    cube = list(product((0, 1), repeat=d))
    where = {v: i for i, v in enumerate(cube)}
    maps = [[where[tuple(v[p[i]] ^ s[i] for i in range(d))] for v in cube]
            for p in permutations(range(d)) for s in cube]
    n = 1 << d
    low = min(n, 8)
    tables = []
    for g in maps:
        a = [sum(1 << g[i] for i in range(low) if m >> i & 1) for m in range(1 << low)]
        b = [sum(1 << g[i + low] for i in range(n - low) if m >> i & 1) for m in range(1 << (n - low))]
        tables.append((a, b))
    seen = bytearray(1 << n)
    for m in range(1, 1 << n):
        if seen[m]:
            continue
        for a, b in tables:
            seen[a[m & ((1 << low) - 1)] | b[m >> low]] = 1
        pts = [cube[i] for i in range(n) if m >> i & 1]
        if rank([v + (1,) for v in pts]) == d + 1:
            yield pts


def components(vectors):
    """Connected components of the linear matroid, as lists of indices."""
    basis, idx = [], []
    for i, v in enumerate(vectors):
        if rank(basis + [v]) > len(basis):
            basis.append(v)
            idx.append(i)
    parent = list(range(len(vectors)))

    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i

    n = len(basis)
    rows = [list(col) for col in zip(*basis)]
    for i, v in enumerate(vectors):
        if i in idx:
            continue
        sol = echelon([r + [x] for r, x in zip(rows, v)])
        for p, r in sol:
            if p < n and r[n]:
                parent[find(i)] = find(idx[p])
    out = {}
    for i in range(len(vectors)):
        out.setdefault(find(i), []).append(i)
    return list(out.values())


def coordinates(points):
    """The same points in coordinates of their affine hull."""
    o = points[0]
    diff = [[a - b for a, b in zip(p, o)] for p in points]
    piv = sorted(p for p, _ in echelon(diff))
    return [tuple(Fraction(r[p]) for p in piv) for r in diff]


def hanner_face(points):
    pts = coordinates(points)
    d = len(pts[0])
    if d == 0:
        return True
    part = components([p + (1,) for p in pts])
    if len(part) > 1:  # a join
        return all(hanner_face([pts[i] for i in c]) for c in part)
    p = Polytope(pts)
    part = components([a for a, _, _ in p.facets])
    if len(part) > 1:  # a product: project along the common kernel of the other normals
        ok = True
        for c in part:
            basis = [p.facets[i][0] for i in c]
            ok = ok and hanner_face(sorted({tuple(sum(x * y for x, y in zip(b, v)) for b in basis) for v in pts}))
        return ok
    k = len(pts)
    centre = tuple(sum(x) / k for x in zip(*pts))
    moved = [tuple(a - b for a, b in zip(v, centre)) for v in pts]
    if {tuple(-x for x in v) for v in moved} != set(moved):
        return False
    part = components(moved)
    return len(part) > 1 and all(hanner_face([moved[i] for i in c]) for c in part)


def sections(p, diff):
    """Condition (ii)."""
    for face, k in p.faces().items():
        if not 0 < k < p.dim:
            continue
        pts = p.points(face)
        basis = [r for _, r in echelon([[a - b for a, b in zip(v, pts[0])] for v in pts])]
        piv = [q for q, _ in echelon([[a - b for a, b in zip(v, pts[0])] for v in pts])]
        # vertices of (P-P) within the span of the basis
        rows = [tuple(sum(x * y for x, y in zip(a, b)) for b in basis) + (c,) for a, c, _ in diff.facets]
        small = [tuple(v[q] - w[q] for q in piv) for v in pts for w in pts]
        body = Polytope(small)
        for ray, _ in extreme_rays(rows):
            z = [Fraction(x, ray[-1]) for x in ray[:-1]]
            if any(sum(x * y for x, y in zip(a, z)) + c < 0 for a, c, _ in body.facets):
                return False
    return True


def supports(p, diff):
    """Condition (iv). A facet of P-P with normal y is the difference of the faces minimizing y and -y."""
    ends = set()
    for a, _, _ in diff.facets:
        val = [sum(x * y for x, y in zip(a, v)) for v in p.vertices]
        lo, hi = min(val), max(val)
        ends.add((sum(1 << i for i, x in enumerate(val) if x == lo), sum(1 << i for i, x in enumerate(val) if x == hi)))
    faces = list(p.faces())
    return all(any(f & lo == f and g & hi == g for lo, hi in ends) for f in faces for g in faces if f & g == 0)


def two_level(p):
    for a, b, _ in p.facets:
        if len({sum(x * y for x, y in zip(a, v)) + b for v in p.vertices}) != 2:
            return False
    return True


def main(top):
    for d in range(1, top + 1):
        total = two = good = cs = 0
        for pts in classes(d):
            p = Polytope(pts)
            total += 1
            diff = difference(p)
            lvl = two_level(p)
            c3 = hanner_face(pts)
            c4 = supports(p, diff)
            c2 = sections(p, diff)
            assert c2 == c3 == c4, pts
            assert lvl or not c3
            if d < 4 or lvl:
                gap, _ = deficit(p)
                assert gap >= 0 and (gap == 0) == c3, pts
            two += lvl
            good += c3
        print(f"d={d}: {total} classes of 0/1-polytopes, {two} two-level, {good} with equality; conditions (i)-(iv) agree")
        sys.stdout.flush()


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
