"""Exact convex hulls, faces, flags and volumes for small rational polytopes.

A polytope is given by its vertices. Vertex sets are stored as bit masks.
Only the standard library is used, with integers and fractions.
"""
from fractions import Fraction
from functools import lru_cache, reduce
from math import factorial, gcd


def primitive(row):
    """Scale a rational vector to coprime integers, keeping its direction."""
    den = reduce(lambda a, b: a * b // gcd(a, b), (Fraction(x).denominator for x in row), 1)
    ints = [int(x * den) for x in row]
    g = reduce(gcd, ints, 0)
    return tuple(x // g for x in ints) if g else tuple(ints)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def echelon(rows):
    """Reduced row echelon form as a list of (pivot column, row)."""
    basis = []
    for row in rows:
        row = [Fraction(x) for x in row]
        for p, b in basis:
            if row[p]:
                c = row[p]
                row = [x - c * y for x, y in zip(row, b)]
        p = next((i for i, x in enumerate(row) if x), None)
        if p is None:
            continue
        c = row[p]
        row = [x / c for x in row]
        basis = [(q, [x - b[p] * y for x, y in zip(b, row)]) for q, b in basis]
        basis.append((p, row))
    return basis


def rank(rows):
    return len(echelon(rows))


def det(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    d = Fraction(1)
    for i in range(len(m)):
        p = next((r for r in range(i, len(m)) if m[r][i]), None)
        if p is None:
            return Fraction(0)
        if p != i:
            m[i], m[p] = m[p], m[i]
            d = -d
        d *= m[i][i]
        for r in range(i + 1, len(m)):
            c = m[r][i] / m[i][i]
            if c:
                m[r] = [x - c * y for x, y in zip(m[r], m[i])]
    return d


def extreme_rays(rows):
    """Extreme rays of the pointed cone {y : row . y >= 0 for all rows}.

    Double description with the combinatorial adjacency test.
    Returns pairs (ray, mask of the rows that vanish on it).
    """
    n = len(rows[0])
    start, seen = [], []
    for i, r in enumerate(rows):
        if rank(seen + [r]) > len(seen):
            seen.append(r)
            start.append(i)
        if len(start) == n:
            break
    assert len(start) == n, "the cone has a line"
    # columns of the inverse matrix
    aug = [list(rows[i]) + [int(j == k) for k in range(n)] for j, i in enumerate(start)]
    inv = [None] * n
    for p, r in echelon(aug):
        inv[p] = r[n:]
    rays = []
    for k in range(n):
        y = primitive([inv[j][k] for j in range(n)])
        rays.append((y, sum(1 << i for i in start if dot(rows[i], y) == 0)))
    for i, r in enumerate(rows):
        if i in start:
            continue
        val = [dot(r, y) for y, _ in rays]
        pos = [k for k, v in enumerate(val) if v > 0]
        neg = [k for k, v in enumerate(val) if v < 0]
        new = [(y, m | (1 << i) if v == 0 else m) for (y, m), v in zip(rays, val) if v >= 0]
        for a in pos:
            for b in neg:
                common = rays[a][1] & rays[b][1]
                if bin(common).count("1") < n - 2:
                    continue
                if any(k != a and k != b and rays[k][1] & common == common for k in range(len(rays))):
                    continue
                y = primitive([val[a] * q - val[b] * p for p, q in zip(rays[a][0], rays[b][0])])
                new.append((y, common | (1 << i)))
        rays = new
    return rays


class Polytope:
    """Full-dimensional hull of the given points. Points that are not vertices are dropped."""

    def __init__(self, points):
        pts = sorted(set(tuple(Fraction(x) for x in p) for p in points))
        self.dim = len(pts[0])
        rays = extreme_rays([p + (1,) for p in pts])
        # keep the points in at least one facet whose facets meet in that point only
        keep = []
        for i in range(len(pts)):
            meet = -1
            for _, m in rays:
                if m >> i & 1:
                    meet &= m
            if meet != -1 and meet == 1 << i:
                keep.append(i)
        self.vertices = [pts[i] for i in keep]
        self.facets = []  # (normal a, constant b, mask): a.x + b >= 0, zero on the mask
        for y, m in rays:
            mask = sum(1 << k for k, i in enumerate(keep) if m >> i & 1)
            self.facets.append((y[:-1], y[-1], mask))
        self.full = (1 << len(keep)) - 1

    @lru_cache(None)
    def faces_below(self, face):
        """Facets of a face, as masks. A vertex has none."""
        if face & (face - 1) == 0:
            return ()
        cut = {face & m for _, _, m in self.facets} - {face, 0}
        return tuple(sorted(c for c in cut if not any(c != e and c & e == c for e in cut)))

    @lru_cache(None)
    def flags(self, face=None):
        face = self.full if face is None else face
        below = self.faces_below(face)
        return sum(self.flags(f) for f in below) if below else 1

    @lru_cache(None)
    def faces(self):
        """All nonempty faces with their dimensions."""
        out = {self.full: self.dim}
        todo = [self.full]
        while todo:
            f = todo.pop()
            for g in self.faces_below(f):
                if g not in out:
                    out[g] = out[f] - 1
                    todo.append(g)
        return out

    @lru_cache(None)
    def simplices(self, face=None):
        """A pulling triangulation, as tuples of vertex indices."""
        face = self.full if face is None else face
        if face & (face - 1) == 0:
            return ((face.bit_length() - 1,),)
        v = (face & -face).bit_length() - 1
        return tuple(s + (v,) for g in self.faces_below(face) if not g >> v & 1 for s in self.simplices(g))

    def simplex_volume(self, s):
        o = self.vertices[s[0]]
        return abs(det([[a - b for a, b in zip(self.vertices[i], o)] for i in s[1:]])) / factorial(self.dim)

    @lru_cache(None)
    def volume(self):
        return sum(self.simplex_volume(s) for s in self.simplices())

    def points(self, mask):
        return [v for i, v in enumerate(self.vertices) if mask >> i & 1]


def difference(p):
    return Polytope([tuple(a - b for a, b in zip(x, y)) for x in p.vertices for y in p.vertices])


def polar(b):
    """Polar of a polytope with the origin in its interior, and its vertices in the order of b.facets."""
    normals = [tuple(-Fraction(a, c) for a in y) for y, c, _ in b.facets]
    return Polytope(normals), normals


def deficit(p):
    """Flags/(d!)^2 minus |P| |(P-P)^o|, and the product itself."""
    q, _ = polar(difference(p))
    prod = p.volume() * q.volume()
    return Fraction(p.flags(), factorial(p.dim) ** 2) - prod, prod
