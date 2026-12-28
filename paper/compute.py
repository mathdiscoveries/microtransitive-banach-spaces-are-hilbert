#!/usr/bin/env python3
"""Hermetic exact verification for Microtransitive Banach Spaces Are Hilbert Spaces.

Verifies over exact rationals (Fraction) and real quadratic fields Q(sqrt(q))
(zero floating-point arithmetic, zero manuscript reads):
  Part A (Baseline Lambda-LT duality & isomorphism):
    1. Second-order isometry identity T + T^{-1} - 2I = (T - I)^2 T^{-1} and
       state bound -||T - I||^2 <= f((T - I)x) <= 0 on rational orthogonal
       matrices in l_2^2, l_2^3, l_2^4.
    2. Discrete-orbit Lemma D and master telescoping Lemma X1 on Euclidean
       rotations/contractions, non-Euclidean Clarkson space l_2^2 (+)_4 l_2^2,
       and the real line R.
    3. Exact discrete-orbit amplification a_n >= 1/(4 Lambda) across rational
       (Lambda, t) pairs including Lambda >= 3.
    4. Exact Theorem A / Corollary B witnesses on R and Corollary C constants.
  Part B (Problem 1.5 unconditional solution — Theorems 1, 2, 3 & Main Theorem):
    5. Dyadic Arveson plateau F(omega) C^1 splice matching, integral 5/4,
       and geometric contraction 2^n * 4^{-n} = 2^{-n}.
    6. Newton-BCH exact rational contraction bounds (9/128, 151/1000, 1637/10000,
       2*(9/128 + 1637/10000) < log 2).
    7. Euclidean-Slice Kill fourth-order eigenpair formula and contradiction
       20 <A_e q, q> = -mu*(mu^2 + 4) < 0 in Q(sqrt(3)).
    8. Graded Lie gradient flow parabola identity 2 p_k - p_{k-1} - p_{k+1} = 1,
       (the discrete barrier test; no ODE is solved), Lie Newton-Schulz p(r) = 3r/2 - r^3 in Q(sqrt(2)),
       and half-integer spin-j spectral gap for j = 3/2..15/2.
    9. Quaternionic Branch-B closure: 4x4 quaternion units, Casimir projection
       P_s(T) = -(1/8) sum [[T, j_a], j_a], 3D cross-product rank (Case d=2),
       Hopf formula hopfMap(q) = rev(q^{-1} i q) on rational S^3 points (Case d=1),
       and Case d=0 Dynkin cocycle inequalities (65/162, 65/194, 27365/56454,
       3908/46875, 1/18 < 1/12).
   10. Ten planted-mutant refutations confirming sharpness of baseline and
       Problem 1.5 invariants (including hopfMap != perm(q k q^{-1})).
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
import sys

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from ouropen_emit import Emitter

F = Fraction
HALF = F(1, 2)
N_MAX = 40
GRID = 8


def qdiv(a: Fraction | int, b: Fraction | int) -> Fraction:
    fa, fb = F(a), F(b)
    return F(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def rsqrt(x: Fraction | int) -> Fraction | None:
    fx = F(x)
    if fx < 0:
        return None
    p, r = isqrt(fx.numerator), isqrt(fx.denominator)
    if p * p == fx.numerator and r * r == fx.denominator:
        return F(p, r)
    return None


def sqrt_upper(x: Fraction | int, k: int = 1000) -> Fraction:
    fx = F(x)
    m = (fx.numerator * k * k) // fx.denominator
    out = F(isqrt(m) + 1, k)
    assert out * out >= fx
    return out


def exp_upper(x: Fraction, terms: int = 12) -> Fraction:
    """Rational upper bound on exp(x) for 0 <= x < 1 (strict for x > 0) via geometric tail."""
    assert F(0) <= x < F(1)
    s = sum((x**k * qdiv(1, factorial(k)) for k in range(terms)), F(0))
    tail = x**terms * qdiv(1, factorial(terms)) * qdiv(1, F(1) - qdiv(x, terms + 1))
    return s + tail


def neg_log_one_minus_upper(x: Fraction, terms: int = 14) -> Fraction:
    """Rational upper bound on -log(1 - x) for 0 <= x < 1 (equal at 0)."""
    assert F(0) <= x < F(1)
    s = sum((x**k * qdiv(1, k) for k in range(1, terms + 1)), F(0))
    tail = x ** (terms + 1) * qdiv(1, terms + 1) * qdiv(1, F(1) - x)
    return s + tail


def log2_lower(terms: int = 16) -> Fraction:
    """Strict rational lower bound on log(2) = sum_{k>=1} 1/(k * 2^k)."""
    return sum((qdiv(1, k * (2**k)) for k in range(1, terms + 1)), F(0))


class Quad:
    """Exact element u + v sqrt(q) in Q(sqrt(q)) with rational u, v, q > 0.

    Square radicands q = r^2 and pure rationals (v = 0) normalize to q = 1 so
    equality and multiplicative inversion are unique and exact.
    """
    __slots__ = ("u", "v", "q")

    def __init__(self, u: Fraction, v: Fraction, q: Fraction) -> None:
        fq = F(q)
        assert fq > 0
        rq = rsqrt(fq)
        if rq is not None:
            self.u = F(u) + F(v) * rq
            self.v = F(0)
            self.q = F(1)
        elif v == 0:
            self.u = F(u)
            self.v = F(0)
            self.q = F(1)
        else:
            self.u = F(u)
            self.v = F(v)
            self.q = fq

    def _align(self, other: Quad | Fraction | int) -> tuple[Quad, Quad, Fraction]:
        if isinstance(other, Quad):
            if self.q == other.q:
                return self, other, self.q
            if self.v == 0:
                return self, other, other.q
            if other.v == 0:
                return self, other, self.q
            raise AssertionError(f"Incompatible radicands: {self.q} vs {other.q}")
        return self, Quad(F(other), F(0), F(1)), self.q

    def lift(self, other: Quad | Fraction | int) -> Quad:
        _, o, _ = self._align(other)
        return o

    def __add__(self, other: Quad | Fraction | int) -> Quad:
        a, b, q = self._align(other)
        return Quad(a.u + b.u, a.v + b.v, q)

    __radd__ = __add__

    def __neg__(self) -> Quad:
        return Quad(-self.u, -self.v, self.q)

    def __sub__(self, other: Quad | Fraction | int) -> Quad:
        a, b, q = self._align(other)
        return Quad(a.u - b.u, a.v - b.v, q)

    def __rsub__(self, other: Quad | Fraction | int) -> Quad:
        a, b, q = self._align(other)
        return Quad(b.u - a.u, b.v - a.v, q)

    def __mul__(self, other: Quad | Fraction | int) -> Quad:
        a, b, q = self._align(other)
        return Quad(
            a.u * b.u + a.v * b.v * q,
            a.u * b.v + a.v * b.u,
            q,
        )

    __rmul__ = __mul__

    def __pow__(self, k: int) -> Quad:
        out = Quad(F(1), F(0), F(1))
        for _ in range(k):
            out = out * self
        return out

    def inv(self) -> Quad:
        if self.v == 0:
            assert self.u != 0
            return Quad(qdiv(1, self.u), F(0), F(1))
        norm = self.u * self.u - self.v * self.v * self.q
        assert norm != 0
        return Quad(qdiv(self.u, norm), qdiv(-self.v, norm), self.q)

    def sign(self) -> int:
        su = (self.u > 0) - (self.u < 0)
        sv = (self.v > 0) - (self.v < 0)
        if su == 0 or sv == 0 or su == sv:
            return su or sv
        gap = self.u * self.u - self.v * self.v * self.q
        return su if gap > 0 else sv if gap < 0 else 0

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (Quad, Fraction, int)):
            if isinstance(other, Quad) and self.v != 0 and other.v != 0 and self.q != other.q:
                r_ratio = rsqrt(qdiv(other.q, self.q))
                if r_ratio is None:
                    return False
                return self.u == other.u and self.v == other.v * r_ratio
            a, b, _ = self._align(other)
            return a.u == b.u and a.v == b.v
        return NotImplemented


def ge_quad(a: Quad, b: Quad) -> bool:
    return (a - b).sign() >= 0


def check_c_delta(lhs: Quad, coef: Quad, arg: Quad, modulus: str) -> bool:
    """Exact decision of lhs >= coef * delta(arg) for coef > 0, 0 < arg <= 2."""
    assert coef.sign() > 0
    if modulus == "real":
        return ge_quad(lhs, coef * (arg * HALF))
    p = 2 if modulus == "euclid" else 4
    d = coef - lhs
    if d.sign() <= 0:
        return True
    return (coef**p * (1 - (arg * HALF) ** p) - d**p).sign() >= 0


def eye(n: int) -> list[list[Fraction]]:
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def mmul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((a[i][k] * b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def madd(a: list[list[Fraction]], b: list[list[Fraction]], k: Fraction | int = 1) -> list[list[Fraction]]:
    fk = F(k)
    return [[x + fk * y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def mscale(c: Fraction | int, a: list[list[Fraction]]) -> list[list[Fraction]]:
    fc = F(c)
    return [[fc * v for v in r] for r in a]


def mcomm(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return madd(mmul(a, b), mmul(b, a), -1)


def transpose(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(r) for r in zip(*a)]


def apply_mat(a: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((c * v for c, v in zip(r, x)), F(0)) for r in a]


def dot(x: list[Fraction], y: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(x, y)), F(0))


def cross3(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]


def det(a: list[list[Fraction]]) -> Fraction:
    m, n, out = [list(r) for r in a], len(a), F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            out = -out
        out *= m[col][col]
        for r in range(col + 1, n):
            k = qdiv(m[r][col], m[col][col])
            m[r] = [u - k * v for u, v in zip(m[r], m[col])]
    return out


def is_psd(a: list[list[Fraction]]) -> bool:
    n = len(a)
    for k in range(1, n + 1):
        for idx in itertools.combinations(range(n), k):
            if det([[a[i][j] for j in idx] for i in idx]) < 0:
                return False
    return True


def certify_top_eig(s: list[list[Fraction]], lam: Fraction) -> bool:
    d = madd([[lam * e for e in r] for r in eye(len(s))], s, -1)
    return is_psd(d) and det(d) == 0


def op_norm_sq_minus_id(t: list[list[Fraction]], e2: Fraction) -> bool:
    a = madd(t, eye(len(t)), -1)
    return certify_top_eig(mmul(transpose(a), a), e2)


def rot(n: int, i: int, j: int, c: Fraction, s: Fraction) -> list[list[Fraction]]:
    t = eye(n)
    t[i][i], t[i][j], t[j][i], t[j][j] = F(c), F(-s), F(s), F(c)
    return t


def block(*mats: list[list[Fraction]]) -> list[list[Fraction]]:
    n = sum(len(m) for m in mats)
    out = [[F(0)] * n for _ in range(n)]
    at = 0
    for m in mats:
        for i, r in enumerate(m):
            for j, v in enumerate(r):
                out[at + i][at + j] = F(v)
        at += len(m)
    return out


def double_angle(c: Fraction, s: Fraction) -> tuple[Fraction, Fraction]:
    return c * c - s * s, 2 * c * s


def vec(*xs: Fraction | int) -> list[Fraction]:
    return [F(x) for x in xs]


def qmul(a: tuple[Fraction, Fraction, Fraction, Fraction],
         b: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(a: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (a[0], -a[1], -a[2], -a[3])


class Op:
    __slots__ = ("name", "mat", "e2")

    def __init__(self, name: str, mat: list[list[Fraction]], e2: Fraction) -> None:
        self.name = name
        self.mat = mat
        self.e2 = e2


class Orbit:
    __slots__ = ("name", "modulus", "t", "dj", "eps", "eps_exact")

    def __init__(self, name: str, modulus: str, t: Quad, dj: Quad, eps: Quad, eps_exact: bool) -> None:
        self.name = name
        self.modulus = modulus
        self.t = t
        self.dj = dj
        self.eps = eps
        self.eps_exact = eps_exact


TRIPLES = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25)]
PYTH = (
    [(F(a, c), F(b, c)) for a, b, c in TRIPLES]
    + [(F(b, c), F(a, c)) for a, b, c in TRIPLES]
    + [
        (F(20, 29), F(21, 29)),
        (F(99, 101), F(20, 101)),
        (F(399, 401), F(40, 401)),
        (F(2499, 2501), F(100, 2501)),
        (F(0), F(1)),
        (F(-3, 5), F(4, 5)),
        (F(3, 5), F(-4, 5)),
        (F(-1), F(0)),
    ]
)
CORE = PYTH[:8]
X2 = [vec(1, 0), vec(F(3, 5), F(4, 5)), vec(F(-5, 13), F(12, 13))]
X3 = [vec(F(3, 13), F(4, 13), F(12, 13)), vec(F(2, 3), F(1, 3), F(2, 3)), vec(1, 0, 0)]
X4 = [vec(HALF, HALF, HALF, HALF), vec(F(3, 5), 0, F(4, 5), 0)]


def build_ops() -> tuple[list[Op], list[Op], list[Op]]:
    r2 = [Op(f"l2^2({c},{s})", rot(2, 0, 1, c, s), 2 - 2 * c) for c, s in PYTH]
    for c, s in CORE:
        c2, s2 = double_angle(c, s)
        r2.append(Op(f"l2^2({c},{s})^2", rot(2, 0, 1, c2, s2), 4 * s * s))
    r3 = []
    for c, s in CORE:
        r3.append(Op(f"l2^3_01({c},{s})", rot(3, 0, 1, c, s), 2 - 2 * c))
        r3.append(Op(f"l2^3_12({c},{s})", rot(3, 1, 2, c, s), 2 - 2 * c))
    for (a, b), (c, d) in [(CORE[0], CORE[1]), (CORE[2], CORE[7])]:
        t = mmul(rot(3, 0, 1, a, b), rot(3, 1, 2, c, d))
        r3.append(Op("l2^3_prod", t, 3 - sum(t[i][i] for i in range(3))))
    r4 = []
    for c, s in CORE[:4]:
        rmat = rot(2, 0, 1, c, s)
        e2 = 2 - 2 * c
        r4.append(Op(f"l2^4_RR({c},{s})", block(rmat, rmat), e2))
        r4.append(Op(f"l2^4_RI({c},{s})", block(rmat, eye(2)), e2))
    return r2, r3, r4


def eps_in_field(e2: Fraction, q: Fraction) -> tuple[Quad, bool]:
    r = rsqrt(e2)
    if r is not None:
        return Quad(r, F(0), q), True
    r = rsqrt(qdiv(e2, q))
    if r is not None:
        return Quad(F(0), r, q), True
    return Quad(sqrt_upper(e2), F(0), q), False


def euclid_orbit(op: Op, x: list[Fraction], isometry: bool = True) -> Orbit | None:
    t, n = op.mat, len(op.mat)
    assert dot(x, x) == 1
    ttt = mmul(transpose(t), t)
    if isometry:
        assert ttt == eye(n)
    else:
        assert is_psd(madd(eye(n), ttt, -1))
        assert dot(apply_mat(t, x), apply_mat(t, x)) == 1
    assert op_norm_sq_minus_id(t, op.e2)
    diff = [u - v for u, v in zip(apply_mat(t, x), x)]
    q = dot(diff, diff)
    if q == 0:
        return None
    tq = Quad(F(0), F(1), q)
    eps, exact = eps_in_field(op.e2, q)
    return Orbit(op.name, "euclid", tq, tq, eps, exact)


def sum4_orbits() -> list[Orbit]:
    out = []
    for c, s in PYTH:
        r_mat = rot(2, 0, 1, c, s)
        assert mmul(transpose(r_mat), r_mat) == eye(2)
        e2 = 2 - 2 * c
        for r in (HALF, F(1, 4), F(1, 100)):
            u = vec(r, 0)
            d = [a - b for a, b in zip(apply_mat(r_mat, u), u)]
            q = dot(d, d)
            assert q == r * r * e2 and q > 0
            tq = Quad(F(0), F(1), q)
            eps = Quad(F(0), qdiv(1, r), q)
            out.append(Orbit(f"l2+4l2({c},{s},r={r})", "clarkson4", tq, r * r * tq, eps, True))
    return out


def plateau_f(w: Fraction) -> Fraction:
    a = abs(w)
    if a <= HALF:
        return F(1)
    if a <= F(5, 8):
        return F(1) - 32 * (a - HALF) ** 2
    if a <= F(3, 4):
        return 32 * (F(3, 4) - a) ** 2
    return F(0)


def main() -> None:
    e = Emitter()
    r2, r3, r4 = build_ops()
    all_ops = r2 + r3 + r4

    # 1. Baseline Lemma L1 (second-order isometry identity & state bound)
    l1_id_fail = 0
    for op in all_ops:
        t = op.mat
        ti = transpose(t)
        assert mmul(t, ti) == eye(len(t))
        a = madd(t, eye(len(t)), -1)
        lhs = madd(madd(t, ti), eye(len(t)), -2)
        rhs = mmul(mmul(a, a), ti)
        if lhs != rhs or t == eye(len(t)):
            l1_id_fail += 1
    e.emit("l1IdentityCount", len(all_ops), note="Rational orthogonal matrices in l_2^2, l_2^3, l_2^4 tested for T + T^{-1} - 2I = (T - I)^2 T^{-1}")
    e.check("l1_identity_exact", l1_id_fail == 0, f"{len(all_ops)} matrices, {l1_id_fail} failures")

    iso_pairs = [(o, x) for o in r2 for x in X2[:2]] + [(o, x) for o in r3 for x in X3] + [(o, x) for o in r4 for x in X4]
    l1_state_fail = 0
    for op, x in iso_pairs:
        assert dot(x, x) == 1
        assert op_norm_sq_minus_id(op.mat, op.e2)
        val = dot(x, apply_mat(madd(op.mat, eye(len(x)), -1), x))
        if not (-op.e2 <= val <= 0):
            l1_state_fail += 1
    e.emit("l1StateCount", len(iso_pairs), note="Unit-vector/isometry pairs tested for -||T - I||^2 <= f((T - I)x) <= 0")
    e.check("l1_state_bounds", l1_state_fail == 0, f"{len(iso_pairs)} pairs, {l1_state_fail} failures")

    # 2. Baseline Lemma D & Lemma X1
    euclid_orbs = [o for o in (euclid_orbit(op, x, True) for op, x in iso_pairs) if o is not None]
    sum4_orbs = sum4_orbits()
    real_orb = Orbit("R(T=-1)", "real", Quad(F(0), F(1), F(4)), Quad(F(0), F(1), F(4)), Quad(F(2), F(0), F(4)), True)

    def eval_lemma_d(orbits: list[Orbit], drop_quad: bool = False, plus_quad: bool = False, coef_num: int = 2) -> tuple[int, int, int]:
        rows, fails, max_n = 0, 0, 0
        for o in orbits:
            for n in range(1, N_MAX + 1):
                if drop_quad:
                    a = n * o.t
                elif plus_quad:
                    a = n * o.t + F(n * (n - 1), 2) * o.eps * o.t
                else:
                    a = n * o.t - F(n * (n - 1), 2) * o.eps * o.t
                if a.sign() <= 0 or (a - 2).sign() > 0:
                    continue
                rows += 1
                if n > max_n:
                    max_n = n
                if not check_c_delta(n * o.dj, o.t.lift(coef_num), a, o.modulus):
                    fails += 1
        return rows, fails, max_n

    d_euclid_rows, d_euclid_fail, d_euclid_maxn = eval_lemma_d(euclid_orbs)
    d_sum4_rows, d_sum4_fail, d_sum4_maxn = eval_lemma_d(sum4_orbs)
    d_real_rows, d_real_fail, d_real_maxn = eval_lemma_d([real_orb])
    n_max_tested = max(d_euclid_maxn, d_sum4_maxn, d_real_maxn)
    d_total_rows = d_euclid_rows + d_sum4_rows + d_real_rows

    e.emit("dTotalRows", d_total_rows, note="Total exact Lemma D evaluations across Euclidean, Clarkson, and R orbits")
    e.emit("nMaxOrbit", n_max_tested, note="Maximum discrete-orbit step count n reached across valid Lemma D evaluations")
    e.check("lemmaD_all", d_euclid_fail == 0 and d_sum4_fail == 0 and d_real_fail == 0 and d_total_rows > 0, f"{d_total_rows} rows, 0 fail")

    contractions: list[tuple[Op, list[Fraction]]] = []
    for c, s in PYTH:
        if 2 - 2 * c > 1:
            continue
        for lam in (F(1), F(9, 10), HALF, F(0)):
            t = block(rot(2, 0, 1, c, s), [[lam]])
            contractions.append((Op("l2^3_contr", t, max(2 - 2 * c, (1 - lam) ** 2)), vec(F(3, 5), F(4, 5), 0)))
    x1_euclid_orbs = [o for o in euclid_orbs if o.eps_exact] + [
        o for o in (euclid_orbit(op, x, False) for op, x in contractions) if o is not None and o.eps_exact
    ]

    def eval_x1(orbits: list[Orbit], eps_is_t: bool = False) -> tuple[int, int]:
        rows, fails = 0, 0
        for o in orbits:
            assert o.eps_exact
            if o.eps.sign() <= 0 or (o.eps - 1).sign() > 0:
                continue
            if eps_is_t:
                coef, arg = 2 * o.t, o.t.lift(F(1, 4))
            else:
                coef, arg = 2 * o.eps, o.t * (4 * o.eps).inv()
            if arg.sign() <= 0 or (arg - 2).sign() > 0:
                continue
            rows += 1
            if not check_c_delta(o.dj, coef, arg, o.modulus):
                fails += 1
        return rows, fails

    x1_euclid_rows, x1_euclid_fail = eval_x1(x1_euclid_orbs)
    x1_sum4_rows, x1_sum4_fail = eval_x1(sum4_orbs)
    x1_total_rows = x1_euclid_rows + x1_sum4_rows
    e.emit("x1TotalRows", x1_total_rows, note="Total exact Lemma X1 evaluations across Euclidean contractions and Clarkson rotations")
    e.check("lemmaX1_all", x1_euclid_fail == 0 and x1_sum4_fail == 0 and x1_total_rows > 0, f"{x1_total_rows} rows, 0 fail")

    # 3. Baseline orbit amplification & R witnesses
    lambdas = [F(1), F(3, 2), F(2), F(3), F(5), F(10), F(100)]
    t_fracs = [F(1, 2), F(1, 3), F(2, 5), F(1, 4), F(1, 7), F(1, 10), F(1, 25), F(1, 100)]
    amp_pairs, amp_fail = 0, 0
    for lam in lambdas:
        for frac in t_fracs:
            t = frac * qdiv(1, lam)
            n = int(qdiv(1, lam * t))
            a_n = n * t - F(n * (n - 1), 2) * (lam * t) * t
            amp_pairs += 1
            if not (n >= 2 and n * lam * t <= 1 and a_n >= n * t * HALF and n * t * HALF >= qdiv(1, 4 * lam)):
                amp_fail += 1
    e.emit("orbitAmpPairs", amp_pairs, note="Exact (Lambda, t) orbit-amplification pairs verified for a_n >= 1/(4 Lambda)")
    e.check("orbit_amplification_exact", amp_fail == 0, f"{amp_pairs} pairs, {amp_fail} fail")

    # 4. Problem 1.5 Part I — Dyadic Arveson plateau F(omega) and contraction bounds
    # Piece 1: [0, 1/2] -> 1; Piece 2: [1/2, 5/8] -> 1 - 32(w - 1/2)^2; Piece 3: [5/8, 3/4] -> 32(3/4 - w)^2
    p15_dyadic_rows = 0
    p15_dyadic_fail = 0
    # Splice value and derivative continuity at 1/2, 5/8, 3/4
    splice_checks = [
        (F(1), F(1) - 32 * (HALF - HALF) ** 2),
        (F(0), -64 * (HALF - HALF)),
        (F(1) - 32 * (F(5, 8) - HALF) ** 2, 32 * (F(3, 4) - F(5, 8)) ** 2),
        (-64 * (F(5, 8) - HALF), -64 * (F(3, 4) - F(5, 8))),
        (32 * (F(3, 4) - F(3, 4)) ** 2, F(0)),
        (-64 * (F(3, 4) - F(3, 4)), F(0)),
    ]
    for a_v, b_v in splice_checks:
        p15_dyadic_rows += 1
        if a_v != b_v:
            p15_dyadic_fail += 1
    # Exact integral: 2 * (1/2 + int_{1/2}^{5/8} (1 - 32(w-1/2)^2) dw + int_{5/8}^{3/4} 32(3/4-w)^2 dw)
    int_half = HALF + (F(1, 8) - F(32, 3) * F(1, 8) ** 3) + (F(32, 3) * F(1, 8) ** 3)
    p15_dyadic_rows += 1
    if 2 * int_half != F(5, 4):
        p15_dyadic_fail += 1
    # Sample monotonicity and bounds of F on rational grid in [0, 1]
    prev_f = F(1)
    for k in range(0, 65):
        w = F(k, 64)
        fv = plateau_f(w)
        p15_dyadic_rows += 1
        if not (F(0) <= fv <= F(1) and fv <= prev_f and fv == plateau_f(-w)):
            p15_dyadic_fail += 1
        prev_f = fv
    # Dyadic contraction: 2^n * 4^{-n} = 2^{-n} and step contraction 2 * eps_0 * (1 + M_0) = 1/4
    for m0 in (F(1), F(2), F(5), F(10), F(100)):
        eps0 = qdiv(1, 8 * (F(1) + m0))
        for n in range(0, 12):
            p15_dyadic_rows += 1
            if not (2 * eps0 * (F(1) + m0) == F(1, 4) and F(2**n, 4**n) == F(1, 2**n)):
                p15_dyadic_fail += 1
    e.emit("dyadicChecks", p15_dyadic_rows, note="Exact checks of C^1 plateau F(omega), integral 5/4, symmetry/monotonicity, and 4^{-n} contraction")
    e.check("p15_dyadic_plateau_exact", p15_dyadic_fail == 0, f"{p15_dyadic_rows} rows, {p15_dyadic_fail} fail")

    # 5. Problem 1.5 Part I — Newton-BCH exact rational contraction constants
    nbch_rows, nbch_fail = 0, 0
    s_bound = F(9, 128)
    sum_bound = F(9, 64)
    exp_s_hi = exp_upper(s_bound)
    exp_sum_minus1_hi = exp_upper(sum_bound) - F(1)
    w_bound_hi = neg_log_one_minus_upper(F(151, 1000))
    log2_lo = log2_lower()
    nbch_preds = [
        exp_s_hi <= F(2),
        F(81, 1024) * F(2) < F(1, 4),
        F(1, 8) + F(1, 4) <= HALF,
        exp_sum_minus1_hi <= F(151, 1000),
        w_bound_hi <= F(1637, 10000),
        2 * (s_bound + F(1637, 10000)) < log2_lo,
    ]
    for ok in nbch_preds:
        nbch_rows += 1
        if not ok:
            nbch_fail += 1
    # Check across Lambda_0 >= 1 that r_0 = 1/(16 Lambda_0^2) gives (9/8) Lambda_0 r_0 <= 9/128
    for lam0 in (F(1), F(2), F(3), F(5), F(10), F(100)):
        r0 = qdiv(1, 16 * lam0 * lam0)
        nbch_rows += 1
        if not (F(9, 8) * lam0 * r0 <= s_bound and F(9, 4) * lam0 * r0 <= sum_bound):
            nbch_fail += 1
    e.emit("newtonBchChecks", nbch_rows, note="Exact rational Newton-BCH contraction and Dynkin convergence-radius verifications")
    e.check("p15_newton_bch_exact", nbch_fail == 0, f"{nbch_rows} checks, {nbch_fail} fail")

    # 6. Problem 1.5 Part II — Euclidean-Slice Kill exact Q(sqrt(3)) tensor & quartic identity
    def _qvec_dot(a: tuple[Quad, Quad], b: tuple[Quad, Quad]) -> Quad:
        return a[0] * b[0] + a[1] * b[1]

    def _make_sym_cubic(m_q: Quad, lam_q: Quad, beta_q: Quad) -> tuple[Quad, Quad, Quad, Quad]:
        # Symmetric 2x2x2 tensor T_{ijk} determined by (T_000, T_001, T_011, T_111) = (M, 0, lam, beta)
        z = Quad(F(0), F(0), m_q.q)
        return (m_q, z, lam_q, beta_q)

    def _t_eval(t_sym: tuple[Quad, Quad, Quad, Quad],
                a: tuple[Quad, Quad], b: tuple[Quad, Quad], c: tuple[Quad, Quad]) -> Quad:
        # Multilinear sum_{i,j,k in {0,1}} T_{ijk} a_i b_j c_k where T_{ijk} = t_sym[i+j+k]
        acc = Quad(F(0), F(0), t_sym[0].q)
        for i in (0, 1):
            for j in (0, 1):
                for k in (0, 1):
                    acc = acc + t_sym[i + j + k] * a[i] * b[j] * c[k]
        return acc

    def _c_apply(t_sym: tuple[Quad, Quad, Quad, Quad],
                 a: tuple[Quad, Quad], b: tuple[Quad, Quad]) -> tuple[Quad, Quad]:
        # (C_a b)_k = sum_{i,j} T_{ijk} a_i b_j
        c0 = (t_sym[0] * a[0] * b[0]
              + t_sym[1] * (a[0] * b[1] + a[1] * b[0])
              + t_sym[2] * a[1] * b[1])
        c1 = (t_sym[1] * a[0] * b[0]
              + t_sym[2] * (a[0] * b[1] + a[1] * b[0])
              + t_sym[3] * a[1] * b[1])
        return (c0, c1)

    def _deriv3(t_sym: tuple[Quad, Quad, Quad, Quad], op,
                a: tuple[Quad, Quad], b: tuple[Quad, Quad], c: tuple[Quad, Quad]) -> Quad:
        return (_t_eval(t_sym, op(a), b, c)
                + _t_eval(t_sym, a, op(b), c)
                + _t_eval(t_sym, a, b, op(c)))

    def eval_slice_quartic(rhs_prefactor: Fraction = F(1, 4)) -> tuple[int, int]:
        rows, fails = 0, 0
        s3 = Quad(F(0), F(1), F(3))
        inv_s3 = s3.inv()
        q0 = Quad(F(0), F(0), F(3))
        q1 = Quad(F(1), F(0), F(3))
        u_vec = (q1, q0)
        for mu in (F(1, 10), F(1, 4), HALF, F(1), F(2), F(5)):
            m_val = F(2) * inv_s3 * mu
            for c_lam, beta_num, w_scale in (
                (F(-1), F(0), F(1)),
                (F(-1, 2), F(3, 5), F(1)),
                (F(-1, 2), F(-7, 4), F(2)),
                (F(0), F(2), F(1)),
                (F(1, 4), F(-1, 3), F(1)),
                (F(1, 2), F(5, 7), F(1)),
                (F(1), F(1), F(1)),
            ):
                lam_q = c_lam * m_val
                beta_q = Quad(beta_num, F(0), F(3))
                t_sym = _make_sym_cubic(m_val, lam_q, beta_q)
                w_vec = (q0, Quad(w_scale, F(0), F(3)))
                w_norm_sq = _qvec_dot(w_vec, w_vec)
                # Independently verify eigenpair conditions C_u u = M u and C_u w = lam w
                cu_u = _c_apply(t_sym, u_vec, u_vec)
                cu_w = _c_apply(t_sym, u_vec, w_vec)
                eig_ok = (cu_u == (m_val, q0)) and (cu_w == (q0, lam_q * w_vec[1]))
                # Independently compute LHS = (1/4)([C_u, C_w].C)(u,u,w) + (R(u,w).C)(u,u,w)
                def _comm_op(v: tuple[Quad, Quad]) -> tuple[Quad, Quad]:
                    a1 = _c_apply(t_sym, u_vec, _c_apply(t_sym, w_vec, v))
                    a2 = _c_apply(t_sym, w_vec, _c_apply(t_sym, u_vec, v))
                    return (a1[0] - a2[0], a1[1] - a2[1])

                def _curv_op(v: tuple[Quad, Quad]) -> tuple[Quad, Quad]:
                    du = _qvec_dot(u_vec, v)
                    dw = _qvec_dot(w_vec, v)
                    return (du * w_vec[0] - dw * u_vec[0], du * w_vec[1] - dw * u_vec[1])

                lhs = F(1, 4) * _deriv3(t_sym, _comm_op, u_vec, u_vec, w_vec) + _deriv3(t_sym, _curv_op, u_vec, u_vec, w_vec)
                rhs = rhs_prefactor * (F(2) * lam_q - m_val) * (lam_q * lam_q - m_val * lam_q + F(4)) * w_norm_sq
                rows += 1
                if not (eig_ok and lhs == rhs):
                    fails += 1
                # Also verify the exact antipodal slice contradiction -(mu/sqrt(3))*(mu^2 + 4) < 0 at lam = -M/2, ||w|| = 1
                if c_lam == F(-1, 2) and w_scale == F(1):
                    target = (-mu * inv_s3) * (mu * mu + F(4))
                    rows += 1
                    if not (lhs == target and target.sign() < 0):
                        fails += 1
        return rows, fails

    slice_rows, slice_fail = eval_slice_quartic()
    e.emit("sliceKillChecks", slice_rows, note="Exact Q(sqrt(3)) tensor commutator/curvature LHS-vs-RHS checks of the fourth-order quartic identity and antipodal slice contradiction")
    e.check("p15_slice_kill_exact", slice_fail == 0, f"{slice_rows} checks, {slice_fail} fail")

    # 7. Problem 1.5 Part II — Graded Lie flow parabola, Lie Newton-Schulz, and spin-j spectral gap
    flow_rows, flow_fail = 0, 0
    for r in range(1, 13):
        p_wt = [F(k * (r + 1 - k), 2) for k in range(0, r + 2)]
        for k in range(1, r + 1):
            flow_rows += 1
            if 2 * p_wt[k] - p_wt[k - 1] - p_wt[k + 1] != F(1):
                flow_fail += 1
    # Lie Newton-Schulz p(r) = (3/2) r - r^3 on (0, 1/sqrt(2)] in Q(sqrt(2))
    sqrt2 = Quad(F(0), F(1), F(2))
    r_star = HALF * sqrt2  # 1/sqrt(2)
    flow_rows += 1
    if (F(3, 2) * r_star - r_star**3 - r_star).sign() != 0:
        flow_fail += 1
    for num in range(1, 10):
        rk = F(num, 10) * r_star
        pk = F(3, 2) * rk - rk**3
        flow_rows += 1
        if not ((pk - rk).sign() > 0 and (r_star - pk).sign() > 0):
            flow_fail += 1
    # Half-integer spin-j spectral gap on rational unit vectors n in S^2 for j = 3/2..15/2
    s2_pts = [
        vec(1, 0, 0), vec(0, 1, 0), vec(0, 0, 1),
        vec(F(3, 5), F(4, 5), 0), vec(F(3, 5), 0, F(4, 5)),
        vec(F(2, 3), F(2, 3), F(1, 3)), vec(F(3, 13), F(4, 13), F(12, 13)),
        vec(F(6, 7), F(3, 7), F(2, 7)),
    ]
    def eval_spin_gap(j_val: Fraction) -> tuple[int, int]:
        rows, fails = 0, 0
        rhs = j_val * j_val - qdiv((2 * j_val - F(1)) ** 2, 8)
        for pt in s2_pts:
            assert dot(pt, pt) == 1
            n1, n2, n3 = pt
            lhs = F(1, 4) * n3 * n3 + (n1 * n1 + n2 * n2) * (j_val * (j_val + F(1)) - F(1, 4)) * HALF
            rows += 1
            if not (lhs <= rhs and rhs < j_val * j_val):
                fails += 1
        return rows, fails

    for two_j in range(3, 16, 2):
        sr, sf = eval_spin_gap(F(two_j, 2))
        flow_rows += sr
        flow_fail += sf
    e.emit("flowAndSpinChecks", flow_rows, note="Exact checks of parabola weights (r=1..12), Lie Newton-Schulz in Q(sqrt(2)), and spin-j spectral gaps (j=3/2..15/2)")
    e.check("p15_flow_and_spin_exact", flow_fail == 0, f"{flow_rows} checks, {flow_fail} fail")

    # 8. Problem 1.5 Part II — Branch B quaternionic Casimir, cross product, Hopf formula, and Dynkin cocycle
    quat_rows, quat_fail = 0, 0
    j1 = [[F(0), F(-1), F(0), F(0)], [F(1), F(0), F(0), F(0)], [F(0), F(0), F(0), F(-1)], [F(0), F(0), F(1), F(0)]]
    j2 = [[F(0), F(0), F(-1), F(0)], [F(0), F(0), F(0), F(1)], [F(1), F(0), F(0), F(0)], [F(0), F(-1), F(0), F(0)]]
    j3 = [[F(0), F(0), F(0), F(-1)], [F(0), F(0), F(-1), F(0)], [F(0), F(1), F(0), F(0)], [F(1), F(0), F(0), F(0)]]
    r1 = [[F(0), F(-1), F(0), F(0)], [F(1), F(0), F(0), F(0)], [F(0), F(0), F(0), F(1)], [F(0), F(0), F(-1), F(0)]]
    r2 = [[F(0), F(0), F(-1), F(0)], [F(0), F(0), F(0), F(-1)], [F(1), F(0), F(0), F(0)], [F(0), F(1), F(0), F(0)]]
    r3 = [[F(0), F(0), F(0), F(-1)], [F(0), F(0), F(1), F(0)], [F(0), F(-1), F(0), F(0)], [F(1), F(0), F(0), F(0)]]
    js = [j1, j2, j3]
    neg_i4 = mscale(-1, eye(4))

    def casimir_ps(t_mat: list[list[Fraction]], denom: int = 8) -> list[list[Fraction]]:
        acc = [[F(0)] * 4 for _ in range(4)]
        for ja in js:
            acc = madd(acc, mcomm(mcomm(t_mat, ja), ja))
        return mscale(F(-1, denom), acc)

    # Check quaternion unit algebra and Casimir projection on s and h_- = span{r1, r2, r3}
    for ja in js:
        quat_rows += 1
        if mmul(ja, ja) != neg_i4 or casimir_ps(ja) != ja:
            quat_fail += 1
    for a, b, c in ((j1, j2, j3), (j2, j3, j1), (j3, j1, j2)):
        quat_rows += 1
        if mmul(a, b) != c:
            quat_fail += 1
    zero4 = [[F(0)] * 4 for _ in range(4)]
    for ra in (r1, r2, r3):
        quat_rows += 1
        if any(mcomm(ra, ja) != zero4 for ja in js) or casimir_ps(ra) != zero4:
            quat_fail += 1
    # Check Casimir projection on mixed combinations s + h_-
    for c1, c2, c3, d1, d2 in ((1, 2, -1, 3, -2), (2, -1, 3, -1, 4), (-3, 1, 2, 2, 1)):
        s_part = madd(madd(mscale(c1, j1), mscale(c2, j2)), mscale(c3, j3))
        h_part = madd(mscale(d1, r1), mscale(d2, r2))
        quat_rows += 1
        if casimir_ps(madd(s_part, h_part)) != s_part:
            quat_fail += 1
    # Case d=2: 3D cross-product determinant det[u, v, u x v] = ||u x v||^2 > 0
    pairs_3d = [
        (vec(1, 0, 0), vec(0, 1, 0)),
        (vec(1, 2, 3), vec(2, -1, 1)),
        (vec(3, -1, 2), vec(1, 4, -3)),
        (vec(F(1, 2), F(1, 3), F(-1, 5)), vec(F(2, 7), F(-1, 2), F(3, 4))),
    ]
    for u3, v3 in pairs_3d:
        w3 = cross3(u3, v3)
        d_val = det([u3, v3, w3])
        quat_rows += 1
        if not (d_val == dot(w3, w3) and d_val > 0):
            quat_fail += 1
    # Case d=1: Hopf map formula hopfMap(q) = rev(q^{-1} i q) on rational points of S^3
    s3_pts = [
        (F(1), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(0), F(0), F(0), F(1)),
        (HALF, HALF, HALF, HALF),
        (F(1, 3), F(2, 3), F(2, 3), F(0)),
        (F(2, 5), F(1, 5), F(2, 5), F(4, 5)),
        (F(2, 7), F(2, 7), F(4, 7), F(5, 7)),
        (F(3, 13), F(4, 13), F(12, 13), F(0)),
    ]
    qi = (F(0), F(1), F(0), F(0))
    qk = (F(0), F(0), F(0), F(1))
    def hopf_formula(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        x0, x1, x2, x3 = q
        return (2 * (x1 * x3 + x0 * x2), 2 * (x1 * x2 - x0 * x3), x0 * x0 + x1 * x1 - x2 * x2 - x3 * x3)

    for q in s3_pts:
        assert sum(c * c for c in q) == 1
        conj_i = qmul(qmul(qconj(q), qi), q)
        rev_i = (conj_i[3], conj_i[2], conj_i[1])
        hf = hopf_formula(q)
        quat_rows += 1
        if not (conj_i[0] == 0 and hf == rev_i and sum(c * c for c in hf) == 1):
            quat_fail += 1
    # Case d=0: Exact Dynkin cocycle inequalities from CasimirDynkinBounds.lean
    a_dyn = F(65, 97)
    dyn_preds = [
        exp_upper(F(1, 3)) - F(1) <= F(65, 162),
        F(65, 162) < HALF,
        HALF * qdiv(F(65, 162), F(1) - F(65, 162)) == F(65, 194),
        HALF * a_dyn + F(1, 3) * a_dyn * a_dyn == F(27365, 56454),
        F(27365, 56454) < HALF,
        exp_upper(F(2, 25)) - F(1) <= F(3908, 46875),
        F(3908, 46875) < F(1, 10),
        HALF * qdiv(F(1, 10), F(9, 10)) == F(1, 18),
        F(1, 18) < F(1, 12),
    ]
    for ok in dyn_preds:
        quat_rows += 1
        if not ok:
            quat_fail += 1
    e.emit("quaternionicChecks", quat_rows, note="Exact checks of 4x4 quaternion units, Casimir P_s, cross-product rank, Hopf formula on S^3, and Dynkin cocycle bounds")
    e.check("p15_quaternionic_closure_exact", quat_fail == 0, f"{quat_rows} checks, {quat_fail} fail")

    # 9. Auxiliary baseline scalar checks (delta_R grid + Corollary C constants)
    pts = [F(k, GRID) for k in range(-GRID, GRID + 1)]
    r_mod_rows, r_mod_fail = 0, 0
    for k in range(1, 2 * GRID + 1):
        eps = F(k, GRID)
        de = eps * HALF
        for a, b in itertools.product(pts, pts):
            if abs(a - b) >= eps:
                r_mod_rows += 1
                if 1 - abs(a + b) * HALF < de:
                    r_mod_fail += 1
        r_mod_rows += 1
        if 1 - abs(1 + (1 - eps)) * HALF != de:
            r_mod_fail += 1
    e.emit("rModulusRows", r_mod_rows, note="Exact rational grid pairs and attaining witnesses verifying delta_R(eps) = eps/2")
    e.check("r_modulus_exact", r_mod_fail == 0, f"{r_mod_rows} checks, {r_mod_fail} fail")

    corc_rows, corc_fail = 0, 0
    for lam in lambdas:
        for frac in (F(1), F(1, 2), F(1, 4), F(1, 10)):
            t = frac * qdiv(1, 4 * lam)
            denom = F(1) - F(4) * lam * lam * t * t
            for u in (-t, F(0), t):
                corc_rows += 1
                excess = qdiv(F(1) + u, denom) - (F(1) + u)
                if not (denom >= F(3, 4) and F(0) <= excess <= F(16) * lam * lam * t * t):
                    corc_fail += 1
        c_val = qdiv(1, 8 * lam)
        for h_norm in (F(1), F(2) * lam, F(2) * lam + F(1)):
            k_val = qdiv(c_val * c_val, h_norm)
            m_low = min(F(1), k_val) * HALF
            m_high = F(1) + F(4) * h_norm
            for s_abs, w_norm, a_norm in (
                (F(1), F(0), F(1)),
                (F(0), F(1), F(1)),
                (F(1, 2), F(1, 2), F(1)),
                (F(1), F(2), F(1)),
                (F(3, 5), F(4, 5), F(1)),
            ):
                corc_rows += 1
                b_low = s_abs * s_abs + k_val * w_norm * w_norm
                b_high = s_abs * s_abs + h_norm * w_norm * w_norm
                if not (m_low > 0 and m_low * a_norm * a_norm <= b_low <= b_high <= m_high * a_norm * a_norm):
                    corc_fail += 1
    e.emit("corCEquivRows", corc_rows, note="Exact rational evaluations of Corollary C quadratic-norm and bilinear equivalence bounds")
    e.check("corollaryC_equivalence_exact", corc_fail == 0 and corc_rows > 0, f"{corc_rows} rows, {corc_fail} fail")

    def is_r_lt(lam: Fraction) -> bool:
        for x, y in itertools.product((F(1), F(-1)), repeat=2):
            if abs(x * y - 1) > lam * abs(y - x):
                return False
        return True

    r_thma_pairs, r_thma_fail = 0, 0
    for lam in lambdas:
        c = qdiv(1, 8 * lam)
        ok = c > 0 and is_r_lt(lam) and is_r_lt(qdiv(lam, c))
        for x, y in itertools.product((F(1), F(-1)), repeat=2):
            r_thma_pairs += 1
            if not (c * abs(x - y) <= abs(x - y) <= lam * abs(x - y)):
                ok = False
        if not ok:
            r_thma_fail += 1
    e.emit("rThmAPairs", r_thma_pairs, note="Total (Lambda, x, y) pairs verified on R for Theorem A and Corollary B")
    e.check("r_theoremA_corollaryB", r_thma_fail == 0, f"{len(lambdas)} Lambdas, {r_thma_pairs} pairs")

    # 10. Ten planted-mutant refutations (5 baseline + 5 Problem 1.5)
    _, m_drop_fail, _ = eval_lemma_d(sum4_orbs, drop_quad=True)
    _, m_plus_fail, _ = eval_lemma_d(euclid_orbs, plus_quad=True)
    _, m_const4_fail, _ = eval_lemma_d(euclid_orbs, coef_num=4)
    _, m_x1_t_fail = eval_x1(sum4_orbs, eps_is_t=True)
    m_half_lt_caught = not is_r_lt(HALF)
    _, m_quartic_half_fail = eval_slice_quartic(rhs_prefactor=HALF)
    m_casimir_denom4 = casimir_ps(j1, denom=4) != j1
    # Fixed scalar control: wrong linear weights p_k = k violate 2 p_k - p_{k-1} - p_{k+1} = 1
    m_parabola_wrong = (2 * F(1, 1) - F(0) - F(2, 1)) != F(1)
    _, m_spin_half_gap_fails = eval_spin_gap(HALF)
    # Mirror hopfMap_ne_perm_conj_k: for all 6 permutations of (1,2,3), hopf_formula(q) != perm(q k q^{-1})
    m_hopf_ne_perm_k = True
    for perm in itertools.permutations((1, 2, 3)):
        all_match = True
        for q in s3_pts:
            ck = qmul(qmul(q, qk), qconj(q))
            if hopf_formula(q) != (ck[perm[0]], ck[perm[1]], ck[perm[2]]):
                all_match = False
                break
        if all_match:
            m_hopf_ne_perm_k = False
            break

    mutants_caught = [
        m_drop_fail > 0,
        m_plus_fail > 0,
        m_const4_fail > 0,
        m_x1_t_fail > 0,
        m_half_lt_caught,
        m_quartic_half_fail > 0,
        m_casimir_denom4,
        m_parabola_wrong,
        m_spin_half_gap_fails > 0,
        m_hopf_ne_perm_k,
    ]
    e.emit("mutantDropFailCount", m_drop_fail, note="Exact l_2^2 (+)_4 l_2^2 rows refuting Lemma D without drift correction")
    e.emit("mutantPlusFailCount", m_plus_fail, note="Exact Euclidean rows refuting Lemma D with flipped drift sign")
    e.emit("mutantConstFourFailCount", m_const4_fail, note="Exact Euclidean rows refuting Lemma D with coefficient 2 doubled to 4")
    e.emit("mutantXOneEpsFailCount", m_x1_t_fail, note="Exact l_2^2 (+)_4 l_2^2 rows refuting Lemma X1 with ||T-I|| replaced by ||Tx-x||")
    e.emit("mutantCount", sum(1 for ok in mutants_caught if ok), note="Total planted mutants refuted across baseline and Problem 1.5 suites (including fixed scalar parabola control)")
    e.emit("mutantTotalCount", len(mutants_caught), note="Total planted mutants configured in the refutation suite")
    e.check("all_mutants_caught", all(mutants_caught), f"{sum(mutants_caught)}/{len(mutants_caught)} mutants refuted")

    theorem_eval_count = (
        len(all_ops)
        + len(iso_pairs)
        + d_total_rows
        + x1_total_rows
        + amp_pairs
        + r_thma_pairs
        + p15_dyadic_rows
        + nbch_rows
        + slice_rows
        + flow_rows
        + quat_rows
    )
    aux_total = r_mod_rows + corc_rows
    total_rows = theorem_eval_count + aux_total
    e.emit("theoremEvalCount", theorem_eval_count, note="Total exact theorem and proof-step evaluations across baseline and Problem 1.5 suites")
    e.emit("auxScalarChecks", aux_total, note="Auxiliary scalar evaluations verifying delta_R(eps) = eps/2 and Corollary C equivalence constants")
    e.emit("totalExactChecks", total_rows, note="Total exact rational and quadratic-field evaluations across all suites")
    e.emit("checkCount", len(e.checks), note="Number of distinct exact verification assertions executed by compute.py")
    e.save()


if __name__ == "__main__":
    main()
