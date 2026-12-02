# Formalization statement: bi-Lipschitz duality and Hilbert-space isomorphism for Lipschitz-transitive Banach spaces

Cited external theorem: `citation-1906.09279-cor-2-13.md` (the sole external hypothesis).

## Definitions

X is a real Banach space, S_X its unit sphere, X* its dual, Iso(X) its surjective linear isometries,
‖·‖ the operator norm on bounded operators.

- A norming functional of a unit vector x is f in X* with ‖f‖ ≤ 1 and f(x) = 1 (then ‖f‖ = 1).
- X is smooth when every unit vector has exactly one norming functional, written J(x).
- Λ-Lipschitz-transitive (Λ-LT; 2109.01906 Def 2.1): for all x, y in S_X there is T in Iso(X) with
  Tx = y and ‖T − I‖ ≤ Λ‖y − x‖.
- Modulus of convexity: δ_X(ε) = inf{1 − ‖(a + b)/2‖ : a, b in the unit ball, ‖a − b‖ ≥ ε}, 0 < ε ≤ 2.
- Uniformly micro-semitransitive (1906.09279 Def 2.2): there is β : (0, 2) → (0, ∞) such that for all
  ε in (0, 2) and x, y in S_X with ‖x − y‖ < β(ε) there is a bounded operator T with ‖T‖ = 1, Tx = y,
  ‖T − I‖ < ε.

## Cited theorem (the only external hypothesis)

(Cor 2.13 of arXiv:1906.09279v1, convexity half) Every real Banach space that is uniformly
micro-semitransitive is uniformly convex.

## Claims

**X1 (telescoping bound).** Let X be smooth and uniformly convex, x in S_X, T a bounded operator with
‖T‖ ≤ 1 and y = Tx in S_X with y ≠ x, and ε = ‖T − I‖ with 0 < ε ≤ 1. Then
‖J(y) − J(x)‖ ≥ 2ε δ_X(‖y − x‖ / (4ε)).

**Lemma D (discrete orbit).** Let X be smooth, x in S_X, T in Iso(X) with ‖T − I‖ ≤ ε, and
t = ‖Tx − x‖. For every integer n ≥ 1 with n t − n(n − 1) ε t / 2 in (0, 2],
n ‖J(Tx) − J(x)‖ ≥ 2 δ_X(n t − n(n − 1) ε t / 2).

**Theorem A (main).** Let X ≠ {0} be a Λ-LT real Banach space, Λ ≥ 1. Then X is smooth, and with
c = δ_X(1/(4Λ)) > 0, for all x, y in S_X:
c ‖x − y‖ ≤ ‖J(x) − J(y)‖ ≤ Λ ‖x − y‖.
(Uses the cited theorem through: Λ-LT ⇒ uniformly micro-semitransitive with β(ε) = ε/Λ.)

**Corollary B (main).** If X ≠ {0} is a Λ-LT real Banach space, Λ ≥ 1, then X* is Λ/c-LT, c as in Theorem A.

**Corollary C (main).** Every Lipschitz-transitive real Banach space is isomorphic (linearly homeomorphic) to a Hilbert space.
(Here X is Lipschitz-transitive if it is Λ-LT for some Λ ≥ 1; uses the cited theorem through Λ-LT ⇒ uniformly micro-semitransitive.)

## Scope notes (part of the statement)

- The claims are for real scalars.
- No separability is assumed.
- "Isomorphic" in Corollary C means isomorphic, not isometric. Whether every LT space is isometric to a Hilbert space is not claimed.

## Not in this deposit

- The isometric question (LT ⇒ Hilbert) and general microtransitive spaces: open.
