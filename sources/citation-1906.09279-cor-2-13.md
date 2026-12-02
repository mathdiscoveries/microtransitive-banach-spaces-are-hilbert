# Atomic external citation: arXiv:1906.09279v1, Corollary 2.13

Source: F. Cabello Sánchez, S. Dantas, V. Kadets, S. K. Kim, H. J. Lee, M. Martín, "On Banach spaces
whose group of isometries acts micro-transitively on the unit sphere", arXiv:1906.09279v1 [math.FA],
21 Jun 2019 (J. Math. Anal. Appl. 2020).

## Verbatim (L452–453)

> Corollary 2.13. Every Banach space whose norm is uniformly micro-semitransitive (in particular, if it
> is micro-transitive) is both uniformly smooth and uniformly convex.

## Definitions the corollary uses, verbatim

Micro-transitive (L62–68): "we say that the norm of a Banach space is micro-transitive if its group of
surjective isometries acts micro-transitively on its unit sphere. [...] Moreover if the norm of a Banach
space X is micro-transitive, then actually a uniform version of the property holds (see Proposition 2.1):
for every ε > 0, there is δ > 0 such that if x, y ∈ X with ‖x‖ = ‖y‖ = 1 satisfy ‖x − y‖ < δ, then there
is a linear surjective isometry T : X −→ X such that T x = y and ‖T − Id‖ < ε, where Id is the identity
operator on X."

Uniformly micro-semitransitive (Definition 2.2, L135–141): "there exists a function β : (0, 2) −→ R+
such that whenever x, y ∈ S_X satisfies ‖x − y‖ < β(ε), then there is T ∈ L(X) with ‖T‖ = 1 satisfying
Tx = y and ‖T − Id‖ < ε." Followed by: "Observe that Proposition 2.1 implies that micro-transitive norms
are uniformly micro-semitransitive."

Uniformly convex (L96–101): δ_X(ε) = inf{1 − ‖(x + y)/2‖ : x, y ∈ B_X, ‖x − y‖ ⩾ ε} (0 < ε ⩽ 2);
"X is said to be uniformly convex if δ_X(ε) > 0 for all ε ∈ (0, 2]."

Scalars: the paper works over K = R or C; the real case is included.

## Lean form of the citation

Cor 2.13 states its hypothesis as uniform micro-semitransitivity (Def 2.2); MT enters only through
Prop 2.1 ("in particular"). The Lean statement uses Definition 2.2 as written:

    def UMSTImpliesUniformlyConvex : Prop :=
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
        (∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
          ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
            ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε) →
        UniformConvexSpace Y

Content match:
- Def 2.2: β : (0, 2) → R+ becomes `β : ℝ → ℝ` positive on (0, 2), used only there; T ∈ L(X) with
  ‖T‖ = 1, Tx = y, ‖T − Id‖ < ε, verbatim. Real scalars (the source covers K = R or C).
- "Banach space" = `CompleteSpace`. A trivial Y satisfies both sides vacuously.
- Universe: the Lean Prop quantifies over `Type u` (as declared in `Citation.lean`), not `Type`, so it
  applies to the space E of the Spec theorems in any universe; the cited statement has no universe content.
- `UniformConvexSpace` (Mathlib) is the sphere form; the source's δ_X uses the ball B_X. Equivalent;
  the direction used (ball form from the class) is proved in Lean from Mathlib's lemma in
  `Mathlib.Analysis.Convex.Uniform`, never assumed.
- Ours, in kernel: Λ-LT ⇒ Def 2.2 with β(ε) = ε/Λ (an isometry of a nonzero space has ‖T‖ = 1)
  ⇒ (citation) UniformConvexSpace ⇒ a positive modulus at scale 1/(4Λ).
- Only uniform convexity is cited; smoothness of Λ-LT spaces is proved in Lean (`Smooth.lean`).
