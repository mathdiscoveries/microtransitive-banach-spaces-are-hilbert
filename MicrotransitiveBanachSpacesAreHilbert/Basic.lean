/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import MicrotransitiveBanachSpacesAreHilbert.Defs
public import MicrotransitiveBanachSpacesAreHilbert.SecondOrder
public import MicrotransitiveBanachSpacesAreHilbert.Compression
public import MicrotransitiveBanachSpacesAreHilbert.Transitivity
public import MicrotransitiveBanachSpacesAreHilbert.Telescoping
public import MicrotransitiveBanachSpacesAreHilbert.TheoremA
public import MicrotransitiveBanachSpacesAreHilbert.CorollaryB
public import MicrotransitiveBanachSpacesAreHilbert.Examples
public import MicrotransitiveBanachSpacesAreHilbert.Sanity
public import MicrotransitiveBanachSpacesAreHilbert.Smooth
public import MicrotransitiveBanachSpacesAreHilbert.Citation
public import MicrotransitiveBanachSpacesAreHilbert.UniformConvex
public import MicrotransitiveBanachSpacesAreHilbert.Modulus
public import MicrotransitiveBanachSpacesAreHilbert.MilmanPettis
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.HessianAtPoint
public import MicrotransitiveBanachSpacesAreHilbert.CorollaryC
public import MicrotransitiveBanachSpacesAreHilbert.HilbertIso
public import MicrotransitiveBanachSpacesAreHilbert.Headline
public import MicrotransitiveBanachSpacesAreHilbert.Statements

/-!
# Bi-Lipschitz duality and Hilbert-space isomorphism for Lipschitz-transitive Banach spaces (`MicrotransitiveBanachSpacesAreHilbert`)

Core definitions and pure-kernel theorems for `microtransitive-banach-spaces-are-hilbert`:

* `StatementDefs`: the definitions used by `Challenge.lean` (`IsLipschitzTransitive`,
  `modulusOfConvexity`, `UMSTImpliesUniformlyConvex`), laid out exactly as in `Challenge.lean`.
* `Defs` defines `IsSkewHermitian` and imports `IsMicrotransitive`, `IsLipschitzTransitive`
  and the proposition `Problem_1_5` from `StatementDefs`. The proof of `Problem_1_5` is
  `Problem15.p15_solves_problem_1_5`.
* `SecondOrder`: L1, `-ε ^ 2 ≤ f (T x - x) ≤ 0` for an isometry with `‖T - I‖ ≤ ε` and a
  state `(x, f)`.
* `Compression`: B1 steps 1-2 (duality transfer through a norm-one projection and the
  compression bound).
* `Transitivity`: `Λ`-LT implies MT; the zero operator is skew-Hermitian.
* `Telescoping`: Lemma X1 (contraction form) and the bi-Lipschitz halves for the duality map.
* `TheoremA`: Lemma D and Theorem A (the duality map of a `Λ`-LT space is bi-Lipschitz).
* `CorollaryB`: Theorem A with constant `δ (1 / (4Λ))`. For a complete smooth real
  `Λ`-LT space with ball modulus `δ` monotone on `[0, 2]` and positive on `(0, 2]`,
  the dual is `(Λ / δ (1 / (4Λ)))`-LT.
* `Examples`: L1 at `T = I`; the real line is `1`-LT, MT and UMST.
* `Sanity`: tests of the `Challenge.lean` definitions and claims on the real line.
* `Citation`: the legacy compatibility hypothesis `UMSTImpliesUniformlyConvex`
  (arXiv:1906.09279 Cor. 2.13) as a `Prop` (discharged internally by
  `Problem15.umstImpliesUniformlyConvex_pure`).
* `UniformConvex`: LT ⇒ UMST; modulus at one scale from `UniformConvexSpace`; Theorem A and
  Corollary B under UC.
* `Statements`: the headline results as `Prop`s and their `solves_*` proofs.
* `Modulus`: the ball inequality for `modulusOfConvexity` (`δ_X`), monotonicity on `[0, 2]`
  for nonzero `E`, and positivity on `(0, 2]` for nonzero uniformly convex `E`.
* `Headline`: proofs of the headline results (X1, Lemma D, Theorem A, Corollary B, Corollary C); main
  binders `X ≠ {0}` (for Theorem A / Corollary B), completeness, `1 ≤ Λ`, `Λ`-LT, citation.
* `CorollaryC`: equivalent inner product from a single-point second derivative of `‖·‖² / 2`.
* `Smooth`: B2, `Λ`-LT spaces are smooth; Theorem A and Corollary B without `hsmooth`.

Attribution: Generated and checked by AI systems.
-/
