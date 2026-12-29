/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Problem 1.5 Statement Definitions (`MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs`)

Shared with the baseline through the import of
`MicrotransitiveBanachSpacesAreHilbert.StatementDefs`. These are shared definitions for the
nine core pure-kernel modules of the solution to Cabello Sánchez–Ferenczi–Randrianantoanina
Problem 1.5 (`arXiv:2012.08344v2`):

1. `p15_lax_symmetrization` (Part I Lemma 4: Lax 1954 symmetrization, 0 citations)
2. `p15_amenability_free_fix` & `p15_commuting_lift_mean` (Part II Prop A2.2 & Lemma A2.1)
3. `p15_commutator_zero_of_exp_iso` & `p15_solvable_lie_subalgebra_abelian` (Part II Thm B1(1))
4. `p15_isotropy_split` (Part I Lemma 5: range inclusion, norm-1 splitting, leaf invariance, block commutator)
5. `p15_newton_bch` (Part I Lemma 3 / Part II Lemma A1.2: Newton–BCH with `r₀ ≤ 1/(16 Λ₀²)`,
   taking only the single atomic `DynkinBCHClosure` citation hypothesis)
6. `p15_fourth_order_eigenpair`, `p15_maximizer_spectral_geometry`, `p15_euclidean_slice_kill`
   (Part II Props A5.1–A5.2 & Theorem A5.3 algebraic core)
7. `p15_non_hermitian_law` & `p15_hermitian_projection_kill` (Part II Theorem B2 & Theorem B4 Part A)
8. `p15_ladder_parabola_and_ode_barrier` & `p15_lie_newton_schulz_and_nmax_and_dyadic`
   (Part II Theorem B3 algebraic/ODE/ladder/spectral-gap core & Theorem B5 dyadic weights)
9. `p15_casimir_and_su2_closure` & `p15_dynkin_n5_bounds_and_cocycle`
   (Part II Theorem B6 Casimir projections, Case `c = 1` Lie closure, explicit BCH/Dynkin
   rational bounds, and discrete grid cocycle homotopy invariance)

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open scoped InnerProductSpace InnerProduct
open Filter Topology

universe u

/-! ## Shared Definitions -/

section CoreDefs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero numerical range (skew-Hermitian in Lumer's sense): `f (S x) = 0` on every state `(x, f)`. -/
def IsStateSkewHermitian (S : E →L[ℝ] E) : Prop :=
  ∀ (x : E) (f : StrongDual ℝ E), ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → f (S x) = 0

/-- One derived-series step: finite real linear combinations of commutators `[A, B]` with `A, B ∈ S`. -/
inductive DerivedStep (S : Set (E →L[ℝ] E)) : Set (E →L[ℝ] E)
  | zero : DerivedStep S 0
  | bracket {A B : E →L[ℝ] E} (hA : A ∈ S) (hB : B ∈ S) : DerivedStep S (opBracket A B)
  | add {X Y : E →L[ℝ] E} (hX : DerivedStep S X) (hY : DerivedStep S Y) : DerivedStep S (X + Y)
  | smul (c : ℝ) {X : E →L[ℝ] E} (hX : DerivedStep S X) : DerivedStep S (c • X)

/-- `Λ₀`-uniform infinitesimal transitivity of `g ⊆ L(E)` on `S_E`. -/
def IsUniformInfTransitive (g : Set (E →L[ℝ] E)) (Λ₀ : ℝ) : Prop :=
  ∀ (z : E) (f : StrongDual ℝ E), ‖z‖ = 1 → ‖f‖ ≤ 1 → f z = 1 →
    ∀ v : E, f v = 0 → ∃ S ∈ g, S z = v ∧ ‖S‖ ≤ Λ₀ * ‖v‖

/-- Modulus of smoothness `ρ_E(t) = sup { (‖x + y‖ + ‖x - y‖) / 2 - 1 : ‖x‖ = 1, ‖y‖ = t }`. -/
noncomputable def modulusOfSmoothness (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = t ∧ r = (‖x + y‖ + ‖x - y‖) / 2 - 1}

/-- Common kernel `N_{x₀} = ⋂_{K ∈ k_{x₀}(g)} ker K`. -/
def isotropyKernel (g : Set (E →L[ℝ] E)) (x₀ : E) : Submodule ℝ E :=
  ⨅ K ∈ isotropySet g x₀, LinearMap.ker (K : E →ₗ[ℝ] E)

/-- Closed sum of ranges `R_{x₀} = closure (⨆_{K ∈ k_{x₀}(g)} ran K)`. -/
def isotropyRange (g : Set (E →L[ℝ] E)) (x₀ : E) : Submodule ℝ E :=
  (⨆ K ∈ isotropySet g x₀, LinearMap.range (K : E →ₗ[ℝ] E)).topologicalClosure

/-- Fixed-point subspace `Fix(Γ) = {y : ∀ g ∈ Γ, g y = y}`. -/
def fixedSubspace (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ E where
  carrier := {y : E | ∀ g ∈ Γ, g y = y}
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero g
  smul_mem' c {a} ha g hg := by rw [map_smul, ha g hg]

/-- Casimir projection `P_s(T) = -(1/8) ∑_{a=1}^3 [[T, j_a], j_a]` for quaternionic units. -/
noncomputable def casimirProj (j₁ j₂ j₃ T : E →L[ℝ] E) : E →L[ℝ] E :=
  (-(1 / 8 : ℝ)) •
    (opBracket (opBracket T j₁) j₁ +
     opBracket (opBracket T j₂) j₂ +
     opBracket (opBracket T j₃) j₃)

end CoreDefs

/-! ## Baker–Campbell–Hausdorff Closure Interface (Proved Internally in `Problem15/DynkinBCH.lean`) -/

/-- Baker–Campbell–Hausdorff closure proposition (discharged internally in `Problem15/DynkinBCH.lean`):
on any complete real normed space `E`, inside any norm-closed real Lie subalgebra `g ⊆ L(E)`,
for `X, Y ∈ g` with `2 * (‖X‖ + ‖Y‖) < log 2` there exists an
element `C ∈ g` satisfying `exp(C) = exp(X) * exp(Y)` and
`‖C‖ ≤ (1 / 2) * (-log (2 - exp (2 * (‖X‖ + ‖Y‖))))`. -/
def DynkinBCHClosure : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Set (E →L[ℝ] E)), IsNormClosedLieSubalgebra g →
    ∀ X ∈ g, ∀ Y ∈ g, 2 * (‖X‖ + ‖Y‖) < Real.log 2 →
      ∃ C ∈ g,
        NormedSpace.exp C = NormedSpace.exp X * NormedSpace.exp Y ∧
        ‖C‖ ≤ (1 / 2 : ℝ) * (-Real.log (2 - Real.exp (2 * (‖X‖ + ‖Y‖))))

/-! ## Hilbert-Space Curvature & Algebraic Definitions -/

section HilbertDefs

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Curvature operator `R(v₁, v₂) w = ⟪v₁, w⟫ v₂ - ⟪v₂, w⟫ v₁` (Prop A5.1). -/
noncomputable def curvatureR (v₁ v₂ : H) : H →L[ℝ] H :=
  (innerSL ℝ v₁).smulRight v₂ - (innerSL ℝ v₂).smulRight v₁

/-- Plus-sign derivation action `(B · T)(a, b, c) = T(B a, b, c) + T(a, B b, c) + T(a, b, B c)`. -/
def derivAction3 (B : H →L[ℝ] H) (T : H → H → H → ℝ) (a b c : H) : ℝ :=
  T (B a) b c + T a (B b) c + T a b (B c)

/-- Plus-sign derivation action on a 4-linear form. -/
def derivAction4 (B : H →L[ℝ] H) (W : H → H → H → H → ℝ) (v a b c : H) : ℝ :=
  W (B v) a b c + W v (B a) b c + W v a (B b) c + W v a b (B c)

/-- A symmetric separately continuous trilinear form encoded via its symmetric family `v ↦ C_v`. -/
def IsSymmetricCubicFamily (C : H → H →L[ℝ] H) : Prop :=
  (∀ u v, C (u + v) = C u + C v) ∧
  (∀ (c : ℝ) v, C (c • v) = c • C v) ∧
  (∀ u v w, ⟪C u v, w⟫_ℝ = ⟪C v u, w⟫_ℝ) ∧
  (∀ u v w, ⟪C u v, w⟫_ℝ = ⟪v, C u w⟫_ℝ)

end HilbertDefs

/-! ## Scalar ODE, Parabola, Newton–Schulz & Discrete Cocycle Definitions -/

/-- Exact parabola box weight `p_k^{(r)} = (1/2) k (r + 1 - k)` (Theorem B3(1)). -/
noncomputable def parabolaWeight (k r : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (k : ℝ) * ((r : ℝ) + 1 - (k : ℝ))

/-- Exact ODE global barrier `c(t) = (1 - (1 - 1 / C₀) e^{-2 t})⁻¹` (Theorem B3(1)). -/
noncomputable def odeBarrier (C₀ t : ℝ) : ℝ :=
  (1 - (1 - 1 / C₀) * Real.exp (-2 * t))⁻¹

/-- Lie Newton–Schulz scalar iteration step `p(r) = (3/2) r - r^3` (Theorem B3(3)). -/
noncomputable def lieNewtonSchulzStep (r : ℝ) : ℝ :=
  (3 / 2 : ℝ) * r - r ^ 3

/-- Path product along a finite sequence of vertices `v : Fin (n + 1) → X` with cocycle `q`.
Matches descending index `∏_{k=n}^1 q(v_{k-1}, v_k)` (right-to-left composition). -/
def cocyclePathProd {X G : Type*} [Monoid G] (q : X → X → G) :
    ∀ {n : ℕ}, (Fin (n + 1) → X) → G
  | 0, _ => 1
  | n + 1, v =>
      q (v ⟨n, by omega⟩) (v ⟨n + 1, by omega⟩) *
        cocyclePathProd q (fun i : Fin (n + 1) => v i.castSucc)

end MicrotransitiveBanachSpacesAreHilbert.Problem15
