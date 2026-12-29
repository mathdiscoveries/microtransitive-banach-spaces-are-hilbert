/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-!
# Headline Definitions and Classical Theorem Interfaces for Problem 1.5

Self-contained definitions for the unified real-and-complex Problem 1.5 headline theorems
(`Theorem 1`, `Theorem 2`, `Theorem 3`, `Main Theorem`, and `Problem_1_5` bridge):

* `IsMicrotransitiveOver 𝕜 E`, `IsLipschitzTransitiveOver 𝕜 E Λ`: real and complex (`[RCLike 𝕜]`)
  microtransitivity and `Λ`-Lipschitz transitivity (definitionally equal to baseline
  `IsMicrotransitive` and `IsLipschitzTransitive` when `𝕜 = ℝ`).
* `IsIsometricToHilbert 𝕜 E`, `IsIsomorphicToHilbert 𝕜 E`: isometric and isomorphic equivalence
  to a complete `𝕜`-inner product space.
* `IsUniformlySmooth E`: uniform smoothness `ρ_E(t) / t → 0`.
* `BanachUltrapower E 𝒰` and `ultrapowerDualMap E 𝒰`: explicit Banach-space ultrapower
  `ℓ^∞(ℕ, E) / c_0^𝒰(ℕ, E)` with its canonical dual embedding.
* `bochnerGroupConv`, `bochnerAdConvC`, `fourierReal`, `fourierComplex`, `arvesonSpec`:
  explicit Bochner convolutions, Fourier transforms, and Arveson spectrum.
* `hopfMap`: explicit classical Hopf fibration `S³ → S²` on Euclidean unit spheres.
* Classical theorem interfaces (each proved internally in pure-kernel Lean 4; baseline
  `UMSTImpliesUniformlyConvex` and `DynkinBCHClosure` reused directly; Kwapień bypassed via baseline
  `CorollaryC`/`HilbertIso`). See `lean/sources/problem15-citations.md` for full ledger.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

/-! ## Explicit Banach Ultrapower `E^𝒰` -/

section Ultrapower

/-- Bounded sequences in a real normed space `E`. -/
structure BoundedSeq (E : Type u) [NormedAddCommGroup E] where
  seq : ℕ → E
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖seq n‖ ≤ C

namespace BoundedSeq

section GroupOps

variable {E : Type u} [NormedAddCommGroup E]

@[ext]
theorem ext {x y : BoundedSeq E} (h : x.seq = y.seq) : x = y := by
  cases x; cases y; congr

instance : Zero (BoundedSeq E) := ⟨⟨0, 0, le_rfl, fun _ => by simp⟩⟩

instance : Add (BoundedSeq E) :=
  ⟨fun x y => ⟨fun n => x.seq n + y.seq n, by
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    obtain ⟨Cy, hCy, hy⟩ := y.bdd
    exact ⟨Cx + Cy, add_nonneg hCx hCy, fun n =>
      (norm_add_le _ _).trans (add_le_add (hx n) (hy n))⟩⟩⟩

instance : Neg (BoundedSeq E) :=
  ⟨fun x => ⟨fun n => -x.seq n, by
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    exact ⟨Cx, hCx, fun n => by rw [norm_neg]; exact hx n⟩⟩⟩

instance : Sub (BoundedSeq E) :=
  ⟨fun x y => ⟨fun n => x.seq n - y.seq n, by
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    obtain ⟨Cy, hCy, hy⟩ := y.bdd
    exact ⟨Cx + Cy, add_nonneg hCx hCy, fun n =>
      (norm_sub_le _ _).trans (add_le_add (hx n) (hy n))⟩⟩⟩

/-- Ultralimit of norms along an ultrafilter `𝒰`. -/
noncomputable def ultraNorm (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) : ℝ :=
  limUnder (𝒰 : Filter ℕ) (fun n => ‖x.seq n‖)

theorem tendsto_ultraNorm (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) :
    Tendsto (fun n => ‖x.seq n‖) (𝒰 : Filter ℕ) (nhds (ultraNorm 𝒰 x)) := by
  obtain ⟨C, _, hbdd⟩ := x.bdd
  have hle : (𝒰.map (fun n => ‖x.seq n‖) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Filter.le_principal_iff]
    exact Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n : ℕ => ⟨norm_nonneg _, hbdd n⟩)
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun n => ‖x.seq n‖)) hle
  have hT : Tendsto (fun n => ‖x.seq n‖) (𝒰 : Filter ℕ) (nhds L) := hL
  have hEq : ultraNorm 𝒰 x = L := hT.limUnder_eq
  rwa [hEq]

theorem ultraNorm_nonneg (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) : 0 ≤ ultraNorm 𝒰 x :=
  ge_of_tendsto (tendsto_ultraNorm 𝒰 x) (Filter.Eventually.of_forall fun _ => norm_nonneg _)

theorem ultraNorm_zero (𝒰 : Ultrafilter ℕ) : ultraNorm 𝒰 (0 : BoundedSeq E) = 0 := by
  have h1 := tendsto_ultraNorm 𝒰 (0 : BoundedSeq E)
  have heq : (fun n : ℕ => ‖(0 : BoundedSeq E).seq n‖) = fun _ => (0 : ℝ) :=
    funext fun _ => norm_zero
  rw [heq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem ultraNorm_neg (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) :
    ultraNorm 𝒰 (-x) = ultraNorm 𝒰 x := by
  have h1 := tendsto_ultraNorm 𝒰 (-x)
  have h2 := tendsto_ultraNorm 𝒰 x
  have heq : (fun n => ‖(-x).seq n‖) = (fun n => ‖x.seq n‖) := funext fun n => norm_neg (x.seq n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem ultraNorm_add_le (𝒰 : Ultrafilter ℕ) (x y : BoundedSeq E) :
    ultraNorm 𝒰 (x + y) ≤ ultraNorm 𝒰 x + ultraNorm 𝒰 y :=
  le_of_tendsto_of_tendsto (tendsto_ultraNorm 𝒰 (x + y))
    ((tendsto_ultraNorm 𝒰 x).add (tendsto_ultraNorm 𝒰 y))
    (Filter.Eventually.of_forall fun n => norm_add_le (x.seq n) (y.seq n))

end GroupOps

section SmulOps

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : SMul ℝ (BoundedSeq E) :=
  ⟨fun c x => ⟨fun n => c • x.seq n, by
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    exact ⟨|c| * Cx, mul_nonneg (abs_nonneg c) hCx, fun n => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg c)⟩⟩⟩

theorem ultraNorm_smul (𝒰 : Ultrafilter ℕ) (c : ℝ) (x : BoundedSeq E) :
    ultraNorm 𝒰 (c • x) = |c| * ultraNorm 𝒰 x := by
  have h1 := tendsto_ultraNorm 𝒰 (c • x)
  have h2 := (tendsto_ultraNorm 𝒰 x).const_mul |c|
  have heq : (fun n => ‖(c • x).seq n‖) = (fun n => |c| * ‖x.seq n‖) :=
    funext fun n => by change ‖c • x.seq n‖ = |c| * ‖x.seq n‖; rw [norm_smul, Real.norm_eq_abs]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end SmulOps

/-- Equivalence relation on bounded sequences identifying `lim_𝒰 ‖x_n - y_n‖ = 0`. -/
def ultraSetoid (E : Type u) [NormedAddCommGroup E] (𝒰 : Ultrafilter ℕ) :
    Setoid (BoundedSeq E) where
  r x y := ultraNorm 𝒰 (x - y) = 0
  iseqv :=
    { refl := fun x => by
        have h : x - x = 0 := ext (funext fun n => sub_self (x.seq n))
        rw [h]; exact ultraNorm_zero 𝒰
      symm := fun {x y} hxy => by
        have h : y - x = -(x - y) := ext (funext fun n => (neg_sub (x.seq n) (y.seq n)).symm)
        rw [h, ultraNorm_neg, hxy]
      trans := fun {x y z} hxy hyz => by
        have h : x - z = (x - y) + (y - z) :=
          ext (funext fun n => (sub_add_sub_cancel (x.seq n) (y.seq n) (z.seq n)).symm)
        apply le_antisymm _ (ultraNorm_nonneg 𝒰 _)
        rw [h]
        calc ultraNorm 𝒰 ((x - y) + (y - z))
            ≤ ultraNorm 𝒰 (x - y) + ultraNorm 𝒰 (y - z) := ultraNorm_add_le 𝒰 _ _
          _ = 0 := by rw [hxy, hyz, add_zero] }

end BoundedSeq

/-- The Banach-space ultrapower `E^𝒰 = ℓ^∞(ℕ, E) / c_0^𝒰(ℕ, E)`. -/
def BanachUltrapower (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (𝒰 : Ultrafilter ℕ) :
    Type u :=
  Quotient (BoundedSeq.ultraSetoid E 𝒰)

namespace BanachUltrapower

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- Quotient map from bounded sequences to `BanachUltrapower E 𝒰`. -/
def mk (x : BoundedSeq E) : BanachUltrapower E 𝒰 :=
  Quotient.mk (BoundedSeq.ultraSetoid E 𝒰) x

omit [NormedSpace ℝ E] in
theorem ultraNorm_congr {x y : BoundedSeq E} (h : (BoundedSeq.ultraSetoid E 𝒰).r x y) :
    BoundedSeq.ultraNorm 𝒰 x = BoundedSeq.ultraNorm 𝒰 y := by
  have h1 : x = (x - y) + y := BoundedSeq.ext (funext fun n => (sub_add_cancel _ _).symm)
  have h2 : y = (y - x) + x := BoundedSeq.ext (funext fun n => (sub_add_cancel _ _).symm)
  have hle1 : BoundedSeq.ultraNorm 𝒰 x ≤ BoundedSeq.ultraNorm 𝒰 y := by
    conv_lhs => rw [h1]
    have := BoundedSeq.ultraNorm_add_le 𝒰 (x - y) y
    rw [show BoundedSeq.ultraNorm 𝒰 (x - y) = 0 from h, zero_add] at this
    exact this
  have hsym : BoundedSeq.ultraNorm 𝒰 (y - x) = 0 :=
    (BoundedSeq.ultraSetoid E 𝒰).iseqv.symm h
  have hle2 : BoundedSeq.ultraNorm 𝒰 y ≤ BoundedSeq.ultraNorm 𝒰 x := by
    conv_lhs => rw [h2]
    have := BoundedSeq.ultraNorm_add_le 𝒰 (y - x) x
    rw [hsym, zero_add] at this
    exact this
  exact le_antisymm hle1 hle2

instance : Zero (BanachUltrapower E 𝒰) := ⟨mk 0⟩

instance : Add (BanachUltrapower E 𝒰) :=
  ⟨Quotient.lift₂ (fun x y => mk (x + y)) fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    show BoundedSeq.ultraNorm 𝒰 ((x₁ + y₁) - (x₂ + y₂)) = 0
    have hEq : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) :=
      BoundedSeq.ext (funext fun n => by change (x₁.seq n + y₁.seq n) - (x₂.seq n + y₂.seq n) =
        (x₁.seq n - x₂.seq n) + (y₁.seq n - y₂.seq n); abel)
    apply le_antisymm _ (BoundedSeq.ultraNorm_nonneg 𝒰 _)
    rw [hEq]
    calc BoundedSeq.ultraNorm 𝒰 ((x₁ - x₂) + (y₁ - y₂))
        ≤ BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) + BoundedSeq.ultraNorm 𝒰 (y₁ - y₂) :=
          BoundedSeq.ultraNorm_add_le 𝒰 _ _
      _ = 0 := by rw [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx,
          show BoundedSeq.ultraNorm 𝒰 (y₁ - y₂) = 0 from hy, add_zero]⟩

instance : Neg (BanachUltrapower E 𝒰) :=
  ⟨Quotient.lift (fun x => mk (-x)) fun x₁ x₂ hx => by
    apply Quotient.sound
    show BoundedSeq.ultraNorm 𝒰 ((-x₁) - (-x₂)) = 0
    have hEq : (-x₁) - (-x₂) = -(x₁ - x₂) :=
      BoundedSeq.ext (funext fun n => by change (-x₁.seq n) - (-x₂.seq n) = -(x₁.seq n - x₂.seq n); abel)
    rw [hEq, BoundedSeq.ultraNorm_neg]
    exact hx⟩

instance : Sub (BanachUltrapower E 𝒰) :=
  ⟨Quotient.lift₂ (fun x y => mk (x - y)) fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    show BoundedSeq.ultraNorm 𝒰 ((x₁ - y₁) - (x₂ - y₂)) = 0
    have hEq : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) + -(y₁ - y₂) :=
      BoundedSeq.ext (funext fun n => by change (x₁.seq n - y₁.seq n) - (x₂.seq n - y₂.seq n) =
        (x₁.seq n - x₂.seq n) + -(y₁.seq n - y₂.seq n); abel)
    apply le_antisymm _ (BoundedSeq.ultraNorm_nonneg 𝒰 _)
    rw [hEq]
    calc BoundedSeq.ultraNorm 𝒰 ((x₁ - x₂) + -(y₁ - y₂))
        ≤ BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) + BoundedSeq.ultraNorm 𝒰 (-(y₁ - y₂)) :=
          BoundedSeq.ultraNorm_add_le 𝒰 _ _
      _ = 0 := by rw [BoundedSeq.ultraNorm_neg,
          show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx,
          show BoundedSeq.ultraNorm 𝒰 (y₁ - y₂) = 0 from hy, add_zero]⟩

instance : SMul ℝ (BanachUltrapower E 𝒰) :=
  ⟨fun c => Quotient.lift (fun x => mk (c • x)) fun x₁ x₂ hx => by
    apply Quotient.sound
    show BoundedSeq.ultraNorm 𝒰 (c • x₁ - c • x₂) = 0
    have hEq : c • x₁ - c • x₂ = c • (x₁ - x₂) :=
      BoundedSeq.ext (funext fun n => (smul_sub c (x₁.seq n) (x₂.seq n)).symm)
    rw [hEq, BoundedSeq.ultraNorm_smul, show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx, mul_zero]⟩

noncomputable instance : Norm (BanachUltrapower E 𝒰) :=
  ⟨Quotient.lift (BoundedSeq.ultraNorm 𝒰) fun _ _ h => ultraNorm_congr h⟩

theorem norm_mk (x : BoundedSeq E) : ‖(mk x : BanachUltrapower E 𝒰)‖ = BoundedSeq.ultraNorm 𝒰 x :=
  rfl

instance : AddCommGroup (BanachUltrapower E 𝒰) where
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg mk (BoundedSeq.ext (funext fun n => add_assoc (x.seq n) (y.seq n) (z.seq n)))
  zero_add := fun a => Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => zero_add (x.seq n)))
  add_zero := fun a => Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => add_zero (x.seq n)))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => neg_add_cancel (x.seq n)))
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg mk (BoundedSeq.ext (funext fun n => add_comm (x.seq n) (y.seq n)))
  sub_eq_add_neg := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg mk (BoundedSeq.ext (funext fun n => sub_eq_add_neg (x.seq n) (y.seq n)))

noncomputable instance : NormedAddCommGroup (BanachUltrapower E 𝒰) where
  dist a b := ‖a - b‖
  dist_self a := Quotient.inductionOn a fun x => by
    change BoundedSeq.ultraNorm 𝒰 (x - x) = 0
    have hsub : x - x = 0 := BoundedSeq.ext (funext fun n => sub_self (x.seq n))
    rw [hsub]; exact BoundedSeq.ultraNorm_zero 𝒰
  dist_comm a b := Quotient.inductionOn₂ a b fun x y => by
    change BoundedSeq.ultraNorm 𝒰 (x - y) = BoundedSeq.ultraNorm 𝒰 (y - x)
    have hneg : y - x = -(x - y) := BoundedSeq.ext (funext fun n => (neg_sub (x.seq n) (y.seq n)).symm)
    rw [hneg, BoundedSeq.ultraNorm_neg]
  dist_triangle a b c := Quotient.inductionOn₃ a b c fun x y z => by
    change BoundedSeq.ultraNorm 𝒰 (x - z) ≤
      BoundedSeq.ultraNorm 𝒰 (x - y) + BoundedSeq.ultraNorm 𝒰 (y - z)
    have hsplit : x - z = (x - y) + (y - z) :=
      BoundedSeq.ext (funext fun n => (sub_add_sub_cancel (x.seq n) (y.seq n) (z.seq n)).symm)
    rw [hsplit]
    exact BoundedSeq.ultraNorm_add_le 𝒰 (x - y) (y - z)
  eq_of_dist_eq_zero := fun {a b} hab => Quotient.inductionOn₂ a b (fun x y h =>
    Quotient.sound h) hab
  dist_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change BoundedSeq.ultraNorm 𝒰 (x - y) = BoundedSeq.ultraNorm 𝒰 (-x + y)
    have h : -x + y = -(x - y) :=
      BoundedSeq.ext (funext fun n => by
        change -x.seq n + y.seq n = -(x.seq n - y.seq n); abel)
    rw [h, BoundedSeq.ultraNorm_neg]

noncomputable instance : NormedSpace ℝ (BanachUltrapower E 𝒰) where
  one_smul := fun a => Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => one_smul ℝ (x.seq n)))
  mul_smul := fun r s a => Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => mul_smul r s (x.seq n)))
  smul_zero := fun r => by
    change mk (r • (0 : BoundedSeq E)) = mk 0
    exact congrArg mk (BoundedSeq.ext (funext fun _ => smul_zero r))
  smul_add := fun r a b => Quotient.inductionOn₂ a b fun x y => by
    change mk (r • (x + y)) = mk (r • x + r • y)
    exact congrArg mk (BoundedSeq.ext (funext fun n => smul_add r (x.seq n) (y.seq n)))
  add_smul := fun r s a => Quotient.inductionOn a fun x => by
    change mk ((r + s) • x) = mk (r • x + s • x)
    exact congrArg mk (BoundedSeq.ext (funext fun n => add_smul r s (x.seq n)))
  zero_smul := fun a => Quotient.inductionOn a fun x => by
    change mk ((0 : ℝ) • x) = mk 0
    exact congrArg mk (BoundedSeq.ext (funext fun n => zero_smul ℝ (x.seq n)))
  norm_smul_le := fun r a => Quotient.inductionOn a fun x => by
    change BoundedSeq.ultraNorm 𝒰 (r • x) ≤ ‖r‖ * BoundedSeq.ultraNorm 𝒰 x
    rw [BoundedSeq.ultraNorm_smul, Real.norm_eq_abs]

/-- Canonical pairing `(f^𝒰)(x^𝒰) = lim_𝒰 f_n(x_n)` mapping `(E^*)^𝒰 → (E^𝒰)^*`. -/
noncomputable def dualPairing (f : BoundedSeq (StrongDual ℝ E)) (x : BoundedSeq E) : ℝ :=
  limUnder (𝒰 : Filter ℕ) (fun n => f.seq n (x.seq n))

theorem tendsto_dualPairing (f : BoundedSeq (StrongDual ℝ E)) (x : BoundedSeq E) :
    Tendsto (fun n => f.seq n (x.seq n)) (𝒰 : Filter ℕ) (nhds (dualPairing (𝒰 := 𝒰) f x)) := by
  obtain ⟨Cf, hCf, hf⟩ := f.bdd
  obtain ⟨Cx, _, hx⟩ := x.bdd
  have hle : (𝒰.map (fun n => f.seq n (x.seq n)) : Filter ℝ) ≤
      𝓟 (Set.Icc (-(Cf * Cx)) (Cf * Cx)) := by
    rw [Filter.le_principal_iff]
    refine Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n : ℕ => ?_)
    have habs : |f.seq n (x.seq n)| ≤ Cf * Cx := by
      calc |f.seq n (x.seq n)| = ‖f.seq n (x.seq n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f.seq n‖ * ‖x.seq n‖ := (f.seq n).le_opNorm _
        _ ≤ Cf * Cx := mul_le_mul (hf n) (hx n) (norm_nonneg _) hCf
    exact abs_le.mp habs
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun n => f.seq n (x.seq n))) hle
  have hT : Tendsto (fun n => f.seq n (x.seq n)) (𝒰 : Filter ℕ) (nhds L) := hL
  have hEq : dualPairing (𝒰 := 𝒰) f x = L := hT.limUnder_eq
  rwa [hEq]

theorem abs_dualPairing_le (f : BoundedSeq (StrongDual ℝ E)) (x : BoundedSeq E) :
    |dualPairing (𝒰 := 𝒰) f x| ≤ BoundedSeq.ultraNorm 𝒰 f * BoundedSeq.ultraNorm 𝒰 x := by
  have h1 := (tendsto_dualPairing (𝒰 := 𝒰) f x).abs
  have h2 := (BoundedSeq.tendsto_ultraNorm 𝒰 f).mul (BoundedSeq.tendsto_ultraNorm 𝒰 x)
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => by
    simpa [Real.norm_eq_abs] using (f.seq n).le_opNorm (x.seq n))

/-- Canonical bounded linear embedding `(E^*)^𝒰 → (E^𝒰)^*`. -/
noncomputable def ultrapowerDualMap (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) :
    BanachUltrapower (StrongDual ℝ E) 𝒰 →L[ℝ] StrongDual ℝ (BanachUltrapower E 𝒰) :=
  let toFun_seq : BoundedSeq (StrongDual ℝ E) → StrongDual ℝ (BanachUltrapower E 𝒰) := fun f =>
    let Lf : BanachUltrapower E 𝒰 →ₗ[ℝ] ℝ :=
      { toFun := @Quotient.lift (BoundedSeq E) ℝ (BoundedSeq.ultraSetoid E 𝒰)
          (fun x => dualPairing (𝒰 := 𝒰) f x) fun x₁ x₂ hx => by
          have hsub : dualPairing (𝒰 := 𝒰) f x₁ - dualPairing (𝒰 := 𝒰) f x₂ =
              dualPairing (𝒰 := 𝒰) f (x₁ - x₂) := by
            have h1 := (tendsto_dualPairing (𝒰 := 𝒰) f x₁).sub (tendsto_dualPairing (𝒰 := 𝒰) f x₂)
            have h2 := tendsto_dualPairing (𝒰 := 𝒰) f (x₁ - x₂)
            have heq : (fun n => f.seq n (x₁.seq n) - f.seq n (x₂.seq n)) =
                (fun n => f.seq n ((x₁ - x₂).seq n)) :=
              funext fun n => (map_sub (f.seq n) (x₁.seq n) (x₂.seq n)).symm
            rw [heq] at h1
            exact tendsto_nhds_unique h1 h2
          have hle := abs_dualPairing_le (𝒰 := 𝒰) f (x₁ - x₂)
          rw [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx, mul_zero] at hle
          have h0 : dualPairing (𝒰 := 𝒰) f (x₁ - x₂) = 0 := abs_nonpos_iff.mp hle
          linarith
        map_add' := fun a b => Quotient.inductionOn₂ a b fun x y => by
          show dualPairing (𝒰 := 𝒰) f (x + y) =
            dualPairing (𝒰 := 𝒰) f x + dualPairing (𝒰 := 𝒰) f y
          have h1 := tendsto_dualPairing (𝒰 := 𝒰) f (x + y)
          have h2 := (tendsto_dualPairing (𝒰 := 𝒰) f x).add (tendsto_dualPairing (𝒰 := 𝒰) f y)
          have heq : (fun n => f.seq n ((x + y).seq n)) =
              (fun n => f.seq n (x.seq n) + f.seq n (y.seq n)) :=
            funext fun n => map_add (f.seq n) (x.seq n) (y.seq n)
          rw [heq] at h1
          exact tendsto_nhds_unique h1 h2
        map_smul' := fun c a => Quotient.inductionOn a fun x => by
          show dualPairing (𝒰 := 𝒰) f (c • x) = c * dualPairing (𝒰 := 𝒰) f x
          have h1 := tendsto_dualPairing (𝒰 := 𝒰) f (c • x)
          have h2 := (tendsto_dualPairing (𝒰 := 𝒰) f x).const_mul c
          have heq : (fun n => f.seq n ((c • x).seq n)) =
              (fun n => c * f.seq n (x.seq n)) :=
            funext fun n => by
              change f.seq n (c • x.seq n) = c * f.seq n (x.seq n)
              rw [map_smul, smul_eq_mul]
          rw [heq] at h1
          exact tendsto_nhds_unique h1 h2 }
    Lf.mkContinuous (BoundedSeq.ultraNorm 𝒰 f) fun a => Quotient.inductionOn a fun x => by
      change ‖dualPairing (𝒰 := 𝒰) f x‖ ≤ BoundedSeq.ultraNorm 𝒰 f * BoundedSeq.ultraNorm 𝒰 x
      rw [Real.norm_eq_abs]
      exact abs_dualPairing_le (𝒰 := 𝒰) f x
  let L : BanachUltrapower (StrongDual ℝ E) 𝒰 →ₗ[ℝ] StrongDual ℝ (BanachUltrapower E 𝒰) :=
    { toFun := @Quotient.lift (BoundedSeq (StrongDual ℝ E)) (StrongDual ℝ (BanachUltrapower E 𝒰))
        (BoundedSeq.ultraSetoid (StrongDual ℝ E) 𝒰) toFun_seq fun f₁ f₂ hf => by
        change toFun_seq f₁ = toFun_seq f₂
        ext a
        refine Quotient.inductionOn a fun x => ?_
        show dualPairing (𝒰 := 𝒰) f₁ x = dualPairing (𝒰 := 𝒰) f₂ x
        have hsub : dualPairing (𝒰 := 𝒰) f₁ x - dualPairing (𝒰 := 𝒰) f₂ x =
            dualPairing (𝒰 := 𝒰) (f₁ - f₂) x := by
          have h1 := (tendsto_dualPairing (𝒰 := 𝒰) f₁ x).sub (tendsto_dualPairing (𝒰 := 𝒰) f₂ x)
          have h2 := tendsto_dualPairing (𝒰 := 𝒰) (f₁ - f₂) x
          have heq : (fun n => f₁.seq n (x.seq n) - f₂.seq n (x.seq n)) =
              (fun n => (f₁ - f₂).seq n (x.seq n)) := rfl
          rw [heq] at h1
          exact tendsto_nhds_unique h1 h2
        have hle := abs_dualPairing_le (𝒰 := 𝒰) (f₁ - f₂) x
        rw [show BoundedSeq.ultraNorm 𝒰 (f₁ - f₂) = 0 from hf, zero_mul] at hle
        have h0 : dualPairing (𝒰 := 𝒰) (f₁ - f₂) x = 0 := abs_nonpos_iff.mp hle
        linarith
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => by
        change toFun_seq (f + g) = toFun_seq f + toFun_seq g
        ext c
        refine Quotient.inductionOn c fun x => ?_
        show dualPairing (𝒰 := 𝒰) (f + g) x = dualPairing (𝒰 := 𝒰) f x + dualPairing (𝒰 := 𝒰) g x
        have h1 := tendsto_dualPairing (𝒰 := 𝒰) (f + g) x
        have h2 := (tendsto_dualPairing (𝒰 := 𝒰) f x).add (tendsto_dualPairing (𝒰 := 𝒰) g x)
        have heq : (fun n => (f + g).seq n (x.seq n)) =
            (fun n => f.seq n (x.seq n) + g.seq n (x.seq n)) := rfl
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun r a => Quotient.inductionOn a fun f => by
        change toFun_seq (r • f) = r • toFun_seq f
        ext c
        refine Quotient.inductionOn c fun x => ?_
        show dualPairing (𝒰 := 𝒰) (r • f) x = r * dualPairing (𝒰 := 𝒰) f x
        have h1 := tendsto_dualPairing (𝒰 := 𝒰) (r • f) x
        have h2 := (tendsto_dualPairing (𝒰 := 𝒰) f x).const_mul r
        have heq : (fun n => (r • f).seq n (x.seq n)) =
            (fun n => r * f.seq n (x.seq n)) := rfl
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
  L.mkContinuous 1 fun a => Quotient.inductionOn a fun f => by
    change ‖toFun_seq f‖ ≤ 1 * BoundedSeq.ultraNorm 𝒰 f
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (BoundedSeq.ultraNorm_nonneg 𝒰 f) _

end BanachUltrapower

end Ultrapower

/-! ## Explicit Bochner Convolution, Arveson Spectrum, and Hopf Fibration `S³ → S²` -/

section ConcreteObjects

/-- Bochner convolution `Φ_f(x) = ∫ f(t) exp(t K) x dt` of an integrable real kernel with a
1-parameter isometric group `t ↦ exp(t K)`. -/
noncomputable def bochnerGroupConv
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (f : ℝ → ℝ) (x : W) : W :=
  ∫ t : ℝ, f t • NormedSpace.exp (t • K) x

/-- Complex adjoint-action Bochner convolution `∫ f(t) exp(i t H) B exp(-i t H) dt` for a
bounded self-adjoint operator `H` on a complex Hilbert space. -/
noncomputable def bochnerAdConvC
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : ℝ → ℂ) (B : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ t : ℝ, f t •
    (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))

/-- Real Fourier transform `f̂(ω) = ∫ e^{i ω t} f(t) dt`. -/
noncomputable def fourierReal (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)

/-- Complex Fourier transform `f̂(ω) = ∫ e^{i ω t} f(t) dt`. -/
noncomputable def fourierComplex (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f t

/-- Arveson spectrum `sp_α(B)` (Arveson 1974, Definition 2.1, p. 225) of `B ∈ B(ℋ)` under the
isometric automorphism group `α_t(B) = exp(i t A) B exp(-i t A)`. -/
def arvesonSpec
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) : Set ℝ :=
  {ω : ℝ | ∀ f : ℝ → ℂ, MeasureTheory.Integrable f MeasureTheory.volume →
    bochnerAdConvC A f B = 0 → fourierComplex f ω = 0}

/-- The classical Hopf fibration `S³ → S²`, mapping `(x₀, x₁, x₂, x₃)` (`z = x₀ + i x₁`,
`w = x₂ + i x₃`) to `(2(x₀ x₂ + x₁ x₃), 2(x₁ x₂ - x₀ x₃), x₀² + x₁² - x₂² - x₃²)`.
Note: in unit-quaternion coordinates `q = x₀ + x₁ i + x₂ j + x₃ k`, this coincides with
`q⁻¹ i q` up to a fixed coordinate permutation of `S²` (a homeomorphism). -/
noncomputable def hopfMap :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
  let x₀ := x.1.ofLp 0
  let x₁ := x.1.ofLp 1
  let x₂ := x.1.ofLp 2
  let x₃ := x.1.ofLp 3
  ⟨WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
      x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hx : ‖x.1‖ = 1 := by
      have h := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at h
      exact h
    have hx_sq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq x.1
      rw [hx, one_pow, Fin.sum_univ_four] at h1
      simpa [Real.norm_eq_abs, sq_abs, x₀, x₁, x₂, x₃] using h1.symm
    have hsq : ‖(WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
        x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hpoly :
          (2 * (x₀ * x₂ + x₁ * x₃)) ^ 2 + (2 * (x₁ * x₂ - x₀ * x₃)) ^ 2 +
            (x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) ^ 2 =
          (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ^ 2 := by ring
      rw [hpoly, hx_sq, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
        x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2] : EuclideanSpace ℝ (Fin 3))]⟩

end ConcreteObjects

/-! ## Classical Theorem Interfaces (Discharged Internally in Pure-Kernel Lean 4) -/

section AtomicCitations

/-- **C1b** (`arXiv:1906.09279v1`, Cor. 2.13, uniform smoothness half): Every uniformly
micro-semitransitive real Banach space is uniformly smooth. Paired with baseline
`UMSTImpliesUniformlyConvex` (`StatementDefs.lean`). -/
def UMSTImpliesUniformlySmooth : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    (∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
      ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
        ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε) →
    IsUniformlySmooth Y

/-- **C3** (Cabello Sánchez, `arXiv:2109.01906v1`, Thm. 2.4): Every `Λ`-Lipschitz-transitive
real Banach space (`Λ ≥ 1`) has real-analytic norm off zero. -/
def LTNormAnalytic : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Λ : ℝ}, 1 ≤ Λ → IsLipschitzTransitive X Λ →
    AnalyticOnNhd ℝ (fun x : X => ‖x‖) {x : X | x ≠ 0}

/-- **C4** (Lumer 1961, *Trans. Amer. Math. Soc.* **100**, pp. 29–43, Thm. 12): Every bounded
operator with zero numerical range (`IsStateSkewHermitian S`) generates a 1-parameter group
of linear isometries (`IsExpSkewHermitian S`). -/
def LumerSkewHermitian : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : X →L[ℝ] X), IsStateSkewHermitian S → IsExpSkewHermitian S

/-- **C5** (Sinclair 1971, *Proc. Amer. Math. Soc.* **28**, no. 2, pp. 446–450, Thm. 1):
For every Hermitian operator `H` on a complex Banach space (`exp(i t H)` is an isometry for
all `t : ℝ`), the spectral radius equals the operator norm. -/
def SinclairSpectralRadius : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (H : X →L[ℂ] X),
    (∀ (t : ℝ) (x : X), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) x‖ = ‖x‖) →
    spectralRadius ℂ H = (‖H‖₊ : ENNReal)

/-- **C7** (Heinrich 1980, *J. Reine Angew. Math.* **313**, pp. 72–104, Prop. 7.1): For every
uniformly convex and uniformly smooth (in particular superreflexive) real Banach space `E`
and every ultrafilter `𝒰` on `ℕ`, the canonical embedding `(E^*)^𝒰 → (E^𝒰)^*` is surjective. -/
def HeinrichUltrapowerDuality : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E], IsUniformlySmooth E → ∀ (𝒰 : Ultrafilter ℕ),
    Function.Surjective (BanachUltrapower.ultrapowerDualMap E 𝒰)

/-- **C8a** (Auerbach 1933–34, *Studia Math.* **4–5** / Mazur 1932): Every finite-dimensional
real or complex Banach space whose linear isometry group acts transitively on its unit sphere
is isometric to a Hilbert space. -/
def AuerbachMazurFiniteDimMT : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module.Finite 𝕜 E],
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ T : E ≃ₗᵢ[𝕜] E, T x = y) →
    IsIsometricToHilbert 𝕜 E

/-- **C8b** (John 1948, *Studies and Essays Presented to R. Courant*, pp. 187–204; Ball 1997,
*MSRI Publ.* **31**, Thm. 3.1, p. 13, origin-symmetric contact-point form):
Every compact origin-symmetric (`∀ x ∈ K, -x ∈ K`) convex body `K ⊂ ℝ^d` with nonempty interior
admits a linear automorphism `M ∈ GL(d, ℝ)` satisfying `B₂^d ⊆ M(K)` together with unit contact
points `u₁, ..., u_N ∈ ∂(M(K)) ∩ S^{d-1}` and weights `c₁, ..., c_N > 0` satisfying
`∑ cᵢ uᵢ = 0` and `∑ cᵢ ⟨uᵢ, x⟩ uᵢ = x` (the exported interface records this linear
normalization and contact-point decomposition without asserting uniqueness of the maximal-volume
inscribed ellipsoid). -/
def JohnEllipsoidContact : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))),
    IsCompact K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) → (interior K).Nonempty →
    ∃ (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ),
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → x ∈ M '' K) ∧
      (∀ i, u i ∈ frontier (M '' K) ∧ ‖u i‖ = 1 ∧ 0 < c i) ∧
      (∑ i : Fin N, c i • u i = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin N, (c i * ⟪u i, x⟫_ℝ) • u i = x

/-- **C8c** (Peter–Weyl 1927 / Weyl 1925, Casimir eigenspace density for `su(2)`): For every
bounded skew-adjoint representation `(j₁, j₂, j₃)` of `su(2)` (`[j₁, j₂] = 2 j₃` cyclically)
on a real Hilbert space `H`, the Casimir eigenspaces `ker (Ω - m(m + 2) I)` (`m ∈ ℕ`,
`Ω = -(j₁² + j₂² + j₃²)`) have dense linear span in `H`. (Parity `exp(π j₃) = (-1)^m` is
derived separately in Lean from `Ω v = m(m + 2) v`, not bundled here.) -/
def PeterWeylSU2CasimirDensity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j₁ j₂ j₃ : H →L[ℝ] H),
    j₁† = -j₁ → j₂† = -j₂ → j₃† = -j₃ →
    opBracket j₁ j₂ = (2 : ℝ) • j₃ →
    opBracket j₂ j₃ = (2 : ℝ) • j₁ →
    opBracket j₃ j₁ = (2 : ℝ) • j₂ →
    let Ω : H →L[ℝ] H := -(j₁ * j₁ + j₂ * j₂ + j₃ * j₃)
    Submodule.topologicalClosure
      (⨆ m : ℕ, LinearMap.ker ((Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) :
        H →ₗ[ℝ] H)) = ⊤

/-- **C10a** (Hopf 1931, *Math. Ann.* **104**, pp. 637–665, Satz I): The Hopf fibration
`S³ → S²` is not null-homotopic. -/
def HopfFibrationNotNullHomotopic : Prop :=
  ¬ ∃ (H : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Continuous H ∧ (∀ x, H (0, x) = hopfMap x) ∧ (∀ x, H (1, x) = c)

/-- **C10b** (Brouwer 1911, *Math. Ann.* **71**, pp. 97–115): The identity map `S³ → S³` is
not null-homotopic. -/
def IdS3NotNullHomotopic : Prop :=
  ¬ ∃ (H : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = c)

/-- **C11a** (Paley–Wiener / Bernstein identity for bounded isometric 1-parameter groups;
Arveson 1974, *J. Funct. Anal.* **15**, §2): For a bounded skew-Hermitian operator `K` on a
real Banach space `W`, any `f ∈ L¹(ℝ)` whose Fourier transform equals `1` on a neighborhood
`[-‖K‖ - δ, ‖K‖ + δ]` (`δ > 0`) satisfies `bochnerGroupConv K f x = x`. -/
def PaleyWienerBoundedGroupIdentity : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W), IsExpSkewHermitian K →
    ∀ (f : ℝ → ℝ), MeasureTheory.Integrable f MeasureTheory.volume →
      (∃ δ > (0 : ℝ), ∀ ω : ℝ, |ω| ≤ ‖K‖ + δ → fourierReal f ω = 1) →
      ∀ x : W, bochnerGroupConv K f x = x

/-- **C11b** (Arveson 1974, *J. Funct. Anal.* **15**, pp. 217–243, Theorem 2.3 and its
Corollary 2, spectral-subspace additivity `M^α(E) M^H(F) ⊆ M^H(E + F)`): For a bounded
self-adjoint operator `A` on a complex Hilbert space `H`, orthogonal projections `P₁, P₂`
commuting with `A` localizing `A` to `[a, b]`
and `[c, d]` respectively, and `B ∈ B(H)` with `arvesonSpec A B ⊆ [s, t]`, if `[s + a, t + b]`
is disjoint from `[c, d]` then `P₂ * B * P₁ = 0`. (The Fourier-support bridge from filtered
operators to `arvesonSpec` is proved in Lean, not bundled here.) -/
def ArvesonSpectralSubspaceAdditivity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B P₁ P₂ : H →L[ℂ] H) (a b c d s t : ℝ),
    ContinuousLinearMap.adjoint A = A →
    P₁ * P₁ = P₁ → ContinuousLinearMap.adjoint P₁ = P₁ → P₁ * A = A * P₁ →
    P₂ * P₂ = P₂ → ContinuousLinearMap.adjoint P₂ = P₂ → P₂ * A = A * P₂ →
    (∀ v : H, a * ‖P₁ v‖ ^ 2 ≤ RCLike.re ⟪A (P₁ v), P₁ v⟫_ℂ ∧
      RCLike.re ⟪A (P₁ v), P₁ v⟫_ℂ ≤ b * ‖P₁ v‖ ^ 2) →
    (∀ v : H, c * ‖P₂ v‖ ^ 2 ≤ RCLike.re ⟪A (P₂ v), P₂ v⟫_ℂ ∧
      RCLike.re ⟪A (P₂ v), P₂ v⟫_ℂ ≤ d * ‖P₂ v‖ ^ 2) →
    arvesonSpec A B ⊆ Set.Icc s t →
    (t + b < c ∨ d < s + a) →
    P₂ * B * P₁ = 0

/-- **C12** (von Neumann 1930, *Math. Ann.* **102**, pp. 49–131; Riesz–Sz.-Nagy §107, Spectral
Theorem for bounded self-adjoint operators on real or complex Hilbert spaces): For every
bounded self-adjoint `T` and real cut `a`, there is an orthogonal projection `P` in the double
commutant `{T}''` splitting `T ≤ a` on `ran P` and `T ≥ a` on `ker P`. -/
def SpectralProjectionSelfAdjoint : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : H →L[𝕜] H), ContinuousLinearMap.adjoint T = T → ∀ a : ℝ,
    ∃ P : H →L[𝕜] H,
      P * P = P ∧ ContinuousLinearMap.adjoint P = P ∧
      (∀ S : H →L[𝕜] H, S * T = T * S → S * P = P * S) ∧
      (∀ v : H, RCLike.re ⟪T (P v), P v⟫_𝕜 ≤ a * ‖P v‖ ^ 2) ∧
      (∀ v : H, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_𝕜)

/-- **C13** (Dixmier 1950, *Acta Sci. Math. Szeged* **12**, pp. 213–227, Théorème 6): Every
uniformly bounded representation of an abelian group (which admits a left-invariant mean) on
a real Hilbert space is similar to an orthogonal representation. -/
def DixmierAbelianUnitarization : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : Type u) [CommGroup G] (π : G →* (H ≃L[ℝ] H)),
    (∃ C : ℝ, 0 < C ∧ ∀ g : G, ‖(π g : H →L[ℝ] H)‖ ≤ C) →
    ∃ e : H ≃L[ℝ] H, ∀ g : G, ∀ u v : H, ⟪e (π g u), e (π g v)⟫_ℝ = ⟪e u, e v⟫_ℝ

/-- **C14** (Lorch 1939, *Bull. Amer. Math. Soc.* **45**, pp. 945–947, Theorem 2 on p. 947):
On every reflexive real Banach space `E`, every power-bounded operator `T : E →L[ℝ] E` is mean
ergodic: its Cesàro averages `(n + 1)⁻¹ • ∑_{k=0}^n T^k x` converge in norm for every `x : E`. -/
def LorchReflexiveMeanErgodic : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    ∀ (T : E →L[ℝ] E), (∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C) →
    ∀ x : E, ∃ y : E,
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) x)
        atTop (nhds y)

end AtomicCitations

end MicrotransitiveBanachSpacesAreHilbert.Problem15
