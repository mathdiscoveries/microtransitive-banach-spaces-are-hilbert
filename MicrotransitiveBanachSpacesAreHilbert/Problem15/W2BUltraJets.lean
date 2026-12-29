/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOsculatingJets
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BUltrapowerKit

/-!
# Ultrapower Permanence of Analytic Norm Jets (`D^k F_{E^𝒰} = (D^k F_E)_𝒰`, `k = 1, 2, 3`)

Assume `LTNormAnalytic` and let `E` be a real `Λ`-LT Banach space with `Λ ≥ 1`. For an
ultrafilter on `ℕ` and a sequence `x` of unit vectors, the first three derivatives of `halfSq`
at `mk x` applied to classes of bounded sequences are the ultralimits of the corresponding
derivatives on `E` applied coordinatewise.

* `d4F_smul`: `(-2)`-homogeneity of `D⁴F`.
* `taylor_remainder_halfSq`: uniform 4th-order Taylor remainder bound along `t ↦ halfSq (x + t u)`
  with constant depending only on `‖D⁴F(x₀)‖` at one base point `x₀ ∈ S_E` (by `Iso(E)`-transitivity
  and homogeneity).
* `tendsto_jets_diag_ultrapower` gives the first derivative identity and the diagonal
  identities of orders two and three. Polarization gives the full multilinear identities
  in `tendsto_d2F_ultrapower` and `tendsto_d3F_ultrapower`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section UltraJets

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(-2)`-homogeneity of `D⁴F`: `D⁴F(r • y) = r⁻² • D⁴F(y)` for `r > 0`. -/
theorem d4F_smul (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {r : ℝ} (hr : 0 < r) {y : E} (hy : y ≠ 0) (a b c d : E) :
    d4F E (r • y) a b c d = r⁻¹ ^ 2 * d4F E y a b c d := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  let ev : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ d).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) b))
  have h1 : HasFDerivAt (fun z => d3F E (r • z) b c d)
      ((ev.comp (d4F E (r • y))).comp (r • ContinuousLinearMap.id ℝ E)) y :=
    (ev.hasFDerivAt.comp (r • y) (hasFDerivAt_d3F hF hry)).comp y
      (r • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 : HasFDerivAt (fun z => r⁻¹ * d3F E z b c d) (r⁻¹ • (ev.comp (d4F E y))) y :=
    (ev.hasFDerivAt.comp y (hasFDerivAt_d3F hF hy)).const_mul r⁻¹
  have heq : (fun z => d3F E (r • z) b c d) =ᶠ[𝓝 y] fun z => r⁻¹ * d3F E z b c d := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d3F_smul hF hr hz b c d
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, ev] at hu
  have hmul : r * d4F E (r • y) a b c d = r⁻¹ * d4F E y a b c d := hu
  calc d4F E (r • y) a b c d = r⁻¹ * (r * d4F E (r • y) a b c d) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    _ = r⁻¹ * (r⁻¹ * d4F E y a b c d) := by rw [hmul]
    _ = r⁻¹ ^ 2 * d4F E y a b c d := by ring

/-- Uniform norm bound on `D⁴F` over the annulus `1/2 ≤ ‖y‖ ≤ 3/2`. -/
theorem norm_d4F_le_annulus {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) {y : E} (hy_lo : (1 / 2 : ℝ) ≤ ‖y‖) :
    ‖d4F E y‖ ≤ 4 * ‖d4F E x₀‖ := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hypos : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.1 hypos
  set u : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hyu : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
  obtain ⟨T, hTx, -⟩ := hLT x₀ u hx₀ hu
  have hinv_sq : ‖y‖⁻¹ ^ 2 ≤ 4 := by
    have h1 : ‖y‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hypos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 := pow_le_pow_left₀ (inv_nonneg.2 hypos.le) h1 2
    norm_num at h2
    rwa [← inv_pow] at h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
  change ‖d4F E y a b c d‖ ≤ _
  rw [hyu, d4F_smul hF hypos hu0 a b c d, ← hTx]
  have hiso := d4F_iso hF T hx₀0 (T.symm a) (T.symm b) (T.symm c) (T.symm d)
  simp only [T.apply_symm_apply] at hiso
  rw [hiso, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  have h0 : ‖d4F E x₀ (T.symm a) (T.symm b) (T.symm c) (T.symm d)‖ ≤
      ‖d4F E x₀‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
    calc ‖d4F E x₀ (T.symm a) (T.symm b) (T.symm c) (T.symm d)‖
        ≤ ‖d4F E x₀ (T.symm a) (T.symm b) (T.symm c)‖ * ‖T.symm d‖ :=
          (d4F E x₀ (T.symm a) (T.symm b) (T.symm c)).le_opNorm _
      _ ≤ ‖d4F E x₀ (T.symm a) (T.symm b)‖ * ‖T.symm c‖ * ‖T.symm d‖ :=
          mul_le_mul_of_nonneg_right ((d4F E x₀ (T.symm a) (T.symm b)).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖d4F E x₀ (T.symm a)‖ * ‖T.symm b‖ * ‖T.symm c‖ * ‖T.symm d‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((d4F E x₀ (T.symm a)).le_opNorm _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ‖d4F E x₀‖ * ‖T.symm a‖ * ‖T.symm b‖ * ‖T.symm c‖ * ‖T.symm d‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((d4F E x₀).le_opNorm _) (norm_nonneg _))
              (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖d4F E x₀‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
          simp only [T.symm.norm_map]
  calc ‖y‖⁻¹ ^ 2 * ‖d4F E x₀ (T.symm a) (T.symm b) (T.symm c) (T.symm d)‖
      ≤ 4 * (‖d4F E x₀‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) :=
        mul_le_mul hinv_sq h0 (norm_nonneg _) (by norm_num)
    _ = 4 * ‖d4F E x₀‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring

/-- Four-step elementary mean-value bound: if `h(0) = h'(0) = h''(0) = h'''(0) = 0` and
`|h''''(s)| ≤ M` on `[-1, 1]`, then `|h(t)| ≤ M * |t|^4` on `[-1, 1]`. -/
theorem abs_le_of_fourth_deriv_le {h h1 h2 h3 h4 : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h1 s) s)
    (hd2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h1 (h2 s) s)
    (hd3 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h2 (h3 s) s)
    (hd4 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h3 (h4 s) s)
    (h0 : h 0 = 0) (h10 : h1 0 = 0) (h20 : h2 0 = 0) (h30 : h3 0 = 0)
    (hb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h4 s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |h t| ≤ M * |t| ^ 4 := by
  have step : ∀ (f f' : ℝ → ℝ) (C : ℝ), 0 ≤ C → f 0 = 0 →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, |f' s| ≤ C) →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f s| ≤ C * |s| := by
    intro f f' C hC hf0 hfd hfb s hs
    have hseg : ∀ r : ℝ, r ∈ Set.Icc (-|s|) |s| → r ∈ Set.Icc (-1 : ℝ) 1 := by
      intro r hr
      have habs : |s| ≤ 1 := abs_le.2 hs
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (-|s|) |s| := ⟨by linarith [abs_nonneg s], abs_nonneg s⟩
    have hsmem : s ∈ Set.Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hfd r (hseg r hr)).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hfb r (hseg r hr))
      (convex_Icc (-|s|) |s|)
      h0mem hsmem
    simpa [hf0, Real.norm_eq_abs] using hmv
  have stepPow : ∀ (f f' : ℝ → ℝ) (C : ℝ) (k : ℕ), 0 ≤ C → f 0 = 0 →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, |f' s| ≤ C * |s| ^ k) →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f s| ≤ C * |s| ^ (k + 1) := by
    intro f f' C k hC hf0 hfd hfb s hs
    have hseg : ∀ r : ℝ, r ∈ Set.Icc (-|s|) |s| → r ∈ Set.Icc (-1 : ℝ) 1 := by
      intro r hr
      have habs : |s| ≤ 1 := abs_le.2 hs
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (-|s|) |s| := ⟨by linarith [abs_nonneg s], abs_nonneg s⟩
    have hsmem : s ∈ Set.Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hfd r (hseg r hr)).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        have hrle : |r| ≤ |s| := abs_le.2 hr
        exact (hfb r (hseg r hr)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hrle k) hC))
      (convex_Icc (-|s|) |s|)
      h0mem hsmem
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_succ] at hmv
    exact hmv
  have hb3 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h3 s| ≤ M * |s| ^ 1 := fun s hs => by
    simpa using step h3 h4 M hM h30 hd4 hb s hs
  have hb2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h2 s| ≤ M * |s| ^ 2 :=
    stepPow h2 h3 M 1 hM h20 hd3 hb3
  have hb1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h1 s| ≤ M * |s| ^ 3 :=
    stepPow h1 h2 M 2 hM h10 hd2 hb2
  exact stepPow h h1 M 3 hM h0 hd1 hb1 t ht

/-- Uniform 4th-order Taylor remainder for `t ↦ halfSq E (x + t • u)` when `‖x‖ = 1` and
`‖u‖ ≤ 1/2`. -/
theorem taylor_remainder_halfSq {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {x₀ x u : E} (hx₀ : ‖x₀‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |halfSq E (x + t • u) - halfSq E x - t * d1F E x u -
      (t ^ 2 / 2) * d2F E x u u - (t ^ 3 / 6) * d3F E x u u u| ≤
      4 * ‖d4F E x₀‖ * ‖u‖ ^ 4 * |t| ^ 4 := by
  have hge : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖x + s • u‖ := by
    intro s hs
    have hs1 : |s| ≤ 1 := abs_le.2 hs
    have hsu : ‖s • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖u‖ ≤ 1 * (1 / 2) := mul_le_mul hs1 hu (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have htri := norm_sub_norm_le x (-(s • u))
    rw [sub_neg_eq_add, norm_neg, hx] at htri
    linarith
  have hne : ∀ s ∈ Set.Icc (-1 : ℝ) 1, x + s • u ≠ 0 := fun s hs =>
    norm_pos_iff.1 (by linarith [hge s hs])
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • u) u s := fun s => by
    have h1 := ((hasDerivAt_id s).smul_const u).const_add x
    simpa using h1
  let h : ℝ → ℝ := fun s => halfSq E (x + s • u) - halfSq E x - s * d1F E x u -
    (s ^ 2 / 2) * d2F E x u u - (s ^ 3 / 6) * d3F E x u u u
  let h1 : ℝ → ℝ := fun s => d1F E (x + s • u) u - d1F E x u -
    s * d2F E x u u - (s ^ 2 / 2) * d3F E x u u u
  let h2 : ℝ → ℝ := fun s => d2F E (x + s • u) u u - d2F E x u u - s * d3F E x u u u
  let h3 : ℝ → ℝ := fun s => d3F E (x + s • u) u u u - d3F E x u u u
  let h4 : ℝ → ℝ := fun s => d4F E (x + s • u) u u u u
  have hd1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h1 s) s := by
    intro s hs
    have hg := (hasFDerivAt_halfSq hF (hne s hs)).comp_hasDerivAt s (hline s)
    have hpoly : HasDerivAt (fun r : ℝ => halfSq E x + r * d1F E x u +
        (r ^ 2 / 2) * d2F E x u u + (r ^ 3 / 6) * d3F E x u u u)
        (d1F E x u + s * d2F E x u u + (s ^ 2 / 2) * d3F E x u u u) s := by
      have p1 : HasDerivAt (fun r : ℝ => r * d1F E x u) (d1F E x u) s := by
        simpa using (hasDerivAt_id s).mul_const (d1F E x u)
      have p2 : HasDerivAt (fun r : ℝ => (r ^ 2 / 2) * d2F E x u u) (s * d2F E x u u) s := by
        have := ((hasDerivAt_pow 2 s).div_const 2).mul_const (d2F E x u u)
        convert this using 1; ring
      have p3 : HasDerivAt (fun r : ℝ => (r ^ 3 / 6) * d3F E x u u u) ((s ^ 2 / 2) * d3F E x u u u) s := by
        have := ((hasDerivAt_pow 3 s).div_const 6).mul_const (d3F E x u u u)
        convert this using 1; ring
      have psum := (p1.const_add (halfSq E x)).add p2 |>.add p3
      convert psum using 1
    have hsub := hg.sub hpoly
    convert hsub using 1
    · ext r; simp only [h, Pi.sub_apply, Function.comp_apply]; ring
    · simp only [h1]; ring
  have hd2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h1 (h2 s) s := by
    intro s hs
    let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
    have hg := (ev1.hasFDerivAt.comp (x + s • u) (hasFDerivAt_d1F hF (hne s hs))).comp_hasDerivAt s
      (hline s)
    have hpoly : HasDerivAt (fun r : ℝ => d1F E x u + r * d2F E x u u +
        (r ^ 2 / 2) * d3F E x u u u) (d2F E x u u + s * d3F E x u u u) s := by
      have p1 : HasDerivAt (fun r : ℝ => r * d2F E x u u) (d2F E x u u) s := by
        simpa using (hasDerivAt_id s).mul_const (d2F E x u u)
      have p2 : HasDerivAt (fun r : ℝ => (r ^ 2 / 2) * d3F E x u u u) (s * d3F E x u u u) s := by
        have := ((hasDerivAt_pow 2 s).div_const 2).mul_const (d3F E x u u u)
        convert this using 1; ring
      have psum := (p1.const_add (d1F E x u)).add p2
      convert psum using 1
    have hsub := hg.sub hpoly
    convert hsub using 1
    · ext r; simp only [h1, ev1, Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.apply_apply]; ring
    · simp only [h2, ev1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; ring
  have hd3 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h2 (h3 s) s := by
    intro s hs
    let ev2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
    have hg := (ev2.hasFDerivAt.comp (x + s • u) (hasFDerivAt_d2F hF (hne s hs))).comp_hasDerivAt s
      (hline s)
    have hpoly : HasDerivAt (fun r : ℝ => d2F E x u u + r * d3F E x u u u) (d3F E x u u u) s := by
      have p1 : HasDerivAt (fun r : ℝ => r * d3F E x u u u) (d3F E x u u u) s := by
        simpa using (hasDerivAt_id s).mul_const (d3F E x u u u)
      exact p1.const_add (d2F E x u u)
    have hsub := hg.sub hpoly
    convert hsub using 1
    · ext r
      simp only [h2, ev2, Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply]
      ring
    · simp only [h3, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hd4 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h3 (h4 s) s := by
    intro s hs
    let ev3 : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) u))
    have hg := (ev3.hasFDerivAt.comp (x + s • u) (hasFDerivAt_d3F hF (hne s hs))).comp_hasDerivAt s
      (hline s)
    have hsub := hg.sub_const (d3F E x u u u)
    convert hsub using 1
    · ext r; rfl
    · rfl
  have hb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h4 s| ≤ 4 * ‖d4F E x₀‖ * ‖u‖ ^ 4 := by
    intro s hs
    have hM := norm_d4F_le_annulus hLT hF hx₀ (hge s hs)
    have hle : ‖d4F E (x + s • u) u u u u‖ ≤ ‖d4F E (x + s • u)‖ * ‖u‖ ^ 4 := by
      calc ‖d4F E (x + s • u) u u u u‖
          ≤ ‖d4F E (x + s • u) u u u‖ * ‖u‖ := (d4F E (x + s • u) u u u).le_opNorm u
        _ ≤ ‖d4F E (x + s • u) u u‖ * ‖u‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right ((d4F E (x + s • u) u u).le_opNorm u) (norm_nonneg u)
        _ ≤ ‖d4F E (x + s • u) u‖ * ‖u‖ * ‖u‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((d4F E (x + s • u) u).le_opNorm u) (norm_nonneg u))
              (norm_nonneg u)
        _ ≤ ‖d4F E (x + s • u)‖ * ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ((d4F E (x + s • u)).le_opNorm u) (norm_nonneg u))
                (norm_nonneg u))
              (norm_nonneg u)
        _ = ‖d4F E (x + s • u)‖ * ‖u‖ ^ 4 := by ring
    rw [← Real.norm_eq_abs]
    exact hle.trans (mul_le_mul_of_nonneg_right hM (pow_nonneg (norm_nonneg u) 4))
  exact abs_le_of_fourth_deriv_le (by positivity) hd1 hd2 hd3 hd4
    (by simp [h]) (by simp [h1]) (by simp [h2]) (by simp [h3]) hb ht

/-- If a cubic polynomial `a₁ t + (a₂/2) t² + (a₃/6) t³` is `O(|t|⁴)` on `[-1, 1]`, then
`a₁ = a₂ = a₃ = 0`. -/
theorem cubic_zero_of_quartic_bound {a₁ a₂ a₃ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |a₁ * t + (a₂ / 2) * t ^ 2 + (a₃ / 6) * t ^ 3| ≤ C * |t| ^ 4) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  have h1 : a₁ = 0 := by
    by_contra ha1
    have hpos : 0 < |a₁| := abs_pos.2 ha1
    set K : ℝ := |a₂ / 2| + |a₃ / 6| + C + 1
    set t : ℝ := min 1 (|a₁| / (2 * K))
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htK : t ≤ |a₁| / (2 * K) := min_le_right _ _
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have hle := h t hmem
    rw [abs_of_pos ht0] at hle
    have htri : |a₁| * t - (|a₂ / 2| * t ^ 2 + |a₃ / 6| * t ^ 3) ≤
        |a₁ * t + (a₂ / 2) * t ^ 2 + (a₃ / 6) * t ^ 3| := by
      have hsub := abs_sub_abs_le_abs_sub (a₁ * t) (-((a₂ / 2) * t ^ 2 + (a₃ / 6) * t ^ 3))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos ht0] at hsub
      have hadd : |(a₂ / 2) * t ^ 2 + (a₃ / 6) * t ^ 3| ≤ |a₂ / 2| * t ^ 2 + |a₃ / 6| * t ^ 3 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (pow_nonneg ht0.le 3)]
      rw [← add_assoc] at hsub
      linarith
    have ht2 : t ^ 2 ≤ t * t := by rw [sq]
    have ht3 : t ^ 3 ≤ t * t := by nlinarith
    have ht4 : t ^ 4 ≤ t * t := by nlinarith
    have hbound : (|a₂ / 2| * t ^ 2 + |a₃ / 6| * t ^ 3) + C * t ^ 4 ≤ K * (t * t) := by
      have h1' : |a₂ / 2| * t ^ 2 ≤ |a₂ / 2| * (t * t) :=
        mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)
      have h2' : |a₃ / 6| * t ^ 3 ≤ |a₃ / 6| * (t * t) :=
        mul_le_mul_of_nonneg_left ht3 (abs_nonneg _)
      have h3' : C * t ^ 4 ≤ C * (t * t) := mul_le_mul_of_nonneg_left ht4 hC
      dsimp [K]; nlinarith
    have hKt : K * t ≤ |a₁| / 2 := by
      have hKpos : 0 < K := by dsimp [K]; positivity
      calc K * t ≤ K * (|a₁| / (2 * K)) := mul_le_mul_of_nonneg_left htK hKpos.le
        _ = |a₁| / 2 := by field_simp [hKpos.ne']
    nlinarith
  subst h1
  simp only [zero_mul, zero_add] at h
  have h2 : a₂ = 0 := by
    by_contra ha2
    have hpos : 0 < |a₂ / 2| := abs_pos.2 (div_ne_zero ha2 two_ne_zero)
    set K : ℝ := |a₃ / 6| + C + 1
    set t : ℝ := min 1 (|a₂ / 2| / (2 * K))
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htK : t ≤ |a₂ / 2| / (2 * K) := min_le_right _ _
    have hle := h t ⟨by linarith, ht1⟩
    rw [abs_of_pos ht0] at hle
    have htri : |a₂ / 2| * t ^ 2 - |a₃ / 6| * t ^ 3 ≤ |(a₂ / 2) * t ^ 2 + (a₃ / 6) * t ^ 3| := by
      have hsub := abs_sub_abs_le_abs_sub ((a₂ / 2) * t ^ 2) (-((a₃ / 6) * t ^ 3))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
        abs_of_nonneg (pow_nonneg ht0.le 3)] at hsub
      exact hsub
    have hbound : |a₃ / 6| * t ^ 3 + C * t ^ 4 ≤ K * t ^ 3 := by
      have ht43 : t ^ 4 ≤ t ^ 3 := by
        have : t ^ 4 = t ^ 3 * t := by ring
        rw [this]; nlinarith [pow_nonneg ht0.le 3]
      have h3' : C * t ^ 4 ≤ C * t ^ 3 := mul_le_mul_of_nonneg_left ht43 hC
      dsimp [K]; nlinarith [pow_nonneg ht0.le 3]
    have hKt : K * t ≤ |a₂ / 2| / 2 := by
      have hKpos : 0 < K := by dsimp [K]; positivity
      calc K * t ≤ K * (|a₂ / 2| / (2 * K)) := mul_le_mul_of_nonneg_left htK hKpos.le
        _ = |a₂ / 2| / 2 := by field_simp [hKpos.ne']
    have ht2pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    nlinarith
  subst h2
  simp only [zero_div, zero_mul, zero_add] at h
  have h3 : a₃ = 0 := by
    by_contra ha3
    have hpos : 0 < |a₃ / 6| := abs_pos.2 (div_ne_zero ha3 (by norm_num))
    set K : ℝ := C + 1
    set t : ℝ := min 1 (|a₃ / 6| / (2 * K))
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htK : t ≤ |a₃ / 6| / (2 * K) := min_le_right _ _
    have hle := h t ⟨by linarith, ht1⟩
    rw [abs_of_pos ht0, abs_mul, abs_of_nonneg (pow_nonneg ht0.le 3)] at hle
    have hKt : C * t ≤ |a₃ / 6| / 2 := by
      have h1' : K * t ≤ |a₃ / 6| / 2 := by
        have hKpos : 0 < K := by dsimp [K]; positivity
        calc K * t ≤ K * (|a₃ / 6| / (2 * K)) := mul_le_mul_of_nonneg_left htK hKpos.le
          _ = |a₃ / 6| / 2 := by field_simp [hKpos.ne']
      dsimp [K] at h1'; nlinarith
    have ht3pos : 0 < t ^ 3 := pow_pos ht0 3
    nlinarith
  exact ⟨rfl, rfl, h3⟩

/-- Diagonal ultrapower jet identities (`d1F`, `d2F`, `d3F` evaluated on `(u, u, u)`). -/
theorem tendsto_jets_diag_ultrapower [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hLTAnalytic : LTNormAnalytic.{u})
    (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) (hx : ∀ n, ‖x.seq n‖ = 1) (u : BoundedSeq E) :
    Tendsto (fun n => d1F E (x.seq n) (u.seq n)) (𝒰 : Filter ℕ)
      (𝓝 (d1F (BanachUltrapower E 𝒰) (BanachUltrapower.mk x) (BanachUltrapower.mk u))) ∧
    Tendsto (fun n => d2F E (x.seq n) (u.seq n) (u.seq n)) (𝒰 : Filter ℕ)
      (𝓝 (d2F (BanachUltrapower E 𝒰) (BanachUltrapower.mk x)
        (BanachUltrapower.mk u) (BanachUltrapower.mk u))) ∧
    Tendsto (fun n => d3F E (x.seq n) (u.seq n) (u.seq n) (u.seq n)) (𝒰 : Filter ℕ)
      (𝓝 (d3F (BanachUltrapower E 𝒰) (BanachUltrapower.mk x)
        (BanachUltrapower.mk u) (BanachUltrapower.mk u) (BanachUltrapower.mk u))) := by
  have hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hLTU : IsLipschitzTransitive (BanachUltrapower E 𝒰) Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have hFU : ContDiffOn ℝ ⊤ (halfSq (BanachUltrapower E 𝒰)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛ hLTU hLTAnalytic
  -- Rescale `u` to `v = α • u` with `‖v.seq n‖ ≤ 1/2` for all `n`.
  obtain ⟨Cu, hCu, hu_bdd⟩ := u.bdd
  set α : ℝ := 1 / (2 * (Cu + 1))
  have hα : 0 < α := by positivity
  let v : BoundedSeq E := α • u
  have hv_le : ∀ n, ‖v.seq n‖ ≤ 1 / 2 := fun n => by
    change ‖α • u.seq n‖ ≤ 1 / 2
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    calc α * ‖u.seq n‖ ≤ α * Cu := mul_le_mul_of_nonneg_left (hu_bdd n) hα.le
      _ ≤ α * (Cu + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = 1 / 2 := by dsimp [α]; field_simp
  have hxU : ‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ = 1 :=
    tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x)
      (tendsto_const_nhds.congr fun n => (hx n).symm)
  have hvU : ‖(BanachUltrapower.mk v : BanachUltrapower E 𝒰)‖ ≤ 1 / 2 :=
    BanachUltrapower.norm_mk_le_of_forall hv_le
  -- Uniform bounds on `d1F, d2F, d3F` on the unit sphere (via `Iso(E)`-transitivity from `x.seq 0`).
  set x₀ := x.seq 0
  have hx₀ : ‖x₀‖ = 1 := hx 0
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hbdd1 : ∀ n, |d1F E (x.seq n) (v.seq n)| ≤ ‖d1F E x₀‖ := fun n => by
    obtain ⟨T, hTx, -⟩ := hLT x₀ (x.seq n) hx₀ (hx n)
    rw [← hTx]
    have h1 := d1F_iso hF T hx₀0 (T.symm (v.seq n))
    simp only [T.apply_symm_apply] at h1
    rw [h1, ← Real.norm_eq_abs]
    calc ‖d1F E x₀ (T.symm (v.seq n))‖ ≤ ‖d1F E x₀‖ * ‖T.symm (v.seq n)‖ :=
          (d1F E x₀).le_opNorm _
      _ = ‖d1F E x₀‖ * ‖v.seq n‖ := by rw [T.symm.norm_map]
      _ ≤ ‖d1F E x₀‖ * 1 := mul_le_mul_of_nonneg_left ((hv_le n).trans (by norm_num)) (norm_nonneg _)
      _ = ‖d1F E x₀‖ := mul_one _
  have hbdd2 : ∀ n, |d2F E (x.seq n) (v.seq n) (v.seq n)| ≤ ‖d2F E x₀‖ := fun n => by
    obtain ⟨T, hTx, -⟩ := hLT x₀ (x.seq n) hx₀ (hx n)
    rw [← hTx]
    have h2 := d2F_iso hF T hx₀0 (T.symm (v.seq n)) (T.symm (v.seq n))
    simp only [T.apply_symm_apply] at h2
    rw [h2, ← Real.norm_eq_abs]
    have hv1 : ‖v.seq n‖ ≤ 1 := (hv_le n).trans (by norm_num)
    calc ‖d2F E x₀ (T.symm (v.seq n)) (T.symm (v.seq n))‖
        ≤ ‖d2F E x₀ (T.symm (v.seq n))‖ * ‖T.symm (v.seq n)‖ := (d2F E x₀ _).le_opNorm _
      _ ≤ ‖d2F E x₀‖ * ‖T.symm (v.seq n)‖ * ‖T.symm (v.seq n)‖ :=
          mul_le_mul_of_nonneg_right ((d2F E x₀).le_opNorm _) (norm_nonneg _)
      _ = ‖d2F E x₀‖ * ‖v.seq n‖ * ‖v.seq n‖ := by simp only [T.symm.norm_map]
      _ ≤ ‖d2F E x₀‖ * 1 * 1 := by gcongr
      _ = ‖d2F E x₀‖ := by ring
  have hbdd3 : ∀ n, |d3F E (x.seq n) (v.seq n) (v.seq n) (v.seq n)| ≤ ‖d3F E x₀‖ := fun n => by
    obtain ⟨T, hTx, -⟩ := hLT x₀ (x.seq n) hx₀ (hx n)
    rw [← hTx]
    have h3 := d3F_iso hF T hx₀0 (T.symm (v.seq n)) (T.symm (v.seq n)) (T.symm (v.seq n))
    simp only [T.apply_symm_apply] at h3
    rw [h3, ← Real.norm_eq_abs]
    have hv1 : ‖v.seq n‖ ≤ 1 := (hv_le n).trans (by norm_num)
    calc ‖d3F E x₀ (T.symm (v.seq n)) (T.symm (v.seq n)) (T.symm (v.seq n))‖
        ≤ ‖d3F E x₀ (T.symm (v.seq n)) (T.symm (v.seq n))‖ * ‖T.symm (v.seq n)‖ :=
          (d3F E x₀ _ _).le_opNorm _
      _ ≤ ‖d3F E x₀ (T.symm (v.seq n))‖ * ‖T.symm (v.seq n)‖ * ‖T.symm (v.seq n)‖ :=
          mul_le_mul_of_nonneg_right ((d3F E x₀ _).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖d3F E x₀‖ * ‖T.symm (v.seq n)‖ * ‖T.symm (v.seq n)‖ * ‖T.symm (v.seq n)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((d3F E x₀).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖d3F E x₀‖ * ‖v.seq n‖ * ‖v.seq n‖ * ‖v.seq n‖ := by simp only [T.symm.norm_map]
      _ ≤ ‖d3F E x₀‖ * 1 * 1 * 1 := by gcongr
      _ = ‖d3F E x₀‖ := by ring
  -- Extract ultralimits `L₁, L₂, L₃`.
  have ex_lim : ∀ (f : ℕ → ℝ) (B : ℝ), (∀ n, |f n| ≤ B) →
      ∃ L : ℝ, Tendsto f (𝒰 : Filter ℕ) (𝓝 L) := fun f B hB => by
    obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (𝒰.map f) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall fun n => abs_le.1 (hB n))
    exact ⟨L, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hL⟩
  obtain ⟨L₁, hL₁⟩ := ex_lim _ _ hbdd1
  obtain ⟨L₂, hL₂⟩ := ex_lim _ _ hbdd2
  obtain ⟨L₃, hL₃⟩ := ex_lim _ _ hbdd3
  -- Compare Taylor expansions at `mk x` along `mk v`.
  set EU := BanachUltrapower E 𝒰
  set xU : EU := BanachUltrapower.mk x
  set vU : EU := BanachUltrapower.mk v
  have hC1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |halfSq EU (xU + t • vU) - halfSq EU xU - t * L₁ - (t ^ 2 / 2) * L₂ - (t ^ 3 / 6) * L₃| ≤
        4 * ‖d4F E x₀‖ * |t| ^ 4 := by
    intro t ht
    have hnorm_t : Tendsto (fun n => halfSq E (x.seq n + t • v.seq n)) (𝒰 : Filter ℕ)
        (𝓝 (halfSq EU (xU + t • vU))) := by
      have hn := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x + t • v)
      rw [BanachUltrapower.mk_add, BanachUltrapower.mk_smul] at hn
      exact (hn.pow 2).const_mul (1 / 2 : ℝ)
    have hnorm_0 : Tendsto (fun n => halfSq E (x.seq n)) (𝒰 : Filter ℕ) (𝓝 (halfSq EU xU)) :=
      ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x).pow 2).const_mul (1 / 2 : ℝ)
    have hlim := ((((hnorm_t.sub hnorm_0).sub (hL₁.const_mul t)).sub
      (hL₂.const_mul (t ^ 2 / 2))).sub (hL₃.const_mul (t ^ 3 / 6))).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hrem := taylor_remainder_halfSq hLT hF hx₀ (hx n) (hv_le n) ht
    have hv1 : ‖v.seq n‖ ≤ 1 := (hv_le n).trans (by norm_num)
    have hv4 : ‖v.seq n‖ ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) hv1 4).trans (by norm_num)
    calc _ ≤ 4 * ‖d4F E x₀‖ * ‖v.seq n‖ ^ 4 * |t| ^ 4 := hrem
      _ ≤ 4 * ‖d4F E x₀‖ * 1 * |t| ^ 4 := by gcongr
      _ = 4 * ‖d4F E x₀‖ * |t| ^ 4 := by ring
  have hC2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |halfSq EU (xU + t • vU) - halfSq EU xU - t * d1F EU xU vU -
        (t ^ 2 / 2) * d2F EU xU vU vU - (t ^ 3 / 6) * d3F EU xU vU vU vU| ≤
        4 * ‖d4F EU xU‖ * |t| ^ 4 := by
    intro t ht
    have hrem := taylor_remainder_halfSq hLTU hFU hxU hxU hvU ht
    have hv1 : ‖vU‖ ≤ 1 := hvU.trans (by norm_num)
    have hv4 : ‖vU‖ ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) hv1 4).trans (by norm_num)
    calc _ ≤ 4 * ‖d4F EU xU‖ * ‖vU‖ ^ 4 * |t| ^ 4 := hrem
      _ ≤ 4 * ‖d4F EU xU‖ * 1 * |t| ^ 4 := by gcongr
      _ = 4 * ‖d4F EU xU‖ * |t| ^ 4 := by ring
  have hdiff : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(d1F EU xU vU - L₁) * t + ((d2F EU xU vU vU - L₂) / 2) * t ^ 2 +
        ((d3F EU xU vU vU vU - L₃) / 6) * t ^ 3| ≤
        (4 * ‖d4F E x₀‖ + 4 * ‖d4F EU xU‖) * |t| ^ 4 := by
    intro t ht
    have h1 := hC1 t ht
    have h2 := hC2 t ht
    have heq : (d1F EU xU vU - L₁) * t + ((d2F EU xU vU vU - L₂) / 2) * t ^ 2 +
        ((d3F EU xU vU vU vU - L₃) / 6) * t ^ 3 =
        (halfSq EU (xU + t • vU) - halfSq EU xU - t * L₁ - (t ^ 2 / 2) * L₂ - (t ^ 3 / 6) * L₃) -
        (halfSq EU (xU + t • vU) - halfSq EU xU - t * d1F EU xU vU -
          (t ^ 2 / 2) * d2F EU xU vU vU - (t ^ 3 / 6) * d3F EU xU vU vU vU) := by ring
    rw [heq]
    calc _ ≤ |halfSq EU (xU + t • vU) - halfSq EU xU - t * L₁ - (t ^ 2 / 2) * L₂ - (t ^ 3 / 6) * L₃| +
          |halfSq EU (xU + t • vU) - halfSq EU xU - t * d1F EU xU vU -
            (t ^ 2 / 2) * d2F EU xU vU vU - (t ^ 3 / 6) * d3F EU xU vU vU vU| := abs_sub _ _
      _ ≤ 4 * ‖d4F E x₀‖ * |t| ^ 4 + 4 * ‖d4F EU xU‖ * |t| ^ 4 := add_le_add h1 h2
      _ = (4 * ‖d4F E x₀‖ + 4 * ‖d4F EU xU‖) * |t| ^ 4 := by ring
  obtain ⟨e1, e2, e3⟩ := cubic_zero_of_quartic_bound (by positivity) hdiff
  have hL1_eq : L₁ = d1F EU xU vU := (sub_eq_zero.1 e1).symm
  have hL2_eq : L₂ = d2F EU xU vU vU := (sub_eq_zero.1 e2).symm
  have hL3_eq : L₃ = d3F EU xU vU vU vU := (sub_eq_zero.1 e3).symm
  -- Undo the `α` rescaling (`v = α • u`, `α > 0`).
  have hvU_eq : vU = α • BanachUltrapower.mk u := BanachUltrapower.mk_smul α u
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hL₁.const_mul α⁻¹
    rw [hL1_eq, hvU_eq, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hα.ne'] at h1
    refine h1.congr fun n => ?_
    change α⁻¹ * d1F E (x.seq n) (α • u.seq n) = d1F E (x.seq n) (u.seq n)
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ hα.ne']
  · have h2 := hL₂.const_mul (α⁻¹ ^ 2)
    rw [hL2_eq, hvU_eq, map_smul, map_smul, smul_apply, smul_eq_mul,
      smul_eq_mul] at h2
    have h2' : α⁻¹ ^ 2 * (α * (α * d2F EU xU (BanachUltrapower.mk u) (BanachUltrapower.mk u))) =
        d2F EU xU (BanachUltrapower.mk u) (BanachUltrapower.mk u) := by
      field_simp [hα.ne']
    rw [h2'] at h2
    refine h2.congr fun n => ?_
    change α⁻¹ ^ 2 * d2F E (x.seq n) (α • u.seq n) (α • u.seq n) =
      d2F E (x.seq n) (u.seq n) (u.seq n)
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hα.ne']
  · have h3 := hL₃.const_mul (α⁻¹ ^ 3)
    rw [hL3_eq, hvU_eq, map_smul, map_smul, map_smul, smul_apply,
      smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
    have h3' : α⁻¹ ^ 3 * (α * (α * (α * d3F EU xU (BanachUltrapower.mk u)
        (BanachUltrapower.mk u) (BanachUltrapower.mk u)))) =
        d3F EU xU (BanachUltrapower.mk u) (BanachUltrapower.mk u) (BanachUltrapower.mk u) := by
      field_simp [hα.ne']
    rw [h3'] at h3
    refine h3.congr fun n => ?_
    change α⁻¹ ^ 3 * d3F E (x.seq n) (α • u.seq n) (α • u.seq n) (α • u.seq n) =
      d3F E (x.seq n) (u.seq n) (u.seq n) (u.seq n)
    rw [map_smul, map_smul, map_smul, smul_apply,
      smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hα.ne']

/-- Full bilinear ultrapower jet identity `D²F_{E^𝒰}(mk x)[mk a, mk b] = lim_𝒰 D²F_E(x_n)[a_n, b_n]`
(by polarization). -/
theorem tendsto_d2F_ultrapower [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hLTAnalytic : LTNormAnalytic.{u})
    (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) (hx : ∀ n, ‖x.seq n‖ = 1) (a b : BoundedSeq E) :
    Tendsto (fun n => d2F E (x.seq n) (a.seq n) (b.seq n)) (𝒰 : Filter ℕ)
      (𝓝 (d2F (BanachUltrapower E 𝒰) (BanachUltrapower.mk x)
        (BanachUltrapower.mk a) (BanachUltrapower.mk b))) := by
  have hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hLTU : IsLipschitzTransitive (BanachUltrapower E 𝒰) Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have hFU : ContDiffOn ℝ ⊤ (halfSq (BanachUltrapower E 𝒰)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛ hLTU hLTAnalytic
  have hxU : ‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ = 1 :=
    tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x)
      (tendsto_const_nhds.congr fun n => (hx n).symm)
  have hxU0 : (BanachUltrapower.mk x : BanachUltrapower E 𝒰) ≠ 0 := by
    intro h; rw [h, norm_zero] at hxU; norm_num at hxU
  have h1 := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx (a + b)).2.1
  have h2 := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx a).2.1
  have h3 := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx b).2.1
  have hcomb := ((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)
  have hpol : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (hFF : ContDiffOn ℝ ⊤ (halfSq F) {y : F | y ≠ 0}) {y : F} (hy : y ≠ 0) (p q : F),
      (1 / 2 : ℝ) * (d2F F y (p + q) (p + q) - d2F F y p p - d2F F y q q) = d2F F y p q := by
    intro F _ _ hFF y hy p q
    simp only [map_add, add_apply]
    rw [d2F_symm hFF hy q p]
    ring
  rw [BanachUltrapower.mk_add, hpol hFU hxU0] at hcomb
  refine hcomb.congr fun n => ?_
  have hxn0 : x.seq n ≠ 0 := by intro h; have := hx n; simp [h] at this
  exact hpol hF hxn0 (a.seq n) (b.seq n)

/-- Full trilinear ultrapower jet identity `D³F_{E^𝒰}(mk x)[mk a, mk b, mk c] = lim_𝒰 D³F_E(x_n)[a_n, b_n, c_n]`
(by polarization). -/
theorem tendsto_d3F_ultrapower [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hLTAnalytic : LTNormAnalytic.{u})
    (𝒰 : Ultrafilter ℕ) (x : BoundedSeq E) (hx : ∀ n, ‖x.seq n‖ = 1) (a b c : BoundedSeq E) :
    Tendsto (fun n => d3F E (x.seq n) (a.seq n) (b.seq n) (c.seq n)) (𝒰 : Filter ℕ)
      (𝓝 (d3F (BanachUltrapower E 𝒰) (BanachUltrapower.mk x)
        (BanachUltrapower.mk a) (BanachUltrapower.mk b) (BanachUltrapower.mk c))) := by
  have hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hLTU : IsLipschitzTransitive (BanachUltrapower E 𝒰) Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have hFU : ContDiffOn ℝ ⊤ (halfSq (BanachUltrapower E 𝒰)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛ hLTU hLTAnalytic
  have hxU : ‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ = 1 :=
    tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x)
      (tendsto_const_nhds.congr fun n => (hx n).symm)
  have hxU0 : (BanachUltrapower.mk x : BanachUltrapower E 𝒰) ≠ 0 := by
    intro h; rw [h, norm_zero] at hxU; norm_num at hxU
  have h_abc := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx (a + b + c)).2.2
  have h_ab := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx (a + b)).2.2
  have h_ac := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx (a + c)).2.2
  have h_bc := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx (b + c)).2.2
  have h_a := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx a).2.2
  have h_b := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx b).2.2
  have h_c := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 x hx c).2.2
  have hcomb := ((((((h_abc.sub h_ab).sub h_ac).sub h_bc).add h_a).add h_b).add h_c).const_mul (1 / 6 : ℝ)
  have hpol : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (hFF : ContDiffOn ℝ ⊤ (halfSq F) {y : F | y ≠ 0}) {y : F} (hy : y ≠ 0) (p q r : F),
      (1 / 6 : ℝ) * (d3F F y (p + q + r) (p + q + r) (p + q + r) -
        d3F F y (p + q) (p + q) (p + q) - d3F F y (p + r) (p + r) (p + r) -
        d3F F y (q + r) (q + r) (q + r) + d3F F y p p p + d3F F y q q q + d3F F y r r r) =
      d3F F y p q r := by
    intro F _ _ hFF y hy p q r
    simp only [map_add, add_apply]
    have s12 := d3F_symm12 hFF hy
    have s23 := d3F_symm23 hFF hy
    -- Reduce every permutation of `(p, q, r)` and every `(u, u, v)` triple to canonical order.
    have h_pqr : d3F F y p r q = d3F F y p q r := s23 p r q
    have h_qpr : d3F F y q p r = d3F F y p q r := s12 q p r
    have h_qrp : d3F F y q r p = d3F F y p q r := (s23 q r p).trans h_qpr
    have h_rpq : d3F F y r p q = d3F F y p q r := (s12 r p q).trans h_pqr
    have h_rqp : d3F F y r q p = d3F F y p q r := (s23 r q p).trans h_rpq
    rw [h_pqr, h_qpr, h_qrp, h_rpq, h_rqp]
    ring
  rw [BanachUltrapower.mk_add, BanachUltrapower.mk_add, BanachUltrapower.mk_add,
    BanachUltrapower.mk_add, hpol hFU hxU0] at hcomb
  refine hcomb.congr fun n => ?_
  have hxn0 : x.seq n ≠ 0 := by intro h; have := hx n; simp [h] at this
  exact hpol hF hxn0 (a.seq n) (b.seq n) (c.seq n)

end UltraJets

end MicrotransitiveBanachSpacesAreHilbert.Problem15
