/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.MilmanPettis
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.Zorn
public import Mathlib.Tactic

/-!
# Pure-Kernel Proofs of `UMSTImpliesUniformlySmooth` (`C1b`) and `UMSTImpliesUniformlyConvex` (`C1a`)

Discharges both halves of `arXiv:1906.09279v1` Cor. 2.13 in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, standard 3 axioms only):

1. **Bishop–Phelps–Bollobás theorem for functionals (`bpb_functional`)**:
   Self-contained Ekeland iteration on the closed unit ball plus open-cone geometric Hahn–Banach
   separation (`geometric_hahn_banach_open`).
2. **`C1b` (`umstImpliesUniformlySmooth_pure`)**:
   Uniform micro-semitransitivity upgrades Bishop–Phelps–Bollobás to pointwise norm-attaining
   approximation (`arXiv:1906.09279v1` Prop. 2.12), which immediately implies uniform smoothness
   (`arXiv:1906.09279v1` Prop. 2.11(a)).
3. **`C1a` (`umstImpliesUniformlyConvex_pure`)**:
   - Uniform micro-semitransitivity passes to the Banach ultrapower `Z = Y^𝒰` (`hasUMST_ultrapower`).
   - By `C1b`, `Z` is uniformly smooth, so `Z*` is uniformly convex
     (`uniformConvexSpace_dual_of_isUniformlySmooth`), hence `Z*` is reflexive by Milman–Pettis
     (`MilmanPettis.inclusionInDoubleDual_surjective`), hence `Z` is reflexive
     (`reflexive_of_dual_reflexive`).
   - A self-contained Krein–Milman argument using ultrafilter weak limits and `zorn_superset`
     produces a unit extreme point `e` of `B_Z` (`exists_unit_extreme_of_reflexive`).
   - Local propagation under UMST and explicit Lipschitz step-propagation along normalized chords
     show that every unit vector of `Z` is an extreme point of `B_Z`, i.e. `Z` is strictly convex,
     which forces `UniformConvexSpace Y`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology Metric

universe u

/-! ## Local Alias for Uniform Micro-Semitransitivity -/

private def HasUMST (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
    ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
      ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε

/-! ## Section 1: Bishop–Phelps–Bollobás Theorem for Functionals -/

section BishopPhelpsBollobas

private theorem bpb_functional
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : StrongDual ℝ Y) (x₀ : Y),
      ‖f‖ = 1 → ‖x₀‖ = 1 → 1 - δ < f x₀ →
      ∃ (g : StrongDual ℝ Y) (x : Y),
        ‖g‖ = 1 ∧ ‖x‖ = 1 ∧ g x = 1 ∧ ‖x - x₀‖ < ε ∧ ‖g - f‖ < ε := by
  let t : ℝ := min (ε / 4) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_eps4 : t ≤ ε / 4 := min_le_left _ _
  let δ : ℝ := t ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 16 := by
    have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) ht_le_half
    change t ^ 2 / 4 ≤ 1 / 16
    linarith
  refine ⟨δ, hδ_pos, fun f x₀ hf hx₀ hfx₀ => ?_⟩
  let B : Set Y := closedBall (0 : Y) 1
  have hB_mem_iff : ∀ y : Y, y ∈ B ↔ ‖y‖ ≤ 1 := fun y => mem_closedBall_zero_iff
  have hfy_le : ∀ y ∈ B, f y ≤ 1 := fun y hy => by
    have h1 : f y ≤ ‖f y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 : ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    rw [hf, one_mul] at h2
    exact h1.trans (h2.trans ((hB_mem_iff y).mp hy))
  -- Ekeland iteration on the closed unit ball `B`
  let S : Y → Set Y := fun z => {y : Y | y ∈ B ∧ t * ‖y - z‖ ≤ f y - f z}
  have hS_self : ∀ z ∈ B, z ∈ S z := fun z hz => by
    refine ⟨hz, ?_⟩
    simp
  have hbdd : ∀ z : Y, BddAbove (f '' S z) := fun z =>
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hfy_le y hy.1⟩
  let M : Y → ℝ := fun z => sSup (f '' S z)
  have hle_M : ∀ z y : Y, y ∈ S z → f y ≤ M z := fun z y hy =>
    le_csSup (hbdd z) ⟨y, hy, rfl⟩
  have hstep_ex : ∀ z : {y : Y // y ∈ B},
      ∃ w : {y : Y // y ∈ B}, w.1 ∈ S z.1 ∧ (f z.1 + M z.1) / 2 ≤ f w.1 := by
    intro z
    have hzS : z.1 ∈ S z.1 := hS_self z.1 z.2
    have hfz_le : f z.1 ≤ M z.1 := hle_M z.1 z.1 hzS
    by_cases hlt : f z.1 < M z.1
    · have hmid : (f z.1 + M z.1) / 2 < M z.1 := by linarith
      have hne : (f '' S z.1).Nonempty := ⟨f z.1, z.1, hzS, rfl⟩
      obtain ⟨_, ⟨y, hyS, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne hmid
      exact ⟨⟨y, hyS.1⟩, hyS, hy_gt.le⟩
    · have heq : M z.1 = f z.1 := le_antisymm (not_lt.mp hlt) hfz_le
      exact ⟨z, hzS, by linarith⟩
  let step : {y : Y // y ∈ B} → {y : Y // y ∈ B} := fun z => Classical.choose (hstep_ex z)
  have hstep_spec : ∀ z : {y : Y // y ∈ B},
      (step z).1 ∈ S z.1 ∧ (f z.1 + M z.1) / 2 ≤ f (step z).1 :=
    fun z => Classical.choose_spec (hstep_ex z)
  let uSub : ℕ → {y : Y // y ∈ B} :=
    Nat.rec ⟨x₀, (hB_mem_iff x₀).mpr hx₀.le⟩ (fun _ prev => step prev)
  let u : ℕ → Y := fun n => (uSub n).1
  have hu_mem : ∀ n, u n ∈ B := fun n => (uSub n).2
  have hu0 : u 0 = x₀ := rfl
  have hu_step : ∀ n, t * ‖u (n + 1) - u n‖ ≤ f (u (n + 1)) - f (u n) :=
    fun n => (hstep_spec (uSub n)).1.2
  have hu_M : ∀ n, (f (u n) + M (u n)) / 2 ≤ f (u (n + 1)) :=
    fun n => (hstep_spec (uSub n)).2
  have hu_dist : ∀ m k, m ≤ k → t * ‖u k - u m‖ ≤ f (u k) - f (u m) := by
    intro m k hmk
    induction k with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
      subst hm0; simp
    | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp
      · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
        have htri : ‖u (k + 1) - u m‖ ≤ ‖u (k + 1) - u k‖ + ‖u k - u m‖ := by
          have := norm_add_le (u (k + 1) - u k) (u k - u m)
          simpa only [sub_add_sub_cancel] using this
        have h1 := hu_step k
        have h2 := ih hle
        nlinarith [ht_pos]
  have hfu_mono : Monotone (fun n => f (u n)) := monotone_nat_of_le_succ fun n => by
    have h1 := hu_step n
    have h2 : 0 ≤ t * ‖u (n + 1) - u n‖ := mul_nonneg ht_pos.le (norm_nonneg _)
    linarith
  have hfu_bdd : BddAbove (Set.range (fun n => f (u n))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hfy_le (u n) (hu_mem n)⟩
  have hfu_lim : Tendsto (fun n => f (u n)) atTop (nhds (⨆ n, f (u n))) :=
    tendsto_atTop_ciSup hfu_mono hfu_bdd
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hfu_lim.cauchySeq (t * η) (mul_pos ht_pos hη)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have hpair : ∀ a b, N ≤ a → N ≤ b → a ≤ b → ‖u b - u a‖ < η := by
      intro a b ha hb hab
      have h1 := hu_dist a b hab
      have h2 := hN b hb a ha
      rw [Real.dist_eq] at h2
      have h3 : f (u b) - f (u a) ≤ |f (u b) - f (u a)| := le_abs_self _
      have h4 : t * ‖u b - u a‖ < t * η := by linarith
      exact lt_of_mul_lt_mul_left h4 ht_pos.le
    rcases le_total m k with hmk | hkm
    · rw [norm_sub_rev]; exact hpair m k hm hk hmk
    · exact hpair k m hk hm hkm
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hx_mem : x ∈ B := isClosed_closedBall.mem_of_tendsto hx_lim (Eventually.of_forall hu_mem)
  have hfx_lim : Tendsto (fun n => f (u n)) atTop (nhds (f x)) :=
    (f.continuous.tendsto x).comp hx_lim
  have hx_step : ∀ m, t * ‖x - u m‖ ≤ f x - f (u m) := fun m => by
    have hL : Tendsto (fun k => t * ‖u k - u m‖) atTop (nhds (t * ‖x - u m‖)) :=
      ((hx_lim.sub_const (u m)).norm).const_mul t
    have hR : Tendsto (fun k => f (u k) - f (u m)) atTop (nhds (f x - f (u m))) :=
      hfx_lim.sub_const (f (u m))
    exact le_of_tendsto_of_tendsto hL hR (eventually_atTop.mpr ⟨m, fun k hk => hu_dist m k hk⟩)
  have hx_close : ‖x - x₀‖ < ε := by
    have h0 := hx_step 0
    rw [hu0] at h0
    have hfx_le1 : f x ≤ 1 := hfy_le x hx_mem
    have hmul : t * ‖x - x₀‖ < t * (t / 4) := by
      have : f x - f x₀ < δ := by linarith
      have hδ_eq : δ = t * (t / 4) := by simp only [δ]; ring
      linarith
    have hlt : ‖x - x₀‖ < t / 4 := lt_of_mul_lt_mul_left hmul ht_pos.le
    linarith
  have hfx_gt : 1 - δ < f x := by
    have h0 := hx_step 0
    rw [hu0] at h0
    have hnn : 0 ≤ t * ‖x - x₀‖ := mul_nonneg ht_pos.le (norm_nonneg _)
    linarith
  have hx_max : ∀ y ∈ B, f y - f x ≤ t * ‖y - x‖ := by
    intro y hyB
    by_contra hlt
    push Not at hlt
    have hy_in_S : ∀ n, y ∈ S (u n) := fun n => by
      refine ⟨hyB, ?_⟩
      have htri : ‖y - u n‖ ≤ ‖y - x‖ + ‖x - u n‖ := by
        have := norm_add_le (y - x) (x - u n)
        simpa only [sub_add_sub_cancel] using this
      have h1 := hx_step n
      nlinarith [ht_pos]
    have hfy_le_seq : ∀ n, f y ≤ 2 * f (u (n + 1)) - f (u n) := fun n => by
      have h1 : f y ≤ M (u n) := hle_M (u n) y (hy_in_S n)
      have h2 := hu_M n
      linarith
    have hlim_rhs : Tendsto (fun n => 2 * f (u (n + 1)) - f (u n)) atTop (nhds (2 * f x - f x)) :=
      ((hfx_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub hfx_lim
    have hfy_le_fx : f y ≤ f x := by
      have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
        (Eventually.of_forall hfy_le_seq)
      linarith
    have hnn : 0 ≤ t * ‖y - x‖ := mul_nonneg ht_pos.le (norm_nonneg _)
    linarith
  have hx_norm : ‖x‖ = 1 := by
    have hx_le : ‖x‖ ≤ 1 := (hB_mem_iff x).mp hx_mem
    have hx_pos : 0 < ‖x‖ := by
      by_contra h0
      have hxeq : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg x))
      rw [hxeq, map_zero] at hfx_gt
      linarith
    by_contra hne
    have hx_lt : ‖x‖ < 1 := lt_of_le_of_ne hx_le hne
    let y : Y := ‖x‖⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hyB : y ∈ B := (hB_mem_iff y).mpr hy_norm.le
    have hy_sub : y - x = (‖x‖⁻¹ - 1) • x := by
      simp only [y, sub_smul, one_smul]
    have hinv_ge : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx_pos).mpr hx_le
    have hy_dist : ‖y - x‖ = 1 - ‖x‖ := by
      rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hinv_ge),
        sub_mul, inv_mul_cancel₀ hx_pos.ne', one_mul]
    have hfy_sub : f y - f x = (‖x‖⁻¹ - 1) * f x := by
      rw [← map_sub, hy_sub, map_smul, smul_eq_mul]
    have hmax := hx_max y hyB
    rw [hfy_sub, hy_dist] at hmax
    have hmul : (1 - ‖x‖) * f x ≤ t * (1 - ‖x‖) * ‖x‖ := by
      have h1 : ‖x‖ * ((‖x‖⁻¹ - 1) * f x) ≤ ‖x‖ * (t * (1 - ‖x‖)) :=
        mul_le_mul_of_nonneg_left hmax hx_pos.le
      have hlhs : ‖x‖ * ((‖x‖⁻¹ - 1) * f x) = (1 - ‖x‖) * f x := by
        field_simp [hx_pos.ne']
      linarith
    have hfx_le_tx : f x ≤ t * ‖x‖ := by
      have hpos1 : 0 < 1 - ‖x‖ := by linarith
      nlinarith
    nlinarith [ht_le_half, hδ_le]
  -- Open-cone separation via `geometric_hahn_banach_open`
  let U : Set Y := {w : Y | t * ‖w - x‖ < f (w - x)}
  have hU_open : IsOpen U :=
    isOpen_lt
      (continuous_const.mul ((continuous_id.sub continuous_const).norm))
      (f.continuous.comp (continuous_id.sub continuous_const))
  have hU_convex : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change t * ‖(a • w₁ + b • w₂) - x‖ < f ((a • w₁ + b • w₂) - x)
    have hsplit : (a • w₁ + b • w₂) - x = a • (w₁ - x) + b • (w₂ - x) := by
      have hx_eq : x = (a + b) • x := by rw [hab, one_smul]
      rw [smul_sub, smul_sub]
      calc (a • w₁ + b • w₂) - x = (a • w₁ + b • w₂) - (a + b) • x := by rw [← hx_eq]
        _ = (a • w₁ + b • w₂) - (a • x + b • x) := by rw [add_smul]
        _ = (a • w₁ - a • x) + (b • w₂ - b • x) := by abel
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have htri : ‖a • (w₁ - x) + b • (w₂ - x)‖ ≤ a * ‖w₁ - x‖ + b * ‖w₂ - x‖ := by
      calc ‖a • (w₁ - x) + b • (w₂ - x)‖
          ≤ ‖a • (w₁ - x)‖ + ‖b • (w₂ - x)‖ := norm_add_le _ _
        _ = a * ‖w₁ - x‖ + b * ‖w₂ - x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : t * ‖w₁ - x‖ < f (w₁ - x) := hw₁
    have h2 : t * ‖w₂ - x‖ < f (w₂ - x) := hw₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      nlinarith [ht_pos]
    · have hlt1 : a * (t * ‖w₁ - x‖) < a * f (w₁ - x) := mul_lt_mul_of_pos_left h1 ha_pos
      have hle2 : b * (t * ‖w₂ - x‖) ≤ b * f (w₂ - x) := mul_le_mul_of_nonneg_left h2.le hb
      nlinarith [ht_pos]
  have hUB_disj : Disjoint U B := Set.disjoint_left.mpr fun y hyU hyB => by
    have h1 : t * ‖y - x‖ < f y - f x := by
      have : t * ‖y - x‖ < f (y - x) := hyU
      rwa [map_sub] at this
    linarith [hx_max y hyB]
  obtain ⟨f₀, u₀, hf₀_U, hf₀_B⟩ :=
    geometric_hahn_banach_open hU_convex hU_open (convex_closedBall (0 : Y) 1) hUB_disj
  let g₀ : StrongDual ℝ Y := -f₀
  let c : ℝ := -u₀
  have hg₀_U : ∀ w ∈ U, c < g₀ w := fun w hw => by
    simp only [g₀, c, neg_apply]
    linarith [hf₀_U w hw]
  have hg₀_B : ∀ y ∈ B, g₀ y ≤ c := fun y hy => by
    simp only [g₀, c, neg_apply]
    linarith [hf₀_B y hy]
  -- Pick `z₀ ∈ B` with `t < f z₀`, so `x + s • z₀ ∈ U` for all `s > 0`
  have hz₀_ex : ∃ z₀ : Y, ‖z₀‖ ≤ 1 ∧ t < f z₀ := by
    have ht_lt : t < ‖f‖ := by rw [hf]; linarith
    obtain ⟨z, hz, hfz⟩ := f.exists_lt_apply_of_lt_opNorm ht_lt
    rcases le_or_gt 0 (f z) with h0 | h0
    · exact ⟨z, hz.le, by rwa [Real.norm_eq_abs, abs_of_nonneg h0] at hfz⟩
    · refine ⟨-z, by rw [norm_neg]; exact hz.le, ?_⟩
      rwa [Real.norm_eq_abs, abs_of_neg h0, ← map_neg] at hfz
  obtain ⟨z₀, hz₀_norm, hfz₀⟩ := hz₀_ex
  have hray : ∀ s : ℝ, 0 < s → x + s • z₀ ∈ U := fun s hs => by
    change t * ‖(x + s • z₀) - x‖ < f ((x + s • z₀) - x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, map_smul, smul_eq_mul]
    have h1 : t * ‖z₀‖ ≤ t := mul_le_of_le_one_right ht_pos.le hz₀_norm
    nlinarith
  have hg₀_x : g₀ x = c := by
    apply le_antisymm (hg₀_B x hx_mem)
    have hseq : ∀ n : ℕ, c ≤ g₀ x + (1 / ((n : ℝ) + 1)) * g₀ z₀ := fun n => by
      have hs : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h := hg₀_U (x + (1 / ((n : ℝ) + 1)) • z₀) (hray _ hs)
      rw [map_add, map_smul, smul_eq_mul] at h
      exact h.le
    have hlim : Tendsto (fun n : ℕ => g₀ x + (1 / ((n : ℝ) + 1)) * g₀ z₀) atTop (nhds (g₀ x)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (g₀ z₀))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hseq)
  have hc_pos : 0 < c := by
    have h1 := hg₀_U (x + (1 : ℝ) • z₀) (hray 1 one_pos)
    rw [one_smul, map_add, hg₀_x] at h1
    have h2 : g₀ z₀ ≤ c := hg₀_B z₀ ((hB_mem_iff z₀).mpr hz₀_norm)
    linarith
  let g : StrongDual ℝ Y := c⁻¹ • g₀
  have hgx : g x = 1 := by
    simp only [g, smul_apply, smul_eq_mul, hg₀_x, inv_mul_cancel₀ hc_pos.ne']
  have hg_le : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun y hy => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 : g₀ y ≤ c := hg₀_B y ((hB_mem_iff y).mpr hy.le)
    have h2 : g₀ (-y) ≤ c := hg₀_B (-y) ((hB_mem_iff (-y)).mpr (by rw [norm_neg]; exact hy.le))
    rw [map_neg] at h2
    have hinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    simp only [g, smul_apply, smul_eq_mul]
    constructor
    · have : -(c⁻¹ * c) ≤ c⁻¹ * g₀ y := by nlinarith
      rwa [inv_mul_cancel₀ hc_pos.ne'] at this
    · have : c⁻¹ * g₀ y ≤ c⁻¹ * c := by nlinarith
      rwa [inv_mul_cancel₀ hc_pos.ne'] at this
  have hg_norm : ‖g‖ = 1 := by
    apply le_antisymm hg_le
    have h1 : ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
    rw [hgx, hx_norm, mul_one, Real.norm_eq_abs, abs_one] at h1
    exact h1
  -- Control `|f z| ≤ t * ‖z‖` on `ker g`, hence `‖g - f‖ < ε`
  have hker : ∀ z : Y, g z = 0 → |f z| ≤ t * ‖z‖ := by
    have hpos_imp : ∀ w : Y, t * ‖w‖ < f w → 0 < g w := fun w hw => by
      have hwU : x + w ∈ U := by
        change t * ‖(x + w) - x‖ < f ((x + w) - x)
        rwa [add_sub_cancel_left]
      have h1 := hg₀_U (x + w) hwU
      rw [map_add, hg₀_x] at h1
      simp only [g, smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hc_pos) (by linarith)
    intro z hz
    rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      have hneg : t * ‖-z‖ < f (-z) := by rw [norm_neg, map_neg]; linarith
      have hgn := hpos_imp (-z) hneg
      rw [map_neg, hz, neg_zero] at hgn
      exact lt_irrefl 0 hgn
    · by_contra hlt
      push Not at hlt
      have hgp := hpos_imp z hlt
      rw [hz] at hgp
      exact lt_irrefl 0 hgp
  have hgf_le : ‖g - f‖ ≤ 2 * t + δ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun v hv => ?_
    rw [Real.norm_eq_abs, sub_apply]
    let w : Y := v - (g v) • x
    have hgw : g w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, hgx, mul_one, sub_self]
    have hgv_abs : |g v| ≤ 1 := by
      have h1 : ‖g v‖ ≤ ‖g‖ * ‖v‖ := g.le_opNorm v
      rwa [hg_norm, hv, mul_one, Real.norm_eq_abs] at h1
    have hw_norm : ‖w‖ ≤ 2 := by
      calc ‖v - (g v) • x‖ ≤ ‖v‖ + ‖(g v) • x‖ := norm_sub_le _ _
        _ = 1 + |g v| * 1 := by rw [hv, norm_smul, Real.norm_eq_abs, hx_norm]
        _ ≤ 2 := by linarith
    have hdiff_eq : g v - f v = -(f w) + g v * (1 - f x) := by
      have hv_eq : v = w + (g v) • x := by simp only [w, sub_add_cancel]
      have hfv : f v = f w + g v * f x := by
        conv_lhs => rw [hv_eq]
        rw [map_add, map_smul, smul_eq_mul]
      linarith
    have hfx_le1 : f x ≤ 1 := hfy_le x hx_mem
    have h1 : |f w| ≤ 2 * t := (hker w hgw).trans (by nlinarith [ht_pos])
    have h2 : |g v * (1 - f x)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f x)]
      have h3 : 1 - f x < δ := by linarith
      nlinarith [abs_nonneg (g v)]
    rw [hdiff_eq]
    calc |-(f w) + g v * (1 - f x)|
        ≤ |-(f w)| + |g v * (1 - f x)| := abs_add_le _ _
      _ = |f w| + |g v * (1 - f x)| := by rw [abs_neg]
      _ ≤ 2 * t + δ := add_le_add h1 h2
  have hgf_lt : ‖g - f‖ < ε := by
    have hsq : δ ≤ t / 8 := by
      have : t ^ 2 ≤ (1 / 2 : ℝ) * t := by nlinarith [ht_pos, ht_le_half]
      simp only [δ]; linarith
    linarith
  exact ⟨g, x, hg_norm, hx_norm, hgx, hx_close, hgf_lt⟩

end BishopPhelpsBollobas

/-! ## Section 2: Pointwise BPB and Uniform Smoothness (`C1b`) -/

section UniformSmoothness

private theorem pointwise_bpb_of_umst
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hUMST : HasUMST Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (f : StrongDual ℝ Y) (x₀ : Y),
      ‖f‖ = 1 → ‖x₀‖ = 1 → 1 - η < f x₀ →
      ∃ g : StrongDual ℝ Y, ‖g‖ = 1 ∧ g x₀ = 1 ∧ ‖g - f‖ < ε := by
  obtain ⟨β, hβ_pos, hβ⟩ := hUMST
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hhalf_pos : 0 < ε₁ / 2 := half_pos hε₁_pos
  have hhalf_lt2 : ε₁ / 2 < 2 := by linarith
  have hβ_p : 0 < β (ε₁ / 2) := hβ_pos (ε₁ / 2) hhalf_pos hhalf_lt2
  let r : ℝ := min (β (ε₁ / 2)) (ε₁ / 2)
  have hr_pos : 0 < r := lt_min hβ_p hhalf_pos
  obtain ⟨η, hη_pos, hbpb⟩ := bpb_functional (Y := Y) hr_pos
  refine ⟨η, hη_pos, fun f x₀ hf hx₀ hfx₀ => ?_⟩
  obtain ⟨g₁, x₁, hg₁_norm, hx₁_norm, hg₁x₁, hx₁_close, hg₁_close⟩ :=
    hbpb f x₀ hf hx₀ hfx₀
  have hdist : ‖x₀ - x₁‖ < β (ε₁ / 2) := by
    rw [norm_sub_rev]
    exact hx₁_close.trans_le (min_le_left _ _)
  obtain ⟨R, hR_norm, hRx, hR_id⟩ :=
    hβ (ε₁ / 2) hhalf_pos hhalf_lt2 x₀ x₁ hx₀ hx₁_norm hdist
  let g : StrongDual ℝ Y := g₁.comp R
  have hgx₀ : g x₀ = 1 := by
    simp only [g, ContinuousLinearMap.comp_apply, hRx, hg₁x₁]
  have hg_norm : ‖g‖ = 1 := by
    apply le_antisymm
    · calc ‖g₁.comp R‖ ≤ ‖g₁‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le g₁ R
        _ = 1 := by rw [hg₁_norm, hR_norm, mul_one]
    · have h1 : ‖g x₀‖ ≤ ‖g‖ * ‖x₀‖ := g.le_opNorm x₀
      rw [hgx₀, hx₀, mul_one, Real.norm_eq_abs, abs_one] at h1
      exact h1
  have hgf : ‖g - f‖ < ε := by
    have hsplit : g - f = g₁.comp (R - ContinuousLinearMap.id ℝ Y) + (g₁ - f) := by
      ext y; simp [g]
    rw [hsplit]
    have h1 : ‖g₁.comp (R - ContinuousLinearMap.id ℝ Y)‖ < ε₁ / 2 := by
      calc ‖g₁.comp (R - ContinuousLinearMap.id ℝ Y)‖
          ≤ ‖g₁‖ * ‖R - ContinuousLinearMap.id ℝ Y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖R - ContinuousLinearMap.id ℝ Y‖ := by rw [hg₁_norm, one_mul]
        _ < ε₁ / 2 := hR_id
    have h2 : ‖g₁ - f‖ < ε₁ / 2 := hg₁_close.trans_le (min_le_right _ _)
    calc ‖g₁.comp (R - ContinuousLinearMap.id ℝ Y) + (g₁ - f)‖
        ≤ ‖g₁.comp (R - ContinuousLinearMap.id ℝ Y)‖ + ‖g₁ - f‖ := norm_add_le _ _
      _ < ε₁ / 2 + ε₁ / 2 := add_lt_add h1 h2
      _ = ε₁ := add_halves ε₁
      _ ≤ ε := hε₁_le
  exact ⟨g, hg_norm, hgx₀, hgf⟩

private theorem isUniformlySmooth_of_umst
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hUMST : HasUMST Y) : IsUniformlySmooth Y := by
  intro ε hε
  obtain ⟨η, hη_pos, hpbpb⟩ := pointwise_bpb_of_umst hUMST hε
  let δ : ℝ := min (1 / 4) (η / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨δ, hδ_pos, fun t ht_pos ht_lt x y hx hy => ?_⟩
  have ht_q : t < 1 / 4 := ht_lt.trans_le (min_le_left _ _)
  have ht_eta : 4 * t < η := by
    have := ht_lt.trans_le (min_le_right _ _)
    linarith
  have hty_norm : ‖t • y‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hy, mul_one]
  have hplus_ge : 1 - t ≤ ‖x + t • y‖ := by
    have h := norm_sub_le (x + t • y) (t • y)
    rw [add_sub_cancel_right, hx, hty_norm] at h
    linarith
  have hminus_ge : 1 - t ≤ ‖x - t • y‖ := by
    have h := norm_add_le (x - t • y) (t • y)
    rw [sub_add_cancel, hx, hty_norm] at h
    linarith
  have hminus_le : ‖x - t • y‖ ≤ 1 + t := by
    calc ‖x - t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_sub_le _ _
      _ = 1 + t := by rw [hx, hty_norm]
  have hplus_pos : 0 < ‖x + t • y‖ := by linarith
  have hminus_pos : 0 < ‖x - t • y‖ := by linarith
  obtain ⟨f, hf_norm, hfp⟩ := exists_dual_vector ℝ (x + t • y) hplus_pos.ne'
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfp
  let v : Y := ‖x - t • y‖⁻¹ • (x - t • y)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hminus_pos, inv_mul_cancel₀ hminus_pos.ne']
  have hfy_le : f y ≤ 1 := by
    have h1 : f y ≤ ‖f y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 : ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    rw [hf_norm, hy, mul_one] at h2
    exact h1.trans h2
  have hf_minus : 1 - 3 * t ≤ f (x - t • y) := by
    have heq : f (x - t • y) = f (x + t • y) - 2 * t * f y := by
      rw [map_sub, map_add, map_smul, smul_eq_mul]
      ring
    rw [heq, hfp]
    nlinarith
  have hfv_gt : 1 - η < f v := by
    have hmul : (1 - η) * ‖x - t • y‖ < f (x - t • y) := by
      have h1 : (1 - η) * ‖x - t • y‖ < (1 - 4 * t) * ‖x - t • y‖ :=
        mul_lt_mul_of_pos_right (by linarith) hminus_pos
      have h2 : (1 - 4 * t) * ‖x - t • y‖ ≤ (1 - 4 * t) * (1 + t) :=
        mul_le_mul_of_nonneg_left hminus_le (by linarith)
      have h3 : (1 - 4 * t) * (1 + t) < 1 - 3 * t := by nlinarith
      linarith
    have hfv_eq : f v = ‖x - t • y‖⁻¹ * f (x - t • y) := by
      simp only [v, map_smul, smul_eq_mul]
    rw [hfv_eq]
    have hinv_pos : 0 < ‖x - t • y‖⁻¹ := inv_pos.mpr hminus_pos
    have h4 : ‖x - t • y‖⁻¹ * ((1 - η) * ‖x - t • y‖) < ‖x - t • y‖⁻¹ * f (x - t • y) :=
      mul_lt_mul_of_pos_left hmul hinv_pos
    have hlhs : ‖x - t • y‖⁻¹ * ((1 - η) * ‖x - t • y‖) = 1 - η := by
      field_simp [hminus_pos.ne']
    linarith
  obtain ⟨h, hh_norm, hhv, hhf_lt⟩ := hpbpb f v hf_norm hv_norm hfv_gt
  have hh_minus : h (x - t • y) = ‖x - t • y‖ := by
    have heq : x - t • y = ‖x - t • y‖ • v := by
      simp only [v, smul_smul, mul_inv_cancel₀ hminus_pos.ne', one_smul]
    conv_lhs => rw [heq]
    rw [map_smul, smul_eq_mul, hhv, mul_one]
  have hfx_le : f x ≤ 1 := by
    have h1 : f x ≤ ‖f x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 : ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    rw [hf_norm, hx, mul_one] at h2
    exact h1.trans h2
  have hhx_le : h x ≤ 1 := by
    have h1 : h x ≤ ‖h x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 : ‖h x‖ ≤ ‖h‖ * ‖x‖ := h.le_opNorm x
    rw [hh_norm, hx, mul_one] at h2
    exact h1.trans h2
  have hfh_y : f y - h y ≤ ε := by
    have h1 : (f - h) y ≤ ‖(f - h) y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 : ‖(f - h) y‖ ≤ ‖f - h‖ * ‖y‖ := (f - h).le_opNorm y
    rw [hy, mul_one, norm_sub_rev] at h2
    exact (h1.trans h2).trans hhf_lt.le
  have hsum : ‖x + t • y‖ + ‖x - t • y‖ = f x + h x + t * (f y - h y) := by
    rw [← hfp, ← hh_minus]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    ring
  rw [hsum]
  nlinarith

/-- **Pure-kernel discharge of `C1b` (`UMSTImpliesUniformlySmooth`)**:
Every uniformly micro-semitransitive real Banach space is uniformly smooth
(`arXiv:1906.09279v1` Cor. 2.13, uniform smoothness half). -/
theorem umstImpliesUniformlySmooth_pure : UMSTImpliesUniformlySmooth.{u} :=
  fun _ _ _ _ hUMST => isUniformlySmooth_of_umst hUMST

end UniformSmoothness

/-! ## Section 3: Ultrapower Preservation, Dual Uniform Convexity, and Reflexivity -/

section ReflexivityPipeline

private theorem hasUMST_ultrapower
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒰 : Ultrafilter ℕ}
    (hUMST : HasUMST Y) : HasUMST (BanachUltrapower Y 𝒰) := by
  obtain ⟨β, hβ_pos, hβ⟩ := hUMST
  refine ⟨fun ε => β (ε / 2), fun ε hε hε2 => hβ_pos (ε / 2) (half_pos hε) (by linarith),
    fun ε hε hε2 a b ha hb hab => ?_⟩
  obtain ⟨x, rfl, hx⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) hb
  have hclose : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n - y.seq n‖ < β (ε / 2) := by
    have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    rw [BanachUltrapower.mk_sub] at ht
    exact ht.eventually (Iio_mem_nhds hab)
  have hchoose : ∀ n : ℕ, ∃ T : Y →L[ℝ] Y, ‖T‖ ≤ 1 ∧
      (‖x.seq n - y.seq n‖ < β (ε / 2) →
        T (x.seq n) = y.seq n ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε / 2) := by
    intro n
    by_cases h : ‖x.seq n - y.seq n‖ < β (ε / 2)
    · obtain ⟨T, hT1, hTxy, hTid⟩ :=
        hβ (ε / 2) (half_pos hε) (by linarith) (x.seq n) (y.seq n) (hx n) (hy n) h
      exact ⟨T, hT1.le, fun _ => ⟨hTxy, hTid⟩⟩
    · exact ⟨ContinuousLinearMap.id ℝ Y, ContinuousLinearMap.norm_id_le, fun h' => absurd h' h⟩
  choose T hT_le hT using hchoose
  have hTbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C := ⟨1, zero_le_one, hT_le⟩
  let U : BanachUltrapower Y 𝒰 →L[ℝ] BanachUltrapower Y 𝒰 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) T hTbdd
  have hU_apply : U (BanachUltrapower.mk x) = BanachUltrapower.mk y := by
    rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.mk_eq_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hclose] with n hn
    rw [(hT n hn).1, sub_self, norm_zero]
  have hU_norm : ‖U‖ = 1 := by
    apply le_antisymm
    · exact BanachUltrapower.norm_ultraCLM_le_of_eventually (𝒰 := 𝒰) T hTbdd zero_le_one
        (Eventually.of_forall hT_le)
    · have h1 : ‖U (BanachUltrapower.mk x)‖ ≤ ‖U‖ * ‖(BanachUltrapower.mk x : BanachUltrapower Y 𝒰)‖ :=
        U.le_opNorm _
      rw [hU_apply, ha, hb, mul_one] at h1
      exact h1
  have hU_id : ‖U - ContinuousLinearMap.id ℝ (BanachUltrapower Y 𝒰)‖ < ε := by
    have hId : ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : ℕ, ‖ContinuousLinearMap.id ℝ Y‖ ≤ C :=
      ⟨1, zero_le_one, fun _ => ContinuousLinearMap.norm_id_le⟩
    have hSub : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n - ContinuousLinearMap.id ℝ Y‖ ≤ C :=
      ⟨2, by norm_num, fun n => by
        have h1 := norm_sub_le (T n) (ContinuousLinearMap.id ℝ Y)
        have h2 : ‖T n‖ ≤ 1 := hT_le n
        have h3 : ‖ContinuousLinearMap.id ℝ Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith⟩
    have hEq : U - ContinuousLinearMap.id ℝ (BanachUltrapower Y 𝒰) =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => T n - ContinuousLinearMap.id ℝ Y) hSub := by
      rw [← BanachUltrapower.ultraCLM_id (E := Y) (𝒰 := 𝒰)]
      exact (BanachUltrapower.ultraCLM_sub (𝒰 := 𝒰) T (fun _ => ContinuousLinearMap.id ℝ Y)
        hTbdd hId).symm
    rw [hEq]
    have hle : ‖BanachUltrapower.ultraCLM (𝒰 := 𝒰)
        (fun n => T n - ContinuousLinearMap.id ℝ Y) hSub‖ ≤ ε / 2 :=
      BanachUltrapower.norm_ultraCLM_le_of_eventually (𝒰 := 𝒰) _ hSub (half_pos hε).le (by
        filter_upwards [hclose] with n hn
        exact (hT n hn).2.le)
    linarith
  exact ⟨U, hU_norm, hU_apply, hU_id⟩

private theorem uniformConvexSpace_dual_of_isUniformlySmooth
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hUS : IsUniformlySmooth Z) : UniformConvexSpace (StrongDual ℝ Z) := by
  refine ⟨fun ε hε => ?_⟩
  obtain ⟨δs, hδs_pos, hδs⟩ := hUS (ε / 8) (by positivity)
  let t : ℝ := min (δs / 2) (1 / (ε + 1))
  have ht_pos : 0 < t := lt_min (half_pos hδs_pos) (by positivity)
  have ht_lt : t < δs := (min_le_left _ _).trans_lt (half_lt_self hδs_pos)
  have ht_eps_lt1 : t * ε < 1 := by
    have h1 : t ≤ 1 / (ε + 1) := min_le_right _ _
    have h2 : t * ε ≤ ε / (ε + 1) := by
      calc t * ε ≤ (1 / (ε + 1)) * ε := mul_le_mul_of_nonneg_right h1 hε.le
        _ = ε / (ε + 1) := by ring
    have h3 : ε / (ε + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact h2.trans_lt h3
  let δ : ℝ := t * ε / 4
  have hδ_pos : 0 < δ := by positivity
  have h2_sub_δ : 0 ≤ 2 - δ := by simp only [δ]; linarith
  refine ⟨δ, hδ_pos, fun f hf g hg hfg => ?_⟩
  -- Pick unit vector `y : Z` with `(f - g) y > ε / 2`
  have hlt_op : ε / 2 < ‖f - g‖ := by linarith
  obtain ⟨y₀, hy₀_lt, hy₀_gt⟩ := (f - g).exists_lt_apply_of_lt_opNorm hlt_op
  have hy₁_ex : ∃ y₁ : Z, 0 < ‖y₁‖ ∧ ‖y₁‖ ≤ 1 ∧ ε / 2 < (f - g) y₁ := by
    rcases le_or_gt 0 ((f - g) y₀) with h0 | h0
    · have hgt : ε / 2 < (f - g) y₀ := by rwa [Real.norm_eq_abs, abs_of_nonneg h0] at hy₀_gt
      have hpos : 0 < ‖y₀‖ := by
        by_contra hle
        have h0' : y₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg y₀))
        rw [h0', map_zero] at hgt
        linarith
      exact ⟨y₀, hpos, hy₀_lt.le, hgt⟩
    · have hgt : ε / 2 < (f - g) (-y₀) := by
        rwa [Real.norm_eq_abs, abs_of_neg h0, ← map_neg] at hy₀_gt
      have hpos : 0 < ‖-y₀‖ := by
        by_contra hle
        have h0' : -y₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg (-y₀)))
        rw [h0', map_zero] at hgt
        linarith
      exact ⟨-y₀, hpos, by rw [norm_neg]; exact hy₀_lt.le, hgt⟩
  obtain ⟨y₁, hy₁_pos, hy₁_le, hy₁_gt⟩ := hy₁_ex
  let y : Z := ‖y₁‖⁻¹ • y₁
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy₁_pos, inv_mul_cancel₀ hy₁_pos.ne']
  have hfg_y : ε / 2 < (f - g) y := by
    rw [show (f - g) y = ‖y₁‖⁻¹ * (f - g) y₁ by simp only [y, map_smul, smul_eq_mul]]
    have hinv : 1 ≤ ‖y₁‖⁻¹ := (one_le_inv₀ hy₁_pos).mpr hy₁_le
    nlinarith
  have hunit_le : ∀ u : Z, ‖u‖ = 1 → (f + g) u ≤ 2 - δ := by
    intro u hu
    have hsplit : (f + g) u = f (u + t • y) + g (u - t • y) - t * (f - g) y := by
      simp only [add_apply, sub_apply,
        map_add, map_sub, map_smul, smul_eq_mul]
      ring
    have hf_le : f (u + t • y) ≤ ‖u + t • y‖ := by
      have h1 : f (u + t • y) ≤ ‖f (u + t • y)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      have h2 := f.le_opNorm (u + t • y)
      rw [hf, one_mul] at h2
      exact h1.trans h2
    have hg_le : g (u - t • y) ≤ ‖u - t • y‖ := by
      have h1 : g (u - t • y) ≤ ‖g (u - t • y)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      have h2 := g.le_opNorm (u - t • y)
      rw [hg, one_mul] at h2
      exact h1.trans h2
    have hus := hδs t ht_pos ht_lt u y hu hy_norm
    rw [hsplit]
    have hmul : t * (ε / 2) < t * (f - g) y := mul_lt_mul_of_pos_left hfg_y ht_pos
    simp only [δ]
    linarith
  refine ContinuousLinearMap.opNorm_le_of_unit_norm h2_sub_δ fun x hx => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 := hunit_le x hx
  have h2 := hunit_le (-x) (by rw [norm_neg, hx])
  rw [map_neg] at h2
  constructor <;> linarith

private theorem exists_dual_eq_zero_on_range_of_dist_pos
    {Z W : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : Z →ₗ[ℝ] W) (F : W) {d : ℝ} (hd_pos : 0 < d) (hd : ∀ z : Z, d ≤ ‖F - J z‖) :
    ∃ Φ : W →L[ℝ] ℝ, (∀ z : Z, Φ (J z) = 0) ∧ Φ F ≠ 0 := by
  let S : Set W := Set.range J
  have hS_conv : Convex ℝ (closure S) := by
    have hconv : Convex ℝ S := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b _ _ _
      exact ⟨a • x + b • y, by rw [map_add, map_smul, map_smul]⟩
    exact hconv.closure
  have hF_nmem : F ∉ closure S := by
    intro hmem
    obtain ⟨_, ⟨z, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem d hd_pos
    rw [dist_eq_norm] at hdist
    linarith [hd z]
  obtain ⟨Φ, s, hΦ_lt, hΦ_gt⟩ :=
    geometric_hahn_banach_closed_point hS_conv isClosed_closure hF_nmem
  have hΦ_zero : ∀ z : Z, Φ (J z) = 0 := fun z => by
    by_contra hne
    have hmem : J (((s + 1) / Φ (J z)) • z) ∈ closure S :=
      subset_closure ⟨((s + 1) / Φ (J z)) • z, rfl⟩
    have hbig := hΦ_lt _ hmem
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hbig
    linarith
  have hΦ_F_ne : Φ F ≠ 0 := by
    have h0 := hΦ_lt 0 (subset_closure ⟨0, map_zero J⟩)
    rw [map_zero] at h0
    linarith
  exact ⟨Φ, hΦ_zero, hΦ_F_ne⟩

private theorem reflexive_of_dual_reflexive_aux
    {Z E : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Z →L[ℝ] StrongDual ℝ E)
    (hJ_norm : ∀ z : Z, ‖J z‖ = ‖z‖)
    (hJ_eval : ∀ φ : E, (∀ z : Z, J z φ = 0) → φ = 0)
    (hE_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective J := by
  intro F
  by_contra hnot
  -- Positive distance from `F` to `Set.range J` (using completeness of `Z` and isometry `hJ_norm`)
  have hd_ex : ∃ d > 0, ∀ z : Z, d ≤ ‖F - J z‖ := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ z : Z, ‖F - J z‖ < 1 / ((n : ℝ) + 1) :=
      fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose z hz using hseq
    have hz_cauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← hJ_norm (z m - z n), map_sub]
      have htri : ‖J (z m) - J (z n)‖ ≤ ‖F - J (z m)‖ + ‖F - J (z n)‖ := by
        have heq : J (z m) - J (z n) = (F - J (z n)) - (F - J (z m)) := by abel
        rw [heq]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
        have h1 : 2 / ε < (m : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith
      have hn1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
        have h1 : 2 / ε < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith
      linarith [hz m, hz n]
    obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hz_cauchy
    have hzero : ‖F - J z₀‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz₀ (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      let n := max N₁ N₂
      have h1 : ‖z n - z₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
      have h2 : ‖F - J (z n)‖ < ε / 2 := by
        have hlt : 2 / ε < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN₂ (by exact_mod_cast Nat.le_succ_of_le (le_max_right N₁ N₂))
        have h3 : 1 / ((n : ℝ) + 1) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have := (div_lt_iff₀ hε).mp hlt
          linarith
        exact (hz n).trans h3
      have htri : ‖F - J z₀‖ ≤ ‖F - J (z n)‖ + ‖J (z n) - J z₀‖ := by
        have heq : F - J z₀ = (F - J (z n)) + (J (z n) - J z₀) := by abel
        rw [heq]; exact norm_add_le _ _
      rw [← map_sub, hJ_norm] at htri
      linarith
    exact hnot ⟨z₀, (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm⟩
  obtain ⟨d, hd_pos, hd⟩ := hd_ex
  obtain ⟨Φ, hΦ_zero, hΦ_F_ne⟩ :=
    exists_dual_eq_zero_on_range_of_dist_pos J.toLinearMap F hd_pos hd
  obtain ⟨φ, hφ⟩ := hE_refl Φ
  have hφ_zero : φ = 0 := hJ_eval φ fun z => by
    have h1 : J z φ = (NormedSpace.inclusionInDoubleDual ℝ E φ) (J z) :=
      (NormedSpace.dual_def ℝ E φ (J z)).symm
    rw [h1, hφ]
    exact hΦ_zero z
  rw [hφ_zero, map_zero] at hφ
  exact hΦ_F_ne (by rw [← hφ]; simp)

private theorem reflexive_of_dual_reflexive
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ' : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Z))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) := by
  let J : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) := NormedSpace.inclusionInDoubleDual ℝ Z
  have hJ_norm : ∀ z : Z, ‖J z‖ = ‖z‖ := fun z => by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun φ => ?_
      change ‖φ z‖ ≤ ‖z‖ * ‖φ‖
      exact (φ.le_opNorm z).trans (by rw [mul_comm])
    · by_cases hz : z = 0
      · subst hz; rw [norm_zero]; exact ContinuousLinearMap.opNorm_nonneg _
      · obtain ⟨φ, hφ_norm, hφz⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hz)
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hφz
        have h1 : ‖(J z) φ‖ ≤ ‖J z‖ * ‖φ‖ := (J z).le_opNorm φ
        rw [hφ_norm, mul_one] at h1
        change ‖φ z‖ ≤ ‖J z‖ at h1
        rw [hφz, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at h1
        exact h1
  exact reflexive_of_dual_reflexive_aux (E := StrongDual ℝ Z) J hJ_norm
    (fun φ hφ => by
      ext z
      have h1 : φ z = (J z) φ := (NormedSpace.dual_def ℝ Z z φ).symm
      rw [h1, hφ z]; rfl)
    hZ'

end ReflexivityPipeline

/-! ## Section 4: Self-Contained Extreme Point Existence on a Reflexive Unit Ball -/

section ReflexiveExtremePoint

private def IsBallExtreme {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Z) : Prop :=
  ‖e‖ = 1 ∧ ∀ u v : Z, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → (1 / 2 : ℝ) • (u + v) = e → u = e ∧ v = e

private theorem exists_weak_limit_of_reflexive
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {ι : Type*} (𝒰 : Ultrafilter ι) (x : ι → Z) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ w : Z, ‖w‖ ≤ 1 ∧ ∀ φ : StrongDual ℝ Z,
      Tendsto (fun i => φ (x i)) (𝒰 : Filter ι) (nhds (φ w)) := by
  have hlim : ∀ φ : StrongDual ℝ Z, ∃ a : ℝ, |a| ≤ ‖φ‖ ∧
      Tendsto (fun i => φ (x i)) (𝒰 : Filter ι) (nhds a) := fun φ =>
    exists_tendsto_ultrafilter_of_abs_le 𝒰 (Eventually.of_forall fun i => by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm (x i)).trans (mul_le_of_le_one_right (norm_nonneg φ) (hx i)))
  choose L hL_le hL_lim using hlim
  let F : StrongDual ℝ (StrongDual ℝ Z) :=
    LinearMap.mkContinuous
      { toFun := L
        map_add' := fun φ ψ => tendsto_nhds_unique (hL_lim (φ + ψ)) <| by
          simpa only [add_apply] using (hL_lim φ).add (hL_lim ψ)
        map_smul' := fun c φ => tendsto_nhds_unique (hL_lim (c • φ)) <| by
          simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
            (hL_lim φ).const_mul c }
      1 fun φ => by
        rw [one_mul, Real.norm_eq_abs]
        exact hL_le φ
  obtain ⟨w, hw⟩ := hRefl F
  have hw_apply : ∀ φ : StrongDual ℝ Z, φ w = L φ := fun φ => by
    rw [← NormedSpace.dual_def ℝ Z w φ, hw]
    rfl
  have hw_norm : ‖w‖ ≤ 1 :=
    NormedSpace.norm_le_dual_bound ℝ w zero_le_one fun φ => by
      rw [one_mul, Real.norm_eq_abs, hw_apply φ]
      exact hL_le φ
  exact ⟨w, hw_norm, fun φ => by rw [hw_apply φ]; exact hL_lim φ⟩

private theorem exists_unit_extreme_of_reflexive
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z)) :
    ∃ e : Z, IsBallExtreme e := by
  let B : Set Z := closedBall (0 : Z) 1
  let WeaklyClosed : Set Z → Prop := fun S =>
    ∀ (𝒰 : Ultrafilter Z), S ∈ (𝒰 : Filter Z) → ∀ w : Z,
      (∀ φ : StrongDual ℝ Z, Tendsto (fun z => φ z) (𝒰 : Filter Z) (nhds (φ w))) → w ∈ S
  let ℱ : Set (Set Z) :=
    {S : Set Z | S.Nonempty ∧ S ⊆ B ∧ WeaklyClosed S ∧
      ∀ u v : Z, u ∈ B → v ∈ B → (1 / 2 : ℝ) • (u + v) ∈ S → u ∈ S ∧ v ∈ S}
  have hB_mem : B ∈ ℱ := by
    refine ⟨⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩, Set.Subset.rfl, ?_, fun _ _ hu hv _ => ⟨hu, hv⟩⟩
    intro 𝒰 hB𝒰 w hlim
    rw [mem_closedBall_zero_iff]
    refine NormedSpace.norm_le_dual_bound ℝ w zero_le_one fun φ => ?_
    rw [one_mul, Real.norm_eq_abs]
    refine le_of_tendsto (hlim φ).abs ?_
    filter_upwards [hB𝒰] with z hz
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm z).trans
      (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp hz))
  have hzorn_hyp : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ lb ∈ ℱ, ∀ s ∈ c, lb ⊆ s := by
    intro c hc_sub hc_chain
    rcases Set.eq_empty_or_nonempty c with rfl | hc_ne
    · exact ⟨B, hB_mem, fun _ hs => absurd hs (Set.notMem_empty _)⟩
    · refine ⟨⋂₀ c, ?_, fun s hs => Set.sInter_subset_of_mem hs⟩
      -- Build filter generated by the nonempty chain `c`, extend to an ultrafilter, take weak limit
      let l : Filter Z :=
        { sets := {U : Set Z | ∃ S ∈ c, S ⊆ U}
          univ_sets := by
            obtain ⟨S₀, hS₀⟩ := hc_ne
            exact ⟨S₀, hS₀, Set.subset_univ _⟩
          sets_of_superset := fun ⟨S, hSc, hSU⟩ hUV => ⟨S, hSc, hSU.trans hUV⟩
          inter_sets := fun ⟨S₁, h₁, hS₁⟩ ⟨S₂, h₂, hS₂⟩ => by
            by_cases heq : S₁ = S₂
            · subst heq; exact ⟨S₁, h₁, Set.subset_inter hS₁ hS₂⟩
            · rcases hc_chain h₁ h₂ heq with h12 | h21
              · exact ⟨S₁, h₁, Set.subset_inter hS₁ (h12.trans hS₂)⟩
              · exact ⟨S₂, h₂, Set.subset_inter (h21.trans hS₁) hS₂⟩ }
      have hl_neBot : l.NeBot := Filter.neBot_iff.mpr fun hbot => by
        have hmem : (∅ : Set Z) ∈ l := hbot ▸ Filter.mem_bot
        obtain ⟨S, hSc, hSe⟩ := hmem
        obtain ⟨z, hz⟩ := (hc_sub hSc).1
        exact hSe hz
      let 𝒰 : Ultrafilter Z := Ultrafilter.of l
      have hS_in_U : ∀ S ∈ c, S ∈ (𝒰 : Filter Z) := fun S hSc =>
        Ultrafilter.of_le l ⟨S, hSc, Set.Subset.rfl⟩
      have hB_in_U : B ∈ (𝒰 : Filter Z) := by
        obtain ⟨S₀, hS₀⟩ := hc_ne
        exact Filter.mem_of_superset (hS_in_U S₀ hS₀) (hc_sub hS₀).2.1
      classical
      let trunc : Z → Z := fun z => if z ∈ B then z else 0
      have htrunc_le : ∀ z, ‖trunc z‖ ≤ 1 := fun z => by
        by_cases hz : z ∈ B
        · simp only [trunc, hz, ↓reduceIte]; exact mem_closedBall_zero_iff.mp hz
        · simp only [trunc, hz, ↓reduceIte, norm_zero, zero_le_one]
      obtain ⟨w, _, hw_lim⟩ := exists_weak_limit_of_reflexive hRefl 𝒰 trunc htrunc_le
      have hw_lim' : ∀ φ : StrongDual ℝ Z, Tendsto (fun z => φ z) (𝒰 : Filter Z) (nhds (φ w)) :=
        fun φ => (hw_lim φ).congr' (by
          filter_upwards [hB_in_U] with z hz
          simp only [trunc, hz, ↓reduceIte])
      refine ⟨⟨w, fun S hSc => (hc_sub hSc).2.2.1 𝒰 (hS_in_U S hSc) w hw_lim'⟩, ?_, ?_, ?_⟩
      · obtain ⟨S₀, hS₀⟩ := hc_ne
        exact (Set.sInter_subset_of_mem hS₀).trans (hc_sub hS₀).2.1
      · intro 𝒱 h𝒱 v hv_lim S hSc
        exact (hc_sub hSc).2.2.1 𝒱 (Filter.mem_of_superset h𝒱 (Set.sInter_subset_of_mem hSc)) v hv_lim
      · intro u v hu hv hmid
        refine ⟨fun S hSc => ((hc_sub hSc).2.2.2 u v hu hv (hmid S hSc)).1,
          fun S hSc => ((hc_sub hSc).2.2.2 u v hu hv (hmid S hSc)).2⟩
  obtain ⟨M, hM_min⟩ := zorn_superset ℱ hzorn_hyp
  have hM : M ∈ ℱ := hM_min.prop
  obtain ⟨e, heM⟩ := hM.1
  -- Any minimal face `M ∈ ℱ` is a singleton `{e}`
  have hM_sing : ∀ x ∈ M, x = e := by
    intro x hxM
    by_contra hne
    obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (x - e) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_val
    have hφ_lt : φ e < φ x := by
      have hpos : 0 < ‖x - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [map_sub] at hφ_val
      linarith
    have hφM_bdd : BddAbove (φ '' M) := ⟨1, by
      rintro _ ⟨z, hzM, rfl⟩
      have h1 : φ z ≤ ‖φ z‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      have h2 := (φ.le_opNorm z).trans
        (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp (hM.2.1 hzM)))
      rw [hφ_norm] at h2
      exact h1.trans h2⟩
    let m : ℝ := sSup (φ '' M)
    let M' : Set Z := {z ∈ M | φ z = m}
    have hM'_mem : M' ∈ ℱ := by
      -- Nonemptiness via maximizing sequence and weak limit along `Filter.hyperfilter ℕ`
      have hex_seq : ∀ n : ℕ, ∃ z ∈ M, m - 1 / ((n : ℝ) + 1) < φ z := fun n => by
        have hlt : m - 1 / ((n : ℝ) + 1) < m := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        have hne_im : (φ '' M).Nonempty := ⟨φ e, e, heM, rfl⟩
        obtain ⟨_, ⟨z, hzM, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_im hlt
        exact ⟨z, hzM, hgt⟩
      choose z hzM hz_gt using hex_seq
      let 𝒰₀ : Ultrafilter ℕ := Filter.hyperfilter ℕ
      obtain ⟨w, _, hw_lim⟩ := exists_weak_limit_of_reflexive hRefl 𝒰₀ z
        (fun n => mem_closedBall_zero_iff.mp (hM.2.1 (hzM n)))
      have hwM : w ∈ M := by
        let 𝒰 : Ultrafilter Z := 𝒰₀.map z
        have hMinU : M ∈ (𝒰 : Filter Z) := by
          rw [Ultrafilter.coe_map, Filter.mem_map]
          exact Filter.mem_of_superset Filter.univ_mem fun n _ => hzM n
        exact hM.2.2.1 𝒰 hMinU w (fun ψ => by
          rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
          exact hw_lim ψ)
      have hφw : φ w = m := by
        have hle_m : ∀ n, φ (z n) ≤ m := fun n => le_csSup hφM_bdd ⟨z n, hzM n, rfl⟩
        have hlow : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) (𝒰₀ : Filter ℕ) (nhds m) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hat : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) atTop (nhds m) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := m)).sub h0
          exact hat.mono_left hyperfilter_le_atTop
        have hge : m ≤ φ w := le_of_tendsto_of_tendsto hlow (hw_lim φ)
          (Eventually.of_forall fun n => (hz_gt n).le)
        have hle : φ w ≤ m := le_csSup hφM_bdd ⟨w, hwM, rfl⟩
        exact le_antisymm hle hge
      refine ⟨⟨w, hwM, hφw⟩, fun z hz => hM.2.1 hz.1, ?_, ?_⟩
      · intro 𝒱 hM'𝒱 v hv_lim
        have hvM : v ∈ M := hM.2.2.1 𝒱 (Filter.mem_of_superset hM'𝒱 fun _ h => h.1) v hv_lim
        have hφv : φ v = m := tendsto_nhds_unique (hv_lim φ)
          (tendsto_const_nhds.congr' (by filter_upwards [hM'𝒱] with y hy; exact hy.2.symm))
        exact ⟨hvM, hφv⟩
      · intro u v hu hv hmid
        have ⟨huM, hvM⟩ := hM.2.2.2 u v hu hv hmid.1
        have hφu : φ u ≤ m := le_csSup hφM_bdd ⟨u, huM, rfl⟩
        have hφv : φ v ≤ m := le_csSup hφM_bdd ⟨v, hvM, rfl⟩
        have havg : (1 / 2 : ℝ) * (φ u + φ v) = m := by
          have := hmid.2
          rwa [map_smul, map_add, smul_eq_mul] at this
        exact ⟨⟨huM, by linarith⟩, ⟨hvM, by linarith⟩⟩
    have hM_sub : M ⊆ M' := hM_min.le_of_le hM'_mem (fun _ h => h.1)
    have hφe : φ e = m := (hM_sub heM).2
    have hφx : φ x ≤ m := le_csSup hφM_bdd ⟨x, hxM, rfl⟩
    linarith
  have he_norm : ‖e‖ = 1 := by
    have he_le : ‖e‖ ≤ 1 := mem_closedBall_zero_iff.mp (hM.2.1 heM)
    by_contra hne
    have he_lt : ‖e‖ < 1 := lt_of_le_of_ne he_le hne
    obtain ⟨v, hv0⟩ := exists_ne (0 : Z)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let v₀ : Z := ((1 - ‖e‖) / ‖v‖) • v
    have hv₀_norm : ‖v₀‖ = 1 - ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hv_pos),
        div_mul_cancel₀ _ hv_pos.ne']
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv₀_norm
      linarith
    have huB : e + v₀ ∈ B := by
      rw [mem_closedBall_zero_iff]
      calc ‖e + v₀‖ ≤ ‖e‖ + ‖v₀‖ := norm_add_le _ _
        _ = 1 := by rw [hv₀_norm]; ring
    have hwB : e - v₀ ∈ B := by
      rw [mem_closedBall_zero_iff]
      calc ‖e - v₀‖ ≤ ‖e‖ + ‖v₀‖ := norm_sub_le _ _
        _ = 1 := by rw [hv₀_norm]; ring
    have hmid : (1 / 2 : ℝ) • ((e + v₀) + (e - v₀)) = e := by
      have h1 : (e + v₀) + (e - v₀) = (2 : ℝ) • e := by rw [two_smul ℝ e]; abel
      rw [h1, smul_smul]; norm_num
    have huM : e + v₀ ∈ M := (hM.2.2.2 (e + v₀) (e - v₀) huB hwB (hmid.symm ▸ heM)).1
    have heq := hM_sing (e + v₀) huM
    exact hv₀_ne (add_left_cancel (heq.trans (add_zero e).symm))
  refine ⟨e, he_norm, fun u v hu hv hmid => ?_⟩
  have ⟨huM, hvM⟩ := hM.2.2.2 u v (mem_closedBall_zero_iff.mpr hu)
    (mem_closedBall_zero_iff.mpr hv) (hmid.symm ▸ heM)
  exact ⟨hM_sing u huM, hM_sing v hvM⟩

end ReflexiveExtremePoint

/-! ## Section 5: Propagation of Extremality and Uniform Convexity (`C1a`) -/

section UniformConvexity

private theorem isBallExtreme_neg
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : Z} (he : IsBallExtreme e) : IsBallExtreme (-e) := by
  refine ⟨by rw [norm_neg, he.1], fun u v hu hv hmid => ?_⟩
  have hmid' : (1 / 2 : ℝ) • ((-u) + (-v)) = e := by
    rw [← neg_add, smul_neg, hmid, neg_neg]
  have ⟨h1, h2⟩ := he.2 (-u) (-v) (by rwa [norm_neg]) (by rwa [norm_neg]) hmid'
  exact ⟨neg_eq_iff_eq_neg.mp h1, neg_eq_iff_eq_neg.mp h2⟩

private theorem isBallExtreme_of_close
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {β : ℝ → ℝ}
    (hβ : ∀ ε, 0 < ε → ε < 2 → ∀ x y : Z, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
      ∃ T : Z →L[ℝ] Z, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Z‖ < ε)
    {x y : Z} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hclose : ‖x - y‖ < β (1 / 2))
    (hye : IsBallExtreme y) : IsBallExtreme x := by
  obtain ⟨T, hT_norm, hTxy, hTid⟩ := hβ (1 / 2) (by norm_num) (by norm_num) x y hx hy hclose
  have hT_inj : ∀ z : Z, T z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1 : ‖z‖ ≤ ‖T - ContinuousLinearMap.id ℝ Z‖ * ‖z‖ := by
      have heq : (T - ContinuousLinearMap.id ℝ Z) z = -z := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, hz, zero_sub]
      calc ‖z‖ = ‖-z‖ := (norm_neg z).symm
        _ = ‖(T - ContinuousLinearMap.id ℝ Z) z‖ := by rw [heq]
        _ ≤ ‖T - ContinuousLinearMap.id ℝ Z‖ * ‖z‖ := (T - ContinuousLinearMap.id ℝ Z).le_opNorm z
    have h2 : 1 ≤ ‖T - ContinuousLinearMap.id ℝ Z‖ := le_of_mul_le_mul_right (by linarith) hz_pos
    linarith
  refine ⟨hx, fun u v hu hv hmid => ?_⟩
  have hTu : ‖T u‖ ≤ 1 := (T.le_opNorm u).trans (by rw [hT_norm, one_mul]; exact hu)
  have hTv : ‖T v‖ ≤ 1 := (T.le_opNorm v).trans (by rw [hT_norm, one_mul]; exact hv)
  have hTmid : (1 / 2 : ℝ) • (T u + T v) = y := by
    rw [← map_add, ← map_smul, hmid, hTxy]
  have ⟨h1, h2⟩ := hye.2 (T u) (T v) hTu hTv hTmid
  have hu_eq : u = x := sub_eq_zero.mp (hT_inj (u - x) (by rw [map_sub, h1, hTxy, sub_self]))
  have hv_eq : v = x := sub_eq_zero.mp (hT_inj (v - x) (by rw [map_sub, h2, hTxy, sub_self]))
  exact ⟨hu_eq, hv_eq⟩

private theorem isBallExtreme_of_add_ne_zero
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hUMST : HasUMST Z) {x y : Z} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hadd : x + y ≠ 0) (hye : IsBallExtreme y) : IsBallExtreme x := by
  obtain ⟨β, hβ_pos, hβ⟩ := hUMST
  let δ₀ : ℝ := β (1 / 2)
  have hδ₀_pos : 0 < δ₀ := hβ_pos (1 / 2) (by norm_num) (by norm_num)
  let m : ℝ := ‖x + y‖
  have hm_pos : 0 < m := norm_pos_iff.mpr hadd
  -- Normalized chord `p s = ‖(1 - s) • x + s • y‖⁻¹ • ((1 - s) • x + s • y)`
  let v : ℝ → Z := fun s => (1 - s) • x + s • y
  have hv_lower : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → m / 4 ≤ ‖v s‖ := by
    intro s hs0 hs1
    by_cases hmid : m / 4 ≤ |1 - 2 * s|
    · have h1 : |‖(1 - s) • x‖ - ‖s • y‖| ≤ ‖v s‖ := by
        have h := abs_norm_sub_norm_le ((1 - s) • x) (-(s • y))
        rw [sub_neg_eq_add, norm_neg] at h
        exact h
      have hnorm1 : ‖(1 - s) • x‖ = 1 - s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hx, mul_one]
      have hnorm2 : ‖s • y‖ = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hy, mul_one]
      rw [hnorm1, hnorm2, show (1 - s) - s = 1 - 2 * s by ring] at h1
      exact hmid.trans h1
    · push Not at hmid
      have hdecomp : (1 / 2 : ℝ) • (x + y) = v s + ((s - 1 / 2) • x + (1 / 2 - s) • y) := by
        have hx' : (1 / 2 : ℝ) • x = (1 - s) • x + (s - 1 / 2) • x := by
          rw [← add_smul]; congr 1; ring
        have hy' : (1 / 2 : ℝ) • y = s • y + (1 / 2 - s) • y := by
          rw [← add_smul]; congr 1; ring
        simp only [v, smul_add, hx', hy']
        abel
      have hrem : ‖(s - 1 / 2) • x + (1 / 2 - s) • y‖ < m / 4 := by
        calc ‖(s - 1 / 2) • x + (1 / 2 - s) • y‖
            ≤ ‖(s - 1 / 2) • x‖ + ‖(1 / 2 - s) • y‖ := norm_add_le _ _
          _ = |s - 1 / 2| + |1 / 2 - s| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hy, mul_one, mul_one]
          _ = |1 - 2 * s| := by
              rw [abs_sub_comm s (1 / 2)]
              have h2 : |1 / 2 - s| + |1 / 2 - s| = 2 * |1 / 2 - s| := by ring
              rw [h2, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
              congr 1; ring
          _ < m / 4 := hmid
      have hlhs : ‖(1 / 2 : ℝ) • (x + y)‖ = m / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        simp only [m]; ring
      have htri : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ ‖v s‖ + ‖(s - 1 / 2) • x + (1 / 2 - s) • y‖ := by
        rw [hdecomp]; exact norm_add_le _ _
      linarith
  let p : ℝ → Z := fun s => ‖v s‖⁻¹ • v s
  have hp_norm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖p s‖ = 1 := fun s hs0 hs1 => by
    have hpos : 0 < ‖v s‖ := lt_of_lt_of_le (by positivity) (hv_lower s hs0 hs1)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hp_lip : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      ‖p s₁ - p s₂‖ ≤ (16 / m) * |s₁ - s₂| := by
    intro s₁ s₂ h10 h11 h20 h21
    have hn1 : m / 4 ≤ ‖v s₁‖ := hv_lower s₁ h10 h11
    have hn2 : m / 4 ≤ ‖v s₂‖ := hv_lower s₂ h20 h21
    have hn1_pos : 0 < ‖v s₁‖ := lt_of_lt_of_le (by positivity) hn1
    have hn2_pos : 0 < ‖v s₂‖ := lt_of_lt_of_le (by positivity) hn2
    have hv_diff : ‖v s₁ - v s₂‖ ≤ 2 * |s₁ - s₂| := by
      have heq : v s₁ - v s₂ = (s₂ - s₁) • x + (s₁ - s₂) • y := by
        simp only [v, sub_smul, one_smul]; abel
      rw [heq]
      calc ‖(s₂ - s₁) • x + (s₁ - s₂) • y‖
          ≤ ‖(s₂ - s₁) • x‖ + ‖(s₁ - s₂) • y‖ := norm_add_le _ _
        _ = |s₂ - s₁| + |s₁ - s₂| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hy, mul_one, mul_one]
        _ = 2 * |s₁ - s₂| := by rw [abs_sub_comm s₂ s₁]; ring
    have hsplit : p s₁ - p s₂ = ‖v s₁‖⁻¹ • (v s₁ - v s₂) + (‖v s₁‖⁻¹ - ‖v s₂‖⁻¹) • v s₂ := by
      simp only [p, smul_sub, sub_smul]; abel
    have hinv_diff : |‖v s₁‖⁻¹ - ‖v s₂‖⁻¹| * ‖v s₂‖ = ‖v s₁‖⁻¹ * |‖v s₂‖ - ‖v s₁‖| := by
      have heq : ‖v s₁‖⁻¹ - ‖v s₂‖⁻¹ = (‖v s₂‖ - ‖v s₁‖) / (‖v s₁‖ * ‖v s₂‖) := by
        field_simp [hn1_pos.ne', hn2_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hn1_pos hn2_pos)]
      field_simp [hn1_pos.ne', hn2_pos.ne']
    have hstep1 : ‖p s₁ - p s₂‖ ≤ 2 * ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ := by
      rw [hsplit]
      calc ‖‖v s₁‖⁻¹ • (v s₁ - v s₂) + (‖v s₁‖⁻¹ - ‖v s₂‖⁻¹) • v s₂‖
          ≤ ‖‖v s₁‖⁻¹ • (v s₁ - v s₂)‖ + ‖(‖v s₁‖⁻¹ - ‖v s₂‖⁻¹) • v s₂‖ := norm_add_le _ _
        _ = ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ + |‖v s₁‖⁻¹ - ‖v s₂‖⁻¹| * ‖v s₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_inv, abs_of_pos hn1_pos]
        _ = ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ + ‖v s₁‖⁻¹ * |‖v s₂‖ - ‖v s₁‖| := by rw [hinv_diff]
        _ ≤ ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ + ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ := by
            have hrev : |‖v s₂‖ - ‖v s₁‖| ≤ ‖v s₁ - v s₂‖ := by
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
            gcongr
        _ = 2 * ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ := by ring
    have hinv_le : ‖v s₁‖⁻¹ ≤ 4 / m := by
      rw [le_div_iff₀ hm_pos, inv_mul_le_iff₀ hn1_pos]
      linarith
    calc ‖p s₁ - p s₂‖ ≤ 2 * ‖v s₁‖⁻¹ * ‖v s₁ - v s₂‖ := hstep1
      _ ≤ 2 * (4 / m) * (2 * |s₁ - s₂|) := by
          gcongr
      _ = (16 / m) * |s₁ - s₂| := by ring
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (16 / (m * δ₀))
  have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hstep_lt : (16 / m) * (1 / (N : ℝ)) < δ₀ := by
    have h1 : 16 / (m * δ₀) < (N : ℝ) := hN_gt
    have h2 : 16 < (N : ℝ) * (m * δ₀) := (div_lt_iff₀ (mul_pos hm_pos hδ₀_pos)).mp h1
    have h3 : (16 / m) * (1 / (N : ℝ)) = 16 / ((N : ℝ) * m) := by ring
    rw [h3, div_lt_iff₀ (mul_pos hN_pos hm_pos)]
    linarith
  have hind : ∀ j : ℕ, j ≤ N → IsBallExtreme (p (((N - j : ℕ) : ℝ) / (N : ℝ))) := by
    intro j hj
    induction j with
    | zero =>
      have heq : p (((N - 0 : ℕ) : ℝ) / (N : ℝ)) = y := by
        simp only [Nat.sub_zero, div_self hN_ne, p, v, sub_self, zero_smul, one_smul, zero_add,
          hy, inv_one]
      rw [heq]; exact hye
    | succ j ih =>
      have hj_le : j ≤ N := Nat.le_of_succ_le hj
      have hnext := ih hj_le
      let s₁ : ℝ := ((N - (j + 1) : ℕ) : ℝ) / (N : ℝ)
      let s₂ : ℝ := ((N - j : ℕ) : ℝ) / (N : ℝ)
      have hs₁_0 : 0 ≤ s₁ := by positivity
      have hs₁_1 : s₁ ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.sub_le N (j + 1)))
      have hs₂_0 : 0 ≤ s₂ := by positivity
      have hs₂_1 : s₂ ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.sub_le N j))
      have hsub_nat : (N - j : ℕ) = (N - (j + 1) : ℕ) + 1 := by omega
      have hs_diff : |s₁ - s₂| = 1 / (N : ℝ) := by
        have hcast : ((N - j : ℕ) : ℝ) = ((N - (j + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsub_nat
        have heq : s₁ - s₂ = -(1 / (N : ℝ)) := by
          simp only [s₁, s₂, hcast]; ring
        rw [heq, abs_neg, abs_of_pos (by positivity)]
      have hclose : ‖p s₁ - p s₂‖ < δ₀ := by
        calc ‖p s₁ - p s₂‖ ≤ (16 / m) * |s₁ - s₂| := hp_lip s₁ s₂ hs₁_0 hs₁_1 hs₂_0 hs₂_1
          _ = (16 / m) * (1 / (N : ℝ)) := by rw [hs_diff]
          _ < δ₀ := hstep_lt
      exact isBallExtreme_of_close hβ (hp_norm s₁ hs₁_0 hs₁_1) (hp_norm s₂ hs₂_0 hs₂_1) hclose hnext
  have h0 := hind N le_rfl
  have hp0 : p (((N - N : ℕ) : ℝ) / (N : ℝ)) = x := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, p, v, sub_zero, one_smul, zero_smul,
      add_zero, hx, inv_one]
  rwa [hp0] at h0

private theorem isBallExtreme_all_unit_of_umst
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hUMST : HasUMST Z) {e : Z} (he : IsBallExtreme e) :
    ∀ x : Z, ‖x‖ = 1 → IsBallExtreme x := by
  intro x hx
  by_cases hadd : x + e = 0
  · have hxeq : x = -e := eq_neg_of_add_eq_zero_left hadd
    rw [hxeq]
    exact isBallExtreme_neg he
  · exact isBallExtreme_of_add_ne_zero hUMST hx he.1 hadd he

/-- **Pure-kernel discharge of `C1a` (`UMSTImpliesUniformlyConvex`)**:
Every uniformly micro-semitransitive real Banach space is uniformly convex
(`arXiv:1906.09279v1` Cor. 2.13, uniform convexity half). -/
theorem umstImpliesUniformlyConvex_pure : UMSTImpliesUniformlyConvex.{u} := by
  intro Y _ _ _ hUMST
  refine ⟨fun ε hε => ?_⟩
  by_contra hno
  push Not at hno
  -- Extract sequences `(x n), (y n)` on the unit sphere violating uniform convexity at scale `ε`
  have hseq : ∀ n : ℕ, ∃ x y : Y,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ 2 - 1 / ((n : ℝ) + 1) < ‖x + y‖ := fun n => by
    obtain ⟨x, hx, y, hy, hxy, hsum⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, y, hx, hy, hxy, hsum⟩
  choose x y hx hy hxy hsum using hseq
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let Z := BanachUltrapower Y 𝒰
  -- `Z` is nontrivial since `‖x 0‖ = 1`
  have hZ_nontriv : Nontrivial Z := by
    refine ⟨⟨BanachUltrapower.diagEmbed Y 𝒰 (x 0), 0, fun h0 => ?_⟩⟩
    have hn : ‖BanachUltrapower.diagEmbed Y 𝒰 (x 0)‖ = 1 := by
      rw [(BanachUltrapower.diagEmbed Y 𝒰).norm_map, hx 0]
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  -- Ultrapower `Z` is complete, UMST, uniformly smooth, hence `Z*` is UC, hence `Z` is reflexive
  have hUMST_Z : HasUMST Z := hasUMST_ultrapower (𝒰 := 𝒰) hUMST
  have hUS_Z : IsUniformlySmooth Z := isUniformlySmooth_of_umst hUMST_Z
  have hUC_dual : UniformConvexSpace (StrongDual ℝ Z) :=
    uniformConvexSpace_dual_of_isUniformlySmooth hUS_Z
  have hRefl_dual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Z)) :=
    inclusionInDoubleDual_surjective (Y := StrongDual ℝ Z)
  have hRefl_Z : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) :=
    reflexive_of_dual_reflexive hRefl_dual
  obtain ⟨e, he⟩ := exists_unit_extreme_of_reflexive hRefl_Z
  have hall_ext : ∀ z : Z, ‖z‖ = 1 → IsBallExtreme z :=
    isBallExtreme_all_unit_of_umst hUMST_Z he
  -- Build unit vectors `a, b ∈ Z` with `a ≠ b` and `‖(1/2) • (a + b)‖ = 1`
  let xSeq : BoundedSeq Y := ⟨x, 1, zero_le_one, fun n => (hx n).le⟩
  let ySeq : BoundedSeq Y := ⟨y, 1, zero_le_one, fun n => (hy n).le⟩
  let a : Z := BanachUltrapower.mk xSeq
  let b : Z := BanachUltrapower.mk ySeq
  have ha_norm : ‖a‖ = 1 := by
    have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) xSeq
    have hconst : (fun n => ‖xSeq.seq n‖) = fun _ => (1 : ℝ) := funext hx
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hb_norm : ‖b‖ = 1 := by
    have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ySeq
    have hconst : (fun n => ‖ySeq.seq n‖) = fun _ => (1 : ℝ) := funext hy
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hab_ne : a ≠ b := by
    intro heq
    have hdist : ε ≤ ‖a - b‖ := by
      rw [show a - b = BanachUltrapower.mk (xSeq - ySeq) from rfl]
      exact BanachUltrapower.le_norm_mk_of_eventually (𝒰 := 𝒰) (Eventually.of_forall hxy)
    rw [heq, sub_self, norm_zero] at hdist
    linarith
  have hab_sum_norm : ‖a + b‖ = 2 := by
    apply le_antisymm
    · calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
        _ = 2 := by rw [ha_norm, hb_norm]; norm_num
    · have ht_sum : Tendsto (fun n => ‖(xSeq + ySeq).seq n‖) (𝒰 : Filter ℕ) (nhds ‖a + b‖) :=
        BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (xSeq + ySeq)
      have ht_low : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 1)) (𝒰 : Filter ℕ) (nhds 2) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hat : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 1)) atTop (nhds 2) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
        exact hat.mono_left hyperfilter_le_atTop
      exact le_of_tendsto_of_tendsto ht_low ht_sum (Eventually.of_forall fun n => (hsum n).le)
  let mid : Z := (1 / 2 : ℝ) • (a + b)
  have hmid_norm : ‖mid‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hab_sum_norm]
    norm_num
  have hmid_ext : IsBallExtreme mid := hall_ext mid hmid_norm
  have ⟨ha_eq, hb_eq⟩ := hmid_ext.2 a b ha_norm.le hb_norm.le rfl
  exact hab_ne (ha_eq.trans hb_eq.symm)

end UniformConvexity

end MicrotransitiveBanachSpacesAreHilbert.Problem15
