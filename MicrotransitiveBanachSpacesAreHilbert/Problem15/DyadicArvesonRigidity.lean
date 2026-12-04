/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexHilbertIso
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.IsotropySplit
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.LaxSymmetrization
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NewtonBCH
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BoundedBelowDim
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.InductiveLimitMT
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Part I Theorem 1: Scale-Invariant Dyadic Arveson-Cutoff Rigidity (`p15_theorem1_of_citations`)

Pure-kernel formalization of Part I Theorem 1 matching `Challenge.lean` (`Problem15.p15_theorem1`) verbatim,
using ONLY the 4 frozen atomic citations (`LumerSkewHermitian`, `HeinrichUltrapowerDuality`,
`DynkinBCHClosure`, `PaleyWienerBoundedGroupIdentity`) plus `IsotropySplit`,
`LaxSymmetrization`, and `NewtonBCH`:

1. Bochner group-convolution calculus (`bochnerGroupConv` and `bochnerAdConv`): operator norm
   bounds, Fubini convolution identity `Φ_{f₁} ∘ Φ_{f₂} = Φ_{f₁ ⋆ f₂}`, integration by parts
   `K (Φ_h w) = Φ_{-h'} w`, and Paley–Wiener vanishing `Φ_h w = 0` when `fourierReal h = 0` on
   `[-‖K‖ - δ, ‖K‖ + δ]`.
2. Explicit elementary `O(|t|⁻³)` dyadic kernel `φ` (inverse Fourier transform of the piecewise
   quadratic `C¹` flat-top plateau `F`, with `F ≡ 1` on `[-1/2, 1/2]` and `supp F ⊆ [-3/4, 3/4]`)
   and time-domain antiderivatives `ψ_*(t) = ∫_t^∞ (φ(s) - (1/2) φ(s/2)) ds`,
   `h_0(t) = ∫_t^∞ (g_χ(s) - a φ(a s)) ds` (`O(|t|⁻²) ∈ L¹(ℝ)`).
3. Step 3: Constant-`ε₀` dyadic contraction (`4⁻ⁿ` crushing `2ⁿ`) producing uniform lifts
   `S ∈ g₀` with `S y = r₀` and `‖S‖ ≤ C(a) ‖r₀‖`.
4. Step 4: Uniform `L_y ∈ GL(E_K(a))` and dual-annihilation strict positivity
   `Φ_{K,a}(r_b, r_b) > 0`.
5. Step 5: Non-surjectivity of `Θ : g → ker J_{N*}(f₀)` + ultrapower defect-killing `ŷ` via
   `HeinrichUltrapowerDuality` + `p15_lax_symmetrization` spectral contradiction.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory

universe u

/-! ## 1. Bochner Group-Convolution Calculus (`bochnerGroupConv` and `bochnerAdConv`) -/

section BochnerGroupCalculus

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Real adjoint-action Bochner convolution `Φ_f^{Ad}(S) = ∫ f(t) exp(t K) S exp(-t K) dt`. -/
noncomputable def bochnerAdConv (K : W →L[ℝ] W) (f : ℝ → ℝ) (S : W →L[ℝ] W) : W →L[ℝ] W :=
  ∫ t : ℝ, f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))

/-- Continuous linear map `w ↦ bochnerGroupConv K f w` for integrable `f` and skew-Hermitian `K`. -/
theorem norm_bochnerGroupConv_le {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (_hf : Integrable f volume) (w : W) :
    ‖bochnerGroupConv K f w‖ ≤ (∫ t : ℝ, |f t|) * ‖w‖ := by
  unfold bochnerGroupConv
  calc ‖∫ t : ℝ, f t • NormedSpace.exp (t • K) w‖
      ≤ ∫ t : ℝ, ‖f t • NormedSpace.exp (t • K) w‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, |f t| * ‖w‖ := by
        congr 1; ext t; rw [norm_smul, Real.norm_eq_abs, hK t w]
    _ = (∫ t : ℝ, |f t|) * ‖w‖ := integral_mul_const _ _

theorem norm_bochnerAdConv_le {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (_hf : Integrable f volume) (S : W →L[ℝ] W) :
    ‖bochnerAdConv K f S‖ ≤ (∫ t : ℝ, |f t|) * ‖S‖ := by
  unfold bochnerAdConv
  calc ‖∫ t : ℝ, f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))‖
      ≤ ∫ t : ℝ, ‖f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, |f t| * ‖S‖ := by
        congr 1; ext t; rw [norm_smul, Real.norm_eq_abs, norm_conj_exp_eq hK S t]
    _ = (∫ t : ℝ, |f t|) * ‖S‖ := integral_mul_const _ _

theorem integrable_exp_smul {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) (w : W) :
    Integrable (fun t : ℝ => f t • NormedSpace.exp (t • K) w) volume := by
  have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • K) w) :=
    ((ContinuousLinearMap.apply ℝ W w).continuous).comp
      (continuous_exp_real.comp (continuous_id.smul continuous_const))
  refine (hf.norm.mul_const ‖w‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul, hK t w]

theorem integrable_ad_exp_smul {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) (S : W →L[ℝ] W) :
    Integrable (fun t : ℝ => f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) volume := by
  have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K)) :=
    ((continuous_exp_real.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul
      (continuous_exp_real.comp (continuous_neg.smul continuous_const))
  refine (hf.norm.mul_const ‖S‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul, norm_conj_exp_eq hK S t]

/-- `bochnerGroupConv K f` as a continuous linear map `W →L[ℝ] W`. -/
noncomputable def groupConvCLM {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) : W →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := bochnerGroupConv K f
      map_add' := fun u v => by
        unfold bochnerGroupConv
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_exp_smul hK hf u) (integrable_exp_smul hK hf v)
      map_smul' := fun r u => by
        unfold bochnerGroupConv
        simp_rw [map_smul, smul_comm (_ : ℝ) r]
        exact integral_smul r _ }
    (∫ t : ℝ, |f t|) (norm_bochnerGroupConv_le hK hf)

theorem groupConvCLM_apply {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) (w : W) :
    groupConvCLM hK hf w = bochnerGroupConv K f w := rfl

theorem norm_groupConvCLM_le {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) :
    ‖groupConvCLM hK hf‖ ≤ ∫ t : ℝ, |f t| :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => abs_nonneg _) _

theorem bochnerGroupConv_add_kernel {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (w : W) :
    bochnerGroupConv K (fun t => f₁ t + f₂ t) w =
      bochnerGroupConv K f₁ w + bochnerGroupConv K f₂ w := by
  unfold bochnerGroupConv
  simp_rw [add_smul]
  exact integral_add (integrable_exp_smul hK hf₁ w) (integrable_exp_smul hK hf₂ w)

theorem bochnerGroupConv_sub_kernel {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (w : W) :
    bochnerGroupConv K (fun t => f₁ t - f₂ t) w =
      bochnerGroupConv K f₁ w - bochnerGroupConv K f₂ w := by
  unfold bochnerGroupConv
  simp_rw [sub_smul]
  exact integral_sub (integrable_exp_smul hK hf₁ w) (integrable_exp_smul hK hf₂ w)

/-- Key consequence of `PaleyWienerBoundedGroupIdentity` (`C11a`): if `h ∈ L¹(ℝ)` has
`fourierReal h ω = 0` on a neighborhood `[-‖K‖ - δ, ‖K‖ + δ]` (`δ > 0`) AND there exists
any `g_χ ∈ L¹(ℝ)` with `fourierReal g_χ ω = 1` on `[-‖K‖ - δ, ‖K‖ + δ]`, then
`bochnerGroupConv K h w = 0` for all `w : W`! -/
theorem bochnerGroupConv_eq_zero_of_fourier_zero
    (hPW : PaleyWienerBoundedGroupIdentity.{u})
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {gχ h : ℝ → ℝ} (hgχ : Integrable gχ volume) (hh : Integrable h volume)
    {δ : ℝ} (hδ : 0 < δ)
    (hgχ_one : ∀ ω : ℝ, |ω| ≤ ‖K‖ + δ → fourierReal gχ ω = 1)
    (hh_zero : ∀ ω : ℝ, |ω| ≤ ‖K‖ + δ → fourierReal h ω = 0)
    (w : W) :
    bochnerGroupConv K h w = 0 := by
  have h1 := hPW W K hK gχ hgχ ⟨δ, hδ, hgχ_one⟩ w
  have hsum_fourier : ∀ ω : ℝ, |ω| ≤ ‖K‖ + δ → fourierReal (fun t => gχ t + h t) ω = 1 := by
    intro ω hω
    unfold fourierReal
    have hi1 : Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (gχ t : ℂ)) volume := by
      have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      refine hgχ.norm.mono' (hcont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hgχ.aestronglyMeasurable))
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, one_mul]
    have hi2 : Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h t : ℂ)) volume := by
      have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      refine hh.norm.mono' (hcont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable))
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, one_mul]
    simp_rw [Complex.ofReal_add, mul_add]
    rw [integral_add hi1 hi2]
    change fourierReal gχ ω + fourierReal h ω = 1
    rw [hgχ_one ω hω, hh_zero ω hω, add_zero]
  have h2 := hPW W K hK (fun t => gχ t + h t) (hgχ.add hh) ⟨δ, hδ, hsum_fourier⟩ w
  rw [bochnerGroupConv_add_kernel hK hgχ hh w, h1] at h2
  exact add_left_cancel (h2.trans (add_zero w).symm)

/-- Integration by parts for `bochnerGroupConv`: if `h : ℝ → ℝ` has derivative `h'` everywhere,
`h, h' ∈ L¹(ℝ)`, and `h(t) → 0` as `t → ±∞`, then `K (bochnerGroupConv K h w) = bochnerGroupConv K (-h') w`. -/
theorem apply_bochnerGroupConv_eq_neg_deriv
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {h h' : ℝ → ℝ} (hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (hh : Integrable h volume) (hh' : Integrable h' volume)
    (hlim_pos : Tendsto h atTop (nhds 0)) (hlim_neg : Tendsto h atBot (nhds 0))
    (w : W) :
    K (bochnerGroupConv K h w) = bochnerGroupConv K (fun t => -h' t) w := by
  -- Helper: `HasDerivAt (fun t => exp(t • K) w) (K (exp(t • K) w)) t`
  have hderiv_exp : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K) w) (K (NormedSpace.exp (t • K) w)) t := by
    intro t
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcomm : ∀ d : ℝ, NormedSpace.exp ((t + d) • K) =
        NormedSpace.exp (d • K) * NormedSpace.exp (t • K) := fun d => by
      rw [add_smul, add_comm, exp_add_of_commute_alg (𝕂 := ℝ) (by
        rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm])]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hC : 0 < ‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖ + 1 := by positivity
    refine Filter.eventually_iff_exists_mem.2
      ⟨Metric.ball (0 : ℝ) (min 1 (ε / (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖ + 1))) ∩ {(0 : ℝ)}ᶜ,
       Filter.inter_mem
         (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min zero_lt_one (div_pos hε hC))))
         self_mem_nhdsWithin, fun d hd => ?_⟩
    rcases hd with ⟨hdball, hd0⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hd0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hdball
    have hd1 : |d| < 1 := lt_of_lt_of_le hdball (min_le_left _ _)
    have hd2 : |d| < ε / (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖ + 1) := lt_of_lt_of_le hdball (min_le_right _ _)
    rw [dist_eq_norm, hcomm d]
    have hdiff : d⁻¹ • ((NormedSpace.exp (d • K) * NormedSpace.exp (t • K)) w - NormedSpace.exp (t • K) w) -
        K (NormedSpace.exp (t • K) w) =
        d⁻¹ • ((NormedSpace.exp (d • K) - 1 - d • K) (NormedSpace.exp (t • K) w)) := by
      change d⁻¹ • (NormedSpace.exp (d • K) (NormedSpace.exp (t • K) w) - NormedSpace.exp (t • K) w) -
          K (NormedSpace.exp (t • K) w) =
          d⁻¹ • (NormedSpace.exp (d • K) (NormedSpace.exp (t • K) w) - NormedSpace.exp (t • K) w -
            d • K (NormedSpace.exp (t • K) w))
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    have htail := norm_exp_sub_one_sub_le (d • K)
    rw [norm_smul, Real.norm_eq_abs] at htail
    have hexp_le : Real.exp (|d| * ‖K‖) ≤ Real.exp ‖K‖ :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg K) hd1.le)
    have hbound : |d|⁻¹ * ‖(NormedSpace.exp (d • K) - 1 - d • K) (NormedSpace.exp (t • K) w)‖ ≤
        |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖) := by
      have h1 := (NormedSpace.exp (d • K) - 1 - d • K).le_opNorm (NormedSpace.exp (t • K) w)
      rw [hK t w] at h1
      calc |d|⁻¹ * ‖(NormedSpace.exp (d • K) - 1 - d • K) (NormedSpace.exp (t • K) w)‖
          ≤ |d|⁻¹ * ((|d| * ‖K‖) ^ 2 * Real.exp (|d| * ‖K‖) * ‖w‖) := by
              refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_right htail (norm_nonneg _)
        _ ≤ |d|⁻¹ * ((|d| * ‖K‖) ^ 2 * Real.exp ‖K‖ * ‖w‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg _)
        _ = |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖) := by
              have habs : |d| ≠ 0 := abs_ne_zero.mpr hd0
              field_simp [habs]
    have hlt : |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖) < ε := by
      have h3 : |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * ‖w‖ + 1) < ε := (lt_div_iff₀ hC).mp hd2
      nlinarith [abs_nonneg d]
    exact hbound.trans_lt hlt
  -- Pull `K` inside `bochnerGroupConv K h w`
  have hK_in : K (bochnerGroupConv K h w) = ∫ t : ℝ, h t • K (NormedSpace.exp (t • K) w) := by
    unfold bochnerGroupConv
    rw [← K.integral_comp_comm (integrable_exp_smul hK hh w)]
    congr 1; ext t; exact K.map_smul (h t) _
  rw [hK_in]
  -- Show `∫ (h' t • exp(t K) w + h t • K (exp(t K) w)) dt = 0` via FTC on `[-R, R]` as `R → ∞`!
  have hi1 : Integrable (fun t : ℝ => h' t • NormedSpace.exp (t • K) w) volume :=
    integrable_exp_smul hK hh' w
  have hi2 : Integrable (fun t : ℝ => h t • K (NormedSpace.exp (t • K) w)) volume :=
    (K.integrable_comp (integrable_exp_smul hK hh w)).congr
      (Eventually.of_forall fun t => K.map_smul (h t) _)
  have hsum_zero : (∫ t : ℝ, (h' t • NormedSpace.exp (t • K) w + h t • K (NormedSpace.exp (t • K) w))) = 0 := by
    have hftc : ∀ R : ℝ,
        (∫ t in (-R)..R, (h' t • NormedSpace.exp (t • K) w + h t • K (NormedSpace.exp (t • K) w))) =
          h R • NormedSpace.exp (R • K) w - h (-R) • NormedSpace.exp ((-R) • K) w := by
      intro R
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => h t • NormedSpace.exp (t • K) w)
        (fun t _ => by convert (hderiv t).smul (hderiv_exp t) using 1; exact add_comm _ _) ?_
      exact (hi1.add hi2).intervalIntegrable
    have htend_int : Tendsto (fun R : ℝ =>
        ∫ t in (-R)..R, (h' t • NormedSpace.exp (t • K) w + h t • K (NormedSpace.exp (t • K) w)))
        atTop (nhds (∫ t : ℝ, (h' t • NormedSpace.exp (t • K) w + h t • K (NormedSpace.exp (t • K) w)))) :=
      intervalIntegral_tendsto_integral (hi1.add hi2) tendsto_neg_atTop_atBot tendsto_id
    have htend_bdry : Tendsto (fun R : ℝ =>
        h R • NormedSpace.exp (R • K) w - h (-R) • NormedSpace.exp ((-R) • K) w)
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_)
        (by simpa using ((hlim_pos.norm.mul_const ‖w‖).add
          ((hlim_neg.comp tendsto_neg_atTop_atBot).norm.mul_const ‖w‖)))
      calc ‖h R • NormedSpace.exp (R • K) w - h (-R) • NormedSpace.exp ((-R) • K) w‖
          ≤ ‖h R • NormedSpace.exp (R • K) w‖ + ‖h (-R) • NormedSpace.exp ((-R) • K) w‖ := norm_sub_le _ _
        _ = ‖h R‖ * ‖w‖ + ‖h (-R)‖ * ‖w‖ := by rw [norm_smul, norm_smul, hK R w, hK (-R) w]
    simp_rw [hftc] at htend_int
    exact tendsto_nhds_unique htend_int htend_bdry
  rw [integral_add hi1 hi2] at hsum_zero
  unfold bochnerGroupConv
  have hneg : (∫ t : ℝ, (-h' t) • NormedSpace.exp (t • K) w) =
      -(∫ t : ℝ, h' t • NormedSpace.exp (t • K) w) := by
    simp_rw [neg_smul]; exact integral_neg _
  rw [hneg]
  exact eq_neg_of_add_eq_zero_right hsum_zero

/-- Measure-preserving shear `(u, s) ↦ (u - s, s)` on `ℝ × ℝ`. -/
def shearSubRightEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv := fun ⟨a, b⟩ => Prod.ext (sub_add_cancel a b) rfl
  right_inv := fun ⟨a, b⟩ => Prod.ext (add_sub_cancel_right a b) rfl
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

theorem measurePreserving_shearSubRightEquiv :
    MeasurePreserving shearSubRightEquiv (volume.prod volume) (volume.prod volume) := by
  refine ⟨shearSubRightEquiv.measurable, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply shearSubRightEquiv.measurable hA,
    Measure.prod_apply_symm (shearSubRightEquiv.measurable hA),
    Measure.prod_apply_symm hA]
  refine lintegral_congr fun s => ?_
  have hmeas : MeasurableSet ((fun x : ℝ => (x, s)) ⁻¹' A) :=
    hA.preimage (measurable_id.prodMk measurable_const)
  have hpre : (fun x : ℝ => (x, s)) ⁻¹' (shearSubRightEquiv ⁻¹' A) =
      (fun u => u - s) ⁻¹' ((fun x : ℝ => (x, s)) ⁻¹' A) := rfl
  rw [hpre]
  exact (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) s).measure_preimage
    hmeas.nullMeasurableSet

theorem integrable_shear_mul {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun p : ℝ × ℝ => f₁ (p.1 - p.2) * f₂ p.2) (volume.prod volume) :=
  (measurePreserving_shearSubRightEquiv.integrable_comp_emb
    shearSubRightEquiv.measurableEmbedding).mpr (hf₁.mul_prod hf₂)

/-- Classical `L¹` convolution `(f₁ ⋆ f₂)(u) = ∫ s, f₁ (u - s) * f₂ s ds`. -/
noncomputable def convL1 (f₁ f₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s : ℝ, f₁ (u - s) * f₂ s

theorem integrable_convL1 {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (convL1 f₁ f₂) volume :=
  (integrable_shear_mul hf₁ hf₂).integral_prod_left

/-- Fubini identity: `Φ_{f₁} (Φ_{f₂} w) = Φ_{f₁ ⋆ f₂} w`. -/
theorem bochnerGroupConv_comp {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (w : W) :
    bochnerGroupConv K f₁ (bochnerGroupConv K f₂ w) = bochnerGroupConv K (convL1 f₁ f₂) w := by
  have hexp_add : ∀ t s : ℝ,
      NormedSpace.exp (t • K) (NormedSpace.exp (s • K) w) = NormedSpace.exp ((t + s) • K) w := fun t s => by
    rw [add_smul, exp_add_of_commute_alg (𝕂 := ℝ) (by
      rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm])]
    rfl
  -- Push `exp(t K)` inside the inner integral
  have hinner : ∀ t : ℝ,
      f₁ t • NormedSpace.exp (t • K) (bochnerGroupConv K f₂ w) =
        ∫ s : ℝ, (f₁ t * f₂ s) • NormedSpace.exp ((t + s) • K) w := fun t => by
    unfold bochnerGroupConv
    rw [← (NormedSpace.exp (t • K)).integral_comp_comm (integrable_exp_smul hK hf₂ w),
      ← integral_smul]
    congr 1; ext s
    rw [map_smul, hexp_add, smul_smul]
  have hprod_int : Integrable (fun p : ℝ × ℝ => (f₁ p.1 * f₂ p.2) • NormedSpace.exp ((p.1 + p.2) • K) w)
      (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ => NormedSpace.exp ((p.1 + p.2) • K) w) :=
      ((ContinuousLinearMap.apply ℝ W w).continuous).comp
        (continuous_exp_real.comp
          ((continuous_fst.add continuous_snd).smul continuous_const))
    have hscal : Integrable (fun p : ℝ × ℝ => f₁ p.1 * f₂ p.2) (volume.prod volume) :=
      hf₁.mul_prod hf₂
    refine (hscal.norm.mul_const ‖w‖).mono' (hscal.aestronglyMeasurable.smul hcont.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun p => ?_
    rw [norm_smul, hK (p.1 + p.2) w]
  unfold bochnerGroupConv
  calc (∫ t : ℝ, f₁ t • NormedSpace.exp (t • K) (∫ s : ℝ, f₂ s • NormedSpace.exp (s • K) w))
      = ∫ t : ℝ, ∫ s : ℝ, (f₁ t * f₂ s) • NormedSpace.exp ((t + s) • K) w := by
          congr 1; ext t; exact hinner t
    _ = ∫ s : ℝ, ∫ t : ℝ, (f₁ t * f₂ s) • NormedSpace.exp ((t + s) • K) w :=
          integral_integral_swap hprod_int
    _ = ∫ s : ℝ, ∫ u : ℝ, (f₁ (u - s) * f₂ s) • NormedSpace.exp (u • K) w := by
          congr 1; ext s
          simpa [sub_add_cancel] using (integral_sub_right_eq_self (μ := volume)
            (fun u : ℝ => (f₁ u * f₂ s) • NormedSpace.exp ((u + s) • K) w) s).symm
    _ = ∫ u : ℝ, ∫ s : ℝ, (f₁ (u - s) * f₂ s) • NormedSpace.exp (u • K) w := by
          refine integral_integral_swap ?_
          -- Shear-pullback of `hprod_int`
          have hswap := hprod_int.swap
          have hcont : Continuous (fun p : ℝ × ℝ => NormedSpace.exp (p.2 • K) w) :=
            ((ContinuousLinearMap.apply ℝ W w).continuous).comp
              (continuous_exp_real.comp (continuous_snd.smul continuous_const))
          have hscal : Integrable (fun p : ℝ × ℝ => f₁ (p.2 - p.1) * f₂ p.1) (volume.prod volume) :=
            (integrable_shear_mul hf₁ hf₂).swap
          refine (hscal.norm.mul_const ‖w‖).mono'
            (hscal.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
            (Eventually.of_forall fun p => by dsimp only [Function.uncurry]; rw [norm_smul, hK p.2 w])
    _ = ∫ u : ℝ, (convL1 f₁ f₂ u) • NormedSpace.exp (u • K) w := by
          congr 1; ext u
          unfold convL1
          exact integral_smul_const (fun s => f₁ (u - s) * f₂ s) (NormedSpace.exp (u • K) w)

/-- Convolution theorem for `fourierReal`: `fourierReal (convL1 f₁ f₂) ω = fourierReal f₁ ω * fourierReal f₂ ω`. -/
theorem fourierReal_convL1 {f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (ω : ℝ) :
    fourierReal (convL1 f₁ f₂) ω = fourierReal f₁ ω * fourierReal f₂ ω := by
  have hint_c : ∀ {f : ℝ → ℝ}, Integrable f volume →
      Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)) volume := by
    intro f hf
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine hf.norm.mono' (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero, one_mul]
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (Complex.exp (Complex.I * (ω : ℂ) * (p.1 : ℂ)) * (f₁ p.1 : ℂ)) *
      (Complex.exp (Complex.I * (ω : ℂ) * (p.2 : ℂ)) * (f₂ p.2 : ℂ))) (volume.prod volume) :=
    (hint_c hf₁).mul_prod (hint_c hf₂)
  unfold fourierReal convL1
  calc (∫ u : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ((∫ s : ℝ, f₁ (u - s) * f₂ s : ℝ) : ℂ))
      = ∫ u : ℝ, ∫ s : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ((f₁ (u - s) * f₂ s : ℝ) : ℂ) := by
          congr 1; ext u
          rw [show ((∫ s : ℝ, f₁ (u - s) * f₂ s : ℝ) : ℂ) = ∫ s : ℝ, ((f₁ (u - s) * f₂ s : ℝ) : ℂ)
            from integral_ofReal.symm, ← integral_const_mul]
    _ = ∫ s : ℝ, ∫ u : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ((f₁ (u - s) * f₂ s : ℝ) : ℂ) := by
          refine integral_integral_swap ?_
          have hcont : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (ω : ℂ) * (p.1 : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
          have hscal : Integrable (fun p : ℝ × ℝ => f₁ (p.1 - p.2) * f₂ p.2) (volume.prod volume) :=
            integrable_shear_mul hf₁ hf₂
          refine hscal.norm.mono' (hcont.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hscal.aestronglyMeasurable))
            (Eventually.of_forall fun p => ?_)
          dsimp only [Function.uncurry]
          rw [norm_mul, Complex.norm_exp, Complex.norm_real]
          have hre : (Complex.I * (ω : ℂ) * (p.1 : ℂ)).re = 0 := by simp [Complex.mul_re]
          rw [hre, Real.exp_zero, one_mul]
    _ = ∫ s : ℝ, ∫ t : ℝ,
          Complex.exp (Complex.I * (ω : ℂ) * ((t + s : ℝ) : ℂ)) * ((f₁ t * f₂ s : ℝ) : ℂ) := by
          congr 1; ext s
          simpa [add_sub_cancel_right] using (integral_add_right_eq_self (μ := volume)
            (fun u : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ((f₁ (u - s) * f₂ s : ℝ) : ℂ))
            s).symm
    _ = ∫ s : ℝ, (∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f₁ t : ℂ)) *
          (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (f₂ s : ℂ)) := by
          congr 1; ext s
          rw [← integral_mul_const]
          congr 1; ext t
          rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul]
          ring
    _ = (∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f₁ t : ℂ)) *
        (∫ s : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (f₂ s : ℂ)) :=
          integral_const_mul _ _

/-- Rescaling of `fourierReal`: for `a > 0`, `f_a(t) = a * f(a * t)` has
`fourierReal f_a ω = fourierReal f (ω / a)`. -/
theorem fourierReal_rescale {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    fourierReal (fun t => a * f (a * t)) ω = fourierReal f (ω / a) := by
  unfold fourierReal
  have hsub := Measure.integral_comp_mul_left
    (fun s : ℝ => Complex.exp (Complex.I * ((ω / a : ℝ) : ℂ) * (s : ℂ)) * (f s : ℂ)) a
  -- `∫ t, g(a * t) = |a|⁻¹ • ∫ s, g(s)` -> `a * ∫ t, g(a * t) = ∫ s, g(s)`!
  have h1 : (∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((a * f (a * t) : ℝ) : ℂ)) =
      (a : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * ((ω / a : ℝ) : ℂ) * ((a * t : ℝ) : ℂ)) * (f (a * t) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext t
    have harg : Complex.I * ((ω / a : ℝ) : ℂ) * ((a * t : ℝ) : ℂ) = Complex.I * (ω : ℂ) * (t : ℂ) := by
      push_cast; field_simp [ha.ne']
    rw [harg, Complex.ofReal_mul]; ring
  rw [h1, hsub, abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- Rescaling preserves the `L¹` norm: `∫ |a * f(a * t)| dt = ∫ |f(t)| dt` for `a > 0`. -/
theorem l1_norm_rescale {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, |a * f (a * t)|) = ∫ t : ℝ, |f t| := by
  have h1 : (fun t : ℝ => |a * f (a * t)|) = fun t => a * |f (a * t)| := by
    ext t; rw [abs_mul, abs_of_pos ha]
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun s => |f s|) a,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end BochnerGroupCalculus

/-! ## 2. Explicit `O(|t|⁻³)` Dyadic Flat-Top Kernel and Time-Domain Antiderivatives -/

section DyadicKernels

/-- Explicit piecewise-quadratic `C¹` flat-top plateau `F : ℝ → ℝ`:
`F ω = 1` on `[-1/2, 1/2]`, `F ω = 0` for `|ω| ≥ 3/4`, even, continuous, compactly supported. -/
noncomputable def plateauF (ω : ℝ) : ℝ :=
  let u := |ω|
  if u ≤ 1 / 2 then 1
  else if u ≤ 5 / 8 then 1 - 32 * (u - 1 / 2) ^ 2
  else if u ≤ 3 / 4 then 32 * (3 / 4 - u) ^ 2
  else 0

theorem plateauF_even (ω : ℝ) : plateauF (-ω) = plateauF ω := by
  simp [plateauF]

theorem plateauF_eq_one {ω : ℝ} (h : |ω| ≤ 1 / 2) : plateauF ω = 1 := by
  unfold plateauF; dsimp only; rw [ite_eq_left h]

theorem plateauF_eq_zero {ω : ℝ} (h : 3 / 4 ≤ |ω|) : plateauF ω = 0 := by
  unfold plateauF
  dsimp only
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · have : |ω| = 3 / 4 := le_antisymm h3 h
    rw [this]; ring
  · rfl

theorem plateauF_nonneg (ω : ℝ) : 0 ≤ plateauF ω := by
  unfold plateauF; dsimp only
  split_ifs with h1 h2 h3
  · norm_num
  · have : (|ω| - 1 / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    nlinarith
  · positivity
  · norm_num

theorem plateauF_le_one (ω : ℝ) : plateauF ω ≤ 1 := by
  unfold plateauF; dsimp only
  split_ifs with h1 h2 h3
  · norm_num
  · nlinarith [sq_nonneg (|ω| - 1 / 2)]
  · have : (3 / 4 - |ω|) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    nlinarith
  · norm_num

theorem continuous_plateauF : Continuous plateauF := by
  have habs : Continuous (fun ω : ℝ => |ω|) := continuous_abs
  let g : ℝ → ℝ := fun u =>
    if u ≤ 1 / 2 then 1
    else if u ≤ 5 / 8 then 1 - 32 * (u - 1 / 2) ^ 2
    else if u ≤ 3 / 4 then 32 * (3 / 4 - u) ^ 2
    else 0
  have hg : Continuous g := by
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun x hx => by
      simp only [hx]
      split_ifs <;> linarith)
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun x hx => by
      simp only [hx]
      split_ifs <;> linarith)
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (fun x hx => by
      simp only [hx]; norm_num)
  exact hg.comp habs

theorem hasCompactSupport_plateauF : HasCompactSupport plateauF :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 4 : ℝ)) (b := 3 / 4))
    fun ω hω => by
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have habs : 3 / 4 ≤ |ω| := by
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hω (plateauF_eq_zero habs)

theorem integrable_plateauF : Integrable plateauF volume :=
  continuous_plateauF.integrable_of_hasCompactSupport hasCompactSupport_plateauF

/-- Explicit `O(|t|⁻³)` even real dyadic kernel `φ(t) = (2π)⁻¹ ∫ F(ω) cos(ω t) dω`. -/
noncomputable def dyadicKernel (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ω : ℝ, plateauF ω * Real.cos (ω * t)

theorem dyadicKernel_even (t : ℝ) : dyadicKernel (-t) = dyadicKernel t := by
  unfold dyadicKernel; congr 1; congr 1; ext ω; simp [mul_neg, Real.cos_neg]

/-- Exact closed-form evaluation of `dyadicKernel t` for `t ≠ 0`:
`dyadicKernel t = (64 / (π * t^3)) * (2 * sin(5*t/8) - sin(3*t/4) - sin(t/2))`. -/
theorem dyadicKernel_eq_closed_form {t : ℝ} (ht : t ≠ 0) :
    dyadicKernel t =
      (64 / (Real.pi * t ^ 3)) *
        (2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)) := by
  -- Step 1: reduce `∫_{-∞}^∞` to `2 * ∫_{0}^{3/4}` by evenness and support in `[-3/4, 3/4]`
  have hsupp : ∀ ω : ℝ, ω ∉ Set.Icc (-3 / 4 : ℝ) (3 / 4) → plateauF ω * Real.cos (ω * t) = 0 := by
    intro ω hω
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
    have habs : 3 / 4 ≤ |ω| := by
      rcases hω with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [plateauF_eq_zero habs, zero_mul]
  have hint_full : (∫ ω : ℝ, plateauF ω * Real.cos (ω * t)) =
      ∫ ω in (-3 / 4 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-3 / 4 : ℝ) (3 / 4)) hsupp]
    exact integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ))
      (f := fun ω => plateauF ω * Real.cos (ω * t))
  have hcont_int : Continuous (fun ω : ℝ => plateauF ω * Real.cos (ω * t)) :=
    continuous_plateauF.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hint_even : (∫ ω in (-3 / 4 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t)) =
      2 * ∫ ω in (0 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (-3 / 4 : ℝ)) (b := 0) (c := 3 / 4)
      (hcont_int.intervalIntegrable (-3 / 4) 0 (μ := volume))
      (hcont_int.intervalIntegrable 0 (3 / 4) (μ := volume))).symm
    rw [hsplit]
    have hneg : (∫ ω in (-3 / 4 : ℝ)..(0 : ℝ), plateauF ω * Real.cos (ω * t)) =
        ∫ ω in (0 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t) := by
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 3 / 4)
        (f := fun ω => plateauF ω * Real.cos (ω * t))
      simp only [neg_zero] at hsub
      have heq : (fun ω : ℝ => plateauF (-ω) * Real.cos ((-ω) * t)) =
          fun ω => plateauF ω * Real.cos (ω * t) := by
        ext ω; rw [plateauF_even, neg_mul, Real.cos_neg]
      rw [heq] at hsub
      have hneg34 : -(3 / 4 : ℝ) = -3 / 4 := by ring
      rw [hneg34] at hsub
      exact hsub.symm
    rw [hneg, two_mul]
  -- Step 2: split `[0, 3/4]` into `[0, 1/2] + [1/2, 5/8] + [5/8, 3/4]` and evaluate each by FTC!
  have h1 : (∫ ω in (0 : ℝ)..(1 / 2 : ℝ), plateauF ω * Real.cos (ω * t)) = Real.sin (t / 2) / t := by
    have hcongr : Set.EqOn (fun ω => plateauF ω * Real.cos (ω * t)) (fun ω => Real.cos (ω * t))
        (Set.uIcc 0 (1 / 2)) := by
      intro ω hω
      rw [Set.uIcc_of_le (by norm_num)] at hω
      dsimp only
      rw [plateauF_eq_one (by rw [abs_of_nonneg hω.1]; exact hω.2), one_mul]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ω => Real.sin (ω * t) / t) (f' := fun ω => Real.cos (ω * t))
      (a := (0 : ℝ)) (b := 1 / 2)
      (fun ω _ => by
        have h := ((hasDerivAt_id' ω).mul_const t).sin.div_const t
        convert h using 1; field_simp [ht])
      ((by fun_prop : Continuous fun ω => Real.cos (ω * t)).intervalIntegrable _ _)
    simpa [mul_comm, div_eq_mul_inv] using hftc
  have h2 : (∫ ω in (1 / 2 : ℝ)..(5 / 8 : ℝ), plateauF ω * Real.cos (ω * t)) =
      ((1 / 2) / t + 64 / t ^ 3) * Real.sin (5 * t / 8) - (8 / t ^ 2) * Real.cos (5 * t / 8) -
      (1 / t + 64 / t ^ 3) * Real.sin (t / 2) := by
    have hcongr : Set.EqOn (fun ω => plateauF ω * Real.cos (ω * t))
        (fun ω => (1 - 32 * (ω - 1 / 2) ^ 2) * Real.cos (ω * t)) (Set.uIcc (1 / 2) (5 / 8)) := by
      intro ω hω
      rw [Set.uIcc_of_le (by norm_num)] at hω
      rcases hω with ⟨hω1, hω2⟩
      have habs : |ω| = ω := abs_of_nonneg (by linarith)
      dsimp only; unfold plateauF; dsimp only; rw [habs]
      split_ifs with ha
      · have : ω = 1 / 2 := le_antisymm ha hω1; rw [this]; ring
      · rfl
    rw [intervalIntegral.integral_congr hcongr]
    let F₂ : ℝ → ℝ := fun ω =>
      ((1 - 32 * (ω - 1 / 2) ^ 2) / t + 64 / t ^ 3) * Real.sin (ω * t) +
      ((-64 * (ω - 1 / 2)) / t ^ 2) * Real.cos (ω * t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F₂) (f' := fun ω => (1 - 32 * (ω - 1 / 2) ^ 2) * Real.cos (ω * t))
      (a := (1 / 2 : ℝ)) (b := 5 / 8)
      (fun ω _ => by
        have hd1 : HasDerivAt (fun x => (1 - 32 * (x - 1 / 2) ^ 2) / t + 64 / t ^ 3)
            ((-64 * (ω - 1 / 2)) / t) ω := by
          have h := (((hasDerivAt_id' ω).sub_const (1 / 2 : ℝ)).pow 2).const_mul (32 : ℝ)
          have h' := ((hasDerivAt_const ω (1 : ℝ)).sub h).div_const t |>.add_const (64 / t ^ 3)
          convert h' using 1; ring
        have hd2 : HasDerivAt (fun x => Real.sin (x * t)) (Real.cos (ω * t) * t) ω := by
          simpa using ((hasDerivAt_id' ω).mul_const t).sin
        have hd3 : HasDerivAt (fun x => (-64 * (x - 1 / 2)) / t ^ 2) (-64 / t ^ 2) ω := by
          have h := (((hasDerivAt_id' ω).sub_const (1 / 2 : ℝ)).const_mul (-64 : ℝ)).div_const (t ^ 2)
          convert h using 1; ring
        have hd4 : HasDerivAt (fun x => Real.cos (x * t)) (-(Real.sin (ω * t) * t)) ω := by
          simpa using ((hasDerivAt_id' ω).mul_const t).cos
        have htot := (hd1.mul hd2).add (hd3.mul hd4)
        convert htot using 1
        field_simp [ht]; ring)
      ((by fun_prop : Continuous fun ω => (1 - 32 * (ω - 1 / 2) ^ 2) * Real.cos (ω * t)).intervalIntegrable _ _)
    rw [hftc]
    simp only [F₂]
    have h58 : (5 / 8 : ℝ) * t = 5 * t / 8 := by ring
    have h12 : (1 / 2 : ℝ) * t = t / 2 := by ring
    rw [h58, h12]; ring
  have h3 : (∫ ω in (5 / 8 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t)) =
      -(64 / t ^ 3) * Real.sin (3 * t / 4) -
      (((1 / 2) / t - 64 / t ^ 3) * Real.sin (5 * t / 8) - (8 / t ^ 2) * Real.cos (5 * t / 8)) := by
    have hcongr : Set.EqOn (fun ω => plateauF ω * Real.cos (ω * t))
        (fun ω => (32 * (3 / 4 - ω) ^ 2) * Real.cos (ω * t)) (Set.uIcc (5 / 8) (3 / 4)) := by
      intro ω hω
      rw [Set.uIcc_of_le (by norm_num)] at hω
      rcases hω with ⟨hω1, hω2⟩
      have habs : |ω| = ω := abs_of_nonneg (by linarith)
      dsimp only; unfold plateauF; dsimp only; rw [habs]
      split_ifs with ha hb
      · linarith
      · have : ω = 5 / 8 := le_antisymm hb hω1; rw [this]; ring
      · rfl
    rw [intervalIntegral.integral_congr hcongr]
    let F₃ : ℝ → ℝ := fun ω =>
      ((32 * (3 / 4 - ω) ^ 2) / t - 64 / t ^ 3) * Real.sin (ω * t) +
      ((-64 * (3 / 4 - ω)) / t ^ 2) * Real.cos (ω * t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F₃) (f' := fun ω => (32 * (3 / 4 - ω) ^ 2) * Real.cos (ω * t))
      (a := (5 / 8 : ℝ)) (b := 3 / 4)
      (fun ω _ => by
        have hd1 : HasDerivAt (fun x => (32 * (3 / 4 - x) ^ 2) / t - 64 / t ^ 3)
            ((-64 * (3 / 4 - ω)) / t) ω := by
          have h := (((hasDerivAt_const ω (3 / 4 : ℝ)).sub (hasDerivAt_id' ω)).pow 2).const_mul (32 : ℝ)
          have h' := (h.div_const t).sub_const (64 / t ^ 3)
          convert h' using 1; simp only [Pi.sub_apply]; ring
        have hd2 : HasDerivAt (fun x => Real.sin (x * t)) (Real.cos (ω * t) * t) ω := by
          simpa using ((hasDerivAt_id' ω).mul_const t).sin
        have hd3 : HasDerivAt (fun x => (-64 * (3 / 4 - x)) / t ^ 2) (64 / t ^ 2) ω := by
          have h := (((hasDerivAt_const ω (3 / 4 : ℝ)).sub (hasDerivAt_id' ω)).const_mul (-64 : ℝ)).div_const (t ^ 2)
          convert h using 1; ring
        have hd4 : HasDerivAt (fun x => Real.cos (x * t)) (-(Real.sin (ω * t) * t)) ω := by
          simpa using ((hasDerivAt_id' ω).mul_const t).cos
        have htot := (hd1.mul hd2).add (hd3.mul hd4)
        convert htot using 1
        field_simp [ht]; ring)
      ((by fun_prop : Continuous fun ω => (32 * (3 / 4 - ω) ^ 2) * Real.cos (ω * t)).intervalIntegrable _ _)
    rw [hftc]
    simp only [F₃]
    have h34 : (3 / 4 : ℝ) * t = 3 * t / 4 := by ring
    have h58 : (5 / 8 : ℝ) * t = 5 * t / 8 := by ring
    rw [h34, h58]; ring
  have hsum0 : (∫ ω in (0 : ℝ)..(3 / 4 : ℝ), plateauF ω * Real.cos (ω * t)) =
      (64 / t ^ 3) * (2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)) := by
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 5 / 8)
      (hcont_int.intervalIntegrable 0 (1 / 2) (μ := volume))
      (hcont_int.intervalIntegrable (1 / 2) (5 / 8) (μ := volume))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 5 / 8) (c := 3 / 4)
      (hcont_int.intervalIntegrable 0 (5 / 8) (μ := volume))
      (hcont_int.intervalIntegrable (5 / 8) (3 / 4) (μ := volume))).symm
    rw [hs2, hs1, h1, h2, h3]; ring
  unfold dyadicKernel
  rw [hint_full, hint_even, hsum0]
  field_simp [Real.pi_ne_zero, ht]

theorem abs_dyadicKernel_le_const (t : ℝ) : |dyadicKernel t| ≤ 1 := by
  unfold dyadicKernel
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have h1 : |∫ ω : ℝ, plateauF ω * Real.cos (ω * t)| ≤ ∫ ω : ℝ, |plateauF ω * Real.cos (ω * t)| :=
    abs_integral_le_integral_abs
  have h2 : (∫ ω : ℝ, |plateauF ω * Real.cos (ω * t)|) ≤ 3 / 2 := by
    have hsupp : ∀ ω : ℝ, ω ∉ Set.Icc (-3 / 4 : ℝ) (3 / 4) → |plateauF ω * Real.cos (ω * t)| = 0 := by
      intro ω hω
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
      have habs : 3 / 4 ≤ |ω| := by
        rcases hω with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [plateauF_eq_zero habs, zero_mul, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-3 / 4 : ℝ) (3 / 4)) hsupp]
    calc (∫ ω in Set.Icc (-3 / 4 : ℝ) (3 / 4), |plateauF ω * Real.cos (ω * t)|)
        ≤ ∫ ω in Set.Icc (-3 / 4 : ℝ) (3 / 4), (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun ω _ => ?_
          · exact ((continuous_plateauF.mul (Real.continuous_cos.comp
              (continuous_id.mul continuous_const))).abs).continuousOn.integrableOn_Icc
          · rw [abs_mul, abs_of_nonneg (plateauF_nonneg ω)]
            calc plateauF ω * |Real.cos (ω * t)| ≤ 1 * 1 :=
                  mul_le_mul (plateauF_le_one ω) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = 3 / 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
          norm_num
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  calc (2 * Real.pi)⁻¹ * |∫ ω : ℝ, plateauF ω * Real.cos (ω * t)|
      ≤ (2 * Real.pi)⁻¹ * (3 / 2) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith

theorem abs_dyadicKernel_le_inv_cube {t : ℝ} (ht : t ≠ 0) :
    |dyadicKernel t| ≤ 256 / (Real.pi * |t| ^ 3) := by
  rw [dyadicKernel_eq_closed_form ht, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64),
    abs_mul, abs_of_pos Real.pi_pos, abs_pow]
  have hsin : |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)| ≤ 4 := by
    calc |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)|
        ≤ |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4)| + |Real.sin (t / 2)| := abs_sub _ _
      _ ≤ (|2 * Real.sin (5 * t / 8)| + |Real.sin (3 * t / 4)|) + |Real.sin (t / 2)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = 2 * |Real.sin (5 * t / 8)| + |Real.sin (3 * t / 4)| + |Real.sin (t / 2)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 + 1 + 1 := by
          linarith [Real.abs_sin_le_one (5 * t / 8), Real.abs_sin_le_one (3 * t / 4),
            Real.abs_sin_le_one (t / 2)]
      _ = 4 := by norm_num
  calc 64 / (Real.pi * |t| ^ 3) * |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)|
      ≤ 64 / (Real.pi * |t| ^ 3) * 4 := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 256 / (Real.pi * |t| ^ 3) := by ring

theorem continuous_dyadicKernel : Continuous dyadicKernel := by
  unfold dyadicKernel
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ω => |plateauF ω|) ?_ ?_ integrable_plateauF.abs ?_
  · intro t
    exact (continuous_plateauF.mul (Real.continuous_cos.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · refine Eventually.of_forall fun ω => continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))

theorem integrable_dyadicKernel : Integrable dyadicKernel volume := by
  -- Bounded by `1` on `[-1, 1]` and by `256 / (π * |t|^3)` outside `[-1, 1]`!
  have h1 : IntegrableOn dyadicKernel (Set.Icc (-1 : ℝ) 1) volume :=
    continuous_dyadicKernel.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn dyadicKernel (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (256 / Real.pi) * t ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (256 / Real.pi)
    refine hdom.mono' continuous_dyadicKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs]
    calc |dyadicKernel t| ≤ 256 / (Real.pi * |t| ^ 3) := abs_dyadicKernel_le_inv_cube htp.ne'
      _ = (256 / Real.pi) * t ^ (-3 : ℝ) := by
          rw [abs_of_pos htp, Real.rpow_neg htp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]; ring
  have h3 : IntegrableOn dyadicKernel (Set.Iio (-1 : ℝ)) volume := by
    have hcomp := h2.comp_neg
    have hset : (-Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    rw [hset] at hcomp
    exact hcomp.congr_fun (fun t _ => dyadicKernel_even t) measurableSet_Iio
  have hunion : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -1
    · exact Or.inl h1
    · by_cases h2 : t ≤ 1
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inr (by linarith))
  rw [← integrableOn_univ, hunion]
  exact h3.union (h1.union h2)

/-- Exact Fourier transform of `dyadicKernel`: `fourierReal dyadicKernel ω = (plateauF ω : ℂ)`
for all `ω : ℝ`, proved via Mathlib's `Real.fourierIntegralInv_fourierIntegral`! -/
theorem fourierReal_dyadicKernel (ω : ℝ) :
    fourierReal dyadicKernel ω = (plateauF ω : ℂ) := by
  -- Express `dyadicKernel t` in terms of `Real.fourierIntegral` (`𝓕 f x = ∫ y, e^{-2πi y x} f y`):
  -- For `f(y) := plateauF (2 * π * y)` (continuous, compactly supported, even):
  -- `𝓕 f t = ∫ y, e^{-2πi y t} plateauF (2π y) dy = (2π)⁻¹ ∫ u, e^{-i u t} plateauF u du = dyadicKernel t`!
  let f : ℝ → ℂ := fun y => (plateauF (2 * Real.pi * y) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (continuous_plateauF.comp (continuous_const.mul continuous_id))
  have hf_int : Integrable f volume := by
    have h1 := integrable_plateauF.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact Complex.ofRealCLM.integrable_comp h1
  have hF_eq : ∀ t : ℝ, FourierTransform.fourier f t = (dyadicKernel t : ℂ) := by
    intro t
    rw [Real.fourier_eq]
    -- Direct change of variable `u = 2 * π * y`
    have hlhs : (∫ y : ℝ, Real.fourierChar (-(y * t)) • (plateauF (2 * Real.pi * y) : ℂ)) =
        (2 * Real.pi : ℝ)⁻¹ • ∫ u : ℝ, Complex.exp (-(Complex.I * (u : ℂ) * (t : ℂ))) * (plateauF u : ℂ) := by
      have hch := Measure.integral_comp_mul_left
        (fun u : ℝ => Complex.exp (-(Complex.I * (u : ℂ) * (t : ℂ))) * (plateauF u : ℂ)) (2 * Real.pi)
      rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))] at hch
      rw [← hch]
      congr 1; ext y
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 1; congr 1; push_cast; ring
    have hinner : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by
      rw [RCLike.inner_apply]; change b * a = a * b; ring
    simp only [f, hinner]
    rw [hlhs]
    -- Split `exp(-i u t) = cos(u t) - i sin(u t)`; the odd `sin(u t)` integral vanishes!
    have hodd_zero : (∫ u : ℝ, plateauF u * Real.sin (u * t)) = 0 := by
      have hneg := Measure.integral_comp_mul_left (fun u : ℝ => plateauF u * Real.sin (u * t)) (-1)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
      have heq : (fun u : ℝ => plateauF (-u) * Real.sin (-(u * t))) =
          fun u => -(plateauF u * Real.sin (u * t)) := by
        ext u; rw [plateauF_even, Real.sin_neg, mul_neg]
      rw [heq, integral_neg] at hneg
      linarith
    have hre_int : Integrable (fun u : ℝ => (plateauF u * Real.cos (u * t) : ℝ)) volume :=
      integrable_plateauF.abs.mono'
        ((continuous_plateauF.mul (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have him_int : Integrable (fun u : ℝ => (plateauF u * Real.sin (u * t) : ℝ)) volume :=
      integrable_plateauF.abs.mono'
        ((continuous_plateauF.mul (Real.continuous_sin.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hsplit : (fun u : ℝ => Complex.exp (-(Complex.I * (u : ℂ) * (t : ℂ))) * (plateauF u : ℂ)) =
        fun u => ((plateauF u * Real.cos (u * t) : ℝ) : ℂ) -
          Complex.I * ((plateauF u * Real.sin (u * t) : ℝ) : ℂ) := by
      ext u
      have : -(Complex.I * (u : ℂ) * (t : ℂ)) = ((-((u * t : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      push_cast; ring
    have hre_intC : Integrable (fun u : ℝ => ((plateauF u * Real.cos (u * t) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hre_int
    have him_intC : Integrable (fun u : ℝ => ((plateauF u * Real.sin (u * t) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp him_int
    rw [hsplit, integral_sub hre_intC (him_intC.const_mul Complex.I),
      integral_const_mul,
      show (∫ u : ℝ, ((plateauF u * Real.cos (u * t) : ℝ) : ℂ)) =
          ((∫ u : ℝ, plateauF u * Real.cos (u * t) : ℝ) : ℂ) from integral_ofReal,
      show (∫ u : ℝ, ((plateauF u * Real.sin (u * t) : ℝ) : ℂ)) =
          ((∫ u : ℝ, plateauF u * Real.sin (u * t) : ℝ) : ℂ) from integral_ofReal,
      hodd_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.real_smul]
    unfold dyadicKernel; push_cast; rfl
  have hF_int : Integrable (FourierTransform.fourier f) volume := by
    have h1 : FourierTransform.fourier f = fun t => (dyadicKernel t : ℂ) := funext hF_eq
    rw [h1]
    exact Complex.ofRealCLM.integrable_comp integrable_dyadicKernel
  have hinv := hf_int.fourierInv_fourier_eq hF_int
    (hf_cont.continuousAt (x := ω / (2 * Real.pi)))
  have hfx : f (ω / (2 * Real.pi)) = (plateauF ω : ℂ) := by
    simp only [f]; congr 1; field_simp [Real.pi_ne_zero]
  rw [hfx] at hinv
  rw [← hinv, Real.fourierInv_eq]
  unfold fourierReal
  congr 1; ext t
  have hinner : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by
    rw [RCLike.inner_apply]; change b * a = a * b; ring
  rw [hF_eq t, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hinner]
  congr 1; congr 1
  push_cast; field_simp [Real.pi_ne_zero]

/-! ### 2b. Time-Domain Antiderivatives, `dyadicKernelDeriv`, and Dyadic Inverse Telescoping -/

/-- Time-domain tail antiderivative `H(t) = ∫_{t}^{∞} g(s) ds`. When `g` is continuous,
`O(|t|⁻³)`, and has `∫ g = 0`, `H` is `C¹` with `-H' = g`, `H(t) = O(|t|⁻²)`, `H ∈ L¹(ℝ)`,
and `H(t) → 0` as `t → ±∞`. -/
noncomputable def tailAntideriv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t, g s

theorem tailAntideriv_eq_sub {g : ℝ → ℝ} (hg : Integrable g volume) (t : ℝ) :
    tailAntideriv g t = (∫ s in Set.Ioi (0 : ℝ), g s) - ∫ s in (0 : ℝ)..t, g s := by
  unfold tailAntideriv
  by_cases ht : 0 ≤ t
  · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h0; by_cases hle : s ≤ t
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨h0, _⟩ | hgt)
        · exact h0
        · exact lt_of_le_of_lt ht hgt
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) :=
      Set.disjoint_left.2 fun s hs1 hs2 => not_lt.mpr hs1.2 hs2
    have hsplit : (∫ s in Set.Ioi (0 : ℝ), g s) =
        (∫ s in Set.Ioc (0 : ℝ) t, g s) + ∫ s in Set.Ioi t, g s := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn
    rw [intervalIntegral.integral_of_le ht]
    linarith
  · push Not at ht
    have hunion : Set.Ioi t = Set.Ioc t 0 ∪ Set.Ioi (0 : ℝ) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hgt; by_cases hle : s ≤ 0
        · exact Or.inl ⟨hgt, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨hgt, _⟩ | h0)
        · exact hgt
        · exact lt_trans ht h0
    have hdisj : Disjoint (Set.Ioc t (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.2 fun s hs1 hs2 => not_lt.mpr hs1.2 hs2
    have hsplit : (∫ s in Set.Ioi t, g s) =
        (∫ s in Set.Ioc t (0 : ℝ), g s) + ∫ s in Set.Ioi (0 : ℝ), g s := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]
    linarith

theorem hasDerivAt_tailAntideriv {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (t : ℝ) :
    HasDerivAt (tailAntideriv g) (-g t) t := by
  have heq : tailAntideriv g = fun x => (∫ s in Set.Ioi (0 : ℝ), g s) - ∫ s in (0 : ℝ)..x, g s :=
    funext (tailAntideriv_eq_sub hg_int)
  rw [heq]
  have hd : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  convert (hasDerivAt_const t (∫ s in Set.Ioi (0 : ℝ), g s)).sub hd using 1
  ring

theorem abs_tailAntideriv_le_inv_sq {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_zero : (∫ s : ℝ, g s) = 0) {C : ℝ} (_hC : 0 ≤ C)
    (hdecay : ∀ s : ℝ, s ≠ 0 → |g s| ≤ C / |s| ^ 3) {t : ℝ} (ht : t ≠ 0) :
    |tailAntideriv g t| ≤ (C / 2) / |t| ^ 2 := by
  unfold tailAntideriv
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · -- `t < 0`: use `∫_{Ioi t} g = -∫_{Iic t} g` since `∫ g = 0`!
    have hunion : Set.Iic t ∪ Set.Ioi t = Set.univ := by
      ext s; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact le_or_gt s t
    have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) :=
      Set.disjoint_left.2 fun s hs1 hs2 => not_lt.mpr hs1 hs2
    have hsum : (∫ s in Set.Iic t, g s) + (∫ s in Set.Ioi t, g s) = 0 := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
        hunion, setIntegral_univ]
      exact hg_zero
    have hneg_eq : (∫ s in Set.Ioi t, g s) = -(∫ s in Set.Iic t, g s) := by linarith
    rw [hneg_eq, abs_neg]
    have h1 : |∫ s in Set.Iic t, g s| ≤ ∫ s in Set.Iic t, |g s| :=
      abs_integral_le_integral_abs
    have hpos' : 0 < -t := neg_pos.mpr hneg
    -- Substitute `s = -u` to turn `∫_{Iic t} |g s|` into `∫_{Ioi (-t)} |g (-u)|`
    have hsub : (∫ s in Set.Iic t, |g s|) = ∫ u in Set.Ioi (-t), |g (-u)| := by
      rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Ici]
      have hcn := Measure.integral_comp_mul_left ((Set.Iic t).indicator fun s => |g s|) (-1)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hcn
      rw [← hcn]
      congr 1; ext u
      by_cases hu : -t ≤ u
      · rw [Set.indicator_of_mem (by change -u ≤ t; linarith), Set.indicator_of_mem (s := Set.Ici (-t)) hu]
      · rw [Set.indicator_of_notMem (by change ¬ (-u ≤ t); linarith), Set.indicator_of_notMem (s := Set.Ici (-t)) hu]
    have hdom : IntegrableOn (fun u : ℝ => C * u ^ (-3 : ℝ)) (Set.Ioi (-t)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos').const_mul C
    have hle : (∫ u in Set.Ioi (-t), |g (-u)|) ≤ ∫ u in Set.Ioi (-t), C * u ^ (-3 : ℝ) := by
      refine setIntegral_mono_ae_restrict ?_ hdom ?_
      · have hint_neg : Integrable (fun u => |g (-u)|) volume := (hg_int.abs).comp_neg
        exact hint_neg.integrableOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hup : 0 < u := lt_trans hpos' hu
        have hne : -u ≠ 0 := neg_ne_zero.mpr hup.ne'
        calc |g (-u)| ≤ C / |-u| ^ 3 := hdecay (-u) hne
          _ = C * u ^ (-3 : ℝ) := by
              rw [abs_neg, abs_of_pos hup, Real.rpow_neg hup.le,
                show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have heval : (∫ u in Set.Ioi (-t), C * u ^ (-3 : ℝ)) = (C / 2) / |t| ^ 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos']
      have hpow : (-t) ^ ((-3 : ℝ) + 1) = ((-t) ^ 2)⁻¹ := by
        have : (-3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hpos'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow, abs_of_neg hneg]; ring
    exact h1.trans (by rw [hsub]; exact hle.trans_eq heval)
  · -- `t > 0`
    have h1 : |∫ s in Set.Ioi t, g s| ≤ ∫ s in Set.Ioi t, |g s| :=
      abs_integral_le_integral_abs
    have hdom : IntegrableOn (fun s : ℝ => C * s ^ (-3 : ℝ)) (Set.Ioi t) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos).const_mul C
    have hle : (∫ s in Set.Ioi t, |g s|) ≤ ∫ s in Set.Ioi t, C * s ^ (-3 : ℝ) := by
      refine setIntegral_mono_ae_restrict hg_int.abs.integrableOn hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsp : 0 < s := lt_trans hpos hs
      calc |g s| ≤ C / |s| ^ 3 := hdecay s hsp.ne'
        _ = C * s ^ (-3 : ℝ) := by
            rw [abs_of_pos hsp, Real.rpow_neg hsp.le,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have heval : (∫ s in Set.Ioi t, C * s ^ (-3 : ℝ)) = (C / 2) / |t| ^ 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos]
      have hpow : t ^ ((-3 : ℝ) + 1) = (t ^ 2)⁻¹ := by
        have : (-3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow, abs_of_pos hpos]; ring
    exact h1.trans (hle.trans_eq heval)

theorem tendsto_tailAntideriv_atTop {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_zero : (∫ s : ℝ, g s) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ s : ℝ, s ≠ 0 → |g s| ≤ C / |s| ^ 3) :
    Tendsto (tailAntideriv g) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => (C / 2) / |t| ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun t : ℝ => |t| ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atTop_atTop)
    simpa using tendsto_const_nhds.div_atTop hsq
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact abs_tailAntideriv_le_inv_sq hg_int hg_zero hC hdecay ht.ne'

theorem tendsto_tailAntideriv_atBot {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_zero : (∫ s : ℝ, g s) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ s : ℝ, s ≠ 0 → |g s| ≤ C / |s| ^ 3) :
    Tendsto (tailAntideriv g) atBot (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => (C / 2) / |t| ^ 2) atBot (nhds 0) := by
    have hsq : Tendsto (fun t : ℝ => |t| ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atBot_atTop)
    simpa using tendsto_const_nhds.div_atTop hsq
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact abs_tailAntideriv_le_inv_sq hg_int hg_zero hC hdecay ht.ne

theorem integrable_tailAntideriv {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hg_zero : (∫ s : ℝ, g s) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ s : ℝ, s ≠ 0 → |g s| ≤ C / |s| ^ 3) :
    Integrable (tailAntideriv g) volume := by
  have hcont : Continuous (tailAntideriv g) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tailAntideriv hg_cont hg_int t).continuousAt
  have h1 : IntegrableOn (tailAntideriv g) (Set.Icc (-1 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (tailAntideriv g) (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (C / 2) * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C / 2)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs]
    calc |tailAntideriv g t| ≤ (C / 2) / |t| ^ 2 := abs_tailAntideriv_le_inv_sq hg_int hg_zero hC hdecay htp.ne'
      _ = (C / 2) * t ^ (-2 : ℝ) := by
          rw [abs_of_pos htp, Real.rpow_neg htp.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h3 : IntegrableOn (tailAntideriv g) (Set.Iio (-1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (C / 2) * (-t) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) volume := by
      have hpos_dom : IntegrableOn (fun u : ℝ => (C / 2) * u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C / 2)
      have hcomp := hpos_dom.comp_neg
      have hset : (-Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext t; simp [lt_neg]
      rw [hset] at hcomp
      exact hcomp
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have htn : t < 0 := lt_trans ht (by norm_num)
    rw [Real.norm_eq_abs]
    calc |tailAntideriv g t| ≤ (C / 2) / |t| ^ 2 := abs_tailAntideriv_le_inv_sq hg_int hg_zero hC hdecay htn.ne
      _ = (C / 2) * (-t) ^ (-2 : ℝ) := by
          rw [abs_of_neg htn, Real.rpow_neg (neg_pos.mpr htn).le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hunion : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases ha : t < -1
    · exact Or.inl ha
    · by_cases hb : t ≤ 1
      · exact Or.inr (Or.inl ⟨by linarith, hb⟩)
      · exact Or.inr (Or.inr (by linarith))
  rw [← integrableOn_univ, hunion]
  exact h3.union (h1.union h2)

/-- Derivative of `dyadicKernel`: `-(2π)⁻¹ ∫ ω * plateauF ω * sin (ω * t) dω`. -/
noncomputable def dyadicKernelDeriv (t : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ ω : ℝ, (ω * plateauF ω) * Real.sin (ω * t)

private theorem integrable_abs_mul_plateauF :
    Integrable (fun ω : ℝ => |ω * plateauF ω|) volume := by
  have hsupp : HasCompactSupport (fun ω : ℝ => |ω * plateauF ω|) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 / 4 : ℝ)) (b := 3 / 4))
      fun ω hω => by
        by_contra hnot
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        have habs : 3 / 4 ≤ |ω| := by
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hω (by dsimp only; rw [plateauF_eq_zero habs, mul_zero, abs_zero])
  exact ((continuous_id.mul continuous_plateauF).abs).integrable_of_hasCompactSupport hsupp

theorem hasDerivAt_dyadicKernel (t : ℝ) :
    HasDerivAt dyadicKernel (dyadicKernelDeriv t) t := by
  -- Differentiate `∫ ω, plateauF ω * cos (ω * t)` under the integral sign (compact support!).
  have hd_int : HasDerivAt (fun x : ℝ => ∫ ω : ℝ, plateauF ω * Real.cos (ω * x))
      (∫ ω : ℝ, -(ω * plateauF ω * Real.sin (ω * t))) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x ω => plateauF ω * Real.cos (ω * x))
      (F' := fun x ω => -(ω * plateauF ω * Real.sin (ω * x)))
      (bound := fun ω => |ω * plateauF ω|)
      (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun x =>
        (continuous_plateauF.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    · refine integrable_plateauF.abs.mono'
        ((continuous_plateauF.mul (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    · exact ((continuous_id.mul continuous_plateauF).mul
        (Real.continuous_sin.comp (continuous_id.mul continuous_const))).neg.aestronglyMeasurable
    · refine Eventually.of_forall fun ω x _ => ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · exact integrable_abs_mul_plateauF
    · refine Eventually.of_forall fun ω x _ => ?_
      have h := (((hasDerivAt_id' x).const_mul ω).cos).const_mul (plateauF ω)
      convert h using 1; ring
  have h1 := hd_int.const_mul (2 * Real.pi)⁻¹
  unfold dyadicKernel dyadicKernelDeriv
  convert h1 using 1
  rw [integral_neg]; ring

theorem continuous_dyadicKernelDeriv : Continuous dyadicKernelDeriv := by
  unfold dyadicKernelDeriv
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ω => |ω * plateauF ω|) ?_ ?_
    integrable_abs_mul_plateauF ?_
  · intro t
    exact ((continuous_id.mul continuous_plateauF).mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · refine Eventually.of_forall fun ω =>
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

theorem abs_dyadicKernelDeriv_le_inv_cube {t : ℝ} (ht : 1 ≤ |t|) :
    |dyadicKernelDeriv t| ≤ 1024 / (Real.pi * |t| ^ 3) := by
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  -- Differentiate the closed form on `{s | s ≠ 0}` and equate to `dyadicKernelDeriv t`!
  let closed : ℝ → ℝ := fun s =>
    (64 / (Real.pi * s ^ 3)) *
      (2 * Real.sin (5 * s / 8) - Real.sin (3 * s / 4) - Real.sin (s / 2))
  have hev : dyadicKernel =ᶠ[nhds t] closed := by
    filter_upwards [isOpen_ne.mem_nhds ht0] with s hs
    exact dyadicKernel_eq_closed_form hs
  have hd_closed : HasDerivAt closed
      ((-192 / (Real.pi * t ^ 4)) *
        (2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)) +
       (64 / (Real.pi * t ^ 3)) *
        ((5 / 4) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2))) t := by
    have hd1 : HasDerivAt (fun s : ℝ => 64 / (Real.pi * s ^ 3)) (-192 / (Real.pi * t ^ 4)) t := by
      have hp : HasDerivAt (fun s : ℝ => Real.pi * s ^ 3) (Real.pi * (3 * t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 3 t).const_mul Real.pi)
      have hinv := hp.inv (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 ht0))
      have hmul := hinv.const_mul (64 : ℝ)
      convert hmul using 1
      · ext s; simp only [Pi.inv_apply]; ring
      · field_simp [Real.pi_ne_zero, ht0]; ring
    have hd2 : HasDerivAt (fun s : ℝ => 2 * Real.sin (5 * s / 8) - Real.sin (3 * s / 4) - Real.sin (s / 2))
        ((5 / 4) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * Real.sin (5 * s / 8)) ((5 / 4) * Real.cos (5 * t / 8)) t := by
        have h := (((hasDerivAt_id' t).const_mul (5 : ℝ)).div_const (8 : ℝ)).sin.const_mul (2 : ℝ)
        convert h using 1; ring
      have hb : HasDerivAt (fun s : ℝ => Real.sin (3 * s / 4)) ((3 / 4) * Real.cos (3 * t / 4)) t := by
        have h := (((hasDerivAt_id' t).const_mul (3 : ℝ)).div_const (4 : ℝ)).sin
        convert h using 1; ring
      have hc : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) ((1 / 2) * Real.cos (t / 2)) t := by
        have h := ((hasDerivAt_id' t).div_const (2 : ℝ)).sin
        convert h using 1; ring
      exact (ha.sub hb).sub hc
    convert hd1.mul hd2 using 1
  have heq : dyadicKernelDeriv t =
      (-192 / (Real.pi * t ^ 4)) *
        (2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)) +
      (64 / (Real.pi * t ^ 3)) *
        ((5 / 4) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2)) :=
    (hasDerivAt_dyadicKernel t).unique (hd_closed.congr_of_eventuallyEq hev)
  rw [heq]
  have hsin : |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)| ≤ 4 := by
    calc |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)|
        ≤ |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4)| + |Real.sin (t / 2)| := abs_sub _ _
      _ ≤ (|2 * Real.sin (5 * t / 8)| + |Real.sin (3 * t / 4)|) + |Real.sin (t / 2)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = 2 * |Real.sin (5 * t / 8)| + |Real.sin (3 * t / 4)| + |Real.sin (t / 2)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 := by
          linarith [Real.abs_sin_le_one (5 * t / 8), Real.abs_sin_le_one (3 * t / 4),
            Real.abs_sin_le_one (t / 2)]
  have hcos : |(5 / 4 : ℝ) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2)| ≤ 4 := by
    calc |(5 / 4 : ℝ) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2)|
        ≤ |(5 / 4 : ℝ) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4)| + |(1 / 2 : ℝ) * Real.cos (t / 2)| :=
          abs_sub _ _
      _ ≤ (|(5 / 4 : ℝ) * Real.cos (5 * t / 8)| + |(3 / 4 : ℝ) * Real.cos (3 * t / 4)|) + |(1 / 2 : ℝ) * Real.cos (t / 2)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = (5 / 4) * |Real.cos (5 * t / 8)| + (3 / 4) * |Real.cos (3 * t / 4)| + (1 / 2) * |Real.cos (t / 2)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 4 := by
          linarith [Real.abs_cos_le_one (5 * t / 8), Real.abs_cos_le_one (3 * t / 4),
            Real.abs_cos_le_one (t / 2)]
  have habs_t4 : |t| ^ 3 ≤ |t| ^ 4 := by
    have : |t| ^ 3 * 1 ≤ |t| ^ 3 * |t| := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith [show |t| ^ 3 * |t| = |t| ^ 4 by ring]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : |(-192 / (Real.pi * t ^ 4)) * (2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2))| ≤
      768 / (Real.pi * |t| ^ 3) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 192), abs_mul,
      abs_of_pos hpi, abs_pow]
    calc 192 / (Real.pi * |t| ^ 4) * |2 * Real.sin (5 * t / 8) - Real.sin (3 * t / 4) - Real.sin (t / 2)|
        ≤ 192 / (Real.pi * |t| ^ 4) * 4 := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 768 / (Real.pi * |t| ^ 4) := by ring
      _ ≤ 768 / (Real.pi * |t| ^ 3) := by
          gcongr
  have h2 : |(64 / (Real.pi * t ^ 3)) * ((5 / 4) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2))| ≤
      256 / (Real.pi * |t| ^ 3) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_mul, abs_of_pos hpi, abs_pow]
    calc 64 / (Real.pi * |t| ^ 3) * |(5 / 4) * Real.cos (5 * t / 8) - (3 / 4) * Real.cos (3 * t / 4) - (1 / 2) * Real.cos (t / 2)|
        ≤ 64 / (Real.pi * |t| ^ 3) * 4 := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = 256 / (Real.pi * |t| ^ 3) := by ring
  calc |_ + _| ≤ _ + _ := abs_add_le _ _
    _ ≤ 768 / (Real.pi * |t| ^ 3) + 256 / (Real.pi * |t| ^ 3) := add_le_add h1 h2
    _ = 1024 / (Real.pi * |t| ^ 3) := by ring

theorem integrable_dyadicKernelDeriv : Integrable dyadicKernelDeriv volume := by
  have h1 : IntegrableOn dyadicKernelDeriv (Set.Icc (-1 : ℝ) 1) volume :=
    continuous_dyadicKernelDeriv.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn dyadicKernelDeriv (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (1024 / Real.pi) * t ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (1024 / Real.pi)
    refine hdom.mono' continuous_dyadicKernelDeriv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs]
    calc |dyadicKernelDeriv t| ≤ 1024 / (Real.pi * |t| ^ 3) :=
          abs_dyadicKernelDeriv_le_inv_cube (by rw [abs_of_pos htp]; exact ht.le)
      _ = (1024 / Real.pi) * t ^ (-3 : ℝ) := by
          rw [abs_of_pos htp, Real.rpow_neg htp.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h3 : IntegrableOn dyadicKernelDeriv (Set.Iio (-1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (1024 / Real.pi) * (-t) ^ (-3 : ℝ)) (Set.Iio (-1 : ℝ)) volume := by
      have hpos_dom : IntegrableOn (fun u : ℝ => (1024 / Real.pi) * u ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (1024 / Real.pi)
      have hcomp := hpos_dom.comp_neg
      have hset : (-Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext t; simp [lt_neg]
      rw [hset] at hcomp
      exact hcomp
    refine hdom.mono' continuous_dyadicKernelDeriv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have ht' : t < -1 := ht
    have htn : t < 0 := lt_trans ht' (by norm_num)
    rw [Real.norm_eq_abs]
    calc |dyadicKernelDeriv t| ≤ 1024 / (Real.pi * |t| ^ 3) :=
          abs_dyadicKernelDeriv_le_inv_cube (by rw [abs_of_neg htn]; linarith)
      _ = (1024 / Real.pi) * (-t) ^ (-3 : ℝ) := by
          rw [abs_of_neg htn, Real.rpow_neg (neg_pos.mpr htn).le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hunion : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases ha : t < -1
    · exact Or.inl ha
    · by_cases hb : t ≤ 1
      · exact Or.inr (Or.inl ⟨by linarith, hb⟩)
      · exact Or.inr (Or.inr (by linarith))
  rw [← integrableOn_univ, hunion]
  exact h3.union (h1.union h2)

theorem tendsto_dyadicKernel_atTop : Tendsto dyadicKernel atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => 256 / (Real.pi * |t| ^ 3)) atTop (nhds 0) := by
    have hc : Tendsto (fun t : ℝ => Real.pi * |t| ^ 3) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_abs_atTop_atTop)
    simpa using tendsto_const_nhds.div_atTop hc
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le_inv_cube ht.ne'

theorem tendsto_dyadicKernel_atBot : Tendsto dyadicKernel atBot (nhds 0) := by
  have heq : dyadicKernel = fun t => dyadicKernel (-t) := funext fun t => (dyadicKernel_even t).symm
  rw [heq]
  exact tendsto_dyadicKernel_atTop.comp tendsto_neg_atBot_atTop

/-- Rescaled dyadic kernel `φ_scale c t = c * dyadicKernel (c * t)` (`c > 0`). -/
noncomputable def scaledKernel (c : ℝ) (t : ℝ) : ℝ :=
  c * dyadicKernel (c * t)

theorem scaledKernel_even (c t : ℝ) : scaledKernel c (-t) = scaledKernel c t := by
  simp [scaledKernel, mul_neg, dyadicKernel_even]

theorem continuous_scaledKernel (c : ℝ) : Continuous (scaledKernel c) :=
  continuous_const.mul (continuous_dyadicKernel.comp (continuous_const.mul continuous_id))

theorem integrable_scaledKernel {c : ℝ} (hc : 0 < c) : Integrable (scaledKernel c) volume :=
  (integrable_dyadicKernel.comp_mul_left' hc.ne').const_mul c

theorem fourierReal_scaledKernel {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    fourierReal (scaledKernel c) ω = (plateauF (ω / c) : ℂ) := by
  unfold scaledKernel
  rw [fourierReal_rescale hc, fourierReal_dyadicKernel]

theorem integral_scaledKernel {c : ℝ} (hc : 0 < c) : (∫ t : ℝ, scaledKernel c t) = 1 := by
  have hf := fourierReal_scaledKernel hc 0
  unfold fourierReal at hf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_div] at hf
  rw [show (∫ t : ℝ, (scaledKernel c t : ℂ)) = ((∫ t : ℝ, scaledKernel c t : ℝ) : ℂ) from integral_ofReal,
    plateauF_eq_one (by norm_num)] at hf
  exact Complex.ofReal_injective hf

theorem abs_scaledKernel_le_inv_cube {c t : ℝ} (hc : 0 < c) (ht : t ≠ 0) :
    |scaledKernel c t| ≤ (256 / (Real.pi * c ^ 2)) / |t| ^ 3 := by
  unfold scaledKernel
  rw [abs_mul, abs_of_pos hc]
  have h1 := abs_dyadicKernel_le_inv_cube (mul_ne_zero hc.ne' ht)
  rw [abs_mul, abs_of_pos hc, mul_pow] at h1
  calc c * |dyadicKernel (c * t)| ≤ c * (256 / (Real.pi * (c ^ 3 * |t| ^ 3))) :=
        mul_le_mul_of_nonneg_left h1 hc.le
    _ = (256 / (Real.pi * c ^ 2)) / |t| ^ 3 := by
        field_simp [Real.pi_ne_zero, hc.ne', abs_ne_zero.mpr ht]

theorem l1_norm_scaledKernel {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, |scaledKernel c t|) = ∫ t : ℝ, |dyadicKernel t| :=
  l1_norm_rescale hc

/-- Constant `M₀ := ∫ |dyadicKernel t| dt ≥ 1`. -/
noncomputable def M0_dyadic : ℝ := ∫ t : ℝ, |dyadicKernel t|

theorem one_le_M0_dyadic : 1 ≤ M0_dyadic := by
  unfold M0_dyadic
  have h1 : (∫ t : ℝ, dyadicKernel t) = 1 := by
    simpa [scaledKernel] using integral_scaledKernel zero_lt_one
  calc (1 : ℝ) = |∫ t : ℝ, dyadicKernel t| := by rw [h1, abs_one]
    _ ≤ ∫ t : ℝ, |dyadicKernel t| := abs_integral_le_integral_abs

/-- Master dyadic shell antiderivative `ψ_*(t) = ∫_t^∞ (φ(s) - (1/2) φ(s/2)) ds`. -/
noncomputable def dyadicShellPsi (t : ℝ) : ℝ :=
  tailAntideriv (fun s => scaledKernel 1 s - scaledKernel (1 / 2) s) t

theorem dyadicShellPsi_props :
    (∀ t : ℝ, HasDerivAt dyadicShellPsi (-(scaledKernel 1 t - scaledKernel (1 / 2) t)) t) ∧
    Integrable dyadicShellPsi volume ∧
    Tendsto dyadicShellPsi atTop (nhds 0) ∧
    Tendsto dyadicShellPsi atBot (nhds 0) := by
  have hcont : Continuous (fun s => scaledKernel 1 s - scaledKernel (1 / 2) s) :=
    (continuous_scaledKernel 1).sub (continuous_scaledKernel (1 / 2))
  have hint : Integrable (fun s => scaledKernel 1 s - scaledKernel (1 / 2) s) volume :=
    (integrable_scaledKernel zero_lt_one).sub (integrable_scaledKernel (by norm_num))
  have hzero : (∫ s : ℝ, (scaledKernel 1 s - scaledKernel (1 / 2) s)) = 0 := by
    rw [integral_sub (integrable_scaledKernel zero_lt_one) (integrable_scaledKernel (by norm_num)),
      integral_scaledKernel zero_lt_one, integral_scaledKernel (by norm_num), sub_self]
  have hC : 0 ≤ 256 / (Real.pi * 1 ^ 2) + 256 / (Real.pi * (1 / 2 : ℝ) ^ 2) := by positivity
  have hdecay : ∀ s : ℝ, s ≠ 0 →
      |scaledKernel 1 s - scaledKernel (1 / 2) s| ≤
        (256 / (Real.pi * 1 ^ 2) + 256 / (Real.pi * (1 / 2 : ℝ) ^ 2)) / |s| ^ 3 := by
    intro s hs
    calc |scaledKernel 1 s - scaledKernel (1 / 2) s|
        ≤ |scaledKernel 1 s| + |scaledKernel (1 / 2) s| := abs_sub _ _
      _ ≤ (256 / (Real.pi * 1 ^ 2)) / |s| ^ 3 + (256 / (Real.pi * (1 / 2 : ℝ) ^ 2)) / |s| ^ 3 :=
          add_le_add (abs_scaledKernel_le_inv_cube zero_lt_one hs)
            (abs_scaledKernel_le_inv_cube (by norm_num) hs)
      _ = _ := by ring
  exact ⟨fun t => hasDerivAt_tailAntideriv hcont hint t,
    integrable_tailAntideriv hcont hint hzero hC hdecay,
    tendsto_tailAntideriv_atTop hint hzero hC hdecay,
    tendsto_tailAntideriv_atBot hint hzero hC hdecay⟩

/-- `L_* := ∫ |dyadicShellPsi t| dt ≥ 0`. -/
noncomputable def Lstar_dyadic : ℝ := ∫ t : ℝ, |dyadicShellPsi t|

/-- Initial cutoff antiderivative `h_0(a)(t) = ∫_t^∞ (scaledKernel 4 s - scaledKernel a s) ds`. -/
noncomputable def dyadicH0 (a : ℝ) (t : ℝ) : ℝ :=
  tailAntideriv (fun s => scaledKernel 4 s - scaledKernel a s) t

theorem dyadicH0_props {a : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, HasDerivAt (dyadicH0 a) (-(scaledKernel 4 t - scaledKernel a t)) t) ∧
    Integrable (dyadicH0 a) volume ∧
    Tendsto (dyadicH0 a) atTop (nhds 0) ∧
    Tendsto (dyadicH0 a) atBot (nhds 0) := by
  have hcont : Continuous (fun s => scaledKernel 4 s - scaledKernel a s) :=
    (continuous_scaledKernel 4).sub (continuous_scaledKernel a)
  have hint : Integrable (fun s => scaledKernel 4 s - scaledKernel a s) volume :=
    (integrable_scaledKernel (by norm_num)).sub (integrable_scaledKernel ha)
  have hzero : (∫ s : ℝ, (scaledKernel 4 s - scaledKernel a s)) = 0 := by
    rw [integral_sub (integrable_scaledKernel (by norm_num)) (integrable_scaledKernel ha),
      integral_scaledKernel (by norm_num), integral_scaledKernel ha, sub_self]
  have hC : 0 ≤ 256 / (Real.pi * 4 ^ 2) + 256 / (Real.pi * a ^ 2) := by positivity
  have hdecay : ∀ s : ℝ, s ≠ 0 →
      |scaledKernel 4 s - scaledKernel a s| ≤
        (256 / (Real.pi * 4 ^ 2) + 256 / (Real.pi * a ^ 2)) / |s| ^ 3 := by
    intro s hs
    calc |scaledKernel 4 s - scaledKernel a s|
        ≤ |scaledKernel 4 s| + |scaledKernel a s| := abs_sub _ _
      _ ≤ (256 / (Real.pi * 4 ^ 2)) / |s| ^ 3 + (256 / (Real.pi * a ^ 2)) / |s| ^ 3 :=
          add_le_add (abs_scaledKernel_le_inv_cube (by norm_num) hs)
            (abs_scaledKernel_le_inv_cube ha hs)
      _ = _ := by ring
  exact ⟨fun t => hasDerivAt_tailAntideriv hcont hint t,
    integrable_tailAntideriv hcont hint hzero hC hdecay,
    tendsto_tailAntideriv_atTop hint hzero hC hdecay,
    tendsto_tailAntideriv_atBot hint hzero hC hdecay⟩

/-- Dyadic scale `a_n = 2⁻ⁿ a`. -/
noncomputable def dyadicScale (a : ℝ) (n : ℕ) : ℝ := a / (2 : ℝ) ^ n

theorem dyadicScale_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < dyadicScale a n := by
  unfold dyadicScale; positivity

theorem dyadicScale_succ (a : ℝ) (n : ℕ) : dyadicScale a (n + 1) = dyadicScale a n / 2 := by
  unfold dyadicScale; rw [pow_succ]; ring

/-- Dyadic inverse kernel `h_n(t) = h_0(t) + ∑_{k=0}^{n-1} ψ_*(a_k t)`. -/
noncomputable def dyadicHn (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  dyadicH0 a t + ∑ k ∈ Finset.range n, dyadicShellPsi (dyadicScale a k * t)

/-- Telescoping identity & `O(2ⁿ)` `L¹` bound for `dyadicHn`:
when `‖K‖ = 1` and `IsExpSkewHermitian K`, `K (bochnerGroupConv K (dyadicHn a n) w) = w - Φ_{φ_n} w`
and `‖bochnerGroupConv K (dyadicHn a n) w‖ ≤ C_H(a) * 2^n * ‖w‖`! -/
theorem dyadicHn_right_inverse_and_bound
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hPW : PaleyWienerBoundedGroupIdentity.{u})
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K) (hK_norm : ‖K‖ = 1)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let C_H : ℝ := (∫ t : ℝ, |dyadicH0 a t|) + Lstar_dyadic / a
    Integrable (dyadicHn a n) volume ∧
    (∫ t : ℝ, |dyadicHn a n t|) ≤ C_H * (2 : ℝ) ^ n ∧
    ∀ w : W, K (bochnerGroupConv K (dyadicHn a n) w) =
      w - bochnerGroupConv K (scaledKernel (dyadicScale a n)) w := by
  intro C_H
  obtain ⟨hd0, hint0, htop0, hbot0⟩ := dyadicH0_props ha
  obtain ⟨hdψ, hintψ, htopψ, hbotψ⟩ := dyadicShellPsi_props
  have hterm_int : ∀ k : ℕ, Integrable (fun t : ℝ => dyadicShellPsi (dyadicScale a k * t)) volume :=
    fun k => hintψ.comp_mul_left' (dyadicScale_pos ha k).ne'
  have hsum_int : Integrable (fun t : ℝ => ∑ k ∈ Finset.range n, dyadicShellPsi (dyadicScale a k * t)) volume :=
    integrable_finsetSum _ fun k _ => hterm_int k
  have hHn_int : Integrable (dyadicHn a n) volume := hint0.add hsum_int
  -- `L¹` norm bound: `∫ |h_n| ≤ ∫ |h_0| + ∑_{k=0}^{n-1} (L_* / a_k) ≤ C_H * 2^n`
  have hL1 : (∫ t : ℝ, |dyadicHn a n t|) ≤ C_H * (2 : ℝ) ^ n := by
    have htri : ∀ t : ℝ, |dyadicHn a n t| ≤
        |dyadicH0 a t| + ∑ k ∈ Finset.range n, |dyadicShellPsi (dyadicScale a k * t)| := fun t => by
      unfold dyadicHn
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have hmono : (∫ t : ℝ, |dyadicHn a n t|) ≤
        (∫ t : ℝ, |dyadicH0 a t|) + ∑ k ∈ Finset.range n, ∫ t : ℝ, |dyadicShellPsi (dyadicScale a k * t)| := by
      have h1 : (∫ t : ℝ, |dyadicHn a n t|) ≤
          ∫ t : ℝ, (|dyadicH0 a t| + ∑ k ∈ Finset.range n, |dyadicShellPsi (dyadicScale a k * t)|) := by
        refine integral_mono hHn_int.abs (hint0.abs.add (integrable_finsetSum _ fun k _ => (hterm_int k).abs)) htri
      rw [integral_add hint0.abs (integrable_finsetSum _ fun k _ => (hterm_int k).abs),
        integral_finsetSum _ fun k _ => (hterm_int k).abs] at h1
      exact h1
    have hterm_l1 : ∀ k : ℕ, (∫ t : ℝ, |dyadicShellPsi (dyadicScale a k * t)|) =
        (Lstar_dyadic / a) * (2 : ℝ) ^ k := fun k => by
      rw [Measure.integral_comp_mul_left (fun s => |dyadicShellPsi s|) (dyadicScale a k),
        abs_of_pos (inv_pos.mpr (dyadicScale_pos ha k)), smul_eq_mul]
      unfold dyadicScale Lstar_dyadic
      field_simp [ha.ne']
    simp_rw [hterm_l1] at hmono
    have hgeom : (∑ k ∈ Finset.range n, (Lstar_dyadic / a) * (2 : ℝ) ^ k) =
        (Lstar_dyadic / a) * ((2 : ℝ) ^ n - 1) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n
      linarith
    rw [hgeom] at hmono
    have h0_nn : 0 ≤ ∫ t : ℝ, |dyadicH0 a t| := integral_nonneg fun _ => abs_nonneg _
    have hL_nn : 0 ≤ Lstar_dyadic / a := div_nonneg (integral_nonneg fun _ => abs_nonneg _) ha.le
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc (∫ t : ℝ, |dyadicHn a n t|)
        ≤ (∫ t : ℝ, |dyadicH0 a t|) + (Lstar_dyadic / a) * ((2 : ℝ) ^ n - 1) := hmono
      _ ≤ (∫ t : ℝ, |dyadicH0 a t|) * (2 : ℝ) ^ n + (Lstar_dyadic / a) * (2 : ℝ) ^ n := by
          nlinarith
      _ = C_H * (2 : ℝ) ^ n := by ring
  -- Right-inverse telescoping: `K (Φ_{h_n} w) = w - Φ_{φ_n} w`!
  have hinv : ∀ w : W, K (bochnerGroupConv K (dyadicHn a n) w) =
      w - bochnerGroupConv K (scaledKernel (dyadicScale a n)) w := by
    intro w
    -- Step A: `bochnerGroupConv K (scaledKernel 4) w = w` via `PaleyWienerBoundedGroupIdentity`!
    have hId : bochnerGroupConv K (scaledKernel 4) w = w := by
      refine hPW W K hK (scaledKernel 4) (integrable_scaledKernel (by norm_num)) ⟨1, zero_lt_one, ?_⟩ w
      intro ω hω
      rw [fourierReal_scaledKernel (by norm_num)]
      have habs : |ω / 4| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), hK_norm] at *
        linarith
      rw [plateauF_eq_one habs]; norm_num
    -- Step B: `K (Φ_{h_0} w) = w - Φ_{φ_0} w`
    have hK0 : K (bochnerGroupConv K (dyadicH0 a) w) =
        w - bochnerGroupConv K (scaledKernel a) w := by
      rw [apply_bochnerGroupConv_eq_neg_deriv hK hd0 hint0
        ((integrable_scaledKernel (by norm_num)).sub (integrable_scaledKernel ha)).neg htop0 hbot0 w]
      have hneg : (fun t => -(-(scaledKernel 4 t - scaledKernel a t))) =
          fun t => scaledKernel 4 t - scaledKernel a t := by ext t; ring
      rw [hneg, bochnerGroupConv_sub_kernel hK (integrable_scaledKernel (by norm_num)) (integrable_scaledKernel ha) w, hId]
    -- Step C: For each `k`, `K (Φ_{ψ_*(a_k ·)} w) = Φ_{φ_k} w - Φ_{φ_{k+1}} w`!
    have hKk : ∀ k : ℕ,
        K (bochnerGroupConv K (fun t => dyadicShellPsi (dyadicScale a k * t)) w) =
          bochnerGroupConv K (scaledKernel (dyadicScale a k)) w -
          bochnerGroupConv K (scaledKernel (dyadicScale a (k + 1))) w := by
      intro k
      have hak := dyadicScale_pos ha k
      have hdk : ∀ t : ℝ, HasDerivAt (fun s => dyadicShellPsi (dyadicScale a k * s))
          (-(scaledKernel (dyadicScale a k) t - scaledKernel (dyadicScale a (k + 1)) t)) t := by
        intro t
        have hcomp := (hdψ (dyadicScale a k * t)).comp t ((hasDerivAt_id' t).const_mul (dyadicScale a k))
        refine hcomp.congr_deriv ?_
        unfold scaledKernel
        rw [dyadicScale_succ]
        have harg : (1 / 2 : ℝ) * (dyadicScale a k * t) = dyadicScale a k / 2 * t := by ring
        rw [harg]; ring
      have hint_dk : Integrable (fun t => -(scaledKernel (dyadicScale a k) t - scaledKernel (dyadicScale a (k + 1)) t)) volume :=
        ((integrable_scaledKernel hak).sub (integrable_scaledKernel (dyadicScale_pos ha (k + 1)))).neg
      have htop_k : Tendsto (fun t => dyadicShellPsi (dyadicScale a k * t)) atTop (nhds 0) :=
        htopψ.comp (Tendsto.const_mul_atTop hak tendsto_id)
      have hbot_k : Tendsto (fun t => dyadicShellPsi (dyadicScale a k * t)) atBot (nhds 0) :=
        hbotψ.comp (Tendsto.const_mul_atBot hak tendsto_id)
      rw [apply_bochnerGroupConv_eq_neg_deriv hK hdk (hterm_int k) hint_dk htop_k hbot_k w]
      have hneg : (fun t => -(-(scaledKernel (dyadicScale a k) t - scaledKernel (dyadicScale a (k + 1)) t))) =
          fun t => scaledKernel (dyadicScale a k) t - scaledKernel (dyadicScale a (k + 1)) t := by
        ext t; ring
      rw [hneg, bochnerGroupConv_sub_kernel hK (integrable_scaledKernel hak)
        (integrable_scaledKernel (dyadicScale_pos ha (k + 1))) w]
    -- Step D: Telescope the sum!
    have hsplit : bochnerGroupConv K (dyadicHn a n) w =
        bochnerGroupConv K (dyadicH0 a) w +
        ∑ k ∈ Finset.range n, bochnerGroupConv K (fun t => dyadicShellPsi (dyadicScale a k * t)) w := by
      unfold dyadicHn
      rw [bochnerGroupConv_add_kernel hK hint0 hsum_int w]
      congr 1
      unfold bochnerGroupConv
      simp_rw [Finset.sum_smul]
      exact integral_finsetSum _ fun k _ => integrable_exp_smul hK (hterm_int k) w
    rw [hsplit, map_add, map_sum, hK0]
    simp_rw [hKk]
    have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N,
        (bochnerGroupConv K (scaledKernel (dyadicScale a k)) w -
         bochnerGroupConv K (scaledKernel (dyadicScale a (k + 1))) w)) =
        bochnerGroupConv K (scaledKernel (dyadicScale a 0)) w -
        bochnerGroupConv K (scaledKernel (dyadicScale a N)) w := by
      intro N; induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; abel
    rw [htele n]
    have ha0 : dyadicScale a 0 = a := by simp [dyadicScale]
    rw [ha0]; abel
  exact ⟨hHn_int, hL1, hinv⟩

/-- Annihilation identity: `Φ_{φ_{n+1}} (w - Φ_{φ_n} w) = 0` (and more generally, if `c₁ ≤ c₂ / 2`,
`Φ_{scaledKernel c₁} (w - Φ_{scaledKernel c₂} w) = 0`). -/
theorem bochnerGroupConv_annihilate_sub
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hPW : PaleyWienerBoundedGroupIdentity.{u})
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K) (hK_norm : ‖K‖ = 1)
    {η : ℝ → ℝ} (hη : Integrable η volume)
    {c : ℝ} (hc : 0 < c)
    (hsupp : ∀ ω : ℝ, c / 2 < |ω| → fourierReal η ω = 0) (w : W) :
    bochnerGroupConv K η (w - bochnerGroupConv K (scaledKernel c) w) = 0 := by
  have h1 : bochnerGroupConv K η (w - bochnerGroupConv K (scaledKernel c) w) =
      bochnerGroupConv K (fun t => η t - convL1 η (scaledKernel c) t) w := by
    rw [show bochnerGroupConv K η (w - bochnerGroupConv K (scaledKernel c) w) =
      bochnerGroupConv K η w - bochnerGroupConv K η (bochnerGroupConv K (scaledKernel c) w) from by
        change groupConvCLM hK hη (w - bochnerGroupConv K (scaledKernel c) w) = _
        rw [map_sub]; rfl]
    rw [bochnerGroupConv_comp hK hη (integrable_scaledKernel hc) w,
      bochnerGroupConv_sub_kernel hK hη (integrable_convL1 hη (integrable_scaledKernel hc)) w]
  rw [h1]
  refine bochnerGroupConv_eq_zero_of_fourier_zero hPW hK
    (integrable_scaledKernel (by norm_num : (0 : ℝ) < 4))
    (hη.sub (integrable_convL1 hη (integrable_scaledKernel hc)))
    zero_lt_one ?_ ?_ w
  · intro ω hω
    rw [fourierReal_scaledKernel (by norm_num)]
    have habs : |ω / 4| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), hK_norm] at *
      linarith
    rw [plateauF_eq_one habs]; norm_num
  · intro ω _
    -- `fourierReal (η - η ⋆ φ_c) ω = fourierReal η ω * (1 - plateauF (ω / c)) = 0`!
    have hdiff : fourierReal (fun t => η t - convL1 η (scaledKernel c) t) ω =
        fourierReal η ω - fourierReal (convL1 η (scaledKernel c)) ω := by
      unfold fourierReal
      have hi : ∀ {f : ℝ → ℝ}, Integrable f volume →
          Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)) volume := by
        intro f hf
        have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        refine hf.norm.mono' (hcont.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real]
        have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
      simp_rw [Complex.ofReal_sub, mul_sub]
      exact integral_sub (hi hη) (hi (integrable_convL1 hη (integrable_scaledKernel hc)))
    change fourierReal (fun t => η t - convL1 η (scaledKernel c) t) ω = 0
    rw [hdiff, fourierReal_convL1 hη (integrable_scaledKernel hc), fourierReal_scaledKernel hc]
    by_cases hωc : |ω| ≤ c / 2
    · have habs : |ω / c| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; linarith
      rw [plateauF_eq_one habs]; simp
    · push Not at hωc
      rw [hsupp ω hωc]; simp

end DyadicKernels

/-! ## 3. Adjoint-Action Invariance and Constant-`ε₀` Dyadic Contraction -/

section DyadicContraction

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Derivative of `t ↦ exp(t • A)` in any complete real Banach algebra is `A * exp(t • A)`
(and also `exp(t • A) * A`). -/
theorem hasDerivAt_exp_smul_alg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (K : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K)) (K * NormedSpace.exp (t • K)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomm : ∀ d : ℝ, NormedSpace.exp ((t + d) • K) =
      NormedSpace.exp (d • K) * NormedSpace.exp (t • K) := fun d => by
    rw [add_smul, add_comm, exp_add_of_commute_alg (𝕂 := ℝ) (by
      rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm])]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set M := ‖NormedSpace.exp (t • K)‖
  have hC : 0 < ‖K‖ ^ 2 * Real.exp ‖K‖ * M + 1 := by positivity
  refine Filter.eventually_iff_exists_mem.2
    ⟨Metric.ball (0 : ℝ) (min 1 (ε / (‖K‖ ^ 2 * Real.exp ‖K‖ * M + 1))) ∩ {(0 : ℝ)}ᶜ,
     Filter.inter_mem
       (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min zero_lt_one (div_pos hε hC))))
       self_mem_nhdsWithin, fun d hd => ?_⟩
  rcases hd with ⟨hdball, hd0⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hd0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hdball
  have hd1 : |d| < 1 := lt_of_lt_of_le hdball (min_le_left _ _)
  have hd2 : |d| < ε / (‖K‖ ^ 2 * Real.exp ‖K‖ * M + 1) := lt_of_lt_of_le hdball (min_le_right _ _)
  rw [dist_eq_norm, hcomm d]
  have hdiff : d⁻¹ • (NormedSpace.exp (d • K) * NormedSpace.exp (t • K) - NormedSpace.exp (t • K)) -
      K * NormedSpace.exp (t • K) =
      d⁻¹ • ((NormedSpace.exp (d • K) - 1 - d • K) * NormedSpace.exp (t • K)) := by
    conv_rhs =>
      rw [sub_mul, sub_mul, one_mul, smul_mul_assoc, smul_sub, smul_smul,
        inv_mul_cancel₀ hd0, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
  have htail := norm_exp_sub_one_sub_le_alg (d • K)
  rw [norm_smul, Real.norm_eq_abs] at htail
  have hexp_le : Real.exp (|d| * ‖K‖) ≤ Real.exp ‖K‖ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg K) hd1.le)
  have hbound : |d|⁻¹ * ‖(NormedSpace.exp (d • K) - 1 - d • K) * NormedSpace.exp (t • K)‖ ≤
      |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * M) := by
    have h1 := norm_mul_le (NormedSpace.exp (d • K) - 1 - d • K) (NormedSpace.exp (t • K))
    calc |d|⁻¹ * ‖(NormedSpace.exp (d • K) - 1 - d • K) * NormedSpace.exp (t • K)‖
        ≤ |d|⁻¹ * ((|d| * ‖K‖) ^ 2 * Real.exp (|d| * ‖K‖) * M) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right htail (norm_nonneg _))) (by positivity)
      _ ≤ |d|⁻¹ * ((|d| * ‖K‖) ^ 2 * Real.exp ‖K‖ * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg _))
            (by positivity)
      _ = |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * M) := by
          have habs : |d| ≠ 0 := abs_ne_zero.mpr hd0
          field_simp [habs]
  have hlt : |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * M) < ε := by
    have h3 : |d| * (‖K‖ ^ 2 * Real.exp ‖K‖ * M + 1) < ε := (lt_div_iff₀ hC).mp hd2
    nlinarith [abs_nonneg d]
  exact hbound.trans_lt hlt

theorem exp_smul_comm_self {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (K : A) (t : ℝ) :
    K * NormedSpace.exp (t • K) = NormedSpace.exp (t • K) * K := by
  have h1 := BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • K)
  rw [h1]
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => max 1 ‖(1 : A)‖ * (‖t • K‖ ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial ‖t • K‖).mul_left (max 1 ‖(1 : A)‖)) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    cases n with
    | zero => simp
    | succ m =>
      calc ((m + 1).factorial : ℝ)⁻¹ * ‖(t • K) ^ (m + 1)‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * ‖t • K‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' (t • K) (Nat.succ_pos m)) (by positivity)
        _ ≤ max 1 ‖(1 : A)‖ * (((m + 1).factorial : ℝ)⁻¹ * ‖t • K‖ ^ (m + 1)) :=
            le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
  have hL : K * ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n =
      ∑' n : ℕ, K * (((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) :=
    (ContinuousLinearMap.mul ℝ A K).map_tsum hsumm
  have hR : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) * K =
      ∑' n : ℕ, (((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) * K :=
    ((ContinuousLinearMap.mul ℝ A).flip K).map_tsum hsumm
  rw [hL, hR]
  congr 1; ext n
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc,
      show K * (t • K) = (t • K) * K by rw [mul_smul_comm, smul_mul_assoc],
      mul_assoc, ih, ← mul_assoc]

/-- Any norm-closed real Lie subalgebra `g` is invariant under `S ↦ exp(t K) * S * exp(-t K)`
for `K, S ∈ g`. -/
theorem conj_exp_mem_of_isNormClosedLieSubalgebra
    {g : Set (W →L[ℝ] W)} (hg : IsNormClosedLieSubalgebra g)
    {K S : W →L[ℝ] W} (hK : K ∈ g) (hS : S ∈ g) (t : ℝ) :
    NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K) ∈ g :=
  conjCLM_mem_of_lieSubalgebra hg hK hS t

/-- Any Bochner integral of an integrable curve in a closed `ℝ`-subspace `g` lies in `g`. -/
theorem integral_mem_of_isNormClosedLieSubalgebra
    {g : Set (W →L[ℝ] W)} (hg : IsNormClosedLieSubalgebra g)
    {F : ℝ → (W →L[ℝ] W)} (hF_int : Integrable F volume) (hF_mem : ∀ t : ℝ, F t ∈ g) :
    (∫ t : ℝ, F t) ∈ g := by
  let gSub : Submodule ℝ (W →L[ℝ] W) :=
    { carrier := g
      add_mem' := fun ha hb => hg.2.2.1 _ ha _ hb
      zero_mem' := hg.2.1
      smul_mem' := fun c _ ha => hg.2.2.2.1 c _ ha }
  by_contra hnot
  obtain ⟨φ, u, hφ_lt, hφ_gt⟩ :=
    geometric_hahn_banach_closed_point gSub.convex hg.1 hnot
  have hφ_zero : ∀ v ∈ g, φ v = 0 := by
    intro v hv
    by_contra hne
    have hmem : ((u + 1) / φ v) • v ∈ gSub := gSub.smul_mem ((u + 1) / φ v) hv
    have hlt := hφ_lt _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  have hu_pos : 0 < u := by
    have h0 := hφ_lt 0 gSub.zero_mem
    rwa [map_zero] at h0
  have hzero : φ (∫ t : ℝ, F t) = 0 := by
    rw [← φ.integral_comp_comm hF_int]
    have heq : (fun t => φ (F t)) = fun _ => (0 : ℝ) := funext fun t => hφ_zero _ (hF_mem t)
    rw [heq, integral_zero]
  linarith

theorem bochnerAdConv_mem
    {g : Set (W →L[ℝ] W)} (hg : IsNormClosedLieSubalgebra g)
    {K S : W →L[ℝ] W} (hK : K ∈ g) (hK_skew : IsExpSkewHermitian K) (hS : S ∈ g)
    {f : ℝ → ℝ} (hf : Integrable f volume) :
    bochnerAdConv K f S ∈ g := by
  unfold bochnerAdConv
  refine integral_mem_of_isNormClosedLieSubalgebra hg (integrable_ad_exp_smul hK_skew hf S) fun t => ?_
  exact hg.2.2.2.1 (f t) _ (conj_exp_mem_of_isNormClosedLieSubalgebra hg hK hS t)

/-- If `K y = 0`, then `exp(t K) y = y` for all `t : ℝ`. -/
theorem exp_smul_eq_self_of_apply_eq_zero {K : W →L[ℝ] W} {y : W} (hy : K y = 0) (t : ℝ) :
    NormedSpace.exp (t • K) y = y := by
  have hpow : ∀ n : ℕ, ((t • K) ^ (n + 1)) y = 0 := by
    intro n
    induction n with
    | zero => simp [hy]
    | succ m _ =>
      rw [pow_succ]
      change ((t • K) ^ (m + 1)) ((t • K) y) = 0
      rw [smul_apply, hy, smul_zero, map_zero]
  have h1 := BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • K)
  have hsumm_op : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖t • K‖ ^ n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖t • K‖) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (by positivity)
  have hev : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) y =
      ∑' n : ℕ, (((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) y :=
    (ContinuousLinearMap.apply ℝ W y).map_tsum hsumm_op
  rw [h1, hev]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change ((m + 1).factorial : ℝ)⁻¹ • (((t • K) ^ (m + 1)) y) = 0
    rw [hpow m, smul_zero]

/-- On any `y ∈ ker K`, `(bochnerAdConv K f S) y = bochnerGroupConv K f (S y)`. -/
theorem bochnerAdConv_apply_of_ker {K S : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {f : ℝ → ℝ} (hf : Integrable f volume) {y : W} (hy : K y = 0) :
    bochnerAdConv K f S y = bochnerGroupConv K f (S y) := by
  unfold bochnerAdConv bochnerGroupConv
  have hev : (∫ t : ℝ, f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) y =
      ∫ t : ℝ, (f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) y :=
    ((ContinuousLinearMap.apply ℝ W y).integral_comp_comm (integrable_ad_exp_smul hK hf S)).symm
  rw [hev]
  congr 1; ext t
  change f t • (NormedSpace.exp (t • K) (S (NormedSpace.exp ((-t) • K) y))) =
    f t • NormedSpace.exp (t • K) (S y)
  rw [exp_smul_eq_self_of_apply_eq_zero hy (-t)]

/-- If `P_N` is the norm-1 projection onto `N = ⋂ ker K'` along `R = ‾∑ ran K'`, then
`P_N (exp(t K) w) = P_N w` for all `K ∈ isotropySet g x₀`, `t : ℝ`, `w : W`. -/
theorem proj_exp_eq_proj {PN K : W →L[ℝ] W}
    (hPN_K : ∀ w : W, PN (K w) = 0) (t : ℝ) (w : W) :
    PN (NormedSpace.exp (t • K) w) = PN w := by
  have hpow : ∀ n : ℕ, PN (((t • K) ^ (n + 1)) w) = 0 := by
    intro n
    rw [pow_succ']
    change PN (t • K (((t • K) ^ n) w)) = 0
    rw [map_smul, hPN_K, smul_zero]
  have h1 := BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • K)
  have hsumm_op : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖t • K‖ ^ n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖t • K‖) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (by positivity)
  have hev : PN ((∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) w) =
      ∑' n : ℕ, PN ((((n.factorial : ℝ)⁻¹ : ℝ) • (t • K) ^ n) w) :=
    (PN.comp (ContinuousLinearMap.apply ℝ W w)).map_tsum hsumm_op
  rw [h1, hev]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change PN (((m + 1).factorial : ℝ)⁻¹ • (((t • K) ^ (m + 1)) w)) = 0
    rw [map_smul, hpow m, smul_zero]

/-- If `P_N ∘ K = 0` and `∫ f = 1`, then `P_N (bochnerGroupConv K f w) = P_N w`, so
`P_N (w - bochnerGroupConv K f w) = 0` (i.e. `P_n(W) ⊆ ker P_N = R`). -/
theorem proj_bochnerGroupConv_eq_smul {PN K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    (hPN_K : ∀ w : W, PN (K w) = 0) {f : ℝ → ℝ} (hf : Integrable f volume) (w : W) :
    PN (bochnerGroupConv K f w) = (∫ t : ℝ, f t) • PN w := by
  unfold bochnerGroupConv
  rw [← PN.integral_comp_comm (integrable_exp_smul hK hf w)]
  have heq : (fun t : ℝ => PN (f t • NormedSpace.exp (t • K) w)) = fun t => f t • PN w := by
    ext t; rw [map_smul, proj_exp_eq_proj hPN_K t w]
  rw [heq, integral_smul_const]

/-- For even `f` with `P_N ∘ K = 0`, `P_N (bochnerAdConv K f S w) = P_N (S (bochnerGroupConv K f w))`. -/
theorem proj_bochnerAdConv_eq_of_even {PN K S : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    (hPN_K : ∀ w : W, PN (K w) = 0) {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ t : ℝ, f (-t) = f t) (w : W) :
    PN (bochnerAdConv K f S w) = PN (S (bochnerGroupConv K f w)) := by
  unfold bochnerAdConv bochnerGroupConv
  have hev : PN ((∫ t : ℝ, f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) w) =
      ∫ t : ℝ, PN ((f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) w) :=
    ((PN.comp (ContinuousLinearMap.apply ℝ W w)).integral_comp_comm (integrable_ad_exp_smul hK hf S)).symm
  rw [hev]
  have h1 : (fun t : ℝ => PN ((f t • (NormedSpace.exp (t • K) * S * NormedSpace.exp ((-t) • K))) w)) =
      fun t => PN (S (f t • NormedSpace.exp ((-t) • K) w)) := by
    ext t
    change PN (f t • NormedSpace.exp (t • K) (S (NormedSpace.exp ((-t) • K) w))) = _
    rw [map_smul, proj_exp_eq_proj hPN_K t, ← map_smul, ← map_smul]
  rw [h1]
  have hint_neg : Integrable (fun t : ℝ => f t • NormedSpace.exp ((-t) • K) w) volume := by
    have hcomp := (integrable_exp_smul hK hf w).comp_neg
    exact hcomp.congr (Eventually.of_forall fun t => by dsimp only; rw [heven t])
  rw [show (∫ t : ℝ, PN (S (f t • NormedSpace.exp ((-t) • K) w))) =
        ∫ t : ℝ, (PN.comp S) (f t • NormedSpace.exp ((-t) • K) w) from rfl,
      (PN.comp S).integral_comp_comm hint_neg]
  change PN (S (∫ t : ℝ, f t • NormedSpace.exp ((-t) • K) w)) =
    PN (S (∫ t : ℝ, f t • NormedSpace.exp (t • K) w))
  congr 1; congr 1
  have hsub := Measure.integral_comp_mul_left (fun t : ℝ => f t • NormedSpace.exp (t • K) w) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hsub
  have hfun : (fun t : ℝ => f (-t) • NormedSpace.exp ((-t) • K) w) =
      fun t => f t • NormedSpace.exp ((-t) • K) w := by
    ext t; rw [heven t]
  rw [hfun] at hsub
  exact hsub

/-- **Part I Theorem 1, Step 3 (Constant-`ε₀` Dyadic Contraction):**
Under the leaf-invariance regime (`K ∈ g` with `‖K‖ = 1`, `K|_N = 0`, `PN ∘ K = 0`, `G` microtransitive
normalizing `g`), for every `a > 0` there is a UNIFORM constant `C(a) > 0` such that for EVERY
unit vector `y ∈ N` and EVERY `r₀ ∈ ker(Φ_{φ_0}) ∩ ker(PN)`, there exists `S ∈ g` with
`∀ z ∈ N, PN (S z) = 0` (`S ∈ g₀`), `S y = r₀`, and `‖S‖ ≤ C(a) * ‖r₀‖`! -/
theorem dyadic_contraction_lift
    (hPW : PaleyWienerBoundedGroupIdentity.{u})
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W)) (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {PN K : W →L[ℝ] W}
    (hK_mem : K ∈ g) (hK_skew : IsExpSkewHermitian K) (hK_norm : ‖K‖ = 1)
    (hK_N : ∀ z : W, PN z = z → K z = 0)
    (hPN_K : ∀ w : W, PN (K w) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y r₀ : W), ‖y‖ = 1 → PN y = y → PN r₀ = 0 →
        bochnerGroupConv K (scaledKernel a) r₀ = 0 →
        ∃ S ∈ g, (∀ z : W, PN z = z → PN (S z) = 0) ∧ S y = r₀ ∧ ‖S‖ ≤ C * ‖r₀‖ := by
  -- Fix universal `ε₀ = 1 / (8 * (1 + M₀))` and `β₀ > 0` from `G`-microtransitivity at `ε₀`!
  set M₀ : ℝ := M0_dyadic
  have hM0_ge1 : 1 ≤ M₀ := one_le_M0_dyadic
  set ε₀ : ℝ := 1 / (8 * (1 + M₀))
  have hε0_pos : 0 < ε₀ := by positivity
  have hε0_le : ε₀ ≤ 1 / 16 := by
    have : (16 : ℝ) ≤ 8 * (1 + M₀) := by linarith
    unfold ε₀; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨β₀, hβ0_pos, hG_mt⟩ := hG ε₀ hε0_pos
  set δ₀ : ℝ := min (β₀ / 5) (ε₀ / 5)
  have hδ0_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ0_le_β : δ₀ ≤ β₀ / 5 := min_le_left _ _
  have hδ0_le_ε : δ₀ ≤ ε₀ / 5 := min_le_right _ _
  have hδ0_le_80 : δ₀ ≤ 1 / 80 := by linarith
  set C_H : ℝ := (∫ t : ℝ, |dyadicH0 a t|) + Lstar_dyadic / a + 1
  have hCH_pos : 0 < C_H := by
    have h1 : 0 ≤ ∫ t : ℝ, |dyadicH0 a t| := integral_nonneg fun _ => abs_nonneg _
    have h2 : 0 ≤ Lstar_dyadic / a := div_nonneg (integral_nonneg fun _ => abs_nonneg _) ha.le
    linarith
  set C_step : ℝ := (1 + M₀) * C_H / δ₀
  have hCstep_pos : 0 < C_step := by positivity
  refine ⟨2 * C_step, by positivity, ?_⟩
  intro y r₀ hy_norm hPN_y hPN_r0 hPhi0_r0
  -- Reduce to `‖r₀‖ = 1` (if `r₀ = 0`, pick `S = 0`)
  by_cases hr0 : r₀ = 0
  · refine ⟨0, hg_lie.2.1, fun z _ => by simp, by simp [hr0], by simp [hr0]⟩
  have hr0_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr0
  set r0_unit : W := (‖r₀‖⁻¹) • r₀
  have hr0_unit_norm : ‖r0_unit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, inv_mul_cancel₀ hr0_pos.ne']
  have hPN_r0u : PN r0_unit = 0 := by rw [map_smul, hPN_r0, smul_zero]
  have hPhi0_r0u : bochnerGroupConv K (scaledKernel a) r0_unit = 0 := by
    change groupConvCLM hK_skew (integrable_scaledKernel ha) (‖r₀‖⁻¹ • r₀) = 0
    rw [map_smul]; change ‖r₀‖⁻¹ • bochnerGroupConv K (scaledKernel a) r₀ = 0
    rw [hPhi0_r0, smul_zero]
  -- One dyadic step lemma: given `r ∈ ker(Φ_n) ∩ ker(PN)` with `‖r‖ ≤ 4⁻ⁿ`, produce `S_n ∈ g₀`
  -- with `‖S_n‖ ≤ C_step * 2⁻ⁿ` and `r' = r - S_n y ∈ ker(Φ_{n+1}) ∩ ker(PN)` with `‖r'‖ ≤ 4⁻(n+1)`!
  have hStep : ∀ (n : ℕ) (r : W), PN r = 0 →
      bochnerGroupConv K (scaledKernel (dyadicScale a n)) r = 0 →
      ‖r‖ ≤ (1 / 4 : ℝ) ^ n →
      ∃ S : W →L[ℝ] W, S ∈ g ∧ (∀ z : W, PN z = z → PN (S z) = 0) ∧
        ‖S‖ ≤ C_step * (1 / 2 : ℝ) ^ n ∧
        PN (r - S y) = 0 ∧
        bochnerGroupConv K (scaledKernel (dyadicScale a (n + 1))) (r - S y) = 0 ∧
        ‖r - S y‖ ≤ (1 / 4 : ℝ) ^ (n + 1) := by
    intro n r hPN_r hPhi_r hr_bound
    by_cases hr_zero : r = 0
    · refine ⟨0, hg_lie.2.1, fun z _ => by simp, by rw [norm_zero]; positivity, ?_, ?_, ?_⟩
      · simp [hr_zero]
      · simp only [hr_zero, zero_apply, sub_zero]
        change groupConvCLM hK_skew (integrable_scaledKernel (dyadicScale_pos ha (n + 1))) 0 = 0
        exact map_zero _
      · simp [hr_zero]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_zero
    obtain ⟨hHn_int, hHn_l1, hHn_inv⟩ := dyadicHn_right_inverse_and_bound hPW hK_skew hK_norm ha n
    set w : W := bochnerGroupConv K (dyadicHn a n) r
    have hKw : K w = r := by rw [hHn_inv r, hPhi_r, sub_zero]
    have hw_ne : w ≠ 0 := by intro hw0; rw [hw0, map_zero] at hKw; exact hr_zero hKw.symm
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_norm : ‖w‖ ≤ C_H * (1 / 2 : ℝ) ^ n := by
      have h1 := norm_bochnerGroupConv_le hK_skew hHn_int r
      have hCH_le : (∫ t : ℝ, |dyadicH0 a t|) + Lstar_dyadic / a ≤ C_H := by linarith
      calc ‖w‖ ≤ (∫ t : ℝ, |dyadicHn a n t|) * ‖r‖ := h1
        _ ≤ (C_H * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := by
            refine mul_le_mul (hHn_l1.trans (mul_le_mul_of_nonneg_right hCH_le (by positivity)))
              hr_bound (norm_nonneg r) (by positivity)
        _ = C_H * (1 / 2 : ℝ) ^ n := by
            rw [mul_assoc, ← mul_pow]; norm_num
    set what : W := ‖w‖⁻¹ • w
    have hwhat_norm : ‖what‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    set u : W := y + δ₀ • what
    have hu_ge : 1 - δ₀ ≤ ‖u‖ := by
      have h1 : ‖y‖ ≤ ‖u‖ + ‖δ₀ • what‖ := by
        calc ‖y‖ = ‖u - δ₀ • what‖ := by simp [u]
          _ ≤ ‖u‖ + ‖δ₀ • what‖ := norm_sub_le _ _
      rw [hy_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0_pos, hwhat_norm, mul_one] at h1
      linarith
    have hu_le : ‖u‖ ≤ 1 + δ₀ := by
      calc ‖u‖ ≤ ‖y‖ + ‖δ₀ • what‖ := norm_add_le _ _
        _ = 1 + δ₀ := by rw [hy_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0_pos, hwhat_norm, mul_one]
    have hu_pos : 0 < ‖u‖ := by linarith
    set z : W := ‖u‖⁻¹ • u
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hz_dist : ‖z - y‖ < β₀ := by
      have hdiff : z - y = ‖u‖⁻¹ • ((1 - ‖u‖) • y + δ₀ • what) := by
        rw [smul_add, sub_smul, one_smul, smul_sub, smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul]
        simp only [z, u, smul_add]; abel
      have h1_sub : |1 - ‖u‖| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnum : ‖(1 - ‖u‖) • y + δ₀ • what‖ ≤ 2 * δ₀ := by
        calc ‖(1 - ‖u‖) • y + δ₀ • what‖ ≤ ‖(1 - ‖u‖) • y‖ + ‖δ₀ • what‖ := norm_add_le _ _
          _ = |1 - ‖u‖| * 1 + δ₀ * 1 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hδ0_pos, hy_norm, hwhat_norm]
          _ ≤ 2 * δ₀ := by linarith
      have hle : ‖z - y‖ ≤ (2 * δ₀) / (1 - δ₀) := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, ← div_eq_inv_mul]
        calc ‖(1 - ‖u‖) • y + δ₀ • what‖ / ‖u‖ ≤ (2 * δ₀) / ‖u‖ :=
              div_le_div_of_nonneg_right hnum hu_pos.le
          _ ≤ (2 * δ₀) / (1 - δ₀) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hu_ge
      have hlt : (2 * δ₀) / (1 - δ₀) < β₀ := by
        rw [div_lt_iff₀ (by linarith : 0 < 1 - δ₀)]
        nlinarith
      exact hle.trans_lt hlt
    obtain ⟨T, hTG, hTz, hT_close⟩ := hG_mt z y hz_norm hy_norm (norm_sub_rev z y ▸ hz_dist)
    set Stilde : W →L[ℝ] W := (‖w‖ / δ₀) • ((T : W →L[ℝ] W) * K * (T.symm : W →L[ℝ] W))
    have hStilde_mem : Stilde ∈ g := hg_lie.2.2.2.1 _ _ (hg_norm T hTG K hK_mem)
    have hStilde_norm : ‖Stilde‖ ≤ (C_H / δ₀) * (1 / 2 : ℝ) ^ n := by
      have hconj : ‖(T : W →L[ℝ] W) * K * (T.symm : W →L[ℝ] W)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        change ‖T (K (T.symm v))‖ ≤ 1 * ‖v‖
        rw [T.norm_map, one_mul]
        calc ‖K (T.symm v)‖ ≤ ‖K‖ * ‖T.symm v‖ := K.le_opNorm _
          _ = ‖v‖ := by rw [hK_norm, one_mul, T.symm.norm_map]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hw_pos hδ0_pos)]
      calc (‖w‖ / δ₀) * ‖(T : W →L[ℝ] W) * K * (T.symm : W →L[ℝ] W)‖
          ≤ (‖w‖ / δ₀) * 1 := mul_le_mul_of_nonneg_left hconj (by positivity)
        _ = ‖w‖ / δ₀ := mul_one _
        _ ≤ (C_H * (1 / 2 : ℝ) ^ n) / δ₀ := div_le_div_of_nonneg_right hw_norm hδ0_pos.le
        _ = (C_H / δ₀) * (1 / 2 : ℝ) ^ n := by ring
    -- Key cancellation: `Stilde y = ‖u‖⁻¹ • T r`!
    have hStilde_y : Stilde y = ‖u‖⁻¹ • T r := by
      have hTinv_y : T.symm y = z := by rw [← hTz, T.symm_apply_apply]
      have hKz : K z = (‖u‖⁻¹ * δ₀ * ‖w‖⁻¹) • r := by
        simp only [z, u, what, map_smul, map_add, hK_N y hPN_y, zero_add, hKw, smul_smul, mul_assoc]
      change (‖w‖ / δ₀) • T (K (T.symm y)) = ‖u‖⁻¹ • T r
      rw [hTinv_y, hKz, map_smul, smul_smul]
      congr 1; field_simp [hδ0_pos.ne', hw_pos.ne', hu_pos.ne']
    have hStilde_err : ‖Stilde y - r‖ ≤ 2 * ε₀ * ‖r‖ := by
      have hdecomp : Stilde y - r = ‖u‖⁻¹ • ((T r - r) + (1 - ‖u‖) • r) := by
        rw [hStilde_y, smul_add, sub_smul, one_smul, smul_sub, smul_sub, smul_smul,
          inv_mul_cancel₀ hu_pos.ne', one_smul]
        abel
      have hTr : ‖T r - r‖ ≤ ε₀ * ‖r‖ := by
        change ‖((T : W →L[ℝ] W) - 1) r‖ ≤ ε₀ * ‖r‖
        exact (((T : W →L[ℝ] W) - 1).le_opNorm r).trans
          (mul_le_mul_of_nonneg_right hT_close.le (norm_nonneg r))
      have h1u : |1 - ‖u‖| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, ← div_eq_inv_mul]
      have hnum : ‖(T r - r) + (1 - ‖u‖) • r‖ ≤ (ε₀ + δ₀) * ‖r‖ := by
        calc ‖(T r - r) + (1 - ‖u‖) • r‖ ≤ ‖T r - r‖ + ‖(1 - ‖u‖) • r‖ := norm_add_le _ _
          _ ≤ ε₀ * ‖r‖ + δ₀ * ‖r‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add hTr (mul_le_mul_of_nonneg_right h1u (norm_nonneg r))
          _ = (ε₀ + δ₀) * ‖r‖ := by ring
      calc ‖(T r - r) + (1 - ‖u‖) • r‖ / ‖u‖ ≤ ((ε₀ + δ₀) * ‖r‖) / (1 - δ₀) := by
            calc _ ≤ ((ε₀ + δ₀) * ‖r‖) / ‖u‖ := div_le_div_of_nonneg_right hnum hu_pos.le
              _ ≤ ((ε₀ + δ₀) * ‖r‖) / (1 - δ₀) :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) hu_ge
        _ ≤ 2 * ε₀ * ‖r‖ := by
            rw [div_le_iff₀ (by linarith : 0 < 1 - δ₀)]
            have hrat : ε₀ + δ₀ ≤ 2 * ε₀ * (1 - δ₀) := by nlinarith
            calc (ε₀ + δ₀) * ‖r‖ ≤ (2 * ε₀ * (1 - δ₀)) * ‖r‖ :=
                  mul_le_mul_of_nonneg_right hrat (norm_nonneg r)
              _ = 2 * ε₀ * ‖r‖ * (1 - δ₀) := by ring
    -- Now set `S := Stilde - bochnerAdConv K (scaledKernel (a_n)) Stilde ∈ g₀`!
    set φn := scaledKernel (dyadicScale a n)
    have hφn_int : Integrable φn volume := integrable_scaledKernel (dyadicScale_pos ha n)
    set S : W →L[ℝ] W := Stilde - bochnerAdConv K φn Stilde
    have hS_mem : S ∈ g := by
      have had := bochnerAdConv_mem hg_lie hK_mem hK_skew hStilde_mem hφn_int
      have hneg := hg_lie.2.2.2.1 (-1) _ had
      simpa [S, sub_eq_add_neg] using hg_lie.2.2.1 _ hStilde_mem _ hneg
    have hS_g0 : ∀ z' : W, PN z' = z' → PN (S z') = 0 := by
      intro z' hz'
      change PN (Stilde z' - bochnerAdConv K φn Stilde z') = 0
      rw [map_sub, bochnerAdConv_apply_of_ker hK_skew hφn_int (hK_N z' hz'),
        proj_bochnerGroupConv_eq_smul hK_skew hPN_K hφn_int,
        integral_scaledKernel (dyadicScale_pos ha n), one_smul, sub_self]
    have hS_norm : ‖S‖ ≤ C_step * (1 / 2 : ℝ) ^ n := by
      have had_norm := norm_bochnerAdConv_le hK_skew hφn_int Stilde
      rw [l1_norm_scaledKernel (dyadicScale_pos ha n)] at had_norm
      calc ‖S‖ ≤ ‖Stilde‖ + ‖bochnerAdConv K φn Stilde‖ := norm_sub_le _ _
        _ ≤ ‖Stilde‖ + M₀ * ‖Stilde‖ := add_le_add le_rfl had_norm
        _ = (1 + M₀) * ‖Stilde‖ := by ring
        _ ≤ (1 + M₀) * ((C_H / δ₀) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hStilde_norm (by positivity)
        _ = C_step * (1 / 2 : ℝ) ^ n := by ring
    -- Residual `r - S y = (r - Stilde y) - bochnerGroupConv K φn (r - Stilde y)`!
    have hres_eq : r - S y = (r - Stilde y) - bochnerGroupConv K φn (r - Stilde y) := by
      have hSy : S y = Stilde y - bochnerGroupConv K φn (Stilde y) := by
        change Stilde y - bochnerAdConv K φn Stilde y = _
        rw [bochnerAdConv_apply_of_ker hK_skew hφn_int (hK_N y hPN_y)]
      have hlin : bochnerGroupConv K φn (r - Stilde y) =
          bochnerGroupConv K φn r - bochnerGroupConv K φn (Stilde y) := by
        change groupConvCLM hK_skew hφn_int (r - Stilde y) = _
        rw [map_sub]; rfl
      rw [hSy, hlin, hPhi_r]; abel
    have hPN_res : PN (r - S y) = 0 := by
      rw [hres_eq, map_sub, proj_bochnerGroupConv_eq_smul hK_skew hPN_K hφn_int,
        integral_scaledKernel (dyadicScale_pos ha n), one_smul, sub_self]
    have hPhi_next : bochnerGroupConv K (scaledKernel (dyadicScale a (n + 1))) (r - S y) = 0 := by
      rw [hres_eq]
      refine bochnerGroupConv_annihilate_sub hPW hK_skew hK_norm
        (integrable_scaledKernel (dyadicScale_pos ha (n + 1))) (dyadicScale_pos ha n) ?_ (r - Stilde y)
      intro ω hω
      rw [fourierReal_scaledKernel (dyadicScale_pos ha (n + 1))]
      have habs : 3 / 4 ≤ |ω / dyadicScale a (n + 1)| := by
        have hpos_an : 0 < dyadicScale a n := dyadicScale_pos ha n
        rw [abs_div, abs_of_pos (dyadicScale_pos ha (n + 1)), dyadicScale_succ,
          le_div_iff₀ (div_pos hpos_an two_pos)]
        linarith
      rw [plateauF_eq_zero habs]; norm_num
    have hres_norm : ‖r - S y‖ ≤ (1 / 4 : ℝ) ^ (n + 1) := by
      rw [hres_eq]
      have h1 : ‖(r - Stilde y) - bochnerGroupConv K φn (r - Stilde y)‖ ≤
          (1 + M₀) * ‖r - Stilde y‖ := by
        have hb := norm_bochnerGroupConv_le hK_skew hφn_int (r - Stilde y)
        rw [l1_norm_scaledKernel (dyadicScale_pos ha n)] at hb
        calc ‖(r - Stilde y) - bochnerGroupConv K φn (r - Stilde y)‖
            ≤ ‖r - Stilde y‖ + ‖bochnerGroupConv K φn (r - Stilde y)‖ := norm_sub_le _ _
          _ ≤ ‖r - Stilde y‖ + M₀ * ‖r - Stilde y‖ := add_le_add le_rfl hb
          _ = (1 + M₀) * ‖r - Stilde y‖ := by ring
      have h2 : (1 + M₀) * (2 * ε₀) = 1 / 4 := by
        unfold ε₀; field_simp [show (1 + M₀) ≠ 0 by linarith]; ring
      calc ‖(r - Stilde y) - bochnerGroupConv K φn (r - Stilde y)‖
          ≤ (1 + M₀) * ‖r - Stilde y‖ := h1
        _ = (1 + M₀) * ‖Stilde y - r‖ := by rw [norm_sub_rev]
        _ ≤ (1 + M₀) * (2 * ε₀ * ‖r‖) := mul_le_mul_of_nonneg_left hStilde_err (by positivity)
        _ = (1 / 4 : ℝ) * ‖r‖ := by rw [← mul_assoc, h2]
        _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left hr_bound (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ']
    exact ⟨S, hS_mem, hS_g0, hS_norm, hPN_res, hPhi_next, hres_norm⟩
  -- Iterate `hStep` recursively from `r_0 = r0_unit`!
  let State (n : ℕ) := {r : W // PN r = 0 ∧
    bochnerGroupConv K (scaledKernel (dyadicScale a n)) r = 0 ∧ ‖r‖ ≤ (1 / 4 : ℝ) ^ n}
  let init : State 0 := ⟨r0_unit, hPN_r0u, by simpa [dyadicScale] using hPhi0_r0u, by
    rw [pow_zero, hr0_unit_norm]⟩
  let stepFn : ∀ n : ℕ, State n → {S : W →L[ℝ] W // S ∈ g ∧ (∀ z : W, PN z = z → PN (S z) = 0) ∧
      ‖S‖ ≤ C_step * (1 / 2 : ℝ) ^ n} × State (n + 1) := fun n st =>
    let h := hStep n st.1 st.2.1 st.2.2.1 st.2.2.2
    let S := Classical.choose h
    let hS := Classical.choose_spec h
    (⟨S, hS.1, hS.2.1, hS.2.2.1⟩, ⟨st.1 - S y, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2⟩)
  let seqState : ∀ n : ℕ, State n := fun n =>
    Nat.rec init (fun k st => (stepFn k st).2) n
  let Sseq : ℕ → (W →L[ℝ] W) := fun n => (stepFn n (seqState n)).1.1
  have hSseq_mem : ∀ n : ℕ, Sseq n ∈ g := fun n => (stepFn n (seqState n)).1.2.1
  have hSseq_g0 : ∀ n : ℕ, ∀ z : W, PN z = z → PN (Sseq n z) = 0 :=
    fun n => (stepFn n (seqState n)).1.2.2.1
  have hSseq_norm : ∀ n : ℕ, ‖Sseq n‖ ≤ C_step * (1 / 2 : ℝ) ^ n :=
    fun n => (stepFn n (seqState n)).1.2.2.2
  have hTele : ∀ N : ℕ, r0_unit - (∑ n ∈ Finset.range N, Sseq n) y = (seqState N).1 := by
    intro N
    induction N with
    | zero => simp [seqState, init]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_apply, sub_add_eq_sub_sub, ih]
  -- Sum `S_unit = ∑' n, Sseq n`!
  have hsumm : Summable Sseq :=
    Summable.of_norm_bounded (g := fun n : ℕ => C_step * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_step) hSseq_norm
  set S_unit : W →L[ℝ] W := ∑' n : ℕ, Sseq n
  have hS_unit_mem : S_unit ∈ g := by
    have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, Sseq n) ∈ g := by
      intro N; induction N with
      | zero => simp [hg_lie.2.1]
      | succ m ih => rw [Finset.sum_range_succ]; exact hg_lie.2.2.1 _ ih _ (hSseq_mem m)
    exact hg_lie.1.mem_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  have hS_unit_g0 : ∀ z : W, PN z = z → PN (S_unit z) = 0 := by
    intro z hz
    have hlim : Tendsto (fun N : ℕ => PN ((∑ n ∈ Finset.range N, Sseq n) z)) atTop (nhds (PN (S_unit z))) :=
      (PN.comp (ContinuousLinearMap.apply ℝ W z)).continuous.continuousAt.tendsto.comp
        hsumm.hasSum.tendsto_sum_nat
    have hzero : (fun N : ℕ => PN ((∑ n ∈ Finset.range N, Sseq n) z)) = fun _ => 0 := by
      ext N; simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
      exact Finset.sum_eq_zero fun n _ => hSseq_g0 n z hz
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hS_unit_y : S_unit y = r0_unit := by
    have hlim1 : Tendsto (fun N : ℕ => r0_unit - (∑ n ∈ Finset.range N, Sseq n) y)
        atTop (nhds (r0_unit - S_unit y)) :=
      tendsto_const_nhds.sub
        ((ContinuousLinearMap.apply ℝ W y).continuous.continuousAt.tendsto.comp
          hsumm.hasSum.tendsto_sum_nat)
    have hlim2 : Tendsto (fun N : ℕ => (seqState N).1) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun N => (seqState N).2.2.2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simp_rw [hTele] at hlim1
    have h0 := tendsto_nhds_unique hlim1 hlim2
    exact (sub_eq_zero.mp h0).symm
  have hS_unit_norm : ‖S_unit‖ ≤ 2 * C_step := by
    have hgeom_summ : Summable (fun n : ℕ => C_step * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_step
    have hnorm_summ : Summable (fun n : ℕ => ‖Sseq n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hSseq_norm hgeom_summ
    have h1 := norm_tsum_le_tsum_norm hnorm_summ
    have h2 : (∑' n : ℕ, ‖Sseq n‖) ≤ ∑' n : ℕ, C_step * (1 / 2 : ℝ) ^ n :=
      hnorm_summ.tsum_le_tsum hSseq_norm hgeom_summ
    have h3 : (∑' n : ℕ, C_step * (1 / 2 : ℝ) ^ n) = 2 * C_step := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact h1.trans (h2.trans_eq h3)
  -- Rescale by `‖r₀‖`!
  refine ⟨‖r₀‖ • S_unit, hg_lie.2.2.2.1 _ _ hS_unit_mem, ?_, ?_, ?_⟩
  · intro z hz; rw [smul_apply, map_smul, hS_unit_g0 z hz, smul_zero]
  · rw [smul_apply, hS_unit_y, smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
    calc ‖r₀‖ * ‖S_unit‖ ≤ ‖r₀‖ * (2 * C_step) := mul_le_mul_of_nonneg_left hS_unit_norm hr0_pos.le
      _ = 2 * C_step * ‖r₀‖ := by ring

end DyadicContraction

/-! ## 4. Spectral Subspace `E_K(a)`, Uniform `L_y ∈ GL(E_K(a))`, and Dual-Annihilation Positivity -/

section SpectralSubspaceAndPositivity

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- High-frequency Arveson spectral subspace `E_K(a) ⊆ R`: vectors in `R` annihilated by every
`L¹` group convolution `Φ_η^(K)` whose Fourier transform vanishes on `|ω| ≥ a`. -/
def spectralSubspace (K : W →L[ℝ] W) (hK : IsExpSkewHermitian K) (R : Submodule ℝ W) (a : ℝ) :
    Submodule ℝ W where
  carrier := {r : W | r ∈ R ∧ ∀ η : ℝ → ℝ, Integrable η volume →
    (∀ ω : ℝ, a ≤ |ω| → fourierReal η ω = 0) → bochnerGroupConv K η r = 0}
  add_mem' := fun {u v} hu hv => ⟨R.add_mem hu.1 hv.1, fun η hη hsupp => by
    change groupConvCLM hK hη (u + v) = 0
    rw [map_add]
    change bochnerGroupConv K η u + bochnerGroupConv K η v = 0
    rw [hu.2 η hη hsupp, hv.2 η hη hsupp, add_zero]⟩
  zero_mem' := ⟨R.zero_mem, fun η hη _ => by
    change groupConvCLM hK hη 0 = 0; exact map_zero _⟩
  smul_mem' := fun c {u} hu => ⟨R.smul_mem c hu.1, fun η hη hsupp => by
    change groupConvCLM hK hη (c • u) = 0
    rw [map_smul]
    change c • bochnerGroupConv K η u = 0
    rw [hu.2 η hη hsupp, smul_zero]⟩

theorem isClosed_spectralSubspace {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {R : Submodule ℝ W} (hR : IsClosed (R : Set W)) (a : ℝ) :
    IsClosed (spectralSubspace K hK R a : Set W) := by
  have hEq : (spectralSubspace K hK R a : Set W) =
      (R : Set W) ∩ ⋂ (p : {η : ℝ → ℝ // Integrable η volume ∧ ∀ ω : ℝ, a ≤ |ω| → fourierReal η ω = 0}),
        {r : W | groupConvCLM hK p.2.1 r = 0} := by
    ext r
    simp only [SetLike.mem_coe, spectralSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨hrR, hall⟩; exact ⟨hrR, fun η ⟨hη, hsupp⟩ => hall η hη hsupp⟩
    · rintro ⟨hrR, hall⟩; exact ⟨hrR, fun η hη hsupp => hall η ⟨hη, hsupp⟩⟩
  rw [hEq]
  exact hR.inter (isClosed_iInter fun p => isClosed_eq (groupConvCLM hK p.2.1).continuous continuous_const)

theorem spectralSubspace_antitone {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {R : Submodule ℝ W} {a b : ℝ} (hab : a ≤ b) :
    spectralSubspace K hK R b ≤ spectralSubspace K hK R a := fun _ hr =>
  ⟨hr.1, fun η hη hsupp => hr.2 η hη fun ω hω => hsupp ω (hab.trans hω)⟩

theorem bochnerGroupConv_scaledKernel_eq_zero_of_mem {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {R : Submodule ℝ W} {a c : ℝ} (hc : 0 < c) (hca : c ≤ a) {r : W}
    (hr : r ∈ spectralSubspace K hK R a) :
    bochnerGroupConv K (scaledKernel c) r = 0 := by
  refine hr.2 (scaledKernel c) (integrable_scaledKernel hc) fun ω hω => ?_
  rw [fourierReal_scaledKernel hc]
  have habs : 3 / 4 ≤ |ω / c| := by
    rw [abs_div, abs_of_pos hc, le_div_iff₀ hc]
    linarith
  rw [plateauF_eq_zero habs]; norm_num

omit [CompleteSpace W] in
/-- Uniqueness of supporting functional from uniform smoothness (`IsUniformlySmooth W`). -/
theorem supporting_functional_unique_of_isUniformlySmooth
    (hUS : IsUniformlySmooth W) {y : W} (hy : ‖y‖ = 1)
    {f₁ f₂ : StrongDual ℝ W} (hf₁ : ‖f₁‖ ≤ 1 ∧ f₁ y = 1) (hf₂ : ‖f₂‖ ≤ 1 ∧ f₂ y = 1) :
    f₁ = f₂ := by
  ext v
  by_contra hne
  set d : ℝ := |f₁ v - f₂ v|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hv_ne : v ≠ 0 := by
    intro hv0; subst hv0; simp only [d, map_zero, sub_self, abs_zero] at hd_pos; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨τ₀, hτ0_pos, hmod⟩ := hUS (d / (4 * ‖v‖)) (by positivity)
  set t : ℝ := min (τ₀ / (2 * ‖v‖)) 1
  have ht_pos : 0 < t := lt_min (by positivity) zero_lt_one
  have htv_pos : 0 < t * ‖v‖ := by positivity
  have htv_lt : t * ‖v‖ < τ₀ := by
    have hle : t * ‖v‖ ≤ (τ₀ / (2 * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
    have heq : (τ₀ / (2 * ‖v‖)) * ‖v‖ = τ₀ / 2 := by field_simp [hv_pos.ne']
    linarith
  set vhat : W := ‖v‖⁻¹ • v
  have hvhat : ‖vhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hρ := hmod (t * ‖v‖) htv_pos htv_lt y vhat hy hvhat
  have htv_eq : (t * ‖v‖) • vhat = t • v := by
    simp only [vhat, smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
  rw [htv_eq] at hρ
  -- Lower bound `‖y + t • v‖ + ‖y - t • v‖ ≥ 2 + t * |f₁ v - f₂ v|`
  have hlo : 2 + t * d ≤ ‖y + t • v‖ + ‖y - t • v‖ := by
    have h1 : f₁ (y + t • v) ≤ ‖y + t • v‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f₁.le_opNorm _).trans
        (by nlinarith [hf₁.1, norm_nonneg (y + t • v)])))
    have h2 : f₂ (y - t • v) ≤ ‖y - t • v‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f₂.le_opNorm _).trans
        (by nlinarith [hf₂.1, norm_nonneg (y - t • v)])))
    have h3 : f₂ (y + t • v) ≤ ‖y + t • v‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f₂.le_opNorm _).trans
        (by nlinarith [hf₂.1, norm_nonneg (y + t • v)])))
    have h4 : f₁ (y - t • v) ≤ ‖y - t • v‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f₁.le_opNorm _).trans
        (by nlinarith [hf₁.1, norm_nonneg (y - t • v)])))
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hf₁.2, hf₂.2] at h1 h2 h3 h4
    rcases le_or_gt 0 (f₁ v - f₂ v) with hpos | hneg
    · rw [show d = f₁ v - f₂ v from abs_of_nonneg hpos]; linarith
    · rw [show d = -(f₁ v - f₂ v) from abs_of_neg hneg]; linarith
  have hle : t * d / 2 ≤ (d / (4 * ‖v‖)) * (t * ‖v‖) := by linarith
  have hsimp : (d / (4 * ‖v‖)) * (t * ‖v‖) = t * d / 4 := by
    field_simp [hv_pos.ne']
  rw [hsimp] at hle
  linarith [mul_pos ht_pos hd_pos]

/-- Second-order positivity for skew-Hermitian operators: if `IsExpSkewHermitian S`, `‖x‖ = 1`,
`‖f‖ ≤ 1`, and `f x = 1`, then `f (S (S x)) ≤ 0` (so `-f (S (S x)) ≥ 0`). -/
theorem skew_sq_state_nonpos {S : W →L[ℝ] W} (hS : IsExpSkewHermitian S)
    {x : W} (hx : ‖x‖ = 1) {f : StrongDual ℝ W} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) :
    f (S (S x)) ≤ 0 := by
  have hfxS : f (S x) = 0 := exp_skew_state_zero hS hx hf hfx
  -- For `t > 0`, `f (exp(t S) x) ≤ 1` and `exp(t S) x = x + t S x + (t^2 / 2) S^2 x + R_3(t)`
  -- with `‖R_3(t)‖ ≤ t^3 * ‖S‖^3 * exp(t ‖S‖)`.
  have hrem3 : ∀ t : ℝ, 0 < t →
      ‖NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))‖ ≤
        (t * ‖S‖) ^ 3 * Real.exp (t * ‖S‖) := by
    intro t ht
    set X := t • S
    have hXnorm : ‖X‖ = t * ‖S‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) X]
    have hpow_le : ∀ k : ℕ, 1 ≤ k → ‖X ^ k‖ ≤ ‖X‖ ^ k := fun k hk =>
      norm_pow_le' X (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • X ^ k) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => max 1 ‖(1 : W →L[ℝ] W)‖ * (‖X‖ ^ k / (k.factorial : ℝ)))
        ((Real.summable_pow_div_factorial ‖X‖).mul_left (max 1 ‖(1 : W →L[ℝ] W)‖)) fun k => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      cases k with
      | zero => simp
      | succ k' =>
        calc ((k' + 1).factorial : ℝ)⁻¹ * ‖X ^ (k' + 1)‖
            ≤ ((k' + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k' + 1) :=
              mul_le_mul_of_nonneg_left (hpow_le (k' + 1) (Nat.succ_pos k')) (by positivity)
          _ ≤ max 1 ‖(1 : W →L[ℝ] W)‖ * (((k' + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k' + 1)) :=
              le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
    have hsplit := hsumm.sum_add_tsum_nat_add 3
    have hsum3 : ∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ • X ^ k =
        1 + X + (t ^ 2 / 2 : ℝ) • (S * S) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        inv_one, pow_zero, pow_one, one_smul]
      congr 1
      rw [sq, show X = t • S from rfl, smul_mul_smul_comm, smul_smul]; congr 1; ring
    rw [hsum3] at hsplit
    have hsub : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • X ^ k) - 1 - X - (t ^ 2 / 2 : ℝ) • (S * S) =
        ∑' k : ℕ, ((k + 3).factorial : ℝ)⁻¹ • X ^ (k + 3) := by
      have h1 := (eq_sub_of_add_eq' hsplit).symm
      rw [sub_sub, sub_sub, ← add_assoc]; exact h1
    rw [hsub]
    have hshift : Summable (fun k : ℕ => ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 3)
    have hterm_le : ∀ k : ℕ, ‖((k + 3).factorial : ℝ)⁻¹ • X ^ (k + 3)‖ ≤
        ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)) := fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right k 3)
      have hpow : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ 3 * ‖X‖ ^ k := by
        calc ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) := hpow_le (k + 3) (by omega)
          _ = ‖X‖ ^ 3 * ‖X‖ ^ k := by ring
      calc ((k + 3).factorial : ℝ)⁻¹ * ‖X ^ (k + 3)‖
          ≤ (k.factorial : ℝ)⁻¹ * (‖X‖ ^ 3 * ‖X‖ ^ k) :=
            mul_le_mul (inv_anti₀ (by positivity) hfac) hpow (norm_nonneg _) (by positivity)
        _ = ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)) := by ring
    have hsumm_norm : Summable (fun k : ℕ => ‖((k + 3).factorial : ℝ)⁻¹ • X ^ (k + 3)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hshift
    rw [← hXnorm]
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    calc ∑' k : ℕ, ‖((k + 3).factorial : ℝ)⁻¹ • X ^ (k + 3)‖
        ≤ ∑' k : ℕ, ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)) :=
          hsumm_norm.tsum_le_tsum hterm_le hshift
      _ = ‖X‖ ^ 3 * Real.exp ‖X‖ := by
          rw [tsum_mul_left, BanachUltrapower.real_exp_eq_tsum_div ‖X‖]
  have hle_t : ∀ t : ℝ, 0 < t → f (S (S x)) ≤ 2 * t * ‖S‖ ^ 3 * Real.exp (t * ‖S‖) := by
    intro t ht
    have h1 : f (NormedSpace.exp (t • S) x) ≤ 1 := by
      calc f (NormedSpace.exp (t • S) x) ≤ |f (NormedSpace.exp (t • S) x)| := le_abs_self _
        _ = ‖f (NormedSpace.exp (t • S) x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖NormedSpace.exp (t • S) x‖ := f.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hf (by rw [hS t x, hx]) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : |f ((NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))) x)| ≤
        (t * ‖S‖) ^ 3 * Real.exp (t * ‖S‖) := by
      rw [← Real.norm_eq_abs]
      calc ‖f ((NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))) x)‖
          ≤ ‖f‖ * ‖(NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))) x‖ := f.le_opNorm _
        _ ≤ 1 * (‖NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))‖ * ‖x‖) :=
            mul_le_mul hf (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ ≤ (t * ‖S‖) ^ 3 * Real.exp (t * ‖S‖) := by rw [one_mul, hx, mul_one]; exact hrem3 t ht
    have hexpand : f ((NormedSpace.exp (t • S) - 1 - t • S - ((t ^ 2 / 2 : ℝ) • (S * S))) x) =
        f (NormedSpace.exp (t • S) x) - 1 - (t ^ 2 / 2) * f (S (S x)) := by
      change f (NormedSpace.exp (t • S) x - x - t • S x - (t ^ 2 / 2 : ℝ) • S (S x)) = _
      rw [map_sub, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx, hfxS, mul_zero, sub_zero]
    have hlo := (abs_le.mp h2).1
    rw [hexpand] at hlo
    have hmul : (t ^ 2 / 2) * f (S (S x)) ≤ (t ^ 2 / 2) * (2 * t * ‖S‖ ^ 3 * Real.exp (t * ‖S‖)) := by
      have : (t * ‖S‖) ^ 3 * Real.exp (t * ‖S‖) = (t ^ 2 / 2) * (2 * t * ‖S‖ ^ 3 * Real.exp (t * ‖S‖)) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) * ‖S‖ ^ 3 *
      Real.exp ((1 / ((n : ℝ) + 1)) * ‖S‖)) atTop (nhds 0) := by
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) * ‖S‖) atTop (nhds 0) := by
      simpa using ht.mul_const ‖S‖
    have hexp : Tendsto (fun n : ℕ => Real.exp ((1 / ((n : ℝ) + 1)) * ‖S‖)) atTop (nhds 1) := by
      have h1 := (Real.continuous_exp.tendsto 0).comp hmul
      rw [Real.exp_zero] at h1
      exact h1
    simpa using ((ht.const_mul 2).mul_const (‖S‖ ^ 3)).mul hexp
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun n => hle_t _ (by positivity))

/-- Existence of a nonzero vector `r_b ∈ spectralSubspace K hK R (2 * a)` for some `a > 0`,
via `r_c = K w - Φ_{φ_c}(K w)` with `‖Φ_{φ_c}(K w)‖ = ‖Φ_{-φ_c'} w‖ → 0` as `c → 0⁺`! -/
theorem exists_nonzero_mem_spectralSubspace
    (hPW : PaleyWienerBoundedGroupIdentity.{u})
    {K PN : W →L[ℝ] W} (hK_skew : IsExpSkewHermitian K) (hK_norm : ‖K‖ = 1)
    {R : Submodule ℝ W} (hPN_ker : LinearMap.ker (PN : W →ₗ[ℝ] W) = R)
    (hPN_K : ∀ w : W, PN (K w) = 0) :
    ∃ (a : ℝ) (r_b : W), 0 < a ∧ r_b ≠ 0 ∧ r_b ∈ spectralSubspace K hK_skew R (2 * a) := by
  have hK_ne : K ≠ 0 := by intro h0; rw [h0, norm_zero] at hK_norm; norm_num at hK_norm
  obtain ⟨w, hKw⟩ : ∃ w : W, K w ≠ 0 := by
    by_contra hall; push Not at hall; exact hK_ne (ContinuousLinearMap.ext hall)
  have hKw_pos : 0 < ‖K w‖ := norm_pos_iff.mpr hKw
  set D₀ : ℝ := (∫ t : ℝ, |dyadicKernelDeriv t|) * ‖w‖ + 1
  have hD0_pos : 0 < D₀ := by
    have : 0 ≤ (∫ t : ℝ, |dyadicKernelDeriv t|) * ‖w‖ :=
      mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg w)
    linarith
  set c : ℝ := ‖K w‖ / (2 * D₀)
  have hc_pos : 0 < c := by positivity
  set r_c : W := K w - bochnerGroupConv K (scaledKernel c) (K w)
  -- `K` commutes with `exp(t K)`, so `Φ_{φ_c}(K w) = K (Φ_{φ_c} w) = Φ_{-φ_c'} w`!
  have hcomm : bochnerGroupConv K (scaledKernel c) (K w) =
      K (bochnerGroupConv K (scaledKernel c) w) := by
    unfold bochnerGroupConv
    rw [← K.integral_comp_comm (integrable_exp_smul hK_skew (integrable_scaledKernel hc_pos) w)]
    congr 1; ext t
    rw [map_smul]
    congr 1
    have h1 := congrArg (fun T : W →L[ℝ] W => T w) (exp_smul_comm_self K t)
    exact h1.symm
  have hd_sc : ∀ t : ℝ, HasDerivAt (scaledKernel c) (c ^ 2 * dyadicKernelDeriv (c * t)) t := by
    intro t
    have h : HasDerivAt (fun x : ℝ => c * dyadicKernel (c * x))
        (c * (dyadicKernelDeriv (c * t) * (c * 1))) t :=
      ((hasDerivAt_dyadicKernel (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul c
    exact h.congr_deriv (by ring)
  have hint_sc' : Integrable (fun t : ℝ => c ^ 2 * dyadicKernelDeriv (c * t)) volume :=
    (integrable_dyadicKernelDeriv.comp_mul_left' hc_pos.ne').const_mul (c ^ 2)
  have htop_sc : Tendsto (scaledKernel c) atTop (nhds 0) := by
    unfold scaledKernel
    simpa using (tendsto_dyadicKernel_atTop.comp (Tendsto.const_mul_atTop hc_pos tendsto_id)).const_mul c
  have hbot_sc : Tendsto (scaledKernel c) atBot (nhds 0) := by
    unfold scaledKernel
    simpa using (tendsto_dyadicKernel_atBot.comp (Tendsto.const_mul_atBot hc_pos tendsto_id)).const_mul c
  have hibp := apply_bochnerGroupConv_eq_neg_deriv hK_skew hd_sc (integrable_scaledKernel hc_pos)
    hint_sc' htop_sc hbot_sc w
  have herr : ‖bochnerGroupConv K (scaledKernel c) (K w)‖ < ‖K w‖ := by
    rw [hcomm, hibp]
    have h1 := norm_bochnerGroupConv_le hK_skew
      (show Integrable (fun t : ℝ => -(c ^ 2 * dyadicKernelDeriv (c * t))) volume from hint_sc'.neg) w
    have hl1 : (∫ t : ℝ, |-(c ^ 2 * dyadicKernelDeriv (c * t))|) = c * ∫ t : ℝ, |dyadicKernelDeriv t| := by
      have heq : (fun t : ℝ => |-(c ^ 2 * dyadicKernelDeriv (c * t))|) =
          fun t => c ^ 2 * |dyadicKernelDeriv (c * t)| := by
        ext t; rw [abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hc_pos)]
      rw [heq, integral_const_mul, Measure.integral_comp_mul_left (fun s => |dyadicKernelDeriv s|) c,
        abs_of_pos (inv_pos.mpr hc_pos), smul_eq_mul]
      field_simp [hc_pos.ne']
    rw [hl1] at h1
    calc ‖bochnerGroupConv K (fun t => -(c ^ 2 * dyadicKernelDeriv (c * t))) w‖
        ≤ c * (∫ t : ℝ, |dyadicKernelDeriv t|) * ‖w‖ := h1
      _ = c * ((∫ t : ℝ, |dyadicKernelDeriv t|) * ‖w‖) := by ring
      _ < c * D₀ := mul_lt_mul_of_pos_left (by linarith) hc_pos
      _ = ‖K w‖ / 2 := by unfold c; field_simp [hD0_pos.ne']
      _ < ‖K w‖ := by linarith
  have hrc_ne : r_c ≠ 0 := by
    intro h0
    have heq : K w = bochnerGroupConv K (scaledKernel c) (K w) := sub_eq_zero.mp h0
    rw [← heq] at herr
    exact lt_irrefl _ herr
  have hrc_R : r_c ∈ R := by
    rw [← hPN_ker, LinearMap.mem_ker]
    change PN (K w - bochnerGroupConv K (scaledKernel c) (K w)) = 0
    rw [map_sub, proj_bochnerGroupConv_eq_smul hK_skew hPN_K (integrable_scaledKernel hc_pos),
      hPN_K w, smul_zero, sub_zero]
  refine ⟨c / 4, r_c, by positivity, hrc_ne, hrc_R, fun η hη hsupp => ?_⟩
  refine bochnerGroupConv_annihilate_sub hPW hK_skew hK_norm hη hc_pos ?_ (K w)
  intro ω hω
  exact hsupp ω (by linarith)

/-- Direct dual-annihilation lemma (Step 4): if `r_b ∈ R` satisfies `f₀ (U r_b) = 0` for EVERY
`U ∈ g` (where `f₀` norms `x₀`, `W` is uniformly convex and uniformly smooth, `G` is
microtransitive normalizing `g`, and `R ⊆ ker f₀`), then `K' r_b = 0` for all `K' ∈ isotropySet g x₀`
(hence `r_b ∈ N ∩ R = {0}`). -/
theorem apply_eq_zero_of_dual_annihilation
    [UniformConvexSpace W] (hUS : IsUniformlySmooth W)
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W))
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {x₀ : W} (hx₀ : ‖x₀‖ = 1)
    {f₀ : StrongDual ℝ W} (hf₀ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1)
    (hK_ker_f0 : ∀ K' ∈ isotropySet g x₀, ∀ u : W, f₀ (K' u) = 0)
    {r_b : W} (hAnn : ∀ U ∈ g, f₀ (U r_b) = 0)
    {K' : W →L[ℝ] W} (hK' : K' ∈ isotropySet g x₀) :
    K' r_b = 0 := by
  -- Show `g' (K' r_b) = 0` for every `g' : StrongDual ℝ W`!
  have : Nontrivial W := ⟨⟨x₀, 0, fun h => by rw [h, norm_zero] at hx₀; norm_num at hx₀⟩⟩
  by_contra hne
  obtain ⟨g', -, hg'_val⟩ := exists_dual_vector ℝ (K' r_b) (norm_ne_zero_iff.mpr hne)
  have hg'_ne : g' (K' r_b) ≠ 0 := by
    intro h0; rw [h0] at hg'_val
    have : ‖K' r_b‖ = 0 := by simpa using hg'_val.symm
    exact hne (norm_eq_zero.mp this)
  -- For `n : ℕ` large, put `t_n = 1 / (n + 1)` and `h_n = (f₀ + t_n g') / ‖f₀ + t_n g'‖`.
  have hf0_norm : ‖f₀‖ = 1 := by
    apply le_antisymm hf₀.1
    have h1 := f₀.le_opNorm x₀
    rw [hf₀.2, hx₀, mul_one, Real.norm_eq_abs, abs_one] at h1
    exact h1
  -- Reflexivity of uniformly convex `W`: every unit functional `h` attains its norm at some unit `y`!
  have hAttain : ∀ h : StrongDual ℝ W, ‖h‖ = 1 → ∃ y : W, ‖y‖ = 1 ∧ h y = 1 := by
    intro h hh
    obtain ⟨Φ, hΦ_norm, hΦ_val⟩ := exists_dual_vector ℝ h (by rw [hh]; exact one_ne_zero)
    obtain ⟨y, hy_eq⟩ := inclusionInDoubleDual_surjective (Y := W) Φ
    have hy_norm : ‖y‖ = 1 := by
      have h1 := (NormedSpace.inclusionInDoubleDualLi ℝ : W →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ W)).norm_map y
      change ‖NormedSpace.inclusionInDoubleDual ℝ W y‖ = ‖y‖ at h1
      rw [← h1, hy_eq, hΦ_norm]
    have hhy : h y = 1 := by
      have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ W) => Ψ h) hy_eq
      change h y = Φ h at h1
      rw [h1, hΦ_val]; simp [hh]
    exact ⟨y, hy_norm, hhy⟩
  -- For any `ε > 0`, pick `t > 0` small enough that `‖h_t - f₀‖` forces `‖y_t - x₀‖ < β_G(ε)`,
  -- hence `∃ T ∈ G` with `T x₀ = y_t`, `‖T - 1‖ < ε`, and `g' (K' (T r_b)) = 0`!
  have hclose_zero : ∀ ε : ℝ, 0 < ε → ∃ T : W ≃ₗᵢ[ℝ] W, ‖(T : W →L[ℝ] W) - 1‖ < ε ∧ g' (K' (T r_b)) = 0 := by
    intro ε hε
    obtain ⟨β, hβ_pos, hG_mt⟩ := hG ε hε
    -- Uniform convexity: `‖(x₀ + y) / 2‖ ≥ 1 - δ_uc` forces `‖y - x₀‖ < β`!
    set β' : ℝ := min β 2
    have hβ'_pos : 0 < β' := lt_min hβ_pos (by norm_num)
    have hβ'_le2 : β' ≤ 2 := min_le_right _ _
    have hδ_pos : 0 < modulusOfConvexity W β' := modulusOfConvexity_pos hβ'_pos hβ'_le2
    set δ : ℝ := modulusOfConvexity W β'
    -- Choose `t > 0` small enough that `t * ‖g'‖ < min (1/2) (δ / 4)`
    set t : ℝ := min (1 / 2) (δ / 4) / (‖g'‖ + 1)
    have ht_pos : 0 < t := by positivity
    have htg_lt : t * ‖g'‖ < min (1 / 2) (δ / 4) := by
      have h1 : t * (‖g'‖ + 1) = min (1 / 2) (δ / 4) := div_mul_cancel₀ _ (by positivity)
      nlinarith [ht_pos]
    have htg_half : t * ‖g'‖ < 1 / 2 := lt_of_lt_of_le htg_lt (min_le_left _ _)
    have htg_δ : t * ‖g'‖ < δ / 4 := lt_of_lt_of_le htg_lt (min_le_right _ _)
    set ft : StrongDual ℝ W := f₀ + t • g'
    have hft_ge : 1 - t * ‖g'‖ ≤ ‖ft‖ := by
      have h1 : ‖f₀‖ ≤ ‖ft‖ + ‖t • g'‖ := by
        calc ‖f₀‖ = ‖ft - t • g'‖ := by simp [ft]
          _ ≤ ‖ft‖ + ‖t • g'‖ := norm_sub_le _ _
      rw [hf0_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h1
      linarith
    have hft_le : ‖ft‖ ≤ 1 + t * ‖g'‖ := by
      calc ‖ft‖ ≤ ‖f₀‖ + ‖t • g'‖ := norm_add_le _ _
        _ = 1 + t * ‖g'‖ := by rw [hf0_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hft_pos : 0 < ‖ft‖ := by linarith
    set ht_dual : StrongDual ℝ W := ‖ft‖⁻¹ • ft
    have hht_norm : ‖ht_dual‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hft_pos, inv_mul_cancel₀ hft_pos.ne']
    have hht_diff : ‖ht_dual - f₀‖ < δ := by
      have hdiff : ht_dual - f₀ = ‖ft‖⁻¹ • ((1 - ‖ft‖) • f₀ + t • g') := by
        ext x
        simp only [ht_dual, ft, sub_apply, add_apply,
          smul_apply, smul_eq_mul]
        have hne : ‖f₀ + t • g'‖ ≠ 0 := hft_pos.ne'
        field_simp [hne]; ring
      have h1f : |1 - ‖ft‖| ≤ t * ‖g'‖ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hft_pos, ← div_eq_inv_mul]
      have hnum : ‖(1 - ‖ft‖) • f₀ + t • g'‖ ≤ 2 * (t * ‖g'‖) := by
        calc ‖(1 - ‖ft‖) • f₀ + t • g'‖ ≤ ‖(1 - ‖ft‖) • f₀‖ + ‖t • g'‖ := norm_add_le _ _
          _ = |1 - ‖ft‖| * 1 + t * ‖g'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos ht_pos, hf0_norm]
          _ ≤ 2 * (t * ‖g'‖) := by linarith
      calc ‖(1 - ‖ft‖) • f₀ + t • g'‖ / ‖ft‖ ≤ (2 * (t * ‖g'‖)) / (1 / 2) := by
            calc _ ≤ (2 * (t * ‖g'‖)) / ‖ft‖ := div_le_div_of_nonneg_right hnum hft_pos.le
              _ ≤ (2 * (t * ‖g'‖)) / (1 / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 4 * (t * ‖g'‖) := by ring
        _ < δ := by linarith
    obtain ⟨yt, hyt_norm, hht_yt⟩ := hAttain ht_dual hht_norm
    -- Show `‖x₀ - yt‖ < β` by `modulusOfConvexity_ineq`!
    have hdist_lt : ‖x₀ - yt‖ < β := by
      by_contra hge
      push Not at hge
      have hge' : β' ≤ ‖x₀ - yt‖ := (min_le_left _ _).trans hge
      have huc := modulusOfConvexity_ineq x₀ yt hx₀.le hyt_norm.le
      have hmono : δ ≤ modulusOfConvexity W ‖x₀ - yt‖ :=
        modulusOfConvexity_monotoneOn ⟨hβ'_pos.le, hβ'_le2⟩
          ⟨norm_nonneg _, (norm_sub_le x₀ yt).trans (by rw [hx₀, hyt_norm]; norm_num)⟩ hge'
      have hmid_le : ‖(1 / 2 : ℝ) • (x₀ + yt)‖ ≤ 1 - δ := by
        have : ‖(1 / 2 : ℝ) • (x₀ + yt)‖ = ‖x₀ + yt‖ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
        linarith
      -- On the other hand, `f₀ ((1/2) • (x₀ + yt)) > 1 - δ / 2`!
      have hf0_yt : 1 - δ < f₀ yt := by
        have h1 : |ht_dual yt - f₀ yt| ≤ ‖ht_dual - f₀‖ := by
          have := (ht_dual - f₀).le_opNorm yt
          rw [hyt_norm, mul_one, Real.norm_eq_abs] at this
          simpa using this
        have hlo := (abs_le.mp h1).2
        linarith
      have hmid_ge : 1 - δ / 2 < ‖(1 / 2 : ℝ) • (x₀ + yt)‖ := by
        have h1 : f₀ ((1 / 2 : ℝ) • (x₀ + yt)) ≤ ‖(1 / 2 : ℝ) • (x₀ + yt)‖ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f₀.le_opNorm _).trans
            (by nlinarith [hf₀.1, norm_nonneg ((1 / 2 : ℝ) • (x₀ + yt))])))
        rw [map_smul, map_add, smul_eq_mul, hf₀.2] at h1
        linarith
      linarith
    obtain ⟨T, hTG, hTx0, hT_close⟩ := hG_mt x₀ yt hx₀ hyt_norm (norm_sub_rev x₀ yt ▸ hdist_lt)
    -- By smoothness at `yt`, `f₀.comp T.symm = ht_dual`!
    have hcomp_eq : f₀.comp (T.symm : W →L[ℝ] W) = ht_dual := by
      refine supporting_functional_unique_of_isUniformlySmooth hUS hyt_norm ⟨?_, ?_⟩ ⟨hht_norm.le, hht_yt⟩
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]; change ‖f₀ (T.symm v)‖ ≤ ‖v‖
        calc ‖f₀ (T.symm v)‖ ≤ ‖f₀‖ * ‖T.symm v‖ := f₀.le_opNorm _
          _ ≤ 1 * ‖v‖ := by rw [T.symm.norm_map]; exact mul_le_mul_of_nonneg_right hf₀.1 (norm_nonneg v)
          _ = ‖v‖ := one_mul _
      · change f₀ (T.symm yt) = 1
        rw [← hTx0, T.symm_apply_apply, hf₀.2]
    -- Evaluate `hAnn` on `U = T⁻¹ * K' * T ∈ g`!
    have hU_mem : (T.symm : W →L[ℝ] W) * K' * (T : W →L[ℝ] W) ∈ g := by
      have hTinvG : T⁻¹ ∈ G := G.inv_mem hTG
      exact hg_norm T⁻¹ hTinvG K' hK'.1
    have hU_zero : f₀ (((T.symm : W →L[ℝ] W) * K' * (T : W →L[ℝ] W)) r_b) = 0 := hAnn _ hU_mem
    have hht_zero : ht_dual (K' (T r_b)) = 0 := by
      rw [← hcomp_eq]; exact hU_zero
    have hft_zero : ft (K' (T r_b)) = 0 := by
      change ‖ft‖⁻¹ * ft (K' (T r_b)) = 0 at hht_zero
      exact (mul_eq_zero.mp hht_zero).resolve_left (inv_ne_zero hft_pos.ne')
    have hg'_zero : g' (K' (T r_b)) = 0 := by
      change f₀ (K' (T r_b)) + t * g' (K' (T r_b)) = 0 at hft_zero
      rw [hK_ker_f0 K' hK' (T r_b), zero_add] at hft_zero
      exact (mul_eq_zero.mp hft_zero).resolve_left ht_pos.ne'
    exact ⟨T, hT_close, hg'_zero⟩
  -- Let `ε → 0⁺` to conclude `g' (K' r_b) = 0`, contradicting `hg'_ne`!
  have habs_zero : |g' (K' r_b)| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _)
    rw [zero_add]
    set M : ℝ := ‖g'‖ * ‖K'‖ * ‖r_b‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨T, hT_close, hT_zero⟩ := hclose_zero (η / M) (by positivity)
    have hdiff : g' (K' r_b) = g' (K' (r_b - T r_b)) := by
      rw [map_sub, map_sub, hT_zero, sub_zero]
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖g' (K' (r_b - T r_b))‖ ≤ ‖g'‖ * ‖K' (r_b - T r_b)‖ := g'.le_opNorm _
      _ ≤ ‖g'‖ * (‖K'‖ * ‖r_b - T r_b‖) := mul_le_mul_of_nonneg_left (K'.le_opNorm _) (norm_nonneg _)
      _ = ‖g'‖ * ‖K'‖ * ‖((T : W →L[ℝ] W) - 1) r_b‖ := by
          rw [← norm_neg (r_b - T r_b), neg_sub, mul_assoc]; rfl
      _ ≤ ‖g'‖ * ‖K'‖ * (‖(T : W →L[ℝ] W) - 1‖ * ‖r_b‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ ‖g'‖ * ‖K'‖ * ((η / M) * ‖r_b‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_close.le (norm_nonneg _)) (by positivity)
      _ = (η / M) * (‖g'‖ * ‖K'‖ * ‖r_b‖) := by ring
      _ ≤ (η / M) * M := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η := div_mul_cancel₀ _ hM_pos.ne'
  exact hg'_ne (abs_eq_zero.mp habs_zero)

end SpectralSubspaceAndPositivity

/-! ## 5. Dual Smoothness, Lax Spectral Contradiction, and Master Theorem `p15_theorem1` -/

section Theorem1Final

open scoped InnerProductSpace InnerProduct

open Classical in
/-- Lindenstrauss duality: the strong dual of every uniformly convex real Banach space is
uniformly smooth (`IsUniformlySmooth (StrongDual ℝ E)`). -/
theorem isUniformlySmooth_strongDual_of_uniformConvex
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] :
    IsUniformlySmooth (StrongDual ℝ E) := by
  intro ε hε
  by_cases hnt : Nontrivial E
  · set η : ℝ := min (ε / 4) 2
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le2 : η ≤ 2 := min_le_right _ _
    have hη_le_eps : η ≤ ε / 4 := min_le_left _ _
    have hδ_pos : 0 < modulusOfConvexity E η := modulusOfConvexity_pos hη_pos hη_le2
    set δ : ℝ := modulusOfConvexity E η
    refine ⟨δ, hδ_pos, fun τ hτ_pos hτ_lt f g0 hf hg0 => ?_⟩
    set g : StrongDual ℝ E := τ • g0
    have hg : ‖g‖ = τ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos, hg0, mul_one]
    suffices hfg : ‖f + g‖ + ‖f - g‖ ≤ 2 + ε * τ by
      change (‖f + g‖ + ‖f - g‖) / 2 - 1 ≤ ε * τ; nlinarith
    refine le_of_forall_pos_le_add fun γ hγ => ?_
    have hex_unit : ∀ h : StrongDual ℝ E, ∃ u : E, ‖u‖ = 1 ∧ ‖h‖ - γ / 2 ≤ h u := by
      intro h
      by_cases hh0 : ‖h‖ = 0
      · obtain ⟨e, he0⟩ := exists_ne (0 : E)
        have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he0
        refine ⟨‖e‖⁻¹ • e, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hepos,
          inv_mul_cancel₀ hepos.ne'], ?_⟩
        have h0 : h = 0 := norm_eq_zero.mp hh0
        rw [h0]; simp; linarith
      · have hhpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
        have hlt : ‖h‖ - γ / 2 < ‖h‖ := by linarith
        have hex : ∃ v : E, v ≠ 0 ∧ (‖h‖ - γ / 2) * ‖v‖ < ‖h v‖ := by
          by_contra hall; push Not at hall
          have hle : ‖h‖ ≤ max (‖h‖ - γ / 2) 0 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
            by_cases hv : v = 0
            · simp [hv]
            · exact (hall v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
          rcases le_max_iff.mp hle with h1 | h2 <;> linarith
        obtain ⟨v, hv0, hhv⟩ := hex
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u0 : E := ‖v‖⁻¹ • v
        have hu0 : ‖u0‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
        have hhu0 : ‖h‖ - γ / 2 < |h u0| := by
          rw [show u0 = ‖v‖⁻¹ • v from rfl, map_smul, smul_eq_mul, abs_mul, abs_inv,
            abs_of_pos hvpos, ← div_eq_inv_mul, lt_div_iff₀ hvpos]
          simpa [Real.norm_eq_abs] using hhv
        rcases le_or_gt 0 (h u0) with hp | hn
        · rw [abs_of_nonneg hp] at hhu0; exact ⟨u0, hu0, hhu0.le⟩
        · refine ⟨-u0, by rw [norm_neg, hu0], ?_⟩
          rw [map_neg]; rw [abs_of_neg hn] at hhu0; exact hhu0.le
    obtain ⟨x, hx, hfx⟩ := hex_unit (f + g)
    obtain ⟨y, hy, hfy⟩ := hex_unit (f - g)
    have hsum_le : (f + g) x + (f - g) y ≤ ‖x + y‖ + τ * ‖x - y‖ := by
      have h1 : (f + g) x + (f - g) y = f (x + y) + g (x - y) := by
        simp only [add_apply, sub_apply, map_add, map_sub]
        ring
      rw [h1]
      have hfxy : f (x + y) ≤ ‖x + y‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((f.le_opNorm _).trans (by rw [hf, one_mul])))
      have hgxy : g (x - y) ≤ τ * ‖x - y‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((g.le_opNorm _).trans (by rw [hg])))
      linarith
    have hbound : ‖x + y‖ + τ * ‖x - y‖ ≤ 2 + ε * τ := by
      by_cases hxy : ‖x - y‖ ≤ η
      · have hnorm : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans (by rw [hx, hy]; norm_num)
        have h2 : τ * ‖x - y‖ ≤ τ * (ε / 4) := mul_le_mul_of_nonneg_left (hxy.trans hη_le_eps) hτ_pos.le
        nlinarith
      · push Not at hxy
        have huc := modulusOfConvexity_ineq x y hx.le hy.le
        have hmid_eq : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖x + y‖ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
        have hmono : δ ≤ modulusOfConvexity E ‖x - y‖ :=
          modulusOfConvexity_monotoneOn ⟨hη_pos.le, hη_le2⟩
            ⟨norm_nonneg _, (norm_sub_le x y).trans (by rw [hx, hy]; norm_num)⟩ hxy.le
        have hnorm_xy : ‖x + y‖ ≤ 2 - 2 * δ := by linarith
        have hdiff_le : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by rw [hx, hy]; norm_num)
        nlinarith
    linarith
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hsub : Subsingleton (StrongDual ℝ E) :=
      ⟨fun f g => ContinuousLinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    refine ⟨1, zero_lt_one, fun τ _ _ f _ hf _ => ?_⟩
    exfalso
    rw [Subsingleton.elim f 0, norm_zero] at hf
    norm_num at hf

private theorem isTopologicalRing_of_normedRing (A : Type*) [NormedRing A] :
    IsTopologicalRing A :=
  inferInstance

private noncomputable def complInner
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (x y : UniformSpace.Completion Q) : ℝ :=
  (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4

private theorem complInner_coe
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (a b : Q) :
    complInner (a : UniformSpace.Completion Q) (b : UniformSpace.Completion Q) = ⟪a, b⟫_ℝ := by
  have hcoe_neg : -((b : Q) : UniformSpace.Completion Q) = ((-b : Q) : UniformSpace.Completion Q) := by
    simpa using (UniformSpace.Completion.coe_smul (-1 : ℝ) b).symm
  have hnorm_add : ‖(a : UniformSpace.Completion Q) + (b : UniformSpace.Completion Q)‖ ^ 2 = ‖a + b‖ ^ 2 := by
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe]
  have hnorm_sub : ‖(a : UniformSpace.Completion Q) - (b : UniformSpace.Completion Q)‖ ^ 2 = ‖a - b‖ ^ 2 := by
    rw [sub_eq_add_neg, hcoe_neg, ← UniformSpace.Completion.coe_add,
      ← sub_eq_add_neg, UniformSpace.Completion.norm_coe]
  unfold complInner
  rw [hnorm_add, hnorm_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem complInner_continuous_of
    {α : Type*} [TopologicalSpace α]
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {f g : α → UniformSpace.Completion Q} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => complInner (f a) (g a)) :=
  (((hf.add hg).norm.pow 2).sub ((hf.sub hg).norm.pow 2)).div_const 4

private theorem completion_eq_of_dense
    {Q : Type u} [NormedAddCommGroup Q]
    {f g : UniformSpace.Completion Q → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : Q, f (a : UniformSpace.Completion Q) = g (a : UniformSpace.Completion Q))
    (x : UniformSpace.Completion Q) : f x = g x :=
  congrFun (UniformSpace.Completion.denseRange_coe.equalizer hf hg (funext h)) x

private theorem complInner_add_left
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (x y z : UniformSpace.Completion Q) :
    complInner (x + y) z = complInner x z + complInner y z := by
  have hx1 : Continuous (fun w : UniformSpace.Completion Q => complInner (w + y) z) :=
    complInner_continuous_of (continuous_id.add continuous_const) continuous_const
  have hx2 : Continuous (fun w : UniformSpace.Completion Q => complInner w z + complInner y z) :=
    (complInner_continuous_of continuous_id continuous_const).add continuous_const
  refine completion_eq_of_dense hx1 hx2 (fun a => ?_) x
  have hy1 : Continuous (fun w : UniformSpace.Completion Q => complInner ((a : UniformSpace.Completion Q) + w) z) :=
    complInner_continuous_of (continuous_const.add continuous_id) continuous_const
  have hy2 : Continuous (fun w : UniformSpace.Completion Q =>
      complInner (a : UniformSpace.Completion Q) z + complInner w z) :=
    continuous_const.add (complInner_continuous_of continuous_id continuous_const)
  refine completion_eq_of_dense hy1 hy2 (fun b => ?_) y
  have hz1 : Continuous (fun w : UniformSpace.Completion Q =>
      complInner ((a : UniformSpace.Completion Q) + (b : UniformSpace.Completion Q)) w) :=
    complInner_continuous_of continuous_const continuous_id
  have hz2 : Continuous (fun w : UniformSpace.Completion Q =>
      complInner (a : UniformSpace.Completion Q) w + complInner (b : UniformSpace.Completion Q) w) :=
    (complInner_continuous_of continuous_const continuous_id).add
      (complInner_continuous_of continuous_const continuous_id)
  refine completion_eq_of_dense hz1 hz2 (fun c => ?_) z
  rw [← UniformSpace.Completion.coe_add, complInner_coe, complInner_coe, complInner_coe, inner_add_left]

private theorem complInner_smul_left
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (x y : UniformSpace.Completion Q) (r : ℝ) :
    complInner (r • x) y = (starRingEnd ℝ) r * complInner x y := by
  have hx1 : Continuous (fun w : UniformSpace.Completion Q => complInner (r • w) y) :=
    complInner_continuous_of (continuous_const_smul r) continuous_const
  have hx2 : Continuous (fun w : UniformSpace.Completion Q => (starRingEnd ℝ) r * complInner w y) :=
    continuous_const.mul (complInner_continuous_of continuous_id continuous_const)
  refine completion_eq_of_dense hx1 hx2 (fun a => ?_) x
  have hy1 : Continuous (fun w : UniformSpace.Completion Q => complInner (r • (a : UniformSpace.Completion Q)) w) :=
    complInner_continuous_of continuous_const continuous_id
  have hy2 : Continuous (fun w : UniformSpace.Completion Q =>
      (starRingEnd ℝ) r * complInner (a : UniformSpace.Completion Q) w) :=
    continuous_const.mul (complInner_continuous_of continuous_const continuous_id)
  refine completion_eq_of_dense hy1 hy2 (fun b => ?_) y
  rw [← UniformSpace.Completion.coe_smul, complInner_coe, complInner_coe, inner_smul_left]

@[instance_reducible]
private noncomputable def completionInnerProductSpace
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] :
    InnerProductSpace ℝ (UniformSpace.Completion Q) where
  toNormedSpace := inferInstance
  inner := complInner
  norm_sq_eq_re_inner := fun x => by
    change ‖x‖ ^ 2 = (‖x + x‖ ^ 2 - ‖x - x‖ ^ 2) / 4
    have h2 : x + x = (2 : ℝ) • x := (two_smul ℝ x).symm
    rw [h2, sub_self, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    ring
  conj_inner_symm := fun x y => by
    change (‖y + x‖ ^ 2 - ‖y - x‖ ^ 2) / 4 = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4
    rw [add_comm y x, norm_sub_rev y x]
  add_left := complInner_add_left
  smul_left := complInner_smul_left

private theorem completionInnerProductSpace_coe
    {Q : Type u} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (a b : Q) :
    @inner ℝ (UniformSpace.Completion Q) (completionInnerProductSpace (Q := Q)).toInner
      (a : UniformSpace.Completion Q) (b : UniformSpace.Completion Q) = ⟪a, b⟫_ℝ :=
  complInner_coe a b

open TaylorComplex in
private theorem lax_selfAdjoint_spectrum_contradiction_of_ips
    {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    {r₀ : E} (hr₀ : 0 < Φ r₀ r₀)
    (L : E →L[ℝ] E) (hLSym : ∀ u v, Φ (L u) v = Φ u (L v))
    (hInv : ∀ lam : ℝ, ∃ M : E →L[ℝ] E,
      (L - lam • (1 : E →L[ℝ] E)) * M = 1 ∧ M * (L - lam • (1 : E →L[ℝ] E)) = 1)
    (ι : E →L[ℝ] H) (hι_inner : ∀ u v : E, ⟪ι u, ι v⟫_ℝ = Φ u v) (hι_dense : DenseRange ι) :
    False := by
  have hH_nt : Nontrivial H := by
    refine ⟨ι r₀, 0, fun h0 => ?_⟩
    have hsq : ‖ι r₀‖ ^ 2 = Φ r₀ r₀ := by rw [← real_inner_self_eq_norm_sq, hι_inner]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  -- Step 2: Lax symmetrization of `L` yields self-adjoint `Ltilde : H →L[ℝ] H`!
  obtain ⟨Ltilde, ⟨hLt_apply, hLt_sa, -⟩, -⟩ :=
    (p15_lax_symmetrization Φ hSym hPos L hLSym).2.2 ι hι_inner hι_dense
  -- Step 3: For every `lam : ℝ`, `Ltilde - lam • 1` is a unit in `H →L[ℝ] H`!
  have hReal_unit : ∀ lam : ℝ, IsUnit (Ltilde - lam • (1 : H →L[ℝ] H)) := by
    intro lam
    obtain ⟨M, hLM, hML⟩ := hInv lam
    have hLlam_sym : ∀ u v, Φ ((L - lam • (1 : E →L[ℝ] E)) u) v = Φ u ((L - lam • (1 : E →L[ℝ] E)) v) := by
      intro u v
      change Φ (L u - lam • u) v = Φ u (L v - lam • v)
      simp only [map_sub, sub_apply, map_smul, smul_apply,
        smul_eq_mul, hLSym u v]
    have hMsym : ∀ u v, Φ (M u) v = Φ u (M v) := by
      intro u v
      have h1 : (L - lam • (1 : E →L[ℝ] E)) (M v) = v := congrArg (fun T : E →L[ℝ] E => T v) hLM
      have h2 : (L - lam • (1 : E →L[ℝ] E)) (M u) = u := congrArg (fun T : E →L[ℝ] E => T u) hLM
      calc Φ (M u) v = Φ (M u) ((L - lam • (1 : E →L[ℝ] E)) (M v)) := by rw [h1]
        _ = Φ ((L - lam • (1 : E →L[ℝ] E)) (M u)) (M v) := (hLlam_sym (M u) (M v)).symm
        _ = Φ u (M v) := by rw [h2]
    obtain ⟨Mtilde, ⟨hMt_apply, -, -⟩, -⟩ :=
      (p15_lax_symmetrization Φ hSym hPos M hMsym).2.2 ι hι_inner hι_dense
    have hR : (Ltilde - lam • (1 : H →L[ℝ] H)) * Mtilde = 1 := by
      refine ContinuousLinearMap.ext fun h =>
        congrFun (hι_dense.equalizer ((Ltilde - lam • (1 : H →L[ℝ] H)) * Mtilde).continuous
          (1 : H →L[ℝ] H).continuous (funext fun u => ?_)) h
      change Ltilde (Mtilde (ι u)) - lam • Mtilde (ι u) = ι u
      rw [hMt_apply u, hLt_apply (M u), ← map_smul, ← map_sub]
      congr 1
      exact congrArg (fun T : E →L[ℝ] E => T u) hLM
    have hL : Mtilde * (Ltilde - lam • (1 : H →L[ℝ] H)) = 1 := by
      refine ContinuousLinearMap.ext fun h =>
        congrFun (hι_dense.equalizer (Mtilde * (Ltilde - lam • (1 : H →L[ℝ] H))).continuous
          (1 : H →L[ℝ] H).continuous (funext fun u => ?_)) h
      change Mtilde (Ltilde (ι u) - lam • ι u) = ι u
      rw [hLt_apply u, ← map_smul, ← map_sub, hMt_apply]
      congr 1
      exact congrArg (fun T : E →L[ℝ] E => T u) hML
    exact ⟨⟨Ltilde - lam • 1, Mtilde, hR, hL⟩, rfl⟩
  -- Step 4: For `a, b : ℝ` with `b ≠ 0`, `T = (Ltilde - a • 1)^2 + b^2 • 1` is a unit in `H →L[ℝ] H`!
  have hQuad_unit : ∀ (a b : ℝ), b ≠ 0 →
      IsUnit ((Ltilde - a • (1 : H →L[ℝ] H)) * (Ltilde - a • (1 : H →L[ℝ] H)) + (b ^ 2) • (1 : H →L[ℝ] H)) := by
    intro a b hb
    set A : H →L[ℝ] H := Ltilde - a • (1 : H →L[ℝ] H)
    set T : H →L[ℝ] H := A * A + (b ^ 2) • (1 : H →L[ℝ] H)
    have h1_adj : (1 : H →L[ℝ] H)† = 1 := ContinuousLinearMap.adjoint_id
    have hA_sa : A† = A := by
      simp only [A, map_sub, map_smul, h1_adj, hLt_sa]
    have hT_sa : T† = T := by
      change (A.comp A + (b ^ 2) • (1 : H →L[ℝ] H))† = A.comp A + (b ^ 2) • (1 : H →L[ℝ] H)
      rw [map_add, ContinuousLinearMap.adjoint_comp, map_smul, hA_sa, h1_adj]
    have hcoerc : ∀ h : H, b ^ 2 * ‖h‖ ^ 2 ≤ ⟪T h, h⟫_ℝ := fun h => by
      have h1 : ⟪T h, h⟫_ℝ = ⟪A (A h), h⟫_ℝ + b ^ 2 * ⟪h, h⟫_ℝ := by
        change ⟪A (A h) + (b ^ 2) • h, h⟫_ℝ = _
        rw [inner_add_left, real_inner_smul_left]
      have h2 : ⟪A (A h), h⟫_ℝ = ‖A h‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hA_sa, real_inner_self_eq_norm_sq]
      rw [h1, h2, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖A h‖]
    have hlow : ∀ h : H, b ^ 2 * ‖h‖ ≤ ‖T h‖ := fun h => by
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        have hcs : ⟪T h, h⟫_ℝ ≤ ‖T h‖ * ‖h‖ := real_inner_le_norm (T h) h
        have hle : b ^ 2 * ‖h‖ * ‖h‖ ≤ ‖T h‖ * ‖h‖ := by linarith [hcoerc h]
        exact le_of_mul_le_mul_right hle hhpos
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hT_inj : Function.Injective T := fun h₁ h₂ heq => by
      have h0 : ‖T (h₁ - h₂)‖ = 0 := by rw [map_sub, heq, sub_self, norm_zero]
      have hle := hlow (h₁ - h₂)
      rw [h0] at hle
      have hnorm0 : ‖h₁ - h₂‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hb2_pos) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hT_closed : IsClosed (LinearMap.range (T : H →ₗ[ℝ] H) : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hlim
      choose x hx using hu
      have hx' : ∀ k, T (x k) = u k := hx
      have hcauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (b ^ 2 * ε) (by positivity)
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := hlow (x m - x n)
        rw [map_sub, hx' m, hx' n] at h1
        have h2 := hN m hm n hn
        rw [dist_eq_norm] at h2
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2) (sq_nonneg b)
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hTx : Tendsto (fun n => T (x n)) atTop (nhds (T x₀)) :=
        T.continuous.continuousAt.tendsto.comp hx₀
      have hTx_eq : (fun n => T (x n)) = u := funext hx'
      rw [hTx_eq] at hTx
      exact ⟨x₀, tendsto_nhds_unique hTx hlim⟩
    have hT_range_top : LinearMap.range (T : H →ₗ[ℝ] H) = ⊤ := by
      have horth : (LinearMap.range (T : H →ₗ[ℝ] H))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hTv0 : T v = 0 := by
          have h0 : ⟪T v, v⟫_ℝ = 0 := hv (T v) ⟨v, rfl⟩
          have hle := hcoerc v
          rw [h0] at hle
          have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hb2_pos
          have hnv : ‖v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg ‖v‖))
          rw [norm_eq_zero.mp hnv, map_zero]
        exact hT_inj (by rw [hTv0, map_zero])
      have : CompleteSpace (LinearMap.range (T : H →ₗ[ℝ] H)) := hT_closed.completeSpace_coe
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range (T : H →ₗ[ℝ] H)), horth,
        Submodule.bot_orthogonal_eq_top]
    let eT : H ≃L[ℝ] H :=
      ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_inj) hT_range_top
    refine ⟨⟨T, (eT.symm : H →L[ℝ] H), ?_, ?_⟩, rfl⟩
    · ext h; change T (eT.symm h) = h; exact eT.apply_symm_apply h
    · ext h; change eT.symm (T h) = h; exact eT.symm_apply_apply h
  -- Step 5: Complexify `Ltilde` on `TaylorComplex H` and contradict `spectrum_nonempty_complex`!
  let : Nontrivial (TaylorComplex H) := by
    obtain ⟨h1, h2, hne⟩ := hH_nt
    exact ⟨⟨h1, 0⟩, ⟨h2, 0⟩, fun heq => hne (congrArg TaylorComplex.re heq)⟩
  obtain ⟨μ, hμ⟩ := spectrum_nonempty_complex (TaylorComplex.complexifyCLM Ltilde)
  -- Helper: `IsUnit S` on `H` implies `IsUnit (complexifyCLM S)` on `TaylorComplex H`!
  have hcomp_unit : ∀ S : H →L[ℝ] H, IsUnit S → IsUnit (TaylorComplex.complexifyCLM S) := by
    rintro S ⟨u, rfl⟩
    refine ⟨⟨TaylorComplex.complexifyCLM u.val, TaylorComplex.complexifyCLM u.inv, ?_, ?_⟩, rfl⟩
    · rw [← TaylorComplex.complexifyCLM_mul, u.val_inv, TaylorComplex.complexifyCLM_one]
    · rw [← TaylorComplex.complexifyCLM_mul, u.inv_val, TaylorComplex.complexifyCLM_one]
  set a : ℝ := μ.re
  set b : ℝ := μ.im
  by_cases hb : b = 0
  · have hμ_eq : μ = (a : ℂ) := Complex.ext rfl (by simp [a, b, hb])
    have hu : IsUnit (complexifyCLM (Ltilde - a • (1 : H →L[ℝ] H))) :=
      hcomp_unit _ (hReal_unit a)
    have heq : complexifyCLM (Ltilde - a • (1 : H →L[ℝ] H)) =
        complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) := by
      rw [hμ_eq, complexifyCLM_sub, complexifyCLM_smul, complexifyCLM_one]
    rw [heq] at hu
    have hu' : IsUnit (μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) - complexifyCLM Ltilde) := by
      have : μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) - complexifyCLM Ltilde =
          -(complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) := by abel
      rw [this]
      obtain ⟨W, hW⟩ := hu
      exact ⟨⟨-W.val, -W.inv, by simp, by simp⟩, by simp [hW]⟩
    exact hμ (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hu')
  · have hu : IsUnit (complexifyCLM
        ((Ltilde - a • (1 : H →L[ℝ] H)) * (Ltilde - a • (1 : H →L[ℝ] H)) + (b ^ 2) • (1 : H →L[ℝ] H))) :=
      hcomp_unit _ (hQuad_unit a b hb)
    have hfac : (complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) *
        (complexifyCLM Ltilde - (starRingEnd ℂ μ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) =
        complexifyCLM ((Ltilde - a • (1 : H →L[ℝ] H)) * (Ltilde - a • (1 : H →L[ℝ] H)) +
          (b ^ 2) • (1 : H →L[ℝ] H)) := by
      have h1 : complexifyCLM ((Ltilde - a • (1 : H →L[ℝ] H)) * (Ltilde - a • (1 : H →L[ℝ] H)) +
            (b ^ 2) • (1 : H →L[ℝ] H)) =
          (complexifyCLM Ltilde - (a : ℂ) • 1) * (complexifyCLM Ltilde - (a : ℂ) • 1) +
            ((b ^ 2 : ℝ) : ℂ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) := by
        rw [complexifyCLM_add, complexifyCLM_mul, complexifyCLM_sub, complexifyCLM_smul,
          complexifyCLM_smul, complexifyCLM_one]
      rw [h1]
      have hμ_sum : μ + starRingEnd ℂ μ = ((2 * a : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [a]; ring
        · simp
      have hμ_mul : μ * starRingEnd ℂ μ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, a, b] <;> ring
      set X : TaylorComplex H →L[ℂ] TaylorComplex H := complexifyCLM Ltilde
      have hlhs : (X - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) *
            (X - (starRingEnd ℂ μ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) =
          X * X - (μ + starRingEnd ℂ μ) • X + (μ * starRingEnd ℂ μ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) := by
        simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          smul_smul, add_smul]
        rw [mul_comm (starRingEnd ℂ μ) μ]; abel
      have hrhs : (X - (a : ℂ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) *
            (X - (a : ℂ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) +
            ((b ^ 2 : ℝ) : ℂ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) =
          X * X - ((2 * a : ℝ) : ℂ) • X + ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) := by
        simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          smul_smul]
        have h2a : ((2 * a : ℝ) : ℂ) = (a : ℂ) + (a : ℂ) := by push_cast; ring
        have hab : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) = (a : ℂ) * (a : ℂ) + ((b ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h2a, hab, add_smul, add_smul]
        abel
      rw [hlhs, hrhs, hμ_sum, hμ_mul]
    have hcomm : Commute (complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H))
        (complexifyCLM Ltilde - (starRingEnd ℂ μ) • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) := by
      rw [Commute, SemiconjBy]
      simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul]
      rw [mul_comm μ (starRingEnd ℂ μ)]; abel
    rw [← hfac] at hu
    have hu_left : IsUnit (complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) :=
      (hcomm.isUnit_mul_iff.mp hu).1
    have hu' : IsUnit (μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) - complexifyCLM Ltilde) := by
      have : μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H) - complexifyCLM Ltilde =
          -(complexifyCLM Ltilde - μ • (1 : TaylorComplex H →L[ℂ] TaylorComplex H)) := by abel
      rw [this]
      obtain ⟨W, hW⟩ := hu_left
      exact ⟨⟨-W.val, -W.inv, by simp, by simp⟩, by simp [hW]⟩
    exact hμ (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hu')

/-- **Lax Self-Adjoint Spectral Contradiction (15-line `TaylorComplex` proof):**
If `Ê` is a real Banach space, `Φ̂` is a continuous symmetric PSD bilinear form on `Ê` with
`Φ̂ r̂₀ r̂₀ > 0`, `L : Ê →L[ℝ] Ê` is `Φ̂`-symmetric, and `L - lam • 1` has a two-sided bounded
inverse on `Ê` for EVERY `lam : ℝ`, we obtain `False`! -/
theorem lax_selfAdjoint_spectrum_contradiction
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    {r₀ : E} (hr₀ : 0 < Φ r₀ r₀)
    (L : E →L[ℝ] E) (hLSym : ∀ u v, Φ (L u) v = Φ u (L v))
    (hInv : ∀ lam : ℝ, ∃ M : E →L[ℝ] E,
      (L - lam • (1 : E →L[ℝ] E)) * M = 1 ∧ M * (L - lam • (1 : E →L[ℝ] E)) = 1) :
    False := by
  -- Step 1: Build the real Hilbert completion `H = Completion (E / rad Φ)` and `ι : E →L[ℝ] H`!
  let rad : Submodule ℝ E :=
    { carrier := {u : E | Φ u u = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by
        have huv : Φ u v = 0 := by
          have hcs := bilinform_cauchy_schwarz Φ hSym hPos u v
          rw [hu, zero_mul] at hcs
          nlinarith [sq_nonneg (Φ u v)]
        have hvu : Φ v u = 0 := by rw [hSym, huv]
        simp only [Set.mem_ofPred_eq, map_add, add_apply]
        rw [hu, hv, huv, hvu]; ring
      smul_mem' := fun c {u} hu => by
        simp only [Set.mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul]
        rw [hu]; ring }
  let Q := HilbertRenormOver ℝ (E ⧸ rad)
  have hΦ_well : ∀ u₁ u₂ v₁ v₂ : E,
      Submodule.Quotient.mk (p := rad) u₁ = Submodule.Quotient.mk u₂ →
      Submodule.Quotient.mk (p := rad) v₁ = Submodule.Quotient.mk v₂ →
      Φ u₁ v₁ = Φ u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv
    rw [Submodule.Quotient.eq] at hu hv
    have hzero : ∀ w z : E, w ∈ rad → Φ w z = 0 := fun w z hw => by
      have hcs := bilinform_cauchy_schwarz Φ hSym hPos w z
      change Φ w w = 0 at hw
      rw [hw, zero_mul] at hcs
      nlinarith [sq_nonneg (Φ w z)]
    have h1 : Φ u₁ v₁ - Φ u₂ v₁ = 0 := by
      rw [← sub_apply, ← map_sub]
      exact hzero (u₁ - u₂) v₁ hu
    have h2 : Φ u₂ v₁ - Φ u₂ v₂ = 0 := by
      rw [← map_sub, hSym]
      exact hzero (v₁ - v₂) u₂ hv
    linarith
  let qInner : Q → Q → ℝ := fun x y =>
    Quotient.lift₂ (fun u v => Φ u v) (fun u₁ v₁ u₂ v₂ hu hv =>
      hΦ_well u₁ u₂ v₁ v₂ (Quotient.sound hu) (Quotient.sound hv)) x.val y.val
  let cd : InnerProductSpace.Core ℝ Q :=
    { inner := qInner
      conj_inner_symm := by
        rintro ⟨x⟩ ⟨y⟩
        refine Quotient.inductionOn₂ x y fun u v => ?_
        change Φ v u = Φ u v
        exact hSym v u
      re_inner_nonneg := by
        rintro ⟨x⟩
        refine Quotient.inductionOn x fun u => ?_
        change 0 ≤ Φ u u
        exact hPos u
      add_left := by
        rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
        refine Quotient.inductionOn₃ x y z fun u v w => ?_
        change Φ (u + v) w = Φ u w + Φ v w; simp
      smul_left := by
        rintro ⟨x⟩ ⟨y⟩ r
        refine Quotient.inductionOn₂ x y fun u v => ?_
        change Φ (r • u) v = r * Φ u v; simp
      definite := by
        rintro ⟨x⟩ hx
        apply HilbertRenormOver.ext
        exact Quotient.inductionOn x (fun u hu => (Submodule.Quotient.mk_eq_zero rad).mpr hu) hx }
  let : NormedAddCommGroup Q := cd.toNormedAddCommGroup
  let : NormedSpace ℝ Q :=
    { norm_smul_le := fun r ⟨x⟩ => Quotient.inductionOn x fun u => by
        change Real.sqrt (Φ (r • u) (r • u)) ≤ ‖r‖ * Real.sqrt (Φ u u)
        rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
          ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  let : InnerProductSpace ℝ Q :=
    { toNormedSpace := inferInstance
      inner := qInner
      norm_sq_eq_re_inner := fun x => by
        change (Real.sqrt (qInner x x)) ^ 2 = qInner x x
        exact Real.sq_sqrt (cd.re_inner_nonneg x)
      conj_inner_symm := cd.conj_inner_symm
      add_left := cd.add_left
      smul_left := cd.smul_left }
  let H := UniformSpace.Completion Q
  let qmk : E → Q := fun u => ⟨Submodule.Quotient.mk (p := rad) u⟩
  let ι : E →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun u => (qmk u : H)
        map_add' := fun u v => by
          change ((qmk (u + v) : Q) : H) = _
          have : qmk (u + v) = qmk u + qmk v := HilbertRenormOver.ext (rad.mkQ.map_add u v)
          rw [this, UniformSpace.Completion.coe_add]
        map_smul' := fun r u => by
          change ((qmk (r • u) : Q) : H) = _
          have : qmk (r • u) = r • qmk u := HilbertRenormOver.ext (rad.mkQ.map_smul r u)
          rw [this, UniformSpace.Completion.coe_smul]; rfl }
      (Real.sqrt ‖Φ‖) fun u => by
        change ‖((qmk u : Q) : H)‖ ≤ Real.sqrt ‖Φ‖ * ‖u‖
        rw [UniformSpace.Completion.norm_coe]
        change Real.sqrt (Φ u u) ≤ Real.sqrt ‖Φ‖ * ‖u‖
        have hle : Φ u u ≤ ‖Φ‖ * ‖u‖ ^ 2 := by
          have h1 := (Φ u).le_opNorm u
          have h2 := Φ.le_opNorm u
          calc Φ u u ≤ ‖Φ u u‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
            _ ≤ ‖Φ u‖ * ‖u‖ := h1
            _ ≤ (‖Φ‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
            _ = ‖Φ‖ * ‖u‖ ^ 2 := by ring
        calc Real.sqrt (Φ u u) ≤ Real.sqrt (‖Φ‖ * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt ‖Φ‖ * Real.sqrt (‖u‖ ^ 2) := Real.sqrt_mul (norm_nonneg Φ) _
          _ = Real.sqrt ‖Φ‖ * ‖u‖ := by rw [Real.sqrt_sq (norm_nonneg u)]
  have hι_inner : ∀ u v : E,
      @inner ℝ H (completionInnerProductSpace (Q := Q)).toInner (ι u) (ι v) = Φ u v := fun u v =>
    completionInnerProductSpace_coe (Q := Q) (qmk u) (qmk v)
  have hι_dense : DenseRange ι := by
    have hsurj : Function.Surjective qmk := fun q => by
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective rad q.val
      exact ⟨u, HilbertRenormOver.ext hu⟩
    exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
      (UniformSpace.Completion.continuous_coe Q)
  exact @lax_selfAdjoint_spectrum_contradiction_of_ips E H _ _ _ _
    (completionInnerProductSpace (Q := Q)) _ Φ hSym hPos r₀ hr₀ L hLSym hInv ι hι_inner hι_dense

/-- Any normed space with two linearly independent vectors has a connected unit sphere. -/
theorem isConnected_unitSphere_of_two_indep
    {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u v : N} (hu : ‖u‖ = 1) (hv : v ≠ 0) (hindep : ∀ c : ℝ, v ≠ c • u) :
    IsConnected {y : N | ‖y‖ = 1} := by
  have hS_ne : ({y : N | ‖y‖ = 1} : Set N).Nonempty := ⟨u, hu⟩
  -- Path-connect any `a, b ∈ S` with `a + b ≠ 0` via `t ↦ ((1 - t) a + t b) / ‖...‖`!
  have hjoin : ∀ a b : N, ‖a‖ = 1 → ‖b‖ = 1 → a + b ≠ 0 →
      JoinedIn {y : N | ‖y‖ = 1} a b := by
    intro a b ha hb hab
    have hne : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0 := by
      rintro ⟨t, ht0, ht1⟩ h0
      by_cases ht_half : t = 1 / 2
      · subst ht_half
        have h1 : (1 / 2 : ℝ) • (a + b) = 0 := by
          rw [smul_add]; convert h0 using 1; norm_num
        exact hab ((smul_eq_zero.mp h1).resolve_left (by norm_num))
      · have hnorm_eq : ‖(1 - t) • a‖ = ‖t • b‖ := by
          have : (1 - t) • a = -(t • b) := eq_neg_of_add_eq_zero_left h0
          rw [this, norm_neg]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb, mul_one, mul_one,
          abs_of_nonneg (by linarith), abs_of_nonneg ht0] at hnorm_eq
        exact ht_half (by linarith)
    refine ⟨{ toFun := fun t => ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖⁻¹ • ((1 - (t : ℝ)) • a + (t : ℝ) • b)
              continuous_toFun := by
                have hseg : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (1 - (t : ℝ)) • a + (t : ℝ) • b) :=
                  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                    (continuous_subtype_val.smul continuous_const)
                exact (hseg.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hseg
              source' := by simp [ha]
              target' := by simp [hb] }, fun t => ?_⟩
    have hpos : 0 < ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖ := norm_pos_iff.mpr (hne t)
    change ‖‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖⁻¹ • ((1 - (t : ℝ)) • a + (t : ℝ) • b)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  -- Every `y ∈ S` is joined to `u` (either directly if `y + u ≠ 0`, or via `v / ‖v‖` if `y = -u`)!
  have hpath : IsPathConnected {y : N | ‖y‖ = 1} := by
    refine ⟨u, hu, fun y hy => ?_⟩
    by_cases hyu : u + y ≠ 0
    · exact hjoin u y hu hy hyu
    · push Not at hyu
      have hy_neg : y = -u := eq_neg_of_add_eq_zero_right hyu
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : N := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have huw : u + w ≠ 0 := by
        intro h0
        have : v = (-‖v‖) • u := by
          have hw_neg : w = -u := eq_neg_of_add_eq_zero_right h0
          calc v = ‖v‖ • w := by simp only [w, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
            _ = ‖v‖ • (-u) := by rw [hw_neg]
            _ = (-‖v‖) • u := by rw [smul_neg, neg_smul]
        exact hindep (-‖v‖) this
      have hwy : w + y ≠ 0 := by
        intro h0
        rw [hy_neg] at h0
        have hw_eq : w = u := by
          have : w - u = 0 := by simpa [sub_eq_add_neg] using h0
          exact sub_eq_zero.mp this
        have : v = ‖v‖ • u := by
          calc v = ‖v‖ • w := by simp only [w, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
            _ = ‖v‖ • u := by rw [hw_eq]
        exact hindep ‖v‖ this
      exact (hjoin u w hu hw huw).trans (hjoin w y hw hy hwy)
  exact hpath.isConnected

/-- Microtransitive connected sphere implies transitive isometry group on the sphere. -/
theorem transitive_of_isMicrotransitive_and_connected
    {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (hMT : IsMicrotransitive N) (hConn : IsConnected {y : N | ‖y‖ = 1}) :
    ∀ x y : N, ‖x‖ = 1 → ‖y‖ = 1 → ∃ T : N ≃ₗᵢ[ℝ] N, T x = y := by
  intro x y hx hy
  obtain ⟨δ, hδ, hstep⟩ := hMT 1 zero_lt_one
  let S : Set N := {z : N | ‖z‖ = 1}
  let O : Set N := {z ∈ S | ∃ T : N ≃ₗᵢ[ℝ] N, T x = z}
  have hO_ne : O.Nonempty := ⟨x, hx, LinearIsometryEquiv.refl ℝ N, rfl⟩
  have hO_open : IsOpen (Subtype.val ⁻¹' O : Set S) := by
    rw [Metric.isOpen_iff]
    rintro ⟨z, hzS⟩ ⟨_, T, hTx⟩
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨w, hwS⟩ hwdist
    have hzw : ‖z - w‖ < δ := by
      simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hwdist
    obtain ⟨U, hUzw, -⟩ := hstep z w hzS hwS hzw
    exact ⟨hwS, T.trans U, by simp [hTx, hUzw]⟩
  have hO_closed : IsClosed (Subtype.val ⁻¹' O : Set S) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨z, hzS⟩ hznot
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨w, hwS⟩ hwdist hwO
    rcases hwO with ⟨_, T, hTx⟩
    have hwz : ‖w - z‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hwdist
    obtain ⟨U, hUwz, -⟩ := hstep w z hwS hzS hwz
    exact hznot ⟨hzS, T.trans U, by simp [hTx, hUwz]⟩
  have : ConnectedSpace S := Subtype.connectedSpace hConn
  have hclopen : IsClopen (Subtype.val ⁻¹' O : Set S) := ⟨hO_closed, hO_open⟩
  have hpre_ne : (Subtype.val ⁻¹' O : Set S).Nonempty :=
    ⟨⟨x, hx⟩, hx, LinearIsometryEquiv.refl ℝ N, rfl⟩
  have huniv : (Subtype.val ⁻¹' O : Set S) = Set.univ :=
    isClopen_iff.mp hclopen |>.resolve_left hpre_ne.ne_empty
  have hy_mem : (⟨y, hy⟩ : S) ∈ (Subtype.val ⁻¹' O : Set S) := by rw [huniv]; trivial
  exact hy_mem.2

/-- Non-surjectivity separation lemma (20-line iterative open-mapping contrapositive +
Hahn–Banach): if `Θ : G →L[ℝ] Y` between real Banach spaces is NOT surjective, then for every
`M > 0` there exists `ψ : Y` with `‖ψ‖ = 1` and `∀ T : G, ‖T‖ ≤ M → 1 / 4 ≤ ‖ψ - Θ T‖`. -/
theorem exists_unit_far_of_not_surjective
    {G Y : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Θ : G →L[ℝ] Y) (hNotSurj : ¬ Function.Surjective Θ) (M : ℝ) (hM : 0 < M) :
    ∃ ψ : Y, ‖ψ‖ = 1 ∧ ∀ T : G, ‖T‖ ≤ M → (1 / 4 : ℝ) ≤ ‖ψ - Θ T‖ := by
  let K : Set Y := closure (Θ '' Metric.closedBall (0 : G) M)
  have hK_closed : IsClosed K := isClosed_closure
  have hK_conv : Convex ℝ K := ((convex_closedBall (0 : G) M).linear_image Θ.toLinearMap).closure
  have hK_symm : ∀ z ∈ K, -z ∈ K := by
    intro z hz
    have hpre : (fun y : Y => -y) '' (Θ '' Metric.closedBall (0 : G) M) ⊆ Θ '' Metric.closedBall (0 : G) M := by
      rintro _ ⟨_, ⟨T, hTM, rfl⟩, rfl⟩
      exact ⟨-T, by simpa using hTM, map_neg Θ T⟩
    have hcont : Continuous (fun y : Y => -y) := continuous_neg
    have h1 : -z ∈ closure ((fun y : Y => -y) '' (Θ '' Metric.closedBall (0 : G) M)) :=
      image_closure_subset_closure_image hcont ⟨z, hz, rfl⟩
    exact closure_mono hpre h1
  -- Step 1: `Metric.closedBall (0 : Y) (1 / 2)` is NOT contained in `K` (otherwise Banach iteration
  -- proves `Θ` is surjective)!
  have hNotSub : ¬ Metric.closedBall (0 : Y) (1 / 2) ⊆ K := by
    intro hSub
    apply hNotSurj
    intro y
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    -- Scale to `y₀` with `‖y₀‖ = 1 / 2`!
    suffices hhalf : ∀ w : Y, ‖w‖ ≤ 1 / 2 → ∃ T : G, Θ T = w by
      obtain ⟨T, hT⟩ := hhalf ((1 / (2 * ‖y‖)) • y) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp [hypos.ne']; linarith)
      refine ⟨(2 * ‖y‖) • T, ?_⟩
      rw [map_smul, hT, smul_smul]; field_simp [hypos.ne']; simp
    intro w hw
    -- Iterative approximation: `w_0 = w`, pick `T_n` with `‖T_n‖ ≤ 2⁻ⁿ M` and `‖w_n - Θ T_n‖ ≤ 2⁻(n+1) / 2`!
    have hstep : ∀ (n : ℕ) (r : Y), ‖r‖ ≤ (1 / 2 : ℝ) ^ (n + 1) →
        ∃ T : G, ‖T‖ ≤ (1 / 2 : ℝ) ^ n * M ∧ ‖r - Θ T‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      intro n r hr
      have hscal : ‖((2 : ℝ) ^ n) • r‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc (2 : ℝ) ^ n * ‖r‖ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      have hmemK : ((2 : ℝ) ^ n) • r ∈ K := hSub (by simpa [Metric.mem_closedBall, dist_zero_right] using hscal)
      rw [Metric.mem_closure_iff] at hmemK
      obtain ⟨_, ⟨S, hSM, rfl⟩, hdist⟩ := hmemK (1 / 4) (by norm_num)
      refine ⟨(1 / 2 : ℝ) ^ n • S, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hSM) (by positivity)
      · have h1 : r - Θ ((1 / 2 : ℝ) ^ n • S) = (1 / 2 : ℝ) ^ n • (((2 : ℝ) ^ n) • r - Θ S) := by
          rw [map_smul, smul_sub, smul_smul, ← mul_pow]; norm_num
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [dist_eq_norm] at hdist
        calc (1 / 2 : ℝ) ^ n * ‖(2 : ℝ) ^ n • r - Θ S‖
            ≤ (1 / 2 : ℝ) ^ n * (1 / 4) := mul_le_mul_of_nonneg_left hdist.le (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 2) := by rw [pow_add]; norm_num
    let St (n : ℕ) := {r : Y // ‖r‖ ≤ (1 / 2 : ℝ) ^ (n + 1)}
    let stInit : St 0 := ⟨w, by simpa using hw⟩
    let stStep : ∀ n : ℕ, St n → St (n + 1) := fun n st =>
      let h := hstep n st.1 st.2
      ⟨st.1 - Θ (Classical.choose h), (Classical.choose_spec h).2⟩
    let stSeq : ∀ n : ℕ, St n := fun n => Nat.rec stInit stStep n
    let Tseq : ℕ → G := fun n => Classical.choose (hstep n (stSeq n).1 (stSeq n).2)
    have hTn : ∀ n : ℕ, ‖Tseq n‖ ≤ (1 / 2 : ℝ) ^ n * M :=
      fun n => (Classical.choose_spec (hstep n (stSeq n).1 (stSeq n).2)).1
    have htele : ∀ N : ℕ, w - Θ (∑ n ∈ Finset.range N, Tseq n) = (stSeq N).1 := by
      intro N; induction N with
      | zero => simp [stSeq, stInit]
      | succ m ih => rw [Finset.sum_range_succ, map_add, sub_add_eq_sub_sub, ih]
    have hsumm : Summable Tseq :=
      Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ n * M)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right M) hTn
    refine ⟨∑' n : ℕ, Tseq n, ?_⟩
    have hlim1 : Tendsto (fun N : ℕ => w - Θ (∑ n ∈ Finset.range N, Tseq n))
        atTop (nhds (w - Θ (∑' n : ℕ, Tseq n))) :=
      tendsto_const_nhds.sub (Θ.continuous.continuousAt.tendsto.comp hsumm.hasSum.tendsto_sum_nat)
    have hlim2 : Tendsto (fun N : ℕ => (stSeq N).1) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun N => (stSeq N).2)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
    simp_rw [htele] at hlim1
    exact (sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)).symm
  -- Step 2: Separate `w₀ ∈ closedBall 0 (1/2) \ K` from closed convex balanced `K` by Hahn–Banach!
  rw [Set.not_subset] at hNotSub
  obtain ⟨w₀, hw0_ball, hw0_notK⟩ := hNotSub
  have hw0_norm : ‖w₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw0_ball
  obtain ⟨f, u, hfu_K, hfu_w0⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hw0_notK
  have h0K : (0 : Y) ∈ K := subset_closure ⟨0, by simp [hM.le], map_zero Θ⟩
  have hu_pos : 0 < u := by linarith [hfu_K 0 h0K, map_zero f]
  have hf_ne : f ≠ 0 := by
    intro hf0; rw [hf0, zero_apply] at hfu_w0; linarith
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  set g : StrongDual ℝ Y := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
  have hg_K : ∀ z ∈ K, g z < 1 / 2 := fun z hz => by
    have h1 : f z < f w₀ := (hfu_K z hz).trans hfu_w0
    have h2 : f w₀ ≤ ‖f‖ * (1 / 2) := by
      calc f w₀ ≤ |f w₀| := le_abs_self _
        _ = ‖f w₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖w₀‖ := f.le_opNorm w₀
        _ ≤ ‖f‖ * (1 / 2) := mul_le_mul_of_nonneg_left hw0_norm hf_pos.le
    change ‖f‖⁻¹ * f z < 1 / 2
    rw [← div_eq_inv_mul, div_lt_iff₀ hf_pos]
    linarith
  -- Pick unit `ψ : Y` with `g ψ ≥ 3 / 4`!
  have hex : ∃ v : Y, v ≠ 0 ∧ (3 / 4 : ℝ) * ‖v‖ < ‖g v‖ := by
    by_contra hall; push Not at hall
    have hle : ‖g‖ ≤ 3 / 4 := ContinuousLinearMap.opNorm_le_bound g (by norm_num) fun v => by
      by_cases hv : v = 0
      · simp [hv]
      · exact hall v hv
    linarith
  obtain ⟨v, hv0, hgv⟩ := hex
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let ψ0 : Y := ‖v‖⁻¹ • v
  have hψ0_norm : ‖ψ0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
  have hψ0_val : 3 / 4 < |g ψ0| := by
    rw [show ψ0 = ‖v‖⁻¹ • v from rfl, map_smul, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hvpos, ← div_eq_inv_mul, lt_div_iff₀ hvpos]
    simpa [Real.norm_eq_abs] using hgv
  obtain ⟨ψ, hψ_norm, hψ_val⟩ : ∃ ψ : Y, ‖ψ‖ = 1 ∧ 3 / 4 < g ψ := by
    rcases le_or_gt 0 (g ψ0) with hp | hn
    · exact ⟨ψ0, hψ0_norm, by rwa [abs_of_nonneg hp] at hψ0_val⟩
    · refine ⟨-ψ0, by rw [norm_neg, hψ0_norm], ?_⟩
      rw [map_neg]; rwa [abs_of_neg hn] at hψ0_val
  refine ⟨ψ, hψ_norm, fun T hTM => ?_⟩
  have hΘT_K : Θ T ∈ K := subset_closure ⟨T, by simpa [Metric.mem_closedBall, dist_zero_right] using hTM, rfl⟩
  have h1 : g (ψ - Θ T) ≤ ‖ψ - Θ T‖ := by
    calc g (ψ - Θ T) ≤ |g (ψ - Θ T)| := le_abs_self _
      _ = ‖g (ψ - Θ T)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖ψ - Θ T‖ := g.le_opNorm _
      _ = ‖ψ - Θ T‖ := by rw [hg_norm, one_mul]
  rw [map_sub] at h1
  linarith [hg_K (Θ T) hΘT_K]

private theorem exp_smul_apply_eq_tsum
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (S : Y →L[ℝ] Y) (t : ℝ) (y : Y) :
    NormedSpace.exp (t • S) y = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • ((t • S) ^ n) y := by
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (t • S) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖t • S‖ ^ n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖t • S‖) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (by positivity)
  rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • S)]
  change (ContinuousLinearMap.apply ℝ Y y) (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • S) ^ n) = _
  rw [(ContinuousLinearMap.apply ℝ Y y).map_tsum hsumm]
  rfl

private theorem isExpSkewHermitian_zero
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsExpSkewHermitian (0 : X →L[ℝ] X) :=
  fun _ _ => by simp [NormedSpace.exp_zero]

private theorem isExpSkewHermitian_conj
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : X ≃ₗᵢ[ℝ] X) {S₀ : X →L[ℝ] X} (hS₀ : IsExpSkewHermitian S₀) :
    IsExpSkewHermitian ((D : X →L[ℝ] X) * S₀ * (D.symm : X →L[ℝ] X)) := by
  let S : X →L[ℝ] X := (D : X →L[ℝ] X) * S₀ * (D.symm : X →L[ℝ] X)
  intro t η
  have hpow : ∀ n : ℕ, ((t • S) ^ n) η = D (((t • S₀) ^ n) (D.symm η)) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change t • S (((t • S) ^ m) η) = D (t • S₀ (((t • S₀) ^ m) (D.symm η)))
      rw [ih, map_smul]
      change t • D (S₀ (D.symm (D _))) = _
      rw [D.symm_apply_apply]
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • ((t • S₀) ^ n) (D.symm η)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (‖t • S₀‖ ^ n / (n.factorial : ℝ)) * ‖D.symm η‖)
      ((Real.summable_pow_div_factorial ‖t • S₀‖).mul_right ‖D.symm η‖) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    calc ((n.factorial : ℝ)⁻¹ : ℝ) * ‖((t • S₀) ^ n) (D.symm η)‖
        ≤ ((n.factorial : ℝ)⁻¹ : ℝ) * (‖(t • S₀) ^ n‖ * ‖D.symm η‖) :=
          mul_le_mul_of_nonneg_left (((t • S₀) ^ n).le_opNorm _) (by positivity)
      _ ≤ ((n.factorial : ℝ)⁻¹ : ℝ) * (‖t • S₀‖ ^ n * ‖D.symm η‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (norm_nonneg _)) (by positivity)
      _ = (‖t • S₀‖ ^ n / (n.factorial : ℝ)) * ‖D.symm η‖ := by rw [div_eq_inv_mul]; ring
  have hconj : NormedSpace.exp (t • S) η = D (NormedSpace.exp (t • S₀) (D.symm η)) := by
    rw [exp_smul_apply_eq_tsum S t η, exp_smul_apply_eq_tsum S₀ t (D.symm η)]
    change _ = (D : X →L[ℝ] X) (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • ((t • S₀) ^ n) (D.symm η))
    rw [(D : X →L[ℝ] X).map_tsum hsumm]
    congr 1; ext n; rw [hpow n, map_smul]; rfl
  rw [hconj, D.norm_map, hS₀ t (D.symm η), D.symm.norm_map]

private noncomputable def expLinearIsometryEquiv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : X →L[ℝ] X) (hU : IsExpSkewHermitian U) : X ≃ₗᵢ[ℝ] X :=
  { toLinearEquiv :=
      { toFun := fun z => NormedSpace.exp U z
        invFun := fun z => NormedSpace.exp (-U) z
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun z => by
          have h1 : NormedSpace.exp (-U) * NormedSpace.exp U = 1 := by
            rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; noncomm_ring),
              neg_add_cancel, NormedSpace.exp_zero]
          exact congrArg (fun T : X →L[ℝ] X => T z) h1
        right_inv := fun z => by
          have h1 : NormedSpace.exp U * NormedSpace.exp (-U) = 1 := by
            rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; noncomm_ring),
              add_neg_cancel, NormedSpace.exp_zero]
          exact congrArg (fun T : X →L[ℝ] X => T z) h1 }
    norm_map' := fun z => by
      change ‖NormedSpace.exp U z‖ = ‖z‖
      simpa [one_smul] using hU 1 z }

private theorem isExpSkewHermitian_neg_dualAdjoint
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A : X →L[ℝ] X} (hA : IsExpSkewHermitian A) :
    IsExpSkewHermitian (-(ContinuousLinearMap.compL ℝ X X ℝ).flip A) := by
  let : IsTopologicalRing (StrongDual ℝ X →L[ℝ] StrongDual ℝ X) :=
    isTopologicalRing_of_normedRing (StrongDual ℝ X →L[ℝ] StrongDual ℝ X)
  let S : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := -(ContinuousLinearMap.compL ℝ X X ℝ).flip A
  have hS_apply : ∀ φ : StrongDual ℝ X, S φ = -(φ.comp A) := fun _ => rfl
  have hexp_eq : ∀ (t : ℝ) (φ : StrongDual ℝ X),
      NormedSpace.exp (t • S) φ = φ.comp (NormedSpace.exp ((-t) • A)) := by
    intro t φ
    have hpow : ∀ n : ℕ, ((t • S) ^ n) φ = φ.comp (((-t) • A) ^ n) := by
      intro n; induction n with
      | zero => ext z; rfl
      | succ m ih =>
        rw [pow_succ', pow_succ]
        change t • S (((t • S) ^ m) φ) = _
        rw [ih, hS_apply]
        ext z; simp [neg_smul, smul_apply]
    have hsumm_A : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • ((-t) • A) ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖(-t) • A‖ ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖(-t) • A‖) fun n => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (by positivity)
    rw [exp_smul_apply_eq_tsum S t φ,
      BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) ((-t) • A)]
    change _ = (ContinuousLinearMap.compL ℝ X X ℝ φ) (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • ((-t) • A) ^ n)
    rw [(ContinuousLinearMap.compL ℝ X X ℝ φ).map_tsum hsumm_A]
    congr 1; funext n; rw [hpow n]; ext z
    change (n.factorial : ℝ)⁻¹ * φ ((((-t) • A) ^ n) z) =
      φ (((n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n) z)
    rw [smul_apply, map_smul, smul_eq_mul]
  intro t φ
  rw [hexp_eq t φ]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun z => ?_
    change ‖φ (NormedSpace.exp ((-t) • A) z)‖ ≤ ‖φ‖ * ‖z‖
    calc ‖φ (NormedSpace.exp ((-t) • A) z)‖ ≤ ‖φ‖ * ‖NormedSpace.exp ((-t) • A) z‖ := φ.le_opNorm _
      _ = ‖φ‖ * ‖z‖ := by rw [hA (-t) z]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    have hinv : NormedSpace.exp ((-t) • A) (NormedSpace.exp (t • A) z) = z := by
      have h1 : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
        rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by
          rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]),
          ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      exact congrArg (fun U : X →L[ℝ] X => U z) h1
    calc ‖φ z‖ = ‖(φ.comp (NormedSpace.exp ((-t) • A))) (NormedSpace.exp (t • A) z)‖ := by
          change _ = ‖φ (NormedSpace.exp ((-t) • A) (NormedSpace.exp (t • A) z))‖
          rw [hinv]
      _ ≤ ‖φ.comp (NormedSpace.exp ((-t) • A))‖ * ‖NormedSpace.exp (t • A) z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖φ.comp (NormedSpace.exp ((-t) • A))‖ * ‖z‖ := by rw [hA t z]

private theorem isLipschitzTransitive_of_equiv
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) {Λ : ℝ} (hY : IsLipschitzTransitiveOver ℝ Y Λ) :
    IsLipschitzTransitive X Λ := by
  intro x y hx hy
  obtain ⟨T, hTxy, hTn⟩ := hY (e x) (e y) (by rw [e.norm_map, hx]) (by rw [e.norm_map, hy])
  let T' : X ≃ₗᵢ[ℝ] X := (e.trans T).trans e.symm
  refine ⟨T', by simp [T', hTxy], ?_⟩
  have hnorm_eq : ‖(T' : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X‖ ≤
      ‖(T : Y →L[ℝ] Y) - ContinuousLinearMap.id ℝ Y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    change ‖e.symm (T (e z)) - z‖ ≤ _
    have heq : e.symm (T (e z) - e z) = e.symm (T (e z)) - z := by
      rw [map_sub, e.symm_apply_apply]
    rw [← heq, e.symm.norm_map]
    calc ‖T (e z) - e z‖ ≤ ‖(T : Y →L[ℝ] Y) - ContinuousLinearMap.id ℝ Y‖ * ‖e z‖ :=
          ContinuousLinearMap.le_opNorm ((T : Y →L[ℝ] Y) - ContinuousLinearMap.id ℝ Y) (e z)
      _ = ‖(T : Y →L[ℝ] Y) - ContinuousLinearMap.id ℝ Y‖ * ‖z‖ := by rw [e.norm_map]
  calc ‖(T' : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X‖
      ≤ ‖(T : Y →L[ℝ] Y) - ContinuousLinearMap.id ℝ Y‖ := hnorm_eq
    _ ≤ Λ * ‖e x - e y‖ := hTn
    _ = Λ * ‖x - y‖ := by rw [← map_sub e x y, e.norm_map]

private theorem exists_lt_of_dual_f0_lift
    {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [UniformConvexSpace N] (hUS_N : IsUniformlySmooth N)
    (hN_mt : IsMicrotransitive N) (hConn_N : IsConnected {y : N | ‖y‖ = 1})
    {x₀N : N} (hx0N_norm : ‖x₀N‖ = 1)
    {f₀N : StrongDual ℝ N} (hf0N_norm : ‖f₀N‖ ≤ 1) (hf0N_x0 : f₀N x₀N = 1)
    {Λ₀ : ℝ} (hΛ0_ge1 : 1 ≤ Λ₀)
    (hLift_f0 : ∀ ψ : StrongDual ℝ N, ψ x₀N = 0 →
      ∃ S : StrongDual ℝ N →L[ℝ] StrongDual ℝ N,
        IsExpSkewHermitian S ∧ S f₀N = ψ ∧ ‖S‖ ≤ Λ₀ * ‖ψ‖)
    (hBCH : DynkinBCHClosure.{u}) :
    ∃ Λdd : ℝ, 1 ≤ Λdd ∧ IsLipschitzTransitive N Λdd := by
  have hTrans_N := transitive_of_isMicrotransitive_and_connected hN_mt hConn_N
  have hUIT_dual : IsUniformInfTransitive (skewLieSetOver ℝ (StrongDual ℝ N)) Λ₀ := by
    intro φ Φ hφ hΦ_le hΦ_φ ψ hψ_ker
    obtain ⟨y, hy_eq⟩ := inclusionInDoubleDual_surjective (Y := N) Φ
    have hφy : φ y = 1 := by
      have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ N) => Ψ φ) hy_eq
      change φ y = Φ φ at h1; rw [h1, hΦ_φ]
    have hy_norm : ‖y‖ = 1 := by
      have h1 := (NormedSpace.inclusionInDoubleDualLi ℝ : N →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ N)).norm_map y
      change ‖NormedSpace.inclusionInDoubleDual ℝ N y‖ = ‖y‖ at h1
      have hle : ‖y‖ ≤ 1 := by rw [← h1, hy_eq]; exact hΦ_le
      have hge : 1 ≤ ‖y‖ := by
        have h2 := φ.le_opNorm y
        rw [hφ, one_mul, Real.norm_eq_abs, hφy, abs_one] at h2
        exact h2
      exact le_antisymm hle hge
    have hψy : ψ y = 0 := by
      have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ N) => Ψ ψ) hy_eq
      change ψ y = Φ ψ at h1; rw [h1, hψ_ker]
    obtain ⟨U, hUxy⟩ := hTrans_N x₀N y hx0N_norm hy_norm
    have hUf0 : dualPrecompOver U f₀N = φ := by
      refine supporting_functional_unique_of_isUniformlySmooth hUS_N hy_norm ⟨?_, ?_⟩ ⟨hφ.le, hφy⟩
      · have h1 := (dualPrecompOver U).norm_map f₀N
        rw [h1]; exact hf0N_norm
      · change f₀N (U.symm y) = 1
        rw [← hUxy, U.symm_apply_apply, hf0N_x0]
    let ψ₀ : StrongDual ℝ N := (dualPrecompOver U).symm ψ
    have hψ0_x0 : ψ₀ x₀N = 0 := by
      change ψ (U x₀N) = 0; rw [hUxy, hψy]
    obtain ⟨S₀, hS0_skew, hS0_f0, hS0_norm⟩ := hLift_f0 ψ₀ hψ0_x0
    let D : StrongDual ℝ N ≃ₗᵢ[ℝ] StrongDual ℝ N := dualPrecompOver U
    let S : StrongDual ℝ N →L[ℝ] StrongDual ℝ N :=
      (D : StrongDual ℝ N →L[ℝ] StrongDual ℝ N) * S₀ * (D.symm : StrongDual ℝ N →L[ℝ] StrongDual ℝ N)
    have hS_skew : IsExpSkewHermitian S := isExpSkewHermitian_conj D hS0_skew
    refine ⟨S, ⟨fun c x => S.map_smul c x, hS_skew⟩, ?_, ?_⟩
    · change D (S₀ (D.symm φ)) = ψ
      rw [show D.symm φ = f₀N by rw [← hUf0, D.symm_apply_apply], hS0_f0, D.apply_symm_apply]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
      change ‖D (S₀ (D.symm η))‖ ≤ Λ₀ * ‖ψ‖ * ‖η‖
      rw [D.norm_map]
      calc ‖S₀ (D.symm η)‖ ≤ ‖S₀‖ * ‖D.symm η‖ := S₀.le_opNorm _
        _ ≤ (Λ₀ * ‖ψ₀‖) * ‖η‖ := by
            rw [D.symm.norm_map]
            exact mul_le_mul_of_nonneg_right hS0_norm (norm_nonneg η)
        _ = Λ₀ * ‖ψ‖ * ‖η‖ := by rw [D.symm.norm_map]
  have hUS_dual : IsUniformlySmooth (StrongDual ℝ N) := isUniformlySmooth_strongDual_of_uniformConvex
  obtain ⟨τ₁, hτ1_pos, hmod_dual⟩ := hUS_dual (1 / 16) (by norm_num)
  set r₀ : ℝ := min (τ₁ / 2) (1 / (16 * Λ₀ ^ 2))
  have hr0_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr0_le : r₀ ≤ 1 / (16 * Λ₀ ^ 2) := min_le_right _ _
  have hSmoothMod : ∀ d : ℝ, 0 < d → d ≤ r₀ →
      2 * modulusOfSmoothness (StrongDual ℝ N) d ≤ (1 / 8 : ℝ) * d := fun d hd hdle => by
    have hd_lt : d < τ₁ := hdle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hτ1_pos))
    have hsup : modulusOfSmoothness (StrongDual ℝ N) d ≤ (1 / 16 : ℝ) * d := by
      unfold modulusOfSmoothness
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨x, y, hx, hy, rfl⟩
      set yhat : StrongDual ℝ N := d⁻¹ • y
      have hyhat : ‖yhat‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, hy, inv_mul_cancel₀ hd.ne']
      have hy_eq : d • yhat = y := by
        simp only [yhat, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      have h1 := hmod_dual d hd hd_lt x yhat hx hyhat
      rwa [hy_eq] at h1
    linarith
  have hNewton := p15_newton_bch hΛ0_ge1 hr0_pos hr0_le hSmoothMod
    (skewLieSetOver ℝ (StrongDual ℝ N))
    (isNormClosedLieSubalgebra_skewLieSetOver ℝ (StrongDual ℝ N))
    (fun _ hS => hS.2) hUIT_dual hBCH
  set Λstar : ℝ := max ((9 / 2 : ℝ) * Λ₀) (2 / r₀)
  have hΛstar_ge1 : 1 ≤ Λstar := le_trans (by linarith) (le_max_left _ _)
  have hDual_LT : IsLipschitzTransitiveOver ℝ (StrongDual ℝ N) Λstar := by
    intro φ ψ hφ hψ
    by_cases hclose : ‖ψ - φ‖ ≤ r₀
    · obtain ⟨U, hU_mem, hU_eq, -, hU_norm⟩ := hNewton φ ψ hφ hψ hclose
      refine ⟨expLinearIsometryEquiv U hU_mem.2, ?_, ?_⟩
      · exact hU_eq
      · change ‖NormedSpace.exp U - 1‖ ≤ Λstar * ‖φ - ψ‖
        rw [norm_sub_rev φ ψ]
        exact hU_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hclose
      obtain ⟨Φ₁, hΦ1_n, hΦ1_v⟩ := exists_dual_vector ℝ φ (by rw [hφ]; exact one_ne_zero)
      obtain ⟨y₁, hy1_eq⟩ := inclusionInDoubleDual_surjective (Y := N) Φ₁
      obtain ⟨Φ₂, hΦ2_n, hΦ2_v⟩ := exists_dual_vector ℝ ψ (by rw [hψ]; exact one_ne_zero)
      obtain ⟨y₂, hy2_eq⟩ := inclusionInDoubleDual_surjective (Y := N) Φ₂
      have hy1_n : ‖y₁‖ = 1 := by
        have h1 := (NormedSpace.inclusionInDoubleDualLi ℝ : N →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ N)).norm_map y₁
        change ‖NormedSpace.inclusionInDoubleDual ℝ N y₁‖ = ‖y₁‖ at h1; rw [← h1, hy1_eq, hΦ1_n]
      have hy2_n : ‖y₂‖ = 1 := by
        have h1 := (NormedSpace.inclusionInDoubleDualLi ℝ : N →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ N)).norm_map y₂
        change ‖NormedSpace.inclusionInDoubleDual ℝ N y₂‖ = ‖y₂‖ at h1; rw [← h1, hy2_eq, hΦ2_n]
      have hφy1 : φ y₁ = 1 := by
        have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ N) => Ψ φ) hy1_eq
        change φ y₁ = Φ₁ φ at h1; rw [h1, hΦ1_v]; simp [hφ]
      have hψy2 : ψ y₂ = 1 := by
        have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ N) => Ψ ψ) hy2_eq
        change ψ y₂ = Φ₂ ψ at h1; rw [h1, hΦ2_v]; simp [hψ]
      obtain ⟨U, hU12⟩ := hTrans_N y₁ y₂ hy1_n hy2_n
      refine ⟨dualPrecompOver U, ?_, ?_⟩
      · refine supporting_functional_unique_of_isUniformlySmooth hUS_N hy2_n ⟨?_, ?_⟩ ⟨hψ.le, hψy2⟩
        · rw [(dualPrecompOver U).norm_map]; exact hφ.le
        · change φ (U.symm y₂) = 1; rw [← hU12, U.symm_apply_apply, hφy1]
      · have hle2 : ‖((dualPrecompOver U : StrongDual ℝ N ≃ₗᵢ[ℝ] StrongDual ℝ N) :
            StrongDual ℝ N →L[ℝ] StrongDual ℝ N) - ContinuousLinearMap.id ℝ (StrongDual ℝ N)‖ ≤ 2 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η => ?_
          calc ‖dualPrecompOver U η - η‖ ≤ ‖dualPrecompOver U η‖ + ‖η‖ := norm_sub_le _ _
            _ = 2 * ‖η‖ := by rw [(dualPrecompOver U).norm_map]; ring
        have h2le : (2 : ℝ) ≤ Λstar * ‖φ - ψ‖ := by
          rw [norm_sub_rev φ ψ]
          have h1 : (2 : ℝ) = (2 / r₀) * r₀ := by field_simp [hr0_pos.ne']
          calc (2 : ℝ) = (2 / r₀) * r₀ := h1
            _ ≤ (2 / r₀) * ‖ψ - φ‖ := mul_le_mul_of_nonneg_left hclose.le (by positivity)
            _ ≤ Λstar * ‖ψ - φ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        exact hle2.trans h2le
  have : UniformConvexSpace (StrongDual ℝ N) :=
    ⟨fun ε hε => by
      obtain ⟨τ₀, hτ0_pos, hmod⟩ := hUS_N (ε / 8) (by positivity)
      set τ : ℝ := min (τ₀ / 2) 1
      have hτ_pos : 0 < τ := lt_min (by positivity) zero_lt_one
      have hτ_lt : τ < τ₀ := (min_le_left _ _).trans_lt (half_lt_self hτ0_pos)
      refine ⟨(ε / 4) * τ, by positivity, fun φ hφ ψ hψ hdist => ?_⟩
      have hhex : ∃ v : N, ‖v‖ = 1 ∧ (3 * ε / 4) < (φ - ψ) v := by
        have hlt : 3 * ε / 4 < ‖φ - ψ‖ := by linarith
        have hex : ∃ w : N, w ≠ 0 ∧ (3 * ε / 4) * ‖w‖ < ‖(φ - ψ) w‖ := by
          by_contra hall; push Not at hall
          have hle : ‖φ - ψ‖ ≤ 3 * ε / 4 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
            by_cases hw : w = 0
            · simp [hw]
            · exact hall w hw
          linarith
        obtain ⟨w, hw0, hhw⟩ := hex
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let v0 : N := ‖w‖⁻¹ • w
        have hv0 : ‖v0‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
        have hval : 3 * ε / 4 < |(φ - ψ) v0| := by
          rw [show v0 = ‖w‖⁻¹ • w from rfl, map_smul, smul_eq_mul, abs_mul, abs_inv,
            abs_of_pos hwpos, ← div_eq_inv_mul, lt_div_iff₀ hwpos]
          simpa [Real.norm_eq_abs] using hhw
        rcases le_or_gt 0 ((φ - ψ) v0) with hp | hn
        · rw [abs_of_nonneg hp] at hval; exact ⟨v0, hv0, hval⟩
        · rw [abs_of_neg hn] at hval; exact ⟨-v0, by rw [norm_neg, hv0], by rw [map_neg]; exact hval⟩
      obtain ⟨v, hv1, hfv⟩ := hhex
      refine le_of_forall_pos_le_add fun γ hγ => ?_
      have hex_u : ∃ u : N, ‖u‖ = 1 ∧ ‖φ + ψ‖ - γ ≤ (φ + ψ) u := by
        by_cases h0 : ‖φ + ψ‖ = 0
        · refine ⟨x₀N, hx0N_norm, ?_⟩
          have : φ + ψ = 0 := norm_eq_zero.mp h0
          rw [this]; simp; linarith
        · have hex : ∃ w : N, w ≠ 0 ∧ (‖φ + ψ‖ - γ) * ‖w‖ < ‖(φ + ψ) w‖ := by
            by_contra hall; push Not at hall
            have hle' : ‖φ + ψ‖ ≤ max (‖φ + ψ‖ - γ) 0 :=
              ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun w => by
                by_cases hw : w = 0
                · simp [hw]
                · exact (hall w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
            rcases le_max_iff.mp hle' with h1 | h2
            · linarith
            · have : 0 < ‖φ + ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); linarith
          obtain ⟨w, hw0, hhw⟩ := hex
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          let u0 : N := ‖w‖⁻¹ • w
          have hu0 : ‖u0‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
          have hval : ‖φ + ψ‖ - γ < |(φ + ψ) u0| := by
            rw [show u0 = ‖w‖⁻¹ • w from rfl, map_smul, smul_eq_mul, abs_mul, abs_inv,
              abs_of_pos hwpos, ← div_eq_inv_mul, lt_div_iff₀ hwpos]
            simpa [Real.norm_eq_abs] using hhw
          rcases le_or_gt 0 ((φ + ψ) u0) with hp | hn
          · rw [abs_of_nonneg hp] at hval; exact ⟨u0, hu0, hval.le⟩
          · rw [abs_of_neg hn] at hval; exact ⟨-u0, by rw [norm_neg, hu0], by rw [map_neg]; exact hval.le⟩
      obtain ⟨u, hu1, hfu⟩ := hex_u
      have h1 : (φ + ψ) u + τ * (φ - ψ) v = φ (u + τ • v) + ψ (u - τ • v) := by
        simp only [add_apply, sub_apply, map_add, map_sub,
          map_smul, smul_eq_mul]; ring
      have h2 : φ (u + τ • v) + ψ (u - τ • v) ≤ ‖u + τ • v‖ + ‖u - τ • v‖ := by
        have ha : φ (u + τ • v) ≤ ‖u + τ • v‖ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((φ.le_opNorm _).trans (by rw [hφ, one_mul])))
        have hb : ψ (u - τ • v) ≤ ‖u - τ • v‖ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((ψ.le_opNorm _).trans (by rw [hψ, one_mul])))
        linarith
      have h3 : (‖u + τ • v‖ + ‖u - τ • v‖) / 2 - 1 ≤ (ε / 8) * τ :=
        hmod τ hτ_pos hτ_lt u v hu1 hv1
      nlinarith⟩
  obtain ⟨Λdd, hΛdd_ge1, hDD_LT⟩ := dual_isLipschitzTransitiveOver hΛstar_ge1 hDual_LT
  let jN : N ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ N) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ : N →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ N))
      (inclusionInDoubleDual_surjective (Y := N))
  exact ⟨Λdd, hΛdd_ge1, isLipschitzTransitive_of_equiv jN hDD_LT⟩

private theorem not_surjective_theta
    {N G K : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [UniformConvexSpace N] (hUS_N : IsUniformlySmooth N)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    (hN_mt : IsMicrotransitive N) (hConn_N : IsConnected {y : N | ‖y‖ = 1})
    {x₀N : N} (hx0N_norm : ‖x₀N‖ = 1)
    {f₀N : StrongDual ℝ N} (hf0N_norm : ‖f₀N‖ ≤ 1) (hf0N_x0 : f₀N x₀N = 1)
    {vN : N} (hvN_ker : f₀N vN = 0)
    (A_op : G →ₗ[ℝ] (N →L[ℝ] N))
    (hA_op_norm : ∀ T : G, ‖A_op T‖ ≤ ‖T‖)
    (hA_op_skew : ∀ T : G, IsExpSkewHermitian (A_op T))
    (hNot_range : ∀ T : G, vN ≠ A_op T x₀N)
    (ιK : K →ₗᵢ[ℝ] StrongDual ℝ N)
    (hιK_mem : ∀ ψ : StrongDual ℝ N, ψ x₀N = 0 → ∃ k : K, ιK k = ψ)
    (Θ : G →L[ℝ] K) (hΘ_val : ∀ T : G, ιK (Θ T) = -(f₀N.comp (A_op T)))
    (hBCH : DynkinBCHClosure.{u}) :
    ¬ Function.Surjective Θ := by
  intro hSurj
  have hOpen := Θ.isOpenMap hSurj
  have h0_mem : (0 : K) ∈ Θ '' Metric.ball (0 : G) 1 := ⟨0, Metric.mem_ball_self zero_lt_one, map_zero Θ⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hOpen _ Metric.isOpen_ball) 0 h0_mem
  set Λ₀ : ℝ := max 1 (2 / r)
  have hΛ0_ge1 : 1 ≤ Λ₀ := le_max_left _ _
  have hLift_f0 : ∀ ψ : StrongDual ℝ N, ψ x₀N = 0 →
      ∃ S : StrongDual ℝ N →L[ℝ] StrongDual ℝ N,
        IsExpSkewHermitian S ∧ S f₀N = ψ ∧ ‖S‖ ≤ Λ₀ * ‖ψ‖ := by
    intro ψ hψx0
    by_cases hψ0 : ψ = 0
    · subst hψ0
      exact ⟨(0 : StrongDual ℝ N →L[ℝ] StrongDual ℝ N), isExpSkewHermitian_zero, rfl,
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ => by simp⟩
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
    obtain ⟨ψs, hψs_eq⟩ := hιK_mem ((r / (2 * ‖ψ‖)) • ψ) (by
      change (r / (2 * ‖ψ‖)) * ψ x₀N = 0; rw [hψx0, mul_zero])
    have hψs_ball : ψs ∈ Metric.ball (0 : K) r := by
      rw [Metric.mem_ball, dist_zero_right, ← ιK.norm_map, hψs_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖ψ‖) * ‖ψ‖ = r / 2 := by field_simp [hψpos.ne']
      linarith
    obtain ⟨T, hTball, hT_eq⟩ := hr_sub hψs_ball
    have hT_lt1 : ‖T‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hTball
    set Tsc : G := (2 * ‖ψ‖ / r) • T
    have hA_skew : IsExpSkewHermitian (A_op Tsc) := hA_op_skew Tsc
    let S : StrongDual ℝ N →L[ℝ] StrongDual ℝ N :=
      -(ContinuousLinearMap.compL ℝ N N ℝ).flip (A_op Tsc)
    have hS_apply : ∀ φ : StrongDual ℝ N, S φ = -(φ.comp (A_op Tsc)) := fun _ => rfl
    have hS_skew : IsExpSkewHermitian S := isExpSkewHermitian_neg_dualAdjoint hA_skew
    have hS_f0 : S f₀N = ψ := by
      have h1 : -(f₀N.comp (A_op T)) = (r / (2 * ‖ψ‖)) • ψ := by
        rw [← hΘ_val T, hT_eq, hψs_eq]
      rw [hS_apply]
      have h2 : -(f₀N.comp (A_op Tsc)) = (2 * ‖ψ‖ / r) • (-(f₀N.comp (A_op T))) := by
        ext z
        simp only [Tsc, map_smul, neg_apply, ContinuousLinearMap.comp_apply,
          smul_apply, smul_eq_mul]
        ring
      rw [h2, h1, smul_smul]; field_simp [hr_pos.ne', hψpos.ne']; simp
    have hS_norm : ‖S‖ ≤ Λ₀ * ‖ψ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
      rw [hS_apply, norm_neg]
      calc ‖φ.comp (A_op Tsc)‖ ≤ ‖φ‖ * ‖A_op Tsc‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖φ‖ * ‖Tsc‖ := mul_le_mul_of_nonneg_left (hA_op_norm Tsc) (norm_nonneg φ)
        _ = ‖φ‖ * ((2 * ‖ψ‖ / r) * ‖T‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ ‖φ‖ * (2 * ‖ψ‖ / r) := by
            have : (2 * ‖ψ‖ / r) * ‖T‖ ≤ 2 * ‖ψ‖ / r := by nlinarith [div_pos (mul_pos two_pos hψpos) hr_pos]
            exact mul_le_mul_of_nonneg_left this (norm_nonneg φ)
        _ = (2 / r) * ‖ψ‖ * ‖φ‖ := by ring
        _ ≤ Λ₀ * ‖ψ‖ * ‖φ‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 (2 / r)) (norm_nonneg ψ)) (norm_nonneg φ)
    exact ⟨S, hS_skew, hS_f0, hS_norm⟩
  obtain ⟨Λdd, hΛdd_ge1, hN_LT⟩ :=
    exists_lt_of_dual_f0_lift hUS_N hN_mt hConn_N hx0N_norm hf0N_norm hf0N_x0 hΛ0_ge1 hLift_f0 hBCH
  obtain ⟨A, hA_skew, hAx0, -⟩ := exists_skew_lift_of_lt hΛdd_ge1 hN_LT hx0N_norm ⟨hf0N_norm, hf0N_x0⟩ hvN_ker
  obtain ⟨kA, hkA_eq⟩ := hιK_mem (-(f₀N.comp A)) (by
    change -(f₀N (A x₀N)) = 0
    rw [exp_skew_state_zero hA_skew hx0N_norm hf0N_norm hf0N_x0, neg_zero])
  obtain ⟨T, hT_eq⟩ := hSurj kA
  have hcomp_eq : f₀N.comp (A - A_op T) = 0 := by
    have h1 : -(f₀N.comp (A_op T)) = -(f₀N.comp A) := by
      rw [← hΘ_val T, hT_eq, hkA_eq]
    ext z; have h2 := congrArg (fun φ : StrongDual ℝ N => φ z) h1
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub, zero_apply] at h2 ⊢
    linarith
  set D : N →L[ℝ] N := A - A_op T
  have hD_skew : IsExpSkewHermitian D := by
    have hlie := isNormClosedLieSubalgebra_skewLieSetOver ℝ N
    have h1 : A ∈ skewLieSetOver ℝ N := ⟨fun c x => A.map_smul c x, hA_skew⟩
    have h2 : A_op T ∈ skewLieSetOver ℝ N := ⟨fun c x => (A_op T).map_smul c x, hA_op_skew T⟩
    have hneg := hlie.2.2.2.1 (-1) _ h2
    have hmem : D ∈ skewLieSetOver ℝ N := by simpa [D, sub_eq_add_neg] using hlie.2.2.1 _ h1 _ hneg
    exact hmem.2
  have hf0_expD : ∀ t : ℝ, f₀N (NormedSpace.exp (t • D) x₀N) = 1 := by
    intro t
    have hpow : ∀ n : ℕ, f₀N (((t • D) ^ (n + 1)) x₀N) = 0 := by
      intro n; rw [pow_succ']
      change f₀N (t • D (((t • D) ^ n) x₀N)) = 0
      rw [map_smul]
      have h0 := congrArg (fun φ : StrongDual ℝ N => φ (((t • D) ^ n) x₀N)) hcomp_eq
      change f₀N (D (((t • D) ^ n) x₀N)) = 0 at h0
      rw [h0, smul_zero]
    have hsumm_op : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • ((t • D) ^ n) x₀N) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (‖t • D‖ ^ n / (n.factorial : ℝ)) * ‖x₀N‖)
        ((Real.summable_pow_div_factorial ‖t • D‖).mul_right ‖x₀N‖) fun n => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((n.factorial : ℝ)⁻¹ : ℝ) * ‖((t • D) ^ n) x₀N‖
          ≤ ((n.factorial : ℝ)⁻¹ : ℝ) * (‖(t • D) ^ n‖ * ‖x₀N‖) :=
            mul_le_mul_of_nonneg_left (((t • D) ^ n).le_opNorm _) (by positivity)
        _ ≤ ((n.factorial : ℝ)⁻¹ : ℝ) * (‖t • D‖ ^ n * ‖x₀N‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl _) (norm_nonneg _)) (by positivity)
        _ = (‖t • D‖ ^ n / (n.factorial : ℝ)) * ‖x₀N‖ := by rw [div_eq_inv_mul]; ring
    rw [exp_smul_apply_eq_tsum D t x₀N, f₀N.map_tsum hsumm_op, tsum_eq_single 0]
    · simp [hf0N_x0]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [map_smul, hpow m, smul_zero]
  have hexpD_fix : ∀ t : ℝ, NormedSpace.exp (t • D) x₀N = x₀N := by
    have : Nontrivial N := ⟨⟨x₀N, 0, fun h => by rw [h, norm_zero] at hx0N_norm; norm_num at hx0N_norm⟩⟩
    intro t
    by_contra hne
    have hdist_pos : 0 < ‖x₀N - NormedSpace.exp (t • D) x₀N‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hdist_le2 : ‖x₀N - NormedSpace.exp (t • D) x₀N‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hx0N_norm, hD_skew t x₀N, hx0N_norm]; norm_num)
    have hδ_pos : 0 < modulusOfConvexity N ‖x₀N - NormedSpace.exp (t • D) x₀N‖ :=
      modulusOfConvexity_pos hdist_pos hdist_le2
    have huc := modulusOfConvexity_ineq x₀N (NormedSpace.exp (t • D) x₀N)
      hx0N_norm.le (by rw [hD_skew t x₀N, hx0N_norm])
    have hmid_eq : ‖(1 / 2 : ℝ) • (x₀N + NormedSpace.exp (t • D) x₀N)‖ =
        ‖x₀N + NormedSpace.exp (t • D) x₀N‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have hmid : 2 ≤ ‖x₀N + NormedSpace.exp (t • D) x₀N‖ := by
      have h1 : f₀N (x₀N + NormedSpace.exp (t • D) x₀N) ≤ ‖x₀N + NormedSpace.exp (t • D) x₀N‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((f₀N.le_opNorm _).trans (by nlinarith [hf0N_norm, norm_nonneg (x₀N + NormedSpace.exp (t • D) x₀N)])))
      rw [map_add, hf0N_x0, hf0_expD t] at h1; linarith
    linarith
  have hDx0 : D x₀N = 0 := by
    have hd := (hasDerivAt_exp_smul_alg D 0)
    have hd_ev := (ContinuousLinearMap.apply ℝ N x₀N).hasFDerivAt.comp_hasDerivAt 0 hd
    have hconst : (fun t : ℝ => NormedSpace.exp (t • D) x₀N) = fun _ => x₀N := funext hexpD_fix
    have h0 := (hd_ev.congr_of_eventuallyEq (Eventually.of_forall fun t => (congrFun hconst t).symm)).unique
      (hasDerivAt_const 0 x₀N)
    simpa [NormedSpace.exp_zero] using h0
  exact hNot_range T (by rw [← hAx0]; exact sub_eq_zero.mp hDx0)

private noncomputable def ultraBilinRaw
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (x y : BoundedSeq E) : ℝ :=
  Filter.limUnder (𝒰 : Filter ℕ) (fun m => Φ (x.seq m) (y.seq m))

private theorem tendsto_ultraBilinRaw
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (x y : BoundedSeq E) :
    Tendsto (fun m => Φ (x.seq m) (y.seq m)) (𝒰 : Filter ℕ) (nhds (ultraBilinRaw 𝒰 Φ x y)) := by
  obtain ⟨Cx, hCx, hx⟩ := x.bdd
  obtain ⟨Cy, hCy, hy⟩ := y.bdd
  have hle : (𝒰.map (fun m => Φ (x.seq m) (y.seq m)) : Filter ℝ) ≤
      Filter.principal (Set.Icc (-(‖Φ‖ * Cx * Cy)) (‖Φ‖ * Cx * Cy)) := by
    rw [Filter.le_principal_iff]
    refine Filter.eventually_map.mpr (Eventually.of_forall fun m => ?_)
    rw [← abs_le, ← Real.norm_eq_abs]
    calc ‖Φ (x.seq m) (y.seq m)‖ ≤ ‖Φ (x.seq m)‖ * ‖y.seq m‖ := (Φ (x.seq m)).le_opNorm _
      _ ≤ (‖Φ‖ * ‖x.seq m‖) * ‖y.seq m‖ := mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖Φ‖ * Cx * Cy := mul_le_mul
          (mul_le_mul_of_nonneg_left (hx m) (norm_nonneg Φ)) (hy m) (norm_nonneg _) (mul_nonneg (norm_nonneg Φ) hCx)
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun m => Φ (x.seq m) (y.seq m))) hle
  have hT : Tendsto (fun m => Φ (x.seq m) (y.seq m)) (𝒰 : Filter ℕ) (nhds L) := hL
  have hEq : ultraBilinRaw 𝒰 Φ x y = L := hT.limUnder_eq
  rwa [hEq]

private theorem abs_ultraBilinRaw_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (x y : BoundedSeq E) :
    |ultraBilinRaw 𝒰 Φ x y| ≤ ‖Φ‖ * BoundedSeq.ultraNorm 𝒰 x * BoundedSeq.ultraNorm 𝒰 y := by
  have h1 := (tendsto_ultraBilinRaw 𝒰 Φ x y).abs
  have h2 := ((BoundedSeq.tendsto_ultraNorm 𝒰 x).const_mul ‖Φ‖).mul (BoundedSeq.tendsto_ultraNorm 𝒰 y)
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m => by
    dsimp only
    rw [← Real.norm_eq_abs]
    exact ((Φ (x.seq m)).le_opNorm (y.seq m)).trans
      (mul_le_mul_of_nonneg_right (Φ.le_opNorm (x.seq m)) (norm_nonneg _)))

private noncomputable def ultraBilin
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) (Φ : E →L[ℝ] E →L[ℝ] ℝ) :
    BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰 →L[ℝ] ℝ :=
  let toLin : BoundedSeq E → (BanachUltrapower E 𝒰 →ₗ[ℝ] ℝ) := fun x =>
    { toFun := @Quotient.lift (BoundedSeq E) ℝ (BoundedSeq.ultraSetoid E 𝒰)
        (fun y => ultraBilinRaw 𝒰 Φ x y) fun y₁ y₂ hy => by
          have hsub : ultraBilinRaw 𝒰 Φ x y₁ - ultraBilinRaw 𝒰 Φ x y₂ = ultraBilinRaw 𝒰 Φ x (y₁ - y₂) := by
            have h1 := (tendsto_ultraBilinRaw 𝒰 Φ x y₁).sub (tendsto_ultraBilinRaw 𝒰 Φ x y₂)
            have h2 := tendsto_ultraBilinRaw 𝒰 Φ x (y₁ - y₂)
            have heq : (fun m => Φ (x.seq m) (y₁.seq m) - Φ (x.seq m) (y₂.seq m)) =
                (fun m => Φ (x.seq m) ((y₁ - y₂).seq m)) :=
              funext fun m => (map_sub (Φ (x.seq m)) (y₁.seq m) (y₂.seq m)).symm
            rw [heq] at h1
            exact tendsto_nhds_unique h1 h2
          have hle := abs_ultraBilinRaw_le 𝒰 Φ x (y₁ - y₂)
          rw [show BoundedSeq.ultraNorm 𝒰 (y₁ - y₂) = 0 from hy, mul_zero] at hle
          have h0 : ultraBilinRaw 𝒰 Φ x (y₁ - y₂) = 0 := abs_nonpos_iff.mp hle
          linarith
      map_add' := fun a b => Quotient.inductionOn₂ a b fun y₁ y₂ => by
        show ultraBilinRaw 𝒰 Φ x (y₁ + y₂) = ultraBilinRaw 𝒰 Φ x y₁ + ultraBilinRaw 𝒰 Φ x y₂
        have h1 := tendsto_ultraBilinRaw 𝒰 Φ x (y₁ + y₂)
        have h2 := (tendsto_ultraBilinRaw 𝒰 Φ x y₁).add (tendsto_ultraBilinRaw 𝒰 Φ x y₂)
        have heq : (fun m => Φ (x.seq m) ((y₁ + y₂).seq m)) =
            (fun m => Φ (x.seq m) (y₁.seq m) + Φ (x.seq m) (y₂.seq m)) :=
          funext fun m => map_add (Φ (x.seq m)) (y₁.seq m) (y₂.seq m)
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c a => Quotient.inductionOn a fun y => by
        show ultraBilinRaw 𝒰 Φ x (c • y) = c * ultraBilinRaw 𝒰 Φ x y
        have h1 := tendsto_ultraBilinRaw 𝒰 Φ x (c • y)
        have h2 := (tendsto_ultraBilinRaw 𝒰 Φ x y).const_mul c
        have heq : (fun m => Φ (x.seq m) ((c • y).seq m)) =
            (fun m => c * Φ (x.seq m) (y.seq m)) :=
          funext fun m => by change Φ (x.seq m) (c • y.seq m) = c * Φ (x.seq m) (y.seq m); rw [map_smul, smul_eq_mul]
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
  LinearMap.mkContinuous₂
    { toFun := @Quotient.lift (BoundedSeq E) (BanachUltrapower E 𝒰 →ₗ[ℝ] ℝ)
        (BoundedSeq.ultraSetoid E 𝒰) toLin fun x₁ x₂ hx => by
          ext a
          refine Quotient.inductionOn a fun y => ?_
          show ultraBilinRaw 𝒰 Φ x₁ y = ultraBilinRaw 𝒰 Φ x₂ y
          have hsub : ultraBilinRaw 𝒰 Φ x₁ y - ultraBilinRaw 𝒰 Φ x₂ y = ultraBilinRaw 𝒰 Φ (x₁ - x₂) y := by
            have h1 := (tendsto_ultraBilinRaw 𝒰 Φ x₁ y).sub (tendsto_ultraBilinRaw 𝒰 Φ x₂ y)
            have h2 := tendsto_ultraBilinRaw 𝒰 Φ (x₁ - x₂) y
            have heq : (fun m => Φ (x₁.seq m) (y.seq m) - Φ (x₂.seq m) (y.seq m)) =
                (fun m => Φ ((x₁ - x₂).seq m) (y.seq m)) :=
              funext fun m => by
                change Φ (x₁.seq m) (y.seq m) - Φ (x₂.seq m) (y.seq m) = Φ (x₁.seq m - x₂.seq m) (y.seq m)
                rw [map_sub, sub_apply]
            rw [heq] at h1
            exact tendsto_nhds_unique h1 h2
          have hle := abs_ultraBilinRaw_le 𝒰 Φ (x₁ - x₂) y
          rw [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx, mul_zero, zero_mul] at hle
          have h0 : ultraBilinRaw 𝒰 Φ (x₁ - x₂) y = 0 := abs_nonpos_iff.mp hle
          linarith
      map_add' := fun a b => by
        ext c
        refine Quotient.inductionOn₃ a b c fun x₁ x₂ y => ?_
        show ultraBilinRaw 𝒰 Φ (x₁ + x₂) y = ultraBilinRaw 𝒰 Φ x₁ y + ultraBilinRaw 𝒰 Φ x₂ y
        have h1 := tendsto_ultraBilinRaw 𝒰 Φ (x₁ + x₂) y
        have h2 := (tendsto_ultraBilinRaw 𝒰 Φ x₁ y).add (tendsto_ultraBilinRaw 𝒰 Φ x₂ y)
        have heq : (fun m => Φ ((x₁ + x₂).seq m) (y.seq m)) =
            (fun m => Φ (x₁.seq m) (y.seq m) + Φ (x₂.seq m) (y.seq m)) :=
          funext fun m => by
            change Φ (x₁.seq m + x₂.seq m) (y.seq m) = _
            rw [map_add, add_apply]
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c a => by
        ext b
        refine Quotient.inductionOn₂ a b fun x y => ?_
        show ultraBilinRaw 𝒰 Φ (c • x) y = c * ultraBilinRaw 𝒰 Φ x y
        have h1 := tendsto_ultraBilinRaw 𝒰 Φ (c • x) y
        have h2 := (tendsto_ultraBilinRaw 𝒰 Φ x y).const_mul c
        have heq : (fun m => Φ ((c • x).seq m) (y.seq m)) =
            (fun m => c * Φ (x.seq m) (y.seq m)) :=
          funext fun m => by
            change Φ (c • x.seq m) (y.seq m) = _
            rw [map_smul, smul_apply, smul_eq_mul]
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
    ‖Φ‖ fun a b => Quotient.inductionOn₂ a b fun x y => by
      change ‖ultraBilinRaw 𝒰 Φ x y‖ ≤ ‖Φ‖ * BoundedSeq.ultraNorm 𝒰 x * BoundedSeq.ultraNorm 𝒰 y
      rw [Real.norm_eq_abs]
      exact abs_ultraBilinRaw_le 𝒰 Φ x y

private theorem ultraBilin_tendsto
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) (Φ : E →L[ℝ] E →L[ℝ] ℝ)
    (x y : BoundedSeq E) :
    Tendsto (fun m => Φ (x.seq m) (y.seq m)) (𝒰 : Filter ℕ)
      (nhds (ultraBilin 𝒰 Φ (BanachUltrapower.mk x) (BanachUltrapower.mk y))) :=
  tendsto_ultraBilinRaw 𝒰 Φ x y

private theorem ultrapowerDualMap_norm_eq
    {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (𝒰 : Ultrafilter ℕ) (a : BanachUltrapower (StrongDual ℝ N) 𝒰) :
    ‖BanachUltrapower.ultrapowerDualMap N 𝒰 a‖ = ‖a‖ := by
  apply le_antisymm
  · exact ((BanachUltrapower.ultrapowerDualMap N 𝒰).le_opNorm a).trans
      (by simpa using mul_le_mul_of_nonneg_right (BanachUltrapower.norm_ultrapowerDualMap_le N 𝒰) (norm_nonneg a))
  · obtain ⟨f, rfl⟩ : ∃ f : BoundedSeq (StrongDual ℝ N), BanachUltrapower.mk f = a := Quotient.exists_rep a
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex : ∀ m : ℕ, ∃ v : N, ‖v‖ ≤ 1 ∧ ‖f.seq m‖ - ε ≤ f.seq m v := fun m => by
      by_cases hle : ‖f.seq m‖ ≤ ε
      · exact ⟨0, by simp, by rw [map_zero]; linarith⟩
      · push Not at hle
        have hexw : ∃ w : N, w ≠ 0 ∧ (‖f.seq m‖ - ε) * ‖w‖ < ‖f.seq m w‖ := by
          by_contra hall; push Not at hall
          have hbound : ‖f.seq m‖ ≤ ‖f.seq m‖ - ε :=
            ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => by
              by_cases hw : w = 0
              · simp [hw]
              · exact hall w hw
          linarith
        obtain ⟨w, hw0, hhw⟩ := hexw
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let u : N := ‖w‖⁻¹ • w
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
        have hval : ‖f.seq m‖ - ε < |f.seq m u| := by
          rw [show u = ‖w‖⁻¹ • w from rfl, map_smul, smul_eq_mul, abs_mul, abs_inv,
            abs_of_pos hwpos, ← div_eq_inv_mul, lt_div_iff₀ hwpos]
          simpa [Real.norm_eq_abs] using hhw
        rcases le_or_gt 0 (f.seq m u) with hp | hn
        · rw [abs_of_nonneg hp] at hval; exact ⟨u, hu.le, hval.le⟩
        · rw [abs_of_neg hn] at hval; exact ⟨-u, by rw [norm_neg, hu], by rw [map_neg]; exact hval.le⟩
    choose vSeq hv_norm hv_val using hex
    let x : BoundedSeq N := ⟨vSeq, 1, zero_le_one, hv_norm⟩
    have hx_le : ‖BanachUltrapower.mk (𝒰 := 𝒰) x‖ ≤ 1 :=
      BanachUltrapower.norm_mk_le_of_forall hv_norm
    have hlim_le : ‖BanachUltrapower.mk (𝒰 := 𝒰) f‖ - ε ≤
        BanachUltrapower.dualPairing (𝒰 := 𝒰) f x :=
      le_of_tendsto_of_tendsto ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) f).sub_const ε)
        (BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) f x)
        (Eventually.of_forall hv_val)
    have hpair_le : BanachUltrapower.dualPairing (𝒰 := 𝒰) f x ≤
        ‖BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)‖ := by
      change (BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)) (BanachUltrapower.mk x) ≤ _
      calc (BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)) (BanachUltrapower.mk x)
          ≤ |(BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)) (BanachUltrapower.mk x)| := le_abs_self _
        _ = ‖(BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)) (BanachUltrapower.mk x)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)‖ * ‖BanachUltrapower.mk (𝒰 := 𝒰) x‖ :=
            (BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)).le_opNorm _
        _ ≤ ‖BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)‖ * 1 :=
            mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
        _ = ‖BanachUltrapower.ultrapowerDualMap N 𝒰 (BanachUltrapower.mk f)‖ := mul_one _
    linarith

private theorem ultrapower_mk_eq_of_eventuallyEq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒰 : Ultrafilter ℕ} {x y : BoundedSeq E}
    (hev : ∀ᶠ m in (𝒰 : Filter ℕ), x.seq m = y.seq m) :
    BanachUltrapower.mk (𝒰 := 𝒰) x = BanachUltrapower.mk (𝒰 := 𝒰) y :=
  (BanachUltrapower.mk_eq_iff (𝒰 := 𝒰) x y).mpr
    (tendsto_const_nhds.congr' (hev.mono fun m hm => by simp [hm]))

private theorem ultrapower_lax_contradiction
    {N E G K : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [UniformConvexSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {x₀N : N} (hx0N_norm : ‖x₀N‖ = 1)
    {f₀N : StrongDual ℝ N} (hf0N_norm : ‖f₀N‖ ≤ 1) (hf0N_x0 : f₀N x₀N = 1)
    (A_op : G →ₗ[ℝ] (N →L[ℝ] N))
    (hA_op_norm : ∀ T : G, ‖A_op T‖ ≤ ‖T‖)
    (hTheta_x0 : ∀ T : G, -(f₀N.comp (A_op T)) x₀N = 0)
    (ιK : K →ₗᵢ[ℝ] StrongDual ℝ N)
    (hιK_x0 : ∀ k : K, ιK k x₀N = 0)
    (Θ : G →L[ℝ] K) (hΘ_val : ∀ T : G, ιK (Θ T) = -(f₀N.comp (A_op T)))
    (hNotSurj : ¬ Function.Surjective Θ)
    {C : ℝ} (hC_pos : 0 < C)
    (Ly : N → (E →L[ℝ] E))
    (hLy_norm : ∀ y : N, ‖Ly y‖ ≤ C * ‖y‖)
    (hLy_linear_sub : ∀ (y₁ y₂ : N) (c : ℝ), Ly (y₁ - c • y₂) = Ly y₁ - c • Ly y₂)
    (hLy_x0 : Ly x₀N = 1)
    (hLy_inv : ∀ y : N, y ≠ 0 → ∃ M : E →L[ℝ] E, Ly y * M = 1 ∧ M * Ly y = 1 ∧ ‖M‖ ≤ C / ‖y‖)
    (Φ : E →L[ℝ] E →L[ℝ] ℝ) (hΦ_symm : ∀ u v, Φ u v = Φ v u) (hΦ_pos : ∀ u, 0 ≤ Φ u u)
    {rbE : E} (hΦ_rb_pos : 0 < Φ rbE rbE)
    (bracketG : E → E → G)
    (hbracket_norm : ∀ u v : E, ‖bracketG u v‖ ≤ 2 * (C * ‖u‖) * (C * ‖v‖))
    (hbracket_eq : ∀ (y : N) (u v : E), Φ (Ly y u) v - Φ u (Ly y v) = f₀N (A_op (bracketG u v) y)) :
    False := by
  have hSeq_ψ : ∀ m : ℕ, ∃ ψ : K, ‖ψ‖ = 1 ∧ ∀ T : G, ‖T‖ ≤ (m : ℝ) + 1 → (1 / 4 : ℝ) ≤ ‖ψ - Θ T‖ :=
    fun m => exists_unit_far_of_not_surjective Θ hNotSurj ((m : ℝ) + 1) (by positivity)
  choose ψSeq hψSeq_norm hψSeq_far using hSeq_ψ
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let : UniformConvexSpace (BanachUltrapower N 𝒰) := BanachUltrapower.uniformConvexSpace_ultrapower
  let dualMap : BanachUltrapower (StrongDual ℝ N) 𝒰 →L[ℝ] StrongDual ℝ (BanachUltrapower N 𝒰) :=
    BanachUltrapower.ultrapowerDualMap N 𝒰
  have hdual_norm : ∀ a, ‖dualMap a‖ = ‖a‖ := ultrapowerDualMap_norm_eq 𝒰
  let ψSeqB : BoundedSeq (StrongDual ℝ N) :=
    ⟨fun m => ιK (ψSeq m), 1, zero_le_one, fun m => by rw [ιK.norm_map]; exact (hψSeq_norm m).le⟩
  let ΨHat : StrongDual ℝ (BanachUltrapower N 𝒰) := dualMap (BanachUltrapower.mk ψSeqB)
  let f0SeqB : BoundedSeq (StrongDual ℝ N) := BanachUltrapower.diagSeq f₀N
  let f0Hat : StrongDual ℝ (BanachUltrapower N 𝒰) := dualMap (BanachUltrapower.mk f0SeqB)
  let x0SeqB : BoundedSeq N := BanachUltrapower.diagSeq x₀N
  let x0Hat : BanachUltrapower N 𝒰 := BanachUltrapower.mk x0SeqB
  let mkAT : ∀ (Tseq : BoundedSeq G), BoundedSeq (StrongDual ℝ N) := fun Tseq =>
    ⟨fun m => -(f₀N.comp (A_op (Tseq.seq m))),
      by
        obtain ⟨B, hB0, hB⟩ := Tseq.bdd
        exact ⟨B, hB0, fun m => by
          rw [norm_neg]
          calc ‖f₀N.comp (A_op (Tseq.seq m))‖ ≤ ‖f₀N‖ * ‖A_op (Tseq.seq m)‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * ‖Tseq.seq m‖ := mul_le_mul hf0N_norm (hA_op_norm _) (norm_nonneg _) zero_le_one
            _ ≤ B := by rw [one_mul]; exact hB m⟩⟩
  let V : Submodule ℝ (StrongDual ℝ (BanachUltrapower N 𝒰)) :=
    { carrier := {φ : StrongDual ℝ (BanachUltrapower N 𝒰) |
        ∃ (lam : ℝ) (Tseq : BoundedSeq G), φ = lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq))}
      zero_mem' := ⟨0, 0, by
        rw [zero_smul, zero_add]
        have h0 : mkAT 0 = 0 := BoundedSeq.ext (funext fun _ => by
          change -(f₀N.comp (A_op (0 : G))) = 0; ext z; simp)
        rw [h0, BanachUltrapower.mk_zero, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨l1, T1, rfl⟩ ⟨l2, T2, rfl⟩
        refine ⟨l1 + l2, T1 + T2, ?_⟩
        have heq : mkAT (T1 + T2) = mkAT T1 + mkAT T2 := BoundedSeq.ext (funext fun m => by
          ext z; change -(f₀N (A_op (T1.seq m + T2.seq m) z)) = -(f₀N (A_op (T1.seq m) z)) + -(f₀N (A_op (T2.seq m) z))
          rw [map_add, add_apply, map_add]; ring)
        rw [heq, BanachUltrapower.mk_add, map_add, add_smul]; abel
      smul_mem' := by
        rintro c _ ⟨l1, T1, rfl⟩
        refine ⟨c * l1, c • T1, ?_⟩
        have heq : mkAT (c • T1) = c • mkAT T1 := BoundedSeq.ext (funext fun m => by
          ext z; change -(f₀N (A_op (c • T1.seq m) z)) = c * -(f₀N (A_op (T1.seq m) z))
          rw [map_smul, smul_apply, map_smul, smul_eq_mul]; ring)
        rw [heq, BanachUltrapower.mk_smul, map_smul, smul_add, smul_smul] }
  have hx0Hat_norm : ‖x0Hat‖ = 1 := by
    have h1 : x0Hat = BanachUltrapower.diagEmbed N 𝒰 x₀N := (BanachUltrapower.diagEmbed_apply x₀N).symm
    rw [h1, (BanachUltrapower.diagEmbed N 𝒰).norm_map, hx0N_norm]
  have hf0_x0 : f0Hat x0Hat = 1 := by
    have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) f0SeqB x0SeqB
    have hone : (fun m : ℕ => f0SeqB.seq m (x0SeqB.seq m)) = fun _ => (1 : ℝ) := funext fun _ => hf0N_x0
    rw [hone] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hDist_V : ∀ φ ∈ V, (1 / 8 : ℝ) ≤ ‖ΨHat - φ‖ := by
    rintro _ ⟨lam, Tseq, rfl⟩
    obtain ⟨B, _, hB⟩ := Tseq.bdd
    have hlam_le : |lam| ≤ ‖ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))‖ := by
      have hψ_x0 : ΨHat x0Hat = 0 := by
        have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) ψSeqB x0SeqB
        have hzero : (fun m => ψSeqB.seq m (x0SeqB.seq m)) = fun _ => (0 : ℝ) := funext fun m => hιK_x0 (ψSeq m)
        rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have hAT_x0 : dualMap (BanachUltrapower.mk (mkAT Tseq)) x0Hat = 0 := by
        have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) (mkAT Tseq) x0SeqB
        have hzero : (fun m => (mkAT Tseq).seq m (x0SeqB.seq m)) = fun _ => (0 : ℝ) :=
          funext fun m => hTheta_x0 (Tseq.seq m)
        rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have heval : (ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))) x0Hat = -lam := by
        simp only [sub_apply, add_apply,
          smul_apply, smul_eq_mul, hψ_x0, hf0_x0, hAT_x0]
        ring
      calc |lam| = |-lam| := (abs_neg lam).symm
        _ = ‖(ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))) x0Hat‖ := by
            rw [heval, Real.norm_eq_abs]
        _ ≤ ‖ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))‖ * ‖x0Hat‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))‖ := by rw [hx0Hat_norm, mul_one]
    have hfar4 : (1 / 4 : ℝ) ≤ ‖ΨHat - dualMap (BanachUltrapower.mk (mkAT Tseq))‖ := by
      rw [show ΨHat - dualMap (BanachUltrapower.mk (mkAT Tseq)) =
            dualMap (BanachUltrapower.mk (ψSeqB - mkAT Tseq)) by rw [BanachUltrapower.mk_sub, map_sub],
          hdual_norm]
      have hev : ∀ᶠ m in (𝒰 : Filter ℕ), (1 / 4 : ℝ) ≤ ‖(ψSeqB - mkAT Tseq).seq m‖ := by
        obtain ⟨M, hM⟩ := exists_nat_gt B
        refine Filter.Eventually.mono (hyperfilter_le_atTop (eventually_ge_atTop M)) fun m hm => ?_
        have hTm : ‖Tseq.seq m‖ ≤ (m : ℝ) + 1 := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          exact (hB m).trans (by linarith)
        change (1 / 4 : ℝ) ≤ ‖ιK (ψSeq m) - -(f₀N.comp (A_op (Tseq.seq m)))‖
        rw [← hΘ_val (Tseq.seq m), ← map_sub, ιK.norm_map]
        exact hψSeq_far m (Tseq.seq m) hTm
      exact BanachUltrapower.le_norm_mk_of_eventually hev
    have htri : ‖ΨHat - dualMap (BanachUltrapower.mk (mkAT Tseq))‖ ≤
        ‖ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))‖ + ‖lam • f0Hat‖ := by
      have heq : ΨHat - dualMap (BanachUltrapower.mk (mkAT Tseq)) =
          (ΨHat - (lam • f0Hat + dualMap (BanachUltrapower.mk (mkAT Tseq)))) + lam • f0Hat := by abel
      rw [heq]; exact norm_add_le _ _
    have hf0Hat_norm : ‖f0Hat‖ ≤ 1 := by
      rw [hdual_norm]
      have h1 : BanachUltrapower.mk (𝒰 := 𝒰) f0SeqB = BanachUltrapower.diagEmbed (StrongDual ℝ N) 𝒰 f₀N :=
        (BanachUltrapower.diagEmbed_apply f₀N).symm
      rw [h1, (BanachUltrapower.diagEmbed (StrongDual ℝ N) 𝒰).norm_map]
      exact hf0N_norm
    have hlam_f0 : ‖lam • f0Hat‖ ≤ |lam| := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg lam) hf0Hat_norm
    linarith
  have hΨ_not_cl : ΨHat ∉ (V.topologicalClosure : Set _) := by
    intro hmem
    change ΨHat ∈ closure (V : Set _) at hmem
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨φ, hφV, hdist⟩ := hmem (1 / 8) (by norm_num)
    rw [dist_eq_norm] at hdist
    linarith [hDist_V φ hφV]
  obtain ⟨Φy, u_hb, hΦy_lt, hΦy_gt⟩ :=
    geometric_hahn_banach_closed_point V.topologicalClosure.convex (Submodule.isClosed_topologicalClosure V) hΨ_not_cl
  have hΦy_V : ∀ φ ∈ V.topologicalClosure, Φy φ = 0 := by
    intro φ hφ
    by_contra hne
    have hmem : ((u_hb + 1) / Φy φ) • φ ∈ V.topologicalClosure := V.topologicalClosure.smul_mem _ hφ
    have hlt := hΦy_lt _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  have hΦy_ne : Φy ≠ 0 := by
    intro h0
    have h1 := hΦy_lt 0 V.topologicalClosure.zero_mem
    rw [h0, zero_apply] at h1 hΦy_gt
    linarith
  obtain ⟨yHat_raw, hyHat_eq⟩ := inclusionInDoubleDual_surjective (Y := BanachUltrapower N 𝒰) Φy
  have hyHat_ne : yHat_raw ≠ 0 := by
    intro h0; subst h0; rw [map_zero] at hyHat_eq; exact hΦy_ne hyHat_eq.symm
  have hyHat_pos : 0 < ‖yHat_raw‖ := norm_pos_iff.mpr hyHat_ne
  set yHat : BanachUltrapower N 𝒰 := ‖yHat_raw‖⁻¹ • yHat_raw
  have hyHat_norm : ‖yHat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyHat_pos, inv_mul_cancel₀ hyHat_pos.ne']
  have hyHat_V : ∀ φ ∈ V, φ yHat = 0 := by
    intro φ hφV
    have h0 : Φy φ = 0 := hΦy_V φ (Submodule.le_topologicalClosure V hφV)
    have h1 : φ yHat_raw = 0 := by
      have := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ (BanachUltrapower N 𝒰)) => Ψ φ) hyHat_eq
      change φ yHat_raw = Φy φ at this; rw [this, h0]
    rw [map_smul, h1, smul_zero]
  have hf0Hat_yHat : f0Hat yHat = 0 := by
    refine hyHat_V f0Hat ⟨1, 0, ?_⟩
    rw [one_smul]
    have h0 : mkAT 0 = 0 := BoundedSeq.ext (funext fun _ => by
      change -(f₀N.comp (A_op (0 : G))) = 0; ext z; simp)
    rw [h0, BanachUltrapower.mk_zero, map_zero, add_zero]
  have hAT_yHat : ∀ (Tseq : BoundedSeq G) (yB : BoundedSeq N),
      BanachUltrapower.mk (𝒰 := 𝒰) yB = yHat →
      Tendsto (fun m => f₀N (A_op (Tseq.seq m) (yB.seq m))) (𝒰 : Filter ℕ) (nhds 0) := by
    intro Tseq yB hyB_eq
    have hφV : dualMap (BanachUltrapower.mk (mkAT Tseq)) ∈ V :=
      ⟨0, Tseq, by rw [zero_smul, zero_add]⟩
    have h0 : dualMap (BanachUltrapower.mk (mkAT Tseq)) yHat = 0 := hyHat_V _ hφV
    rw [← hyB_eq] at h0
    have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) (mkAT Tseq) yB
    have hpair0 : BanachUltrapower.dualPairing (𝒰 := 𝒰) (mkAT Tseq) yB = 0 := h0
    rw [hpair0] at hlim
    have hlim' : Tendsto (fun m => -(f₀N (A_op (Tseq.seq m) (yB.seq m)))) (𝒰 : Filter ℕ) (nhds 0) := hlim
    simpa using hlim'.neg
  let EHat := BanachUltrapower E 𝒰
  obtain ⟨yB, hyB_eq⟩ : ∃ yB : BoundedSeq N, BanachUltrapower.mk (𝒰 := 𝒰) yB = yHat := Quotient.exists_rep yHat
  have hLy_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖Ly (yB.seq m)‖ ≤ B := by
    obtain ⟨Cy, hCy, hy⟩ := yB.bdd
    exact ⟨C * Cy, mul_nonneg hC_pos.le hCy, fun m =>
      (hLy_norm (yB.seq m)).trans (mul_le_mul_of_nonneg_left (hy m) hC_pos.le)⟩
  let L_yHat : EHat →L[ℝ] EHat := BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (yB.seq m)) hLy_bdd
  have hInv_EHat : ∀ lam : ℝ, ∃ M : EHat →L[ℝ] EHat,
      (L_yHat - lam • (1 : EHat →L[ℝ] EHat)) * M = 1 ∧ M * (L_yHat - lam • (1 : EHat →L[ℝ] EHat)) = 1 := by
    intro lam
    let zB : BoundedSeq N := yB - lam • x0SeqB
    let zHat : BanachUltrapower N 𝒰 := BanachUltrapower.mk zB
    have hzHat_eq : zHat = yHat - lam • x0Hat := by
      show BanachUltrapower.mk (yB - lam • x0SeqB) = yHat - lam • BanachUltrapower.mk x0SeqB
      rw [BanachUltrapower.mk_sub, BanachUltrapower.mk_smul, hyB_eq]
    have hzHat_ne : zHat ≠ 0 := by
      intro h0
      have hf0_z : f0Hat zHat = 0 := by rw [h0, map_zero]
      rw [hzHat_eq, map_sub, hf0Hat_yHat, map_smul, hf0_x0, smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at hf0_z
      subst hf0_z; rw [zero_smul, sub_zero] at hzHat_eq; rw [hzHat_eq] at h0
      rw [h0, norm_zero] at hyHat_norm; norm_num at hyHat_norm
    have hzHat_pos : 0 < ‖zHat‖ := norm_pos_iff.mpr hzHat_ne
    have hnorm_lim := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) zB
    have hev_pos : ∀ᶠ m in (𝒰 : Filter ℕ), ‖zHat‖ / 2 < ‖zB.seq m‖ :=
      hnorm_lim.eventually (Ioi_mem_nhds (by linarith : ‖zHat‖ / 2 < ‖zHat‖))
    let Mseq : ℕ → (E →L[ℝ] E) := fun m =>
      if h : ‖zHat‖ / 2 < ‖zB.seq m‖ then
        Classical.choose (hLy_inv (zB.seq m) (norm_pos_iff.mp (lt_trans (by positivity) h)))
      else 0
    have hMseq_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖Mseq m‖ ≤ B := by
      refine ⟨C / (‖zHat‖ / 2), by positivity, fun m => ?_⟩
      dsimp only [Mseq]
      split_ifs with h
      · have hspec := (Classical.choose_spec (hLy_inv (zB.seq m) (norm_pos_iff.mp (lt_trans (by positivity) h)))).2.2
        exact hspec.trans (div_le_div_of_nonneg_left hC_pos.le (by positivity) h.le)
      · rw [norm_zero]; positivity
    let Mhat : EHat →L[ℝ] EHat := BanachUltrapower.ultraCLM (𝒰 := 𝒰) Mseq hMseq_bdd
    have hLz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖Ly (zB.seq m)‖ ≤ B := by
      obtain ⟨Cz, hCz, hz⟩ := zB.bdd
      exact ⟨C * Cz, mul_nonneg hC_pos.le hCz, fun m =>
        (hLy_norm (zB.seq m)).trans (mul_le_mul_of_nonneg_left (hz m) hC_pos.le)⟩
    have hL_sub_eq : L_yHat - lam • (1 : EHat →L[ℝ] EHat) =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (zB.seq m)) hLz_bdd := by
      ext rHat
      obtain ⟨rB, rfl⟩ : ∃ rB : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) rB = rHat := Quotient.exists_rep rHat
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (yB.seq m)) hLy_bdd (BanachUltrapower.mk rB) -
        lam • BanachUltrapower.mk rB =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (zB.seq m)) hLz_bdd (BanachUltrapower.mk rB)
      rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
        ← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_sub]
      apply ultrapower_mk_eq_of_eventuallyEq
      refine Eventually.of_forall fun m => ?_
      have h1 := congrArg (fun T : E →L[ℝ] E => T (rB.seq m)) (hLy_linear_sub (yB.seq m) x₀N lam)
      rw [hLy_x0] at h1
      exact h1.symm
    refine ⟨Mhat, ?_, ?_⟩
    · rw [hL_sub_eq]
      ext rHat
      obtain ⟨rB, rfl⟩ : ∃ rB : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) rB = rHat := Quotient.exists_rep rHat
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (zB.seq m)) hLz_bdd
          (BanachUltrapower.ultraCLM (𝒰 := 𝒰) Mseq hMseq_bdd (BanachUltrapower.mk rB)) =
        BanachUltrapower.mk rB
      rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk]
      apply ultrapower_mk_eq_of_eventuallyEq
      refine Filter.Eventually.mono hev_pos fun m hm => ?_
      simp only [Mseq, dite_eq_left hm]
      have hspec := (Classical.choose_spec (hLy_inv (zB.seq m) (norm_pos_iff.mp (lt_trans (by positivity) hm)))).1
      exact congrArg (fun T : E →L[ℝ] E => T (rB.seq m)) hspec
    · rw [hL_sub_eq]
      ext rHat
      obtain ⟨rB, rfl⟩ : ∃ rB : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) rB = rHat := Quotient.exists_rep rHat
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) Mseq hMseq_bdd
          (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun m => Ly (zB.seq m)) hLz_bdd (BanachUltrapower.mk rB)) =
        BanachUltrapower.mk rB
      rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk]
      apply ultrapower_mk_eq_of_eventuallyEq
      refine Filter.Eventually.mono hev_pos fun m hm => ?_
      simp only [Mseq, dite_eq_left hm]
      have hspec := (Classical.choose_spec (hLy_inv (zB.seq m) (norm_pos_iff.mp (lt_trans (by positivity) hm)))).2.1
      exact congrArg (fun T : E →L[ℝ] E => T (rB.seq m)) hspec
  let Φ_map : EHat →L[ℝ] EHat →L[ℝ] ℝ := ultraBilin 𝒰 Φ
  have hΦHat_symm : ∀ u v : EHat, Φ_map u v = Φ_map v u := fun u v => by
    obtain ⟨su, rfl⟩ : ∃ su : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) su = u := Quotient.exists_rep u
    obtain ⟨sv, rfl⟩ : ∃ sv : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) sv = v := Quotient.exists_rep v
    have h1 := ultraBilin_tendsto 𝒰 Φ su sv
    have h2 := ultraBilin_tendsto 𝒰 Φ sv su
    have heq : (fun m => Φ (su.seq m) (sv.seq m)) = fun m => Φ (sv.seq m) (su.seq m) := funext fun m => hΦ_symm _ _
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΦHat_pos : ∀ u : EHat, 0 ≤ Φ_map u u := fun u => by
    obtain ⟨su, rfl⟩ : ∃ su : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) su = u := Quotient.exists_rep u
    exact ge_of_tendsto (ultraBilin_tendsto 𝒰 Φ su su) (Eventually.of_forall fun m => hΦ_pos (su.seq m))
  let rbSeqB : BoundedSeq E := BanachUltrapower.diagSeq rbE
  let rbHat : EHat := BanachUltrapower.mk rbSeqB
  have hΦHat_rb_pos : 0 < Φ_map rbHat rbHat := by
    have h1 := ultraBilin_tendsto 𝒰 Φ rbSeqB rbSeqB
    have heq : Φ_map rbHat rbHat = Φ rbE rbE := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [heq]; exact hΦ_rb_pos
  have hL_yHat_symm : ∀ u v : EHat, Φ_map (L_yHat u) v = Φ_map u (L_yHat v) := by
    intro u v
    obtain ⟨su, rfl⟩ : ∃ su : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) su = u := Quotient.exists_rep u
    obtain ⟨sv, rfl⟩ : ∃ sv : BoundedSeq E, BanachUltrapower.mk (𝒰 := 𝒰) sv = v := Quotient.exists_rep v
    obtain ⟨Cu, hCu, hsu⟩ := su.bdd
    obtain ⟨Cv, hCv, hsv⟩ := sv.bdd
    have ⟨CLy, hCLy, hLy_b⟩ := hLy_bdd
    let Lsu : BoundedSeq E := ⟨fun m => Ly (yB.seq m) (su.seq m),
      CLy * Cu, mul_nonneg hCLy hCu, fun m =>
        ((Ly (yB.seq m)).le_opNorm _).trans (mul_le_mul (hLy_b m) (hsu m) (norm_nonneg _) hCLy)⟩
    let Lsv : BoundedSeq E := ⟨fun m => Ly (yB.seq m) (sv.seq m),
      CLy * Cv, mul_nonneg hCLy hCv, fun m =>
        ((Ly (yB.seq m)).le_opNorm _).trans (mul_le_mul (hLy_b m) (hsv m) (norm_nonneg _) hCLy)⟩
    have h1 : Tendsto (fun m => Φ (Ly (yB.seq m) (su.seq m)) (sv.seq m)) (𝒰 : Filter ℕ)
        (nhds (Φ_map (L_yHat (BanachUltrapower.mk su)) (BanachUltrapower.mk sv))) := by
      have hLsu_eq : L_yHat (BanachUltrapower.mk su) = BanachUltrapower.mk Lsu :=
        BanachUltrapower.ultraCLM_mk (fun m => Ly (yB.seq m)) hLy_bdd su
      rw [hLsu_eq]
      exact ultraBilin_tendsto 𝒰 Φ Lsu sv
    have h2 : Tendsto (fun m => Φ (su.seq m) (Ly (yB.seq m) (sv.seq m))) (𝒰 : Filter ℕ)
        (nhds (Φ_map (BanachUltrapower.mk su) (L_yHat (BanachUltrapower.mk sv)))) := by
      have hLsv_eq : L_yHat (BanachUltrapower.mk sv) = BanachUltrapower.mk Lsv :=
        BanachUltrapower.ultraCLM_mk (fun m => Ly (yB.seq m)) hLy_bdd sv
      rw [hLsv_eq]
      exact ultraBilin_tendsto 𝒰 Φ su Lsv
    let brB : BoundedSeq G := ⟨fun m => bracketG (su.seq m) (sv.seq m),
      2 * (C * Cu) * (C * Cv), by positivity, fun m => by
        have h1' : C * ‖su.seq m‖ ≤ C * Cu := mul_le_mul_of_nonneg_left (hsu m) hC_pos.le
        have h2' : C * ‖sv.seq m‖ ≤ C * Cv := mul_le_mul_of_nonneg_left (hsv m) hC_pos.le
        calc ‖bracketG (su.seq m) (sv.seq m)‖ ≤ 2 * (C * ‖su.seq m‖) * (C * ‖sv.seq m‖) :=
              hbracket_norm (su.seq m) (sv.seq m)
          _ ≤ 2 * (C * Cu) * (C * Cv) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1' two_pos.le) h2' (by positivity) (by positivity)⟩
    have hzero := hAT_yHat brB yB hyB_eq
    have hdiff := h1.sub h2
    simp_rw [hbracket_eq] at hdiff
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)
  exact lax_selfAdjoint_spectrum_contradiction Φ_map hΦHat_symm hΦHat_pos hΦHat_rb_pos
    L_yHat hL_yHat_symm hInv_EHat

private theorem p15_theorem1_step5
    {N E G : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [UniformConvexSpace N] (hUS_N : IsUniformlySmooth N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hN_mt : IsMicrotransitive N) (hConn_N : IsConnected {y : N | ‖y‖ = 1})
    {x₀N : N} (hx0N_norm : ‖x₀N‖ = 1)
    {f₀N : StrongDual ℝ N} (hf0N_norm : ‖f₀N‖ ≤ 1) (hf0N_x0 : f₀N x₀N = 1)
    {vN : N} (hvN_ker : f₀N vN = 0)
    (A_op : G →ₗ[ℝ] (N →L[ℝ] N))
    (hA_op_norm : ∀ T : G, ‖A_op T‖ ≤ ‖T‖)
    (hA_op_skew : ∀ T : G, IsExpSkewHermitian (A_op T))
    (hNot_range : ∀ T : G, vN ≠ A_op T x₀N)
    {C : ℝ} (hC_pos : 0 < C)
    (Ly : N → (E →L[ℝ] E))
    (hLy_norm : ∀ y : N, ‖Ly y‖ ≤ C * ‖y‖)
    (hLy_linear_sub : ∀ (y₁ y₂ : N) (c : ℝ), Ly (y₁ - c • y₂) = Ly y₁ - c • Ly y₂)
    (hLy_x0 : Ly x₀N = 1)
    (hLy_inv : ∀ y : N, y ≠ 0 → ∃ M : E →L[ℝ] E, Ly y * M = 1 ∧ M * Ly y = 1 ∧ ‖M‖ ≤ C / ‖y‖)
    (Φ : E →L[ℝ] E →L[ℝ] ℝ) (hΦ_symm : ∀ u v, Φ u v = Φ v u) (hΦ_pos : ∀ u, 0 ≤ Φ u u)
    {rbE : E} (hΦ_rb_pos : 0 < Φ rbE rbE)
    (bracketG : E → E → G)
    (hbracket_norm : ∀ u v : E, ‖bracketG u v‖ ≤ 2 * (C * ‖u‖) * (C * ‖v‖))
    (hbracket_eq : ∀ (y : N) (u v : E), Φ (Ly y u) v - Φ u (Ly y v) = f₀N (A_op (bracketG u v) y))
    (hBCH : DynkinBCHClosure.{u}) :
    False := by
  let kerEv : Submodule ℝ (StrongDual ℝ N) :=
    { carrier := {ψ : StrongDual ℝ N | ψ x₀N = 0}
      add_mem' := fun {a b} ha hb => by change a x₀N + b x₀N = 0; rw [ha, hb, add_zero]
      zero_mem' := by change (0 : StrongDual ℝ N) x₀N = 0; simp
      smul_mem' := fun c {a} ha => by change c * a x₀N = 0; rw [ha, mul_zero] }
  have hkerEv_closed : IsClosed (kerEv : Set (StrongDual ℝ N)) :=
    isClosed_eq (ContinuousLinearMap.apply ℝ ℝ x₀N).continuous continuous_const
  have : CompleteSpace kerEv := hkerEv_closed.completeSpace_coe
  have hTheta_mem : ∀ T : G, -(f₀N.comp (A_op T)) ∈ kerEv := fun T => by
    change -(f₀N (A_op T x₀N)) = 0
    have h0 := exp_skew_state_zero (hA_op_skew T) hx0N_norm hf0N_norm hf0N_x0
    rw [h0, neg_zero]
  let Θ₀ : G →L[ℝ] StrongDual ℝ N :=
    LinearMap.mkContinuous
      { toFun := fun T => -(f₀N.comp (A_op T))
        map_add' := fun T₁ T₂ => by
          ext z
          change -(f₀N (A_op (T₁ + T₂) z)) = -(f₀N (A_op T₁ z)) + -(f₀N (A_op T₂ z))
          rw [map_add, add_apply, map_add]; ring
        map_smul' := fun c T => by
          ext z
          change -(f₀N (A_op (c • T) z)) = c * -(f₀N (A_op T z))
          rw [map_smul, smul_apply, map_smul, smul_eq_mul]; ring }
      1 fun T => by
        rw [one_mul]
        change ‖-(f₀N.comp (A_op T))‖ ≤ ‖T‖
        rw [norm_neg]
        calc ‖f₀N.comp (A_op T)‖ ≤ ‖f₀N‖ * ‖A_op T‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖T‖ := mul_le_mul hf0N_norm (hA_op_norm T) (norm_nonneg _) zero_le_one
          _ = ‖T‖ := one_mul _
  let Θ : G →L[ℝ] kerEv := Θ₀.codRestrict kerEv hTheta_mem
  have hNotSurj : ¬ Function.Surjective Θ :=
    not_surjective_theta (K := kerEv) hUS_N hN_mt hConn_N hx0N_norm hf0N_norm hf0N_x0 hvN_ker
      A_op hA_op_norm hA_op_skew hNot_range
      (kerEv.subtypeₗᵢ : kerEv →ₗᵢ[ℝ] StrongDual ℝ N) (fun ψ hψ => ⟨⟨ψ, hψ⟩, rfl⟩) Θ (fun _ => rfl) hBCH
  have hιK_x0 : ∀ k : kerEv, kerEv.subtypeₗᵢ k x₀N = 0 := fun k => k.2
  exact ultrapower_lax_contradiction (K := kerEv) (ιK := kerEv.subtypeₗᵢ) hx0N_norm hf0N_norm hf0N_x0
    A_op hA_op_norm hTheta_mem
    hιK_x0 Θ (fun _ => rfl) hNotSurj
    hC_pos Ly hLy_norm hLy_linear_sub hLy_x0 hLy_inv
    Φ hΦ_symm hΦ_pos hΦ_rb_pos bracketG hbracket_norm hbracket_eq

private theorem p15_theorem1_step5_sub
    {W X : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (N E : Submodule ℝ W) (hN_cl : IsClosed (N : Set W)) (hE_cl : IsClosed (E : Set W))
    (hUS_N : IsUniformlySmooth N)
    (gSub : Submodule ℝ X) (hgSub_cl : IsClosed (gSub : Set X))
    (hN_mt : IsMicrotransitive N) (hConn_N : IsConnected {y : N | ‖y‖ = 1})
    {x₀N : N} (hx0N_norm : ‖x₀N‖ = 1)
    {f₀N : StrongDual ℝ N} (hf0N_norm : ‖f₀N‖ ≤ 1) (hf0N_x0 : f₀N x₀N = 1)
    {vN : N} (hvN_ker : f₀N vN = 0)
    (A_op : gSub →ₗ[ℝ] (N →L[ℝ] N))
    (hA_op_norm : ∀ T : gSub, ‖A_op T‖ ≤ ‖T‖)
    (hA_op_skew : ∀ T : gSub, IsExpSkewHermitian (A_op T))
    (hNot_range : ∀ T : gSub, vN ≠ A_op T x₀N)
    {C : ℝ} (hC_pos : 0 < C)
    (Ly : N → (E →L[ℝ] E))
    (hLy_norm : ∀ y : N, ‖Ly y‖ ≤ C * ‖y‖)
    (hLy_linear_sub : ∀ (y₁ y₂ : N) (c : ℝ), Ly (y₁ - c • y₂) = Ly y₁ - c • Ly y₂)
    (hLy_x0 : Ly x₀N = 1)
    (hLy_inv : ∀ y : N, y ≠ 0 → ∃ M : E →L[ℝ] E, Ly y * M = 1 ∧ M * Ly y = 1 ∧ ‖M‖ ≤ C / ‖y‖)
    (Φ : E →L[ℝ] E →L[ℝ] ℝ) (hΦ_symm : ∀ u v, Φ u v = Φ v u) (hΦ_pos : ∀ u, 0 ≤ Φ u u)
    {rbE : E} (hΦ_rb_pos : 0 < Φ rbE rbE)
    (bracketG : E → E → gSub)
    (hbracket_norm : ∀ u v : E, ‖bracketG u v‖ ≤ 2 * (C * ‖u‖) * (C * ‖v‖))
    (hbracket_eq : ∀ (y : N) (u v : E), Φ (Ly y u) v - Φ u (Ly y v) = f₀N (A_op (bracketG u v) y))
    (hBCH : DynkinBCHClosure.{u}) :
    False := by
  have : CompleteSpace N := hN_cl.completeSpace_coe
  have : CompleteSpace E := hE_cl.completeSpace_coe
  have : CompleteSpace gSub := hgSub_cl.completeSpace_coe
  have : UniformConvexSpace N :=
    ⟨fun ε hε => by
      obtain ⟨δ, hδ, hb⟩ := UniformConvexSpace.uniform_convex (E := W) hε
      exact ⟨δ, hδ, fun x hx y hy hxy => hb hx hy hxy⟩⟩
  exact p15_theorem1_step5 hUS_N hN_mt hConn_N hx0N_norm hf0N_norm hf0N_x0 hvN_ker
    A_op hA_op_norm hA_op_skew hNot_range
    hC_pos Ly hLy_norm hLy_linear_sub hLy_x0 hLy_inv
    Φ hΦ_symm hΦ_pos hΦ_rb_pos bracketG hbracket_norm hbracket_eq hBCH

private theorem p15_theorem1_build_Ly
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Set (W →L[ℝ] W)} (hg_lie : IsNormClosedLieSubalgebra g)
    {PN : W →L[ℝ] W} {x₀ : W} (hx₀ : ‖x₀‖ = 1)
    {N E : Submodule ℝ W} {x₀N : N} (hx0N_val : (x₀N : W) = x₀)
    {C : ℝ} (hC_pos : 0 < C)
    (hIso_eq : ∀ y : N, y ≠ 0 → isotropySet g (‖y‖⁻¹ • (y : W)) = isotropySet g x₀)
    (hS_E_invar : ∀ (S : W →L[ℝ] W), S ∈ g → (∀ z : W, PN z = z → PN (S z) = 0) →
      ∀ (y : N), y ≠ 0 → (S x₀ ∈ E ↔ S (y : W) ∈ E))
    (hLiftE : ∀ (y : N) (_hy : ‖y‖ = 1) (r : E),
      ∃ S ∈ g, (∀ z : W, PN z = z → PN (S z) = 0) ∧ S (y : W) = (r : W) ∧ ‖S‖ ≤ C * ‖r‖)
    (lift0 : E → (W →L[ℝ] W))
    (hlift0_mem : ∀ r : E, lift0 r ∈ g)
    (hlift0_g0 : ∀ r : E, ∀ z : W, PN z = z → PN (lift0 r z) = 0)
    (hlift0_x0 : ∀ r : E, lift0 r x₀ = (r : W))
    (hlift0_norm : ∀ r : E, ‖lift0 r‖ ≤ C * ‖r‖)
    (hIso_vanish_N : ∀ (S : W →L[ℝ] W), S ∈ g → S x₀ = 0 → ∀ y : N, S (y : W) = 0) :
    ∃ (Ly : N → (E →L[ℝ] E)),
      (∀ (y : N) (r : E), (Ly y r : W) = lift0 r (y : W)) ∧
      (∀ y : N, ‖Ly y‖ ≤ C * ‖y‖) ∧
      (∀ (y₁ y₂ : N) (c : ℝ), Ly (y₁ - c • y₂) = Ly y₁ - c • Ly y₂) ∧
      Ly x₀N = 1 ∧
      (∀ (y : N), y ≠ 0 → ∃ M : E →L[ℝ] E, Ly y * M = 1 ∧ M * Ly y = 1 ∧ ‖M‖ ≤ C / ‖y‖) := by
  have hLy_mem : ∀ (y : N) (r : E), lift0 r (y : W) ∈ E := by
    intro y r
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact (hS_E_invar (lift0 r) (hlift0_mem r) (hlift0_g0 r) y hy0).mp
        (by rw [hlift0_x0 r]; exact r.2)
  have hLy_indep : ∀ (y : N) (S : W →L[ℝ] W), S ∈ g → (∀ z : W, PN z = z → PN (S z) = 0) →
      ∀ (r : E), S x₀ = (r : W) → S (y : W) = lift0 r (y : W) := by
    intro y S hSg _ r hSx0
    have hdiff_mem : S - lift0 r ∈ g := by
      have hneg := hg_lie.2.2.2.1 (-1) _ (hlift0_mem r)
      simpa [sub_eq_add_neg] using hg_lie.2.2.1 _ hSg _ hneg
    have hdiff_x0 : (S - lift0 r) x₀ = 0 := by
      change S x₀ - lift0 r x₀ = 0; rw [hSx0, hlift0_x0 r, sub_self]
    have h0 := hIso_vanish_N (S - lift0 r) hdiff_mem hdiff_x0 y
    exact sub_eq_zero.mp h0
  let Ly : N → (E →L[ℝ] E) := fun y =>
    LinearMap.mkContinuous
      { toFun := fun r => ⟨lift0 r (y : W), hLy_mem y r⟩
        map_add' := fun r₁ r₂ => Subtype.ext (by
          change lift0 (r₁ + r₂) (y : W) = lift0 r₁ (y : W) + lift0 r₂ (y : W)
          have h := hLy_indep y (lift0 r₁ + lift0 r₂)
            (hg_lie.2.2.1 _ (hlift0_mem r₁) _ (hlift0_mem r₂))
            (fun z hz => by simp [hlift0_g0 r₁ z hz, hlift0_g0 r₂ z hz])
            (r₁ + r₂) (by simp [hlift0_x0 r₁, hlift0_x0 r₂])
          exact h.symm)
        map_smul' := fun c r => Subtype.ext (by
          change lift0 (c • r) (y : W) = c • lift0 r (y : W)
          have h := hLy_indep y (c • lift0 r) (hg_lie.2.2.2.1 c _ (hlift0_mem r))
            (fun z hz => by simp [hlift0_g0 r z hz])
            (c • r) (by simp [hlift0_x0 r])
          exact h.symm) }
      (C * ‖y‖) fun r => by
        change ‖lift0 r (y : W)‖ ≤ C * ‖y‖ * ‖r‖
        calc ‖lift0 r (y : W)‖ ≤ ‖lift0 r‖ * ‖(y : W)‖ := (lift0 r).le_opNorm _
          _ ≤ (C * ‖r‖) * ‖y‖ := mul_le_mul_of_nonneg_right (hlift0_norm r) (norm_nonneg _)
          _ = C * ‖y‖ * ‖r‖ := by ring
  refine ⟨Ly, fun _ _ => rfl, fun y => LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_, ?_, ?_⟩
  · intro y₁ y₂ c; ext r; change lift0 r ((y₁ : W) - c • (y₂ : W)) = lift0 r (y₁ : W) - c • lift0 r (y₂ : W)
    rw [map_sub, map_smul]
  · ext r; change lift0 r (x₀N : W) = (r : W); rw [hx0N_val]; exact hlift0_x0 r
  · intro y hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let yu : N := ‖y‖⁻¹ • y
    have hyu : ‖yu‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
    let liftY : E → (W →L[ℝ] W) := fun r => ‖y‖⁻¹ • Classical.choose (hLiftE yu hyu r)
    have hliftY_mem : ∀ r : E, liftY r ∈ g := fun r =>
      hg_lie.2.2.2.1 _ _ (Classical.choose_spec (hLiftE yu hyu r)).1
    have hliftY_g0 : ∀ r : E, ∀ z : W, PN z = z → PN (liftY r z) = 0 := fun r z hz => by
      change PN (‖y‖⁻¹ • Classical.choose (hLiftE yu hyu r) z) = 0
      rw [map_smul, (Classical.choose_spec (hLiftE yu hyu r)).2.1 z hz, smul_zero]
    have hliftY_y : ∀ r : E, liftY r (y : W) = (r : W) := fun r => by
      have h1 := (Classical.choose_spec (hLiftE yu hyu r)).2.2.1
      change ‖y‖⁻¹ • Classical.choose (hLiftE yu hyu r) (y : W) = (r : W)
      rw [← map_smul]; exact h1
    have hliftY_norm : ∀ r : E, ‖liftY r‖ ≤ (C / ‖y‖) * ‖r‖ := fun r => by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos]
      have h1 := (Classical.choose_spec (hLiftE yu hyu r)).2.2.2
      calc ‖y‖⁻¹ * ‖Classical.choose (hLiftE yu hyu r)‖ ≤ ‖y‖⁻¹ * (C * ‖r‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C / ‖y‖) * ‖r‖ := by ring
    have hliftY_x0_E : ∀ r : E, liftY r x₀ ∈ E := fun r =>
      (hS_E_invar (liftY r) (hliftY_mem r) (hliftY_g0 r) y hy0).mpr (by rw [hliftY_y r]; exact r.2)
    have hMy_indep : ∀ (S : W →L[ℝ] W), S ∈ g → (∀ z : W, PN z = z → PN (S z) = 0) →
        ∀ (r : E), S (y : W) = (r : W) → S x₀ = liftY r x₀ := by
      intro S hSg _ r hSy
      have hdiff_mem : S - liftY r ∈ g := by
        have hneg := hg_lie.2.2.2.1 (-1) _ (hliftY_mem r)
        simpa [sub_eq_add_neg] using hg_lie.2.2.1 _ hSg _ hneg
      have hdiff_y : (S - liftY r) (y : W) = 0 := by
        change S (y : W) - liftY r (y : W) = 0; rw [hSy, hliftY_y r, sub_self]
      have hdiff_iso : S - liftY r ∈ isotropySet g x₀ := by
        rw [← hIso_eq y hy0]
        exact ⟨hdiff_mem, by rw [map_smul, hdiff_y, smul_zero]⟩
      exact sub_eq_zero.mp hdiff_iso.2
    let M : E →L[ℝ] E :=
      LinearMap.mkContinuous
        { toFun := fun r => ⟨liftY r x₀, hliftY_x0_E r⟩
          map_add' := fun r₁ r₂ => Subtype.ext (by
            change liftY (r₁ + r₂) x₀ = liftY r₁ x₀ + liftY r₂ x₀
            have h := hMy_indep (liftY r₁ + liftY r₂)
              (hg_lie.2.2.1 _ (hliftY_mem r₁) _ (hliftY_mem r₂))
              (fun z hz => by simp [hliftY_g0 r₁ z hz, hliftY_g0 r₂ z hz])
              (r₁ + r₂) (by simp [hliftY_y r₁, hliftY_y r₂])
            exact h.symm)
          map_smul' := fun c r => Subtype.ext (by
            change liftY (c • r) x₀ = c • liftY r x₀
            have h := hMy_indep (c • liftY r) (hg_lie.2.2.2.1 c _ (hliftY_mem r))
              (fun z hz => by simp [hliftY_g0 r z hz])
              (c • r) (by simp [hliftY_y r])
            exact h.symm) }
        (C / ‖y‖) fun r => by
          change ‖liftY r x₀‖ ≤ (C / ‖y‖) * ‖r‖
          calc ‖liftY r x₀‖ ≤ ‖liftY r‖ * ‖x₀‖ := (liftY r).le_opNorm x₀
            _ = ‖liftY r‖ := by rw [hx₀, mul_one]
            _ ≤ (C / ‖y‖) * ‖r‖ := hliftY_norm r
    refine ⟨M, ?_, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
    · ext r
      change lift0 (M r) (y : W) = (r : W)
      rw [← hLy_indep y (liftY r) (hliftY_mem r) (hliftY_g0 r) (M r) rfl, hliftY_y r]
    · ext r
      change liftY (Ly y r) x₀ = (r : W)
      rw [← hMy_indep (lift0 r) (hlift0_mem r) (hlift0_g0 r) (Ly y r) rfl, hlift0_x0 r]

private theorem p15_theorem1_build_Phi
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W] (hUS : IsUniformlySmooth W)
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W)) (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {x₀ : W} (hx₀ : ‖x₀‖ = 1)
    {f₀ : StrongDual ℝ W} (hf₀ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1)
    (hPaleyWiener : PaleyWienerBoundedGroupIdentity.{u})
    {PN : W →L[ℝ] W} (hPN_norm : ‖PN‖ = 1)
    {N R : Submodule ℝ W} (hx0_N : x₀ ∈ N)
    (hPN_eq_self : ∀ z : W, z ∈ N ↔ PN z = z)
    (hPN_eq_zero : ∀ r : W, r ∈ R ↔ PN r = 0)
    (hf0_PN : ∀ w : W, f₀ (PN w) = f₀ w)
    (hK_ker_f0 : ∀ K' ∈ isotropySet g x₀, ∀ u : W, f₀ (K' u) = 0)
    (hN_of_ker : ∀ w : W, (∀ K' ∈ isotropySet g x₀, K' w = 0) → w ∈ N)
    (hBlock : ∀ S₁ ∈ g, ∀ S₂ ∈ g,
      (∀ z ∈ N, PN (S₁ z) = 0) → (∀ z ∈ N, PN (S₂ z) = 0) →
      ∀ z ∈ N, PN (opBracket S₁ S₂ z) = PN (S₁ ((1 - PN) (S₂ z))) - PN (S₂ ((1 - PN) (S₁ z))))
    {K : W →L[ℝ] W} (hK_mem : K ∈ g) (hK_iso : K ∈ isotropySet g x₀)
    (hK_skew : IsExpSkewHermitian K) (hK_norm : ‖K‖ = 1) (hPN_K : ∀ w : W, PN (K w) = 0)
    {a : ℝ} {r_b : W} (ha_pos : 0 < a) (hrb_ne : r_b ≠ 0)
    (hrb_mem2a : r_b ∈ spectralSubspace K hK_skew R (2 * a))
    {C : ℝ}
    (lift0 : spectralSubspace K hK_skew R a → (W →L[ℝ] W))
    (hlift0_mem : ∀ r : spectralSubspace K hK_skew R a, lift0 r ∈ g)
    (hlift0_g0 : ∀ r : spectralSubspace K hK_skew R a, ∀ z : W, PN z = z → PN (lift0 r z) = 0)
    (hlift0_x0 : ∀ r : spectralSubspace K hK_skew R a, lift0 r x₀ = (r : W))
    (hlift0_norm : ∀ r : spectralSubspace K hK_skew R a, ‖lift0 r‖ ≤ C * ‖r‖)
    (hIso_PN_zero : ∀ (S : W →L[ℝ] W), S ∈ g → S x₀ = 0 → ∀ w : W, PN (S w) = 0)
    (rbE : spectralSubspace K hK_skew R a) (hrbE_val : (rbE : W) = r_b) :
    ∃ (Φ : spectralSubspace K hK_skew R a →L[ℝ] spectralSubspace K hK_skew R a →L[ℝ] ℝ),
      (∀ r₁ r₂, Φ r₁ r₂ = -f₀ (PN (lift0 r₁ (r₂ : W)))) ∧
      (∀ r₁ r₂, Φ r₁ r₂ = Φ r₂ r₁) ∧
      (∀ r, 0 ≤ Φ r r) ∧
      0 < Φ rbE rbE := by
  let E := spectralSubspace K hK_skew R a
  have hΦ_indep : ∀ (S : W →L[ℝ] W), S ∈ g → ∀ (r₁ r₂ : E), S x₀ = (r₁ : W) →
      -f₀ (PN (S (r₂ : W))) = -f₀ (PN (lift0 r₁ (r₂ : W))) := by
    intro S hSg r₁ r₂ hSx0
    have hdiff_mem : S - lift0 r₁ ∈ g := by
      have hneg := hg_lie.2.2.2.1 (-1) _ (hlift0_mem r₁)
      simpa [sub_eq_add_neg] using hg_lie.2.2.1 _ hSg _ hneg
    have hdiff_x0 : (S - lift0 r₁) x₀ = 0 := by
      change S x₀ - lift0 r₁ x₀ = 0; rw [hSx0, hlift0_x0 r₁, sub_self]
    have h0 : PN ((S - lift0 r₁) (r₂ : W)) = 0 := hIso_PN_zero _ hdiff_mem hdiff_x0 (r₂ : W)
    change PN (S (r₂ : W) - lift0 r₁ (r₂ : W)) = 0 at h0
    rw [map_sub] at h0
    rw [sub_eq_zero.mp h0]
  let Φ : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun r₁ =>
          { toFun := fun r₂ => -f₀ (PN (lift0 r₁ (r₂ : W)))
            map_add' := fun u v => by simp [map_add]; ring
            map_smul' := fun c u => by simp [map_smul] }
        map_add' := fun u v => by
          ext r₂
          change -f₀ (PN (lift0 (u + v) (r₂ : W))) = -f₀ (PN (lift0 u (r₂ : W))) + -f₀ (PN (lift0 v (r₂ : W)))
          have h := hΦ_indep (lift0 u + lift0 v) (hg_lie.2.2.1 _ (hlift0_mem u) _ (hlift0_mem v))
            (u + v) r₂ (by simp [hlift0_x0 u, hlift0_x0 v])
          rw [← h]; simp [map_add]; ring
        map_smul' := fun c u => by
          ext r₂
          change -f₀ (PN (lift0 (c • u) (r₂ : W))) = c * (-f₀ (PN (lift0 u (r₂ : W))))
          have h := hΦ_indep (c • lift0 u) (hg_lie.2.2.2.1 c _ (hlift0_mem u))
            (c • u) r₂ (by simp [hlift0_x0 u])
          rw [← h]; simp [map_smul] }
      C fun r₁ r₂ => by
        change ‖-f₀ (PN (lift0 r₁ (r₂ : W)))‖ ≤ C * ‖r₁‖ * ‖r₂‖
        rw [norm_neg]
        calc ‖f₀ (PN (lift0 r₁ (r₂ : W)))‖ ≤ ‖f₀‖ * ‖PN (lift0 r₁ (r₂ : W))‖ := f₀.le_opNorm _
          _ ≤ 1 * (‖PN‖ * ‖lift0 r₁ (r₂ : W)‖) :=
              mul_le_mul hf₀.1 (PN.le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (1 * (‖lift0 r₁‖ * ‖(r₂ : W)‖)) := by
              rw [hPN_norm]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((lift0 r₁).le_opNorm _) zero_le_one) zero_le_one
          _ ≤ C * ‖r₁‖ * ‖r₂‖ := by
              rw [one_mul, one_mul]
              exact mul_le_mul_of_nonneg_right (hlift0_norm r₁) (norm_nonneg _)
  have hΦ_symm : ∀ r₁ r₂ : E, Φ r₁ r₂ = Φ r₂ r₁ := by
    intro r₁ r₂
    have hB := hBlock (lift0 r₁) (hlift0_mem r₁) (lift0 r₂) (hlift0_mem r₂)
      (fun z hz => hlift0_g0 r₁ z ((hPN_eq_self z).mp hz))
      (fun z hz => hlift0_g0 r₂ z ((hPN_eq_self z).mp hz)) x₀ hx0_N
    have h1r1 : (1 - PN) (lift0 r₁ x₀) = (r₁ : W) := by
      rw [hlift0_x0 r₁]; change (r₁ : W) - PN (r₁ : W) = (r₁ : W)
      rw [(hPN_eq_zero r₁).mp r₁.2.1, sub_zero]
    have h1r2 : (1 - PN) (lift0 r₂ x₀) = (r₂ : W) := by
      rw [hlift0_x0 r₂]; change (r₂ : W) - PN (r₂ : W) = (r₂ : W)
      rw [(hPN_eq_zero r₂).mp r₂.2.1, sub_zero]
    rw [h1r1, h1r2] at hB
    have hbr_zero : f₀ (PN (opBracket (lift0 r₁) (lift0 r₂) x₀)) = 0 := by
      rw [hf0_PN]
      exact exp_skew_state_zero (hg_skew _ (hg_lie.2.2.2.2 _ (hlift0_mem r₁) _ (hlift0_mem r₂)))
        hx₀ hf₀.1 hf₀.2
    rw [hB, map_sub] at hbr_zero
    change -f₀ (PN (lift0 r₁ (r₂ : W))) = -f₀ (PN (lift0 r₂ (r₁ : W)))
    linarith
  have hΦ_pos : ∀ r : E, 0 ≤ Φ r r := by
    intro r
    change 0 ≤ -f₀ (PN (lift0 r (r : W)))
    rw [hf0_PN, ← hlift0_x0 r]
    linarith [skew_sq_state_nonpos (hg_skew _ (hlift0_mem r)) hx₀ hf₀.1 hf₀.2]
  have hΦ_rb_pos : 0 < Φ rbE rbE := by
    rcases lt_or_eq_of_le (hΦ_pos rbE) with hgt | heq
    · exact hgt
    · exfalso
      have hΦ_zero : ∀ r₁ : E, Φ r₁ rbE = 0 := fun r₁ => by
        have hcs := bilinform_cauchy_schwarz Φ hΦ_symm hΦ_pos r₁ rbE
        rw [← heq, mul_zero] at hcs
        nlinarith [sq_nonneg (Φ r₁ rbE)]
      have hAnn : ∀ U ∈ g, f₀ (U r_b) = 0 := by
        intro U hUg
        set χ := scaledKernel (2 * a)
        have hχ_pos : 0 < 2 * a := by positivity
        have hχ_int : Integrable χ volume := integrable_scaledKernel hχ_pos
        set S₁ : W →L[ℝ] W := U - bochnerAdConv K χ U
        have hS1_mem : S₁ ∈ g := by
          have had := bochnerAdConv_mem hg_lie hK_mem hK_skew hUg hχ_int
          have hneg := hg_lie.2.2.2.1 (-1) _ had
          simpa [S₁, sub_eq_add_neg] using hg_lie.2.2.1 _ hUg _ hneg
        have hS1_x0_E : S₁ x₀ ∈ E := by
          have hS1_x0_eq : S₁ x₀ = U x₀ - bochnerGroupConv K χ (U x₀) := by
            change U x₀ - bochnerAdConv K χ U x₀ = _
            rw [bochnerAdConv_apply_of_ker hK_skew hχ_int hK_iso.2]
          refine ⟨(hPN_eq_zero _).mpr ?_, fun η hη hsupp => ?_⟩
          · rw [hS1_x0_eq, map_sub, proj_bochnerGroupConv_eq_smul hK_skew hPN_K hχ_int,
              integral_scaledKernel hχ_pos, one_smul, sub_self]
          · rw [hS1_x0_eq]
            refine bochnerGroupConv_annihilate_sub hPaleyWiener hK_skew hK_norm hη hχ_pos ?_ (U x₀)
            intro ω hω; exact hsupp ω (by linarith)
        have h0 := hΦ_zero ⟨S₁ x₀, hS1_x0_E⟩
        have h1 := hΦ_indep S₁ hS1_mem ⟨S₁ x₀, hS1_x0_E⟩ rbE rfl
        have hPN_S1_rb : PN (S₁ r_b) = PN (U r_b) := by
          change PN (U r_b - bochnerAdConv K χ U r_b) = PN (U r_b)
          rw [map_sub, proj_bochnerAdConv_eq_of_even hK_skew hPN_K hχ_int (scaledKernel_even (2 * a)) r_b,
            bochnerGroupConv_scaledKernel_eq_zero_of_mem hK_skew hχ_pos le_rfl hrb_mem2a,
            map_zero, map_zero, sub_zero]
        change -f₀ (PN (lift0 ⟨S₁ x₀, hS1_x0_E⟩ (rbE : W))) = 0 at h0
        rw [← h1, hrbE_val, hPN_S1_rb, hf0_PN] at h0
        linarith
      have hrb_N : r_b ∈ N :=
        hN_of_ker r_b fun K' hK' => apply_eq_zero_of_dual_annihilation hUS G hG g hg_norm hx₀ hf₀ hK_ker_f0 hAnn hK'
      have hrb_0 : r_b = 0 := by
        have h1 : PN r_b = r_b := (hPN_eq_self r_b).mp hrb_N
        have h2 : PN r_b = 0 := (hPN_eq_zero r_b).mp hrb_mem2a.1
        rw [← h1, h2]
      exact hrb_ne hrb_0
  exact ⟨Φ, fun _ _ => rfl, hΦ_symm, hΦ_pos, hΦ_rb_pos⟩

/-- **Theorem 1 (Master Density Rigidity — Part I, citation-parameterized):** matches
`Challenge.lean` (`Problem15.p15_theorem1`), parameterized by the 4 atomic literature interfaces
(`LumerSkewHermitian`, `HeinrichUltrapowerDuality`, `DynkinBCHClosure`,
`PaleyWienerBoundedGroupIdentity`), all discharged in `DischargedCitations.lean`. -/
theorem p15_theorem1_of_citations
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W] (hUS : IsUniformlySmooth W)
    (_hDim : 2 ≤ Module.rank ℝ W)
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W)) (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {x₀ : W} (hx₀ : ‖x₀‖ = 1)
    (hIso : ∃ K ∈ isotropySet g x₀, K ≠ 0)
    {f₀ : StrongDual ℝ W} (hf₀ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1)
    (_hLumer : LumerSkewHermitian.{u})
    (_hHeinrich : HeinrichUltrapowerDuality.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hPaleyWiener : PaleyWienerBoundedGroupIdentity.{u}) :
    orbitClosure g x₀ = {v : W | f₀ v = 0} := by
  -- Direction 1: `orbitClosure g x₀ ⊆ {v : W | f₀ v = 0}`!
  have hSub : orbitClosure g x₀ ⊆ {v : W | f₀ v = 0} := by
    have hcl : IsClosed {v : W | f₀ v = 0} := isClosed_eq f₀.continuous continuous_const
    refine hcl.closure_subset_iff.mpr ?_
    rintro _ ⟨S, hSg, rfl⟩
    exact exp_skew_state_zero (hg_skew S hSg) hx₀ hf₀.1 hf₀.2
  refine Set.Subset.antisymm hSub fun v₀ hv0_ker => ?_
  by_contra hv0_notmem
  -- Step 1: Apply `p15_isotropy_split`!
  have hSmooth_W : ∀ y : W, ‖y‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ W,
      (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) → f₁ = f₂ :=
    fun y hy _ _ h1 h2 => supporting_functional_unique_of_isUniformlySmooth hUS hy h1 h2
  obtain ⟨hRan_incl, hR_ker_f, ⟨PN, hPN_idem, hPN_norm, hPN_ran, hPN_ker, hA_skew_state, hBlock⟩, hLeaf⟩ :=
    p15_isotropy_split hSmooth_W G hG g hg_lie hg_skew hg_norm x₀ hx₀ hIso
  set N : Submodule ℝ W := isotropyKernel g x₀
  set R : Submodule ℝ W := isotropyRange g x₀
  have hN_closed : IsClosed (N : Set W) := by
    have hEq : (N : Set W) = ⋂ K ∈ isotropySet g x₀, (LinearMap.ker (K : W →ₗ[ℝ] W) : Set W) := by
      ext w; simp [N, isotropyKernel]
    rw [hEq]
    exact isClosed_biInter fun K _ => isClosed_eq K.continuous continuous_const
  have hR_closed : IsClosed (R : Set W) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : UniformConvexSpace N :=
    ⟨fun ε hε => by
      obtain ⟨δ, hδ, hb⟩ := UniformConvexSpace.uniform_convex (E := W) hε
      exact ⟨δ, hδ, fun x hx y hy hxy => hb hx hy hxy⟩⟩
  have hx0_N : x₀ ∈ N := by
    simp only [N, isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro K hK; exact hK.2
  let x₀N : N := ⟨x₀, hx0_N⟩
  have hx0N_norm : ‖x₀N‖ = 1 := hx₀
  have hUS_N : IsUniformlySmooth N := by
    intro ε hε
    obtain ⟨τ₀, hτ0, hmod⟩ := hUS ε hε
    exact ⟨τ₀, hτ0, fun τ hτ hτlt a b ha hb => hmod τ hτ hτlt (a : W) (b : W) ha hb⟩
  -- Basic projection identities on `PN`, `N`, `R`, and `f₀`:
  have hPN_eq_self : ∀ z : W, z ∈ N ↔ PN z = z := fun z => by
    constructor
    · intro hz
      rw [← hPN_ran] at hz
      rcases hz with ⟨u, rfl⟩
      exact congrArg (fun T : W →L[ℝ] W => T u) hPN_idem
    · intro hz
      rw [← hPN_ran]; exact ⟨z, hz⟩
  have hPN_eq_zero : ∀ r : W, r ∈ R ↔ PN r = 0 := fun r => by
    rw [← hPN_ker, LinearMap.mem_ker]; rfl
  have horb_add : ∀ a b : W, a ∈ orbitClosure g x₀ → b ∈ orbitClosure g x₀ → a + b ∈ orbitClosure g x₀ := by
    intro a b ha hb
    rw [orbitClosure, Metric.mem_closure_iff] at ha hb ⊢
    intro ε hε
    obtain ⟨u, ⟨S₁, h1, rfl⟩, hua⟩ := ha (ε / 2) (by positivity)
    obtain ⟨v, ⟨S₂, h2, rfl⟩, hvb⟩ := hb (ε / 2) (by positivity)
    refine ⟨(S₁ + S₂) x₀, ⟨S₁ + S₂, hg_lie.2.2.1 _ h1 _ h2, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hua hvb ⊢
    have heq : a + b - (S₁ + S₂) x₀ = (a - S₁ x₀) + (b - S₂ x₀) := by
      rw [add_apply]; abel
    rw [heq]
    calc ‖(a - S₁ x₀) + (b - S₂ x₀)‖ ≤ ‖a - S₁ x₀‖ + ‖b - S₂ x₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hua hvb
      _ = ε := add_halves ε
  have hR_sub_orbit : (R : Set W) ⊆ orbitClosure g x₀ := by
    let orbSub : Submodule ℝ W :=
      { carrier := orbitClosure g x₀
        add_mem' := fun ha hb => horb_add _ _ ha hb
        zero_mem' := subset_closure ⟨0, hg_lie.2.1, rfl⟩
        smul_mem' := fun c _ ha => by
          have h1 : (fun w : W => c • w) '' {v : W | ∃ S ∈ g, S x₀ = v} ⊆
              {v : W | ∃ S ∈ g, S x₀ = v} := by
            rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
            exact ⟨c • S, hg_lie.2.2.2.1 c S hS, rfl⟩
          exact closure_mono h1 (image_closure_subset_closure_image (continuous_const_smul c) ⟨_, ha, rfl⟩) }
    have hsub : (⨆ K ∈ isotropySet g x₀, LinearMap.range (K : W →ₗ[ℝ] W) : Submodule ℝ W) ≤ orbSub := by
      refine iSup₂_le fun K hK => ?_
      rintro _ ⟨u, rfl⟩
      exact hRan_incl K hK u
    exact (isClosed_closure : IsClosed (orbitClosure g x₀)).closure_subset_iff.mpr hsub
  have hf0_PN : ∀ w : W, f₀ (PN w) = f₀ w := fun w => by
    have hker : w - PN w ∈ R := by
      rw [hPN_eq_zero, map_sub]
      have h2 := congrArg (fun T : W →L[ℝ] W => T w) hPN_idem
      change PN (PN w) = PN w at h2
      rw [h2, sub_self]
    have h0 : f₀ (w - PN w) = 0 := hR_ker_f x₀ hx0_N hx₀ f₀ hf₀.1 hf₀.2 (w - PN w) hker
    rw [map_sub] at h0; linarith
  -- Step 1b: `v_N := PN v₀ ∈ N` satisfies `f₀ v_N = 0` and `v_N ∉ orbitClosure g x₀`, so `S_N` is connected!
  have hvN_mem : PN v₀ ∈ N := (hPN_eq_self (PN v₀)).mpr (congrArg (fun T : W →L[ℝ] W => T v₀) hPN_idem)
  let vN : N := ⟨PN v₀, hvN_mem⟩
  have hvN_ker : f₀ (vN : W) = 0 := by rw [hf0_PN]; exact hv0_ker
  have hvN_not_orbit : (vN : W) ∉ orbitClosure g x₀ := by
    intro hmem
    have hrem : v₀ - (vN : W) ∈ R := by
      rw [hPN_eq_zero, map_sub]
      have h2 := congrArg (fun T : W →L[ℝ] W => T v₀) hPN_idem
      change PN (PN v₀) = PN v₀ at h2
      rw [h2, sub_self]
    have hrem_orb : v₀ - (vN : W) ∈ orbitClosure g x₀ := hR_sub_orbit hrem
    have hv0_eq : v₀ = (vN : W) + (v₀ - (vN : W)) := by abel
    rw [hv0_eq] at hv0_notmem
    exact hv0_notmem (horb_add _ _ hmem hrem_orb)
  have hvN_ne : vN ≠ 0 := by
    intro h0
    have hval : (vN : W) = 0 := congrArg Subtype.val h0
    rw [hval] at hvN_not_orbit
    exact hvN_not_orbit (subset_closure ⟨0, hg_lie.2.1, rfl⟩)
  have hIndep : ∀ c : ℝ, vN ≠ c • x₀N := by
    intro c heq
    have hval : (vN : W) = c • x₀ := congrArg Subtype.val heq
    have hf : f₀ (vN : W) = c := by rw [hval, map_smul, smul_eq_mul, hf₀.2, mul_one]
    rw [hvN_ker] at hf
    have hc0 : c = 0 := hf.symm
    subst hc0; rw [zero_smul] at heq; exact hvN_ne heq
  have hConn_N : IsConnected {y : N | ‖(y : W)‖ = 1} :=
    isConnected_unitSphere_of_two_indep hx0N_norm hvN_ne hIndep
  -- Step 1c: Apply leaf invariance `hLeaf hConn_N`!
  obtain ⟨hIso_leaf, hN_mt_raw⟩ := hLeaf hConn_N
  have hN_mt : IsMicrotransitive N := fun ε hε => by
    obtain ⟨δ, hδ, hstep⟩ := hN_mt_raw ε hε
    refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
    obtain ⟨T, hTxy, hTn⟩ := hstep x y hx hy (by rwa [norm_sub_rev])
    exact ⟨T, hTxy, hTn⟩
  have hIso_eq : ∀ y : N, y ≠ 0 → isotropySet g (‖y‖⁻¹ • (y : W)) = isotropySet g x₀ := by
    intro y hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyu_mem : ‖y‖⁻¹ • (y : W) ∈ N := N.smul_mem ‖y‖⁻¹ y.2
    have hyu_norm : ‖‖y‖⁻¹ • (y : W)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, show ‖(y : W)‖ = ‖y‖ from rfl,
        inv_mul_cancel₀ hypos.ne']
    exact (hIso_leaf _ hyu_mem hyu_norm).2.1
  -- Step 2: Normalize `K ∈ isotropySet g x₀` with `‖K‖ = 1`, pick `a > 0` and `r_b ∈ E_K(2a) \ {0}`!
  obtain ⟨K_raw, hK_raw_iso, hK_raw_ne⟩ := hIso
  have hK_raw_pos : 0 < ‖K_raw‖ := norm_pos_iff.mpr hK_raw_ne
  set K : W →L[ℝ] W := ‖K_raw‖⁻¹ • K_raw
  have hK_mem : K ∈ g := hg_lie.2.2.2.1 _ _ hK_raw_iso.1
  have hK_iso : K ∈ isotropySet g x₀ := ⟨hK_mem, by simp [K, hK_raw_iso.2]⟩
  have hK_skew : IsExpSkewHermitian K := hg_skew K hK_mem
  have hK_norm : ‖K‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK_raw_pos, inv_mul_cancel₀ hK_raw_pos.ne']
  have hK_N : ∀ z : W, PN z = z → K z = 0 := fun z hz => by
    have hzN : z ∈ N := (hPN_eq_self z).mpr hz
    simp only [N, isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hzN
    exact hzN K hK_iso
  have hPN_K : ∀ w : W, PN (K w) = 0 := fun w => by
    rw [← hPN_eq_zero]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem K (Submodule.mem_iSup_of_mem hK_iso ⟨w, rfl⟩))
  obtain ⟨a, r_b, ha_pos, hrb_ne, hrb_mem2a⟩ :=
    exists_nonzero_mem_spectralSubspace hPaleyWiener hK_skew hK_norm hPN_ker hPN_K
  set E : Submodule ℝ W := spectralSubspace K hK_skew R a
  have hE_closed : IsClosed (E : Set W) := isClosed_spectralSubspace hK_skew hR_closed a
  have : CompleteSpace E := hE_closed.completeSpace_coe
  have hrb_memE : r_b ∈ E := spectralSubspace_antitone hK_skew (by linarith : a ≤ 2 * a) hrb_mem2a
  -- Step 3: Uniform dyadic contraction constant `C > 0` on `E`!
  obtain ⟨C, hC_pos, hLift⟩ :=
    dyadic_contraction_lift hPaleyWiener G hG g hg_lie hg_norm hK_mem hK_skew hK_norm hK_N hPN_K ha_pos
  -- Step 4a: Invariance `S x₀ ∈ E ↔ S y ∈ E` for `S ∈ g₀` and nonzero `y ∈ N`!
  have hS_E_invar : ∀ (S : W →L[ℝ] W), S ∈ g → (∀ z : W, PN z = z → PN (S z) = 0) →
      ∀ (y : N), y ≠ 0 → (S x₀ ∈ E ↔ S (y : W) ∈ E) := by
    intro S hSg hSg0 y hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hSx0_R : S x₀ ∈ R := (hPN_eq_zero _).mpr (hSg0 x₀ ((hPN_eq_self x₀).mp hx0_N))
    have hSy_R : S (y : W) ∈ R := (hPN_eq_zero _).mpr (hSg0 y ((hPN_eq_self y).mp y.2))
    have hKx0 : K x₀ = 0 := hK_iso.2
    have hKy : K (y : W) = 0 := hK_N y ((hPN_eq_self y).mp y.2)
    constructor
    · intro hmem
      refine ⟨hSy_R, fun η hη hsupp => ?_⟩
      have had_mem : bochnerAdConv K η S ∈ g := bochnerAdConv_mem hg_lie hK_mem hK_skew hSg hη
      have had_x0 : bochnerAdConv K η S x₀ = 0 := by
        rw [bochnerAdConv_apply_of_ker hK_skew hη hKx0]; exact hmem.2 η hη hsupp
      have had_iso : bochnerAdConv K η S ∈ isotropySet g (‖y‖⁻¹ • (y : W)) := by
        rw [hIso_eq y hy0]; exact ⟨had_mem, had_x0⟩
      have had_y : bochnerAdConv K η S (y : W) = 0 := by
        have h1 := had_iso.2
        rw [map_smul] at h1
        exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hypos.ne')
      rw [← bochnerAdConv_apply_of_ker hK_skew hη hKy]; exact had_y
    · intro hmem
      refine ⟨hSx0_R, fun η hη hsupp => ?_⟩
      have had_mem : bochnerAdConv K η S ∈ g := bochnerAdConv_mem hg_lie hK_mem hK_skew hSg hη
      have had_y : bochnerAdConv K η S (y : W) = 0 := by
        rw [bochnerAdConv_apply_of_ker hK_skew hη hKy]; exact hmem.2 η hη hsupp
      have had_iso : bochnerAdConv K η S ∈ isotropySet g x₀ := by
        rw [← hIso_eq y hy0]
        exact ⟨had_mem, by rw [map_smul, had_y, smul_zero]⟩
      rw [← bochnerAdConv_apply_of_ker hK_skew hη hKx0]; exact had_iso.2
  -- Helper: lift any `r : E` at any unit `y ∈ N` to `S ∈ g₀` with `S y = r`, `‖S‖ ≤ C * ‖r‖`!
  have hLiftE : ∀ (y : N) (hy : ‖y‖ = 1) (r : E),
      ∃ S ∈ g, (∀ z : W, PN z = z → PN (S z) = 0) ∧ S (y : W) = (r : W) ∧ ‖S‖ ≤ C * ‖r‖ := by
    intro y hy r
    exact hLift (y : W) (r : W) hy ((hPN_eq_self y).mp y.2) ((hPN_eq_zero r).mp r.2.1)
      (bochnerGroupConv_scaledKernel_eq_zero_of_mem hK_skew ha_pos le_rfl r.2)
  -- Choose canonical lift `lift0 (r : E)` at `x₀`!
  let lift0 : E → (W →L[ℝ] W) := fun r => Classical.choose (hLiftE x₀N hx0N_norm r)
  have hlift0_mem : ∀ r : E, lift0 r ∈ g := fun r => (Classical.choose_spec (hLiftE x₀N hx0N_norm r)).1
  have hlift0_g0 : ∀ r : E, ∀ z : W, PN z = z → PN (lift0 r z) = 0 :=
    fun r => (Classical.choose_spec (hLiftE x₀N hx0N_norm r)).2.1
  have hlift0_x0 : ∀ r : E, lift0 r x₀ = (r : W) :=
    fun r => (Classical.choose_spec (hLiftE x₀N hx0N_norm r)).2.2.1
  have hlift0_norm : ∀ r : E, ‖lift0 r‖ ≤ C * ‖r‖ :=
    fun r => (Classical.choose_spec (hLiftE x₀N hx0N_norm r)).2.2.2
  -- Uniqueness on `N` and on `PN ∘ S|_R`: if `S ∈ g` has `S x₀ = 0`, then `S|_N = 0` and `PN ∘ S = 0`!
  have hIso_vanish_N : ∀ (S : W →L[ℝ] W), S ∈ g → S x₀ = 0 → ∀ y : N, S (y : W) = 0 := by
    intro S hSg hSx0 y
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hS_iso : S ∈ isotropySet g (‖y‖⁻¹ • (y : W)) := by
        rw [hIso_eq y hy0]; exact ⟨hSg, hSx0⟩
      have h1 := hS_iso.2; rw [map_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hypos.ne')
  have hIso_PN_zero : ∀ (S : W →L[ℝ] W), S ∈ g → S x₀ = 0 → ∀ w : W, PN (S w) = 0 := by
    intro S hSg hSx0 w
    rw [← hPN_eq_zero]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem ⟨hSg, hSx0⟩ ⟨w, rfl⟩))
  -- Step 4b: Define `Ly (y : N) : E →L[ℝ] E` (`r ↦ S y` for any `S ∈ g₀` with `S x₀ = r`)!
  obtain ⟨Ly, hLy_val, hLy_norm, hLy_linear_sub, hLy_x0, hLy_inv⟩ :=
    p15_theorem1_build_Ly hg_lie hx₀ (x₀N := x₀N) rfl hC_pos hIso_eq hS_E_invar hLiftE
      lift0 hlift0_mem hlift0_g0 hlift0_x0 hlift0_norm hIso_vanish_N
  -- Step 4c: Define continuous symmetric PSD bilinear form `Φ : E →L[ℝ] E →L[ℝ] ℝ`
  -- `Φ r₁ r₂ = -f₀ (PN (lift0 r₁ r₂))` and prove `0 < Φ r_b r_b`!
  let rbE : E := ⟨r_b, hrb_memE⟩
  have hK_ker_f0 : ∀ K' ∈ isotropySet g x₀, ∀ u : W, f₀ (K' u) = 0 := fun K' hK' u =>
    hR_ker_f x₀ hx0_N hx₀ f₀ hf₀.1 hf₀.2 (K' u)
      (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem K' (Submodule.mem_iSup_of_mem hK' ⟨u, rfl⟩)))
  have hN_of_ker : ∀ w : W, (∀ K' ∈ isotropySet g x₀, K' w = 0) → w ∈ N := by
    intro w hw
    simp only [N, isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    exact hw
  obtain ⟨Φ, hΦ_val, hΦ_symm, hΦ_pos, hΦ_rb_pos⟩ :=
    p15_theorem1_build_Phi hUS G hG g hg_lie hg_skew hg_norm hx₀ hf₀ hPaleyWiener hPN_norm hx0_N
      hPN_eq_self hPN_eq_zero hf0_PN hK_ker_f0 hN_of_ker hBlock
      hK_mem hK_iso hK_skew hK_norm hPN_K ha_pos hrb_ne hrb_mem2a
      lift0 hlift0_mem hlift0_g0 hlift0_x0 hlift0_norm hIso_PN_zero rbE rfl
  -- Step 5a: Define `A_T : N →L[ℝ] N`, `f₀N : StrongDual ℝ N`, `kerEv`, and `Θ : gSub →L[ℝ] kerEv`!
  let f₀N : StrongDual ℝ N := f₀.comp N.subtypeL
  have hf0N_norm : ‖f₀N‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le f₀ N.subtypeL).trans
      ((mul_le_mul hf₀.1 (ContinuousLinearMap.opNorm_le_bound N.subtypeL zero_le_one fun z => by
        rw [one_mul]; rfl) (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hf0N_x0 : f₀N x₀N = 1 := hf₀.2
  let PN_toN : W →L[ℝ] N := PN.codRestrict N fun w => by
    rw [hPN_eq_self]; exact congrArg (fun T : W →L[ℝ] W => T w) hPN_idem
  have hPN_toN_norm : ‖PN_toN‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; change ‖PN w‖ ≤ ‖w‖; exact (PN.le_opNorm w).trans (by rw [hPN_norm, one_mul])
  let A_op : (W →L[ℝ] W) → (N →L[ℝ] N) := fun T => PN_toN.comp (T.comp N.subtypeL)
  have hA_op_norm : ∀ T : W →L[ℝ] W, ‖A_op T‖ ≤ ‖T‖ := fun T => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z => ?_
    change ‖PN (T (z : W))‖ ≤ ‖T‖ * ‖(z : W)‖
    calc ‖PN (T (z : W))‖ ≤ ‖PN‖ * ‖T (z : W)‖ := PN.le_opNorm _
      _ = ‖T (z : W)‖ := by rw [hPN_norm, one_mul]
      _ ≤ ‖T‖ * ‖(z : W)‖ := T.le_opNorm _
  have hA_op_skew : ∀ T ∈ g, IsExpSkewHermitian (A_op T) := fun T hTg =>
    (compress_skew_by_retraction N.subtypeₗᵢ PN_toN hPN_toN_norm
      (fun z => Subtype.ext ((hPN_eq_self z).mp z.2)) (hg_skew T hTg)).1
  let gSub : Submodule ℝ (W →L[ℝ] W) :=
    { carrier := g
      add_mem' := fun ha hb => hg_lie.2.2.1 _ ha _ hb
      zero_mem' := hg_lie.2.1
      smul_mem' := fun c _ ha => hg_lie.2.2.2.1 c _ ha }
  have : CompleteSpace gSub := hg_lie.1.completeSpace_coe
  let A_opL : gSub →ₗ[ℝ] (N →L[ℝ] N) :=
    { toFun := fun T => A_op T.1
      map_add' := fun T₁ T₂ => by
        ext z
        change PN ((T₁.1 + T₂.1) (z : W)) = PN (T₁.1 (z : W)) + PN (T₂.1 (z : W))
        rw [add_apply, map_add]
      map_smul' := fun c T => by
        ext z
        change PN ((c • T.1) (z : W)) = c • PN (T.1 (z : W))
        rw [smul_apply, map_smul] }
  have hNot_range : ∀ T : gSub, vN ≠ A_opL T x₀N := fun T hvN_eq => by
    have hTx0_orb : T.1 x₀ ∈ orbitClosure g x₀ := subset_closure ⟨T.1, T.2, rfl⟩
    have hrem_R : T.1 x₀ - PN (T.1 x₀) ∈ R := by
      rw [hPN_eq_zero, map_sub]
      have h2 := congrArg (fun U : W →L[ℝ] W => U (T.1 x₀)) hPN_idem
      change PN (PN (T.1 x₀)) = PN (T.1 x₀) at h2
      rw [h2, sub_self]
    have hrem_orb : -(T.1 x₀ - PN (T.1 x₀)) ∈ orbitClosure g x₀ :=
      hR_sub_orbit (R.neg_mem hrem_R)
    have hvN_val : (vN : W) = T.1 x₀ + -(T.1 x₀ - PN (T.1 x₀)) := by
      have : (vN : W) = PN (T.1 x₀) := congrArg Subtype.val hvN_eq
      rw [this]; abel
    rw [hvN_val] at hvN_not_orbit
    exact hvN_not_orbit (horb_add _ _ hTx0_orb hrem_orb)
  let bracketG : E → E → gSub := fun u v =>
    ⟨opBracket (lift0 u) (lift0 v), hg_lie.2.2.2.2 _ (hlift0_mem u) _ (hlift0_mem v)⟩
  have hbracket_norm : ∀ u v : E, ‖bracketG u v‖ ≤ 2 * (C * ‖u‖) * (C * ‖v‖) := fun u v => by
    change ‖opBracket (lift0 u) (lift0 v)‖ ≤ 2 * (C * ‖u‖) * (C * ‖v‖)
    calc ‖opBracket (lift0 u) (lift0 v)‖
        ≤ ‖lift0 u * lift0 v‖ + ‖lift0 v * lift0 u‖ := norm_sub_le _ _
      _ ≤ ‖lift0 u‖ * ‖lift0 v‖ + ‖lift0 v‖ * ‖lift0 u‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (C * ‖u‖) * (C * ‖v‖) + (C * ‖v‖) * (C * ‖u‖) :=
          add_le_add (mul_le_mul (hlift0_norm u) (hlift0_norm v) (norm_nonneg _) (by positivity))
            (mul_le_mul (hlift0_norm v) (hlift0_norm u) (norm_nonneg _) (by positivity))
      _ = 2 * (C * ‖u‖) * (C * ‖v‖) := by ring
  have hbracket_eq : ∀ (y : N) (u v : E), Φ (Ly y u) v - Φ u (Ly y v) = f₀N (A_opL (bracketG u v) y) := by
    intro y u v
    rw [hΦ_symm (Ly y u) v]
    have hB := hBlock (lift0 u) (hlift0_mem u) (lift0 v) (hlift0_mem v)
      (fun z hz => hlift0_g0 u z ((hPN_eq_self z).mp hz))
      (fun z hz => hlift0_g0 v z ((hPN_eq_self z).mp hz)) (y : W) y.2
    have h1u : (1 - PN) (lift0 u (y : W)) = (Ly y u : W) := by
      rw [hLy_val y u]
      change lift0 u (y : W) - PN (lift0 u (y : W)) = lift0 u (y : W)
      rw [hlift0_g0 u (y : W) ((hPN_eq_self _).mp y.2), sub_zero]
    have h1v : (1 - PN) (lift0 v (y : W)) = (Ly y v : W) := by
      rw [hLy_val y v]
      change lift0 v (y : W) - PN (lift0 v (y : W)) = lift0 v (y : W)
      rw [hlift0_g0 v (y : W) ((hPN_eq_self _).mp y.2), sub_zero]
    rw [h1u, h1v] at hB
    rw [hΦ_val v (Ly y u), hΦ_val u (Ly y v)]
    change -f₀ (PN (lift0 v (Ly y u : W))) - -f₀ (PN (lift0 u (Ly y v : W))) =
      f₀ (PN (opBracket (lift0 u) (lift0 v) (y : W)))
    rw [hB, map_sub]; ring
  have hConn_N' : IsConnected {y : N | ‖y‖ = 1} := hConn_N
  have hvN_ker' : f₀N vN = 0 := hvN_ker
  exact p15_theorem1_step5_sub N E hN_closed hE_closed hUS_N gSub hg_lie.1
    hN_mt hConn_N' hx0N_norm hf0N_norm hf0N_x0 hvN_ker'
    A_opL (fun T => hA_op_norm T.1) (fun T => hA_op_skew T.1 T.2) hNot_range
    hC_pos Ly hLy_norm hLy_linear_sub hLy_x0 hLy_inv
    Φ hΦ_symm hΦ_pos hΦ_rb_pos bracketG hbracket_norm hbracket_eq hBCH

end Theorem1Final

end MicrotransitiveBanachSpacesAreHilbert.Problem15
