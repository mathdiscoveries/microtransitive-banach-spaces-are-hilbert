/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps

/-!
# Ultrapower Kit for Part II

Permanence facts for the Banach ultrapower `E^𝒰` used in Part II of the proof (kit K1):

* `isLipschitzTransitive_ultrapower`: `Λ`-Lipschitz transitivity passes to `E^𝒰` with the
  same constant `Λ`.
* `tendsto_norm_ultraCLM`: the norm of an operator ultrapower is the ultralimit of the norms.
* `isExpSkewHermitian_ultraCLM`: ultrapowers of skew-Hermitian operators (`Z(E)`) are
  skew-Hermitian, and `isClosed_setOf_isExpSkewHermitian`: `Z(E)` is norm-closed.
* `ultraSet g` (the operator ultrapower `g^𝒰` of a set `g`): closed under the Lie operations
  when `g` is, and `isNormClosedLieSubalgebra_closure_ultraSet`: its norm closure is a
  norm-closed Lie subalgebra, inside `Z(E^𝒰)` when `g ⊆ Z(E)`.
* `exists_eigvec_of_approx`: approximate eigenvectors give exact eigenvectors in `E^𝒰`.
* `isIsometricToHilbert_of_ultrapower`: if `E^𝒰` is isometric to a Hilbert space, so is `E`
  (so a non-Euclidean space has non-Euclidean ultrapowers).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapower

open Filter Topology

universe u

section Kit

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- **`Λ`-LT permanence.** A `Λ`-Lipschitz transitive space has `Λ`-Lipschitz transitive
ultrapowers. -/
theorem isLipschitzTransitive_ultrapower {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) : IsLipschitzTransitive (BanachUltrapower E 𝒰) Λ := by
  intro a b ha hb
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := exists_unit_rep (𝒰 := 𝒰) hb
  choose T hTxy hTn using fun n => hLT (x.seq n) (y.seq n) (hx n) (hy n)
  refine ⟨ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) T, ?_, ?_⟩
  · change mk ⟨fun n => T n (x.seq n), _⟩ = mk y
    rw [mk_eq_iff]
    exact tendsto_const_nhds.congr fun n => by simp [hTxy n]
  · have hd := tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    rw [mk_sub] at hd
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set d := ‖(mk x : BanachUltrapower E 𝒰) - mk y‖
    have hΛ1 : 0 < Λ + 1 := by linarith
    have hε : 0 < δ / (Λ + 1) := div_pos hδ hΛ1
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n - y.seq n‖ ≤ d + δ / (Λ + 1) :=
      hd.eventually (Iic_mem_nhds (by linarith))
    have hle := norm_ultraIsoOver_sub_id_le (𝒰 := 𝒰) (𝕜 := ℝ) T
      (M := Λ * (d + δ / (Λ + 1))) (mul_nonneg hΛ (by positivity)) (by
        filter_upwards [hev] with n hn
        exact (hTn n).trans (mul_le_mul_of_nonneg_left hn hΛ))
    refine hle.trans ?_
    have hsmall : Λ * (δ / (Λ + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hΛ1]
      nlinarith
    nlinarith

/-- **Exact norm of an operator ultrapower**: `‖(T_n)_𝒰‖ = lim_𝒰 ‖T_n‖`. -/
theorem tendsto_norm_ultraCLM (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    Tendsto (fun n => ‖T n‖) (𝒰 : Filter ℕ) (𝓝 ‖ultraCLM (𝒰 := 𝒰) T hT‖) := by
  have ⟨C, _, hTC⟩ := hT
  obtain ⟨L, hL0, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds
    (𝒰.map fun n => ‖T n‖) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall fun n => ⟨norm_nonneg _, hTC n⟩)
  have hL' : Tendsto (fun n => ‖T n‖) (𝒰 : Filter ℕ) (𝓝 L) := by
    rw [Tendsto, ← Ultrafilter.coe_map]; exact hL
  suffices h : ‖ultraCLM (𝒰 := 𝒰) T hT‖ = L by rw [h]; exact hL'
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact norm_ultraCLM_le_of_eventually T hT (by linarith [hL0.1])
      (hL'.eventually (Iic_mem_nhds (by linarith)))
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    choose x hx using fun n => (T n).exists_lt_apply_of_lt_opNorm
      (show ‖T n‖ - ε < ‖T n‖ by linarith)
    let xs : BoundedSeq E := ⟨x, 1, zero_le_one, fun n => (hx n).1.le⟩
    have hxs : ‖(mk xs : BanachUltrapower E 𝒰)‖ ≤ 1 := norm_mk_le_of_forall fun n => (hx n).1.le
    have hU : ‖ultraCLM (𝒰 := 𝒰) T hT (mk xs)‖ ≤ ‖ultraCLM (𝒰 := 𝒰) T hT‖ :=
      ((ultraCLM T hT).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hxs)
    have hlow : L - ε ≤ ‖ultraCLM (𝒰 := 𝒰) T hT (mk xs)‖ := by
      rw [ultraCLM_mk]
      exact le_of_tendsto_of_tendsto (hL'.sub_const ε) (tendsto_norm_mk _)
        (Eventually.of_forall fun n => (hx n).2.le)
    linarith

/-- `NormedSpace.exp` is continuous on `E →L[ℝ] E`. -/
theorem continuous_exp_clm [CompleteSpace E] :
    Continuous (fun S : E →L[ℝ] E => NormedSpace.exp S) := by
  rw [continuous_iff_continuousAt]
  intro S₀
  set R : ℝ := ‖S₀‖ + 1
  have hmem : Metric.ball (0 : E →L[ℝ] E) R ∈ 𝓝 S₀ :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  refine ContinuousOn.continuousAt (s := Metric.ball 0 R) ?_ hmem
  have heq : (fun S : E →L[ℝ] E => NormedSpace.exp S) =
      fun S => ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • S ^ k) :=
    funext fun S => exp_eq_tsum_inv_fact (𝕂 := ℝ) S
  rw [heq]
  refine continuousOn_tsum (u := fun k : ℕ => R ^ k / (k.factorial : ℝ))
    (fun k => ((continuous_pow k).const_smul ((k.factorial : ℝ)⁻¹)).continuousOn)
    (Real.summable_pow_div_factorial R) fun k S hS => ?_
  rw [Metric.mem_ball, dist_zero_right] at hS
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_clm_pow_le S (by positivity) hS.le k) (by positivity)

/-- `Z(E)` is norm-closed: the skew-Hermitian operators form a closed set. -/
theorem isClosed_setOf_isExpSkewHermitian [CompleteSpace E] :
    IsClosed {S : E →L[ℝ] E | IsExpSkewHermitian S} := by
  have hset : {S : E →L[ℝ] E | IsExpSkewHermitian S} =
      ⋂ (t : ℝ) (x : E), {S : E →L[ℝ] E | ‖NormedSpace.exp (t • S) x‖ = ‖x‖} := by
    ext S; simp [IsExpSkewHermitian]
  rw [hset]
  refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq ?_ continuous_const
  have hexp : Continuous fun S : E →L[ℝ] E => NormedSpace.exp (t • S) :=
    continuous_exp_clm.comp (continuous_const_smul t)
  exact ((ContinuousLinearMap.apply ℝ E x).continuous.comp hexp).norm

/-- Ultrapowers of skew-Hermitian operators are skew-Hermitian. -/
theorem isExpSkewHermitian_ultraCLM [CompleteSpace E] (S : ℕ → E →L[ℝ] E)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hskew : ∀ n, IsExpSkewHermitian (S n)) :
    IsExpSkewHermitian (ultraCLM (𝒰 := 𝒰) S hS) := by
  intro t a
  rw [← ultraCLM_smul, exp_ultraCLM]
  induction a using ind with
  | h x =>
    rw [ultraCLM_mk]
    refine tendsto_nhds_unique (tendsto_norm_mk _) ?_
    exact (tendsto_norm_mk x).congr fun n => (hskew n t (x.seq n)).symm

/-- The operator ultrapower `g^𝒰` of a set `g`: all ultrapowers of uniformly bounded
sequences in `g`. -/
def ultraSet (g : Set (E →L[ℝ] E)) :
    Set (BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰) :=
  {A | ∃ (S : ℕ → E →L[ℝ] E) (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C),
    (∀ n, S n ∈ g) ∧ ultraCLM S hS = A}

theorem zero_mem_ultraSet {g : Set (E →L[ℝ] E)} (h0 : (0 : E →L[ℝ] E) ∈ g) :
    (0 : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰) ∈ ultraSet (𝒰 := 𝒰) g := by
  refine ⟨fun _ => 0, ⟨0, le_rfl, fun _ => by simp⟩, fun _ => h0, ?_⟩
  ext a
  induction a using ind with
  | h x =>
    rw [ultraCLM_mk]
    exact (mk_zero (E := E) (𝒰 := 𝒰)).symm ▸ congrArg mk (BoundedSeq.ext (funext fun n => by
      simp))

theorem add_mem_ultraSet {g : Set (E →L[ℝ] E)} (hadd : ∀ A ∈ g, ∀ B ∈ g, A + B ∈ g)
    {A B : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰}
    (hA : A ∈ ultraSet (𝒰 := 𝒰) g) (hB : B ∈ ultraSet (𝒰 := 𝒰) g) :
    A + B ∈ ultraSet (𝒰 := 𝒰) g := by
  obtain ⟨S, hS, hSg, rfl⟩ := hA
  obtain ⟨T, hT, hTg, rfl⟩ := hB
  exact ⟨_, _, fun n => hadd _ (hSg n) _ (hTg n), ultraCLM_add S T hS hT⟩

theorem smul_mem_ultraSet {g : Set (E →L[ℝ] E)} (hsmul : ∀ (c : ℝ), ∀ A ∈ g, c • A ∈ g)
    (c : ℝ) {A : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰}
    (hA : A ∈ ultraSet (𝒰 := 𝒰) g) : c • A ∈ ultraSet (𝒰 := 𝒰) g := by
  obtain ⟨S, hS, hSg, rfl⟩ := hA
  exact ⟨_, _, fun n => hsmul c _ (hSg n), ultraCLM_smul c S hS⟩

theorem opBracket_mem_ultraSet {g : Set (E →L[ℝ] E)}
    (hbr : ∀ A ∈ g, ∀ B ∈ g, opBracket A B ∈ g)
    {A B : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰}
    (hA : A ∈ ultraSet (𝒰 := 𝒰) g) (hB : B ∈ ultraSet (𝒰 := 𝒰) g) :
    opBracket A B ∈ ultraSet (𝒰 := 𝒰) g := by
  obtain ⟨S, hS, hSg, rfl⟩ := hA
  obtain ⟨T, hT, hTg, rfl⟩ := hB
  have ⟨Cs, hCs, hs⟩ := hS
  have ⟨Ct, hCt, ht⟩ := hT
  have hST : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖opBracket (S n) (T n)‖ ≤ C :=
    ⟨Cs * Ct + Ct * Cs, by positivity, fun n => (norm_sub_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hs n) (ht n) (norm_nonneg _) hCs))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (ht n) (hs n) (norm_nonneg _) hCt)))⟩
  refine ⟨fun n => opBracket (S n) (T n), hST, fun n => hbr _ (hSg n) _ (hTg n), ?_⟩
  ext a
  induction a using ind with
  | h x => rfl

/-- **`g^𝒰`.** The norm closure of the operator ultrapower of a Lie subalgebra is a norm-closed
Lie subalgebra. -/
theorem isNormClosedLieSubalgebra_closure_ultraSet {g : Set (E →L[ℝ] E)}
    (hg : IsNormClosedLieSubalgebra g) :
    IsNormClosedLieSubalgebra (closure (ultraSet (𝒰 := 𝒰) g)) := by
  obtain ⟨-, h0, hadd, hsmul, hbr⟩ := hg
  refine ⟨isClosed_closure, subset_closure (zero_mem_ultraSet h0), fun A hA B hB => ?_,
    fun c A hA => ?_, fun A hA B hB => ?_⟩
  · exact map_mem_closure₂ continuous_add hA hB fun _ ha _ hb => add_mem_ultraSet hadd ha hb
  · exact map_mem_closure (continuous_const_smul c) hA fun _ ha => smul_mem_ultraSet hsmul c ha
  · exact map_mem_closure₂ (by unfold opBracket; fun_prop) hA hB
      fun _ ha _ hb => opBracket_mem_ultraSet hbr ha hb

/-- `g^𝒰 ⊆ Z(E^𝒰)` when `g ⊆ Z(E)`. -/
theorem closure_ultraSet_subset_skew [CompleteSpace E] {g : Set (E →L[ℝ] E)}
    (hg : ∀ S ∈ g, IsExpSkewHermitian S) {A : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰}
    (hA : A ∈ closure (ultraSet (𝒰 := 𝒰) g)) : IsExpSkewHermitian A := by
  refine closure_minimal (fun B hB => ?_) isClosed_setOf_isExpSkewHermitian hA
  obtain ⟨S, hS, hSg, rfl⟩ := hB
  exact isExpSkewHermitian_ultraCLM S hS fun n => hg _ (hSg n)

/-- **Approximate eigenvectors become exact in `E^𝒰`.** -/
theorem exists_eigvec_of_approx (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (μ : ℝ) (x : ℕ → E) (hx : ∀ n, ‖x n‖ = 1)
    (happrox : Tendsto (fun n => ‖T n (x n) - μ • x n‖) (𝒰 : Filter ℕ) (𝓝 0)) :
    ∃ a : BanachUltrapower E 𝒰, ‖a‖ = 1 ∧ ultraCLM T hT a = μ • a := by
  let xs : BoundedSeq E := ⟨x, 1, zero_le_one, fun n => (hx n).le⟩
  refine ⟨mk xs, ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_norm_mk xs)
      (tendsto_const_nhds.congr fun n => (hx n).symm)
  · rw [ultraCLM_mk, ← mk_smul, mk_eq_iff]
    exact happrox

/-- **Non-Euclidean permanence.** If `E^𝒰` is isometric to a Hilbert space, then so is `E`
(`E` is complete). -/
theorem isIsometricToHilbert_of_ultrapower [CompleteSpace E]
    (h : IsIsometricToHilbert ℝ (BanachUltrapower E 𝒰)) : IsIsometricToHilbert ℝ E := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let φ : E →ₗᵢ[ℝ] H := e.toLinearIsometry.comp (diagEmbed E 𝒰)
  have hpar : ∀ x y : E,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y
    have hH := parallelogram_law_with_norm ℝ (φ x) (φ y)
    simp only [sq] at hH
    rwa [← map_add, ← map_sub, φ.norm_map, φ.norm_map, φ.norm_map, φ.norm_map] at hH
  let inst : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar
  exact ⟨E, inferInstance, inst, inferInstance, ⟨LinearIsometryEquiv.refl ℝ E⟩⟩

/-- The subgroup ultrapower `G^𝒰` of a subgroup `G ≤ Iso(E)`. -/
def ultraSubgroup (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    Subgroup (BanachUltrapower E 𝒰 ≃ₗᵢ[ℝ] BanachUltrapower E 𝒰) where
  carrier := {T | ∃ S : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, S n ∈ G) ∧ ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) S = T}
  mul_mem' := by
    rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
    refine ⟨fun n => S₁ n * S₂ n, fun n => G.mul_mem (hS₁ n) (hS₂ n), ?_⟩
    ext a
    induction a using ind with
    | h x => rfl
  one_mem' := by
    refine ⟨fun _ => 1, fun _ => G.one_mem, ?_⟩
    ext a
    induction a using ind with
    | h x => rfl
  inv_mem' := by
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fun n => (S n)⁻¹, fun n => G.inv_mem (hS n), ?_⟩
    ext a
    induction a using ind with
    | h x => rfl

/-- Subgroup microtransitivity passes to the ultrapower `(E^𝒰, G^𝒰)`. -/
theorem isSubgroupMicrotransitive_ultrapower {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : IsSubgroupMicrotransitive G) :
    IsSubgroupMicrotransitive (ultraSubgroup (𝒰 := 𝒰) G) := by
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := hG (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a b ha hb hab => ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := exists_unit_rep (𝒰 := 𝒰) hb
  have hd := tendsto_norm_mk (𝒰 := 𝒰) (y - x)
  rw [mk_sub] at hd
  have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖y.seq n - x.seq n‖ < δ :=
    hd.eventually (Iio_mem_nhds hab)
  have hex : ∀ n, ∃ T : E ≃ₗᵢ[ℝ] E, T ∈ G ∧
      (‖y.seq n - x.seq n‖ < δ → T (x.seq n) = y.seq n ∧ ‖(T : E →L[ℝ] E) - 1‖ < ε / 2) := by
    intro n
    by_cases hn : ‖y.seq n - x.seq n‖ < δ
    · obtain ⟨T, hTG, hTxy, hTn⟩ := hstep (x.seq n) (y.seq n) (hx n) (hy n) hn
      exact ⟨T, hTG, fun _ => ⟨hTxy, hTn⟩⟩
    · exact ⟨1, G.one_mem, fun h => absurd h hn⟩
  choose T hTG hT using hex
  refine ⟨ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) T, ⟨T, hTG, rfl⟩, ?_, ?_⟩
  · change mk ⟨fun n => T n (x.seq n), _⟩ = mk y
    rw [mk_eq_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [(hT n hn).1]
  · exact lt_of_le_of_lt
      (norm_ultraIsoOver_sub_id_le (𝒰 := 𝒰) (𝕜 := ℝ) T (M := ε / 2) (half_pos hε).le (by
        filter_upwards [hev] with n hn
        exact (hT n hn).2.le))
      (half_lt_self hε)

/-- Uniform infinitesimal transitivity passes to `(E^𝒰, g^𝒰)` whenever `E^𝒰` is smooth. -/
theorem isUniformInfTransitive_ultrapower {g : Set (E →L[ℝ] E)} {Λ₀ : ℝ} (hΛ₀ : 0 ≤ Λ₀)
    (hg : IsUniformInfTransitive g Λ₀)
    (hsmooth : ∀ z : BanachUltrapower E 𝒰, ‖z‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ (BanachUltrapower E 𝒰),
      (‖f₁‖ ≤ 1 ∧ f₁ z = 1) → (‖f₂‖ ≤ 1 ∧ f₂ z = 1) → f₁ = f₂) :
    IsUniformInfTransitive (ultraSet (𝒰 := 𝒰) g) Λ₀ := by
  intro a f ha hf hfa v hfv
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨vb, rfl⟩ : ∃ vb : BoundedSeq E, mk vb = v := Quotient.exists_rep v
  have hexJ : ∀ n, ∃ fn : StrongDual ℝ E, ‖fn‖ ≤ 1 ∧ fn (x.seq n) = 1 := by
    intro n
    obtain ⟨fn, hfn1, hfnx⟩ := exists_dual_vector ℝ (x.seq n) (by rw [hx n]; norm_num)
    exact ⟨fn, hfn1.le, by rw [hfnx, hx n]; rfl⟩
  choose fn hfn1 hfnx using hexJ
  let fb : BoundedSeq (StrongDual ℝ E) := ⟨fn, 1, zero_le_one, hfn1⟩
  let fU : StrongDual ℝ (BanachUltrapower E 𝒰) := ultrapowerDualMap E 𝒰 (mk fb)
  have hfU1 : ‖fU‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
    induction b using ind with
    | h yb =>
      change ‖dualPairing (𝒰 := 𝒰) fb yb‖ ≤ 1 * BoundedSeq.ultraNorm 𝒰 yb
      rw [one_mul, Real.norm_eq_abs]
      refine (abs_dualPairing_le (𝒰 := 𝒰) fb yb).trans ?_
      have hfb : BoundedSeq.ultraNorm 𝒰 fb ≤ 1 :=
        le_of_tendsto (BoundedSeq.tendsto_ultraNorm 𝒰 fb) (Eventually.of_forall hfn1)
      simpa using mul_le_mul_of_nonneg_right hfb (BoundedSeq.ultraNorm_nonneg 𝒰 yb)
  have hfUx : fU (mk x) = 1 := by
    change dualPairing (𝒰 := 𝒰) fb x = 1
    exact tendsto_nhds_unique (tendsto_dualPairing (𝒰 := 𝒰) fb x)
      (tendsto_const_nhds.congr fun n => (hfnx n).symm)
  have hf_eq : f = fU := hsmooth (mk x) ha f fU ⟨hf, hfa⟩ ⟨hfU1, hfUx⟩
  have hlim0 : Tendsto (fun n => fn n (vb.seq n)) (𝒰 : Filter ℕ) (𝓝 0) := by
    have h1 := tendsto_dualPairing (𝒰 := 𝒰) fb vb
    have h2 : dualPairing (𝒰 := 𝒰) fb vb = 0 := by
      change fU (mk vb) = 0; rw [← hf_eq, hfv]
    rwa [h2] at h1
  let wn : ℕ → E := fun n => vb.seq n - (fn n (vb.seq n)) • x.seq n
  have hfnw : ∀ n, fn n (wn n) = 0 := fun n => by
    simp [wn, map_sub, map_smul, hfnx n]
  choose S hSg hSx hSn using fun n => hg (x.seq n) (fn n) (hx n) (hfn1 n) (hfnx n) (wn n) (hfnw n)
  obtain ⟨Cv, hCv, hv_bdd⟩ := vb.bdd
  have hwn_bdd : ∀ n, ‖wn n‖ ≤ 2 * Cv := fun n => by
    have h1 : ‖fn n (vb.seq n)‖ ≤ Cv := by
      calc ‖fn n (vb.seq n)‖ ≤ ‖fn n‖ * ‖vb.seq n‖ := (fn n).le_opNorm _
        _ ≤ 1 * Cv := mul_le_mul (hfn1 n) (hv_bdd n) (norm_nonneg _) zero_le_one
        _ = Cv := one_mul _
    calc ‖wn n‖ ≤ ‖vb.seq n‖ + ‖(fn n (vb.seq n)) • x.seq n‖ := norm_sub_le _ _
      _ = ‖vb.seq n‖ + ‖fn n (vb.seq n)‖ * ‖x.seq n‖ := by rw [norm_smul]
      _ ≤ Cv + Cv * 1 := add_le_add (hv_bdd n) (mul_le_mul h1 (hx n).le (norm_nonneg _) hCv)
      _ = 2 * Cv := by ring
  have hSbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C :=
    ⟨Λ₀ * (2 * Cv), by positivity, fun n =>
      (hSn n).trans (mul_le_mul_of_nonneg_left (hwn_bdd n) hΛ₀)⟩
  refine ⟨ultraCLM (𝒰 := 𝒰) S hSbdd, ⟨S, hSbdd, hSg, rfl⟩, ?_, ?_⟩
  · rw [ultraCLM_mk, mk_eq_iff]
    have hdiff : (fun n => ‖S n (x.seq n) - vb.seq n‖) = fun n => |fn n (vb.seq n)| := by
      ext n
      rw [hSx n]
      have hsub : wn n - vb.seq n = -(fn n (vb.seq n) • x.seq n) := by simp [wn]
      rw [hsub, norm_neg, norm_smul, hx n, mul_one, Real.norm_eq_abs]
    rw [hdiff]
    simpa using hlim0.abs
  · have hwn_norm : Tendsto (fun n => ‖wn n‖) (𝒰 : Filter ℕ)
        (𝓝 ‖(mk vb : BanachUltrapower E 𝒰)‖) := by
      have hw : mk ⟨wn, 2 * Cv, by positivity, hwn_bdd⟩ = (mk vb : BanachUltrapower E 𝒰) := by
        rw [mk_eq_iff]
        have hdiff : (fun n => ‖wn n - vb.seq n‖) = fun n => |fn n (vb.seq n)| := by
          ext n
          have hsub : wn n - vb.seq n = -(fn n (vb.seq n) • x.seq n) := by simp [wn]
          rw [hsub, norm_neg, norm_smul, hx n, mul_one, Real.norm_eq_abs]
        rw [hdiff]
        simpa using hlim0.abs
      rw [← hw]
      exact tendsto_norm_mk _
    exact le_of_tendsto_of_tendsto (tendsto_norm_ultraCLM S hSbdd)
      (hwn_norm.const_mul Λ₀) (Eventually.of_forall hSn)

end Kit

end MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapower
