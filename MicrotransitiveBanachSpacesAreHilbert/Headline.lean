/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.UniformConvex
public import MicrotransitiveBanachSpacesAreHilbert.Modulus
public import MicrotransitiveBanachSpacesAreHilbert.HilbertIso

/-!
# Headline: proofs of the main statements

The theorems below carry the same names and the same statements as the self-contained
specification (`Challenge.lean`, not imported here).

* `spec_x1` (X1, lemma), `spec_lemmaD` (Lemma D, lemma), `spec_theoremA` (Theorem A, main),
  `spec_corollaryB` (Corollary B, main), `spec_corollaryC` (Corollary C, main), with
  `δ_X = modulusOfConvexity E`.
* Main binders: `[Nontrivial E]` (for Theorem A and Corollary B), `[CompleteSpace E]`, `1 ≤ Λ`,
  `IsLipschitzTransitive E Λ`, and the one atomic external citation
  `hcite : UMSTImpliesUniformlyConvex` (arXiv:1906.09279 Cor. 2.13). Smoothness is proved (`lt_smooth`).
* Chain: `Λ`-LT ⇒ UMST with `β ε = ε / Λ` ⇒ (citation) `UniformConvexSpace E` ⇒
  `0 < δ_X (1 / (4Λ))` for nonzero `E`, giving Theorem A and Corollary B.
  Corollary C follows from uniform convexity and LT even for the zero space.
* "J(x)" is rendered as "any norming functional of x"; smoothness makes it unique.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **X1 (telescoping bound).** `X` smooth and uniformly convex, `x` unit, `‖T‖ ≤ 1`,
`y = T x` unit, `y ≠ x`, `ε = ‖T - I‖ ∈ (0, 1]`: `2 ε δ_X(‖y - x‖ / (4ε)) ≤ ‖J y - J x‖`. -/
theorem spec_x1 [UniformConvexSpace E]
    (hsmooth : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
      (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
    {x y : E} (hx : ‖x‖ = 1) {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) (hy : T x = y) (hy1 : ‖y‖ = 1)
    (hyx : y ≠ x) (hε0 : 0 < ‖T - ContinuousLinearMap.id ℝ E‖)
    (hε1 : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1)
    {jx jy : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1 ∧ jx x = 1) (hjy : ‖jy‖ ≤ 1 ∧ jy y = 1) :
    2 * ‖T - ContinuousLinearMap.id ℝ E‖ *
        modulusOfConvexity E (‖y - x‖ / (4 * ‖T - ContinuousLinearMap.id ℝ E‖)) ≤
      ‖jy - jx‖ := by
  have _ := hy1
  have _ := hyx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  exact two_mul_modulus_le_norm_sub modulusOfConvexity_monotoneOn modulusOfConvexity_ineq
    hT hε0 hε1 le_rfl hx hy hjx.1 hjx.2 hjy.1 hjy.2
    (fun f₁ f₂ h₁ h₂ => hsmooth x hx f₁ f₂ h₁ h₂)

/-- **Lemma D (discrete orbit).** `X` smooth, `x` unit, `T` a surjective isometry with
`‖T - I‖ ≤ ε`, `t = ‖T x - x‖`; for every `n ≥ 1` with `n t - n (n - 1) ε t / 2 ∈ (0, 2]`:
`2 δ_X(n t - n (n - 1) ε t / 2) ≤ n ‖J (T x) - J x‖`. -/
theorem spec_lemmaD
    (hsmooth : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
      (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
    {x : E} (hx : ‖x‖ = 1) (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hε : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    {jx jTx : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1 ∧ jx x = 1) (hjTx : ‖jTx‖ ≤ 1 ∧ jTx (T x) = 1)
    (n : ℕ) (hn : 1 ≤ n)
    (hpos : 0 < n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2)
    (hle : n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2 ≤ 2) :
    2 * modulusOfConvexity E (n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2) ≤
      n * ‖jTx - jx‖ := by
  have _ := hn
  have _ := hle
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hT1 : ‖(T : E →L[ℝ] E)‖ ≤ 1 := T.toLinearIsometry.norm_toContinuousLinearMap_le
  exact lemmaD modulusOfConvexity_monotoneOn modulusOfConvexity_ineq hT1 hε hx hjx.1 hjx.2
    hjTx.1 hjTx.2 (fun f₁ f₂ h₁ h₂ => hsmooth x hx f₁ f₂ h₁ h₂) n hpos.le

-- atomic external citation: 1906.09279 Cor 2.13 (UMST ⇒ UC), the binder `hcite`
/-- The citation applied to a `Λ`-LT Banach space. -/
theorem uniformConvexSpace_of_lt [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    UniformConvexSpace E :=
  hcite E (hLT.isUMST (by linarith))

/-- Theorem A for a nonzero uniformly convex `Λ`-LT space (no citation needed). -/
theorem theoremA_of_uniformConvex [Nontrivial E] [UniformConvexSpace E] {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive E Λ) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨J, hJ, hsm⟩ := lt_exists_J hLT
  refine ⟨fun x hx => ⟨J x, hJ x hx, fun f hf => hsm x hx f hf.1 hf.2⟩,
    modulusOfConvexity_pos (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith), ?_⟩
  intro x y hx hy f g hf hg
  exact theoremA_of_lt modulusOfConvexity_monotoneOn modulusOfConvexity_ineq hLT hx hy
    hf.1 hf.2 hg.1 hg.2

/-- **Theorem A.** A nonzero `Λ`-Lipschitz-transitive real Banach space (`Λ ≥ 1`) is smooth,
`c = δ_X(1 / (4Λ)) > 0`, and for unit `x, y` and their norming functionals `f`, `g`:
`c ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖`. -/
theorem spec_theoremA [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  have := uniformConvexSpace_of_lt hΛ hLT hcite
  exact theoremA_of_uniformConvex hΛ hLT

/-- Corollary B for a nonzero complete uniformly convex `Λ`-LT space (no citation needed). -/
theorem corollaryB_of_uniformConvex [Nontrivial E] [CompleteSpace E] [UniformConvexSpace E]
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) :=
  corollaryB_of_lt modulusOfConvexity_monotoneOn
    (fun _ hr hr2 => modulusOfConvexity_pos hr hr2) modulusOfConvexity_ineq hLT

/-- **Corollary B.** The dual of a nonzero `Λ`-Lipschitz-transitive real Banach space
(`Λ ≥ 1`) is `(Λ / c)`-Lipschitz transitive, `c = δ_X(1 / (4Λ))`. -/
theorem spec_corollaryB [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) := by
  have := uniformConvexSpace_of_lt hΛ hLT hcite
  exact corollaryB_of_uniformConvex hLT

-- atomic external citation: 1906.09279 Cor 2.13 (UMST ⇒ UC), the binder `hcite`
/-- **Corollary C.** Every `Λ`-Lipschitz-transitive real Banach space (`Λ ≥ 1`) is isomorphic
(linearly homeomorphic, not necessarily isometric) to a real Hilbert space: there is a complete
real inner product space `H` and a continuous linear equivalence `E ≃L[ℝ] H`. -/
theorem spec_corollaryC [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  have := uniformConvexSpace_of_lt hΛ hLT hcite
  exact corollaryC_of_uniformConvex hΛ hLT

end MicrotransitiveBanachSpacesAreHilbert
