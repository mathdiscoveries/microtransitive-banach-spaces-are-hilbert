# Formalization statement: Microtransitive Banach spaces are Hilbert spaces

This specification states all 13 compared theorems in the package:
- **5 baseline Lipschitz-transitive theorems** (`spec_x1`, `spec_lemmaD`, `spec_theoremA`, `spec_corollaryB`, `spec_corollaryC`), preserving the original baseline signatures (where `spec_theoremA`, `spec_corollaryB`, and `spec_corollaryC` take the single classical proposition `UMSTImpliesUniformlyConvex` as an explicit hypothesis for backwards compatibility);
- **3 unconditional baseline companions** (`spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`) carrying zero external hypotheses (`UMSTImpliesUniformlyConvex` is proved internally);
- **5 unconditional Problem 1.5 headline theorems** (`Problem15.p15_theorem1`, `Problem15.p15_theorem2`, `Problem15.p15_theorem3`, `Problem15.p15_main_theorem`, `Problem15.p15_solves_problem_1_5`) carrying zero external hypotheses and solving Problem 1.5 of Cabello Sánchez, Ferenczi, and Randrianantoanina (`arXiv:2012.08344v2`, §1.6) and Question 4 of Cabello Sánchez (`arXiv:2109.01906`, §4, p. 23) over both `ℝ` and `ℂ`.

---

## Definitions

Let `E` be a normed vector space over `ℝ` (or over `𝕜 ∈ {ℝ, ℂ}` where indicated), `S_E = {x ∈ E : ‖x‖ = 1}` its unit sphere, `E* = StrongDual ℝ E` (or `StrongDual 𝕜 E`) its continuous dual, `B(E)` the bounded linear operators on `E` with operator norm `‖·‖`, and `Iso_ℝ(E)` (resp. `Iso_𝕜(E)`) its group of surjective `ℝ`-linear (resp. `𝕜`-linear) isometries.

1. **Norming functional & smoothness (real):** A real norming functional of a unit vector `x ∈ S_E` is `f ∈ StrongDual ℝ E` with `‖f‖ ≤ 1` and `f(x) = 1`. The space `E` is *smooth* when every unit vector `x ∈ S_E` has a unique real norming functional (`∃! f ∈ StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f(x) = 1`).
2. **`Λ`-Lipschitz-transitive (real, `IsLipschitzTransitive E Λ`):** For a real normed space `E` and `Λ ∈ ℝ`, for all `x, y ∈ S_E` there exists `T ∈ Iso_ℝ(E)` with `T(x) = y` and `‖T - I‖ ≤ Λ ‖x - y‖`.
3. **Modulus of convexity (`modulusOfConvexity E ε`):** For a real normed space `E` and `ε ∈ ℝ`,
   `δ_E(ε) = inf { 1 - ‖(1/2)(a + b)‖ : a, b ∈ E, ‖a‖ ≤ 1, ‖b‖ ≤ 1, ‖a - b‖ ≥ ε }`.
4. **UMST implies uniform convexity (`UMSTImpliesUniformlyConvex`):** Every real Banach space `Y` that is uniformly micro-semitransitive — i.e., there exists `β : ℝ → ℝ` with `β(ε) > 0` for all `ε ∈ (0, 2)` such that for every `ε ∈ (0, 2)` and all unit vectors `x, y ∈ S_Y` with `‖x - y‖ < β(ε)`, there is a bounded linear operator `T ∈ B(Y)` with `‖T‖ = 1`, `T(x) = y`, and `‖T - I‖ < ε` — is uniformly convex (`UniformConvexSpace Y`). *(Legacy compatibility proposition; proved internally in pure-kernel Lean 4.)*
5. **Microtransitive (real, `IsMicrotransitive E`):** For a real normed space `E`, for every `ε > 0` there exists `δ > 0` such that for all `x, y ∈ S_E` with `‖x - y‖ < δ`, there exists `T ∈ Iso_ℝ(E)` with `T(x) = y` and `‖T - I‖ < ε`.
6. **Problem 1.5 (`Problem_1_5`):** Every real Banach space `X` that is microtransitive admits an inner product inducing its norm (`InnerProductSpaceable X`, equivalently its norm satisfies the parallelogram law).
7. **Operator commutator (`opBracket A B`):** For `A, B ∈ B(E)` (real scalars), `[A, B] = A B - B A`.
8. **Exponentially skew-Hermitian operator (`IsExpSkewHermitian S`):** For `S ∈ B(E)` (real scalars), `‖exp(t S) x‖ = ‖x‖` for every `t ∈ ℝ` and every `x ∈ E`.
9. **Norm-closed real Lie subalgebra (`IsNormClosedLieSubalgebra g`):** A subset `g ⊆ B(E)` (real scalars) that is norm-closed, contains `0`, and is closed under addition, real scalar multiplication, and operator commutator `[A, B]`.
10. **Subgroup microtransitivity (`IsSubgroupMicrotransitive G`):** For a subgroup `G ≤ Iso_ℝ(E)`, for every `ε > 0` there exists `δ > 0` such that for all `x, y ∈ S_E` with `‖y - x‖ < δ`, there exists `T ∈ G` with `T(x) = y` and `‖T - I‖ < ε`.
11. **Isotropy subalgebra (`isotropySet g x₀`):** `k_{x₀}(g) = { K ∈ g : K(x₀) = 0 }`.
12. **Closed infinitesimal orbit (`orbitClosure g x₀`):** `M_{x₀} = closure { S(x₀) : S ∈ g }` (norm closure in `E`).
13. **Microtransitive over `𝕜 ∈ {ℝ, ℂ}` (`IsMicrotransitiveOver 𝕜 E`):** For `𝕜 ∈ {ℝ, ℂ}` and a `𝕜`-normed space `E`, for every `ε > 0` there exists `δ > 0` such that for all `x, y ∈ S_E` with `‖x - y‖ < δ`, there exists `T ∈ Iso_𝕜(E)` with `T(x) = y` and `‖T - I‖ < ε`.
14. **`Λ`-Lipschitz-transitive over `𝕜 ∈ {ℝ, ℂ}` (`IsLipschitzTransitiveOver 𝕜 E Λ`):** For `𝕜 ∈ {ℝ, ℂ}`, a `𝕜`-normed space `E`, and `Λ ∈ ℝ`, for all `x, y ∈ S_E` there exists `T ∈ Iso_𝕜(E)` with `T(x) = y` and `‖T - I‖ ≤ Λ ‖x - y‖`.
15. **Isometric to a `𝕜`-Hilbert space (`IsIsometricToHilbert 𝕜 E`):** There exists a complete `𝕜`-inner product space `H` (in the same universe as `E`) and a surjective `𝕜`-linear isometry `E ≃ₗᵢ[𝕜] H`.
16. **Linearly isomorphic to a `𝕜`-Hilbert space (`IsIsomorphicToHilbert 𝕜 E`):** There exists a complete `𝕜`-inner product space `H` (in the same universe as `E`) and a `𝕜`-linear homeomorphism (continuous linear equivalence) `E ≃L[𝕜] H`.
17. **Uniformly smooth (`IsUniformlySmooth E`):** For a real normed space `E`, for every `ε > 0` there exists `δ > 0` such that for every `t ∈ (0, δ)` and all unit vectors `x, y ∈ S_E`,
    `(‖x + t y‖ + ‖x - t y‖) / 2 - 1 ≤ ε t`.

---

## Claims (13 Compared Theorems)

### A. Baseline Lipschitz-Transitive Theorems (5 Theorems)

1. **`spec_x1` (X1, telescoping bound — 0 external hypotheses).** Let `E` be a uniformly convex real normed space that is smooth (every unit vector has at most one real norming functional), let `x ∈ S_E`, let `T ∈ B(E)` have `‖T‖ ≤ 1` with `y = T(x) ∈ S_E`, `y ≠ x`, and `ε = ‖T - I‖ ∈ (0, 1]`. For any real norming functionals `jx` of `x` and `jy` of `y`,
   `2 ε δ_E(‖y - x‖ / (4 ε)) ≤ ‖jy - jx‖`.

2. **`spec_lemmaD` (Lemma D, discrete orbit — 0 external hypotheses).** Let `E` be a smooth real normed space, `x ∈ S_E`, `T ∈ Iso_ℝ(E)` with `‖T - I‖ ≤ ε`, and `t = ‖T(x) - x‖`. For any real norming functionals `jx` of `x` and `jTx` of `T(x)`, and every integer `n ≥ 1` with `0 < n t - n (n - 1) ε t / 2 ≤ 2`,
   `2 δ_E(n t - n (n - 1) ε t / 2) ≤ n ‖jTx - jx‖`.

3. **`spec_theoremA` (Theorem A, legacy baseline signature — takes `UMSTImpliesUniformlyConvex`).** Assuming `UMSTImpliesUniformlyConvex`, let `E ≠ {0}` be a real Banach space and `Λ ≥ 1` such that `E` is `Λ`-Lipschitz-transitive over `ℝ`. Then:
   - `E` is smooth (every unit vector has a unique real norming functional);
   - `c := δ_E(1 / (4 Λ)) > 0`;
   - for all `x, y ∈ S_E` and their real norming functionals `f, g`, `c ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖`.

4. **`spec_corollaryB` (Corollary B, legacy baseline signature — takes `UMSTImpliesUniformlyConvex`).** Assuming `UMSTImpliesUniformlyConvex`, let `E ≠ {0}` be a real Banach space and `Λ ≥ 1` such that `E` is `Λ`-Lipschitz-transitive over `ℝ`. Then the strong dual `E* = StrongDual ℝ E` is `(Λ / δ_E(1 / (4 Λ)))`-Lipschitz-transitive over `ℝ`.

5. **`spec_corollaryC` (Corollary C, legacy baseline signature — takes `UMSTImpliesUniformlyConvex`).** Assuming `UMSTImpliesUniformlyConvex`, let `E` be a real Banach space and `Λ ≥ 1` such that `E` is `Λ`-Lipschitz-transitive over `ℝ`. Then `E` is linearly homeomorphic to a real Hilbert space (there exists a complete real inner product space `H` in the same universe and a continuous linear equivalence `E ≃L[ℝ] H`).

### B. Unconditional Baseline Companions (3 Theorems — 0 External Hypotheses)

6. **`spec_theoremA_unconditional` (Theorem A, unconditional).** Exact same statement as `spec_theoremA` without the `UMSTImpliesUniformlyConvex` hypothesis.

7. **`spec_corollaryB_unconditional` (Corollary B, unconditional).** Exact same statement as `spec_corollaryB` without the `UMSTImpliesUniformlyConvex` hypothesis.

8. **`spec_corollaryC_unconditional` (Corollary C, unconditional).** Exact same statement as `spec_corollaryC` without the `UMSTImpliesUniformlyConvex` hypothesis.

### C. Problem 1.5 Headline Theorems (5 Theorems — 0 External Hypotheses)

9. **`Problem15.p15_theorem1` (Theorem 1 — Master Density Rigidity).** Let `W` be a real Banach space that is uniformly convex and uniformly smooth with `dim_ℝ W ≥ 2` (`2 ≤ Module.rank ℝ W`). Let `G ≤ Iso_ℝ(W)` be a microtransitive subgroup on `S_W`, and let `g ⊆ B(W)` be a norm-closed real Lie subalgebra consisting of exponentially skew-Hermitian operators and normalized by `G` (for all `T ∈ G` and `S ∈ g`, `T S T⁻¹ ∈ g`). Let `x₀ ∈ S_W` have nontrivial isotropy in `g` (`∃ K ∈ k_{x₀}(g), K ≠ 0`), and let `f₀ ∈ StrongDual ℝ W` be a real norming functional of `x₀` (`‖f₀‖ ≤ 1` and `f₀(x₀) = 1`). Then the closed infinitesimal orbit equals the kernel of `f₀`:
   `orbitClosure g x₀ = { v ∈ W : f₀(v) = 0 }`.

10. **`Problem15.p15_theorem2` (Theorem 2 — Equivalence of Microtransitivity and Lipschitz-Transitivity, Hilbert Isomorphism, `C^ω` Norm, Bi-Lipschitz Duality, and Dual LT).** Let `𝕜 ∈ {ℝ, ℂ}` and let `Y` be a `𝕜`-Banach space (with its compatible real scalar structure) that is microtransitive over `𝕜`. Then all five conclusions hold:
    - **(i)** There exists `Λ' ≥ 1` such that `Y` is `Λ'`-Lipschitz-transitive over `𝕜`;
    - **(ii)** `Y` is linearly isomorphic to a `𝕜`-Hilbert space (`IsIsomorphicToHilbert 𝕜 Y`);
    - **(iii)** The norm `y ↦ ‖y‖` is real-analytic (`AnalyticOnNhd ℝ`) on `Y \ {0}`;
    - **(iv)** There exist `c > 0` and `L > 0` such that every unit vector `y ∈ S_Y` has a unique real norming functional `f ∈ StrongDual ℝ Y` (`‖f‖ ≤ 1, f(y) = 1`), and for all unit `x, y ∈ S_Y` and their real norming functionals `fx, fy`, `c ‖x - y‖ ≤ ‖fx - fy‖ ≤ L ‖x - y‖`;
    - **(v)** There exists `Λ* ≥ 1` such that the strong `𝕜`-dual `StrongDual 𝕜 Y` is `Λ*`-Lipschitz-transitive over `𝕜`.

11. **`Problem15.p15_theorem3` (Theorem 3 — Isometric Rigidity of Infinite-Dimensional `Λ`-LT Banach Spaces).** Let `𝕜 ∈ {ℝ, ℂ}` and let `X` be an infinite-dimensional `𝕜`-Banach space (`¬ Module.Finite 𝕜 X`, with its compatible real scalar structure). If `X` is `Λ`-Lipschitz-transitive over `𝕜` for some `Λ > 0`, then `X` is isometric to a `𝕜`-Hilbert space (`IsIsometricToHilbert 𝕜 X`).

12. **`Problem15.p15_main_theorem` (Main Theorem — Complete Solution of Problem 1.5 over `ℝ` and `ℂ`).** Let `𝕜 ∈ {ℝ, ℂ}` and let `Y` be a `𝕜`-Banach space (finite- or infinite-dimensional, with its compatible real scalar structure) that is microtransitive over `𝕜`. Then `Y` is isometric to a `𝕜`-Hilbert space (`IsIsometricToHilbert 𝕜 Y`).

13. **`Problem15.p15_solves_problem_1_5` (Direct Solution of `Problem_1_5`).** `Problem_1_5` holds unconditionally: every real microtransitive Banach space admits an inner product inducing its norm (`InnerProductSpaceable`).

---

## Scope Notes

- No separability is assumed in any of the 13 theorems.
- Theorems 1–8 (`spec_*`) and `p15_theorem1`, `p15_solves_problem_1_5` are over `ℝ`; `p15_theorem2`, `p15_theorem3`, and `p15_main_theorem` hold uniformly over both `ℝ` and `ℂ` (`[RCLike 𝕜]`).
- `IsIsomorphicToHilbert` means linearly homeomorphic (not necessarily isometric); `IsIsometricToHilbert` means linearly isometric (`E ≃ₗᵢ[𝕜] H`).
- All 17 supporting classical theorems (`C1a`–`C14`) are proved internally in pure-kernel Lean 4; none of the 10 unconditional theorems carries any external hypothesis.
