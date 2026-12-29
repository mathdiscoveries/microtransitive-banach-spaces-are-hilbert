# Problem 1.5 Discharged Literature Theorems Ledger (Zero External Citations)

In this formalization of Cabello Sánchez–Ferenczi–Randrianantoanina Problem 1.5
(`arXiv:2012.08344v2`, §1.6) and Cabello Sánchez Question 4 (`arXiv:2109.01906`, §4, p. 23), **all 17 of 17**
classical literature theorems (`C1a`–`C14`) are **proved in pure-kernel Lean 4** (zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Accordingly:
- **Zero external citation hypotheses (`0 / 17`)** appear on any of the five Problem 1.5 headline
  theorems (`p15_theorem1`, `p15_theorem2`, `p15_theorem3`, `p15_main_theorem`,
  `p15_solves_problem_1_5`) or on the three unconditional baseline companions
  (`spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`).
- The baseline theorems `spec_theoremA`, `spec_corollaryB`, and `spec_corollaryC` retain their
  original `UMSTImpliesUniformlyConvex.{u}` signature byte-identically for backwards compatibility.
- **Bibliographic read status:** Every external reference listed in this ledger has been read in
  full locally with exact section, theorem, and page citations. Classical theorems whose paywalled
  or `robots.txt`-restricted historical originals were unavailable locally omit those unread
  bibliographic entries and are proved directly in pure-kernel Lean 4 with zero external hypotheses.

---

## Discharged Literature Theorems (`17 / 17` Pure-Kernel Lean 4)

| ID | Classical Theorem Interface | Pure-Kernel Proof Theorem | Lean 4 Module (`Problem15/`) | Historical / Reference Source | Bib Read Status |
|---|---|---|---|---|---|
| C1a | `UMSTImpliesUniformlyConvex.{u}` | `umstImpliesUniformlyConvex_pure` | `UMSTConvexSmooth.lean` | Cabello Sánchez et al. (2019/2020), `arXiv:1906.09279v1`, Cor. 2.13 (p. 7, UC half) | Read in full (arXiv) |
| C1b | `UMSTImpliesUniformlySmooth.{u}` | `umstImpliesUniformlySmooth_pure` | `UMSTConvexSmooth.lean` | Cabello Sánchez et al. (2019/2020), `arXiv:1906.09279v1`, Cor. 2.13 (p. 7, US half) | Read in full (arXiv) |
| C3 | `LTNormAnalytic.{u}` | `ltNormAnalytic_pure` (`existsWeakStarGateauxMultilinear_pure` + `ltNormAnalytic_of_weakStarDiff`) | `RademacherWeakStar.lean` + `LTNormAnalytic.lean` | Cabello Sánchez (2021), `arXiv:2109.01906v1`, Thm. 2.4 (p. 7, off-zero analyticity) | Read in full (arXiv) |
| C4 | `LumerSkewHermitian.{u}` | `lumerSkewHermitian_pure` (via `lumer_isExpSkewHermitian_of_isStateSkewHermitian`) | `ComplexHilbertIso.lean` + `DischargedCitations.lean` | Proved directly in pure-kernel Lean 4 (no external citation required) | Proved in kernel |
| C5 | `SinclairSpectralRadius.{u}` | `sinclairSpectralRadius_pure` | `SinclairSpectralRadius.lean` | Proved directly in pure-kernel Lean 4 (no external citation required) | Proved in kernel |
| C7 | `HeinrichUltrapowerDuality.{u}` | `heinrichUltrapowerDuality_pure` | `HeinrichDuality.lean` | Heinrich (1980), *J. Reine Angew. Math.* **313**, pp. 72–104, Prop. 6.4 (p. 85), Prop. 7.1 (p. 87), Cor. 7.2 (p. 88) | Read in full (GDZ OA) |
| C8a | `AuerbachMazurFiniteDimMT.{u}` | `auerbachMazurFiniteDimMT_pure` | `AuerbachFiniteDim.lean` | Auerbach (1933–34), *Studia Math.* **4** (pp. 113, 158–166) & **5** (pp. 43–49), Part I Intro p. 113 | Read in full (DML-PL OA) |
| C8b | `JohnEllipsoidContact` | `johnEllipsoidContact_pure` | `JohnEllipsoid.lean` | Ball (1997), *MSRI Publ.* **31**, Thm. 3.1 (pp. 13–14) | Read in full (SLMath OA) |
| C8c | `PeterWeylSU2CasimirDensity.{u}` | `peterWeylSU2CasimirDensity_pure` | `SU2CasimirFromSpectral.lean` + `SpectralProjection.lean` | Peter–Weyl (1927), *Math. Ann.* **97**, pp. 737–755, DOI `10.1007/BF01447892`; Weyl (1925), *Math. Z.* **23**, pp. 271–309 | Read in full (IA & GDZ OA; proved via spectral projection `C12` + `su(2)` ladder algebra) |
| C9 | `DynkinBCHClosure.{u}` | `dynkinBCHClosure_pure` | `DynkinBCH.lean` | Proved directly in pure-kernel Lean 4 (no external citation required) | Proved in kernel |
| C10a | `HopfFibrationNotNullHomotopic` | `hopfFibrationNotNullHomotopic_pure` | `HopfInvariant.lean` | Hopf (1931), *Math. Ann.* **104**, pp. 637–665, DOI `10.1007/BF01457962`, Satz I–Ia (p. 637), Satz II (p. 638), §5 eq. (1) (p. 654) | Read in full (GDZ OA) |
| C10b | `IdS3NotNullHomotopic` | `idS3NotNullHomotopic_pure` | `BrouwerS3.lean` | Brouwer (1911), *Math. Ann.* **71**, pp. 97–115, DOI `10.1007/BF01456931`, §1 Satz 1 (p. 106) | Read in full (GDZ OA) |
| C11a | `PaleyWienerBoundedGroupIdentity.{u}` | `paleyWienerBoundedGroupIdentity_pure` | `PaleyWienerGroup.lean` | Arveson (1974), *J. Funct. Anal.* **15**, pp. 217–243, §4 Lemma (pp. 236–237) & §2 Remarks after Def. 2.1 (p. 225) | Read in full (ISI OA) |
| C11b | `ArvesonSpectralSubspaceAdditivity.{u}` | `arvesonSpectralSubspaceAdditivity_pure` | `ArvesonAdditivity.lean` | Arveson (1974), *J. Funct. Anal.* **15**, pp. 217–243, Thm. 2.3 (p. 227) & Cor. 2 (p. 231) | Read in full (ISI OA) |
| C12 | `SpectralProjectionSelfAdjoint.{u}` | `spectralProjectionSelfAdjoint_pure` | `SpectralProjection.lean` | Teschl (2014), AMS GSM **157**, Thm. 3.6 (p. 109), Lem. 4.5 & Cor. 4.7 (pp. 136–137); von Neumann (1930), *Math. Ann.* **102**, pp. 49–131, DOI `10.1007/BF01782338` | Read in full (Teschl 2014 OA & von Neumann 1930 IA) |
| C13 | `DixmierAbelianUnitarization.{u}` | `dixmierAbelianUnitarization_pure` | `DixmierUnitarization.lean` | Dixmier (1950), *Acta Sci. Math. Szeged* **12** (Pars A), pp. 213–227, n° 5 Théorème 6 (p. 221) & n° 4 Remarque 2 (p. 220) | Read in full (Szeged OA) |
| C14 | `LorchReflexiveMeanErgodic.{u}` | `lorchReflexiveMeanErgodic_pure` | `LorchMeanErgodic.lean` | Lorch (1939), *Bull. AMS* **45**(12), pp. 945–947, DOI `10.1090/S0002-9904-1939-07122-X`, Theorem 2 (p. 947) | Read in full (IA OA) |

---

## External Citation Hypothesis Count per Exported Theorem

| Theorem | External Citation Binders | Notes |
|---|---|---|
| `spec_x1`, `spec_lemmaD` | **0** | Baseline lemmas unchanged |
| `spec_theoremA`, `spec_corollaryB`, `spec_corollaryC` | 1 (`C1a`) | Retained byte-identical for backwards compatibility |
| `spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional` | **0** | Discharges `C1a` via `umstImpliesUniformlyConvex_pure` |
| `p15_theorem1` | **0** | All 4 supporting classical theorems (`C4, C7, C9, C11a`) proved in kernel |
| `p15_theorem2` | **0** | All 9 supporting classical theorems (`C1a, C1b, C3, C4, C5, C7, C8a, C9, C11a`) proved in kernel |
| `p15_theorem3` | **0** | All 14 supporting classical theorems (`C1a, C3, C4, C5, C8a–C8c, C9, C10a–C10b, C11b, C12–C14`) proved in kernel |
| `p15_main_theorem` | **0** | All 17 supporting classical theorems proved in kernel |
| `p15_solves_problem_1_5` | **0** | Unconditional proof of `Problem_1_5.{u}` |

**Additional internal proofs (no external theorem needed):**
- **Kwapień (1972) type-2/cotype-2 theorem** is bypassed via `CorollaryC.lean` and `HilbertIso.lean`,
  extended to `[RCLike 𝕜]` in `Problem15/ComplexHilbertIso.lean`.
- **Iterated-derivative `M_k` bound** (`arXiv:2109.01906` Lem. 2.6, p. 12) is proved internally inside
  `Problem15/LTNormAnalytic.lean` as part of the pure-kernel proof of `C3`.

---

## Per-Theorem Pure-Kernel Proof and Bibliographic Notes

*Note on proof architectures:* For several classical theorems below, the pure-kernel Lean 4 proof
uses a self-contained elementary or analytic method suited to formalization rather than the
original historical proof strategy. Each entry distinguishes the formalized Lean 4 proof
architecture from the historical/reference literature source.

### C1a & C1b — `UMSTImpliesUniformlyConvex.{u}` and `UMSTImpliesUniformlySmooth.{u}`
- **Pure-kernel Lean 4 proofs:** `umstImpliesUniformlySmooth_pure` (`C1b`) and
  `umstImpliesUniformlyConvex_pure` (`C1a`) in `Problem15/UMSTConvexSmooth.lean`:
  - First proves the Bishop–Phelps–Bollobás theorem for functionals (`bpb_functional`) via Ekeland
    iteration on the closed unit ball and open-cone geometric Hahn–Banach separation
    (`geometric_hahn_banach_open`).
  - **`C1b` (`umstImpliesUniformlySmooth_pure`):** uses uniform micro-semitransitivity to upgrade
    Bishop–Phelps–Bollobás to pointwise norm-attaining approximation (`arXiv:1906.09279v1`
    Prop. 2.12), yielding uniform smoothness (`arXiv:1906.09279v1` Prop. 2.11(a)).
  - **`C1a` (`umstImpliesUniformlyConvex_pure`):** lifts UMST to the Banach ultrapower `Z = Y^𝒰`
    (`BanachUltrapowerProps.lean`), applies `C1b` so `Z` is uniformly smooth and `Z*` is uniformly
    convex, deduces reflexivity of `Z*` (`MilmanPettis.inclusionInDoubleDual_surjective`) and hence
    `Z`, constructs a unit extreme point of `B_Z` via a self-contained Krein–Milman argument
    (ultrafilter weak limits and `zorn_superset`), and propagates extremality to the entire unit
    sphere of `Z` via UMST and Lipschitz step-propagation along normalized chords, establishing
    strict convexity of `Z` and thus `UniformConvexSpace Y`.
- **Historical source (Read in full):** F. Cabello Sánchez, S. Dantas, V. Kadets, S. K. Kim,
  H. J. Lee, M. Martín, *"On Banach spaces whose group of isometries acts micro-transitively on the
  unit sphere"*, `arXiv:1906.09279v1` [math.FA], 21 Jun 2019 (*J. Math. Anal. Appl.* 2020),
  **Corollary 2.13**, p. 7 (L452–453; see `lean/sources/citation-1906.09279-cor-2-13.md`).

### C3 — `LTNormAnalytic.{u}`
- **Pure-kernel Lean 4 proof:** `ltNormAnalytic_pure` in `Problem15/LTNormAnalytic.lean`, combining:
  - `existsWeakStarGateauxMultilinear_pure` (`Problem15/RademacherWeakStar.lean`): weak*-Gâteaux
    differentiability of locally Lipschitz maps from open sets of separable real Banach spaces into
    bounded `n`-linear forms (Aronszajn–Mankiewicz existential form), proved via finite-dimensional
    directional Rademacher (`LipschitzWith.ae_differentiableAt`), countable product uniform measure
    on the Hilbert cube (`Measure.infinitePi`) with Fubini splitting, and two-step uniform `ε/3`
    extension from dense `ℚ`-spans and dense tuples.
  - `ltNormAnalytic_of_weakStarDiff` (`Problem15/LTNormAnalytic.lean`): proof of `LTNormAnalytic.{u}`
    via algebraic integer-power MVT (`geom_sum₂_mul`), annulus Lipschitzness, inductive `D_k`
    Cauchy recursion `M_{k+1} ≤ 3 k Λ M_k` for `k ≥ 1` (`M_k ≤ (k - 1)! (3 Λ)^(k - 1)`), 1D iterated
    integration-by-parts Taylor remainders (`HasFPowerSeriesOnBall`), and non-separable
    `(2 * Λ)`-LT separable-subspace transfer.
- **Historical source (Read in full):** F. Cabello Sánchez, *"Wheeling around Mazur rotations
  problem"*, `arXiv:2109.01906v1` [math.FA], 4 Sep 2021, **Theorem 2.4**, p. 7 (L320), with
  off-zero convention p. 3 (L136–138).

### C4 — `LumerSkewHermitian.{u}`
- **Pure-kernel Lean 4 proof:** `lumerSkewHermitian_pure` in `Problem15/DischargedCitations.lean`,
  wrapping `lumer_isExpSkewHermitian_of_isStateSkewHermitian` in `Problem15/ComplexHilbertIso.lean`,
  proved via the resolvent contraction bound `‖(I - (t / n) S)⁻¹‖ ≤ 1` (`Units.oneSub`) and
  telescoping comparison between `(I - (t / n) S)⁻ⁿ` and `exp((t / n) S)^n = exp(t S)` as `n → ∞`.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C5 — `SinclairSpectralRadius.{u}`
- **Pure-kernel Lean 4 proof:** `sinclairSpectralRadius_pure` in
  `Problem15/SinclairSpectralRadius.lean`, proved by an elementary four-block operator-series
  argument (explicitly avoiding Weierstrass products and Phragmén–Lindelöf):
  (1) secant Cauchy–Taylor power series and Gelfand's spectral radius formula establishing
  `IsUnit (opCos A)` for `r(A) < π / 2`;
  (2) quadratic factorization of `opSin A - μ I` (`‖μ‖ ≥ 1`) reducing invertibility to Neumann
  series (`‖u₁‖ ≠ 1`) and `IsUnit (opCos A)` (`μ = ±1`), giving `r(opSin(t H)) < 1` on `[0, 1]`
  for Hermitian `H` on a nonzero complex Banach space with `r(H) < π / 2`;
  (3) recursive arcsine-derivative power series `A(x) = ∑ aₙ x^{2n}` and `F(x) = ∑ cₙ x^{2n+1}`
  with exact Cauchy convolution `∑_{j+k=n} aⱼ aₖ = 1` and `∑' n, cₙ ≤ π / 2`; and
  (4) under the same hypotheses on `H` as in (2), termwise differentiation of `f(t) = ∑ cₙ (opSin(t H))^{2n+1}` yielding `f(1) = H`, hence
  `‖H‖ ≤ π / 2` whenever `r(H) < π / 2`, and rescaling to `‖H‖ ≤ r(H)`.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C7 — `HeinrichUltrapowerDuality.{u}`
- **Pure-kernel Lean 4 proof:** `heinrichUltrapowerDuality_pure` in `Problem15/HeinrichDuality.lean`,
  proving surjectivity of `(E^*)^𝒰 → (E^𝒰)^*` via direct norm attainment and uniqueness of
  supporting functionals (without finite representability or Milman–Pettis):
  `E^𝒰` inherits completeness, uniform convexity, and uniform smoothness from `E`
  (`BanachUltrapowerProps.lean`); for normalized `Ψ' ∈ (E^𝒰)^*`, uniform convexity forces a
  norming sequence `(u_n)` to be Cauchy so completeness yields a unit vector `u ∈ E^𝒰` attaining
  `Ψ'(u) = 1`; coordinatewise Hahn–Banach supporting functionals `f_n ∈ E^*` on a unit-norm
  representative of `u` lift via `ultrapowerDualMap` to `Φ` with `‖Φ‖ ≤ 1` and `Φ(u) = 1`; and
  uniform smoothness of `E^𝒰` forces uniqueness of the supporting functional at `u`, giving
  `Ψ' = Φ`.
- **Historical source (Read in full, GDZ OA):** S. Heinrich, *"Ultraproducts in Banach space
  theory"*, *J. Reine Angew. Math.* **313** (1980), pp. 72–104, GDZ PURL
  `http://resolver.sub.uni-goettingen.de/purl?PPN243919689_0313` (`LOG_0009`), **Proposition 6.4**
  (p. 85), **Proposition 7.1** (p. 87), and **Corollary 7.2** (p. 88).

### C8a — `AuerbachMazurFiniteDimMT.{u}`
- **Pure-kernel Lean 4 proof:** `auerbachMazurFiniteDimMT_pure` in `Problem15/AuerbachFiniteDim.lean`,
  proving that the linear isometry group `S = { T : E →L[𝕜] E // ∀ x, ‖T x‖ = ‖x‖ }` is a compact
  Hausdorff topological group (closed in the unit ball of proper `E →L[𝕜] E`, with continuous
  inversion via `Continuous.homeoOfEquivCompactToT2`), equipping `S` with its normalized
  left-invariant Borel Haar probability measure (`MeasureTheory.Measure.haarMeasure`), averaging a
  finite-basis Hermitian form over `S` to obtain a strictly positive `S`-invariant Hermitian form,
  scaling at a unit vector `e₀` via sphere transitivity and homogeneity so `Re B'(x, x) = ‖x‖²`,
  and packaging the resulting complete `𝕜`-Hilbert space via `InnerProductSpace.Core` on the
  wrapper `AuerbachHilbert E` (without using John-ellipsoid uniqueness).
- **Historical source (Read in full, DML-PL OA):** H. Auerbach, *"Sur les groupes linéaires bornés
  (I–III)"*, *Studia Math.* **4** (1933), pp. 113–127, 158–166; **5** (1934), pp. 43–49,
  **Part I Introduction (p. 113)** (IMPAN / DML-PL open-access PDFs).

### C8b — `JohnEllipsoidContact`
- **Pure-kernel Lean 4 proof:** `johnEllipsoidContact_pure` in `Problem15/JohnEllipsoid.lean`,
  proving linear normalization and the isotropic contact decomposition for compact convex bodies
  symmetric about the origin with nonempty interior via determinant maximization, Carathéodory compactness of the convex hull of
  rank-one contact matrices, `geometric_hahn_banach_closed_point` separation with first-order
  determinant perturbation, and `± vᵢ` symmetrization.
- **Reference source (Read in full, SLMath OA):** K. Ball, *"An Elementary Introduction to Modern
  Convex Geometry"*, *MSRI Publications* **31** (1997), pp. 1–58, **Theorem 3.1 (John's Theorem)**,
  pp. 13–14.

### C8c — `PeterWeylSU2CasimirDensity.{u}`
- **Pure-kernel Lean 4 proof:** `peterWeylSU2CasimirDensity_pure` in
  `Problem15/SpectralProjection.lean`, built directly on `Problem15/SU2CasimirFromSpectral.lean`
  from the pure-kernel spectral projection theorem (`C12`) and elementary `su(2)` ladder-operator
  algebra (without Haar measure, Lie integration, or the classical Peter–Weyl theorem).
- **Historical sources (Read in full, IA & GDZ OA):** F. Peter and H. Weyl, *"Die Vollständigkeit
  der primitiven Darstellungen einer geschlossenen kontinuierlichen Gruppe"*, *Math. Ann.* **97**
  (1927), pp. 737–755, DOI `10.1007/BF01447892`; H. Weyl, *"Theorie der Darstellung kontinuierlicher
  halb-einfacher Gruppen durch lineare Transformationen I"*, *Math. Z.* **23** (1925), pp. 271–309.

### C9 — `DynkinBCHClosure.{u}`
- **Pure-kernel Lean 4 proof:** `dynkinBCHClosure_pure` in `Problem15/DynkinBCH.lean`, constructing
  the convergent Baker–Campbell–Hausdorff series `C = ∑' n, C_seq n` inside any norm-closed real
  Lie subalgebra `g` via formal operator-valued power series (`seqExpS`, `seqLogS`) and formal
  adjoint-conjugation and Duhamel identities proved via finite-polynomial `s`-derivatives; strong
  induction on degree isolates `(n + 1) • C_seq (n + 1)` in terms of `ad`-iterates of lower-degree
  coefficients and `ad_Y^n X ∈ g`, and Cauchy-product majorant convergence on
  `2 (‖X‖ + ‖Y‖) < log 2` proves `C ∈ g` and `exp C = exp X * exp Y`.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C10a — `HopfFibrationNotNullHomotopic`
- **Pure-kernel Lean 4 proof:** `hopfFibrationNotNullHomotopic_pure` in
  `Problem15/HopfInvariant.lean`, proving non-null-homotopy of the explicit polynomial Hopf map
  `hopfMap : S³ → S²` via an analytic Whitehead-integral flux obstruction on the 4-cube
  `[-1, 1]⁴`: smoothing a hypothetical null-homotopy to `f : ℝ⁴ → S²` agreeing with `hopfHomog` on
  `‖x‖ ≥ 7/8`, constructing the closed pullback 2-form `ω`, Poincaré primitive `α`, and
  divergence-free Whitehead vector field `V` (`cubeFlux V = 0` by iterated 1D FTC and Fubini), and
  comparing `V` on `‖x‖ > 7/8` against the explicit contact-form field `V₀ k x = 8 x_k / ‖x‖⁴` via
  a skew-symmetric 2-tensor (`cubeFlux (V - V₀) = 0`), contradicting `cubeFlux V₀ ≥ 32 > 0`.
- **Historical source (Read in full, GDZ OA):** H. Hopf, *"Über die Abbildungen der
  dreidimensionalen Sphäre auf die Kugelfläche"*, *Math. Ann.* **104** (1931), pp. 637–665,
  DOI `10.1007/BF01457962`, GDZ PURL `http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0104|LOG_0046`,
  **Satz I–Ia** (p. 637), **Satz II** (p. 638), **§4 no. 4** (p. 654), and **§5 eq. (1)**
  (pp. 654–656) (historically via linking numbers; formalized above via the analytic Whitehead
  integral).

### C10b — `IdS3NotNullHomotopic`
- **Pure-kernel Lean 4 proof:** `idS3NotNullHomotopic_pure` in `Problem15/BrouwerS3.lean`, proving
  `id : S³ → S³` is not null-homotopic via an analytic retraction / Jacobian-integral /
  polynomial-continuation argument on `ℝ⁴` (following Milnor's 1978 analytic proof, without
  simplicial approximations or topological degree): smoothing a hypothetical null-homotopy to a
  `C^∞` map `f : ℝ⁴ → S³` agreeing with `x / ‖x‖` for `‖x‖ ≥ 7/8`, showing
  `F_t x = (1 - t) • x + t • f x` maps `ball 0 1` bijectively onto `ball 0 1` for small `t > 0`
  via contraction fixed points (`ContractingWith.exists_fixedPoint`), applying the Jacobian
  change-of-variables formula (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`) so
  `V(t) = ∫_{ball 0 1} det(D F_t(x)) = volume.real (ball 0 1) > 0` for small `t > 0`, expanding
  `det(D F_t(x))` to prove `V(t)` is a polynomial in `t` (hence constant, giving `V(1) > 0`), and
  contradicting `‖f x‖² = 1 ⇒ det(D f(x)) = 0 ⇒ V(1) = 0`.
- **Historical source (Read in full, GDZ OA):** L. E. J. Brouwer, *"Über Abbildung von
  Mannigfaltigkeiten"*, *Math. Ann.* **71** (1911), pp. 97–115, DOI `10.1007/BF01456931`, GDZ PURL
  `http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0071|LOG_0012`, **§1, Satz 1** (p. 106)
  (historically via mapping degree; formalized above via the analytic Jacobian-integral method).

### C11a — `PaleyWienerBoundedGroupIdentity.{u}`
- **Pure-kernel Lean 4 proof:** `paleyWienerBoundedGroupIdentity_pure` in
  `Problem15/PaleyWienerGroup.lean`, proved directly via Hahn–Banach dual reduction
  (`exists_dual_vector`), the entire exponential-type extension
  `G(z) = ∑' n, ((n!)⁻¹ z^n) φ(K^n x)`, Gaussian-decay rectangular contour shifts
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), Gaussian-mollified Parseval
  identities via Fubini (`MeasureTheory.integral_integral_swap`), and dominated convergence as
  `ε → 0⁺` without distribution theory or library Fourier-inversion imports.
- **Historical source (Read in full, ISI OA):** W. Arveson, *"On groups of automorphisms of
  operator algebras"*, *J. Funct. Anal.* **15** (1974), pp. 217–243, **§4 Lemma** (pp. 236–237) and
  **§2 Remarks after Definition 2.1** (p. 225).

### C11b — `ArvesonSpectralSubspaceAdditivity.{u}`
- **Pure-kernel Lean 4 proof:** `arvesonSpectralSubspaceAdditivity_pure` in
  `Problem15/ArvesonAdditivity.lean`, proved directly from `spectralProjectionSelfAdjoint_pure`
  (`C12`) via compact interval covering of `[c - b, d - a]`, orthogonal spectral subprojections
  with Rayleigh norm bounds, and dominated-convergence `L¹` tail estimates on `bochnerAdConvC`.
- **Historical source (Read in full, ISI OA):** W. Arveson, *"On groups of automorphisms of
  operator algebras"*, *J. Funct. Anal.* **15** (1974), pp. 217–243, **Theorem 2.3** (p. 227) and
  **Corollary 2 of Theorem 2.3** (p. 231), with `arvesonSpec` from **Definition 2.1** (p. 225).

### C12 — `SpectralProjectionSelfAdjoint.{u}`
- **Pure-kernel Lean 4 proof:** `spectralProjectionSelfAdjoint_pure` in
  `Problem15/SpectralProjection.lean`, proving spectral cuts `P = E_a ∈ {T}''` directly over any
  `[RCLike 𝕜]` (`ℝ` or `ℂ`) using zero continuous functional calculus, zero measure theory, and
  zero complexification descent: writing `A := T - (a : 𝕜) • 1` and `B := 1 - M⁻² • (A * A)`
  (`‖B‖ ≤ 1`), evaluating the absolutely convergent fourth-root binomial series
  `Q(t) = ∑' n, q_n t^n` of `(1 - t)^{1/4}` (with exact quadruple Cauchy convolution) to construct
  self-adjoint `R = (√M : 𝕜) • ∑' n, (q_n : 𝕜) • B^n`, `absA = R * R` (`absA² = A²`),
  `A_pos = (1/2)(absA + A)`, and `A_neg = (1/2)(absA - A)` (`A_pos * A_neg = 0`) in `{T}''`, and
  taking the orthogonal projection `P := (LinearMap.ker A_pos).starProjection`, which satisfies
  `P² = P = P†`, `P ∈ {T}''`, `Re ⟪A u, u⟫ = -‖R u‖² ≤ 0` on `ran P`, and
  `Re ⟪A u, u⟫ = ‖R u‖² ≥ 0` on `ker P = (ker A_pos)ᗮ`. (Auxiliary complexification helpers also
  appear in `SU2CasimirFromSpectral.lean`, but `spectralProjectionSelfAdjoint_pure` operates
  directly over `[RCLike 𝕜]`.)
- **Historical & modern sources (Read in full):** G. Teschl, *Mathematical Methods in Quantum
  Mechanics*, 2nd ed., AMS GSM **157** (2014, AMS-permitted author OA edition), **Thm. 3.6**
  (p. 109), **Lem. 4.5** (p. 136), **Cor. 4.7** (p. 137) (Read in full); J. von Neumann,
  *"Allgemeine Eigenwerttheorie Hermitescher Funktionaloperatoren"*, *Math. Ann.* **102** (1930),
  pp. 49–131, DOI `10.1007/BF01782338`, Anhang II Satz 7*–10* (pp. 114–115) (Read in full, IA OA).

### C13 — `DixmierAbelianUnitarization.{u}`
- **Pure-kernel Lean 4 proof:** `dixmierAbelianUnitarization_pure` in
  `Problem15/DixmierUnitarization.lean` (without Markov–Kakutani or the spectral theorem):
  (1) constructs a left-invariant mean on any discrete abelian group `G` via weak-dual compactness
  (`WeakDual.isCompact_closedBall`, Banach–Alaoglu) applied to the directed Følner-average net
  `M_{S,N}(f) = ((N + 1)^|S|)⁻¹ ∑_{c : S → Fin (N + 1)} f(∏_{s ∈ S} s^{c(s)})` whose shifts
  telescope by `≤ (2 / (N + 1)) ‖f‖`;
  (2) averages `g ↦ ⟪π g u, π g v⟫_ℝ` against the invariant mean to obtain an equivalent
  `G`-invariant inner product represented via Riesz (`InnerProductSpace.toDual ℝ H`) by a bounded
  symmetric positive operator `A` (`C⁻² ‖u‖² ≤ ⟪A u, u⟫ ≤ C² ‖u‖²`); and
  (3) constructs the invertible positive square root `e = A^{1/2}` by writing `A = C² (1 - T)`
  with `‖T‖ ≤ 1 - C⁻⁴ < 1` and evaluating the absolutely convergent binomial power series for
  `(1 - T)^{±1/2}` (`sqrtCoeff`, `invSqrtCoeff`).
- **Historical source (Read in full, Szeged OA):** J. Dixmier, *"Les moyennes invariantes dans
  les semi-groupes et leurs applications"*, *Acta Sci. Math. Szeged* **12** (1950), Pars A,
  pp. 213–227, **n° 5, Théorème 6** (p. 221), **n° 2, Théorème 2** (p. 216), and **n° 4,
  Remarque 2** (p. 220).

### C14 — `LorchReflexiveMeanErgodic.{u}`
- **Pure-kernel Lean 4 proof:** `lorchReflexiveMeanErgodic_pure` in `Problem15/LorchMeanErgodic.lean`,
  proving norm convergence of Cesàro averages `A n = ((n + 1)⁻¹) ∑_{k=0}^n T^k` for power-bounded
  operators on reflexive real Banach spaces via a reflexive ultrafilter weak limit
  (`WOTCompact.exists_tendsto_ultrafilter_apply` along `Filter.hyperfilter ℕ`) yielding a fixed
  point `y = P x` (`T y = y` by `SeparatingDual.eq_iff_forall_dual_eq`), geometric Hahn–Banach
  separation (`geometric_hahn_banach_closed_point`) showing `x - y ∈ closure (range (1 - T))`, and
  uniform operator-norm boundedness `‖A n‖ ≤ M` with `A n (1 - T) → 0` giving
  `A n x - y = A n (x - y) → 0` in norm.
- **Historical source (Read in full, IA OA):** E. R. Lorch, *"Means of iterated transformations in
  reflexive vector spaces"*, *Bull. Amer. Math. Soc.* **45** (1939), no. 12, pp. 945–947, DOI
  `10.1090/S0002-9904-1939-07122-X`, **Theorem 2** (p. 947).
