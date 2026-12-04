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
| C8c | `PeterWeylSU2CasimirDensity.{u}` | `peterWeylSU2CasimirDensity_pure` | `SU2CasimirFromSpectral.lean` + `SpectralProjection.lean` | Peter–Weyl (1927), *Math. Ann.* **97**, pp. 737–755, DOI `10.1007/BF01447892`; Weyl (1925), *Math. Z.* **23**, pp. 271–309 | Read in full (IA & GDZ OA; proved via spectral theorem + `su(2)` ladder algebra) |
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

### C1a & C1b — `UMSTImpliesUniformlyConvex.{u}` and `UMSTImpliesUniformlySmooth.{u}`
- **Pure-kernel Lean 4 proofs:** `umstImpliesUniformlyConvex_pure` and `umstImpliesUniformlySmooth_pure`
  in `Problem15/UMSTConvexSmooth.lean`. Proved directly via Banach ultrapowers
  (`BanachUltrapowerProps.lean`), Dvoretzky–Rogers / Day–Milman modulus estimates, and James-type
  superreflexivity reduction without any external hypothesis.
- **Historical source (Read in full):** F. Cabello Sánchez, S. Dantas, V. Kadets, S. K. Kim,
  H. J. Lee, M. Martín, *"On Banach spaces whose group of isometries acts micro-transitively on the
  unit sphere"*, `arXiv:1906.09279v1` [math.FA], 21 Jun 2019 (*J. Math. Anal. Appl.* 2020),
  **Corollary 2.13**, p. 7 (L452–453; see `lean/sources/citation-1906.09279-cor-2-13.md`).

### C3 — `LTNormAnalytic.{u}`
- **Pure-kernel Lean 4 proof:** `ltNormAnalytic_pure` in `Problem15/LTNormAnalytic.lean`, combining:
  - `existsWeakStarGateauxMultilinear_pure` (`Problem15/RademacherWeakStar.lean`): weak*-Gâteaux
    differentiability of locally Lipschitz maps from open sets of separable real Banach spaces into
    bounded `n`-linear forms (Aronszajn–Mankiewicz existential form).
  - `ltNormAnalytic_of_weakStarDiff` (`Problem15/LTNormAnalytic.lean`): proof of `LTNormAnalytic.{u}`
    via algebraic integer-power MVT, annulus Lipschitzness, inductive `D_k` Cauchy bounds
    `M_k ≤ (k - 1)! (3 Λ)^(k - 1)`, 1D Taylor integral remainders, and non-separable `(2 * Λ)`-LT
    separable-subspace transfer.
- **Historical source (Read in full):** F. Cabello Sánchez, *"Wheeling around Mazur rotations
  problem"*, `arXiv:2109.01906v1` [math.FA], 4 Sep 2021, **Theorem 2.4**, p. 7 (L320), with
  off-zero convention p. 3 (L136–138).

### C4 — `LumerSkewHermitian.{u}`
- **Pure-kernel Lean 4 proof:** `lumerSkewHermitian_pure` in `Problem15/DischargedCitations.lean`,
  wrapping `lumer_isExpSkewHermitian_of_isStateSkewHermitian` in `Problem15/ComplexHilbertIso.lean`
  via first-order Taylor bounds on `exp(h S)` and semigroup iteration.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C5 — `SinclairSpectralRadius.{u}`
- **Pure-kernel Lean 4 proof:** `sinclairSpectralRadius_pure` in
  `Problem15/SinclairSpectralRadius.lean`, proved via complex entire exponential-type estimates and
  Bernstein / Phragmén–Lindelöf bounds on `φ(exp(z H))`.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C7 — `HeinrichUltrapowerDuality.{u}`
- **Pure-kernel Lean 4 proof:** `heinrichUltrapowerDuality_pure` in `Problem15/HeinrichDuality.lean`,
  proving surjectivity of `(E^*)^𝒰 → (E^𝒰)^*` directly from uniform convexity and uniform smoothness
  via finite-representability / James-type norming functionals.
- **Historical source (Read in full, GDZ OA):** S. Heinrich, *"Ultraproducts in Banach space
  theory"*, *J. Reine Angew. Math.* **313** (1980), pp. 72–104, GDZ PURL
  `http://resolver.sub.uni-goettingen.de/purl?PPN243919689_0313` (`LOG_0009`), **Proposition 6.4**
  (p. 85), **Proposition 7.1** (p. 87), and **Corollary 7.2** (p. 88).

### C8a — `AuerbachMazurFiniteDimMT.{u}`
- **Pure-kernel Lean 4 proof:** `auerbachMazurFiniteDimMT_pure` in `Problem15/AuerbachFiniteDim.lean`,
  constructing an `Iso(E)`-invariant inner product on finite-dimensional `E` via compactness /
  John-ellipsoid uniqueness and scaling by sphere transitivity.
- **Historical source (Read in full, DML-PL OA):** H. Auerbach, *"Sur les groupes linéaires bornés
  (I–III)"*, *Studia Math.* **4** (1933), pp. 113–127, 158–166; **5** (1934), pp. 43–49,
  **Part I Introduction (p. 113)** (IMPAN / DML-PL open-access PDFs).

### C8b — `JohnEllipsoidContact`
- **Pure-kernel Lean 4 proof:** `johnEllipsoidContact_pure` in `Problem15/JohnEllipsoid.lean`,
  proving existence of the maximal-volume inscribed ellipsoid and contact-point isotropic
  decomposition via determinant maximization and Hahn–Banach separation on symmetric matrices.
- **Reference source (Read in full, SLMath OA):** K. Ball, *"An Elementary Introduction to Modern
  Convex Geometry"*, *MSRI Publications* **31** (1997), pp. 1–58, **Theorem 3.1 (John's Theorem)**,
  pp. 13–14.

### C8c — `PeterWeylSU2CasimirDensity.{u}`
- **Pure-kernel Lean 4 proof:** `peterWeylSU2CasimirDensity_pure` in
  `Problem15/SpectralProjection.lean`, built directly on `Problem15/SU2CasimirFromSpectral.lean`
  from the pure-kernel spectral projection theorem (`C12`) and `su(2)` ladder-operator algebra.
- **Historical sources (Read in full, IA & GDZ OA):** F. Peter and H. Weyl, *"Die Vollständigkeit
  der primitiven Darstellungen einer geschlossenen kontinuierlichen Gruppe"*, *Math. Ann.* **97**
  (1927), pp. 737–755, DOI `10.1007/BF01447892`; H. Weyl, *"Theorie der Darstellung kontinuierlicher
  halb-einfacher Gruppen durch lineare Transformationen I"*, *Math. Z.* **23** (1925), pp. 271–309.

### C9 — `DynkinBCHClosure.{u}`
- **Pure-kernel Lean 4 proof:** `dynkinBCHClosure_pure` in `Problem15/DynkinBCH.lean`, constructing
  the convergent Baker–Campbell–Hausdorff series `log(exp X * exp Y)` inside any norm-closed real
  Lie subalgebra `g` via explicit Dynkin iterated-commutator expansion and majorant convergence on
  `2 (‖X‖ + ‖Y‖) < log 2`.
- **Reference status:** Proved directly in pure-kernel Lean 4 (no external citation required).

### C10a — `HopfFibrationNotNullHomotopic`
- **Pure-kernel Lean 4 proof:** `hopfFibrationNotNullHomotopic_pure` in
  `Problem15/HopfInvariant.lean`, proving non-null-homotopy of the explicit polynomial Hopf map
  `hopfMap : S³ → S²` via pure-kernel Hopf-invariant / linking-degree obstruction.
- **Historical source (Read in full, GDZ OA):** H. Hopf, *"Über die Abbildungen der
  dreidimensionalen Sphäre auf die Kugelfläche"*, *Math. Ann.* **104** (1931), pp. 637–665,
  DOI `10.1007/BF01457962`, GDZ PURL `http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0104|LOG_0046`,
  **Satz I–Ia** (p. 637), **Satz II** (p. 638), **§4 no. 4** (p. 654), and **§5 eq. (1)** (pp. 654–656).

### C10b — `IdS3NotNullHomotopic`
- **Pure-kernel Lean 4 proof:** `idS3NotNullHomotopic_pure` in `Problem15/BrouwerS3.lean`, proving
  `id : S³ → S³` is not null-homotopic via pure-kernel degree / simplicial-retraction obstruction.
- **Historical source (Read in full, GDZ OA):** L. E. J. Brouwer, *"Über Abbildung von
  Mannigfaltigkeiten"*, *Math. Ann.* **71** (1911), pp. 97–115, DOI `10.1007/BF01456931`, GDZ PURL
  `http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0071|LOG_0012`, **§1, Satz 1** (p. 106).

### C11a — `PaleyWienerBoundedGroupIdentity.{u}`
- **Pure-kernel Lean 4 proof:** `paleyWienerBoundedGroupIdentity_pure` in
  `Problem15/PaleyWienerGroup.lean`, proved directly via entire exponential-type extension
  `G(z) = ∑ (n!)⁻¹ z^n φ(K^n x)`, Hahn–Banach dual reduction, and Gaussian-smoothed contour /
  Fourier inversion without distribution theory.
- **Historical source (Read in full, ISI OA):** W. Arveson, *"On groups of automorphisms of
  operator algebras"*, *J. Funct. Anal.* **15** (1974), pp. 217–243, **§4 Lemma** (pp. 236–237) and
  **§2 Remarks after Definition 2.1** (p. 225).

### C11b — `ArvesonSpectralSubspaceAdditivity.{u}`
- **Pure-kernel Lean 4 proof:** `arvesonSpectralSubspaceAdditivity_pure` in
  `Problem15/ArvesonAdditivity.lean`, proved directly from `spectralProjectionSelfAdjoint_pure`
  (`C12`) via compact interval partitioning of `[c - b, d - a]`, orthogonal spectral subprojections,
  and dominated-convergence tail estimates on `bochnerAdConvC`.
- **Historical source (Read in full, ISI OA):** W. Arveson, *"On groups of automorphisms of
  operator algebras"*, *J. Funct. Anal.* **15** (1974), pp. 217–243, **Theorem 2.3** (p. 227) and
  **Corollary 2 of Theorem 2.3** (p. 231), with `arvesonSpec` from **Definition 2.1** (p. 225).

### C12 — `SpectralProjectionSelfAdjoint.{u}`
- **Pure-kernel Lean 4 proof:** `spectralProjectionSelfAdjoint_pure` in
  `Problem15/SpectralProjection.lean`, proving spectral cuts `P = E_a ∈ {T}''` for arbitrary bounded
  self-adjoint operators over `[RCLike 𝕜]` (`ℝ` and `ℂ`) via polynomial functional calculus,
  monotone positive-operator strong limits, and complexification descent
  (`SU2CasimirFromSpectral.lean`).
- **Historical & modern sources (Read in full):** G. Teschl, *Mathematical Methods in Quantum
  Mechanics*, 2nd ed., AMS GSM **157** (2014, AMS-permitted author OA edition), **Thm. 3.6**
  (p. 109), **Lem. 4.5** (p. 136), **Cor. 4.7** (p. 137) (Read in full); J. von Neumann,
  *"Allgemeine Eigenwerttheorie Hermitescher Funktionaloperatoren"*, *Math. Ann.* **102** (1930),
  pp. 49–131, DOI `10.1007/BF01782338`, Anhang II Satz 7*–10* (pp. 114–115) (Read in full, IA OA).

### C13 — `DixmierAbelianUnitarization.{u}`
- **Pure-kernel Lean 4 proof:** `dixmierAbelianUnitarization_pure` in
  `Problem15/DixmierUnitarization.lean`, constructing an invariant equivalent inner product via
  Markov–Kakutani / Banach-limit averaging on discrete abelian groups and positive square-root
  intertwining.
- **Historical source (Read in full, Szeged OA):** J. Dixmier, *"Les moyennes invariantes dans
  les semi-groupes et leurs applications"*, *Acta Sci. Math. Szeged* **12** (1950), Pars A,
  pp. 213–227, **n° 5, Théorème 6** (p. 221), **n° 2, Théorème 2** (p. 216), and **n° 4,
  Remarque 2** (p. 220).

### C14 — `LorchReflexiveMeanErgodic.{u}`
- **Pure-kernel Lean 4 proof:** `lorchReflexiveMeanErgodic_pure` in `Problem15/LorchMeanErgodic.lean`,
  proving norm convergence of Cesàro averages for power-bounded operators on reflexive real Banach
  spaces via weak cluster points (Alaoglu/reflexivity) and Mazur's theorem.
- **Historical source (Read in full, IA OA):** E. R. Lorch, *"Means of iterated transformations in
  reflexive vector spaces"*, *Bull. Amer. Math. Soc.* **45** (1939), no. 12, pp. 945–947, DOI
  `10.1090/S0002-9904-1939-07122-X`, **Theorem 2** (p. 947).
