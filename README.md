# Microtransitive Banach spaces are Hilbert spaces

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/microtransitive-banach-spaces-are-hilbert
- **Repository:** https://github.com/mathdiscoveries/microtransitive-banach-spaces-are-hilbert
- **License:** Apache-2.0

## Build and Check

```bash
lake build
lake build MicrotransitiveBanachSpacesAreHilbert.Sanity MicrotransitiveBanachSpacesAreHilbert.Problem15.SanityP15
lake build MicrotransitiveBanachSpacesAreHilbert.Verify MicrotransitiveBanachSpacesAreHilbert.Problem15.Verify
```

Compare `Solution` against `Challenge` using the 13 theorem names in `comparator.json` (permitted axioms: `["propext", "Quot.sound", "Classical.choice"]`).

## Prior Work and Antecedents

- **F. Cabello Sánchez**, *"Wheeling around Mazur rotations problem"* ([arXiv:2109.01906](https://arxiv.org/abs/2109.01906), [doi:10.1090/tran/8829](https://doi.org/10.1090/tran/8829)) — Background source posing Question 4 (§4, p. 23), introducing Λ-Lipschitz transitivity (Definition 2.1), proving off-zero norm real-analyticity (Theorem 2.4; proved internally here in pure-kernel Lean 4 via `Problem15.ltNormAnalytic_pure`), and establishing Hilbert-space isomorphism for Λ-Lipschitz-transitive Banach spaces with Λ < 3 (Corollary 2.8, and isometry for Λ = 1). In this package, `spec_corollaryC` / `spec_corollaryC_unconditional` extend that Hilbert-space isomorphism antecedent to all Λ >= 1, `Problem15.p15_theorem2` proves the new implication from microtransitivity to Λ'-Lipschitz transitivity, and `Problem15.p15_theorem3` / `Problem15.p15_main_theorem` / `Problem15.p15_solves_problem_1_5` upgrade isomorphism to full isometric Hilbert rigidity.
- **F. Cabello Sánchez, S. Dantas, V. Kadets, S. K. Kim, H. J. Lee, M. Martín**, *"On Banach spaces whose group of isometries acts micro-transitively on the unit sphere"* ([arXiv:1906.09279](https://arxiv.org/abs/1906.09279), [doi:10.1016/j.jmaa.2020.124046](https://doi.org/10.1016/j.jmaa.2020.124046)) — Background source supplying Definition 2.2 (UMST) and Corollary 2.13 (UMST implies uniform convexity and uniform smoothness). Both halves of Corollary 2.13 are proved internally in pure-kernel Lean 4 (`Problem15.umstImpliesUniformlyConvex_pure` and `Problem15.umstImpliesUniformlySmooth_pure`); the `UMSTImpliesUniformlyConvex` binder is retained only on the 3 legacy baseline signatures for backwards compatibility.
- **F. Cabello Sánchez, V. Ferenczi, B. Randrianantoanina**, *"On Mazur rotations problem and its multidimensional versions"* ([arXiv:2012.08344](https://arxiv.org/abs/2012.08344), [doi:10.1007/s40863-021-00234-3](https://doi.org/10.1007/s40863-021-00234-3)) — Background source posing Problem 1.5 (§1.6): whether every microtransitive Banach space is isometric to a Hilbert space.
- **J. von Neumann**, *"Allgemeine Eigenwerttheorie Hermitescher Funktionaloperatoren"* ([doi:10.1007/BF01782338](https://doi.org/10.1007/BF01782338), *Math. Ann.* 102 (1930), 49–131) — Classical source for spectral projections of bounded self-adjoint operators cited alongside Teschl (2014) in `sources/problem15-citations.md` (proved internally via `Problem15/SpectralProjection.lean`).
- **W. Arveson**, *"On groups of automorphisms of operator algebras"* (*J. Funct. Anal.* 15 (1974), 217–243, [doi:10.1016/0022-1236(74)90034-2](https://doi.org/10.1016/0022-1236(74)90034-2)) — Background source for general Arveson spectral subspaces and spectral additivity; `ArvesonSpectralSubspaceAdditivity` proves the supporting spectral-block vanishing result for bounded self-adjoint dynamics on complex Hilbert spaces in pure-kernel Lean 4.
- **H. Auerbach**, *"Sur les groupes linéaires bornés (I)"* (*Studia Math.* 4 (1933), 113–127, [doi:10.4064/sm-4-1-113-127](https://doi.org/10.4064/sm-4-1-113-127)) — Compact-group averaging and Euclidean rigidity of finite-dimensional transitive norms (proved internally in Lean 4).
- **K. Ball**, *"An elementary introduction to modern convex geometry"*, in *Flavors of Geometry*, MSRI Publ. 31 (1997), 1–58 ([SLMath PDF](https://library.slmath.org/books/Book31/files/ball.pdf)) — John ellipsoid contact-point decomposition (proved internally in Lean 4).
- **J. Becerra Guerrero and A. Rodríguez-Palacios**, *"Transitivity of the norm on Banach spaces"* (*Extracta Math.* 17 (2002), no. 1, 1–58) — Survey of Mazur's rotations problem and norm transitivity.
- **L. E. J. Brouwer**, *"Über Abbildung von Mannigfaltigkeiten"* (*Math. Ann.* 71 (1911), 97–115, [doi:10.1007/BF01456931](https://doi.org/10.1007/BF01456931)) — Non-null-homotopy of the identity map on $S^3$ (proved internally in Lean 4).
- **F. Cabello Sánchez and J. Cabello Sánchez**, *"Dynamics of the semigroup of contractive automorphisms of Banach spaces"* (*J. Math. Anal. Appl.* 526 (2023), no. 2, 127233, [arXiv:2209.04652](https://arxiv.org/abs/2209.04652), [doi:10.1016/j.jmaa.2023.127233](https://doi.org/10.1016/j.jmaa.2023.127233)) — Contractive automorphism semigroup dynamics and smooth planar non-Euclidean UMST norms.
- **S. Dantas, S. K. Kim, H. J. Lee, and M. Mazzitelli**, *"On various types of density of numerical radius attaining operators"* (*Linear Multilinear Algebra* 72 (2024), no. 8, 1221–1238, [arXiv:2010.00280](https://arxiv.org/abs/2010.00280), [doi:10.1080/03081087.2023.2176413](https://doi.org/10.1080/03081087.2023.2176413)) — Numerical-radius Bishop-Phelps-Bollobás point property for microtransitive Banach spaces.
- **J. Dixmier**, *"Les moyennes invariantes dans les semi-groupes et leurs applications"* (*Acta Sci. Math. (Szeged)* 12 (1950), Pars A, 213–227, [Zbl 0037.15501](https://zbmath.org/?q=an:0037.15501)) — Unitarization of bounded representations of abelian groups (proved internally in Lean 4).
- **V. Ferenczi and J. López-Abad**, *"Envelopes in Banach spaces"* (*Banach J. Math. Anal.* 18 (2024), no. 3, Paper No. 59, [arXiv:2112.11795](https://arxiv.org/abs/2112.11795), [doi:10.1007/s43037-024-00346-w](https://doi.org/10.1007/s43037-024-00346-w)) — Separable Fraïssé Lipschitz-transitive spaces are isomorphic to Hilbert spaces.
- **S. Heinrich**, *"Ultraproducts in Banach space theory"* (*J. Reine Angew. Math.* 313 (1980), 72–104, [doi:10.1515/crll.1980.313.72](https://doi.org/10.1515/crll.1980.313.72)) — Banach ultrapower duality for uniformly convex and uniformly smooth spaces (proved internally in Lean 4).
- **H. Hopf**, *"Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche"* (*Math. Ann.* 104 (1931), 637–665, [doi:10.1007/BF01457962](https://doi.org/10.1007/BF01457962)) — Non-null-homotopy of the Hopf map $S^3 \to S^2$ (proved internally in Lean 4).
- **E. R. Lorch**, *"Means of iterated transformations in reflexive vector spaces"* (*Bull. Amer. Math. Soc.* 45 (1939), no. 12, 945–947, [doi:10.1090/S0002-9904-1939-07122-X](https://doi.org/10.1090/S0002-9904-1939-07122-X)) — Mean ergodic theorem for power-bounded operators on reflexive Banach spaces (proved internally in Lean 4).
- **F. Peter and H. Weyl**, *"Die Vollständigkeit der primitiven Darstellungen einer geschlossenen kontinuierlichen Gruppe"* (*Math. Ann.* 97 (1927), 737–755, [doi:10.1007/BF01447892](https://doi.org/10.1007/BF01447892)) — Background source for the general compact-group Peter–Weyl theorem; `PeterWeylSU2CasimirDensity` proves density of Casimir eigenspaces for bounded skew-adjoint $\mathfrak{su}(2)$ representations on real Hilbert spaces in pure-kernel Lean 4.
- **H. P. Rosenthal**, *"Functional Hilbertian sums"* (*Pacific J. Math.* 124 (1986), no. 2, 417–467, [doi:10.2140/pjm.1986.124.417](https://doi.org/10.2140/pjm.1986.124.417)) — Skew-Hermitian Lie-algebra characterizations of Hilbertian structure.
- **G. Teschl**, *"Mathematical Methods in Quantum Mechanics"*, 2nd ed., Grad. Stud. Math. 157, Amer. Math. Soc. (2014) ([doi:10.1090/gsm/157](https://doi.org/10.1090/gsm/157)) — Spectral projections of bounded self-adjoint operators (proved internally in Lean 4).

### Related Literature Checked in Prior-Work Search

- **N. J. Kalton and G. V. Wood** (1976), *"Orthonormal systems in Banach spaces and their applications"*, *Math. Proc. Cambridge Philos. Soc.* 79, 493–510 ([doi:10.1017/S0305004100052506](https://doi.org/10.1017/S0305004100052506)).
- **H. P. Rosenthal** (1985), *"The Lie algebra of a Banach space"*, *Lecture Notes in Math.* 1166 ([doi:10.1007/BFb0074702](https://doi.org/10.1007/BFb0074702)).
- **B. Randrianantoanina** (2001/2002), *"A note on Banach–Mazur problem"* ([arXiv:math/0110202](https://arxiv.org/abs/math/0110202)).
- **J. Talponen** (2006), *"On asymptotic transitivity in Banach spaces"* ([arXiv:math/0610547](https://arxiv.org/abs/math/0610547)).
- **J. Talponen** (2007), *"Convex-transitive characterizations of Hilbert spaces"* ([arXiv:0705.2526](https://arxiv.org/abs/0705.2526)).
- **M. Martín** (2008), *"The group of isometries of a Banach space and duality"* ([arXiv:0809.3644](https://arxiv.org/abs/0809.3644)).
- **J. Talponen** (2010), *"Directionally Euclidean structures of Banach spaces"* ([arXiv:1005.2737](https://arxiv.org/abs/1005.2737)).
- **V. Ferenczi and C. Rosendal** (2011), *"On isometry groups and maximal symmetry"* ([arXiv:1106.5020](https://arxiv.org/abs/1106.5020)).
- **V. Ferenczi and C. Rosendal** (2011), *"Displaying Polish groups on separable Banach spaces"* ([arXiv:1110.2970](https://arxiv.org/abs/1110.2970)).
- **S. J. Dilworth and B. Randrianantoanina** (2013), *"On an isomorphic Banach-Mazur rotation problem and maximal norms in Banach spaces"* ([arXiv:1310.7139](https://arxiv.org/abs/1310.7139)).
- **V. Ferenczi and C. Rosendal** (2014), *"Non-unitarisable representations and maximal symmetry"* ([arXiv:1409.0141](https://arxiv.org/abs/1409.0141)).
- **J. Becerra Guerrero and A. Rodríguez-Palacios** (2019), *"Banach spaces with a large semigroup of contractive automorphisms"*, *J. Math. Anal. Appl.* 475 ([doi:10.1016/j.jmaa.2019.02.061](https://doi.org/10.1016/j.jmaa.2019.02.061)).
- **G. Choi and S. K. Kim** (2022), *"The Bishop-Phelps-Bollobás property on the space of $c_0$-sum"* ([doi:10.1007/s00009-022-02007-4](https://doi.org/10.1007/s00009-022-02007-4)).
- **V. Ferenczi and M. A. Rincón-Villamizar** (2025/2026), *"Almost Fraïssé Banach spaces"*, *Israel J. Math.* ([doi:10.1007/s11856-025-2800-8](https://doi.org/10.1007/s11856-025-2800-8)).
- **S. S. Damase and A. Khare** (2026), *"A remark on characterizing inner product spaces via strong three-point homogeneity"*, *Canad. Math. Bull.* ([doi:10.4153/S0008439525101379](https://doi.org/10.4153/S0008439525101379)).
- **S. Dantas, H. del Río, and T. Raunig** (2026), *"A group action approach to the Daugavet property"* ([arXiv:2606.20429](https://arxiv.org/abs/2606.20429)).
- **X. Lu and K. Yang** (2026), *"A solution to Banach's isometric conjecture"* ([arXiv:2608.13536](https://arxiv.org/abs/2608.13536)).
- **A. Acuaviva and T. Kania** (2026), *"Banach's Isometric Conjecture over the Complex Field"* ([arXiv:2608.18257](https://arxiv.org/abs/2608.18257)).
- **J. Yao, R. Wang, and T. Zhang** (2026), *"OpenFrontiers: A Collection of Open Research Problems and a Benchmark for Scientific Rediscovery"* ([arXiv:2610.37739](https://arxiv.org/abs/2610.37739)).
- **Z. Fang, T. Hu, M. Bao, and Q. Liu** (2026), *"A martingale proof of simultaneous convex and smooth renorming"* ([arXiv:2611.30792](https://arxiv.org/abs/2611.30792)).

## Provenance and Review Status

Generated and checked by AI systems. Role split: the human author defined the problem scope, operated the automated workflow, and curated this repository without manually authoring or refereeing the proofs; automated AI systems handled mathematical discovery, Lean 4 formalization, and statement-fidelity checks, while the Lean 4 kernel (`lake build`, `MicrotransitiveBanachSpacesAreHilbert/Verify.lean`, and `MicrotransitiveBanachSpacesAreHilbert/Problem15/Verify.lean`) and local comparator tooling performed local mechanical proof checking. Specific AI model names, versions, and prompt transcripts are unrecorded in this repository. `MicrotransitiveBanachSpacesAreHilbert/fidelity.json` records the automated statement-fidelity claim-mapping ledger, hypothesis-satisfiability witness references, and domain/quantifier signoffs across the 13 formal Lean statements (internal auditor session entries and raw verdicts are omitted from the public export). Independent mechanical Lean checking and automated editorial review take place through the Palomar submission pipeline. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
