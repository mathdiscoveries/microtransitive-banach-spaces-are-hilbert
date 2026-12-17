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
- **J. von Neumann**, *"Allgemeine Eigenwerttheorie Hermitescher Funktionaloperatoren"* ([doi:10.1007/BF01782338](https://doi.org/10.1007/BF01782338), *Math. Ann.* 102 (1930), 49–131) — Read in full (Internet Archive open-access scan; Anhang II, Satz 7*–10*, pp. 114–115); classical historical source for spectral projections of bounded self-adjoint operators cited alongside Teschl (2014) in `sources/problem15-citations.md` (C12, proved internally in pure-kernel Lean 4 via `Problem15/SpectralProjection.lean`).

## Provenance and Review Status

Generated and checked by AI systems. Role split: the human author defined the problem scope, operated the automated workflow, and curated this repository without manually authoring or refereeing the proofs; automated AI systems handled mathematical discovery, Lean 4 formalization, and statement-fidelity checks, while the Lean 4 kernel (`lake build`, `MicrotransitiveBanachSpacesAreHilbert/Verify.lean`, and `MicrotransitiveBanachSpacesAreHilbert/Problem15/Verify.lean`) and local comparator tooling performed local mechanical proof checking. Specific AI model names, versions, and prompt transcripts are unrecorded in this repository. `MicrotransitiveBanachSpacesAreHilbert/fidelity.json` records the automated statement-fidelity claim-mapping ledger, hypothesis-satisfiability witness references, and domain/quantifier signoffs across the 13 formal Lean statements (internal auditor session entries and raw verdicts are omitted from the public export). Independent mechanical Lean checking and automated editorial review take place through the Palomar submission pipeline. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
