# Microtransitive Banach spaces are Hilbert spaces

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/microtransitive-banach-spaces-are-hilbert
- **Repository:** https://github.com/mathdiscoveries/microtransitive-banach-spaces-are-hilbert
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **F. Cabello Sánchez**, *"Wheeling around Mazur rotations problem"* (`https://doi.org/10.1090/tran/8829`) — Background source posing Question 4 and supplying Λ-Lipschitz transitivity definitions (Definition 2.1, Theorem 2.2, Lemma 2.3, Theorem 2.4, Corollary 2.8, §4, p. 23, Question 4). Theorem 2.4 (off-zero norm analyticity) is proved internally in pure-kernel...
- **F. Cabello Sánchez, S. Dantas, V. Kadets, S. K. Kim, et al.**, *"On Banach spaces whose group of isometries acts micro-transitively on the unit sphere"* (`https://doi.org/10.1016/j.jmaa.2020.124046`) — Background source supplying Definition 2.2 (UMST) and Corollary 2.13 (UMST implies uniform convexity and uniform smoothness). Both halves of Corollary 2.13 are proved internally in pure-kernel Lean 4 (`Problem15.umstImpliesUniformlyConvex_pure` and...
- **F. Cabello Sánchez, V. Ferenczi, and B. Randrianantoanina**, *"On Mazur rotations problem and its multidimensional versions"* (`https://doi.org/10.1007/s40863-021-00234-3`) — Background source posing Problem 1.5 (§1.6): whether every microtransitive Banach space is isometric to a Hilbert space.

## Provenance and Review Status

Generated and checked by AI systems. Role split: the human author defined the problem scope, operated the automated workflow, and curated this repository without manually authoring or refereeing the proofs; automated AI systems handled mathematical discovery, Lean 4 formalization, and statement-fidelity checks, while the Lean 4 kernel (`lake build`, `MicrotransitiveBanachSpacesAreHilbert/Verify.lean`, and `MicrotransitiveBanachSpacesAreHilbert/Problem15/Verify.lean`) and Palomar Comparator performed mechanical proof checking. Specific AI model names, versions, and prompt transcripts are unrecorded in this repository. `MicrotransitiveBanachSpacesAreHilbert/fidelity.json` documents the automated statement-fidelity assessment and checks across the 13 formal Lean statements (verdict `PASS`, `0` blocking issues) and omits model, harness, and session provenance in the shipped reader copy, so it does not prove separation from proof generation. Standalone package preflight and local comparator checks pass; submission to the Palomar registry is pending. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
