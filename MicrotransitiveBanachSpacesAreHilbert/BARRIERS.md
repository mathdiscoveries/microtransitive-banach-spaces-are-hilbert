# Formalization Scope and Barriers (`microtransitive-banach-spaces-are-hilbert`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Summary: Zero External Citations and Zero Remaining Barriers

All **13 of 13** compared theorems in `Challenge.lean` / `comparator.json` and all **17 of 17** supporting classical literature theorems (`C1a`–`C14`) are proved in pure-kernel Lean 4 + Mathlib (`0` `sorry` in the executable proof closure, with specification placeholders in `Challenge.lean`, `Spec.lean` and `0` `admit`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

- **Zero external citation hypotheses (`0 / 17`)** appear on any of the 5 Problem 1.5 headline theorems (`Problem15.p15_theorem1`, `Problem15.p15_theorem2`, `Problem15.p15_theorem3`, `Problem15.p15_main_theorem`, `Problem15.p15_solves_problem_1_5`), the 3 unconditional baseline companions (`spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`), or the 2 baseline lemmas (`spec_x1`, `spec_lemmaD`).
- **Backwards-compatible baseline signatures:** The 3 legacy baseline theorems `spec_theoremA`, `spec_corollaryB`, and `spec_corollaryC` retain their original `(hcite : UMSTImpliesUniformlyConvex.{u})` binder byte-identically for backwards compatibility; that hypothesis is itself proved unconditionally in pure-kernel Lean 4 by `Problem15.umstImpliesUniformlyConvex_pure` (`Problem15/UMSTConvexSmooth.lean`) and eliminated in the 3 `_unconditional` companions.
- **Zero irreducible barriers outside pure-kernel Lean 4:** None of the `external_literature_not_in_mathlib` or `external_compute_scale` barrier classes remain open for any claim in this package. Every classical prerequisite formerly parameterized during development has been proved directly in the Lean 4 kernel, as indexed in `sources/problem15-citations.md`.

## Discharged Classical Prerequisites (`17 / 17` Proved in Pure-Kernel Lean 4)

| ID | Classical Prerequisite | Pure-Kernel Proof Theorem | Module (`Problem15/`) |
|---|---|---|---|
| C1a | `UMSTImpliesUniformlyConvex.{u}` | `umstImpliesUniformlyConvex_pure` | `UMSTConvexSmooth.lean` |
| C1b | `UMSTImpliesUniformlySmooth.{u}` | `umstImpliesUniformlySmooth_pure` | `UMSTConvexSmooth.lean` |
| C3 | `LTNormAnalytic.{u}` | `ltNormAnalytic_pure` | `RademacherWeakStar.lean` + `LTNormAnalytic.lean` |
| C4 | `LumerSkewHermitian.{u}` | `lumerSkewHermitian_pure` | `ComplexHilbertIso.lean` + `DischargedCitations.lean` |
| C5 | `SinclairSpectralRadius.{u}` | `sinclairSpectralRadius_pure` | `SinclairSpectralRadius.lean` |
| C7 | `HeinrichUltrapowerDuality.{u}` | `heinrichUltrapowerDuality_pure` | `HeinrichDuality.lean` |
| C8a | `AuerbachMazurFiniteDimMT.{u}` | `auerbachMazurFiniteDimMT_pure` | `AuerbachFiniteDim.lean` |
| C8b | `JohnEllipsoidContact` | `johnEllipsoidContact_pure` | `JohnEllipsoid.lean` |
| C8c | `PeterWeylSU2CasimirDensity.{u}` | `peterWeylSU2CasimirDensity_pure` | `SU2CasimirFromSpectral.lean` + `SpectralProjection.lean` |
| C9 | `DynkinBCHClosure.{u}` | `dynkinBCHClosure_pure` | `DynkinBCH.lean` |
| C10a | `HopfFibrationNotNullHomotopic` | `hopfFibrationNotNullHomotopic_pure` | `HopfInvariant.lean` |
| C10b | `IdS3NotNullHomotopic` | `idS3NotNullHomotopic_pure` | `BrouwerS3.lean` |
| C11a | `PaleyWienerBoundedGroupIdentity.{u}` | `paleyWienerBoundedGroupIdentity_pure` | `PaleyWienerGroup.lean` |
| C11b | `ArvesonSpectralSubspaceAdditivity.{u}` | `arvesonSpectralSubspaceAdditivity_pure` | `ArvesonAdditivity.lean` |
| C12 | `SpectralProjectionSelfAdjoint.{u}` | `spectralProjectionSelfAdjoint_pure` | `SpectralProjection.lean` |
| C13 | `DixmierAbelianUnitarization.{u}` | `dixmierAbelianUnitarization_pure` | `DixmierUnitarization.lean` |
| C14 | `LorchReflexiveMeanErgodic.{u}` | `lorchReflexiveMeanErgodic_pure` | `LorchMeanErgodic.lean` |
