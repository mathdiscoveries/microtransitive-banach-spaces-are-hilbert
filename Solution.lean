/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert

/-!
# Palomar Solution: Microtransitive Banach spaces are Hilbert spaces

Re-exports all 13 proved theorems of `MicrotransitiveBanachSpacesAreHilbert` matching
`Challenge.lean` (`comparator.json`):
- 5 baseline Lipschitz-transitive theorems (`spec_x1`, `spec_lemmaD`, `spec_theoremA`,
  `spec_corollaryB`, `spec_corollaryC`);
- 3 unconditional (zero-citation) baseline companions (`spec_theoremA_unconditional`,
  `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`, exported in top-level
  namespace `MicrotransitiveBanachSpacesAreHilbert` by `Problem15/Headline.lean`);
- 5 unconditional (zero-citation) Problem 1.5 headline theorems (`Problem15.p15_theorem1`,
  `Problem15.p15_theorem2`, `Problem15.p15_theorem3`, `Problem15.p15_main_theorem`,
  `Problem15.p15_solves_problem_1_5`).

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
Generated and checked by AI systems.
-/
