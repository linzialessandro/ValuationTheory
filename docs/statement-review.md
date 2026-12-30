# Statement review of flagship declarations

A successful `lake build` shows that the library theorems type-check. It does
not show that those theorems say what Kuhlmann's book says. Numerals,
notation, or a degenerate one-element type can make a compiling statement
drift from the intended one. The axiom gate in `scripts/check_axioms.py`
already rejects non-standard axioms. This directory adds a separate check
that the flagship definitions and theorems match independently written
statements.

The challenge files live under `Reference/`. They are not imported by
`ValuationTheory.lean` or by `Examples`, and they are not part of
`lake build` or `lake build Examples`.

## Independent review

Challenge statements guard against drift only if a person reviews them
independently of the library sources. Comparator and the statement map
check that two Lean developments agree. They do not check that either
development matches the book. The reference definitions in
`Reference/Defs.lean` were written from Kuhlmann's definitions and Mathlib
vocabulary, not copied from the library files. Where a flagship statement
has to use a library notion (henselization, defect, absolute ramification
field, Theorems 14.47 and 14.49), `Reference/Sanity.lean` records a short
non-degeneracy check.

## How to run

From the repository root, after `lake exe cache get` and `lake build`:

```bash
scripts/run_comparator.sh
```

The script needs `bwrap` (bubblewrap) on `PATH`, and a writable
`/run/user/<uid>` for that sandbox. Lean `v4.36.0-rc1` provides
`lake comparator`. On this pin the command is available. A first run in an
environment without `/run/user` failed with
`bwrap: Can't mkdir /run/user: Read-only file system`. After that directory
existed, the sandboxed run accepted the solution.

A sandboxed run of the current challenge took about 696 seconds and peaked
near 988 MB resident memory. That measurement is for Alessandro to decide
whether the check belongs in CI. It is not added to CI in this change.

If the sandbox cannot start, the script falls back to:

```bash
scripts/check_statements.sh
```

That fallback elaborates `Reference/Map.lean` and `Reference/Sanity.lean`.
The map checks definitional equality of the independent definitions with
the library definitions, and of the proved challenge statements with the
library statements.

This check is not part of CI.

## What a successful comparator run proves

If `lake comparator --config Reference/comparator.json` accepts the
solution, then each named theorem in `Reference/Solution.lean`:

1. proves the same statement as in the challenge, including the
   definitions used in that statement;
2. uses only `propext`, `Classical.choice`, and `Quot.sound`;
3. is accepted by Lean's kernel.

The challenge theorems in `Reference/ChallengeBasic.lean` and
`Reference/ChallengeFlagship.lean` are stated with `sorry`. Those `sorry`s
are isolated under `Reference/`, which is not a default Lake target and is
not scanned by `scripts/check_axioms.py`. The library and Examples builds
remain sorry-free.

## Limits

- Comparator does not read Kuhlmann's book. An unreviewed challenge can
  still encode the wrong statement.
- The trusted base includes the challenge imports, Mathlib at the pin, and
  the comparator implementation.
- Challenge statements that use library definitions inherit whatever those
  definitions mean. The sanity lemmas only rule out some degenerate
  readings.
- `--inadvisably-no-sandbox` is not used here.
- A mismatch between a library statement and the book is recorded in
  `docs/kuhlmann-differences.md`. This review reports such a mismatch; it
  does not change library statements.

## Covered statements

| Challenge name | Kuhlmann index |
| --- | --- |
| `Reference.ramificationIdx`, `Reference.inertiaDeg` | Lemma 6.13 |
| `Reference.IsImmediate` | §6.1, Lemma 6.13 |
| `Challenge.valuation_independence` | Lemma 6.12 |
| `Challenge.ramificationIdx_mul_inertiaDeg_le_finrank` | Lemma 6.13 |
| `Challenge.fundamental_inequality` | Lemma 6.13 |
| `Challenge.sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank` | Theorem 7.49 |
| `Challenge.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank` | Corollary 7.50 |
| `Reference.IsHenselian`, `Challenge.isHenselian_iff_hasUniqueExtensions` | Theorem 9.1 |
| `Reference.IsHenselization`, `Challenge.henselization_existsUnique_algHom` | Theorem 7.39 |
| `Challenge.defect`, `Challenge.defect_eq_localDegree_div` | equation (11.1) |
| `Challenge.defect_eq_finrank_div_of_isHenselian` | Lemma 11.1 |
| `Challenge.IsTame`, `Challenge.isTame_iff_le_absoluteRamificationField` | §13.1, Theorem 13.2 |
| `Challenge.theorem14_47` | Theorem 14.47 |
| `Challenge.theorem14_49` | Theorem 14.49 |
