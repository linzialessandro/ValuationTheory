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
`lake build` or `lake build Examples`. The Lake root is `Reference.lean`,
so `lake build Reference` succeeds. That target is not a default target.

## Independent review

Challenge statements guard against drift only if a person reviews them
independently of the library sources. Comparator and the statement map
check that two Lean developments agree. They do not check that either
development matches the book.

A challenge is **independent** when its statement is written from
Kuhlmann and Mathlib vocabulary, without using the library declaration of
the same notion. A challenge is **drift-only** when it restates a library
definition or theorem by name. Drift-only statements still catch a later
change to the library statement, but they do not independently certify
the book reading.

## Independence table

| Challenge | Status | Notes |
| --- | --- | --- |
| `Reference.ramificationIdx`, `inertiaDeg` | independent | Mathlib index and residue finrank |
| `Reference.IsImmediate` | independent | value-group and residue surjectivity |
| `Challenge.ramificationIdx_self`, `inertiaDeg_self` | independent | identity extension |
| `Challenge.isImmediate_iff_...` | independent | uses the reference definitions |
| `Challenge.valuation_independence` | independent | reference residue map |
| `Challenge.ramificationIdx_mul_inertiaDeg_le_finrank` | independent | main form of Lemma 6.13 |
| `Reference.IsHenselian`, `HasUniqueExtensions` | independent | Hensel lemma; unique extension |
| `Challenge.isHenselian_iff_hasUniqueExtensions` | independent | Theorem 9.1 |
| `Reference.IsHenselization` | independent | minimal henselian extension |
| `Challenge.henselization_existsUnique_algHom` | independent | Theorem 7.39 |
| `Challenge.extensionRamificationIdx/Deg` | independent | reference `e` and `f` |
| `Challenge.sum_..._le_finrank` | independent | Theorem 7.49 |
| `Challenge.ramificationIdx_..._natCard_le_finrank` | independent | Corollary 7.50 |
| `Challenge.defect` | independent | (11.1) with henselization finrank |
| `Challenge.defect_eq_localDegree_div` | mixed | library defect vs independent formula |
| `Challenge.defect_eq_finrank_div_of_isHenselian` | drift-only | restates the library Lemma 11.1 |
| `Challenge.IsTame` | drift-only | restates library (TE1)–(TE3) by name |
| `Challenge.isTame_iff_le_absoluteRamificationField` | drift-only | restates Theorem 13.2 by name |
| `Challenge.theorem14_47` | drift-only | restates Theorem 14.47 by name |
| `Challenge.theorem14_49` | drift-only | restates Theorem 14.49 by name |

The classical alias `fundamental_inequality` is omitted. The challenge
keeps the main form `ramificationIdx_mul_inertiaDeg_le_finrank`.

`Challenge.defect` uses the library henselization construction, because
that construction is not in Mathlib at the pin. The formula itself is
written with Mathlib `Module.finrank` and the reference ramification
index and inertia degree, not with the library `localDegree`.

## How to run

From the repository root, after `lake exe cache get` and `lake build`:

```bash
scripts/run_comparator.sh
```

The script needs `bwrap` (bubblewrap) on `PATH`. Comparator's sandbox
also needs a writable `/run/user/<uid>`. If `/run` is read-only, `bwrap`
fails with `Can't mkdir /run/user: Read-only file system`, and the
sandboxed comparator run does not start. This repository does not create
that directory.

Lean `v4.36.0-rc1` provides `lake comparator`. On this pin the command is
available. A sandboxed run of the current challenge took about 218 seconds
and peaked near 994 MB resident memory. That measurement is for Alessandro
to decide whether the check belongs in CI.

If the sandbox cannot start, the script falls back to:

```bash
scripts/check_statements.sh
```

That fallback first runs `lake build Reference.Map Reference.Sanity`,
then elaborates those modules. A fresh checkout has no `Reference`
oleans, so the build step is required.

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

## Map coverage

`Reference/Map.lean` checks definitional equality of types for the
identity invariants, the fundamental inequality, Lemma 11.1, Theorem 13.2,
Theorem 14.47, and Theorem 14.49. It also checks that the reference
inertia degree, ramification index, and residue map agree with the
library on values.

The following restated statements are not type-identical to the library
declarations, because they use the reference definitions. Only comparator
covers them:

- `Challenge.valuation_independence`
- `Challenge.isHenselian_iff_hasUniqueExtensions`
- `Challenge.henselization_existsUnique_algHom`
- `Challenge.sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`
- `Challenge.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank`

## Sanity lemmas

`Reference/Sanity.lean` records non-degeneracy checks that existing
library results make reachable:

- identity `e = f = 1`, and the identity extension is immediate;
- `ℚ_[p]` is henselian;
- the henselian part of a henselian valuation is that valuation;
- a henselian field has trivial henselization of degree `1`;
- for any field `k`, `k((t))` is maximal;
- `⊥`, `K^i`, and `K^r` are tame;
- the defect of the base field is `1`.

Open, because they would need new theory at this pin:

- a direct `IsMaximalField ℚ_[p]` instance. The library proves maximality
  from spherical completeness, and that argument is written for Laurent
  series, not for `ℚ_[p]`.

## Limits

- Comparator does not read Kuhlmann's book. An unreviewed challenge can
  still encode the wrong statement.
- The trusted base includes the challenge imports, Mathlib at the pin, and
  the comparator implementation.
- Drift-only statements inherit whatever the named library definitions
  mean. The sanity lemmas only rule out some degenerate readings.
- `--inadvisably-no-sandbox` is not used here.
- A mismatch between a library statement and the book is recorded in
  `docs/kuhlmann-differences.md`. This review reports such a mismatch; it
  does not change library statements.
