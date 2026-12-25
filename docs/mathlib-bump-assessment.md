# Mathlib bump assessment (snapshot: 2026-12-13)

Point-in-time assessment against Mathlib master `52aa05ef` (2026-12-13), read-only
with respect to the pin. `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`
stay at Lean `v4.36.0-rc1` and Mathlib `7bb03b4c5313d552989ba5b1c6d3f0f436f65d73`.

## Target

| | Pin | Scratch target |
| --- | --- | --- |
| Lean | `v4.36.0-rc1` | `v4.37.0-rc2` |
| Mathlib | `7bb03b4c5313d552989ba5b1c6d3f0f436f65d73` | `52aa05ef6593d24ba15f7b297b0d20ca83bafcc4` (master, 2026-12-13) |

`lake update` and `lake exe cache get` succeeded on the scratch copy.
`lake build` and `lake build Examples` both failed.

## What the compiler actually rejected

The first build stopped on four modules. A second scratch build, after three
local edits that were **not** committed, got past `Comap.lean` and
`ValuationSubring.lean` and then failed on the next modules with the same two
classes. Modules that import a failing file were not elaborated.

### 1. `ValuativeExtension.vle_iff_vle` is now implicit

On master the field is

```lean
vle_iff_vle {a b : A} : algebraMap A B a ≤ᵥ algebraMap A B b ↔ a ≤ᵥ b
```

and it is `@[simp]`. There is also `veq_iff_veq`. On the pin the binders are
explicit `(a b : A)`.

Supplying `vle_iff_vle a b := …` or `⟨fun x y ↦ …⟩` is rejected: Lean's implicit
lambda has already inserted `{a b}`, so an explicit function has the wrong type.
Message: "the following variables have been introduced by the implicit lambda
feature".

| File | Error class | Likely fix | Effort |
| --- | --- | --- | --- |
| `ValuationTheory.lean` (`ValuativeExtension K K`, and `comp`) | implicit lambda / rewrite under `∀ {a b}` | `vle_iff_vle := by intro a b; …`. Dropping the binders is enough for the identity instance: `vle_iff_vle := by simp` elaborated | one site each |
| `ValuationTheory/ValuationSubring.lean` | same, at `fun x y ↦` | `fun {x y} ↦`. Confirmed: that edit builds | one site |
| `ValuationTheory/Comap.lean` | same, at `fun _ _ ↦` | `fun {_ _} ↦ … _ _`. Confirmed: that edit builds | one site |
| `ValuationTheory/Ostrowski/Finite.lean` | same | `fun {x y} ↦` at both `ValuativeExtension` instances | two sites |
| `ValuationTheory/Henselian/UniqueExtension.lean` | same | drop explicit binders and `intro` before `rw` | two sites |

The same pattern, not yet elaborated because a dependency failed, is in
`Henselian/Immediate.lean`, `Henselian/ImmediateFinite.lean`,
`Henselian/IsHenselization.lean`, `Ostrowski/LocalDegree.lean`,
`Defect/Tower.lean`, `Ramification/AbsoluteIntersection*.lean`,
`Ramification/RamificationSynopsis.lean`, `Examples/PadicSqrtP/Valuation.lean`,
and `Examples/ArtinSchreierDefect/Valuation.lean`. Uses of the lemma
`vle_iff_vle a b` (as opposed to constructing the instance) were not the
failures that appeared.

`ValuationTheory.lean` did elaborate past `comp`. The only error left in
that file after the identity-instance edit was `comp` itself. The proofs of
`exists_max_val_mul`, `valuation_independence`, and
`ramificationIdx_mul_inertiaDeg_le_finrank` did not report an error. A numeric
projection warning at the value-group quotient did.

Likely fix for the whole class: at each structure instance, write
`vle_iff_vle := by intro a b` or `fun {a b} ↦`. Do not rename the field.
Effort: one mechanical pass over the construction sites above. Not a proof
rewrite of Stages 6–7.

### 2. `AlgEquiv` no longer has a `commutes'` field

Master's `AlgEquiv` extends the ring equivalence and adds `map_smul'`.
The old structure field `commutes'` is gone. `AlgEquiv.ofCommutes` still takes
a proof that `e` commutes with `algebraMap`, and defines `map_smul'` from it.
The name `commutes'` survives only as a deprecated alias of the projection
`commutes`, which does not make `{ …, commutes' := … }` legal.

| File | Error class | Likely fix | Effort |
| --- | --- | --- | --- |
| `Ostrowski/DoubleCoset.lean` (two literals) | missing `map_smul'`, unknown field `commutes'` | `AlgEquiv.ofCommutes` or `map_smul' := fun r a => by simp [Algebra.smul_def, …]` | two literals |
| `Henselian/DecompositionFieldProps.lean` | same | same | one literal in the elaborated region |

The same `commutes' :=` literal appears in 32 files (58 lines), including
`Defect/*`, `Henselian/*`, `Ostrowski/{LocalDegree,Sum}.lean`, and most of
`Ramification/*`. Those files were not elaborated once `DoubleCoset`,
`UniqueExtension`, or `DecompositionFieldProps` failed. `RamificationTowerStep.lean`
has one such literal and will fail the same way.

`DecompositionFieldProps.lean` also reported a heartbeat timeout and a missing
constant `decompositionField_inf_eq_lift`. Both showed up only after the
`commutes'` error in that file, so they are treated as fallout, not a third
break.

Likely fix: replace each `AlgEquiv` literal's `commutes'` field by
`AlgEquiv.ofCommutes`, or by `map_smul'` proved from the old commutes proof via
`Algebra.smul_def`. Effort: one edit per literal, across those 32 files. The
type of the field changed, so this is not a rename.

### 3. `linter.style.numericProjections` (warning, build still proceeds)

Master's mathlib standard set warns on numeric projections (`.1`, `.2`) of
`Subtype` and of `ClosedSubgroup` (use `.val`, `.property`, `.toSubgroup`).
The second scratch log has 263 such warnings, in files that did elaborate,
including `ProPGroup.lean`, `Ostrowski/DoubleCoset.lean`, `Ostrowski/Finite.lean`,
`Henselian/UniqueExtension.lean`, `Conjugacy.lean`, `ExtensionDictionary.lean`,
and `ValuationTheory.lean`. They did not fail `lake build`.

Likely fix: project the named field. Effort: widespread and mechanical, after
the two errors above. Not required for a green `lake build` unless warnings
are promoted to errors.

## Stage 9 names versus Mathlib master

Checked on master `ValuativeRel/Basic.lean`, not by a successful project build.

* `ValuativeRel.IsRankLeOne.of_valuativeExtension` already exists and goes the
  other way: rank at most one on the top field implies rank at most one on the
  base. This repository's `IsRankLeOne.of_finiteDimensional` does not clash.
  Do not add an alias under `of_valuativeExtension`.
* `ValuativeRel.IsNontrivial.of_valuativeExtension` is not in Mathlib. The
  suffix matches Mathlib's `IsRankLeOne.of_valuativeExtension` only in spelling;
  the direction is base to extension. No rename in this PR. A Mathlib name,
  if one is chosen later, should not be `of_valuativeExtension`.
* `ramificationIdx`, `inertiaDeg`, and `IsImmediate` on `ValuativeExtension`
  are not in Mathlib at this master commit. `Ideal.ramificationIdx` and
  `Ideal.inertiaDeg` remain the parallel names, which this repo already follows.
* `of_finiteDimensional` uses `ramificationIdx_ne_zero` (Lemma 6.13). It cannot
  be added to `ValuativeRel/Basic.lean` before the index. `of_valuativeExtension`
  for `IsNontrivial` uses only `mapValueGroupWithZero` and can.

## What did not fail

On the scratch copy, after the binder edits, `Comap.lean`, `ValuationSubring.lean`,
and `ExtensionExistence.lean` built. `Henselian/Defs.lean`, `Henselian/Complete.lean`,
and `Ramification/ProPGroup.lean` built on the first attempt (ProPGroup with
numeric-projection warnings only). No `sorry` was added to the repository.
