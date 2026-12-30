# Valuation theory in Lean 4

Author: **Alessandro Linzi**

This repository formalizes valuation theory for algebraic extensions of valued
fields in Lean 4, following Franz-Viktor Kuhlmann's book *Valuation Theory*, on
top of Mathlib's `ValuativeRel` / `ValuativeExtension` / `ValueGroupWithZero`
API. The Lean package and library root are `ValuationTheory`. The development
covers the fundamental inequality, defectless equality over complete discretely
valued fields, henselian fields and henselization, Ostrowski's sum, defect
theory, absolute ramification theory, tame and purely wild extensions, and
much of Kuhlmann Chapter 14, including §§14.1–14.8 and §§14.10–14.12,
Corollary 14.11, Corollary 14.12, Example 14.13, Section 14.9 (Examples 14.30–14.35), Theorem 14.47, Corollary 14.48, Theorem 14.49, Theorem 14.51, Corollaries 14.52–14.53, and Example 14.54.

The staged progress, open gaps, and Mathlib upstreaming plan live in
[`ROADMAP.md`](ROADMAP.md). Numbered Kuhlmann results formalized here are listed
in [`docs/kuhlmann-index.md`](docs/kuhlmann-index.md). Nothing in this
repository is a pull request against Mathlib or Tau Ceti (an earlier draft Tau
Ceti roadmap node is archived in
[`docs/ROADMAP_NODE.md`](docs/ROADMAP_NODE.md)).

## Main results

For a finite extension `L/K` of fields carrying valuative relations, with
`ValuativeExtension K L`, the fundamental inequality is

$$
  e(L/K)\, f(L/K) \le [L:K],
$$

where `inertiaDeg K L` is `Module.finrank 𝓀[K] 𝓀[L]` and `ramificationIdx K L`
is the subgroup index of the image of `(ValueGroupWithZero K)ˣ` under
`mapValueGroupWithZero K L` (with infinite values recorded as `0`).

| Area | Flagship declarations | Kuhlmann ref |
| --- | --- | --- |
| Fundamental inequality | `ramificationIdx_mul_inertiaDeg_le_finrank` (`fundamental_inequality`), `valuation_independence`, `IsImmediate` | §6.1, Lemmas 6.12–6.13 |
| Complete discrete equality | `ramificationIdx_mul_inertiaDeg_eq_finrank`, `span_eq_top_of_completeSpace` | Ch. 6 / Ch. 9 |
| Henselian fields, henselization, core & henselian part | `isHenselian_iff_hasUniqueExtensions`, `ValuativeRel.henselization`, `theorem9_44`, `corollary9_45`, `coreValuativeRel`, `lemma9_46`–`lemma9_49_independent`, `henselianPart` | §6.5, §7.1, §7.8, Thm 9.1(3)/(4), §§9.13–9.14 (9.44–9.49) |
| Ostrowski's sum | `sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank` (`∑ w, e(w) f(w) ≤ [L:K]`) | §7.9, Thm 7.49, Cor 7.50 |
| Defect & Lemma of Ostrowski | `ValuativeRel.defect`, `exists_finrank_eq_pow_mul_of_isHenselian`, `exists_defect_eq_pow`, `IsDefectless.of_charZero_residueField` | Ch. 11, Lemmas 11.1–11.25, Thm 11.23 |
| Ramification theory | Inertia/ramification groups and fields `Z, T, V`; `absoluteInertiaField` (`K^i`), `absoluteRamificationField` (`K^r`) | §7.1–7.5, §7.7, Thms 7.13, 7.16, 7.19, 7.27 |
| Tame & purely wild extensions | `isTame_iff_le_absoluteRamificationField`, `isPurelyWild_iff_linearDisjoint'`, `IsTameField`, `artinSchreier_case3`, `kummerOneUnit_case1_2`, `exists_pow_eq_one_add` | §13.1–13.11, Lemmas 9.35–9.37 |
| Defectless, maximal, and inseparably defectless fields | `lemma14_26`, `hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal`, `isDefectless_iff_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless`, `corollary14_12` | Ch. 14, §§14.2, 14.6–14.12 (Examples 14.30–14.35 complete), Thm 14.47, Cor 14.48, Thm 14.49, Thm 14.51, Cors 14.52–14.53, Ex 14.54 |

## Scope by stage

Full file-by-file details and remaining gaps are tracked in [`ROADMAP.md`](ROADMAP.md).
The numbered-result index is [`docs/kuhlmann-index.md`](docs/kuhlmann-index.md).

- **Stages 1–3 (`ValuationTheory.lean`, `DiscreteComplete.lean`, `RankOne.lean`):**
  `ramificationIdx`, `inertiaDeg`, tower multiplicativity, immediate extensions,
  the fundamental inequality, and the equality `e f = [L:K]` over complete
  discretely valued rank-at-most-one fields. (The earlier `ramificationIndex` /
  `residueDegree` names remain as deprecated aliases.)
- **Stage 4 (`ValuationTheory/Henselian/`, `Comap.lean`, `Conjugacy.lean`, `ExtensionExistence.lean`, `PurelyInseparable.lean`):**
  extension existence, Galois conjugacy, purely inseparable uniqueness, the
  equivalence `isHenselian_iff_hasUniqueExtensions` in arbitrary rank, the
  decomposition field, construction and universal property of the henselization,
  and immediateness of every henselization.
- **Stage 5 (`ValuationTheory/Ostrowski/`):**
  finiteness of extensions, double-coset bijection with `extensions K L`,
  Ostrowski's fundamental inequality `∑ w, e(w) f(w) ≤ [L:K]` in arbitrary rank
  and characteristic, `e f g ≤ [L:K]` for normal extensions, and DVR equality
  when the integral closure is finite.
- **Stage 6 (`ValuationTheory/Defect/`):**
  rational-valued defect `d(L/K, v)`, defectless extensions and fields,
  transitivity/multiplicativity in towers, henselization invariance, Ostrowski's
  Lemma (`d = p^n`), residue-characteristic-zero defectlessness, and defect
  invariance along `Z, T, V` and `K^r` (Lemmas 11.78, Theorem 11.79 in the
  henselian / `K̃` setting).
- **Stage 7 (`ValuationTheory/Ramification/`):**
  decomposition, inertia, and ramification groups and fields (`Z, T, V`) for
  arbitrary normal algebraic extensions in arbitrary rank and characteristic,
  pro-`p` / pro-`p'` structure, ramification pairing and faithfulness, and
  absolute inertia/ramification fields `K^i`, `K^r` with Lemma 7.32.
- **Stage 8 (`ValuationTheory/Tame/`, in progress):**
  tame, unramified, and purely wild extensions (§13.1, including arbitrary
  algebraic linear disjointness in `PurelyWildConverse.lean`), valuation
  independence and Ax's trace-diameter theorem (§13.2–13.3), the finite defectless form of Corollary 6.10 (`Corollary6_10.lean`), Artin–Schreier
  extensions (§13.4, Lemmas 13.15–13.18), Kummer extensions (§13.5, Lemmas
  13.19–13.22 plus Chapter 9 prerequisites Lemmas 9.35–9.36 and Corollary 9.37),
  minimal purely wild extensions and additive polynomials (Ch. 12: Lemma 12.3(a),
  Lemmas 12.25–12.26, Theorem 12.28, Lemmas 12.30–12.31 in `ValuationTheory/FieldTheory/`;
  §13.6 Theorem 13.24 Parts 1–2), field complements and uniqueness of maximal purely wild
  extensions (§13.7–13.8), tame / algebraically maximal / separably tame fields
  (§13.9–13.10, including Lemmas 13.40, 13.47–13.48, Corollaries 13.41–13.42 and 13.49–13.50, and Chapter 9 prerequisite Lemma 9.26), Kaplansky fields (§13.11), and much of Kuhlmann Chapter 14:
  Lemma 14.26 (`Lemma14_26Packaged.lean`), Proposition 14.27
  (`Proposition14_27.lean`), §§14.1–14.8, Theorems 14.36–14.37,
  Corollary 14.11, Corollary 14.12, Example 14.13, §14.9 (Examples 14.30–14.35),
  Example 14.54,
  §14.11 (including Proposition 14.41 and Corollary 14.42), the Artin–Schreier theorem on real closed fields (`ValuationTheory/FieldTheory/ArtinSchreierCyclic.lean`, `ArtinSchreierRealClosed.lean`, prerequisite for §§14.13–14.14), and §14.12
  (including Corollary 14.46).
- **Stage 9 (Mathlib upstreaming):**
  steps 1–3 prepared in-repo (`RankOne.lean`, invariants, fundamental
  inequality); a scratch bump assessment is in `docs/mathlib-bump-assessment.md`.

## Examples

`lake build Examples` builds the worked examples and sanity checks under
`Examples/`:

- `Examples/ArtinSchreierDefect/`: for every prime `p`, the extension
  `X^p - X - t⁻¹` over the perfect hull of `𝔽_p((t))` with unique extension,
  `e = f = 1`, `[L:K] = p`, and defect `p`.
- `Examples/PadicSqrtP/`: for every prime `p`, `ℚ_[p](√p)` with `e = 2`,
  `f = 1`, and `e f = [L:K]`.
- `Examples/Ostrowski.lean`, `Examples/Defect.lean`, `Examples/Henselization.lean`,
  `Examples/Ramification.lean`, `Examples/RamificationField.lean`, and others:
  concrete instantiations of the Stage 4–7 APIs.

## References

- Franz-Viktor Kuhlmann, *Valuation Theory*, book in preparation, available at
  <https://www.fvkuhlmann.de/Fvkbook.htm> (Chapters 5–7, 9, 11, 13, and 14).
- N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Chapter VI.
  Bibliography keys: `docs/references.bib`.

## Differences from Kuhlmann

Known differences in hypotheses, conventions, and scope are listed in
[`docs/kuhlmann-differences.md`](docs/kuhlmann-differences.md).
Independent challenge statements for the flagship definitions and theorems,
and how to check them with Lean's comparator, are in
[`docs/statement-review.md`](docs/statement-review.md).

## Building

```bash
lake exe cache get
lake build
lake build Examples
python3 scripts/check_axioms.py
```

The optional statement review (`scripts/run_comparator.sh`) is documented in
[`docs/statement-review.md`](docs/statement-review.md). It is not part of CI.

The toolchain is Lean `v4.36.0-rc1`. Mathlib is pinned to commit
`7bb03b4c5313d552989ba5b1c6d3f0f436f65d73`. There are no `sorry`s, and every
declaration depends only on the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## License

Apache 2.0. See [LICENSE](LICENSE).
