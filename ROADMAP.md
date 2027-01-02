# Roadmap: toward a Mathlib valuation-theory submission

This file records the `ValuationTheory` development and the remaining gaps on
the way to a Mathlib submission. Stages 1–7 are in place, and Stage 8 now
covers Kuhlmann Chapter 13 and much of Chapter 14, including §§14.1–14.8,
§§14.9–14.12, Corollary 14.11, Corollary 14.12, Example 14.13, and Examples 14.30–14.35.
In §§14.13–14.14, Theorem 14.47, Corollary 14.48, Theorem 14.49, Examples 14.50 (both `ℂ|ℝ` with trivial henselian part and the composite `ℂ((t))|ℝ((t))` nontrivial-henselian-part variant in residue characteristic 0 and mixed characteristic `p`; the post-(14.22) reduction awaits Corollary 24.56), Theorem 14.51, Corollaries 14.52–14.53, and Example 14.54 are formalized, leaving the other remaining Chapter 13–14 items listed
under Stage 8. A numbered index of formalized Kuhlmann results is in
[`docs/kuhlmann-index.md`](docs/kuhlmann-index.md). Known differences from the book are listed in
[`docs/kuhlmann-differences.md`](docs/kuhlmann-differences.md). Independent
challenge statements for the flagship results are reviewed as described in
[`docs/statement-review.md`](docs/statement-review.md).

Two rules hold for every stage.

- Everything is built on Mathlib's `ValuativeRel` / `ValuativeExtension` /
  `ValueGroupWithZero` API at the pin (Lean `v4.36.0-rc1`, Mathlib
  `7bb03b4c5313d552989ba5b1c6d3f0f436f65d73`). Nothing imports or restates
  Tau Ceti declarations. Where a Tau Ceti result covers a special case (for
  example `TauCeti.ramificationIndex_mul_inertiaDegree` for nonarchimedean local
  fields), the statement here is proved from Mathlib alone, in greater
  generality, and the overlap is noted rather than imported.
- Each stage builds on the pin, has no `sorry`, adds no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`, and leaves existing
  statements unchanged.

Declaration names follow the Mathlib-consistent names introduced in #5
(see "Naming and notation").

[`docs/ROADMAP_NODE.md`](docs/ROADMAP_NODE.md) remains the contract for Stage 1 (the
Tau Ceti node draft). Its scope boundary is the boundary of Stage 1; the
stages below are the work beyond it.

Paths below are relative to the Mathlib checkout at the pin. "Not found" means
a search of that checkout found no declaration with the stated content; it is
not a claim that the result is absent from every branch or open PR.

Difficulty: **S** (a few hundred lines), **M** (one substantial file),
**L** (several files, new API), **XL** (a project of its own).

## Overview

| Stage | Content | Status | Difficulty |
| --- | --- | --- | --- |
| 1 | `e`, `f`, towers, fundamental inequality; Artin–Schreier defect example for every prime | done | — |
| 2 | Contrast example `ℚ_p(√p)`: `e = 2`, `f = 1`, `e f = [L:K]` | done | M |
| 3 | Defectless equality `e f = [L:K]` over complete discretely valued fields | done (equality) | L |
| 4 | Henselian valued fields: uniqueness of extension, henselization, two henselian valuations, core & henselian part (Kuhlmann §7.8, Ch. 9 incl. §§9.13–9.14: Thm 9.44, Cor 9.45, Lemmas 9.46–9.49) | done (4A–4D + §§9.13–9.14) | XL |
| 5 | Ostrowski's sum `∑ eᵢ fᵢ ≤ [L:K]` over all extensions (Kuhlmann §7.9) | done | L |
| 6 | Defect: definition, defectless extensions and fields, Lemma of Ostrowski (Kuhlmann Ch. 11) | 6A–6D done through 11.12, 11.17–11.25 (incl. 11.19 approximation types), and 11.78–11.79; 11.5 open | L–XL |
| 7 | Ramification theory: decomposition, inertia, ramification fields (Kuhlmann Ch. 7) | 7A done; 7B done | XL |
| 8 | Tame and purely wild extensions, tame fields, and defectless / maximal fields (Kuhlmann Ch. 13–14) | Ch. 13 largely in place, with listed §13.6 and §13.9–13.11 gaps; Ch. 14 includes §§14.1–14.12 (Examples 14.30–14.35 complete), Theorem 14.47, Corollary 14.48, Theorem 14.49, Examples 14.50 (both `ℂ|ℝ` and composite `ℂ((t))|ℝ((t))` nontrivial-henselian-part variant in residue char 0 and mixed char `p`; post-(14.22) reduction awaits Corollary 24.56), Theorem 14.51, Corollaries 14.52–14.53, and Example 14.54 | XL |
| 9 | Upstreaming to Mathlib | steps 1–3 prepared in-repo; bump assessed | — |

## Stage 1: the fundamental inequality (done)

- **Statement.** For a finite `ValuativeExtension K L` of fields,
  `ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L`
  (`ramificationIdx_mul_inertiaDeg_le_finrank`, alias `fundamental_inequality`;
  Kuhlmann, Lemma 6.13), with both invariants positive, multiplicative in
  towers (Lemma 6.16), and `e = f = 1` exactly for immediate extensions.
- **Where.** `ValuationTheory.lean`; contract in `docs/ROADMAP_NODE.md`.
- **Examples.** `Examples/ArtinSchreierDefect/` proves, for every prime `p`,
  that `X^p - X - t⁻¹` over the perfect hull of `𝔽_p((t))` gives an extension
  with `[L:K] = p`, a unique extension of the valuation, and `e = f = 1`: a
  defect extension with Ostrowski sum `1 < p`.
- **Bridge.** `Examples/Bridge/Completeness.lean` has
  `ValuativeRel.IsRankLeOne.of_finiteDimensional`,
  `ValuativeRel.IsNontrivial.of_valuativeExtension`,
  `unique_valuativeRel_of_complete` (over a complete nonarchimedean normed base,
  a compatible rank-at-most-one relation is the one given by the spectral norm),
  and Ostrowski-sum helpers for the unique-extension case (`Extensions`,
  `extensionWeight`, `sum_le_finrank_of_unique`).
- **Mathlib used.** `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean`
  (`ValuativeRel`, `ValuativeExtension`, `ValueGroupWithZero`,
  `mapValueGroupWithZero`, `mapValueGroupWithZero_strictMono`, `IsRankLeOne`,
  `IsNontrivial`, `IsDiscrete`), `Mathlib/RingTheory/Valuation/Extension.lean`
  (`Valuation.HasExtension`), `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`
  (`spectralNorm_unique_field_norm_ext`), `Mathlib/RingTheory/Valuation/RankOne.lean`.

## Stage 2: the contrast example `ℚ_p(√p)` (done)

- **Statement.** For `L = ℚ_p(√p)`, i.e. `ℚ_[p]` adjoined a root of `X² - p`,
  with the valuation extending the `p`-adic one: `[L:K] = 2`, `e = 2`, `f = 1`,
  so `e f = [L:K]` and the extension has no defect.
- **Proof plan.** Irreducibility of `X² - p` from Eisenstein at `p`. The
  extended valuation is unique (Stage 1 bridge, via the spectral norm). Then
  `v(√p)² = v(p)` and `v(p)` generates `v(ℚ_pˣ)`, so `v(√p)` is not in the image
  and `e ≥ 2`. The fundamental inequality gives `e f ≤ 2`, hence `e = 2` and
  `f = 1`. No general equality theorem is imported or used.
- **Mathlib found.** `Mathlib/NumberTheory/Padics/ValuativeRel.lean`
  (`ValuativeRel`-compatible `ℚ_[p]` with `IsNontrivial`, `IsRankLeOne`,
  `IsValuativeTopology`), and `IsNonarchimedeanLocalField ℚ_[p]` in
  `Mathlib/NumberTheory/Padics/LocalField.lean`; `Polynomial.IsEisensteinAt.irreducible` in
  `Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean`;
  `Mathlib/RingTheory/Polynomial/Eisenstein/Criterion.lean`
  (`irreducible_of_eisenstein_criterion`); `IsDiscreteValuationRing ℤ_[p]` in
  `Mathlib/NumberTheory/Padics/PadicIntegers.lean`.
- **Implemented.** `Examples/PadicSqrtP/` builds the spectral `ValuativeRel`,
  proves uniqueness, and computes the two invariants from the fundamental
  inequality without a general equality theorem.
- **Difficulty.** M. Offered by Demetrios Chiuratto Agourakis.
- **Role.** First instance of Stage 3, and a test case that the Stage 3
  statement must reproduce.

## Stage 3: the defectless equality over complete discretely valued fields (done: equality)

- **Statement.** If `K` is complete for a discrete (rank-one, `IsDiscrete`)
  valuation and `L/K` is finite, then
  `ramificationIdx K L * inertiaDeg K L = Module.finrank K L`.
  No separability, local compactness, or finite residue field is assumed.
- **Proof plan.** The completeness argument of Serre, *Local Fields*,
  Ch. II §2: with `π` a
  uniformizer of `L` and `u₁, …, u_f` lifting a residue basis, the products
  `uⱼ πⁱ` (`0 ≤ i < e`) are linearly independent (Stage 1, Lemma 6.12) and span
  `𝒪[L]` over `𝒪[K]` by successive approximation, which uses completeness of
  `K`. Steps:
  1. The extension of the valuation to `L` is unique, and `L` is complete
     (Stage 1 bridge; spectral norm).
  2. `IsDiscrete K` and finite index give `IsDiscrete L`.
  3. Spanning by successive approximation, giving the equality.
  4. Bridge lemma: when `𝒪[K]` and `𝒪[L]` are DVRs, `ramificationIdx K L` and
     `inertiaDeg K L` agree with `Ideal.ramificationIdx` and
     `Ideal.inertiaDeg` of the maximal ideals. This connects the valuative and
     ideal-theoretic APIs.
- **Implemented.** The equality is proved in
  `ValuationTheory/DiscreteComplete.lean`
  (`ramificationIdx_mul_inertiaDeg_eq_finrank`), by successive approximation
  over `K` without steps 1 and 2; `Examples/PadicSqrtP/Stage3.lean` checks it
  on `ℚ_p(√p)`. The bridge lemmas of step 4 (`inertiaDeg_eq_ideal_inertiaDeg`
  in arbitrary rank, and `ramificationIdx_eq_ideal_ramificationIdx` in the DVR
  case) are now implemented in `ValuationTheory/Ostrowski/IdealBridge.lean`
  and `ValuationTheory/Ostrowski/Equality.lean`.
- **Mathlib found.**
  - `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`:
    `spectralNorm_unique_field_norm_ext`, `spectralNorm_extends`, and the
    `completeSpace` instance for a finite-dimensional extension.
  - `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`:
    `FiniteDimensional.complete`.
  - `Mathlib/RingTheory/Valuation/Discrete/Basic.lean`:
    `Valuation.valuationSubring_isDiscreteValuationRing` (needs a cyclic value
    group); `Mathlib/RingTheory/Valuation/DiscreteValuativeRel.lean`.
  - `Mathlib/NumberTheory/LocalField/Basic.lean`: `IsNonarchimedeanLocalField`,
    with instances `IsDiscreteValuationRing 𝒪[K]`, `ValuativeRel.IsDiscrete K`,
    `CompleteSpace K`, `IsAdicComplete 𝓂[K] 𝒪[K]`, and
    `valueGroupWithZeroIsoInt`. Stage 3 specializes to local fields through
    these instances.
  - `Mathlib/RingTheory/RamificationInertia/Ramification.lean`
    (`Ideal.ramificationIdx`), `.../Inertia.lean` (`Ideal.inertiaDeg`),
    `.../Basic.lean` (`Ideal.sum_ramification_inertia_eq_finrank`: for
    `S` finite flat over a domain `R`, `∑ e f = finrank R S`).
  - `Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean`:
    `IsIntegralClosure.finite` and `IsIntegralClosure.isDedekindDomain`.
- **Missing.** Finiteness of `𝒪[L]` over `𝒪[K]` for an inseparable `L/K`:
  `IsIntegralClosure.finite` assumes `Algebra.IsSeparable K L`. The direct
  approximation argument avoids this. The alternative route through
  `Ideal.sum_ramification_inertia_eq_finrank` needs `Module.Finite 𝒪[K] 𝒪[L]`,
  so it covers only the separable case unless that finiteness is proved
  separately.
- **Difficulty.** L.
- **Overlap.** For local fields this is the statement of
  `TauCeti.ramificationIndex_mul_inertiaDegree`. The result here is proved from
  Mathlib alone and is more general; the comparison is a note, not a lemma.

## Kuhlmann as the guiding reference for Stages 4–8

From Stage 4 on, the order of definitions and proofs follows Kuhlmann's
*Valuation Theory*, the source already used for Lemmas 6.12, 6.13 and 6.16.
The long-term target is the theory of the defect and of tame extensions
(Kuhlmann, Chapters 11 and 13).

Chapter, section and result numbers below were checked against the chapter
files on <https://www.fvkuhlmann.de/Fvkbook.htm> (versions of July 14, 2011,
the ones linked there today). Formalized numbered results, with Lean names and
files, are listed in [`docs/kuhlmann-index.md`](docs/kuhlmann-index.md). The
author warns that numbering in the draft is not final, so every citation names
the result as well as its number. The book's public table of contents
(chapters used here):

| Chapter | Title | Used in |
| --- | --- | --- |
| 6 | Valued field extensions | Stages 1 and 8 |
| 7 | Ramification theory | Stages 4, 5, 7 |
| 8 | Approximation types, maximal immediate extensions | Stage 8 (§§8.1–8.7: Lemmas 8.1–8.7, Prop 8.11, Lemmas 8.12–8.13, Theorems 8.17–8.19, 8.22, 8.24–8.28, Corollary 8.25) |
| 9 | Hensel's Lemma | Stages 4 and 8 |
| 11 | Defect | Stages 6 and 8 |
| 13 | The tame and the wild valuation theory | Stage 8 |
| 14 | Extremality, maximality, and defectless fields | Stage 8 |

Kuhlmann defines the defect through the henselization (§11.1) and proves
Ostrowski's sum by passing to henselizations (§7.9). So henselian fields come
first in the order below.

## Stage 4: henselian valued fields (done: 4A–4D)

Stage 4A defines `ValuativeRel.IsHenselian` through `HenselianLocalRing 𝒪[K]`.
`ValuationTheory/Henselian/Complete.lean` identifies the maximal-ideal-adic
topology with the valuation topology on the ring of integers in the discrete,
rank-at-most-one case. It deduces henselianity when the field is complete,
including for the trivial valuation. `PadicSqrtP.isHenselian` applies this to
`ℚ_[p]` for each prime `p`.

Stage 4B (complete) establishes the valuation-extension API: restriction
(`ValuationTheory/Comap.lean`), the valuation-subring criterion
(`ValuationTheory/ValuationSubring.lean`), existence of extensions
(`ValuationTheory/ExtensionExistence.lean`), the equivariant dictionary
(`ValuationTheory/ExtensionDictionary.lean`: `ValuativeRel.valuationSubringEquiv`,
`ValuativeRel.extensions`, `ValuationSubring.lyingOver`, `ValuativeRel.extensionsEquivLyingOver`,
`Nonempty` instances, the Galois actions on both sides, equivariance, and the
decomposition-subgroup characterization `ValuativeRel.mem_decompositionSubgroup_iff`),
and conjugacy (`ValuationTheory/Conjugacy.lean`: center determination and
incomparability for algebraic extensions — Kuhlmann, Lemma 6.50 and Corollary 6.59;
uniqueness for purely inseparable extensions — Corollary 6.57; and Galois conjugacy
for normal extensions of arbitrary degree — Theorem 6.52, both for `ValuationSubring.lyingOver`
and `ValuativeRel.extensions`).

Stage 4C (complete) proves the equivalence of Hensel's Lemma (`ValuativeRel.IsHenselian`,
i.e. `HenselianLocalRing 𝒪[K]`) with unique extension of the valuation to every algebraic
extension (`ValuativeRel.HasUniqueExtensions`) for valuations of arbitrary rank and in all
characteristics:
- `ValuationTheory/Henselian/Decomposition.lean`: the decomposition-group criterion for
  uniqueness in arbitrary normal extensions (`Subsingleton (A.lyingOver L)` and
  `Subsingleton (ValuativeRel.extensions K L)` iff `decompositionSubgroup K = ⊤`, equivalently
  `∀ σ, ValuativeRel.comap σ = w`; Kuhlmann, §7.1, (7.1), Remark 7.1, and Theorem 6.52).
- `ValuationTheory/Henselian/UniqueExtension.lean`: `ValuativeRel.HasUniqueExtensions`,
  reduction to `AlgebraicClosure K` and to finite Galois extensions, stability under algebraic
  extensions, the separably closed case (Kuhlmann, Lemma 7.33), the embedding characterization
  (Lemma 7.34), and both directions of `ValuativeRel.isHenselian_iff_hasUniqueExtensions`
  (Kuhlmann, Theorem 9.1(3)/(4)), yielding `IsHenselian.subsingleton_extensions`,
  `IsHenselian.of_isSepClosed`, and `IsHenselian.of_algebraic` in full universe generality.
- `Examples/UniqueExtension.lean` exercises these results on purely inseparable extensions,
  `AlgebraicClosure K`, and algebraic extensions of `ℚ_[p]`.

Stage 4D (complete) develops the decomposition field and henselization for valuations of
arbitrary rank and in all characteristics:
- `ValuationTheory/Henselian/DecompositionField.lean` and
  `ValuationTheory/Henselian/DecompositionFieldProps.lean`: Krull-topology closedness of the
  decomposition subgroup (Kuhlmann, Theorem 7.2(a)), the decomposition field
  `ValuationSubring.decompositionField` / `ValuativeRel.decompositionField` inside
  `separableClosure K L` for arbitrary normal algebraic extensions `L/K` (§7.1, (7.10)),
  conjugacy (Corollary 7.4), `Gal(L / Z) = G^d` (§7.1), Lemma 7.9(a)–(f), and restriction to
  normal subextensions (Lemma 7.10).
- `ValuationTheory/Henselian/Henselization.lean`: `ValuativeRel.henselization w` (the
  decomposition field `(K̃|K, w)^d` inside `AlgebraicClosure K`, §7.8) and the canonical bundled
  type `ValuativeRel.Henselization K`, henselianity and separability, conjugacy and unique
  isomorphism (Lemma 7.35), minimality and unique embeddings in `AlgebraicClosure K` (Lemma 7.36),
  `IsHenselian K ↔ henselization w = ⊥` (Corollary 7.37), and `(E, w)^h = E ⊔ K^h`
  (Corollary 7.40).
- `ValuationTheory/Henselian/UniversalProperty.lean` and
  `ValuationTheory/Henselian/IsHenselization.lean`: relative separable closure in any
  henselian extension is henselian (Corollary 7.38), the universe-polymorphic predicate
  `ValuativeRel.IsHenselization`, its equivalence with isomorphism to `(K̃|K, w)^d`, the full
  universe-polymorphic universal property into arbitrary henselian valuative extensions
  (Theorem 7.39), uniqueness up to unique valuation-preserving `K`-isomorphism, and the converse
  characterization `IsHenselization.of_universal`.
- `ValuationTheory/Henselian/Approximation.lean`,
  `ValuationTheory/Henselian/ImmediateFinite.lean`, and
  `ValuationTheory/Henselian/Immediate.lean`: simultaneous residue approximation on the
  integral closure (Lemma 6.60), unique root-value lemma (Lemma 5.6(d)), immediacy of the
  decomposition field for finite and arbitrary-degree normal extensions via Ax's argument
  (Lemma 7.12, Remark 7.43), and immediacy of every henselization (Theorem 7.42).
- `Examples/Henselization.lean` exercises Corollary 7.37, Theorem 7.39 (on `ℚ ↪ ℚ_[p]`),
  Theorem 7.42, and uniqueness up to unique isomorphism.

- **Statement.** Kuhlmann calls `K` henselian when the valuation extends
  uniquely to every algebraic extension (§7.8; Lemma 7.33 reduces this to finite
  Galois extensions). The target equivalence is with `𝒪[K]` being a henselian
  local ring. The henselization `Kʰ` is the decomposition field of `K̃/K`, and
  it is an immediate separable algebraic extension (Theorem 7.42). Complete
  rank-one fields are henselian.
- **Kuhlmann.** §7.8 "Henselian fields and henselizations"; Chapter 9
  "Hensel's Lemma", §9.1 "Equivalent forms of Hensel's Lemma", §9.2 "Henselian
  fields".
- **Mathlib found.**
  - `Mathlib/RingTheory/Henselian.lean`: `HenselianRing`, `HenselianLocalRing`,
    `HenselianLocalRing.TFAE`, `IsAdicComplete.henselianRing`.
  - `Mathlib/NumberTheory/Padics/Hensel.lean`: `hensels_lemma` for `ℤ_[p]`.
  - `Mathlib/Analysis/Normed/Field/Krasner.lean`: `IsKrasner`,
    `IsKrasner.of_completeSpace_of_normal`.
  - `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`: uniqueness of the
    extended norm over a complete base (already used in Stage 1's bridge).
  - `Mathlib/RingTheory/Valuation/RamificationGroup.lean`:
    `ValuationSubring.decompositionSubgroup`, which Kuhlmann's construction of
    the henselization as a decomposition field needs.
- **Remaining.** None (Stages 4A–4D are complete; Stage 5 is next).
- **Difficulty.** XL for the full stage.

## Stage 5: Ostrowski's sum over all extensions (done)

Stage 5 is complete for valuations of arbitrary rank, in all characteristics, and in full universe
generality (`K : Type u`, `L : Type v`), following Kuhlmann §7.9 and bridging to Mathlib's
ideal-theoretic API for the DVR equality case:

- `ValuationTheory/Ostrowski/Finite.lean`: surjectivity of restriction in towers
  (`ValuationSubring.restrictLyingOver_surjective`), finiteness of `A.lyingOver L` and
  `ValuativeRel.extensions K L` for finite extensions `L/K` (`ValuationSubring.instFiniteLyingOver`,
  `ValuativeRel.instFiniteExtensions`), and transport equivalences along `L ≃ₐ[K] L'`
  (`ValuationSubring.lyingOverEquivOfAlgEquiv`, `ValuativeRel.extensionsEquivOfAlgEquiv`).
- `ValuationTheory/Ostrowski/Invariants.lean`: invariance of `ramificationIdx` and
  `inertiaDeg` under valuation-preserving `K`-algebra equivalences and immediate diamonds,
  per-extension wrappers `ValuativeRel.extensionRamificationIdx` and
  `ValuativeRel.extensionInertiaDeg` reusing Stage 1's definitions, and constancy of `e` and `f`
  across all extensions in a normal extension (Kuhlmann, Corollary 6.55).
- `ValuationTheory/Ostrowski/DoubleCoset.lean` and
  `ValuationTheory/Ostrowski/LocalDegree.lean`: Kuhlmann's Lemma 7.46 (double cosets
  `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)`, finiteness, compositum degree sums (7.23) for separable
  `L/K` and (7.22) with `q_i = 1` for separable `K'/K` via `IntermediateField.LinearDisjoint`) and
  Lemma 7.47 (bijection `ValuativeRel.doubleCosetEquivExtensions` with `extensions K L` and local
  henselization identification `finrank_henselization_sup_eq`).
- `ValuationTheory/Ostrowski/Sum.lean`: Kuhlmann's Corollary 7.48
  (`ValuativeRel.sum_localDegree_eq_finrank`, equation (7.24)), the local inequality (7.25)
  combining Stage 1's fundamental inequality on `L^{h(v)} / K^{h(v)}` with Stage 4D immediacy
  (Theorem 7.42), Theorem 7.49 (`sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`
  and `Fintype`-free `finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`,
  equation (7.26)), the cardinality bounds `ValuativeRel.natCard_extensions_le_finrank` and
  `ValuationSubring.natCard_lyingOver_le_finrank` (Corollary 6.56), Corollary 7.50
  (`ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank`, equation (7.27)), and the
  unique-extension specialization (7.28).
- `ValuationTheory/Ostrowski/IdealBridge.lean` and
  `ValuationTheory/Ostrowski/Equality.lean`: localization at the center
  (`ValuationSubring.isLocalization_atPrime_idealOfLyingOver`, from Lemma 6.50), the bijection
  with primes of `integralClosure A L` (`ValuationSubring.lyingOverEquivPrimesOver`, Lemma 6.58),
  the bridge lemmas `ValuativeExtension.inertiaDeg_eq_ideal_inertiaDeg` (arbitrary rank) and
  `ValuativeExtension.ramificationIdx_eq_ideal_ramificationIdx` (DVR), and DVR Ostrowski equality
  (`sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank`, separable corollary
  `sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank_of_isSeparable`, and `finsum`
  variant) via Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`.
- `Examples/Ostrowski.lean` exercises the arbitrary-rank inequality, Corollary 7.50, strict
  inequality `1 < p` on the Artin–Schreier defect family, equality `2 = 2` on `ℚ_[p](√p)`, and
  the general separable DVR equality.

- **Remaining / gaps.** Lemma 7.46(b) with general inseparable `K'/K` (exact factors `q_i` in
  (7.22)) and Lemma 7.46(d) (irreducible factorization over separable `K'`) were not needed for
  Theorem 7.49 and remain optional; arbitrary-rank weak approximation (the alternative route
  without henselizations) is likewise not needed.

## Stage 6: the defect (6A–6D done through 11.12, 11.17–11.25, and 11.78–11.79)

Stage 6A is complete for valuations of arbitrary rank, in all characteristics, and in full universe
generality (`IsDefectlessIn` and `IsDefectless` for `K : Type u`, `L : Type v`; `defect` for
intermediate fields of `AlgebraicClosure K / K`):

- `ValuationTheory/Defect/Basic.lean`: rational-valued defect `ValuativeRel.defect`
  (Kuhlmann, §11.1, equation (11.1)), independence of the chosen extension to `AlgebraicClosure K`
  (`defect_eq_of_comap_eq`), `defect_pos`, `one_le_defect` (from (7.25)),
  `localDegree_eq_defect_mul`, `defect_eq_one_iff`, equation (11.2)
  (`sum_defect_mul_eq_finrank`, `finsum_defect_mul_eq_finrank`), Lemma 11.1
  (`localDegree_eq_finrank_of_subsingleton`, `defect_eq_finrank_div_of_subsingleton`,
  `defect_eq_finrank_div_of_isHenselian`, `defect_mul_eq_finrank_of_subsingleton`), Lemma 11.3
  (`localDegree_eq_finrank_sup_of_normal`, `localDegree_eq_of_normal`, `defect_eq_of_normal`,
  `finrank_eq_defect_mul_of_normal`, equation (11.4)), invariance under `K`-algebra equivalences
  (`localDegree_extensionsEquivOfAlgEquiv`, `defect_extensionsEquivOfAlgEquiv`; cf. Lemma 11.2),
  and `localDegree_bot` / `defect_bot`.
- `ValuationTheory/Defect/Defectless.lean`: `ValuativeRel.IsDefectlessIn` (Kuhlmann, §11.2,
  fundamental equality `∑ᶠ w, e(w) * f(w) = [L : K]`), `isDefectlessIn_iff_sum_eq_finrank`,
  `isDefectlessIn_congr`, `isDefectlessIn_iff_forall_defect_eq_one`, Corollary 11.13
  (`isDefectlessIn_iff_defect_eq_one_of_normal`,
  `isDefectlessIn_iff_defect_eq_one_of_subsingleton`,
  `isDefectlessIn_iff_defect_eq_one_of_isHenselian`), Type-general unique-extension and normal
  specializations, finite Corollary 11.7 (`finrank_eq_one_of_isImmediate_of_isDefectlessIn`), and
  known defectless cases (`isDefectlessIn_self`, `isDefectlessIn_bot`, DVR cases
  `isDefectlessIn_of_isDiscreteValuationRing` /
  `isDefectlessIn_of_isDiscreteValuationRing_of_isSeparable`, and complete-discrete
  `isDefectlessIn_of_completeSpace_of_isDiscrete`).
- `ValuationTheory/Defect/Tower.lean`: extension restriction and fiber equivalence
  (`restrictExtension`, `extensionsEquivSigma`, `restrictExtension_surjective`), tower
  factorization of Ostrowski's sum, **Lemma 11.6** transitivity (`isDefectlessIn_tower_iff`,
  `IsDefectlessIn.of_tower`, `IsDefectlessIn.tower_top`, `IsDefectlessIn.trans`), **Lemma 11.4**
  multiplicativity of the defect in towers in the unique-extension and henselian cases
  (`defect_tower_of_subsingleton`, `defect_tower_of_isHenselian`), defectless-field class
  `ValuativeRel.IsDefectless` (§11.2) with universe-polymorphic `IsDefectless.isDefectlessIn`,
  **Corollary 11.8** (`isDefectless_iff_forall_normal`,
  `isDefectless_iff_forall_normal_defect_eq_one`), **Lemma 11.9(a)** forward direction
  (`IsDefectless.of_finiteDimensional`), and `IsDefectless.of_completeSpace_of_isDiscrete`.
- `Examples/Defect.lean`: verifies `¬ IsDefectlessIn`, `¬ IsDefectless`, and `d = p > 1` on the
  Artin–Schreier defect family for every prime `p`, and `IsDefectlessIn`, `IsDefectless`, `d = 1`
  on `ℚ_[p](√p)` / `ℚ_[p]`, plus separable DVR tower transitivity.

- **Stage 6B (landed):**
  - `ValuationTheory/Defect/OstrowskiLemma.lean`: `ValuativeExtension.ringExpChar_residueField_eq`,
    `ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian_of_normal`, and
    `ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian` (**Kuhlmann, Lemma 11.17**,
    henselian Type-level core: `[L : K] = p ^ n * e(L/K) * f(L/K)` in full universe generality,
    proved via the ramification field `V` in the normal case and normal closure in general).
  - `ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`:
    `ValuativeRel.exists_localDegree_eq_pow_mul`, `ValuativeRel.exists_defect_eq_pow`
    (**Kuhlmann, Lemma 11.17**, defect form: `d(L/K, v) = p ^ n` for finite
    `L : IntermediateField K (AlgebraicClosure K)`), and the h-finite forms
    `exists_localDegree_eq_pow_mul_of_pos_localDegree`, `exists_defect_eq_pow_of_pos_localDegree`,
    `exists_defect_eq_natCast_of_pos_localDegree` (`0 < localDegree L v`),
    `ValuativeRel.exists_defect_eq_natCast`,
    `ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal` (**Corollary 11.18**, finite
    normal case), `ValuativeExtension.exists_finrank_eq_pow_of_isImmediate_of_isHenselian`
    (**Corollary 11.19**, finite case), and
    `ValuativeRel.isDefectlessIn_of_prime_finrank_of_not_isImmediate_of_isHenselian` /
    `ValuativeRel.isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal`
    (**Corollary 11.20**).
  - `ValuationTheory/Defect/ResidueCharZero.lean`:
    `ValuativeRel.defect_eq_one_of_charZero_residueField`,
    `ValuativeRel.IsDefectless.of_charZero_residueField` (**Kuhlmann, Theorem 11.23**: every
    valued field of residue characteristic zero is defectless),
    `ValuativeRel.isDefectlessIn_of_charZero_residueField`,
    `ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian`, and
    `ValuativeExtension.ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_charZero_of_normal`.
- **Stage 6C (landed, rest of chapter 11, partial):**
  - `ValuationTheory/Defect/RamificationDefect.lean` (**Kuhlmann, Lemma 11.21**):
    Type-level `ValuativeExtension.finrank_div_eq_decompositionField`,
    `finrank_div_eq_inertiaField`, `finrank_div_eq_ramificationField` (the ratio
    `[L : X] / (e * f)` is the same for `X = K, Z, T, V`), and the literal defect forms
    `ValuativeRel.defect_eq_defect_decompositionField`, `defect_eq_defect_inertiaField`,
    `defect_eq_defect_ramificationField` for finite normal `L ≤ K̃`.
  - `ValuationTheory/Defect/RamificationDefectless.lean` (**Kuhlmann, Lemma 11.22**):
    `ValuativeExtension.isDefectlessIn_of_decompositionField_le_of_le_ramificationField`,
    `finrank_eq_mul_of_decompositionField_le_of_le_ramificationField` (Type form, assumes
    `Z ≤ K₀`, i.e. works above the decomposition field instead of passing to `K₀^h`), and
    `ValuativeRel.defect_eq_one_of_le_ramificationField` (defect form, `K₀ = K`, finite
    `L ≤ (K̃|K)^r`). The general `K ⊆ K₀ ⊆ K₁ ⊆ (Ω|K)^r` defect form is not yet stated.
  - `ValuationTheory/Defect/ResidueCharZeroClosed.lean`: **Corollary 11.24**
    (`ValuativeRel.isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian`,
    `isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible`,
    `isAlgClosed_henselization_of_charZero_residueField_of_divisible`), helper
    `ValuativeExtension.mapValueGroupWithZero_surjective_of_divisible_of_{finite,algebraic}`,
    and **Lemma 11.25** (`ValuativeExtension.inertiaGroup_eq_bot_of_charZero_of_isHenselian_of_surjective`,
    `galEquivResidueGal_of_charZero_of_isHenselian` for normal algebraic `L/K` with `vL = vK`,
    `absoluteGalEquivResidueGal_of_charZero_of_divisible_of_isHenselian`, stated with
    `AlgebraicClosure` automorphisms, which equal the absolute Galois groups in characteristic 0).
- **Stage 6D (landed, partial):**
  - `ValuationTheory/Defect/DefectTowerGeneral.lean` (**Kuhlmann, Lemma 11.4**, general
    case, and **Corollary 11.14**): `ValuativeRel.localDegree_tower`, `localDegree_pos_tower_iff`,
    `defect_tower` (`d(L|K) = d(L|E) * d(E|K)` for `K ≤ E ≤ L ≤ K̃`, no unique-extension or
    henselian hypothesis; `L` over `E` is moved into `AlgebraicClosure E` by an explicit
    `E`-algebra equivalence), `defect_eq_one_tower_iff`, `defect_eq_one_of_le`, and
    `exists_algEquiv_intermediateField_extensions` (such a transport always exists).
  - `ValuationTheory/Defect/HenselizationFinite.lean` (the part of **Lemma 24.37** used
    in Lemma 11.11): `ValuativeRel.exists_finiteDimensional_le_and_le_sup`,
    `exists_finiteDimensional_normal_le_and_le_sup`,
    `exists_finiteDimensional_normal_le_and_le_sup_henselization`,
    `exists_finiteDimensional_normal_le_sup_henselization`,
    `exists_finiteDimensional_le_sup_henselization` (every finite `E'|K^h` inside `K̃` lies in
    `E.K^h` for a finite, optionally normal, `E|K`).
  - `ValuationTheory/Defect/HenselizationDefectless.lean` (**Kuhlmann, Lemmas 11.10–11.11,
    Theorem 11.12**): `IsDefectless.of_ringEquiv`, `isDefectless_congr_ringEquiv`,
    `isDefectless_iff_forall_defect_eq_one`,
    `isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal`,
    `forall_isDefectlessIn_iff_henselization_sup_of_normal`,
    `isDefectless_iff_isDefectless_henselization`, `isDefectless_henselization_iff`, and
    `isDefectless_iff_of_isHenselization`. Separably defectless and inseparably defectless variants
    in Theorem 11.12 are not separate typeclasses; the normal form applies to `separableClosure`.
  - `ValuationTheory/Defect/DefectlessExtension.lean` (**Kuhlmann, Lemma 11.9**):
    `isDefectless_iff_isDefectlessIn_and_forall_isDefectless` (full (a), including the converse of
    `IsDefectless.of_finiteDimensional`), and Lemma 11.9(b) for a unique extension and for a normal
    extension.
  - `ValuationTheory/Defect/OstrowskiInfinite.lean` (**Corollaries 11.18–11.19**, beyond the
    finite normal case): `exists_finrank_eq_pow_mul_of_subsingleton` (finite, unique extension),
    `exists_finrank_eq_pow_mul_of_subsingleton_intermediate` and
    `exists_finrank_eq_pow_mul_natCard_of_normal_intermediate` (arbitrary algebraic degree, as the
    formula on finite subextensions, which is the data of Kuhlmann's supernatural-number identity;
    there is no `Supernatural` type at this Mathlib pin), and
    `exists_finrank_eq_pow_of_isImmediate_of_isHenselian_intermediate` (every finite subextension of
    an immediate algebraic extension of a henselian field has degree a power of `p`).
  - `ValuationTheory/Tame/Corollary11_19ApproxType.lean` (**Corollary 11.19**, approximation-type
    clause, and algebraically maximal characterization): `corollary11_19_assocMinPoly`,
    `corollary11_19_assocMinPoly_pos`, `corollary11_19_exists`,
    `isTrivial_of_isAlgebraicType_of_charZero_residueField`,
    `isTranscendentalType_of_isImmediateType_of_charZero_residueField`,
    `IsAlgebraicallyMaximal.isTrivial_of_isAlgebraicType`,
    `IsAlgebraicallyMaximal.isTranscendentalType_of_isImmediateType`, and
    `isAlgebraicallyMaximal_iff_forall_isTrivial_of_isAlgebraicType`.
- **Remaining Stage 6 gaps:**
  - Lemma 11.5 (vector-space defect): out of scope. Kuhlmann calls the proof difficult
    ([GRE–MAT–POP1]).
  - Supernatural-number packaging of Corollary 11.18: the identity is proved on finite
    subextensions, not as one multiplication in a supernatural monoid.
  - Separably defectless and inseparably defectless fields in Theorem 11.12 are not separate
    typeclasses. An inseparably defectless henselization form is in
    `ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`.
  - Lemma 11.22: the general `K ⊆ K_0 ⊆ K_1 ⊆ (Ω|K)^r` defect form is not stated.
- **Kuhlmann.** Chapter 11: §11.1 "The (henselian) defect", §11.2 "Defectless
  extensions and defectless fields", §11.3 "The Lemma of Ostrowski", §11.4 "More about
  defectless fields", §11.5 "Examples for non-trivial defect".
- **Mathlib found.** `Module.finrank_mul_finrank`;
  `ValuationSubring.decompositionSubgroup` and
  `ValuationSubring.inertiaSubgroup` in
  `Mathlib/RingTheory/Valuation/RamificationGroup.lean`.
- **Missing.** Any notion of defect or defectless extension or field (no match
  for `defect`, `defectless` or `henselization` in the Mathlib tree).
- **Difficulty.** L–XL (Stages 6A–6D done through 11.12, 11.17–11.25, and 11.78–11.79;
  Lemma 11.5 remains open).

## Stage 7: ramification theory of valued fields (7A done; 7B done)

Stage 7A is complete in full generality for arbitrary-degree (not necessarily finite),
arbitrary-rank, arbitrary-characteristic normal algebraic valuative extensions `L/K` (separable
or inseparable):

- `ValuationTheory/Ramification/ResidueNormal.lean`: normality of the residue field
  extension (`ValuativeExtension.instNormalResidueField`) and conjugate lifting
  (`exists_algEquiv_residue_eq_of_aeval_minpoly`, `exists_algEquiv_residue_eq`; Kuhlmann,
  Lemma 6.61).
- `ValuationTheory/Ramification/Inertia.lean`: the reduction homomorphism
  `ValuativeExtension.residueAutHom` (§7.1, (7.2)), the inertia group
  `ValuationSubring.inertiaGroup` / `ValuativeRel.inertiaGroup` (mapping Mathlib's
  `ValuationSubring.inertiaSubgroup` into `L ≃ₐ[K] L`), kernel identification
  (`ker_residueAutHom`, `map_ker_residueAutHom`), valuation characterization
  (`ValuationSubring.mem_inertiaGroup_iff`, `ValuativeRel.mem_inertiaGroup_iff_valuation_lt`,
  `mem_inertiaGroup_iff_vlt`; (7.3)), `G^i ≤ G^d`, normality in `G^d`
  (`instNormalInertiaSubgroup`, `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`), Krull
  closedness (`isClosed_inertiaGroup`; Theorem 7.2(b)), and conjugacy (`inertiaGroup_smul`;
  Corollary 7.4).
- `ValuationTheory/Ramification/RamificationGroup.lean`: the ramification group
  `ValuationSubring.ramificationGroup` / `ValuativeRel.ramificationGroup`, the multiplicative
  pairing `ramificationPairingHom` and `ker_ramificationPairingHom` (§7.1, (7.4)–(7.6)),
  characterization `mem_ramificationGroup_iff` / `ValuativeRel.mem_ramificationGroup_iff_vlt`
  ((7.8)), `G^r ≤ G^i ≤ G^d`, normality in `G^d` and `G^i`
  (`instNormalRamificationGroupSubgroupOfDecomposition`,
  `instNormalRamificationGroupSubgroupOfInertia`), Krull closedness (`isClosed_ramificationGroup`;
  Theorem 7.2(c)), and conjugacy (`ramificationGroup_smul`; Corollary 7.4).
- `ValuationTheory/Ramification/FixedFields.lean`: inertia and ramification fields
  `ValuationSubring.inertiaField`, `ValuationSubring.ramificationField`,
  `ValuativeRel.inertiaField`, `ValuativeRel.ramificationField` inside `separableClosure K L`
  (§7.1, (7.10)), `Z ≤ T ≤ V` (`decompositionField_le_inertiaField`,
  `inertiaField_le_ramificationField`), conjugacy (`inertiaField_smul`, `ramificationField_smul`;
  Corollary 7.4), `fixingSubgroup_inertiaField` (`Gal(L/T) = G^i`) and
  `fixingSubgroup_ramificationField` (`Gal(L/V) = G^r`) for arbitrary normal algebraic `L/K`
  (§7.1), and Galoisness of `T/Z`, `V/Z`, `V/T` (`isGalois_inertiaField_over_decompositionField`,
  `isGalois_ramificationField_over_decompositionField`,
  `isGalois_ramificationField_over_inertiaField`; Lemma 7.6).
- `ValuationTheory/Ramification/Functorial.lean`: intermediate-field intersections and
  compositum identities for `G^d`, `G^i`, `G^r` and `Z`, `T`, `V`
  (`map_decompositionSubgroup_intermediateField`, `map_inertiaGroup_intermediateField`,
  `map_ramificationGroup_intermediateField`, `decompositionField_intermediateField_restrictScalars`,
  `inertiaField_intermediateField_restrictScalars`,
  `ramificationField_intermediateField_restrictScalars`; Lemma 7.7), and normal-subextension
  inclusions (`map_restrictNormalHom_inertiaGroup_le`,
  `map_restrictNormalHom_ramificationGroup_le`, `lift_inertiaField_le_inf`,
  `lift_ramificationField_le_inf`; Corollary 7.8).
- `ValuationTheory/Ramification/ResidueSurjective.lean`: surjectivity of the reduction
  homomorphism onto `𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]` (`ValuativeExtension.residueAutHom_surjective`) and the
  quotient isomorphism `decompositionQuotientInertiaEquiv : G^d / G^i ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`
  (Theorem 7.13), plus exact restriction to normal subextensions
  (`ValuationSubring.map_restrictNormalHom_inertiaGroup`, `inertiaField_inf_eq_lift`,
  `ValuativeRel.inertiaField_inf_eq_lift`; Lemma 7.14).
- `ValuationTheory/Ramification/InertiaField.lean` and
  `ValuationTheory/Ramification/InertiaDegree.lean`: `inertiaFieldGalEquiv : (T ≃ₐ[Z] T) ≃*
  (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`, pure inseparability of `𝓀[L]/𝓀[T]`
  (`isPurelyInseparable_residueField_inertiaField`), equality of value groups `vT = vK`
  (`mapValueGroupWithZero_inertiaField_surjective`), identification of `𝓀[T]` with the relative
  separable closure of `𝓀[K]` in `𝓀[L]` (`isSeparable_residueField_inertiaField`,
  `fieldRange_residueField_inertiaField_eq_separableClosure`), and `[K₁ : K₀] = [𝓀[K₁] : 𝓀[K₀]]`
  and `e(K₁/K₀) = 1` for finite `Z ≤ K₀ ≤ K₁ ≤ T` (`finrank_eq_inertiaDeg_of_le_inertiaField`,
  `ramificationIdx_eq_one_of_le_inertiaField`; Theorem 7.13).
- `Examples/Ramification.lean`: worked checks on trivial extensions, `ℚ_[p](√p) / ℚ_[p]`, the
  Artin–Schreier defect family, and general normal algebraic extensions.

Stage 7B (§7.5, the ramification field) is complete in full arbitrary-degree (normal algebraic),
arbitrary-rank, arbitrary-characteristic generality (with finite-degree specializations where
stated):

- `ValuationTheory/Ramification/ProPGroup.lean` and `ValueGroupPGroup.lean`: `IsPPrimeGroup`,
  `pPrimeDivisibleClosure`, `IsProPGroup`, `IsProPPrimeGroup` (defined via finite quotients by open
  normal subgroups), `isProPGroup_gal_iff_forall_finiteGalois`, and **Kuhlmann, Lemma 7.15**
  (`isPGroup_valueGroupQuotient_of_isProPGroup`,
  `isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar`; arbitrary-degree Galois
  pro-`p` or purely inseparable extensions).
- `ValuationTheory/Ramification/RamificationGroupP.lean` and `RamificationFieldP.lean`:
  **Kuhlmann, Theorem 7.16**
  (`isProPGroup_ramificationGroup`, `isProPGroup_gal_separableClosure_over_ramificationField`,
  `isPGroup_valueGroupQuotient_ramificationField`,
  `isPurelyInseparable_residueField_ramificationField` for arbitrary normal algebraic `L/K`;
  `isPGroup_ramificationGroup`, `exists_finrank_ramificationField_eq_pow` for finite normal `L/K`;
  `ramificationGroup_eq_bot_of_charZero`, `ramificationField_eq_top_of_charZero` for `[CharZero 𝓀[K]]`).
- `ValuationTheory/Ramification/RamificationTower.lean`: **Kuhlmann, Corollary 7.17**
  (`exists_tower_normal_finrank_eq_residueExpChar`,
  `exists_tower_artinSchreier_or_purelyInseparable` for finite subextensions `V ≤ K₀ ≤ K₁ ≤ L`).
- `ValuationTheory/Ramification/InertiaPairing.lean`, `RamificationPairing.lean` and
  `RamificationSylow.lean`:
  ramification character pairing `inertiaPairingHom`, `ramificationPairingVHom`, commutativity of
  `Gal(V/T) ≃* G^i/G^r` (`isMulCommutative_gal_ramificationField_over_inertiaField`), pro-`p'`
  property (`isProPPrimeGroup_gal_ramificationField_over_inertiaField`), and **Kuhlmann,
  Lemma 7.18** (`sylow_eq_ramificationGroup_of_finite` for finite normal `L/K`;
  `le_ramificationGroup_of_isProPGroup` for arbitrary normal algebraic `L/K`).
- `ValuationTheory/Ramification/TameFinite.lean`, `TameAbelian.lean`, `TameCore.lean` and
  `TameQuotient.lean`: **Kuhlmann,
  Theorem 7.19** (`residueField_ramificationField_surjective`, `residueFieldInertiaEquivRamification`,
  `isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField`,
  `valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure`,
  `ramificationPairingVEquiv : Gal(V/T) ≃* Hom(vV/vT, 𝓀[T]ˣ)`,
  `inertiaQuotientRamificationEquivHom : G^i/G^r ≃* Hom(vV/vT, 𝓀[T]ˣ)`,
  `finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension`,
  `mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one` for arbitrary normal algebraic `L/K`,
  plus `gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient` when `V/T` is finite).
- `ValuationTheory/Ramification/RamificationRestrict.lean`, `RamificationProPPrime.lean` and
  `RamificationSynopsis.lean`:
  **Kuhlmann, Lemma 7.20** (`ValuationSubring.map_restrictNormalHom_ramificationGroup`,
  `ValuationSubring.ramificationField_inf_eq_lift`, `ValuativeRel.ramificationField_inf_eq_lift`,
  arbitrary normal algebraic `L/K`) and **Kuhlmann, Corollaries 7.21–7.22**
  (`isProPPrimeGroup_gal_ramificationField_over_decompositionField`,
  `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`,
  `isDefectlessIn_of_le_ramificationField`,
  `natCard_extensions_eq_one_of_decompositionField_le`).
- `ValuationTheory/Ramification/Characters.lean` and `RestrictNormal.lean`: **Kuhlmann,
  Lemma 7.24** (`ramificationPairingLeftHom`, `ramificationPairingLeftHom_injective`),
  **Corollary 7.25** (`ramificationPairing_faithful_right`, `ramificationPairing_faithful_left`),
  and **Lemma 7.26** (`ValuationSubring.restrictToNormalSubfield`,
  `map_restrictToNormalSubfield_{decompositionSubgroup,inertiaGroup,ramificationGroup}_le`,
  `lift_{decompositionField,inertiaField,ramificationField}_le_restrictScalars_inf` in both
  `ValuationSubring` and `ValuativeRel` forms; arbitrary normal algebraic `L/K` and algebraic `L'/K'`).
- `Examples/RamificationField.lean`: trivial and residue-characteristic-zero checks plus generic
  instantiations of every landed §7.5 theorem.

- §7.7 Absolute ramification theory (complete: Theorem 7.27, Lemmas 7.28–7.32), for a henselian
  valued field `K` with the unique extension of the valuation to `AlgebraicClosure K`:
  - `ValuationTheory/Ramification/Absolute.lean`: `absoluteInertiaField`,
    `absoluteRamificationField` (inertia and ramification field of `AlgebraicClosure K / K`),
    **Kuhlmann, Theorem 7.27** a)–d) (`isGalois_absoluteInertiaField`,
    `isGalois_absoluteRamificationField`, `mapValueGroupWithZero_absoluteInertiaField_surjective`,
    `isSepClosed_residueField_absoluteInertiaField`, `absoluteInertiaFieldGalEquiv`,
    `valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure`,
    `residueFieldAbsoluteInertiaEquivRamification`,
    `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`,
    `isProPGroup_gal_separableClosure_over_absoluteRamificationField`), with Lemma 6.44 for
    algebraically closed valued fields as a helper.
  - `AbsoluteProps.lean`: **Lemma 7.28** (`L^i = L.K^i`, `L^r = L.K^r` for algebraic `L/K`),
    **Lemma 7.29** (separability, defectlessness, `[K₁ : K₀] = e f`, `e` prime to `p` below `K^r`),
    **Lemma 7.31** (`(L/K)^i = L ∩ K^i`, `(L/K)^r = L ∩ K^r` for normal `L`).
  - `AbsoluteImmediate.lean`: **Lemma 7.30** (`L^i = L.K^i`, `L^r = L.K^r` for immediate
    extensions of henselian fields).
  - `AbsoluteIntersectionHelpers.lean`, `AbsoluteIntersectionInertiaBasic.lean`,
    `AbsoluteIntersectionInertia.lean`, `AbsoluteIntersectionRamificationResidue.lean`,
    `AbsoluteIntersectionRamificationDegree.lean`, `AbsoluteIntersectionRamificationPGroup.lean`,
    and `AbsoluteIntersectionRamification.lean`: **Lemma 7.32(a)–(b)** for arbitrary algebraic `L/K`
    (`mapValueGroupWithZero_inf_absoluteInertiaField_surjective`,
    `isSeparable_residueField_inf_absoluteInertiaField`,
    `isPurelyInseparable_residueField_over_inf_absoluteInertiaField`,
    `fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure`,
    `residueField_inf_absoluteRamificationField_surjective`,
    `residueFieldInfAbsoluteInertiaEquivRamification`,
    `valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure`) and the finite
    specializations (`finrank_inf_absoluteInertiaField_eq_finSepDegree`,
    `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional`,
    `finrank_inf_absoluteRamificationField_over_inertia_eq`).

- **Remaining Stage 7B gaps (optional / non-essential).**
  - Remark 7.23 (explicit topological isomorphism / Pontryagin-type duality topology on
    `Hom(vV/vT, 𝓀[T]ˣ)`): skipped as non-essential; the algebraic isomorphism `ramificationPairingVEquiv`
    and faithfulness (Lemma 7.24, Corollary 7.25) are proved.
  - The optional "consequently" linear-disjointness corollaries of Lemma 7.32 are not separately
    stated.
- **Kuhlmann.** Chapter 7: §7.1 "Basic definitions", §7.2 "Functorial properties", §7.3 "The
  decomposition field" (Stage 4D), §7.4 "The inertia field" (Stage 7A), §7.5 "The ramification
  field" (Stage 7B, done), §7.7 "Absolute ramification theory" (Stage 7B, done: Theorem 7.27 and
  Lemmas 7.28–7.32).
- **Mathlib found.** `Mathlib/RingTheory/Valuation/RamificationGroup.lean`
  (`ValuationSubring.decompositionSubgroup`, `ValuationSubring.inertiaSubgroup`);
  `Mathlib/RingTheory/Invariant/Profinite.lean` (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`);
  `Mathlib/FieldTheory/Galois/`.
- **Difficulty.** L for Stage 7A (done); XL for Stage 7B (§7.5 done; §7.7 M–L).

## Stage 8: tame and purely wild extensions, tame fields, and Chapter 14 (Ch. 13 largely in place; Ch. 14 includes §§14.1–14.12 (Examples 14.30–14.35 complete), Theorem 14.47, Corollary 14.48, Theorem 14.49, the `ℂ|ℝ` examples of Examples 14.50 (composite variant follow-up; post-(14.22) out of scope pending Cor. 24.56), Theorem 14.51, Corollaries 14.52–14.53, and Example 14.54)

Stage 8A lands the definitions and the structure theorems that sit on the absolute ramification
field. The §13.9 definitions, Lemmas 13.33, 13.34 and 13.35 and Corollary 13.36 are in
`ValuationTheory/Tame/TameFields.lean`; algebraically maximal fields, Lemma 13.37
1)⇒2)⇒3)⇒4) and the forward half of Corollary 13.38 (tame ⇒ algebraically maximal and perfect)
are in `ValuationTheory/Tame/AlgebraicallyMaximal.lean`. Lemma 13.37 4)⇒1) (full 4-way TFAE) and Corollary 13.38 (full iff, defectlessness equivalence,
and maximal immediate algebraic extensions of `K^{1/p^∞}`) are now in
`ValuationTheory/Tame/TameCharacterization.lean`, and Corollary 13.39 (existence of tame
fields with prescribed `p`-divisible value group, perfect residue field, and cardinality
`max #Γ #k`; valuation-transcendence-basis clause awaits Chapter 6) is in
`ValuationTheory/Tame/TameFieldExists.lean`. Lemma 13.40 (`ValuationTheory/Tame/Lemma13_40.lean`, building on Lemma 9.26 in `ValuationTheory/Henselian/Lemma9_26.lean`), Corollary 13.41 (`ValuationTheory/Tame/Corollary13_41.lean`), and Corollary 13.42 (`ValuationTheory/Tame/Corollary13_42.lean`) complete §13.9 (aside from the valuation-transcendence-basis clause of Corollary 13.39). Kuhlmann §13.10
("Separably tame fields": definitions, Lemmas 13.43–13.44, Corollary 13.45, Lemma 13.46, Lemma 13.47 in `ValuationTheory/Tame/Lemma13_47.lean`, Lemma 13.48 in `ValuationTheory/Tame/Lemma13_48.lean`, Corollary 13.49 in `ValuationTheory/Tame/Corollary13_49.lean`, and Corollary 13.50 in `ValuationTheory/Tame/Corollary13_42.lean`) and
Lemma 13.6 are in `ValuationTheory/Tame/ArtinSchreierPurelyWild.lean` and
`ValuationTheory/Tame/SeparablyTame.lean`.

- `ValuationTheory/Tame/Defs.lean` (**Kuhlmann, §13.1**): `ValuativeRel.IsTame` via
  (TE1)–(TE3) on finite subextensions, `ValuativeRel.IsPurelyWild` via (PW1)–(PW2), and
  `ValuativeRel.IsUnramified` (`vL = vK`). Subextensions of tame extensions are tame; the trivial
  extension is tame, unramified, and purely wild; in residue characteristic zero every algebraic
  extension is tame (using Theorem 11.23). The characteristic exponent is `ringExpChar 𝓀[K]`,
  the residue characteristic exponent (the book's wording "of `K`" is read this way, matching
  Lemma 7.29).
- `ValuationTheory/Tame/Maximal.lean` (**Kuhlmann, Theorem 13.2**):
  `isTame_absoluteRamificationField`, `le_absoluteRamificationField_of_isTame`,
  `isTame_iff_le_absoluteRamificationField`, and `IsTame.sup` (composita of tame extensions are
  tame). `K^r` is the unique maximal tame extension.
- `ValuationTheory/Tame/Unramified.lean` (**Kuhlmann, Theorem 13.3**):
  `isUnramified_absoluteInertiaField`, `isTame_absoluteInertiaField`,
  `le_absoluteInertiaField_of_isTame_of_isUnramified`,
  `isTame_and_isUnramified_iff_le_absoluteInertiaField`, and `IsUnramified.sup_of_isTame`.
  `K^i` is the maximal tame unramified extension, and the compositum of two tame unramified
  extensions is again tame and unramified.
- `ValuationTheory/Tame/PurelyWild.lean` (**Kuhlmann, Lemma 13.5**, one direction):
  `inf_absoluteRamificationField_eq_bot_of_isPurelyWild` (purely wild ⇒ `L ∩ K^r = K`) and
  `inf_absoluteRamificationField_eq_bot_of_linearDisjoint` (linear disjointness from `K^r` ⇒
  the same intersection).

**Deviations from the book.**

- **Lemma 13.4** is proved in Stage 8B part 3 (see below), in the henselian / `Ω = K̃` setting
  of 11.78. Its second sentence is read with the tame extension `F` in place of the finite `L`
  (the literal `L`-reading is false in general; cf. Lemma 11.9(b)).
- **Lemma 13.5, converse.** Proved in Stage 8B part 4 (see below): `L ∩ K^r = K` ⇒ purely
  wild for any algebraic `L` (the repository defines `IsPurelyWild` only for algebraic `L`),
  and the linear-disjointness form for any algebraic `L` (`isPurelyWild_iff_linearDisjoint'`
  in `PurelyWildConverse.lean`, via `linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic`).
  Linear disjointness also implies the trivial intersection, with no finiteness hypothesis
  (`IntermediateField.LinearDisjoint.inf_eq_bot`).
- **(TE1) / (PW1) use the residue characteristic exponent** `ringExpChar 𝓀[K]`, as in
  Lemma 7.29, not the characteristic exponent of the field `K` itself.

### Stage 8B, part 1: Kuhlmann Lemma 11.78 (shifting the defect)

- `ValuationTheory/Defect/ShiftingDefect.lean` (**Kuhlmann, Lemma 11.78**):
  `finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq`, `isDefectlessIn_sup_iff` and `defect_sup_eq`:
  for `L ≤ K^r` and finite `E / K`, `d(E ⊔ L / L) = d(E / K)`. Helpers: `ShiftingDefectBasic`
  (linear disjointness, index and degree lemmas), `ShiftingDefectTower`, `ShiftingDefectAux`,
  `ShiftingDefectReduced` (the reduced case and the tower steps).
- **Deviation.** Henselian base and `Ω = K̃` only (the book allows any normal `Ω / K` over any
  valued field); see the file docstring.
- Part 2: `ValuationTheory/Defect/ShiftingDefectless.lean` (**Kuhlmann, Theorem 11.79**):
  `isDefectless_iff_of_le_absoluteRamificationField` — for `L ≤ K^r`, `IsDefectless L ↔ IsDefectless K`.
  Same henselian / `Ω = K̃` setting as 11.78.
- Part 3: `ValuationTheory/Tame/DefectShift.lean` (**Kuhlmann, Lemma 13.4**): the 11.78 and
  11.79 statements for a tame `F` (`defect_sup_eq_of_isTame`, `isDefectlessIn_sup_iff_of_isTame`,
  `isDefectless_iff_of_isTame`, ...) via Theorem 13.2. The second sentence is read for `F`.
- Part 4: `ValuationTheory/Tame/PurelyWildConverse.lean` (**Kuhlmann, Lemma 13.5**,
  converse): `isPurelyWild_of_inf_absoluteRamificationField_eq_bot`,
  `isPurelyWild_iff_inf_absoluteRamificationField_eq_bot`, `isPurelyWild_iff_linearDisjoint`
  (finite `L`), `linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic`, and
  `isPurelyWild_iff_linearDisjoint'` (any algebraic `L`).
- **Not yet.** The separably / inseparably defectless variants of 11.79 (not defined in the
  repository).

## Stage 8, continued: Chapter 13 and Chapter 14

The linear-disjointness form of Lemma 13.5 for arbitrary algebraic `L` is now proved
(`isPurelyWild_iff_linearDisjoint'` in `ValuationTheory/Tame/PurelyWildConverse.lean`).
The §13.9 definitions, Lemmas 13.33, 13.34 and 13.35
and Corollary 13.36 are in `ValuationTheory/Tame/TameFields.lean`; algebraically maximal
fields, Lemma 13.37 1)⇒2)⇒3)⇒4) and the forward half of Corollary 13.38 (tame ⇒ algebraically
maximal and perfect) are in `ValuationTheory/Tame/AlgebraicallyMaximal.lean`. Lemma 13.37 4)⇒1) (full 4-way TFAE) and Corollary 13.38 (full iff, defectlessness equivalence,
and maximal immediate algebraic extensions of `K^{1/p^∞}`) are now in
`ValuationTheory/Tame/TameCharacterization.lean`, and Corollary 13.39 (existence of tame
fields with prescribed `p`-divisible value group, perfect residue field, and cardinality
`max #Γ #k`) is in `ValuationTheory/Tame/TameFieldExists.lean`. The field-theoretic and Zorn parts of Lemma 13.30 and Theorem 13.31 are now in
`ValuationTheory/Tame/FieldComplements.lean` (`exists_maximal_isPurelyWild`,
`exists_maximal_isPurelyWild_le_separableClosure`, `perfectHull`, `isPurelyWild_perfectHull`,
`perfectHull_eq_self_of_maximal_isPurelyWild`, `perfectHull_sup_absoluteRamificationField_eq_top`,
`isComplement_separableClosure_iff_perfectHull_isComplement`,
`perfectHull_isComplement_of_separableComplement`, `maximal_isPurelyWild_of_isComplement`, and
`maximal_isPurelyWild_le_separableClosure_of_isComplement`). The existence of field complements of
`K^r` in `K^sep` is proved later in this stage (Theorem 13.28, Lemma 13.29, and
`RamificationFieldComplementExists.lean`), which completes Theorem 13.31.

The coincidence statement of Lemma 13.30—that the perfect hulls of the maximal separable purely
wild extensions coincide with the maximal purely wild extensions—is now proved in
`ValuationTheory/Tame/PerfectHullMaximal.lean` (`le_perfectHull_inf_separableClosure`,
`perfectHull_perfectHull`, `perfectHull_inf_separableClosure`,
`perfectHull_inf_separableClosure_eq_self`, `isPurelyWild_of_le`,
`maximal_isPurelyWild_perfectHull`, `perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild`,
`maximal_isPurelyWild_inf_separableClosure`, and `maximal_isPurelyWild_iff_exists_perfectHull`),
and the existence of field complements is recorded with Theorems 13.28–13.31 below.

Kuhlmann §13.2 (valuation independence of Galois groups, Lemma 13.7, and Theorem 13.8) is now
proved in `ValuationTheory/Tame/ValuationIndependence.lean` (`IsValuationIndependent`,
`valuation_algEquiv_apply`, `isValuationIndependent_iff`, `galoisValuationChar`,
`galoisValuationChar_eq_iff`, `galoisValuationChar_injective_iff`,
`isValuationIndependent_iff_ramificationGroup_eq_bot`, `isTame_iff_ramificationGroup_eq_bot`, and
`isTame_iff_isValuationIndependent`). Both Lemma 13.7 and Theorem 13.8 are proved in full for
arbitrary (possibly infinite) Galois extensions of henselian valued fields.

Kuhlmann §13.3 (diameter of the conjugates, Theorem 13.9, Corollary 13.10, Lemma 13.11 (Ax), and
Corollary 13.12) is now proved in full in `ValuationTheory/Tame/Diameter.lean` (`conjugates`,
`diameter`, `kras`, `distance`, `kras_le_diameter`, `diameter_le_valuation_sub_of_isHenselian`,
`isHenselian_of_forall_isSeparable_kras_le`, `isHenselian_tfae`, `Iic_diameter_le_distance`,
`valuation_sub_inv_finrank_mul_trace_le_diameter`, `distance_le_Iic_diameter`,
`Iic_diameter_eq_distance`, and `isGLB_diameter_of_charZero`). All four equivalences of Theorem
13.9 (including `4 ⇒ 1` without assuming henselianity), Corollary 13.10, Ax's Lemma 13.11, and
Corollary 13.12 are formalized in Mathlib's multiplicative valuation convention.

Kuhlmann §13.4 (Artin–Schreier extensions, Lemmas 13.15–13.18) is now proved in full.
`ValuationTheory/Tame/ArtinSchreier.lean` has `artinSchreierPoly`,
`isGalois_adjoin_artinSchreier`, `finrank_adjoin_eq_prime_of_artinSchreier`, Lemma 9.4
(`mem_artinSchreierRange_of_valuation_lt_one`, `_le_one`), Lemma 13.15
(`adjoin_eq_of_artinSchreier_sub_mem`), Lemma 13.16
(`one_lt_valuation_of_irreducible_artinSchreierPoly`), Corollary 13.17
(`adjoin_eq_of_valuation_sub_lt_one`, `_le_one`) and `isPurelyWild_of_not_isTame_artinSchreier`.
Lemma 13.18 is split by case: `ValuationTheory/Tame/ArtinSchreierCases.lean` has
`artinSchreierValueSet`, `one_le_of_mem_artinSchreierValueSet` (`v(a - ℘(K)) ≤ 0`),
`artinSchreier_case1`, `artinSchreier_case2_1`, `artinSchreier_case2_2`, `artinSchreier_case2_iff`
and `artinSchreier_case2`; `ValuationTheory/Tame/ArtinSchreierImmediate.lean` has
`artinSchreier_case3` (no maximal value: immediate and purely wild).

Kuhlmann §13.5 (Kummer extensions) is complete: Lemmas 13.19–13.22 and the prerequisite
Chapter 9 results (Lemmas 9.35–9.36, Corollary 9.37) are proved.
`ValuationTheory/Tame/Kummer.lean` has Lemma 13.19 (`adjoin_mul_eq_adjoin`,
`adjoin_eq_of_kummer_mul_pow`, `_of_isPrimitiveRoot`, `finrank_adjoin_eq_prime_of_kummer`,
`normal_adjoin_kummer_iff`; the normality part is stated for `a` not a `p`-th power, the case
the proof treats). `ValuationTheory/Tame/KummerValuation.lean` has Lemma 13.20 for an
arbitrary valued field (`kummer_case1`, `kummer_case2`, `kummer_case2_1`, `kummer_case2_2`)
and, for henselian `K`, `isPurelyWild_of_kummer_case1` and `isPurelyWild_of_kummer_case2_1`.
Lemma 13.21 (1-unit Kummer extensions in `char K = 0`, `char 𝓀[K] = p`) is split between
`ValuationTheory/Tame/KummerOneUnit.lean` (`kummerValueSet`, `kummerOneUnit_case2`,
`kummerOneUnit_max_dichotomy`, `kummerOneUnit_case1_1`) and
`ValuationTheory/Tame/KummerOneUnitImmediate.lean` (`kummerOneUnit_case1_2`, immediate
and purely wild via Ax trace-diameter approximation). The Chapter 9 prerequisites for mixed
characteristic are in `ValuationTheory/Tame/KummerRoots.lean` (polynomial transformation
(9.12)–(9.15) and Lemma 9.35 `mem_bot_iff_forall_pow_eq_one`) and
`ValuationTheory/Tame/KummerOneUnitPowers.lean` (Lemma 9.36
`exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast`, `exists_pow_eq_one_add`, and
Corollary 9.37 a–d `exists_one_add_eq_mul_pow_of_valuation_lt`,
`exists_one_add_eq_mul_pow_of_isPow`, `exists_one_add_pow_add_mul_eq_pow`,
`exists_one_add_sub_mul_eq_mul_pow`). Lemma 13.22 (mixed characteristic `(0, p)` Kummer
extensions with `v(a) > v(p)`) is split across
`ValuationTheory/Tame/KummerMixed.lean` (`kummerMixedValueSet`, `kummerMixed_le_bound`),
`ValuationTheory/Tame/KummerMixedCase1.lean` (`kummerMixed_case1`, tame unramified
Artin–Schreier residue extension),
`ValuationTheory/Tame/KummerMixedValuation.lean` (additivity (13.8) and
`valuation_mixed_sub_one_sub_pow_sub_lt`, `valuation_mixed_sub_one_sub_pow_eq`,
`ne_zero_of_prime_pow_lt`),
`ValuationTheory/Tame/KummerMixedCase2.lean` (`kummerMixed_case2_1`,
`kummerMixed_case2_2`, `kummerMixed_case2_iff`, `kummerMixed_case2`), and
`ValuationTheory/Tame/KummerMixedImmediate.lean` (`kummerMixed_case3`, immediate and
purely wild).

Kuhlmann §13.6 (Minimal purely wild extensions) — Lemma 13.23 and Theorem 13.24 (Parts 1 and 2)
are complete, together with the Chapter 12 pure field theory prerequisites (Lemma 12.3(a),
Condition (12.9), Lemmas 12.25–12.26, Theorem 12.28, Lemmas 12.30–12.31 in
`ValuationTheory/FieldTheory/AdditivePolynomialRoots.lean`, `Lemma12_26.lean`, and
`Theorem12_28.lean`, free of `ValuativeRel` for Mathlib upstreaming).
`ValuationTheory/Tame/ProfiniteMaximalSubgroup.lean` has the finite-group Frattini helper
(`sup_eq_top_of_isCoatom_of_not_le`, `eq_inf_or_eq_of_isCoatom_of_conj_mem`,
`commutator_and_pow_mem_frattini_of_isPGroup`, `frattini_le_subgroupOf_inf_of_isCoatom`,
`normal_inf_of_isCoatom_of_isPGroup`,
`isMulCommutative_and_pow_quotient_inf_of_isCoatom_of_isPGroup`,
`not_exists_normal_between_inf_of_isCoatom`) and Lemma 13.23
(`exists_openNormalSubgroup_le_of_isCoatom`, `isOpen_of_isCoatom_closedSubgroup`,
`normal_inf_of_isCoatom_of_isProPGroup`,
`structure_quotient_inf_of_isCoatom_of_isProPGroup`,
`not_exists_closedNormal_between_inf_of_isCoatom`).
`ValuationTheory/Tame/MinimalPurelyWild.lean` has `IsMinimalPurelyWild` and Theorem 13.24
(Part 1) (`minimalPurelyWild_ramification_structure`: `L ⊔ Kʳ / K` is Galois, `L ⊔ Kʳ / Kʳ` is
a finite Galois extension, and `Gal(L ⊔ Kʳ / Kʳ)` is a finite elementary abelian `p`-group).
`ValuationTheory/Tame/Theorem13_24.lean` and `Theorem13_24Immediate.lean` (with
`Theorem13_24ImmediateAux.lean`) prove Theorem 13.24 (Part 2):
`minimalPurelyWild_condition12_9`, `theorem13_24_exists_additivePoly` (`A(X) ∈ O_K[X]`), and
`theorem13_24_exists_additivePoly_of_isImmediate` (`A(X) ∈ O_k[X]` when `(K | k, v)` is
immediate for a henselian subfield `k`).

Kuhlmann §13.7–13.8 (profinite complements and field complements of the ramification field) is
formalized: Theorems 13.25, 13.26, Corollary 13.27, Theorem 13.28, Lemma 13.29, Lemma 13.30,
Theorem 13.31, and Theorem 13.32 are proved.
`ValuationTheory/Ramification/Gaschutz.lean` has Gaschütz's Theorem (Theorem 13.25, finite
and profinite cases: `exists_complement_of_finite_abelian_normal_of_coprime_index`,
`exists_open_complement_of_profinite_finite_abelian_normal`).
`ValuationTheory/Ramification/FiniteSchurZassenhaus.lean` has finite Schur–Zassenhaus
conjugacy for solvable normal subgroups (`exists_conj_complement_of_finite_solvable`) and
Corollary 13.27 (`exists_and_conj_complement_of_finite_pGroup_pPrimeQuotient`).
`ValuationTheory/Ramification/ProfiniteComplements.lean` has Profinite Schur–Zassenhaus
(Theorem 13.26, Parts II and III:
`exists_and_conj_complement_of_profinite_finite_solvable`,
`exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient`).
Theorem 13.32 (uniqueness of maximal purely wild extensions when `𝓀[K]` has prime characteristic
`p` and admits no finite separable extension of degree divisible by `p`) is split across
`ValuationTheory/Tame/RamificationGalProPPrime.lean`
(`isProPPrimeGroup_gal_absoluteRamificationField`),
`ValuationTheory/Tame/RamificationFieldComplements.lean`
(`exists_fieldComplement_absoluteRamificationField_separableClosure`,
`exists_fieldComplement_absoluteRamificationField`), and
`ValuationTheory/Tame/UniquePurelyWild.lean`
(`exists_algEquiv_of_maximal_isPurelyWild_le_separableClosure`,
`exists_algEquiv_of_maximal_isPurelyWild`).
Profinite Sylow theory and Theorem 13.28 are formalized across
`ValuationTheory/Ramification/ProfiniteSylow.lean` (`IsProfiniteSylow`,
`isProfiniteSylow_iff_forall_openNormal`, `exists_isProfiniteSylow_ge`,
`exists_isProfiniteSylow`, `exists_conj_eq_of_isProfiniteSylow`,
`IsProfiniteSylow.map_of_surjective`),
`ValuationTheory/Ramification/ProfiniteProjective.lean` (`IsProjectiveProP`,
`exists_closedComplement_of_finite_normal_of_isProjectiveProP`,
`exists_open_complement_of_finite_abelian_proP_of_sylow_isProjectiveProP`), and
`ValuationTheory/Ramification/ProfiniteProjectiveComplement.lean`
(`exists_closedNormal_lt_finite_abelian_quotient`,
`exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP`).
Artin–Schreier `cd_p(Gal(k)) ≤ 1`, Lemma 13.29, and Theorem 13.31 (including assertions (G) and
(F)) are formalized across
`ValuationTheory/Ramification/ArtinSchreierProjective.lean`
(`exists_continuous_lift_of_isPGroup_gal`, `isProjectiveProP_gal_of_isProPGroup`,
`isProjectiveProP_of_closedSubgroup_gal`, `isProjectiveProP_of_closedSubgroup_gal_algClosed`),
`ValuationTheory/Tame/InertiaGalContinuous.lean`
(`continuous_absoluteInertiaFieldGalEquiv`, `absoluteInertiaFieldGalContinuousMulEquiv`),
`ValuationTheory/Tame/RamificationSylowProjective.lean`
(`isProjectiveProP_of_isProfiniteSylow_gal_absoluteRamificationField`,
`isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep`), and
`ValuationTheory/Tame/RamificationFieldComplementExists.lean`
(`exists_closedComplement_fixingSubgroup_ramFieldInSep`,
`exists_closedComplement_le_of_mul_eq_top`,
`exists_fieldComplement_separableClosure_ge_of_isPurelyWild`,
`exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP`,
`exists_fieldComplement_absoluteRamificationField_of_charP`,
`maximal_isPurelyWild_le_separableClosure_iff_isComplement`,
`maximal_isPurelyWild_iff_isComplement`).

Kuhlmann §13.9 characterizations and existence (Lemma 13.37 4⇒1 + full TFAE, Corollary 13.38
full iff + defectless equivalence + maximal immediate algebraic extensions of `K^{1/p^∞}`, and
Corollary 13.39 existence + cardinality) are formalized in
`ValuationTheory/Tame/TameCharacterization.lean`
(`IsClosedUnderPurelyWildPthRoots.perfectField_residueField`,
`isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField`, `isTameField_tfae`,
`isTameField_of_isAlgebraicallyMaximal_of_perfectField`,
`isTameField_iff_isAlgebraicallyMaximal_and_perfectField`,
`isAlgebraicallyMaximal_of_isDefectless`,
`isAlgebraicallyMaximal_iff_isDefectless_of_perfectField`, `exists_maximal_isImmediate`,
`isAlgebraicallyMaximal_of_maximal_isImmediate`,
`isTameField_of_maximal_isImmediate_perfectHull`) and
`ValuationTheory/Tame/TameFieldExists.lean`
(`exists_isTameField_with_valueGroup_residueField_card`,
`exists_isTameField_with_addValueGroup_residueField_card`; the valuation-transcendence-basis
clause of Corollary 13.39 awaits Chapter 6; Lemma 13.40 is formalized in `ValuationTheory/Tame/Lemma13_40.lean` (helpers in `Lemma13_40Helpers.lean`, building on Lemma 9.26 in `ValuationTheory/Henselian/Lemma9_26.lean`), Corollary 13.41 in `ValuationTheory/Tame/Corollary13_41.lean` (helpers in `Corollary13_41Helpers.lean`), and Corollary 13.42 in `ValuationTheory/Tame/Corollary13_42.lean`).

Kuhlmann Lemma 13.6 and §13.10 (separably defectless and separable-algebraically maximal fields,
Lemma 13.43, Lemma 13.44 4-way TFAE in char `p > 0` and 3-way TFAE in general, Corollary 13.45
uniqueness of `K^{1/p^∞}` and density, and Lemma 13.46 equivalence with tameness of `K^{1/p^∞}`)
are formalized in `ValuationTheory/Tame/ArtinSchreierPurelyWild.lean`
(`IsClosedUnderPurelyWildArtinSchreier`, `exists_pow_eq`, `perfectField_residueField`,
`exists_valuation_sub_lt_of_pow_mem`, `dense_in_perfectHull`) and
`ValuationTheory/Tame/SeparablyTame.lean` (`IsSeparablyDefectless`,
`IsSeparableAlgebraicallyMaximal`, `isDefectless_iff_forall_finiteDimensional_isPurelyWild`,
`isSeparablyDefectless_iff_forall_finiteDimensional_isPurelyWild`,
`isSeparablyTameField_tfae_of_charP`, `isSeparablyTameField_tfae`,
`IsSeparablyTameField.maximal_isPurelyWild_perfectHull_bot`,
`IsSeparablyTameField.eq_perfectHull_bot_of_maximal_isPurelyWild`,
`IsSeparablyTameField.dense_in_perfectHull`, `isSeparablyTameField_iff_isTameField_perfectHull_bot`,
`dense_in_perfectHull_of_isTameField_perfectHull_bot`; Lemma 13.47 is formalized in `ValuationTheory/Tame/Lemma13_47.lean` (`Lemma13_47Coarsening.lean`, `Lemma13_47Residue.lean`), Lemma 13.48 in `ValuationTheory/Tame/Lemma13_48.lean`, Corollary 13.49 in `ValuationTheory/Tame/Corollary13_49.lean` (`Corollary13_49Convex.lean`, `Corollary13_49Extend.lean`), and Corollary 13.50 in `ValuationTheory/Tame/Corollary13_42.lean`, and the approximation-type remark in Corollary 13.45
awaits approximation-type infrastructure).

Kuhlmann §13.11 (Kaplansky fields) is formalized in
`ValuationTheory/Tame/AdditivePolynomial.lean` (additive and `p`-polynomials, `p`-closed
fields), `Theorem13_51.lean`, `Kaplansky.lean`, `KaplanskyAlgebraic.lean`,
`Theorem13_52.lean` and `Section13_11.lean`. **Theorem 13.51** is
`isPClosed_iff_forall_not_dvd_finrank`: a field of prime characteristic `p` is `p`-closed if
and only if it admits no finite extension of degree divisible by `p`. `IsKaplanskyField`
((KAP1)–(KAP3)) and `SatisfiesHypothesisA` are equivalent
(`isKaplanskyField_iff_satisfiesHypothesisA`). Every algebraic extension of a Kaplansky field is
a Kaplansky field (`IsKaplanskyField.of_isAlgebraic`). The remark that a field with no extension
of degree `p` is Kaplansky is formalized only under the stronger hypothesis that there is no
finite extension of degree divisible by `p`
(`isKaplanskyField_of_forall_not_dvd_finrank`); the literal statement is refuted by
`kaplanskyRemark_counterexample`: the compositum of the finite Galois 2-extensions of the
perfect closure of `𝔽₄(t)`, trivially valued, has no extension of degree 2 and a separable
extension of degree 12 coming from the splitting field of `X⁴ + tX + t`, so (KAP3) fails
(see `docs/kuhlmann-index.md`).
**Corollary 6.10** is formalized both for finite extensions in
`ValuationTheory/Tame/Corollary6_10.lean` (if `L/K` has a valuation basis, or
`e(L/K) f(L/K) = [L : K]`, or `L/K` is defectless with a unique valuation extension, and
`(L, v)` is maximal, then `(K, v)` is maximal) and in the arbitrary-degree vs-defectless form
plus algebraic subextension corollaries in `ValuationTheory/Tame/Corollary6_10Arbitrary.lean`
(along with Lemmas 6.5–6.7; Lemma 6.5 is complete across `Corollary6_10Arbitrary.lean` and
`ValuationTheory/Tame/Lemma6_5.lean`). Without uniqueness of the valuation extension, the defectless form
fails.
**Theorem 13.52** is `theorem13_52`: a henselian valued field of characteristic `p > 0` is
`p`-closed if and only if it is an algebraically maximal Kaplansky field. **Theorem 13.53** is
`theorem13_53`: a henselian Kaplansky field is algebraically maximal if and only if it is a tame
field. **Exercise 13.1** is `exercise13_1`.

Kuhlmann §14.1–14.2 (extremality and inseparably defectless fields) is begun in
`ValuationTheory/Tame/Extremal.lean` (`IsKExtremal`, `IsOExtremal`, `IsExtremal`),
`ValuationTheory/Tame/PthPowers.lean` (`pthPowers`, `pthRootField`),
`ValuationTheory/Tame/FrobeniusTransport.lean` (`pthRootFieldEquiv`),
`ValuationTheory/Tame/ValuationBasis.lean` (Lemma 6.17 for unique defectless extensions),
`ValuationTheory/Tame/DegreePrimeDefect.lean` and
`ValuationTheory/Tame/DegreePrimeBasis.lean` (degree-`p` unique extensions:
defectless iff a generator has a best approximation from the base), and
`ValuationTheory/Tame/InseparablyDefectless.lean` (`IsInseparablyDefectless`).
Frobenius transport for Lemma 14.1 is partly in place:
`PthRootValuation.lean` (chosen valuation on `AlgebraicClosure K`, residue characteristic `p`),
`FrobeniusImage.lean` (finite subextensions of `K^{1/p}/K` correspond to finite
subextensions of `K/K^p`, with equal degree),
`FrobeniusValuation.lean` (Frobenius preserves the valuative order),
`FrobeniusDefectless.lean` (a value comes from `K` iff the image value comes from `K^p`,
and the same for cosets),
`FrobeniusRamification.lean` (Frobenius identifies the value-group quotients, so the
ramification indices agree),
`FrobeniusInertia.lean` (Frobenius identifies the residue fields, so the inertia degrees
agree),
`Lemma14_1Step.lean` (a finite subextension of `K^{1/p}/K` is defectless iff its image is
defectless over `K^p`),
`Lemma14_1.lean` (every finite subextension of `K^{1/p}/K` is defectless iff every finite
subextension of `K/K^p` is defectless; an inseparably defectless field satisfies both),
`PthRootIterate.lean` (`K^{1/p^n}` and the embedding of a finite purely inseparable
extension into some iterate), and
`Lemma14_1Converse.lean` (degree-one intermediate fields are defectless, and the
height-one case of the converse),
`RelativePthRoot.lean` (an algebraic closure of an intermediate field is identified
with `AlgebraicClosure K`, and `F^{1/p}` is read inside that closure), and
`RelativeDefectless.lean` (the `p`-th root defectlessness hypothesis for `F` implies
defectlessness of finite intermediate fields between `F` and its relative `p`-th
root field), and
`AlgebraicClosureFrobenius.lean` (Frobenius is a valuation-preserving automorphism
of `AlgebraicClosure K` and sends `K^{1/p^{n+1}}` onto `K^{1/p^n}`), and
`FrobeniusLayerEquiv.lean` (Frobenius identifies a finite extension `L/F` with its
image extension, preserving degree),
`FrobeniusLayerOrder.lean` (the restricted valuations are identified by Frobenius),
`FrobeniusLayerInertia.lean` (Frobenius preserves the inertia degree of a finite
extension of intermediate fields),
`FrobeniusLayerRamification.lean` (Frobenius preserves the ramification index), and
`FrobeniusLayerDefectless.lean` (a finite purely inseparable extension of
intermediate fields is defectless iff its Frobenius image is defectless), and
`Lemma14_1Layer.lean` (each iterate `K^{1/p^n}` is purely inseparable over `K`,
and Frobenius identifies the image of `K^{1/p^{n+1}}` with `K^{1/p^n}`), and
`Lemma14_1LayerTransport.lean` (the Frobenius image of a finite layer is finite
and purely inseparable over the previous iterate),
`Lemma14_1Helpers.lean` (finite-dimensionality and pure inseparability of
intermediate fields of the iterates),
`DefectlessCompositum.lean` (a `K`-basis of a finite field `F` spans `E ⊔ F`
over `E`, and a finite set of compositum elements lies in a finite
approximation),
`DefectlessInfinite.lean` (a finite `E₀ ≤ E` can be chosen so that
`[E₀ ⊔ F : E₀] = [E ⊔ F : E]`), and
`DefectlessInfiniteTrans.lean` (value-group representatives of a finite
compositum, and enlargement of a finite approximation),
`Lemma14_1Full.lean` (a finite approximation that realises the degree of a
compositum remains exact after the base is enlarged), and
`Lemma14_1Equiv.lean` (Frobenius identifies the degree, the inertia degree, and
the ramification index of a finite layer of `K^{1/p^{n+1}} / K^{1/p^n}` with
those of its image),
`Lemma14_1Complete.lean` (full **Lemma 14.1**: infinite-tower transitivity, iterate
induction, `isInseparablyDefectless_iff_isDefectlessInPthRootField`,
`isInseparablyDefectless_iff_isDefectlessOverPthPowers`),
`InseparablyDefectlessExtremal.lean` (**Theorem 14.2**:
`isInseparablyDefectless_iff_isKExtremal_pPolynomial`,
`isInseparablyDefectless_iff_isOExtremal_pPolynomial`, and **Corollary 14.3**:
`IsExtremal.isInseparablyDefectless`), and
`FiniteInseparability.lean` (converse of Lemma 6.17 `isDefectlessIn_of_isValuationBasis`,
**Theorem 14.5(a)–(b)** `isInseparablyDefectless_iff_isDefectlessIn_pthPowers`,
`isInseparablyDefectless_iff_finrank_pthPowers_eq`,
`isInseparablyDefectless_iff_isDefectlessIn_pthRootField`, **Lemma 14.7**
`isInseparablyDefectless_and_finiteDimensional_pthPowers_iff` via Lemma 24.32,
**Corollary 14.8** `isInseparablyDefectless_iff_exists_isValuationPBasis`, and
**Lemma 14.9** `IsInseparablyDefectless.of_finiteDimensional`).

Further §14.2 results and their prerequisites are formalized in
`ValuationTheory/Tame/MaximalDefectless.lean` (**Theorem 11.27**
`IsSphericallyComplete.isDefectless` and **Corollary 11.29** `IsMaximalField.isDefectless`,
`IsMaximalField.isInseparablyDefectless`), `ValuationTheory/Tame/Corollary14_6.lean`
(**Corollary 14.6** `corollary14_6`, `finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate`,
`finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate`),
`ValuationTheory/Tame/StandardValuationTranscendence.lean` and
`ValuationTheory/Tame/StandardValuationGroup.lean` (finite cases of **Lemma 6.30**
`algebraicIndependent_sum_elim` and **Lemma 6.35** `exists_max_val_aeval`,
`valuation_aeval_eq_sup'`, `exists_val_eq_mul_zpow_of_mem_adjoin`,
`mem_sup_closure_iff_exists_mem_adjoin`, `mem_adjoin_residue_iff_exists_mem_adjoin`), and
`ValuationTheory/Tame/Theorem14_10.lean` (finite case of **Theorem 14.10** for a finite standard
valuation transcendence basis with `F = K(x, y)`: `isInseparablyDefectless_of_adjoin_eq_top` and
`isInseparablyDefectless_henselization_of_adjoin_eq_top`, using helpers in
`ValuationTheory/Tame/PthRootContainer.lean` and `ValuationTheory/Tame/StandardPthRoots.lean`).
Parts (c) and (d) of **Theorem 14.5** are formalized in `ValuationTheory/Tame/Theorem14_5.lean`:
`isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (c) and
`isInseparablyDefectless_iff_exists_maximal_immediate_separable` (d), with extensions quantified
in the same universe as `K`. Separability of an arbitrary extension `L / K` is expressed by
`IsSeparableExtension` as linear disjointness over `K^p` of the image of `K` in `L` and of `L^p`
(the book's notion, Lemma 6.65). **Corollary 14.11** is formalized across
`ValuationTheory/Tame/RatFuncTAdic.lean`, `ValuationTheory/Tame/Corollary14_11.lean`,
`ValuationTheory/Tame/Corollary14_11PBasis.lean`, `ValuationTheory/Tame/Corollary14_11Insep.lean`,
and `ValuationTheory/Tame/Corollary14_11Laurent.lean`: for each of `(𝔽_p(t), v_t)`, its
henselization `(𝔽_p(t), v_t)^h`, and `(𝔽_p((t)), v_t)`, they are inseparably defectless
(`isInseparablyDefectless_ratFunc_zmod`, `isInseparablyDefectless_henselization_ratFunc_zmod`,
`isInseparablyDefectless_laurentSeries_zmod`), have degree of inseparability `[K : K^p] = p`
(`finrank_pthPowers_ratFunc_zmod`, `finrank_pthPowers_henselization_ratFunc_zmod`,
`finrank_pthPowers_laurentSeries_zmod`), admit `1, t, …, t^{p-1}` as a valuation `p`-basis
(`isValuationPBasis_ratFunc_zmod`, `isValuationPBasis_henselization_ratFunc_zmod`,
`isValuationPBasis_laurentSeries_zmod`, with the separable transport argument for the
henselization in `span_pthPowers_of_isSeparable`), and `𝔽_p((t))^{1/p^∞} = 𝔽_p((t))(t^{1/p^i} | i ∈ ℕ)`
(`perfectClosure_laurentSeries_zmod_eq_adjoin`, `exists_perfectClosure_laurentSeries_zmod_eq_adjoin`).
**Corollary 14.4** (elementarity of inseparably defectless fields in the language
`(0, 1, +, -, ·, 𝒪)`) is formalized in `ValuationTheory/Tame/Corollary14_4Basis.lean`
(`pBasisMonom`, `pBasisMonom_indep_iff`, `pBasisMonom_adjoin_basis`,
`exists_pBasisMonom_basis`) and `ValuationTheory/Tame/Corollary14_4.lean`
(`inseparablyDefectlessTheory`, `models_inseparablyDefectlessTheory_iff`).
The general (not necessarily finite) case of **Theorem 14.10** is formalized in
`ValuationTheory/Tame/Theorem14_10Helpers.lean` (`exists_finset_adjoin_of_adjoin_eq_top`,
`isStandardValuationIndependent_finset_and_compl`,
`val_mem_range_of_pow_mem_range_finset_adjoin`) and
`ValuationTheory/Tame/Theorem14_10Infinite.lean`
(`isInseparablyDefectless_of_adjoin_eq_top_general`,
`isInseparablyDefectless_henselization_of_adjoin_eq_top_general`).
**Corollary 14.12** is formalized in `ValuationTheory/Tame/Corollary14_12.lean`: for
`a^p - a = 1/t`, the Artin–Schreier extension of `𝔽_p((t))^{1/p^∞}` generated by `a` is
immediate and purely wild (`isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier`)
with distance equal to `LowerSet.Iic 1` (additive `dist = 0`,
`distance_laurentSeriesPerfectHull_artinSchreier`, packaged in `corollary14_12`).
**Example 14.13** is formalized in `ValuationTheory/Tame/Example14_13.lean`,
`ValuationTheory/Tame/Example14_13Immediate.lean`, and `ValuationTheory/Tame/Example14_13Approx.lean`:
for `a^p - a = t`, `a ∉ 𝔽_p(t)^{1/p^∞}` (`not_mem_perfectClosure_ratFunc_of_artinSchreier_X`),
`X^p - X - t` is irreducible over `𝔽_p(t)` (`irreducible_artinSchreierPoly_ratFunc_X`),
`𝔽_p(t, a)` lies in the henselization (`adjoin_artinSchreier_ratFunc_X_le_henselization`),
`v_t` admits `p` distinct extensions to `𝔽_p(t, a)` and `𝔽_p(t)^{1/p^∞}(a)` making both
extensions immediate (`isImmediate_adjoin_artinSchreier_ratFunc_X`,
`isImmediate_adjoin_artinSchreier_perfectClosure_ratFunc_X`), `𝔽_p(t)^{1/p^∞}` is perfect
(hence inseparably defectless) yet not henselian (`not_isHenselian_perfectClosure_ratFunc_zmod`),
and for `v_t(a) < 1` the partial sums `b_i = a + ∑_{k=0}^i t^{p^k}` satisfy
`b_i^p - b_i = t^{p^{i+1}}`, `v_t(b_i) = v_t(t)^{p^{i+1}}`, cofinality in `v_t(𝔽_p(t))`, and
`distance a = LowerSet.Iic 0` (`distance_artinSchreier_ratFunc_X_eq_Iic_zero`).
In §14.9, **Example 14.30** is formalized in `ValuationTheory/Tame/Example14_30Setup.lean`,
`ValuationTheory/Tame/Example14_30Immediate.lean`, `ValuationTheory/Tame/Example14_30Approx.lean`,
and `ValuationTheory/Tame/Example14_30Remark.lean`
(generic perfect hull `K = k(t)^{1/p^∞}`, `p`-divisible value group, algebraically closed residue
field, degree-`p` immediate Artin–Schreier defect extension for `X^p - X - 1/t^m` with `¬ p ∣ m`,
partial sums `a_n`, pseudo-Cauchy / pseudo-limit, `distance ϑ = LowerSet.Iic 1` with unattained
infimum `1 < v(ϑ - b)` encoding `0⁻`, `IsIdempotentDistance`, and the closing remark: for every
`n`, roots of `X^p - X - 1/t^{p^{n+1}}` and of `Y^p - t^{n(p-1)} Y - 1/t` generate nontrivial
immediate extensions of `K`, while the limit polynomial `Y^p - 1/t` has its root already in `K`). **Example 14.33** is formalized in
`ValuationTheory/Tame/Example14_33Tower.lean`, `ValuationTheory/Tame/Example14_33Field.lean`,
`ValuationTheory/Tame/Example14_33Eta.lean`, and `ValuationTheory/Tame/Example14_33Theta.lean`
(separable Artin–Schreier tower `K = k(a_i | i ∈ ℕ)` with `vK = p^{-∞} ℤ` and algebraically
closed residue field; purely inseparable defect extension `η^p = 1/t` with partial sums `c_i`,
`distance η = LowerSet.Iic 1` with unattained infimum `1 < v(η - b)` encoding `0⁻`, `defect = p`,
and `¬ IsInseparablyDefectless K`; dependent Artin–Schreier defect extension `X^p - X - (η/t)^p`
proved directly without `[IsHenselian K]`, with `ApproxEquiv ϑ (η/t)`, `distance ϑ = LowerSet.Iic (v(1/t))`
with unattained infimum `v(1/t) < v(ϑ - b)` encoding `(-1)⁻`, `¬ IsIdempotentDistance p ϑ`,
unique extension, `IsImmediate`, and `defect = p`). **Example 14.31** and general composed valuations `v ∘ v̄` are formalized in `ValuationTheory/Tame/ComposedValuation.lean` and `ValuationTheory/Tame/Example14_31.lean` (pullback valuation subring, `IsCoarsening`, nontrivial coarsening kernel `H`, `ValuativeExtension` compatibility, `isImmediate_of_coarsening`, `distance ϑ = convexSubgroupCutLower H` encoding `H⁻` with unattained bound `β < v'(ϑ - b)`, `LowerSet.Iic 1 < distance ϑ`, and `IsIdempotentDistance p ϑ`). **Example 14.32** is formalized in `ValuationTheory/Tame/Example14_32Setup.lean`, `ValuationTheory/Tame/Example14_32Field.lean`, `ValuationTheory/Tame/Example14_32Eta.lean`, `ValuationTheory/Tame/Example14_32Theta.lean`, `ValuationTheory/Tame/Example14_32Defect.lean`, `ValuationTheory/Tame/Example14_32Composite.lean`, and `ValuationTheory/Tame/Example14_32Immediate.lean` (`K₀ = k(t)^{sep}` with `t`-adic extension `v_t`, `η^p = 1/t` in `K₀^c \ K₀`, `K = K₀(x)` with composed valuation `v = v_x ∘ v_t`, `distance η = (vK₀)⁺` and `¬ InCompletion K η`, dependent Artin–Schreier defect extension `X^p - X - (η/x)^p` with `ApproxEquiv ϑ (η/x)`, `distance ϑ = (-vx + vK₀)⁺`, `¬ IsIdempotentDistance p ϑ`, unique extension, `IsImmediate`, `defect = p`, and both halves of the closing remark: neither `H'⁻` nor `H'⁺` in `vK̃`, while equal to `vK₀⁻` in `vK`). **Example 14.34** is formalized in `ValuationTheory/Tame/Example14_34Defect.lean`, `Example14_34Completion.lean`, `Example14_34Independence.lean`, `Example14_34Prop1418.lean`, `Example14_34Prop1418Fixed.lean`, `Example14_34Field.lean`, `Example14_34Maximal.lean`, `Example14_34Immediate.lean`, `Example14_34Dependent.lean`, `Example14_34ThetaDefect.lean`, and `Example14_34PerfectHull.lean` (`L` chosen by Zorn's lemma as a maximal separable extension of the henselization of Example 14.33 keeping `dist(η, L) = 0⁻`: henselian, no independent Artin–Schreier defect extension, `distanceOver L η = LowerSet.Iic 1`, `L(η) / L` purely inseparable and immediate, dependent Artin–Schreier defect extension `L(ϑ) / L` with `[L(ϑ) : L] = p`, unique extension, `IsImmediate`, and `defect = p`; plus the perfect-hull paragraph: `L^{1/p^∞}(ϑ) / L^{1/p^∞}` is an independent immediate Artin–Schreier defect extension with `defect = p`, while `L^{1/p^∞} / L` is infinite). **Example 14.35** is formalized in `ValuationTheory/Tame/Example14_35General.lean`, `Example14_35Base.lean`, `Example14_35Tower.lean`, `Example14_35Field.lean`, `Example14_35Eta.lean`, `Example14_35Maximal.lean`, `Example14_35L0.lean`, `Example14_35PurelyWildCompletion.lean`, and `Example14_35Completion.lean` (general facts: a henselian field with divisible value group and algebraically closed residue field is `IsPurelyWildField`, an algebraically maximal such field and every maximal immediate extension of a field with those properties is algebraically closed, and the completion of a henselian `IsPurelyWildField` is again `IsPurelyWildField`; base `k(t)^r = absoluteRamificationField (Henselization (RatFunc k))`; tower `K = k(t)^r(a_i | i ∈ ℕ)`, Zorn maximal field `L`, and `L⁰ = L(ϑ)` are all henselian with divisible value group, algebraically closed residue field, and `IsPurelyWildField`; `L` admits no independent Artin–Schreier defect extension, `L⁰ / L` is an immediate dependent Artin–Schreier defect extension of degree and defect `p`, `L⁰` embeds over `L` into every maximal immediate extension of `L`, so `L` is not separable-algebraically closed in any maximal immediate extension; and the completion paragraph: `L⁰ / L` is linearly disjoint from `Lᶜ / L`, `Lᶜ` admits no independent Artin–Schreier defect extension by Lemma 14.21, `Lᶜ` is `IsPurelyWildField`, and `L⁰ · Lᶜ` has degree `p` over `Lᶜ` and embeds over `Lᶜ` into every maximal immediate extension of `Lᶜ`, so `Lᶜ` is not separable-algebraically closed in any maximal immediate extension). Also `[K(ϑ) : K] = p`, the valuation of `K` extends uniquely to `K(ϑ)`, and, when `k` is algebraically closed, `K(ϑ) / K` is immediate with `defect = p` (`Example14_35ThetaDefect.lean`).
In §§14.13–14.14, **Theorem 14.47** and **Corollary 14.48** are formalized in `ValuationTheory/Tame/Theorem14_47.lean` (with `Theorem14_47Helpers.lean`, `Theorem14_47Core.lean`, `Theorem14_47Residue.lean`, and finite arbitrary-rank Weak Approximation in `ValuationTheory/Henselian/WeakApproximationFinite.lean`), and **Theorem 14.49** is formalized in `ValuationTheory/Tame/Theorem14_49.lean` (with `Theorem14_49Helpers.lean`, `Theorem14_49Density.lean`, and `Theorem14_49Completion.lean`: `IsMaximalByFinite`, `IsAlmostMaximal`, `theorem14_49`). **Examples 14.50** are complete for both the `ℂ|ℝ` examples (residue characteristic 0 and mixed characteristic `p`, with trivial henselian part) in `ValuationTheory/Tame/Example14_50Base.lean` and `ValuationTheory/Tame/Example14_50.lean` and the composite `ℂ((t))|ℝ((t))` nontrivial-henselian-part variant (in residue characteristic 0 and mixed characteristic `p`, with `henselianPart = laurentSeriesValuativeRel ℝ`) in `ValuationTheory/Tame/Example14_50CompositeBase.lean` and `ValuationTheory/Tame/Example14_50Composite.lean` (while the post-(14.22) reduction awaits Corollary 24.56). **Theorem 14.51** and **Corollaries 14.52–14.53** are formalized in `ValuationTheory/Tame/Theorem14_51.lean` (`charZero_residueField_of_isSemireal`, `theorem14_51`, `corollary14_52_of_perfectField`, `corollary14_52_of_isKaplanskyField`, `corollary14_53`, `corollary14_53_not_perfectField`), and though their Artin–Schreier real-closed-field prerequisite is now in place in `ValuationTheory/FieldTheory/ArtinSchreierCyclic.lean` and `ValuationTheory/FieldTheory/ArtinSchreierRealClosed.lean` (general field theory, Mathlib-upstream candidates: `artinSchreier_of_isSepClosed`, `artinSchreier_of_isAlgClosed`, `artinSchreier_algebraicClosure`). **Example 14.54** is complete: `ValuationTheory/Tame/Example14_54Base.lean`, `Example14_54Subfield.lean`, and `Example14_54Field.lean` formalize the coefficient field `k = 𝔽_p(t_i | i ∈ ℕ)` (`example14_54CoeffField`) with infinite degree of inseparability `[k : k^p]`, that `k((t))` is spherically complete and hence maximally valued (`IsMaximalField`), the subfield `k^p((t)).k` (`example14_54BaseSub`), the characterization that a Laurent series lies in `k^p((t)).k` iff its coefficients generate a finite extension of `k^p`, that `k((t)) / k^p((t)).k` is purely inseparable, dense, and immediate, and that this extension is nontrivial for `k = 𝔽_p(t_i | i ∈ ℕ)`; together with the `p`-independent generating set `X` of `k((t))` over `k^p((t)).k` via Zorn and exchange (`example14_54PIndep`, `example14_54PBasis`), the field `K = k^p((t)).k(X \ {x})` (`example14_54FieldK`), that `k((t)) / K` is purely inseparable of degree `p` and immediate, that `K` is discretely valued, and that `K` is dense in the complete maximally valued field `k((t))`.

Kuhlmann §14.3 (classification of Artin–Schreier defect extensions) is formalized in
`ValuationTheory/Tame/ArtinSchreierDefect.lean`: generator classification (14.4)
(`artinSchreier_generator_eq_mul_add`), Lemma 14.14 (`distance_eq_of_artinSchreier_adjoin_eq`),
the degree-`p` purely inseparable immediate criterion
(`finrank_adjoin_eq_prime_of_pow_mem`, `isImmediate_adjoin_of_pow_mem_of_no_least`),
dependent/independent Artin–Schreier defect extensions and idempotent distance
(`ApproxEquiv`, `IsDependentArtinSchreierDefect`, `IsIndependentArtinSchreierDefect`,
`IsIdempotentDistance`), Proposition 14.15
(`isIndependentArtinSchreierDefect_iff_isIdempotentDistance`), and Corollary 14.16
(`isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable`).

Kuhlmann §14.3 (Propositions 14.17–14.18) and §14.4 (Theorem 14.19 and (14.17)) are
formalized in `ValuationTheory/Tame/ArtinSchreierCompletion.lean` (`InCompletion`,
`approxEquiv_valuation_sub_eq`, `approxEquiv_distance_eq`, `approxEquiv_symm`,
`approxEquiv_mul_left_iff`, `no_least_valuation_sub_of_isImmediate`,
`artinSchreier_root_of_purelyInseparable`, `not_approxEquiv_of_not_cond14_6`,
`artinSchreier_of_purelyInseparable_iff`, `exists_cond14_6_of_not_inCompletion`,
`exists_dependentArtinSchreierDefect_of_not_inCompletion`,
`exists_valuation_sub_lt_of_finrank_lt`, `approxEquiv_aeval_of_natDegree_lt`,
`not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect`,
`distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect`) and
`ValuationTheory/Tame/ArtinSchreierDeformation.lean` (`deformPoly`, `deformASPoly`,
`aeval_deformPoly_mul_eq_zero_iff`, `theorem14_19_a_defectless`, `theorem14_19_a_mem_bot`,
`theorem14_19_b`, `theorem14_19_b_not_approxEquiv`, `theorem14_19_c_approxEquiv_iff`,
`theorem14_19_c`, `distance_pow_iff`).

Kuhlmann §14.5 (fields without dependent Artin–Schreier defect extensions) and §14.6
(persistence of independent Artin–Schreier defect extensions) are formalized in
`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`
(`HasNoDependentArtinSchreierDefect`, `HasNoIndependentArtinSchreierDefect`,
`IsDenseIn`, `IsCompleteInAlgClosure`,
`exists_artinSchreier_root_lt_one_of_valuation_lt_one`, **Corollary 14.20**
`inCompletion_of_pow_mem_of_isImmediate` and
`inCompletion_of_isPurelyInseparable_of_isImmediate`, **Lemma 14.21**
`IsArtinSchreierClosed.of_isDenseIn`, `HasNoDependentArtinSchreierDefect.of_isDenseIn`,
and `HasNoIndependentArtinSchreierDefect.of_isDenseIn`, **Corollary 14.22**
`IsSeparableAlgebraicallyMaximal.hasNoDependentArtinSchreierDefect`,
`IsSeparableAlgebraicallyMaximal.hasNoIndependentArtinSchreierDefect`,
`eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`, and
`IsSeparableAlgebraicallyMaximal.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`,
and the end-of-§14.5 theorem `IsArtinSchreierClosed.perfectField_of_isDenseIn`) and
`ValuationTheory/Tame/ArtinSchreierPersistence.lean` (**Lemma 14.23**
`exists_independentArtinSchreierDefect_in_algebraicallyMaximal`, **Corollary 14.24**
`not_independentArtinSchreierDefect_distance_one_of_exists_sepAlgClosed`, coarsening by
a convex subgroup `IsCoarsening`, `IsConvexSubgroup`, `coarseningByConvexSubgroup`,
`isCoarsening_coarseningByConvexSubgroup`, `isHenselian_coarseningByConvexSubgroup`,
and **Lemma 14.25** `hasNoIndependentArtinSchreierDefect_of_forall_coarsening`).
Maximal immediate extensions (Kuhlmann, §8.5, Theorem 8.22) are constructed in
`ValuationTheory/Tame/GravettBound.lean` (**Lemma 8.21**
`card_le_residue_pow_valueGroup`), the power-set ambient files `MaxAmbient.lean`
through `MaxZorn.lean`, and `MaxMaximal.lean`
(`exists_maximal_immediate_extension`, `IsMaximalField`). Maximal fields are
henselian and algebraically maximal (`MaximalHenselian.lean`). Spherical
completeness implies maximality (`SphericalImpliesMaximal.lean`, one direction of
**Theorem 8.28**). Nested-ball lemmas toward the converse are in
`BallStability.lean`, `PolyBall.lean`, and `AlgClosureBall.lean`.
The converse of **Theorem 8.28** is `IsMaximalField.isSphericallyComplete`
in `ValuationTheory/Tame/MaximalSphericallyComplete.lean`. **Theorem 11.27**,
that a finite extension of a spherically complete field is spherically complete,
and the consequence that finite extensions of maximal fields are maximal, are
`IsSphericallyComplete.of_finiteDimensional` and
`IsMaximalField.of_finiteDimensional` in
`ValuationTheory/Tame/FiniteExtensionMaximal.lean`.
**Lemma 14.26** is `lemma14_26` in
`ValuationTheory/Tame/Lemma14_26Packaged.lean`: the compositum of a maximal
immediate extension with a finite defectless extension is maximal and immediate,
and the finite extension is separable-algebraically closed in the compositum.
**Proposition 14.27** is
`hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal` in
`ValuationTheory/Tame/Proposition14_27.lean`.
**§14.8** (printed Theorem 15.38) is
`isDefectless_iff_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless`
in `ValuationTheory/Tame/Section14_8.lean`: in characteristic `p > 0`, a
henselian valued field is defectless if and only if it is
separable-algebraically maximal and inseparably defectless.

Kuhlmann §14.7 (finite extensions of inseparably defectless fields) is formalized in
`ValuationTheory/Tame/ArtinSchreierPurelyInseparable.lean` (**Lemma 14.28**
`lemma14_28`, `artinSchreier_pow_prime_pow`, `exists_pow_prime_pow_mem_range`,
`exists_artinSchreier_of_isPurelyInseparable`,
`isIndependentArtinSchreierDefect_of_isPurelyInseparable`),
`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean` (inseparably defectless
variants of **Corollary 11.9** `IsInseparablyDefectless.of_isPurelyInseparable`,
`IsInseparablyDefectless.of_ringEquiv`, `isInseparablyDefectless_congr_ringEquiv`,
`perfectHull_eq_perfectHull_bot_sup_of_isSeparable`,
`exists_finiteDimensional_isPurelyInseparable_le_sup`, **Theorem 11.12**
`isInseparablyDefectless_iff_isInseparablyDefectless_henselization`, and
**Theorem 11.79 / Lemma 13.4**
`isInseparablyDefectless_iff_of_le_absoluteRamificationField`),
`ValuationTheory/Tame/InseparablyDefectlessArtinSchreier.lean` (Artin–Schreier
step `IsInseparablyDefectless.of_artinSchreier`), and
`ValuationTheory/Tame/InseparablyDefectlessFinite.lean` (**Lemma 14.29**
`IsInseparablyDefectless.of_finiteDimensional_of_isHenselian` and
`IsInseparablyDefectless.of_finiteDimensional_of_charP`).

Kuhlmann §14.10 (separably defectless fields and the completion) is formalized in
`ValuationTheory/Tame/CompletionBasic.lean`, `CompletionHenselian.lean` and
`CompletionExtension.lean` (the completion `K^c` is immediate over `K`, henselian when `K`
is, and `e`, `f` and degrees of simple extensions are compared with those over `K^c`),
`ValuationTheory/Tame/KrasnerSplitting.lean` (Krasner's lemma and the stability of splitting
fields under coefficient approximation, `exists_approx_polynomial_same_splittingField`),
`ValuationTheory/Tame/Theorem14_37.lean`, `Theorem14_36.lean` with
`Theorem14_36Helpers.lean`, and `Section14_10.lean`. **Theorem 14.36** is
`isDefectless_of_isSeparablyDefectless_of_hasSeparableCompletion`: a henselian separably
defectless field of characteristic `p > 0` with `HasSeparableCompletion K p` is defectless.
`HasSeparableCompletion` packages the finite-defectless consequence of the book's hypothesis
"`K^c | K` is separable" used in the proof; the converse implication has not been checked, and
the Lean statement assumes `[IsHenselian K]`, which the book statement does not mention.
`hasSeparableCompletion_completion` shows that `Completion K` satisfies it.
**Theorem 14.37** is `isSeparablyDefectless_iff_isDefectless_completion`: for a henselian
field of characteristic `p > 0`, `K` is separably defectless if and only if `Completion K`
is defectless (forward direction `isSeparablyDefectless_of_isDefectless_completion`, reverse
direction `isDefectless_completion_of_isSeparablyDefectless`).

Kuhlmann §14.11 (algebraically maximal fields and extremality) is formalized in
`ValuationTheory/Tame/PseudoCauchy.lean` (pseudo-Cauchy sequences `IsPseudoCauchy`,
pseudo-limits `IsPseudoLimit` / `IsPseudoLimitIn`, algebraic type `IsAlgebraicType`,
indexed over a general `[LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]`, and the Kaplansky
Theorem 3 bridge `not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit`),
`ValuationTheory/Tame/Lemma14_38.lean` (univariate extremality predicates
`IsKExtremalPoly` and `IsOExtremalPoly`, bridges to `Extremal.lean`, **Lemma 14.38(1)–(2)**
`lemma14_38_K` and `lemma14_38_O`, and **Corollary 14.39**
`not_isOExtremalPoly_comp_inv_mul_X`, `isKExtremalPoly_of_forall_isOExtremalPoly`,
`isKExtremalPoly_of_forall_separable_isOExtremalPoly`), and
`ValuationTheory/Tame/Section14_11.lean`: **Proposition 14.40**
`isAlgebraicallyMaximal_iff_forall_isKExtremalPoly` and
`isAlgebraicallyMaximal_iff_forall_isOExtremalPoly` (stated under `[IsHenselian K]`
because `IsAlgebraicallyMaximal` requires `[IsHenselian K]`), **Proposition 14.41**
(`𝒪`-extremal direction `isHenselian_of_forall_separable_isOExtremalPoly`), and
**Corollary 14.43** (`IsExtremal.isHenselian` and `IsExtremal.isAlgebraicallyMaximal`).
The `K`-extremal half of **Proposition 14.41** is formalized in
`ValuationTheory/Tame/Proposition14_41K.lean` (`isHenselian_of_forall_separable_isKExtremalPoly`,
`isAlgebraicallyMaximal_of_forall_isKExtremalPoly`, and
`isSeparableAlgebraicallyMaximal_of_forall_separable_isKExtremalPoly`, with finite-rank
convex-subgroup finiteness in `FiniteRankConvex.lean`, coarsening/residue henselianity in
`CoarseningHenselian.lean`, and Newton-iteration helpers in `Proposition14_41KHelpers.lean`).
**Corollary 14.42** (elementarity of algebraically maximal valued fields in the first-order
language `(0, 1, +, -, ·, 𝒪)`) is formalized in `ValuationTheory/Tame/ValuedFieldLanguage.lean`
and `ValuationTheory/Tame/Elementarity14_12.lean` (`algMaximalTheory`,
`models_algMaximalTheory_iff`).

Kuhlmann §14.12 (separable-algebraically maximal fields) is formalized in
`ValuationTheory/Tame/Corollary14_44.lean` (`HasTrivialBreadth`,
`hasTrivialBreadth_iff_breadth_eq_zero`,
`IsPseudoCauchy.eventually_val_sub_eq_of_not_isPseudoLimit`,
`IsPseudoCauchy.exists_isPseudoLimit_of_isAlgebraicType`, and **Corollary 14.44**:
`IsSeparableAlgebraicallyMaximal.isPurelyInseparable_of_isImmediate`,
`IsSeparableAlgebraicallyMaximal.inCompletion_of_isImmediate`,
`IsSeparableAlgebraicallyMaximal.hasTrivialBreadth_of_isAlgebraicType`,
`IsSeparableAlgebraicallyMaximal.existsUnique_isPseudoLimit_and_isPurelyInseparable`),
`ValuationTheory/Tame/Corollary14_45.lean` (**Corollary 14.45** / Delon [D1]:
`IsSeparableAlgebraicallyMaximal.isAlgebraicallyMaximal_completion`),
`ValuationTheory/Tame/Section14_12.lean` (**Theorem ??** in §14.12, matching §14.1:
`isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly`,
`isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly`, and the unassumed
henselianity version `isSeparableAlgebraicallyMaximal_of_forall_separable_isOExtremalPoly`),
`ValuationTheory/Tame/Proposition14_41K.lean` (unassumed-henselianity `K`-extremal sufficiency
`isSeparableAlgebraicallyMaximal_of_forall_separable_isKExtremalPoly`), and
`ValuationTheory/Tame/Elementarity14_12.lean` (**Corollary 14.46**: `sepAlgMaximalTheory`,
`models_sepAlgMaximalTheory_iff`), and `ValuationTheory/Tame/Section14_12PPoly.lean` (the closing
`p`-polynomial remarks of §§14.11–14.12 in characteristic `p > 0`, using
`theorem13_24_exists_additivePoly`:
`exists_separable_additivePoly_sub_C_not_isKExtremalPoly`,
`exists_separable_additivePoly_sub_C_not_isOExtremalPoly`,
`isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isKExtremalPoly`,
`isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isOExtremalPoly`,
`exists_additivePoly_sub_C_not_isKExtremalPoly`,
`exists_additivePoly_sub_C_not_isOExtremalPoly`,
`isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isKExtremalPoly`,
`isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isOExtremalPoly`).

- **Tame fields** (Kuhlmann §13.9 "Tame fields"). A henselian `K` is a *tame
  field* if `K̃/K` is tame, *separably tame* if `Kˢᵉᵖ/K` is tame, and *purely
  wild* if `K̃/K` is purely wild.
  - Lemma 13.33: `K` is tame iff `Kʳ = K̃`; algebraic extensions of tame fields
    are tame.
  - Lemma 13.35: every tame field is henselian, defectless and perfect.
  - Lemma 13.37: `K` is tame iff every algebraic purely wild extension is
    trivial, iff `K` is algebraically maximal, `vK` is `p`-divisible, and
    `K` is perfect.
  - Corollary 13.38: in characteristic `p > 0`, tame means algebraically
    maximal and perfect.
  - §13.10 "Separably tame fields" and §13.11 "Kaplansky fields" come after.
- **Mathlib found.** None of these notions (no match for `IsTame`,
  `PurelyWild`, or "algebraically maximal" in the Mathlib tree).
  `Mathlib/FieldTheory/PurelyInseparable/` and `Mathlib/FieldTheory/Separable.lean`
  supply (PW2) and (TE2); `IsPGroup` (`Mathlib/GroupTheory/PGroup.lean`) and
  `Nat.Coprime` supply (PW1) and (TE1).
- **Examples.** The Artin–Schreier extension is purely wild and not tame
  (`e = f = 1`, `d = p`). Kuhlmann §13.4 "Artin-Schreier extensions of
  henselian fields" treats this family.
- **Difficulty.** XL. The definitions and the (TE1)–(TE3) characterization of
  a single finite extension can start after Stage 6. Theorem 13.2 and the tame
  field results need Stage 7.

## Stage 9: upstreaming plan (steps 1–3 prepared in-repo)

Steps 1–3 are Mathlib-ready in this repository. Nothing has been opened against
Mathlib. The pin is unchanged. A scratch build against Mathlib master
`52aa05ef6593d24ba15f7b297b0d20ca83bafcc4` (Lean `v4.37.0-rc2`, 2026-12-13) is
recorded in [`docs/mathlib-bump-assessment.md`](docs/mathlib-bump-assessment.md).

Prepared here:

1. `ValuativeRel.IsRankLeOne.of_finiteDimensional` and
   `ValuativeRel.IsNontrivial.of_valuativeExtension` live in
   `ValuationTheory/RankOne.lean` (library code, not under `Examples`).
   `of_finiteDimensional` uses `ramificationIdx_ne_zero`, so it has to follow the
   fundamental inequality; only `IsNontrivial.of_valuativeExtension` can sit in
   Mathlib's `ValuativeRel/Basic.lean` before the index is defined. Mathlib's
   existing `IsRankLeOne.of_valuativeExtension` is the opposite direction
   (rank at most one on the top field implies rank at most one on the base).
2. The invariants `ramificationIdx`, `inertiaDeg`, `IsImmediate`, the identity
   instance, and tower multiplicativity stay in `ValuationTheory.lean`.
   `isMulTorsion_valueGroupQuotient` records the torsion clause of Lemma 6.13.
   `IsImmediate` matches the unnumbered definition opening §6.1. Lemma 6.1, the
   approximation criterion, is `isImmediate_iff_forall_exists_valuation_sub_lt` in
   `ValuationTheory/Tame/CoarseningImmediate.lean`.
3. Lemmas 6.12 and 6.13 stay in `ValuationTheory.lean`
   (`exists_max_val_mul`, `valuation_independence`,
   `ramificationIdx_mul_inertiaDeg_le_finrank`).

`ValuationTheory/Ramification/RamificationTower.lean` is now an import
module. The proofs of Corollary 7.17 are in `RamificationTowerPGroup.lean`,
`RamificationTowerStep.lean`, and `RamificationTowerArtinSchreier.lean`.
`import ValuationTheory.Ramification.RamificationTower` still exports the
three public theorems. `exists_normal_subgroup_index_eq_prime` is no longer
`private`; its type is unchanged.

Order, each step a separate Mathlib PR that depends only on earlier ones:

1. **Small general lemmas from the bridge.**
   `ValuativeRel.IsNontrivial.of_valuativeExtension` can sit next to
   `ValuativeExtension` in `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean`.
   `ValuativeRel.IsRankLeOne.of_finiteDimensional` depends on
   `ramificationIdx_ne_zero`, so it belongs with step 3, not in `Basic.lean`.
   Do not reuse the name `IsRankLeOne.of_valuativeExtension`: Mathlib already
   uses it for the opposite direction.
2. **The invariants.** `ramificationIdx`, `inertiaDeg`, `IsImmediate`, towers,
   and the `ValuativeExtension` identity instance, as a new file under
   `Mathlib/RingTheory/Valuation/ValuativeRel/` (Layer 0 of `docs/ROADMAP_NODE.md`).
3. **The fundamental inequality.** Lemmas 6.12 and 6.13 (Layers 1–2),
   `ramificationIdx_mul_inertiaDeg_le_finrank`, and
   `IsRankLeOne.of_finiteDimensional`, in the same directory.
4. **Uniqueness over complete rank-one fields.** `unique_valuativeRel_of_complete`,
   near `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean` or
   `Mathlib/Topology/Algebra/Valued/ValuativeRel.lean`.
5. **Stage 3 and its bridge lemma** to `Ideal.ramificationIdx` /
   `Ideal.inertiaDeg`.
6. **Stages 4–8 in order.**

Worked examples (Artin–Schreier, `ℚ_p(√p)`) stay in this repository or go to
`MathlibTest/` / `Archive/`, depending on reviewer preference. They are not
library material as written.

Other work before step 2:

- **Duplication.** About 650 lines of the `p = 2` chain in
  `Examples/ArtinSchreierDefect/Residue.lean` duplicate
  `Examples/ArtinSchreierDefect/ResidueGeneral.lean` and can be removed before
  any example material is upstreamed.
- **Conventions.** Module docstrings with references, `@[simp]` only on
  normal-form lemmas, no `Examples.*` namespace in library files, and the
  `weak.linter.mathlibStandardSet` linters (already enabled in `lakefile.toml`)
  clean.
- **Deprecations at the pin.** `Mathlib/NumberTheory/RamificationInertia/Valuation.lean`
  is a deprecated module (since 2026-10-09); its content is in
  `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean`. The
  `Ideal.sum_ramification_inertia` of
  `Mathlib/NumberTheory/RamificationInertia/Basic.lean` is deprecated in favour
  of `Mathlib/RingTheory/RamificationInertia/Basic.lean`. New code should cite
  the current files.

## Naming and notation

The rule is to follow Mathlib's naming conventions
(<https://leanprover-community.github.io/contribute/naming.html>) and Mathlib's
existing names for the same objects. Library declarations renamed in #5 keep
their old name as a `@[deprecated (since := …)] alias` in `ValuationTheory.lean`,
and statements do not change. The unused example-level aliases from that rename
have been removed.

**Done in #5** (`mathlib-naming`):

| Old name | New name | Reason |
| --- | --- | --- |
| `ValuativeExtension.ramificationIndex` | `ValuativeExtension.ramificationIdx` | Mathlib: `Ideal.ramificationIdx` |
| `ValuativeExtension.residueDegree` | `ValuativeExtension.inertiaDeg` | Mathlib: `Ideal.inertiaDeg`; Kuhlmann's "inertia degree" |
| `ramificationIndex_self`, `residueDegree_self` | `ramificationIdx_self`, `inertiaDeg_self` | follows the definitions |
| `ramificationIndex_mul`, `residueDegree_mul` | `ramificationIdx_mul_ramificationIdx`, `inertiaDeg_mul_inertiaDeg` | the `x_mul_x` form of `Module.finrank_mul_finrank`, `Ideal.ramificationIdxIn_mul_ramificationIdxIn` |
| `ramificationIndex_eq_one_iff`, `residueDegree_eq_one_iff` | `ramificationIdx_eq_one_iff`, `inertiaDeg_eq_one_iff` | follows the definitions |
| `ramificationIndex_ne_zero`, `one_le_ramificationIndex`, `residueDegree_pos` | `ramificationIdx_ne_zero`, `one_le_ramificationIdx`, `inertiaDeg_pos` | follows the definitions |
| `isImmediate_iff_ramificationIndex_eq_one_and_residueDegree_eq_one` | `isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one` | follows the definitions |
| `ValuativeExtension.tower` | `ValuativeExtension.comp` | Mathlib: `Valuation.HasExtension.comp` |
| Example names containing `ramificationIndex` / `residueDegree` / `ResidueDegree` (`localResidueDegree`, `residueDegree_eq_of_local_map`, `concrete_*`, `*_of_pow_surjective`, `*_of_square_surjective`) | same names with `ramificationIdx` / `inertiaDeg` / `InertiaDeg` | consistency |

`residueDegree` is also a Mathlib name (`AlgebraicGeometry.Scheme.Hom.residueDegree`,
in `Mathlib/AlgebraicGeometry/ResidueField.lean`), so the old name did not
clash with anything. The number-theoretic side uses `inertiaDeg`, and Stage 3's
bridge lemma compares the two directly.

Also done in #5, following the proposals Alessandro approved:

| Old name | New name | Reason |
| --- | --- | --- |
| `ValuativeExtension.fundamental_inequality` | `ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank`; `fundamental_inequality` stays as a plain alias, not deprecated | Mathlib names a theorem after its statement; the classical name is kept because README and papers cite it |
| `instIsLocalHom_integer`, `instIsScalarTower_integer` | `instIsLocalHomInteger`, `instIsScalarTowerInteger` | Mathlib instance names are `inst` + UpperCamelCase, without underscores (compare `Valuation.HasExtension.instIsScalarTowerInteger`) |
| `ValuativeExtension.subgroup_normal` (instance) | `ValuativeExtension.instNormalUnitsValueGroupWithZero` | the name Lean generates for this instance |
| `ArtinSchreierBridge.isNontrivial_of_valuativeExtension` | `ValuativeRel.IsNontrivial.of_valuativeExtension` | dot notation on the class, like Mathlib's `ValuativeRel.IsRankLeOne.of_valuativeExtension` |
| `ArtinSchreierBridge.isRankLeOne_of_finite` | `ValuativeRel.IsRankLeOne.of_finiteDimensional` | dot notation on the class; hypothesis named as in Mathlib |

None of these names exists in Mathlib at the pin.

**Names now in the library:**

| Notion | Name | Reason |
| --- | --- | --- |
| the defect `d(L/K)` | `ValuativeRel.defect` | rational-valued defect of an intermediate field, Kuhlmann (11.1) |
| defectless / tame / purely wild extension | `ValuativeRel.IsDefectlessIn`, `ValuativeRel.IsTame`, `ValuativeRel.IsPurelyWild` | Prop-valued: `Is` + UpperCamelCase |
| defectless / tame / henselian field | `ValuativeRel.IsDefectless`, `ValuativeRel.IsTameField`, `ValuativeRel.IsHenselian` | parallels `ValuativeRel.IsDiscrete`, `ValuativeRel.IsRankLeOne` |

**Notation.** Lean code uses Mathlib's notation only: `𝒪[K]`, `𝓀[K]`,
`ValueGroupWithZero K`, `valuation K`, `Module.finrank K L`; no new notation is
introduced. Docstrings write `e(L/K)`, `f(L/K)`, `d(L/K)`, `[L:K]` and `L/K`.
Kuhlmann writes `L|K`, `(vL : vK)` for `e`, `[Lv : Kv]` for `f`, and
`d(L|K, v)`. Docstrings cite Kuhlmann's form once when a definition is
introduced.

## References

- Franz-Viktor Kuhlmann, *Valuation Theory*, book in preparation, Chapters 6,
  7, 9, 11, 13, and 14 (`kuhlmannValuation`). Guiding reference from Stage 4 on.
- N. Bourbaki, *Commutative Algebra*, Chapter VI (`bourbaki1989b`).
- J.-P. Serre, *Local Fields*, Chapter II, §2 (`serreLocalFields`).
- A. J. Engler and A. Prestel, *Valued Fields* (`englerPrestel2005`), for an
  approximation-theorem route to Stage 5.
