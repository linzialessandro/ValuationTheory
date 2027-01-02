# Differences from Kuhlmann's *Valuation Theory*

This page records the known differences between this formalization and Franz-Viktor Kuhlmann's
*Valuation Theory*. Paths are relative to the repository root, with line numbers as of the
revision that introduced this page. Results not formalized at all are tracked in
[ROADMAP.md](../ROADMAP.md);
the [Kuhlmann index](kuhlmann-index.md) lists the formalized results.

Theorem 14.47 is coming in a separate pull request.

## Additional or modified hypotheses

- **Theorem 14.36.** `HasSeparableCompletion` packages the finite-defectless consequence of the
  book's hypothesis that `K^c | K` is separable. The converse implication has not been checked.
  The Lean theorem also assumes `[IsHenselian K]`, which the book's statement does not mention
  (§14.10).
  Sources: `ValuationTheory/Tame/Theorem14_36.lean:29`,
  `ValuationTheory/Tame/Theorem14_36.lean:89`,
  `ROADMAP.md:1215`, `docs/kuhlmann-index.md:1334`.
- **Theorem 14.19(c).** The hypothesis `IsImmediateIn K K⟮ϑ₁⟯` is stated explicitly. It is carried
  over from Proposition 14.15, which Kuhlmann cites in the proof; the module documentation records
  a counterexample without it.
  Source: `ValuationTheory/Tame/ArtinSchreierDeformation.lean:25`.
- **Lemma 13.6.** The residue-field perfectness and density conclusions assume a nontrivial
  valuation. The module documentation notes that this is needed for the trivial valuation on an
  imperfect field.
  Source: `ValuationTheory/Tame/ArtinSchreierPurelyWild.lean:22`.
- **Lemma 13.48.** The restricted valuation on `k` is assumed nontrivial. The docstring notes that
  this is needed for surjectivity on residue fields.
  Source: `ValuationTheory/Tame/Lemma13_48.lean:146`.
- **Proposition 14.40.** The equivalence is stated under `[IsHenselian K]`, because
  `IsAlgebraicallyMaximal` requires that instance.
  Source: `ROADMAP.md:1237`.
- **Example 14.30.** The immediacy statements use the additional hypothesis `[IsAlgClosed k]`,
  which makes the residue field algebraically closed.
  Sources: `ValuationTheory/Tame/Example14_30Remark.lean:26`,
  `ValuationTheory/Tame/Example14_30Remark.lean:242`.
- **§13.11, additive polynomials.** The definition of a `p`-closed field requires the additive
  polynomial to be nonzero, because the zero polynomial gives `0 - C c`, which has no root when
  `c ≠ 0`.
  Source: `ValuationTheory/Tame/AdditivePolynomial.lean:65`.
- **Lemmas 8.1(d), 8.2, and 8.4.** `isImmediateType_approxType_iff` (Lemma 8.1(d)) and
  `not_isImmediateType_of_isVsDefectless` (Lemma 8.2) state `a ∉ Set.range (algebraMap K L)`
  explicitly, since for `c ∈ K` the trivial type `at(c, K)` is immediate by `(ATVI)`+`(ATRI)`
  while `v(c - c) = 0` has no strictly smaller value.
  `isValuativelyDenseIn_of_isImmediate_of_isDiscrete` (Lemma 8.4) is stated under
  `[IsDiscrete K] [IsRankLeOne K]`.
  Source: `ValuationTheory/Tame/ApproximationType.lean`.
- **Theorems 8.24, 8.26, and Corollary 8.25.** The nontriviality hypothesis `¬ A.IsTrivial` is
  stated explicitly, matching Kuhlmann §8.6's convention that immediate approximation types are
  non-trivial (since for `c ∈ K` the trivial type `at(c, K)` satisfies `IsImmediateType`).
  Sources: `ValuationTheory/Tame/ApproximationTypeTranscendental.lean`,
  `ValuationTheory/Tame/ApproximationTypeAlgebraic.lean`.
- **Lemma 8.12.** `IsPseudoCauchy.exists_root_isPseudoLimit_of_not_fixesVal` adds the hypothesis
  that the pseudo-Cauchy sequence has no pseudo-limit in `K` (`¬ ∃ a : K, IsPseudoLimitIn c a`),
  which Kuhlmann's statement does not assume. This hypothesis is a convenience for the formal proof
  and is not needed for the mathematical statement: the proof passes through the associated
  approximation type, which the formalization relates to the sequence under this assumption. The
  book proves the lemma in general by factoring the polynomial over the algebraic closure.
  Source: `ValuationTheory/Tame/PseudoCauchyKaplansky.lean`.

## Conventions and equivalent formulations

- **Infinite ramification index and residue degree.** `ramificationIdx` and `inertiaDeg` take values
  in `ℕ`. An infinite value is recorded as `0`, following `Module.finrank` and `Subgroup.index`.
  Sources: `ValuationTheory.lean:51`, `ValuationTheory.lean:152`,
  `ValuationTheory.lean:161`, `README.md:33`.
- **Multiplicative valuations.** Kuhlmann writes valuations additively; this library uses
  Mathlib's multiplicative convention, which reverses inequalities.
  Sources: `ValuationTheory/Tame/ArtinSchreier.lean:17`,
  `ValuationTheory/Tame/Extremal.lean:19`, `ROADMAP.md:773`.
- **Krasner constant.** When every automorphism fixes `a`, the Krasner constant is `0`,
  corresponding to `∞` in additive notation.
  Source: `ValuationTheory/Tame/Diameter.lean:97`.
- **Action on valuations.** `σ • w` is the pullback of `w` along `σ⁻¹`, so that the resulting
  valuation subring is the pointwise image under `σ`.
  Source: `ValuationTheory/ExtensionDictionary.lean:241`.
- **Henselian fields.** `IsHenselian` is based on the simple-root form of Hensel's lemma on the
  valuation ring. Kuhlmann defines henselianity by uniqueness of extensions to algebraic
  extensions. The equivalence is the content of Theorem 9.1.
  Sources: `ValuationTheory/Henselian/Defs.lean:14`, `ROADMAP.md:195`.
- **Characteristic exponent in (TE1) and (PW1).** These conditions use the residue characteristic
  exponent `ringExpChar 𝓀[K]`, as in Lemma 7.29. The book's wording "of `K`" is read in this way.
  Sources: `ROADMAP.md:673`, `ROADMAP.md:702`.
- **Supernatural numbers.** Corollary 11.18 is expressed through finite subextensions, since the
  pinned Mathlib has no supernatural-number type.
  Sources: `ValuationTheory/Defect/OstrowskiInfinite.lean:13`, `ROADMAP.md:466`.
- **Pseudo-Cauchy sequences (§§8.2–8.4).** Pseudo-Cauchy sequences are indexed by arbitrary
  nonempty linear orders without a maximum element (`[LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]`)
  rather than limit ordinals, and Proposition 8.11 (`fixesVal_or_eventually_strictAnti_eval`)
  formalizes the valuation dichotomy (eventually fixed or eventually strictly decreasing in
  multiplicative notation).
  Sources: `ValuationTheory/Tame/PseudoCauchyBasic.lean`,
  `ValuationTheory/Tame/PseudoCauchyKaplansky.lean`.

## Restricted forms and partial coverage

- **Corollary 6.10.** Both the finite forms (`ValuationTheory/Tame/Corollary6_10.lean`) and the
  arbitrary-degree vs-defectless form (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`) are
  formalized, proved via spherical completeness and Theorem 8.28 rather than maximal immediate
  extensions directly. The defectless form still requires uniqueness of the valuation extension,
  without which it does not hold in general.
  Sources: `docs/kuhlmann-index.md`, `ValuationTheory/Tame/Corollary6_10.lean:34`,
  `ValuationTheory/Tame/Corollary6_10Arbitrary.lean`, `ROADMAP.md:945`.
- **Lemma 6.5.** Both halves are formalized: the subextension half as `IsVsDefectless.subextension`
  (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`) and the transitivity half as
  `IsVsDefectless.trans` (`ValuationTheory/Tame/Lemma6_5.lean`), with the same hypotheses as the
  book.
  Sources: `ValuationTheory/Tame/Corollary6_10Arbitrary.lean`,
  `ValuationTheory/Tame/Lemma6_5.lean`, `docs/kuhlmann-index.md`.
- **Lemma 6.51.** Used within the compactness argument for Theorems 6.52–6.53; not packaged as a
  separate named lemma.
  Source: `docs/kuhlmann-index.md:107`.
- **Lemmas 6.30 and 6.35.** Formalized for finite standard valuation-transcendence bases only.
  Sources: `docs/kuhlmann-index.md:81`, `docs/kuhlmann-index.md:88`.
- **Lemma 11.25.** Lemma 11.25 is stated with automorphisms of
  `AlgebraicClosure`, which agree with the absolute Galois groups in characteristic zero.
  Source: `ROADMAP.md:424`.
- **Lemma 7.46 and equation (7.22).** Lemma 7.46 is formalized for parts (a) and (c) over
  separable extensions; part (b) for general inseparable `K'/K` and part (d) are not formalized.
  Equation (7.22) is formalized for separable `K'/K` (`q_i = 1`).
  Sources: `docs/kuhlmann-index.md:405`, `docs/kuhlmann-index.md:479`.
- **Proposition 8.11.** Only the valuation dichotomy is formalized
  (`IsPseudoCauchy.fixesVal_or_eventually_strictAnti_eval`): the values of `f(aν)` are eventually
  fixed or eventually strictly decreasing in multiplicative notation. The other half, that
  `(f(aν))` is ultimately a pseudo-Cauchy sequence, is not formalized.
  Source: `ValuationTheory/Tame/PseudoCauchyKaplansky.lean`.
- **Lemmas 8.8–8.10 and 8.14–8.16.** These lemmas are not packaged as separate declarations.
  Sources: `docs/kuhlmann-index.md`, `ValuationTheory/Tame/PseudoCauchyBasic.lean`,
  `ValuationTheory/Tame/PseudoCauchyKaplansky.lean`.
- **Lemma 8.20.** The union-of-chains construction is used for Theorem 8.22; it is not packaged
  as a separate statement of Lemma 8.20.
  Source: `docs/kuhlmann-index.md:513`.
- **§9.14, core valuation.** `coreValuativeRel` matches Kuhlmann's `v_c` literally when `K` is
  henselian (where `K^h = K`). For a general valued field, the core valuation is obtained by
  restricting from the henselization `K^h`.
  Source: `ValuationTheory/Henselian/CoreValuation.lean:17`.
- **Lemma 11.2 and Lemma 24.14.** The source docstrings cite these results as "cf.".
  Sources: `docs/kuhlmann-index.md:640`, `docs/kuhlmann-index.md:1485`.
- **Theorem 11.12.** Formalized in defectless form, together with an inseparably defectless
  variant. The Chapter 11 statement is not separated into typeclasses for separably and
  inseparably defectless fields.
  Sources: `docs/kuhlmann-index.md:694`, `ROADMAP.md:468`.
- **Lemma 11.17.** `exists_defect_eq_pow` assumes a finite extension, whereas Kuhlmann states the
  lemma for h-finite extensions. The same file also provides h-finite forms.
  Sources: `ValuationTheory/Defect/OstrowskiLemmaGeneral.lean:19`,
  `ValuationTheory/Defect/OstrowskiLemmaGeneral.lean:174`.
- **Corollary 11.18.** Formalized for finite normal extensions and for finite subextensions of
  arbitrary-degree extensions.
  Source: `docs/kuhlmann-index.md:720`.
- **Corollary 11.19.** Formalized for immediate algebraic extensions of henselian fields. The
  sentence about approximation types is not formalized.
  Sources: `docs/kuhlmann-index.md:727`, `ROADMAP.md:463`.
- **Lemma 11.22.** The type-level form assumes `Z ≤ K₀`, working above the decomposition field
  instead of passing to `K₀^h`; the defect form takes `K₀ = K`. The general defect form for
  `K ⊆ K₀ ⊆ K₁ ⊆ (Ω|K)^r` is not stated.
  Sources: `docs/kuhlmann-index.md:741`, `ROADMAP.md:413`.
- **Lemma 11.78 and Theorem 11.79.** Formalized for a henselian base and `Ω = K̃`. The book allows
  any normal `Ω/K` over any valued field. The separably defectless variant of Theorem 11.79 is
  not stated as such; an inseparably defectless form is in `InseparablyDefectlessTransfer.lean`.
  Sources: `ValuationTheory/Defect/ShiftingDefect.lean:18`,
  `ValuationTheory/Defect/ShiftingDefectless.lean:44`,
  `docs/kuhlmann-index.md:785`, `docs/kuhlmann-index.md:792`.
- **Lemma 13.4.** Formalized for a henselian base and `Ω = K̃`. Its second sentence is read with
  the tame extension `F` in place of the finite extension `L`.
  Sources: `docs/kuhlmann-index.md:854`, `ValuationTheory/Tame/DefectShift.lean:107`,
  `ROADMAP.md:693`.
- **Lemma 13.5.** `IsPurelyWild` is defined for algebraic extensions `L`, inside `K̃`. The converse
  directions are proved for such algebraic extensions.
  Sources: `ValuationTheory/Tame/Defs.lean:96`, `ROADMAP.md:696`.
- **Corollary 13.39.** Formalizes existence and cardinality; the valuation-transcendence-basis
  clause is not formalized.
  Source: `docs/kuhlmann-index.md:1007`.
- **Corollary 13.45.** Formalizes uniqueness of the perfect hull, containment of immediate
  algebraic extensions, and density; the approximation-type remark is not formalized.
  Source: `docs/kuhlmann-index.md:1034`.
- **Example 14.13.** The concrete properties are formalized; the abstract approximation-type
  predicate `at(a, K)` is not in the library.
  Source: `docs/kuhlmann-index.md:1180`.
- **Example 14.30.** The closing remark on the Generalized Stability Theorem is out of scope.
  Source: `docs/kuhlmann-index.md:1268`.
- **§§14.11–14.12 (`p`-polynomial remarks).** Formalized in
  `ValuationTheory/Tame/Section14_12PPoly.lean` under `[IsHenselian K]`, `[Fact p.Prime]`, and
  `[CharP K p]`. Because `IsPPolynomial p` in `AdditivePolynomial.lean` excludes the constant term
  for `p > 0` (matching `IsAdditivePolynomial p`), general `p`-polynomials with constant term are
  written `A - C c` with `IsAdditivePolynomial p A`.
  Source: `ValuationTheory/Tame/Section14_12PPoly.lean`.
- **Lemma 24.37.** Only the finite-approximation fragment used in Lemma 11.11 is formalized.
  Source: `docs/kuhlmann-index.md:1496`.

## Differences in reading, formulas, and constructions

- **§13.11 remark involving (KAP3).** The book remarks that a field with no extension of degree
  `p` is Kaplansky. This remark is refuted by `kaplanskyRemark_counterexample`. (KAP1) and (KAP2)
  follow from that hypothesis; for (KAP3), the formalization of the remark uses the stronger
  hypothesis that there is no finite extension of degree divisible by `p`.
  The counterexample takes `K` to be the compositum of the finite Galois 2-extensions of the
  perfect closure of `𝔽₄(t)`, with the trivial valuation. Then `K` has no extension of degree 2.
  The splitting field of `X⁴ + tX + t` over `𝔽₄(t)` has degree 12 and is linearly disjoint from
  `K`, so `K` has a separable extension of degree 12 and (KAP3) fails for the residue field.
  Sources: `docs/kuhlmann-index.md:1058`,
  `ValuationTheory/Tame/KaplanskyRemarkCounterexample.lean`,
  `ValuationTheory/Tame/KaplanskyAlgebraic.lean:454`,
  `ValuationTheory/Tame/KaplanskyAlgebraic.lean:495`, `ROADMAP.md:939`.
- **Lemma 13.4.** The literal reading of the second sentence does not hold in general; see the
  entry for Lemma 13.4 above.
  Sources: `ValuationTheory/Tame/DefectShift.lean:107`, `ROADMAP.md:693`.
- **Example 14.13.** For `b_i = a + t + ⋯ + t^(p^i)`, p. 365 gives the formulas
  `b_i^p - b_i - t^(p^i) = 0` and `v_t(b_i) = p^i v_t(t)`. The formalization uses
  `b_i^p - b_i = t^(p^(i+1))` and the corresponding valuation.
  Source: `ValuationTheory/Tame/Example14_13Approx.lean:21`.
- **Example 14.34.** The field `L` is chosen by Zorn's lemma rather than as a transfinite tower.
  The printed citations Corollary 15.27, Lemma 15.29, and Corollary 15.23 are mapped to
  Proposition 14.17, Lemma 14.28, and Corollary 14.16.
  Sources: `docs/kuhlmann-index.md:1312`,
  `ValuationTheory/Tame/Example14_34Completion.lean:21`.
- **Example 14.35.** The base `k(t)^r` is realized as `absoluteRamificationField` of
  `Henselization (RatFunc k)`, because `absoluteRamificationField` requires a henselian base.
  Source: `docs/kuhlmann-index.md:1328`.

- **Theorem 14.47.** The printed text says "`v_c^K` is the finest of all coarsenings `w` of `v_h^K` such that `Kw` is real closed"; with `≤` meaning coarser-than, the proof gives that `v_c^K` is the coarsest such coarsening (`v_c^K ≤ w ↔ Kw` is real closed for `w ≤ v_h^K`). The formalization states the equivalence.
  Sources: `ValuationTheory/Tame/Theorem14_47.lean`, `docs/kuhlmann-index.md`.
- **Theorem 14.49.** The statement of (4) says that if `v_h^K` is trivial then `(K, v)` is almost maximal. The last line of the proof says that `(K, v)` is almost complete. The formalization follows the statement: almost maximal means that the completion is maximal.
  Sources: `ValuationTheory/Tame/Theorem14_49.lean`, `docs/kuhlmann-index.md`.
- **Examples 14.50 and the paragraph after (14.22).** Continuum cardinality `#M = 𝔠` (left to the reader in the book via transcendence degree `2^ℵ₀`) is proved directly via Lemma 8.21 (`card_le_of_isImmediate`) and spherical completeness (`continuum_le_mk_of_isMaximalField`). Non-henselianity of nontrivial valuations on `ℝ` is proved directly via `charZero_residueField_of_isSemireal`, Hensel's lemma, and the Archimedean property rather than Corollary 10.17. The mixed-characteristic example uses `AlgebraicClosure ℚ` with the `p`-adic valuation rather than an embedding `ℚ(x) ↪ ℚ_p`, giving the same maximal immediate extension cardinality `𝔠` and residue characteristic `p`. The composite variant with nontrivial henselian part is formalized on `ℂ((t))|ℝ((t))` using `laurentSeriesValuativeRel` as the nontrivial henselian valuation `v'`, proving `henselianPart vK = laurentSeriesValuativeRel ℝ` (rather than an arbitrary nontrivial henselian `v'`), while the post-(14.22) reduction remains out of scope pending Corollary 24.56 (Chapter 24).
  Sources: `ValuationTheory/Tame/Example14_50Base.lean`, `ValuationTheory/Tame/Example14_50.lean`, `ValuationTheory/Tame/Example14_50CompositeBase.lean`, `ValuationTheory/Tame/Example14_50Composite.lean`, `docs/kuhlmann-index.md`.

## Results formalized in a stronger form

- **Lemma 7.9(f).** The docstring describes the formalized version as strengthened.
  Source: `ValuationTheory/Henselian/DecompositionFieldProps.lean:18`.
