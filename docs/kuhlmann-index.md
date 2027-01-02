# Kuhlmann index

Numbered results from Franz-Viktor Kuhlmann, *Valuation Theory*
(July 14, 2011 chapter files) that are formalized in this repository.
Each entry lists declarations that state the item or are direct parts
or helpers of it. Declarations that only use or cite the item are omitted.
Partial coverage is marked. Declaration names are the Lean names in the
listed files. Sub-parts are folded under the parent item.

The book’s numbering is not final; each entry keeps the number used
in the Lean sources.

## Chapter 4

### Corollary 4.11

- `instNonemptyExtensions`, `instNonemptyLyingOver` (`ValuationTheory/ExtensionDictionary.lean`)
- `subsingleton_lyingOver_of_algHom` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Theorem 4.14

- `isIntegral_of_forall_mem` (`ValuationTheory/Conjugacy.lean`)

## Chapter 5

### Lemma 5.6

- `exists_valuation_algebraMap_eq_of_unique_val_root` (`ValuationTheory/Henselian/Approximation.lean`)

Lemma 5.6(d):

- `exists_valuation_algebraMap_eq_of_unique_val_root` (`ValuationTheory/Henselian/Approximation.lean`)

## Chapter 6. Valued field extensions

### Lemma 6.1

- `isImmediate_iff_forall_exists_valuation_sub_lt` (`ValuationTheory/Tame/CoarseningImmediate.lean`)

### Lemma 6.5

- `IsVsDefectless.subextension` (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`)
- `IsVsDefectless.trans` (`ValuationTheory/Tame/Lemma6_5.lean`)

Both halves are formalized (Lemma 6.5 complete).

### Lemma 6.6

- `isVsDefectless_iff_forall_finite_intermediateField` (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`)

### Lemma 6.7

- `exists_min_valuation_sub_of_isValuationBasis_subspace`, `exists_min_valuation_sub_of_isVsDefectless` (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`)

### Lemma 6.8

- `isImmediate_sup_of_finite_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/ImmediateCompositum.lean`)
- `finrank_sup_eq_and_isDefectlessIn_of_isImmediate` (`ValuationTheory/Tame/ImmediateCompositumDefectless.lean`)
- `isImmediate_sup_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/ImmediateCompositumInfinite.lean`)
- `lifted_valuationBasis_independent`, `linearIndependent_lifted_valuationBasis` (`ValuationTheory/Tame/Lemma14_26.lean`)
- `isImmediate_compositum_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/Lemma14_26Immediacy.lean`)

### Corollary 6.10

- `exists_isValuationBasis_of_isDefectlessIn_of_valuativeExtension`, `isSphericallyComplete_of_isValuationBasis_of_isSphericallyComplete`, `isMaximalField_of_isValuationBasis_of_isMaximalField`, `corollary6_10_of_mul_eq_finrank`, `corollary6_10_of_isDefectlessIn` (`ValuationTheory/Tame/Corollary6_10.lean`)
- `IsVsDefectless`, `isSphericallyComplete_of_isVsDefectless`, `isMaximalField_of_isVsDefectless`, `isSphericallyComplete_of_forall_isValuationBasis`, `corollary6_10_of_forall_isValuationBasis`, `corollary6_10_of_forall_isDefectlessIn`, `corollary6_10_of_isHenselian_of_forall_isDefectlessIn` (`ValuationTheory/Tame/Corollary6_10Arbitrary.lean`)

The arbitrary-degree vs-defectless form is formalized, together with the finite and algebraic valuation-basis and defectless forms; the defectless form requires uniqueness of the valuation extension.

### Lemma 6.12

- `valuation_independence`, `exists_max_val_mul`, `linearIndependent_of_val_distinct_coset` (`ValuationTheory.lean`)

### Lemma 6.13

- `ramificationIdx_mul_inertiaDeg_le_finrank`, `finite_residueField_extension`, `finite_valueGroup_quotient`, `inertiaDeg_pos`, `isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one`, `isMulTorsion_valueGroupQuotient`, `ramificationIdx_ne_zero` (`ValuationTheory.lean`)
- `ValuativeRel.IsRankLeOne.of_finiteDimensional` (`ValuationTheory/RankOne.lean`)

### Corollary 6.15

- `mapValueGroupWithZero_surjective_of_divisible_of_algebraic`, `mapValueGroupWithZero_surjective_of_divisible_of_finite` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 6.16

- `inertiaDeg_mul_inertiaDeg`, `ramificationIdx_mul_ramificationIdx` (`ValuationTheory.lean`)
- `extensionInertiaDeg_extensionsEquivSigma_symm`, `extensionRamificationIdx_extensionsEquivSigma_symm` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 6.17

- `isDefectlessIn_of_isValuationBasis` (`ValuationTheory/Tame/FiniteInseparability.lean`)
- `IsValuationBasis`, `exists_isValuationBasis_of_isDefectlessIn`, `exists_isValuationBasis_of_mul_eq_finrank` (`ValuationTheory/Tame/ValuationBasis.lean`)

### Lemma 6.30

- `algebraicIndependent_sum_elim` (`ValuationTheory/Tame/StandardValuationTranscendence.lean`)

Partial: Finite standard valuation-transcendence bases only.

### Lemma 6.35

- `eq_of_val_mul_zpow_eq`, `exists_val_eq_mul_zpow_of_mem_adjoin`, `mem_adjoin_residue_iff_exists_mem_adjoin`, `mem_sup_closure_iff_exists_mem_adjoin`, `residueOfValOne_mem_adjoin_of_mem_adjoin`, `residue_mem_adjoin_of_mem_adjoin`, `val_mem_sup_closure_of_mem_adjoin` (`ValuationTheory/Tame/StandardValuationGroup.lean`)
- `exists_max_val_aeval`, `valuation_aeval_eq_sup'` (`ValuationTheory/Tame/StandardValuationTranscendence.lean`)

Partial: Finite standard valuation-transcendence bases only.

### Lemma 6.44

- `exists_pow_eq_of_isAlgClosed`, `isAlgClosed_residueField` (`ValuationTheory/Ramification/Absolute.lean`)

### Lemma 6.49

- `isMaximal_idealOfLyingOver` (`ValuationTheory/Conjugacy.lean`)

### Lemma 6.50

- `isMaximal_idealOfLyingOver`, `eq_of_mem_lyingOver`, `exists_isIntegral_mul_eq`, `idealOfLyingOver_injective` (`ValuationTheory/Conjugacy.lean`)
- `isLocalization_atPrime_idealOfLyingOver` (`ValuationTheory/Ostrowski/IdealBridge.lean`)

### Lemma 6.51

- `exists_smul_eq_of_mem_lyingOver` (`ValuationTheory/Conjugacy.lean`)

Partial: Used in the compactness argument for Theorems 6.52–6.53; not packaged as a separate named lemma.

### Theorem 6.52

- `exists_smul_eq_of_mem_lyingOver`, `exists_comap_eq_of_mem_extensions`, `isPretransitive_extensions`, `isPretransitive_lyingOver` (`ValuationTheory/Conjugacy.lean`)
- `subsingleton_extensions_iff_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_comap_eq`, `subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_mem_comap_eq`, `subsingleton_lyingOver_iff_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top` (`ValuationTheory/Henselian/Decomposition.lean`)

### Corollary 6.54

- `exists_comap_eq_of_mem_extensions`, `isPretransitive_extensions` (`ValuationTheory/Conjugacy.lean`)

### Corollary 6.55

- `extensionInertiaDeg_eq_of_normal`, `extensionRamificationIdx_eq_of_normal` (`ValuationTheory/Ostrowski/Invariants.lean`)

### Corollary 6.56

- `instFiniteExtensions`, `instFiniteLyingOver` (`ValuationTheory/Ostrowski/Finite.lean`)
- `natCard_extensions_le_finrank`, `natCard_lyingOver_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Corollary 6.57

- `instSubsingletonExtensions`, `instSubsingletonLyingOver` (`ValuationTheory/Conjugacy.lean`)
- `subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 6.58

- `lyingOverEquivPrimesOver` (`ValuationTheory/Ostrowski/IdealBridge.lean`)

### Corollary 6.59

- `eq_of_le_of_mem_lyingOver` (`ValuationTheory/Conjugacy.lean`)

### Lemma 6.60

- `exists_residue_eq_of_lyingOver` (`ValuationTheory/Henselian/Approximation.lean`)

### Lemma 6.61

- `exists_algEquiv_residue_eq`, `exists_algEquiv_residue_eq_of_aeval_minpoly`, `instNormalResidueField` (`ValuationTheory/Ramification/ResidueNormal.lean`)

### Lemma 6.65

- `IsSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

## Chapter 7. Ramification theory

### Theorem 7.2

- `isClosed_decompositionSubgroup` (`ValuationTheory/Henselian/DecompositionField.lean`)
- `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`, `instNormalInertiaSubgroup`, `isClosed_inertiaGroup`, `mem_inertiaGroup_iff` (`ValuationTheory/Ramification/Inertia.lean`)
- `ker_inertiaPairingHom` (`ValuationTheory/Ramification/InertiaPairing.lean`)
- `conj_mem_ramificationGroup_of_mem_decompositionSubgroup`, `instNormalRamificationGroupSubgroupOfDecomposition`, `instNormalRamificationGroupSubgroupOfInertia`, `isClosed_ramificationGroup`, `ker_ramificationPairingHom`, `mem_ramificationGroup_iff`, `ramificationGroup` (`ValuationTheory/Ramification/RamificationGroup.lean`)

Theorem 7.2(a):

- `isClosed_decompositionSubgroup` (`ValuationTheory/Henselian/DecompositionField.lean`)

Theorem 7.2(b):

- `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`, `instNormalInertiaSubgroup`, `isClosed_inertiaGroup`, `mem_inertiaGroup_iff` (`ValuationTheory/Ramification/Inertia.lean`)

Theorem 7.2(c):

- `ker_inertiaPairingHom` (`ValuationTheory/Ramification/InertiaPairing.lean`)
- `conj_mem_ramificationGroup_of_mem_decompositionSubgroup`, `instNormalRamificationGroupSubgroupOfDecomposition`, `instNormalRamificationGroupSubgroupOfInertia`, `isClosed_ramificationGroup`, `ker_ramificationPairingHom`, `mem_ramificationGroup_iff`, `ramificationGroup` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Corollary 7.4

- `decompositionField_smul`, `decompositionSubgroup_smul`, `mem_decompositionSubgroup_smul_iff` (`ValuationTheory/Henselian/DecompositionField.lean`)
- `inertiaField_smul`, `ramificationField_smul` (`ValuationTheory/Ramification/FixedFields.lean`)
- `inertiaGroup_smul`, `mem_inertiaGroup_smul_iff` (`ValuationTheory/Ramification/Inertia.lean`)
- `mem_ramificationGroup_smul_iff`, `ramificationGroup_smul` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Lemma 7.6

- `decompositionField_le_inertiaField`, `decompositionField_le_ramificationField`, `inertiaField_le_ramificationField`, `isGalois_inertiaField_over_decompositionField`, `isGalois_ramificationField_over_decompositionField`, `isGalois_ramificationField_over_inertiaField` (`ValuationTheory/Ramification/FixedFields.lean`)
- `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`, `inertiaGroup_le_decompositionSubgroup`, `instNormalInertiaSubgroup` (`ValuationTheory/Ramification/Inertia.lean`)
- `conj_mem_ramificationGroup_of_mem_decompositionSubgroup`, `instNormalRamificationGroupSubgroupOfDecomposition`, `instNormalRamificationGroupSubgroupOfInertia`, `ramificationGroup_le_decompositionSubgroup`, `ramificationGroup_le_inertiaGroup` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Lemma 7.7

- `decompositionField_intermediateField_restrictScalars`, `inertiaField_intermediateField_restrictScalars`, `map_decompositionSubgroup_intermediateField`, `map_inertiaGroup_intermediateField`, `map_ramificationGroup_intermediateField`, `mem_decompositionSubgroup_intermediateField_iff`, `mem_inertiaGroup_intermediateField_iff`, `mem_ramificationGroup_intermediateField_iff`, `ramificationField_intermediateField_restrictScalars` (`ValuationTheory/Ramification/Functorial.lean`)

### Corollary 7.8

- `lift_inertiaField_le_inf`, `lift_ramificationField_le_inf`, `map_restrictNormalHom_inertiaGroup_le`, `map_restrictNormalHom_ramificationGroup_le` (`ValuationTheory/Ramification/Functorial.lean`)

### Lemma 7.9

- `comap_smul_decompositionField_eq_iff`, `comap_smul_decompositionField_ne_of_notMem`, `subsingleton_extensions_decompositionField`, `subsingleton_extensions_iff_decompositionField_eq_bot`, `subsingleton_extensions_iff_decompositionField_le`, `subsingleton_lyingOver_decompositionField`, `subsingleton_lyingOver_iff_decompositionField_eq_bot`, `subsingleton_lyingOver_iff_decompositionField_le` (`ValuationTheory/Henselian/DecompositionField.lean`)
- `algHom_eq_of_comap_eq_smul`, `natCard_extensions_eq_finrank_decompositionField`, `natCard_lyingOver_eq_finrank_decompositionField` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

Lemma 7.9(a):

- `subsingleton_extensions_decompositionField`, `subsingleton_lyingOver_decompositionField` (`ValuationTheory/Henselian/DecompositionField.lean`)

Lemma 7.9(b):

- `comap_smul_decompositionField_eq_iff` (`ValuationTheory/Henselian/DecompositionField.lean`)

Lemma 7.9(c):

- `comap_smul_decompositionField_ne_of_notMem` (`ValuationTheory/Henselian/DecompositionField.lean`)

Lemma 7.9(d):

- `subsingleton_extensions_iff_decompositionField_eq_bot`, `subsingleton_extensions_iff_decompositionField_le`, `subsingleton_lyingOver_iff_decompositionField_eq_bot`, `subsingleton_lyingOver_iff_decompositionField_le` (`ValuationTheory/Henselian/DecompositionField.lean`)

Lemma 7.9(e):

- `natCard_extensions_eq_finrank_decompositionField`, `natCard_lyingOver_eq_finrank_decompositionField` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

Lemma 7.9(f):

- `algHom_eq_of_comap_eq_smul` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Theorem 7.9

- `henselization_isHenselian` (`ValuationTheory/Henselian/Henselization.lean`)

### Lemma 7.10

- `decompositionField_inf_eq_lift`, `map_restrictNormalHom_decompositionSubgroup` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Lemma 7.12

- `isImmediate_decompositionField` (`ValuationTheory/Henselian/Immediate.lean`)
- `isImmediate_decompositionField_of_finiteDimensional` (`ValuationTheory/Henselian/ImmediateFinite.lean`)

### Theorem 7.13

- `residueAutHom_surjective`, `decompositionQuotientInertiaEquiv` (`ValuationTheory/Ramification/ResidueSurjective.lean`)
- `finrank_eq_inertiaDeg_of_le_inertiaField`, `ramificationIdx_eq_one_of_le_inertiaField` (`ValuationTheory/Ramification/InertiaDegree.lean`)
- `fieldRange_residueField_inertiaField_eq_separableClosure`, `finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField`, `inertiaFieldGalEquiv`, `isGalois_residueField_of_finite_normal_le_inertiaField`, `isPurelyInseparable_residueField_inertiaField`, `isSeparable_residueField_inertiaField`, `mapValueGroupWithZero_inertiaField_surjective`, `ramificationIdx_eq_one_of_finite_normal_le_inertiaField` (`ValuationTheory/Ramification/InertiaField.lean`)

### Lemma 7.14

- `inertiaField_inf_eq_lift`, `map_restrictNormalHom_inertiaGroup` (`ValuationTheory/Ramification/ResidueSurjective.lean`)

### Lemma 7.15

- `isPGroup_valueGroupQuotient_of_isProPGroup`, `isPGroup_valueGroupQuotient_of_isPurelyInseparable`, `isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar` (`ValuationTheory/Ramification/ValueGroupPGroup.lean`)

### Theorem 7.16

- `isProPGroup_ramificationGroup`, `isPGroup_ramificationGroup`, `isProPGroup_gal_separableClosure_over_ramificationField`, `ramificationField_eq_top_of_charZero`, `ramificationGroup_eq_bot_of_charZero` (`ValuationTheory/Ramification/RamificationGroupP.lean`)
- `exists_finrank_ramificationField_eq_pow`, `isPGroup_valueGroupQuotient_ramificationField`, `isPurelyInseparable_residueField_ramificationField` (`ValuationTheory/Ramification/RamificationFieldP.lean`)

### Corollary 7.17

- `exists_tower_artinSchreier_or_purelyInseparable` (`ValuationTheory/Ramification/RamificationTowerArtinSchreier.lean`)
- `exists_tower_normal_finrank_eq_residueExpChar` (`ValuationTheory/Ramification/RamificationTowerStep.lean`)

### Lemma 7.18

- `isMulCommutative_gal_ramificationField_over_inertiaField`, `isMulCommutative_inertiaQuotientRamification` (`ValuationTheory/Ramification/RamificationPairing.lean`)
- `coprime_card_gal_ramificationField_over_inertiaField`, `isProPPrimeGroup_gal_ramificationField_over_inertiaField`, `le_ramificationGroup_of_isProPGroup`, `sylow_eq_ramificationGroup_of_finite` (`ValuationTheory/Ramification/RamificationSylow.lean`)

### Theorem 7.19

- `ramificationPairingVEquiv`, `finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension`, `gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient`, `inertiaQuotientRamificationEquivHom`, `isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField`, `mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one`, `ramificationPairingVHom_surjective`, `residueFieldInertiaEquivRamification`, `residueField_ramificationField_surjective`, `valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/TameQuotient.lean`)
- `tame_abelian_galois_properties` (`ValuationTheory/Ramification/TameAbelian.lean`)
- `tame_abelian_mem_fixingSubgroup_iff` (`ValuationTheory/Ramification/TameCore.lean`)
- `tame_finite_galois_core` (`ValuationTheory/Ramification/TameFinite.lean`)

### Lemma 7.20

- `map_restrictNormalHom_ramificationGroup`, `ramificationField_inf_eq_lift` (`ValuationTheory/Ramification/RamificationRestrict.lean`)

### Corollary 7.21

- `isProPPrimeGroup_gal_inertiaField_over_decompositionField`, `isProPPrimeGroup_gal_ramificationField_over_decompositionField` (`ValuationTheory/Ramification/RamificationProPPrime.lean`)

### Corollary 7.22

- `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`, `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top`, `isDefectlessIn_of_le_ramificationField`, `natCard_extensions_eq_one_of_decompositionField_le` (`ValuationTheory/Ramification/RamificationSynopsis.lean`)

### Lemma 7.24

- `ramificationPairingLeftHom_injective` (`ValuationTheory/Ramification/Characters.lean`)

### Corollary 7.25

- `ramificationPairing_faithful_left`, `ramificationPairing_faithful_right` (`ValuationTheory/Ramification/Characters.lean`)

### Lemma 7.26

- `lift_decompositionField_le_restrictScalars_inf`, `lift_inertiaField_le_restrictScalars_inf`, `lift_ramificationField_le_restrictScalars_inf`, `map_restrictToNormalSubfield_decompositionSubgroup_le`, `map_restrictToNormalSubfield_inertiaGroup_le`, `map_restrictToNormalSubfield_ramificationGroup_le`, `restrictToNormalSubfield` (`ValuationTheory/Ramification/RestrictNormal.lean`)

### Theorem 7.27

- `isGalois_absoluteInertiaField`, `isGalois_absoluteRamificationField`, `absoluteInertiaFieldGalEquiv`, `fieldRange_residueField_absoluteInertiaField_eq_separableClosure`, `isMulCommutative_gal_absoluteRamificationField_over_absoluteInertiaField`, `isPPrimeDivisible_valueGroup_absoluteRamificationField`, `isProPGroup_gal_separableClosure_over_absoluteRamificationField`, `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`, `isSepClosed_residueField_absoluteInertiaField`, `mapValueGroupWithZero_absoluteInertiaField_surjective`, `residueFieldAbsoluteInertiaEquivRamification`, `residueField_absoluteRamificationField_surjective`, `valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/Absolute.lean`)

Theorem 7.27(a):

- `isGalois_absoluteInertiaField`, `isGalois_absoluteRamificationField` (`ValuationTheory/Ramification/Absolute.lean`)

Theorem 7.27(b):

- `absoluteInertiaFieldGalEquiv`, `fieldRange_residueField_absoluteInertiaField_eq_separableClosure`, `isSepClosed_residueField_absoluteInertiaField`, `mapValueGroupWithZero_absoluteInertiaField_surjective` (`ValuationTheory/Ramification/Absolute.lean`)

Theorem 7.27(c):

- `isMulCommutative_gal_absoluteRamificationField_over_absoluteInertiaField`, `isPPrimeDivisible_valueGroup_absoluteRamificationField`, `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`, `residueFieldAbsoluteInertiaEquivRamification`, `residueField_absoluteRamificationField_surjective`, `valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/Absolute.lean`)

Theorem 7.27(d):

- `isProPGroup_gal_separableClosure_over_absoluteRamificationField` (`ValuationTheory/Ramification/Absolute.lean`)

### Lemma 7.28

- `inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField`, `ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField` (`ValuationTheory/Ramification/AbsoluteProps.lean`)

### Lemma 7.29

- `coprime_ramificationIdx_of_le_absoluteRamificationField`, `finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField`, `isDefectlessIn_of_le_absoluteRamificationField`, `isSeparable_of_le_absoluteRamificationField` (`ValuationTheory/Ramification/AbsoluteProps.lean`)

### Lemma 7.30

- `absoluteInertiaField_eq_adjoin_of_isImmediate`, `absoluteRamificationField_eq_adjoin_of_isImmediate` (`ValuationTheory/Ramification/AbsoluteImmediate.lean`)

### Lemma 7.31

- `absoluteInertiaField_inf_eq_lift`, `absoluteRamificationField_inf_eq_lift` (`ValuationTheory/Ramification/AbsoluteProps.lean`)

### Lemma 7.32

- `fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure`, `finrank_inf_absoluteInertiaField_eq_finSepDegree`, `isPurelyInseparable_residueField_over_inf_absoluteInertiaField`, `isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional` (`ValuationTheory/Ramification/AbsoluteIntersectionInertia.lean`)
- `finSepDegree_residueField_eq_finrank_of_le_sup_inertia`, `isSeparable_residueField_inf_absoluteInertiaField`, `mapValueGroupWithZero_inf_absoluteInertiaField_surjective` (`ValuationTheory/Ramification/AbsoluteIntersectionInertiaBasic.lean`)
- `finrank_inf_absoluteRamificationField_over_inertia_eq`, `valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/AbsoluteIntersectionRamification.lean`)
- `finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationDegree.lean`)
- `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationPGroup.lean`)
- `residueFieldInfAbsoluteInertiaEquivRamification`, `residueField_inf_absoluteRamificationField_surjective` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationResidue.lean`)

Lemma 7.32(a):

- `fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure`, `finrank_inf_absoluteInertiaField_eq_finSepDegree`, `isPurelyInseparable_residueField_over_inf_absoluteInertiaField`, `isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional` (`ValuationTheory/Ramification/AbsoluteIntersectionInertia.lean`)
- `finSepDegree_residueField_eq_finrank_of_le_sup_inertia`, `isSeparable_residueField_inf_absoluteInertiaField`, `mapValueGroupWithZero_inf_absoluteInertiaField_surjective` (`ValuationTheory/Ramification/AbsoluteIntersectionInertiaBasic.lean`)

Lemma 7.32(b):

- `finrank_inf_absoluteRamificationField_over_inertia_eq`, `valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/AbsoluteIntersectionRamification.lean`)
- `finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationDegree.lean`)
- `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationPGroup.lean`)
- `residueFieldInfAbsoluteInertiaEquivRamification`, `residueField_inf_absoluteRamificationField_surjective` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationResidue.lean`)

### Lemma 7.33

- `HasUniqueExtensions.of_algebraic`, `HasUniqueExtensions.of_isSepClosed`, `HasUniqueExtensions.subsingleton_extensions`, `IsHenselian.of_algebraic`, `IsHenselian.of_isSepClosed`, `IsHenselian.subsingleton_extensions`, `hasUniqueExtensions_iff_forall_finite_isGalois`, `hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure`, `isHenselian_iff_forall_finite_isGalois`, `isHenselian_iff_subsingleton_extensions_algebraicClosure`, `subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois`, `subsingleton_lyingOver_of_isAlgebraic` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 7.34

- `HasUniqueExtensions.comap_eq_of_ringHom`, `hasUniqueExtensions_iff_forall_comap_eq` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 7.35

- `algHom_henselization_eq_of_comap_eq`, `henselizationEquivOfSmul`, `henselizationEquivOfSmul_comap`, `henselization_smul` (`ValuationTheory/Henselian/Henselization.lean`)

### Lemma 7.36

- `existsUnique_algHom_of_isHenselian_intermediateField`, `henselization_le_of_isHenselian` (`ValuationTheory/Henselian/Henselization.lean`)

### Corollary 7.37

- `isHenselian_iff_henselization_eq_bot` (`ValuationTheory/Henselian/Henselization.lean`)
- `isHenselization_self_iff_isHenselian` (`ValuationTheory/Henselian/IsHenselization.lean`)

### Corollary 7.38

- `isHenselian_separableClosure` (`ValuationTheory/Henselian/UniversalProperty.lean`)

### Theorem 7.39

- `IsHenselization.existsUnique_algHom`, `IsHenselization`, `IsHenselization.algHom_eq_lift`, `IsHenselization.equiv`, `IsHenselization.lift` (`ValuationTheory/Henselian/IsHenselization.lean`)
- `existsUnique_algHom_of_henselization` (`ValuationTheory/Henselian/UniversalProperty.lean`)

### Corollary 7.40

- `decompositionField_intermediateField_eq_sup_henselization` (`ValuationTheory/Henselian/Henselization.lean`)

### Theorem 7.42

- `henselization_isImmediate`, `Henselization.isImmediate`, `IsHenselization.isImmediate` (`ValuationTheory/Henselian/Immediate.lean`)

### Lemma 7.46

- `doubleCoset_mk_eq_iff_exists_algEquiv`, `doubleCoset_mk_eq_iff_exists_fixing`, `instFiniteDoubleCosetFixingSubgroup`, `sum_finrank_compositum_of_isSeparable` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)
- `sum_finrank_compositum_eq_of_isSeparable_right` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

Lemma 7.46(a):

- `doubleCoset_mk_eq_iff_exists_algEquiv`, `doubleCoset_mk_eq_iff_exists_fixing` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)

Lemma 7.46(c):

- `sum_finrank_compositum_eq_of_isSeparable_right` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

Partial: Parts (a) and (c) for separable extensions. Part (b) with general inseparable `K'/K` and part (d) are not formalized.

### Lemma 7.47

- `comapExtension_eq_iff_doubleCoset_mk_eq`, `doubleCosetEquivExtensions`, `finrank_henselization_sup_eq` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

### Corollary 7.48

- `localDegree`, `sum_localDegree_eq_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Theorem 7.49

- `sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`, `finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Corollary 7.50

- `ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)
- `isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_normal` (`ValuationTheory/Defect/Defectless.lean`)

### Equations

#### (7.1)

- `mem_decompositionSubgroup_iff_vle`, `mem_decompositionSubgroup_iff` (`ValuationTheory/ExtensionDictionary.lean`)

#### (7.2)

- `residueAutHom`, `ker_residueAutHom`, `map_ker_residueAutHom` (`ValuationTheory/Ramification/Inertia.lean`)

#### (7.3)

- `inertiaGroup`, `mem_inertiaSubgroup_iff`, `mem_inertiaGroup_iff`, `mem_inertiaGroup_iff_valuation_lt`, `mem_inertiaGroup_iff_vlt`, `ker_residueAutHom`, `map_ker_residueAutHom` (`ValuationTheory/Ramification/Inertia.lean`)

#### (7.4)

- `ramificationPairingHom` (`ValuationTheory/Ramification/RamificationGroup.lean`)

#### (7.6)

- `ramificationPairingHom` (`ValuationTheory/Ramification/RamificationGroup.lean`)

#### (7.8)

- `ramificationGroup`, `mem_ramificationGroup_iff`, `mem_ramificationGroup_iff_forall_mem`, `mem_ramificationGroup_iff_valuation_lt`, `mem_ramificationGroup_iff_vlt`, `mem_ramificationGroup_iff_forall_mem_vlt` (`ValuationTheory/Ramification/RamificationGroup.lean`)

#### (7.9)

- `galoisValuationChar` (`ValuationTheory/Tame/ValuationIndependence.lean`)

#### (7.10)

- `decompositionField` (`ValuationTheory/Henselian/DecompositionField.lean`)
- `inertiaField`, `ramificationField` (`ValuationTheory/Ramification/FixedFields.lean`)

#### (7.11)

- `inertiaPairingHom` (`ValuationTheory/Ramification/InertiaPairing.lean`)

#### (7.13)

- `ramificationPairingVHom` (`ValuationTheory/Ramification/RamificationPairing.lean`)

#### (7.14)

- `ramificationCharHomPPrime`, `ramificationCharHomPPrime_injective` (`ValuationTheory/Ramification/RamificationPairing.lean`)

#### (7.15)

- `ramificationPairingLeftHom` (`ValuationTheory/Ramification/Characters.lean`)

#### (7.22)

- `sum_finrank_compositum_eq_of_isSeparable_right` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

Partial: Separable `K'/K` (`q_i = 1`).

#### (7.23)

- `sum_finrank_compositum_of_isSeparable` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)

#### (7.24)

- `sum_localDegree_eq_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

#### (7.25)

- `one_le_defect` (`ValuationTheory/Defect/Basic.lean`)
- `extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree` (`ValuationTheory/Ostrowski/Sum.lean`)

#### (7.26)

- `IsDefectlessIn` (`ValuationTheory/Defect/Defectless.lean`)

#### (7.27)

- `ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

#### (7.28)

- `isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton` (`ValuationTheory/Defect/Defectless.lean`)
- `sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton` (`ValuationTheory/Ostrowski/Sum.lean`)

## Chapter 8

### Approximation types (§8.1, §8.6)

- `closedBallV`, `openBallV`, `ApproximationType`, `ApproximationType.ball_mono`, `ApproximationType.support`, `ApproximationType.mem_support_of_le`, `ApproximationType.IsTrivial`, `ApproximationType.ball_zero_eq_singleton`, `ApproximationType.IsValueImmediate`, `ApproximationType.IsResidueImmediate`, `ApproximationType.IsImmediateType`, `ApproximationType.IsValueTranscendental`, `ApproximationType.IsResidueTranscendental`, `ApproximationType.IsCompletionType`, `ApproximationType.trichotomy`, `approxType`, `mem_approxType_ball`, `mem_approxType_openBall`, `approxType_isTrivial_iff`, `approxType_isValueImmediate_iff`, `approxType_isCompletionType_algebraMap`, `approxType_isImmediateType_algebraMap`, `IsValuativelyDenseIn`, `ApproximationType.Eventually`, `ApproximationType.FixesVal`, `ApproximationType.IsTranscendentalType`, `ApproximationType.IsAlgebraicType` (`ValuationTheory/Tame/ApproximationType.lean`)

### Lemma 8.1

- `isImmediate_iff_forall_finite_intermediateField`, `not_isLeast_support_of_isImmediate`, `isImmediate_iff_forall_isImmediateType`, `isImmediateType_approxType_iff` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.1(a):

- `isImmediate_iff_forall_finite_intermediateField` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.1(b):

- `not_isLeast_support_of_isImmediate` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.1(c):

- `isImmediate_iff_forall_isImmediateType` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.1(d):

- `isImmediateType_approxType_iff` (`ValuationTheory/Tame/ApproximationType.lean`)

### Lemma 8.2

- `not_isImmediateType_of_isVsDefectless` (`ValuationTheory/Tame/ApproximationType.lean`)

### Lemma 8.3

- `isValuativelyDenseIn_iff_forall_finite_intermediateField`, `support_eq_ne_zero_of_isValuativelyDenseIn`, `isValuativelyDenseIn_iff_forall_isCompletionType` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.3(a):

- `isValuativelyDenseIn_iff_forall_finite_intermediateField` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.3(b):

- `support_eq_ne_zero_of_isValuativelyDenseIn` (`ValuationTheory/Tame/ApproximationType.lean`)

Lemma 8.3(c):

- `isValuativelyDenseIn_iff_forall_isCompletionType` (`ValuationTheory/Tame/ApproximationType.lean`)

### Lemma 8.4

- `isValuativelyDenseIn_of_isImmediate_of_isDiscrete` (`ValuationTheory/Tame/ApproximationType.lean`)

### Lemma 8.5

- `IsPseudoCauchy.radius`, `IsPseudoCauchy.radius_eq`, `IsPseudoCauchy.radius_strictAnti`, `IsPseudoCauchy.radius_ne_zero`, `IsPseudoCauchy.isPseudoLimit_iff_val_sub_eq_radius`, `IsPseudoCauchy.isPseudoLimit_iff_val_sub_le_radius`, `IsPseudoCauchy.isPseudoLimit_or_eventually_val_sub_eq`, `IsPseudoCauchy.isPseudoLimitIn_or_eventually_val_sub_eq` (`ValuationTheory/Tame/PseudoCauchyBasic.lean`)

### Corollary 8.6

- `IsPseudoCauchy.strictAnti_val_or_eventually_val_eq` (`ValuationTheory/Tame/PseudoCauchyBasic.lean`)

### Lemma 8.7

- `isPseudoCauchy_of_strictAnti_radius` (`ValuationTheory/Tame/PseudoCauchyBasic.lean`)

### Proposition 8.11

- `IsPseudoCauchy.fixesVal_or_eventually_strictAnti_eval` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Lemma 8.12

- `IsPseudoCauchy.exists_root_isPseudoLimit_of_not_fixesVal` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Lemma 8.13

- `IsPseudoCauchy.isPseudoLimitIn_iff_not_fixesVal_X_sub_C` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Theorem 8.17

- `IsPseudoCauchy.IsTranscendentalType`, `theorem8_17_exists`, `theorem8_17_unique` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Theorem 8.18

- `IsPseudoCauchy.IsAssocMinPoly`, `IsPseudoCauchy.isAssocMinPoly_iff_toApproximationType`, `theorem8_18_exists`, `theorem8_18_unique` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Theorem 8.19

- `isMaximalField_iff_forall_exists_isPseudoLimitIn`, `theorem8_19` (`ValuationTheory/Tame/PseudoCauchyKaplansky.lean`)

### Lemma 8.20

- `chainCarrier` (`ValuationTheory/Tame/MaxUnion.lean`)

Partial: Union-of-chains construction used for Theorem 8.22; not a separately packaged statement of Lemma 8.20.

### Lemma 8.21

- `card_le_residue_pow_valueGroup`, `gravettMap_injective` (`ValuationTheory/Tame/GravettBound.lean`)

### Theorem 8.22

- `exists_maximal_immediate_extension` (`ValuationTheory/Tame/MaxMaximal.lean`)
- `exists_isMax_maxImm` (`ValuationTheory/Tame/MaxZorn.lean`)

### Theorem 8.24

- `ApproximationType.fixedVal`, `ApproximationType.polyValuation`, `ApproximationType.ratFuncValuation`, `ApproximationType.ratFuncValuativeRel`, `ApproximationType.ratFuncValuativeExtension`, `ApproximationType.approxType_ratFuncX` (`ValuationTheory/Tame/ApproximationTypeTranscendentalBase.lean`)
- `ApproximationType.isImmediate_ratFunc`, `valuation_aeval_eq_fixedVal_of_approxType_eq`, `eventually_valuation_aeval_sub_lt_of_approxType_eq`, `transcendental_of_approxType_eq`, `theorem8_24_exists`, `theorem8_24_unique` (`ValuationTheory/Tame/ApproximationTypeTranscendental.lean`)

### Corollary 8.25

- `isImmediate_and_transcendental_of_isTranscendentalType`, `corollary8_25` (`ValuationTheory/Tame/ApproximationTypeTranscendental.lean`)

### Theorem 8.26

- `ApproximationType.FixesVal.C`, `ApproximationType.FixesVal.mul`, `ApproximationType.FixesVal.X_sub_C`, `ApproximationType.FixesVal.val`, `ApproximationType.FixesVal.eventually_eq`, `ApproximationType.FixesVal.val_eq_of_eventually`, `ApproximationType.FixesVal.val_ne_zero`, `ApproximationType.IsAssocMinPoly`, `ApproximationType.exists_isAssocMinPoly`, `ApproximationType.one_lt_natDegree_of_isAssocMinPoly`, `ApproximationType.irreducible_of_isAssocMinPoly`, `exists_root_approxType_eq_of_not_fixesVal`, `eventually_valuation_sub_lt_root_of_fixesVal` (`ValuationTheory/Tame/ApproximationTypeAlgebraicBase.lean`)
- `eventually_valuation_aeval_sub_lt_of_isAssocMinPoly`, `valuation_aeval_eq_of_isAssocMinPoly`, `isImmediate_adjoin_of_isAssocMinPoly`, `theorem8_26_exists`, `theorem8_26_unique` (`ValuationTheory/Tame/ApproximationTypeAlgebraic.lean`)

### Theorem 8.27

- `isMaximalField_iff_forall_isTrivial_of_isImmediateType`, `isSphericallyComplete_iff_forall_isTrivial_of_isImmediateType` (`ValuationTheory/Tame/ApproximationType.lean`)

### Theorem 8.28

- `IsSphericallyComplete.isMaximalField` (`ValuationTheory/Tame/SphericalImpliesMaximal.lean`)
- `IsMaximalField.isSphericallyComplete` (`ValuationTheory/Tame/MaximalSphericallyComplete.lean`)
- `NestedBalls.isImmediate_adjoin_algLimit` (`ValuationTheory/Tame/NestedBallAlgLimit.lean`)
- `NestedBalls.isImmediate_ratFunc` (`ValuationTheory/Tame/NestedBallStable.lean`)
- `not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit` (`ValuationTheory/Tame/PseudoCauchy.lean`)

## Chapter 9. Hensel's Lemma

### Theorem 9.1

- `isHenselian_iff_hasUniqueExtensions`, `IsHenselian.of_algebraic`, `IsHenselian.of_isSepClosed`, `IsHenselian.subsingleton_extensions`, `ValuationSubring.henselianLocalRing_of_subsingleton_lyingOver_algebraicClosure`, `ValuationSubring.subsingleton_lyingOver_of_henselianLocalRing`, `ValuativeRel.HasUniqueExtensions.of_isHenselian`, `ValuativeRel.IsHenselian.of_hasUniqueExtensions`, `ValuativeRel.IsHenselian.of_subsingleton_extensions_algebraicClosure`, `isHenselian_iff_forall_finite_isGalois`, `isHenselian_iff_subsingleton_extensions_algebraicClosure` (`ValuationTheory/Henselian/UniqueExtension.lean`)
- `IsHenselian` (`ValuationTheory/Henselian/Defs.lean`)
- `mem_adjoin_simple_of_valuation_sub_lt` (`ValuationTheory/Tame/KrasnerSplitting.lean`)

Theorem 9.1(3):

- `isHenselian_iff_hasUniqueExtensions`, `ValuationSubring.henselianLocalRing_of_subsingleton_lyingOver_algebraicClosure`, `ValuativeRel.IsHenselian.of_hasUniqueExtensions`, `ValuativeRel.IsHenselian.of_subsingleton_extensions_algebraicClosure` (`ValuationTheory/Henselian/UniqueExtension.lean`)

Theorem 9.1(7):

- `mem_adjoin_simple_of_valuation_sub_lt` (`ValuationTheory/Tame/KrasnerSplitting.lean`)

### Example 9.3

- `exists_artinSchreier_root_of_residue_root` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 9.4

- `mem_artinSchreierRange_of_valuation_le_one`, `mem_artinSchreierRange_of_valuation_lt_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Theorem 9.6

- `IsHenselian.of_completeSpace_of_isDiscrete` (`ValuationTheory/Henselian/Complete.lean`)

### Lemma 9.26

- `isHenselian_of_separableClosure_eq_bot`, `separableClosure_residueField_eq_bot`, `mem_range_valueGroup_of_pow_mem_of_coprime`, `lemma9_26`, `mem_range_valueGroup_of_pow_mem_of_isDivisible` (`ValuationTheory/Henselian/Lemma9_26.lean`)

### Lemma 9.35

- `mem_bot_iff_forall_pow_eq_one` (`ValuationTheory/Tame/KummerRoots.lean`)

### Lemma 9.36

- `exists_pow_eq_one_add`, `exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37

- `exists_one_add_eq_mul_pow_of_isPow`, `exists_one_add_eq_mul_pow_of_valuation_lt`, `exists_one_add_pow_add_mul_eq_pow`, `exists_one_add_sub_mul_eq_mul_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

Corollary 9.37(a):

- `exists_one_add_eq_mul_pow_of_valuation_lt` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

Corollary 9.37(b):

- `exists_one_add_eq_mul_pow_of_isPow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

Corollary 9.37(c):

- `exists_one_add_pow_add_mul_eq_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

Corollary 9.37(d):

- `exists_one_add_sub_mul_eq_mul_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Theorem 9.44

- `theorem9_44` (`ValuationTheory/Henselian/Theorem9_44.lean`) — F. K. Schmidt's theorem: two non-trivial independent henselian valuations imply `IsSepClosed K` (via `exists_val_sub_lt_of_isIndependent` in `WeakApproximation.lean` and `CoarseningOrder.lean`)

### Corollary 9.45

- `corollary9_45` (`ValuationTheory/Henselian/Theorem9_44.lean`) — two incomparable henselian valuations have separably closed residue field at `finestCommonCoarsening`

### Lemma 9.46

- `lemma9_46`, `coreFamily`, `coreValuativeRel` (`ValuationTheory/Henselian/CoreValuationHelpers.lean`) — properties of the core valuation `v_c` on a henselian field

### Lemma 9.47

- `lemma9_47` (`ValuationTheory/Henselian/CoreValuation.lean`) — cores of two henselian valuations on `K` are comparable

### Lemma 9.48

- `lemma9_48` (`ValuationTheory/Henselian/CoreValuation.lean`) — if `(L|K, v)` is normal and `(L, v)` is henselian, the core restriction to `K` is henselian

### Lemma 9.49

- `uniqExtFamily`, `uniqExtSup`, `lemma9_49_unique`, `lemma9_49_finestCommonCoarsening`, `lemma9_49_independent`, `henselianPart`, `isHenselian_henselianPart`, `henselianPart_isCoarsening_of_isHenselian` (`ValuationTheory/Henselian/HenselianPart.lean`) — unique-extension supremum `v_{L|K}` and henselian part of a valuation

### Equations

#### (9.13)

- `kummerTransformedPoly_aeval`, `pow_eq_of_isRoot_kummerTransformedPoly` (`ValuationTheory/Tame/KummerRoots.lean`)

#### (9.14)

- `kummerTransformedPoly`, `kummerTransformedPoly_map`, `kummerTransformedPoly_aeval`, `exists_isRoot_kummerTransformedPoly_of_residue_root` (`ValuationTheory/Tame/KummerRoots.lean`)

#### (9.15)

- `add_one_pow_eq_kummer`, `valuation_choose_mul_pow_div_lt_one`, `kummerCoeff`, `kummerG`, `kummerG_coeff_mem` (`ValuationTheory/Tame/KummerRoots.lean`)

## Chapter 11. Defect

### Lemma 11.1

- `defect_eq_finrank_div_of_isHenselian`, `defect_eq_finrank_div_of_subsingleton`, `defect_mul_eq_finrank_of_subsingleton`, `localDegree_eq_finrank_of_subsingleton` (`ValuationTheory/Defect/Basic.lean`)

### Lemma 11.2

- `defect_extensionsEquivOfAlgEquiv` (`ValuationTheory/Defect/Basic.lean`)

Partial: Cited as "cf." in the source docstring.

### Lemma 11.3

- `defect_eq_of_normal`, `finrank_eq_defect_mul_of_normal`, `localDegree_eq_finrank_sup_of_normal`, `localDegree_eq_of_normal` (`ValuationTheory/Defect/Basic.lean`)

### Lemma 11.4

- `defect_tower`, `localDegree_pos_tower_iff` (`ValuationTheory/Defect/DefectTowerGeneral.lean`)
- `defect_tower_of_isHenselian`, `defect_tower_of_subsingleton` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 11.6

- `IsDefectlessIn.of_tower`, `IsDefectlessIn.tower_top`, `IsDefectlessIn.trans`, `isDefectlessIn_tower_iff` (`ValuationTheory/Defect/Tower.lean`)

### Corollary 11.7

- `finrank_eq_one_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Defect/Defectless.lean`)

### Corollary 11.8

- `isDefectless_iff_forall_normal`, `isDefectless_iff_forall_normal_defect_eq_one` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 11.9

- `isDefectless_iff_isDefectlessIn_and_forall_isDefectless`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton` (`ValuationTheory/Defect/DefectlessExtension.lean`)
- `IsDefectless.of_finiteDimensional` (`ValuationTheory/Defect/Tower.lean`)

Lemma 11.9(a):

- `isDefectless_iff_isDefectlessIn_and_forall_isDefectless` (`ValuationTheory/Defect/DefectlessExtension.lean`)
- `IsDefectless.of_finiteDimensional` (`ValuationTheory/Defect/Tower.lean`)

Lemma 11.9(b):

- `isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton` (`ValuationTheory/Defect/DefectlessExtension.lean`)

### Corollary 11.9

- `IsInseparablyDefectless.of_isPurelyInseparable` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

### Lemma 11.10

- `forall_isDefectlessIn_iff_defect_restrictExtension_eq_one_of_normal`, `isDefectless_iff_forall_defect_eq_one`, `isDefectless_iff_forall_defect_restrictExtension_eq_one` (`ValuationTheory/Defect/HenselizationDefectless.lean`)

### Lemma 11.11

- `forall_isDefectlessIn_iff_henselization_sup_of_normal`, `isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal` (`ValuationTheory/Defect/HenselizationDefectless.lean`)

### Theorem 11.12

- `isDefectless_henselization_iff`, `isDefectless_iff_isDefectless_henselization`, `isDefectless_iff_of_isHenselization` (`ValuationTheory/Defect/HenselizationDefectless.lean`)
- `isInseparablyDefectless_iff_isInseparablyDefectless_henselization` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

Partial: Defectless form, plus the inseparably defectless variant. Separably defectless and inseparably defectless fields are not separate typeclasses in the Chapter 11 statement.

### Corollary 11.13

- `isDefectlessIn_iff_defect_eq_one_of_isHenselian`, `isDefectlessIn_iff_defect_eq_one_of_normal`, `isDefectlessIn_iff_defect_eq_one_of_subsingleton` (`ValuationTheory/Defect/Defectless.lean`)

### Corollary 11.14

- `defect_eq_one_of_le`, `defect_eq_one_tower_iff` (`ValuationTheory/Defect/DefectTowerGeneral.lean`)

### Theorem 11.16

- `isTame_of_coprime_finrank` (`ValuationTheory/Tame/KummerRoots.lean`)

### Lemma 11.17

- `exists_defect_eq_pow`, `exists_defect_eq_natCast`, `exists_defect_eq_natCast_of_pos_localDegree`, `exists_defect_eq_pow_of_pos_localDegree`, `exists_localDegree_eq_pow_mul`, `exists_localDegree_eq_pow_mul_of_pos_localDegree` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)
- `exists_finrank_eq_pow_mul_of_isHenselian`, `exists_finrank_eq_pow_mul_of_isHenselian_of_normal` (`ValuationTheory/Defect/OstrowskiLemma.lean`)
- `defect` (`ValuationTheory/Defect/Basic.lean`)

### Corollary 11.18

- `exists_finrank_eq_pow_mul_natCard_of_normal_intermediate`, `exists_finrank_eq_pow_mul_of_subsingleton`, `exists_finrank_eq_pow_mul_of_subsingleton_intermediate` (`ValuationTheory/Defect/OstrowskiInfinite.lean`)
- `exists_finrank_eq_pow_mul_natCard_of_normal` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)
- `isTame_of_coprime_finrank` (`ValuationTheory/Tame/KummerRoots.lean`)

Partial: Finite normal case, and the identity on finite subextensions of an arbitrary-degree extension. Not packaged as one supernatural-number multiplication.

### Corollary 11.19

- `exists_finrank_eq_pow_of_isImmediate_of_isHenselian_intermediate` (`ValuationTheory/Defect/OstrowskiInfinite.lean`)
- `exists_finrank_eq_pow_of_isImmediate_of_isHenselian` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)
- `corollary11_19_assocMinPoly`, `corollary11_19_assocMinPoly_pos`, `corollary11_19_exists`, `isTrivial_of_isAlgebraicType_of_charZero_residueField`, `isTranscendentalType_of_isImmediateType_of_charZero_residueField` (`ValuationTheory/Tame/Corollary11_19ApproxType.lean`)

### Corollary 11.20

- `isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal`, `isDefectlessIn_of_prime_finrank_of_not_isImmediate_of_isHenselian` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)

### Lemma 11.21

- `defect_eq_defect_decompositionField`, `defect_eq_defect_inertiaField`, `defect_eq_defect_ramificationField`, `finrank_div_eq_decompositionField`, `finrank_div_eq_inertiaField`, `finrank_div_eq_ramificationField` (`ValuationTheory/Defect/RamificationDefect.lean`)

### Lemma 11.22

- `defect_eq_one_of_le_ramificationField`, `finrank_eq_mul_of_decompositionField_le_of_le_ramificationField`, `isDefectlessIn_of_decompositionField_le_of_le_ramificationField` (`ValuationTheory/Defect/RamificationDefectless.lean`)

Partial: Type form above the decomposition field, and the defect form for `K_0 = K`. The general `K ⊆ K_0 ⊆ K_1 ⊆ (Ω|K)^r` defect form is not stated.

### Theorem 11.23

- `IsDefectless.of_charZero_residueField`, `isDefectlessIn_of_charZero_residueField`, `ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian`, `ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_charZero_of_normal` (`ValuationTheory/Defect/ResidueCharZero.lean`)

### Corollary 11.24

- `isAlgClosed_henselization_of_charZero_residueField_of_divisible`, `isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian`, `isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 11.25

- `absoluteGalEquivResidueGal_of_charZero_of_divisible_of_isHenselian`, `galEquivResidueGal_of_charZero_of_isHenselian`, `inertiaGroup_eq_bot_of_charZero_of_isHenselian_of_surjective` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 11.26

- `isSphericallyComplete_of_valuationIndependent_span` (`ValuationTheory/Tame/ValuationIndependentFamily.lean`)

### Theorem 11.27

- `IsSphericallyComplete.of_finiteDimensional` (`ValuationTheory/Tame/FiniteExtensionMaximal.lean`)
- `IsSphericallyComplete.isDefectless` (`ValuationTheory/Tame/MaximalDefectless.lean`)

### Corollary 11.28

- `isDefectless_laurentSeries` (`ValuationTheory/Tame/Corollary14_11.lean`)

### Corollary 11.29

- `IsMaximalField.isDefectless` (`ValuationTheory/Tame/MaximalDefectless.lean`)

### Lemma 11.30

- `IsAlgebraicallyMaximal` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`)
- `isAlgebraicallyMaximal_iff_forall_isTrivial_of_isAlgebraicType`, `IsAlgebraicallyMaximal.isTrivial_of_isAlgebraicType` (`ValuationTheory/Tame/Corollary11_19ApproxType.lean`)

### Theorem 11.32

- `IsAlgebraicallyMaximal.isTranscendentalType_of_isImmediateType` (`ValuationTheory/Tame/Corollary11_19ApproxType.lean`)

Partial: Proof step showing that every nontrivial immediate approximation type over an algebraically maximal henselian field is transcendental.

### Example 11.47

- `one_lt_valuation_sub_of_artinSchreier_inv_X` (`ValuationTheory/Tame/Corollary14_12.lean`)

### Lemma 11.78

- `defect_sup_eq`, `finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq`, `isDefectlessIn_sup_iff` (`ValuationTheory/Defect/ShiftingDefect.lean`)
- `finrank_ramificationIdx_inertiaDeg_eq_reduced` (`ValuationTheory/Defect/ShiftingDefectReduced.lean`)

Partial: Henselian base and `Ω = K̃`.

### Theorem 11.79

- `isDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Defect/ShiftingDefectless.lean`)
- `isInseparablyDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

Partial: Henselian base and `Ω = K̃`. Separably / inseparably defectless variants of the Chapter 11 statement are not defined as such; an inseparably defectless form is in `InseparablyDefectlessTransfer.lean`.

### Equations

#### (11.1)

- `defect_eq_of_comap_eq`, `localDegree_eq_defect_mul` (`ValuationTheory/Defect/Basic.lean`)

#### (11.2)

- `sum_defect_mul_eq_finrank`, `finsum_defect_mul_eq_finrank` (`ValuationTheory/Defect/Basic.lean`)
- `isDefectlessIn_iff_forall_defect_eq_one` (`ValuationTheory/Defect/Defectless.lean`)

#### (11.4)

- `finrank_eq_defect_mul_of_normal` (`ValuationTheory/Defect/Basic.lean`)

## Chapter 12

### Lemma 12.3 (a)

- `prod_X_sub_C_isAdditivePoly` (`ValuationTheory/FieldTheory/AdditivePolynomialRoots.lean`)

### Corollary 12.3

- `IsAdditivePolynomial.rootAddSubgroup` (`ValuationTheory/Tame/AdditivePolynomial.lean`)

### Condition (12.9) and Lemma 12.25

- `Condition12_9`, `lemma12_25` (`ValuationTheory/FieldTheory/AdditivePolynomialRoots.lean`)

### Lemma 12.26

- `IsMonicAdditivePoly`, `IsMonicAdditivePoly.aeval_add`, `cond12_9_subgroup_props`, `lemma12_26_core`, `resHToK0`, `resHToK0_apply`, `resHToK0_injective` (`ValuationTheory/FieldTheory/Lemma12_26.lean`)

### Theorem 12.28

- `theorem12_28` (`ValuationTheory/FieldTheory/Theorem12_28.lean`)

### Lemmas 12.30–12.31

- `lemma12_30_31` (`ValuationTheory/FieldTheory/Theorem12_28.lean`)

## Chapter 13. The tame and the wild valuation theory

### Exercise 13.1

- `exercise13_1`, `not_dvd_finrank_of_isTame`, `isPurelyWild_of_finrank_eq_pow`, `isPurelyWild_of_finrank_eq_ringExpChar_pow` (`ValuationTheory/Tame/Section13_11.lean`)

### Theorem 13.2

- `isTame_iff_le_absoluteRamificationField`, `isTame_absoluteRamificationField`, `le_absoluteRamificationField_of_isTame`, `IsTame.sup`, `isDefectlessIn_of_le_absoluteRamificationField_over_bot`, `le_absoluteRamificationField_of_satisfiesTameExtensionConditions`, `ramificationIdxCoprime_of_le_absoluteRamificationField`, `residueFieldSeparable_of_le_absoluteRamificationField` (`ValuationTheory/Tame/Maximal.lean`)

### Theorem 13.3

- `isTame_and_isUnramified_iff_le_absoluteInertiaField`, `IsUnramified.of_le`, `IsUnramified.sup_of_isTame`, `isTame_absoluteInertiaField`, `isUnramified_absoluteInertiaField`, `le_absoluteInertiaField_of_isTame_of_isUnramified`, `le_absoluteInertiaField_of_satisfiesTame_of_isUnramified` (`ValuationTheory/Tame/Unramified.lean`)
- `IsUnramified` (`ValuationTheory/Tame/Defs.lean`)

### Lemma 13.4

- `defect_sup_eq_of_isTame`, `finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq_of_isTame`, `isDefectlessIn_sup_iff_of_isTame`, `isDefectless_iff_of_isTame` (`ValuationTheory/Tame/DefectShift.lean`)

Partial: Henselian / `Ω = K̃` setting. The second sentence is read with the tame extension `F` in place of the finite `L`.

### Lemma 13.5

- `isPurelyWild_iff_linearDisjoint'`, `isPurelyWild_iff_inf_absoluteRamificationField_eq_bot`, `isPurelyWild_iff_linearDisjoint`, `isPurelyWild_of_inf_absoluteRamificationField_eq_bot`, `linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic` (`ValuationTheory/Tame/PurelyWildConverse.lean`)
- `inf_absoluteRamificationField_eq_bot_of_isPurelyWild`, `inf_absoluteRamificationField_eq_bot_of_linearDisjoint` (`ValuationTheory/Tame/PurelyWild.lean`)

### Lemma 13.6

- `IsClosedUnderPurelyWildArtinSchreier`, `IsClosedUnderPurelyWildArtinSchreier.dense_in_perfectHull`, `IsClosedUnderPurelyWildArtinSchreier.exists_pow_eq`, `IsClosedUnderPurelyWildArtinSchreier.exists_valuation_sub_lt_of_pow_mem`, `IsClosedUnderPurelyWildArtinSchreier.perfectField_residueField` (`ValuationTheory/Tame/ArtinSchreierPurelyWild.lean`)

### Lemma 13.7

- `isValuationIndependent_iff` (`ValuationTheory/Tame/ValuationIndependence.lean`)

### Theorem 13.8

- `isTame_iff_isValuationIndependent`, `galoisValuationChar_injective_iff`, `isTame_iff_ramificationGroup_eq_bot`, `isValuationIndependent_iff_ramificationGroup_eq_bot` (`ValuationTheory/Tame/ValuationIndependence.lean`)

### Theorem 13.9

- `isHenselian_tfae`, `diameter_le_valuation_sub_of_isHenselian`, `isHenselian_of_forall_isSeparable_kras_le` (`ValuationTheory/Tame/Diameter.lean`)

### Corollary 13.10

- `Iic_diameter_le_distance` (`ValuationTheory/Tame/Diameter.lean`)

### Lemma 13.11

- `valuation_sub_inv_finrank_mul_trace_le_diameter` (`ValuationTheory/Tame/Diameter.lean`)

### Corollary 13.12

- `Iic_diameter_eq_distance`, `distance_le_Iic_diameter`, `isGLB_diameter_of_charZero` (`ValuationTheory/Tame/Diameter.lean`)

### Lemma 13.15

- `adjoin_eq_of_artinSchreier_sub_mem`, `isGalois_adjoin_artinSchreier` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.16

- `isPurelyWild_of_not_isTame_artinSchreier`, `one_lt_valuation_of_irreducible_artinSchreierPoly` (`ValuationTheory/Tame/ArtinSchreier.lean`)
- `isTame_and_isUnramified_of_valuation_eq_one` (`ValuationTheory/Tame/ArtinSchreierCases.lean`)

### Corollary 13.17

- `adjoin_eq_of_valuation_sub_le_one`, `adjoin_eq_of_valuation_sub_lt_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.18

- `artinSchreier_case3` (`ValuationTheory/Tame/ArtinSchreierImmediate.lean`)
- `artinSchreier_case1`, `artinSchreier_case2`, `artinSchreier_case2_1`, `artinSchreier_case2_2`, `artinSchreier_case2_iff`, `one_le_of_mem_artinSchreierValueSet` (`ValuationTheory/Tame/ArtinSchreierCases.lean`)

### Lemma 13.19

- `adjoin_eq_of_kummer_mul_pow`, `adjoin_eq_of_kummer_mul_pow_of_isPrimitiveRoot`, `adjoin_mul_eq_adjoin`, `finrank_adjoin_eq_prime_of_kummer`, `normal_adjoin_kummer_iff` (`ValuationTheory/Tame/Kummer.lean`)

### Lemma 13.20

- `isPurelyWild_of_kummer_case1`, `isPurelyWild_of_kummer_case2_1`, `kummer_case1`, `kummer_case2`, `kummer_case2_1`, `kummer_case2_2` (`ValuationTheory/Tame/KummerValuation.lean`)

### Lemma 13.21

- `kummerOneUnit_case1_1`, `kummerOneUnit_case2`, `kummerOneUnit_max_dichotomy` (`ValuationTheory/Tame/KummerOneUnit.lean`)
- `kummerOneUnit_case1_2` (`ValuationTheory/Tame/KummerOneUnitImmediate.lean`)

### Lemma 13.22

- `kummerMixedValueSet`, `kummerMixed_le_bound` (`ValuationTheory/Tame/KummerMixed.lean`)
- `kummerMixed_case1` (`ValuationTheory/Tame/KummerMixedCase1.lean`)
- `kummerMixed_case2`, `kummerMixed_case2_1`, `kummerMixed_case2_2`, `kummerMixed_case2_iff` (`ValuationTheory/Tame/KummerMixedCase2.lean`)
- `kummerMixed_case3` (`ValuationTheory/Tame/KummerMixedImmediate.lean`)
- `valuation_mixed_sub_one_sub_pow_sub_lt` (`ValuationTheory/Tame/KummerMixedValuation.lean`)

### Lemma 13.23

- `exists_openNormalSubgroup_le_of_isCoatom`, `isMulCommutative_and_pow_quotient_inf_of_isCoatom_of_isPGroup`, `normal_inf_of_isCoatom_of_isPGroup`, `normal_inf_of_isCoatom_of_isProPGroup`, `not_exists_closedNormal_between_inf_of_isCoatom`, `structure_quotient_inf_of_isCoatom_of_isProPGroup` (`ValuationTheory/Tame/ProfiniteMaximalSubgroup.lean`)

### Theorem 13.24

- `IsMinimalPurelyWild`, `minimalPurelyWild_ramification_structure` (`ValuationTheory/Tame/MinimalPurelyWild.lean`)
- `minimalPurelyWild_condition12_9`, `theorem13_24_exists_additivePoly` (`ValuationTheory/Tame/Theorem13_24.lean`)
- `theorem13_24_exists_additivePoly_of_isImmediate` (`ValuationTheory/Tame/Theorem13_24Immediate.lean`)

### Theorem 13.25

- `exists_complement_of_finite_abelian_normal_of_coprime_index`, `exists_open_complement_of_profinite_finite_abelian_normal` (`ValuationTheory/Ramification/Gaschutz.lean`)

### Theorem 13.26

- `exists_conj_complement_of_finite_solvable` (`ValuationTheory/Ramification/FiniteSchurZassenhaus.lean`)
- `exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient`, `exists_and_conj_complement_of_profinite_finite_solvable` (`ValuationTheory/Ramification/ProfiniteComplements.lean`)

### Corollary 13.27

- `exists_and_conj_complement_of_finite_pGroup_pPrimeQuotient` (`ValuationTheory/Ramification/FiniteSchurZassenhaus.lean`)

### Theorem 13.28

- `exists_open_complement_of_finite_abelian_proP_of_sylow_isProjectiveProP` (`ValuationTheory/Ramification/ProfiniteProjective.lean`)
- `exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP` (`ValuationTheory/Ramification/ProfiniteProjectiveComplement.lean`)

### Lemma 13.29

- `exists_continuous_lift_of_isPGroup_gal`, `isProjectiveProP_gal_of_isProPGroup`, `isProjectiveProP_of_closedSubgroup_gal`, `isProjectiveProP_of_closedSubgroup_gal_algClosed` (`ValuationTheory/Ramification/ArtinSchreierProjective.lean`)
- `isProjectiveProP_of_isProfiniteSylow_gal_absoluteRamificationField`, `isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep` (`ValuationTheory/Tame/RamificationSylowProjective.lean`)

### Lemma 13.30

- `instPerfectField_perfectHull`, `isComplement_separableClosure_iff_perfectHull_isComplement`, `isPurelyWild_perfectHull`, `le_perfectHull`, `mem_perfectHull_iff`, `perfectField_of_maximal_isPurelyWild`, `perfectHull`, `perfectHull_eq_self_of_maximal_isPurelyWild`, `perfectHull_mono`, `perfectHull_sup_absoluteRamificationField_eq_top`, `sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top` (`ValuationTheory/Tame/FieldComplements.lean`)
- `isPurelyWild_of_le`, `le_perfectHull_inf_separableClosure`, `maximal_isPurelyWild_iff_exists_perfectHull`, `maximal_isPurelyWild_inf_separableClosure`, `maximal_isPurelyWild_perfectHull`, `perfectHull_inf_separableClosure`, `perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild`, `perfectHull_inf_separableClosure_eq_self`, `perfectHull_perfectHull` (`ValuationTheory/Tame/PerfectHullMaximal.lean`)

### Theorem 13.31

- `exists_maximal_isPurelyWild`, `exists_maximal_isPurelyWild_le_separableClosure`, `maximal_isPurelyWild_le_separableClosure_of_isComplement`, `maximal_isPurelyWild_of_isComplement`, `perfectHull_isComplement_of_separableComplement` (`ValuationTheory/Tame/FieldComplements.lean`)
- `exists_fieldComplement_absoluteRamificationField_of_charP`, `exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP`, `maximal_isPurelyWild_iff_isComplement`, `maximal_isPurelyWild_le_separableClosure_iff_isComplement` (`ValuationTheory/Tame/RamificationFieldComplementExists.lean`)

### Theorem 13.32

- `exists_fieldComplement_absoluteRamificationField`, `exists_fieldComplement_absoluteRamificationField_separableClosure` (`ValuationTheory/Tame/RamificationFieldComplements.lean`)
- `isProPPrimeGroup_gal_absoluteRamificationField` (`ValuationTheory/Tame/RamificationGalProPPrime.lean`)
- `exists_algEquiv_of_maximal_isPurelyWild`, `exists_algEquiv_of_maximal_isPurelyWild_le_separableClosure` (`ValuationTheory/Tame/UniquePurelyWild.lean`)

### Lemma 13.33

- `IsPurelyWildField.intermediateField`, `IsSeparablyTameField.intermediateField`, `IsTameField.intermediateField`, `IsTameField.isTame`, `isPurelyWildField_iff_absoluteRamificationField_eq_bot`, `isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure`, `isTameField_iff_absoluteRamificationField_eq_top` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.34

- `isTameField_of_charZero_residueField` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.35

- `IsTameField.isDefectless`, `IsTameField.perfectField` (`ValuationTheory/Tame/TameFields.lean`)

### Corollary 13.36

- `IsTameField.isDefectless_intermediateField` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.37

- `IsClosedUnderPurelyWildPthRoots`, `IsClosedUnderPurelyWildPthRoots.exists_pow_eq`, `IsClosedUnderPurelyWildPthRoots.perfectField`, `IsTameField.eq_bot_of_isPurelyWild`, `IsTameField.exists_pow_eq`, `IsTameField.isAlgebraicallyMaximal`, `IsTameField.isClosedUnderPurelyWildPthRoots`, `isAlgebraicallyMaximal_of_forall_isPurelyWild`, `isClosedUnderPurelyWildPthRoots_of_forall_isPurelyWild`, `isPurelyWild_of_isImmediate` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`)
- `IsClosedUnderPurelyWildPthRoots.perfectField_residueField`, `isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField`, `isTameField_tfae` (`ValuationTheory/Tame/TameCharacterization.lean`)

### Corollary 13.38

- `IsTameField.isAlgebraicallyMaximal_and_perfectField` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`)
- `isAlgebraicallyMaximal_iff_isDefectless_of_perfectField`, `isTameField_iff_isAlgebraicallyMaximal_and_perfectField`, `isTameField_of_isAlgebraicallyMaximal_of_perfectField`, `isTameField_of_maximal_isImmediate_perfectHull` (`ValuationTheory/Tame/TameCharacterization.lean`)

### Corollary 13.39

- `exists_isTameField_with_addValueGroup_residueField_card`, `exists_isTameField_with_valueGroup_residueField_card` (`ValuationTheory/Tame/TameFieldExists.lean`)

Partial: Existence and cardinality. The valuation-transcendence-basis clause is not formalized.

### Lemma 13.40

- `isTameField_of_relativelyAlgClosed`, `lemma13_40` (`ValuationTheory/Tame/Lemma13_40.lean`)

### Corollary 13.41

- `exists_finiteRank_subfield_functionField`, `corollary13_41` (`ValuationTheory/Tame/Corollary13_41.lean`, with helpers in `ValuationTheory/Tame/Corollary13_41Helpers.lean`)

### Corollary 13.42

- `corollary13_42` (`ValuationTheory/Tame/Corollary13_42.lean`)

### Lemma 13.43

- `isDefectless_iff_forall_finiteDimensional_isPurelyWild`, `isSeparablyDefectless_iff_forall_finiteDimensional_isPurelyWild` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Lemma 13.44

- `IsClosedUnderPurelyWildArtinSchreier` (`ValuationTheory/Tame/ArtinSchreierPurelyWild.lean`)
- `IsSeparablyTameField.eq_bot_of_isPurelyWild`, `isClosedUnderPurelyWildArtinSchreier_of_forall_isPurelyWild`, `isSeparableAlgebraicallyMaximal_of_forall_isPurelyWild`, `isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField`, `isSeparablyTameField_tfae`, `isSeparablyTameField_tfae_of_charP` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Corollary 13.45

- `IsSeparablyTameField.dense_in_perfectHull`, `IsSeparablyTameField.eq_perfectHull_bot_of_maximal_isPurelyWild`, `IsSeparablyTameField.le_perfectHull_bot_of_isImmediate`, `IsSeparablyTameField.le_perfectHull_bot_of_isPurelyWild`, `IsSeparablyTameField.maximal_isPurelyWild_perfectHull_bot` (`ValuationTheory/Tame/SeparablyTame.lean`)

Partial: Uniqueness of the perfect hull, containment of immediate algebraic extensions, and density. The approximation-type remark is not formalized.

### Lemma 13.46

- `dense_in_perfectHull_of_isTameField_perfectHull_bot`, `isSeparablyTameField_iff_isTameField_perfectHull_bot` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Lemma 13.47

- `isSeparablyTameField_of_coarsening` (`ValuationTheory/Tame/Lemma13_47Coarsening.lean`), `isTameField_residueValuativeRelOfCoarsening` (`ValuationTheory/Tame/Lemma13_47Residue.lean`), `lemma13_47` (`ValuationTheory/Tame/Lemma13_47.lean`)

### Lemma 13.48

- `isSeparablyTameField_of_relativelyAlgClosed`, `lemma13_48` (`ValuationTheory/Tame/Lemma13_48.lean`)

### Corollary 13.49

- `corollary13_49` (`ValuationTheory/Tame/Corollary13_49.lean`, with helpers in `ValuationTheory/Tame/Corollary13_49Convex.lean` and `ValuationTheory/Tame/Corollary13_49Extend.lean`)

### Corollary 13.50

- `corollary13_50` (`ValuationTheory/Tame/Corollary13_42.lean`)

### §13.11 remark (no extensions of degree `p` ⇒ Kaplansky)

- Partial: `isKaplanskyField_of_forall_not_dvd_finrank` (`ValuationTheory/Tame/Theorem13_52.lean`) under the stronger hypothesis
  "no finite extension of degree divisible by `p`"; (KAP1) and (KAP2) follow from the literal hypothesis.
- Refuted: `kaplanskyRemark_counterexample`
  (`ValuationTheory/Tame/KaplanskyRemarkCounterexample.lean`). Let `K` be the compositum of the
  finite Galois 2-extensions of the perfect closure of `𝔽₄(t)`, with the trivial valuation.
  Then `K` has characteristic 2, admits no field extension of degree 2, and is not a Kaplansky
  field: the splitting field of `X⁴ + tX + t` yields a separable extension of degree 12, so
  (KAP3) fails for the residue field.

### Theorem 13.51

- `isPClosed_iff_forall_not_dvd_finrank`, `exists_root_of_forall_not_dvd_finrank`, `not_dvd_finrank_of_isPClosed` (`ValuationTheory/Tame/Theorem13_51.lean`)
- `IsPClosed` (`ValuationTheory/Tame/AdditivePolynomial.lean`)

### Theorem 13.52

- `theorem13_52`, `isAlgebraicallyMaximal_of_isPClosed`, `isDefectless_of_isPClosed`, `isKaplanskyField_of_isPClosed`, `isPClosed_of_isAlgebraicallyMaximal_of_isKaplanskyField` (`ValuationTheory/Tame/Theorem13_52.lean`)

### Theorem 13.53

- `theorem13_53`, `isPClosed_iff_isTameField_and_isKaplanskyField`, `isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField` (`ValuationTheory/Tame/Section13_11.lean`)

### Equations

#### (13.5)

- `valuation_eq_one_of_artinSchreier_eq_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

#### (13.6)

- `one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier`, `valuation_eq_one_of_artinSchreier_eq_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

#### (13.7)

- `one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier` (`ValuationTheory/Tame/ArtinSchreier.lean`)

## Chapter 14. Extremality, maximality, and defectless fields

### Lemma 14.1

- `isInseparablyDefectless_iff_isDefectlessInPthRootField`, `IsDefectlessInPthRootField.isInseparablyDefectless`, `isDefectlessInFiniteSubextensions_of_tower`, `isDefectlessInFiniteSubextensions_pthRootIterate`, `isDefectlessOverFinite_pthRootIterate`, `isInseparablyDefectless_iff_isDefectlessOverPthPowers` (`ValuationTheory/Tame/Lemma14_1Complete.lean`)
- `IsDefectlessInPthRootField`, `IsDefectlessOverPthPowers`, `IsInseparablyDefectless.isDefectlessInPthRootField`, `IsInseparablyDefectless.isDefectlessOverPthPowers`, `isDefectlessInPthRootField_iff_overPthPowers` (`ValuationTheory/Tame/Lemma14_1.lean`)
- `IsDefectlessInPthRootField.isDefectlessIn_of_le_pthRootIterate_one`, `isDefectlessIn_of_intermediateField_finrank_eq_one`, `pow_mem_inf_pthRootIterate`, `pow_mem_pthRootIterate_of_mem_succ`, `pthRootIterate_zero` (`ValuationTheory/Tame/Lemma14_1Converse.lean`)
- `finrank_frobeniusLayerImage_eq`, `frobeniusLayerTopEquiv`, `frobeniusLayerTopEquiv_vle`, `inertiaDeg_frobeniusLayerImage_eq`, `intermediateSubfieldEquiv`, `layerBaseEquiv`, `layerBaseEquiv_vle`, `posSubmonoidMap`, `posSubmonoidMap_coe`, `ramificationIdx_eq_of_ringEquiv`, `ramificationIdx_frobeniusLayerImage_eq`, `ringEquiv_symm_vle`, `valueGroupWithZeroEquiv`, `valueGroupWithZeroEquiv_mapValueGroupWithZero`, `valueGroupWithZeroEquiv_mk`, `valueGroupWithZeroEquiv_valuation` (`ValuationTheory/Tame/Lemma14_1Equiv.lean`)
- `finrank_extendScalars_sup_eq_of_le`, `finrank_extendScalars_sup_le` (`ValuationTheory/Tame/Lemma14_1Full.lean`)
- `finiteDimensional_extendScalars_of_finiteDimensional`, `finiteDimensional_extendScalars_sup_right`, `finiteDimensional_inf_pthRootIterate`, `finiteDimensional_of_le`, `isPurelyInseparable_extendScalars`, `isPurelyInseparable_intermediateField`, `isPurelyInseparable_of_le_pthRootIterate`, `sup_le_pthRootIterate_succ` (`ValuationTheory/Tame/Lemma14_1Helpers.lean`)
- `frobeniusImageIterateEquiv`, `frobeniusLayerImage`, `frobeniusLayerImage_le_pthRootIterate`, `isPurelyInseparable_extendScalars_pthRootIterate`, `isPurelyInseparable_pthRootIterate`, `mem_frobeniusLayerImage`, `pthRootIterate_le_frobeniusImageSubfield` (`ValuationTheory/Tame/Lemma14_1Layer.lean`)
- `finiteDimensional_frobeniusLayerImage`, `frobeniusLayerImageValuativeRel`, `isPurelyInseparable_frobeniusLayerImage`, `valuativeExtension_frobeniusLayerImage` (`ValuationTheory/Tame/Lemma14_1LayerTransport.lean`)
- `isDefectlessIn_iff_frobeniusImage`, `isDefectlessIn_iff_frobeniusPreimageField` (`ValuationTheory/Tame/Lemma14_1Step.lean`)

### Theorem 14.2

- `isInseparablyDefectless_iff_isKExtremal_pPolynomial`, `isInseparablyDefectless_iff_isOExtremal_pPolynomial` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

### Corollary 14.3

- `IsExtremal.isInseparablyDefectless` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

### Corollary 14.4

- `inseparablyDefectlessTheory`, `models_inseparablyDefectlessTheory_iff`, `insepDefectlessSentence`, `realize_insepDefectlessSentence`, `vfPIndepFormula`, `realize_vfPIndepFormula`, `vfPPolyKExtremalFormula`, `realize_vfPPolyKExtremalFormula`, `vfMonomialTerm`, `realize_vfMonomialTerm`, `vfSub`, `realize_vfSub`, `vfAllN`, `realize_vfAllN`, `vfProd`, `realize_vfProd`, `vfBigAnd`, `realize_vfBigAnd` (`ValuationTheory/Tame/Corollary14_4.lean`)
- `pBasisMonom`, `pBasisMonom_snoc`, `pBasisMonom_indep_iff`, `pBasisMonom_adjoin_basis`, `exists_pBasisMonom_basis` (`ValuationTheory/Tame/Corollary14_4Basis.lean`)

### Theorem 14.5

- `isInseparablyDefectless_iff_isDefectlessIn_pthPowers`, `isInseparablyDefectless_iff_finrank_pthPowers_eq`, `isInseparablyDefectless_iff_isDefectlessIn_pthRootField`, `finiteDimensional_pthRootField_of_finiteDimensional_pthPowers`, `inertiaDeg_pthPowers_eq_finrank_pthPowers`, `pow_range_index_eq_of_finite_index`, `ramificationIdx_pthPowers_eq_pow_index` (`ValuationTheory/Tame/FiniteInseparability.lean`)
- `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension`, `isInseparablyDefectless_iff_exists_maximal_immediate_separable`, `pthPowersAlgHom`, `pthPowersAlgebra`, `pthPowersImageSubalgebra`, `pthPowersTargetSubalgebra` (`ValuationTheory/Tame/Theorem14_5.lean`)

Theorem 14.5(a):

- `isInseparablyDefectless_iff_isDefectlessIn_pthPowers`, `isInseparablyDefectless_iff_finrank_pthPowers_eq` (`ValuationTheory/Tame/FiniteInseparability.lean`)

Theorem 14.5(b):

- `isInseparablyDefectless_iff_isDefectlessIn_pthRootField` (`ValuationTheory/Tame/FiniteInseparability.lean`)

Theorem 14.5(c):

- `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

Theorem 14.5(d):

- `isInseparablyDefectless_iff_exists_maximal_immediate_separable` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Corollary 14.6

- `corollary14_6`, `finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate`, `finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate`, `finrank_pthPowers_residueField_eq_of_isImmediate`, `pow_index_eq_of_isImmediate` (`ValuationTheory/Tame/Corollary14_6.lean`)

### Lemma 14.7

- `isInseparablyDefectless_and_finiteDimensional_pthPowers_iff` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Corollary 14.8

- `IsValuationPBasis`, `isInseparablyDefectless_iff_exists_isValuationPBasis` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Lemma 14.9

- `IsInseparablyDefectless.of_finiteDimensional` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Theorem 14.10

- `isInseparablyDefectless_of_adjoin_eq_top`, `isInseparablyDefectless_henselization_of_adjoin_eq_top` (`ValuationTheory/Tame/Theorem14_10.lean`)
- `exists_finset_adjoin_of_adjoin_eq_top`, `isStandardValuationIndependent_finset_and_compl`, `val_mem_range_of_pow_mem_range_finset_adjoin` (`ValuationTheory/Tame/Theorem14_10Helpers.lean`)
- `isInseparablyDefectless_of_adjoin_eq_top_general`, `isInseparablyDefectless_henselization_of_adjoin_eq_top_general` (`ValuationTheory/Tame/Theorem14_10Infinite.lean`)

### Corollary 14.11

- `isInseparablyDefectless_ratFunc_zmod`, `isDiscrete_laurentSeries`, `isInseparablyDefectless_henselization_ratFunc_zmod`, `isInseparablyDefectless_laurentSeries_zmod`, `isInseparablyDefectless_zmod`, `isRankLeOne_laurentSeries`, `isValuativeTopology_laurentSeries` (`ValuationTheory/Tame/Corollary14_11.lean`)
- `charP_henselization`, `charP_ratFunc_zmod`, `finiteDimensional_pthPowers_henselization_ratFunc_zmod`, `finiteDimensional_pthPowers_of_isValuationPBasis`, `finiteDimensional_pthPowers_ratFunc_zmod`, `finrank_pthPowers_eq_of_isValuationPBasis`, `finrank_pthPowers_henselization_ratFunc_zmod`, `finrank_pthPowers_ratFunc_zmod`, `henselizationRatFuncPBasis`, `isValuationPBasis_henselization_ratFunc_zmod`, `isValuationPBasis_of_span_of_distinct_val`, `isValuationPBasis_ratFunc_zmod`, `span_pthPowers_ratFunc_zmod` (`ValuationTheory/Tame/Corollary14_11Insep.lean`)
- `exists_perfectClosure_laurentSeries_zmod_eq_adjoin`, `finiteDimensional_pthPowers_laurentSeries_zmod`, `finrank_pthPowers_laurentSeries_zmod`, `instCharPLaurentSeriesZMod`, `isValuationPBasis_laurentSeries_zmod`, `laurentSeriesPBasis`, `laurentSeriesPBasis_ne_zero`, `perfectClosure_laurentSeries_zmod_eq_adjoin`, `span_pthPowers_laurentSeries_zmod`, `valued_laurentSeriesPBasis` (`ValuationTheory/Tame/Corollary14_11Laurent.lean`)
- `eq_of_valued_pthPower_mul_ratFuncPBasis_eq`, `ratFuncPBasis`, `ratFuncPBasis_ne_zero`, `valued_ratFunc_X_pow` (`ValuationTheory/Tame/Corollary14_11PBasis.lean`)

### Corollary 14.12

- `corollary14_12`, `charP_laurentSeriesPerfectHull`, `distance_laurentSeriesPerfectHull_artinSchreier`, `isHenselian_laurentSeries`, `isHenselian_laurentSeriesPerfectHull`, `isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier`, `laurentSeriesPerfectHull`, `laurentSeriesPerfectHullValuativeRel`, `not_mem_perfectClosure_laurentSeries_of_artinSchreier_inv_X`, `valuativeExtension_laurentSeriesPerfectHull` (`ValuationTheory/Tame/Corollary14_12.lean`)

### Example 14.13

- `not_mem_perfectClosure_ratFunc_of_artinSchreier_X`, `adjoin_artinSchreier_ratFunc_X_le_henselization`, `existsUnique_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`, `exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`, `finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `finrank_adjoin_artinSchreier_ratFunc_X`, `irreducible_artinSchreierPoly_ratFunc_X`, `valuation_le_one_of_artinSchreier_ratFunc_X`, `valuation_ratFunc_C_eq_one`, `valuation_ratFunc_X_lt_one_algClosure` (`ValuationTheory/Tame/Example14_13.lean`)
- `artinSchreier_ratFunc_X_approx_pow_sub`, `distance_artinSchreier_ratFunc_X_eq_Iic_zero`, `distance_eq_Iic_zero_of_forall_valuation_sub_lt`, `exists_valuation_sub_lt_of_artinSchreier_ratFunc_X`, `valuation_artinSchreier_ratFunc_X_approx` (`ValuationTheory/Tame/Example14_13Approx.lean`)
- `isImmediate_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `isImmediate_adjoin_artinSchreier_ratFunc_X`, `isInseparablyDefectless_perfectClosure_ratFunc_zmod`, `natCard_extensions_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `natCard_extensions_adjoin_artinSchreier_ratFunc_X`, `not_isHenselian_perfectClosure_ratFunc_zmod` (`ValuationTheory/Tame/Example14_13Immediate.lean`)

Partial: Concrete non-membership, irreducibility, extension count, immediacy, non-henselianity of the perfect hull, and the partial-sum approximation with `distance a = LowerSet.Iic 0`. The abstract approximation-type predicate `at(a, K)` is not in the library. Printed formulae for `b_i` on p. 365 are corrected in the file docstring.

### Lemma 14.14

- `distance_eq_of_artinSchreier_adjoin_eq` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Proposition 14.15

- `IsIdempotentDistance`, `isIndependentArtinSchreierDefect_iff_isIdempotentDistance` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Corollary 14.16

- `isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Proposition 14.17

- `artinSchreier_of_purelyInseparable_iff`, `artinSchreier_root_of_purelyInseparable`, `exists_cond14_6_of_not_inCompletion`, `exists_dependentArtinSchreierDefect_of_not_inCompletion`, `not_approxEquiv_of_not_cond14_6` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Proposition 14.18

- `distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect`, `not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Theorem 14.19

- `theorem14_19_a_defectless`, `theorem14_19_a_mem_bot`, `theorem14_19_b`, `theorem14_19_b_not_approxEquiv`, `theorem14_19_c`, `theorem14_19_c_approxEquiv_iff` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

Theorem 14.19(a):

- `theorem14_19_a_defectless`, `theorem14_19_a_mem_bot` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

Theorem 14.19(b):

- `theorem14_19_b`, `theorem14_19_b_not_approxEquiv` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

Theorem 14.19(c):

- `theorem14_19_c`, `theorem14_19_c_approxEquiv_iff` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Corollary 14.20

- `inCompletion_of_isPurelyInseparable_of_isImmediate`, `inCompletion_of_pow_mem_of_isImmediate` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Lemma 14.21

- `HasNoDependentArtinSchreierDefect.of_isDenseIn`, `HasNoIndependentArtinSchreierDefect.of_isDenseIn`, `IsArtinSchreierClosed.of_isDenseIn` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Corollary 14.22

- `IsSeparableAlgebraicallyMaximal.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`, `IsSeparableAlgebraicallyMaximal.hasNoDependentArtinSchreierDefect`, `IsSeparableAlgebraicallyMaximal.hasNoIndependentArtinSchreierDefect`, `eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Lemma 14.23

- `exists_independentArtinSchreierDefect_in_algebraicallyMaximal` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Corollary 14.24

- `not_independentArtinSchreierDefect_distance_one_of_exists_sepAlgClosed` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Lemma 14.25

- `hasNoIndependentArtinSchreierDefect_of_forall_coarsening` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Lemma 14.26

- `lemma14_26`, `exists_pow_mem_compositum_separableClosure`, `mem_range_toCompositum_of_isSeparable` (`ValuationTheory/Tame/Lemma14_26Packaged.lean`)
- `isMaximalField_compositumInAlgClosure` (`ValuationTheory/Tame/Lemma14_26Immediacy.lean`)
- `mem_image_of_isSeparable_of_mem_compositum` (`ValuationTheory/Tame/Lemma14_26SepClosed.lean`)

### Proposition 14.27

- `hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal`, `mem_range_of_isSeparable_of_isImmediate` (`ValuationTheory/Tame/Proposition14_27.lean`)

### Lemma 14.28

- `exists_artinSchreier_of_isPurelyInseparable`, `isIndependentArtinSchreierDefect_of_isPurelyInseparable`, `lemma14_28` (`ValuationTheory/Tame/ArtinSchreierPurelyInseparable.lean`)

### Lemma 14.29

- `IsInseparablyDefectless.of_artinSchreier` (`ValuationTheory/Tame/InseparablyDefectlessArtinSchreier.lean`)
- `IsInseparablyDefectless.of_finiteDimensional_of_charP`, `IsInseparablyDefectless.of_finiteDimensional_of_isHenselian` (`ValuationTheory/Tame/InseparablyDefectlessFinite.lean`)

### Example 14.30

- `ratFuncPerfectHull`, `subsingleton_extensions_ratFuncPerfectHull`, `ratFuncPerfectHullValuativeRel`, `valuativeExtension_ratFuncPerfectHull`, `perfectField_ratFuncPerfectHull`, `valueGroup_ratFuncPerfectHull_p_divisible`, `isAlgClosed_residueField_ratFunc`, `isAlgClosed_residueField_ratFuncPerfectHull` (`ValuationTheory/Tame/Example14_30Setup.lean`)
- `finrank_and_ramificationIdx_ratFunc_artinSchreier_inv_pow`, `not_mem_ratFuncPerfectHull_of_artinSchreier_inv_pow`, `finrank_ratFuncPerfectHull_artinSchreier_inv_pow`, `subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow`, `isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow`, `defect_ratFuncPerfectHull_artinSchreier_inv_pow`, `not_exists_purelyInseparable_ratFuncPerfectHull` (`ValuationTheory/Tame/Example14_30Immediate.lean`)
- `invTRoot`, `invTRoot_pow_p`, `invTRoot_pow_p_pow`, `example14_30PartialSum`, `example14_30PartialSum_artinSchreier`, `valuation_sub_example14_30PartialSum_pow`, `isPseudoCauchy_example14_30PartialSum`, `isPseudoLimit_example14_30PartialSum`, `one_lt_valuation_sub_example14_30`, `distance_example14_30`, `isIdempotentDistance_example14_30` (`ValuationTheory/Tame/Example14_30Approx.lean`)
- `ratFuncPerfectHullT`, `example14_30RemarkScaledRoot`, `example14_30RemarkScaledRoot_artinSchreier`, `exists_artinSchreier_root_of_example14_30RemarkPow`, `not_mem_ratFuncPerfectHull_of_example14_30RemarkPow`, `finrank_ratFuncPerfectHull_example14_30RemarkPow`, `subsingleton_extensions_ratFuncPerfectHull_example14_30RemarkPow`, `isImmediate_ratFuncPerfectHull_example14_30RemarkPow`, `not_mem_ratFuncPerfectHull_of_example14_30Remark`, `finrank_ratFuncPerfectHull_example14_30Remark`, `subsingleton_extensions_ratFuncPerfectHull_example14_30Remark`, `isImmediate_ratFuncPerfectHull_example14_30Remark`, `mem_ratFuncPerfectHull_of_pow_eq_inv_t`, `adjoin_eq_bot_of_pow_eq_inv_t`, `exists_mem_ratFuncPerfectHull_pow_eq_inv_t` (`ValuationTheory/Tame/Example14_30Remark.lean`)

Complete for the book's example (pp. 375–377), including the closing remark: for every `n`, a root of `X^p - X - 1/t^{p^{n+1}}` and a root of `Y^p - t^{n(p-1)} Y - 1/t` generate a nontrivial immediate extension of `K` (immediacy uses `[IsAlgClosed k]`, as in the earlier 14.30 files), while a root of the limit polynomial `Y^p - 1/t` already lies in `K` because `K` is perfect. The Generalized Stability Theorem remark is out of scope.

### Example 14.31

- `composeValuationSubring`, `composeValuativeRel`, `composeValuativeRel_vle_one_iff`, `composeValuativeRel_vle_iff`, `isCoarsening_composeValuativeRel`, `coarseningKernel_composeValuativeRel_ne_bot`, `valuativeExtension_composeValuativeRel`, `isImmediate_of_coarsening`, `convexSubgroupCutLower`, `Iic_one_lt_convexSubgroupCutLower`, `lt_of_mem_coarseningKernel_of_one_lt` (`ValuationTheory/Tame/ComposedValuation.lean`)
- `residueEquivRatFunc`, `residueEquivRatFuncPerfectHull`, `residueEquivRatFuncPerfectHullBar`, `example14_31BaseValuativeRel`, `example14_31ValuativeRel`, `isCoarsening_example14_31`, `valuativeExtension_example14_31`, `isImmediate_example14_31`, `isConvexSubgroup_coarseningKernel_example14_31`, `coarseningKernel_example14_31_ne_bot`, `mem_coarseningKernel_lt_valuation_sub_example14_31`, `distance_example14_31`, `Iic_one_lt_distance_example14_31`, `isIdempotentDistance_example14_31` (`ValuationTheory/Tame/Example14_31.lean`)

Complete for the book's example (p. 377): general valuation composition `v ∘ v̄` on any field with a valuation `v̄` on its residue field, coarsening kernel `H`, immediacy inheritance from a coarsening, and for Example 14.30's `K = k(t)^{1/p^∞}` with `k` algebraically closed carrying a nontrivial valuation `v̄`: `(K(ϑ)/K, v')` is immediate, `H` is a nontrivial convex subgroup of `v'K̃`, `distance ϑ = convexSubgroupCutLower H` (encoding `H⁻` with unattained bound `β < v'(ϑ - b)`), `LowerSet.Iic 1 < distance ϑ` (strictly smaller than `0⁻` additively), and `IsIdempotentDistance p ϑ`.

### Example 14.32

- `example14_32Base`, `charP_example14_32Base`, `isSeparable_example14_32Base`, `isSepClosed_example14_32Base`, `example14_32BaseValuativeRel`, `valuativeExtension_example14_32Base`, `isHenselian_example14_32Base`, `isSeparableAlgebraicallyMaximal_example14_32Base`, `valueGroup_example14_32Base_divisible`, `isAlgClosed_residueField_example14_32Base`, `not_mem_example14_32Base_of_pow_eq_inv_X`, `isImmediateIntermediate_example14_32Base_eta`, `inCompletion_example14_32Base_eta` (`ValuationTheory/Tame/Example14_32Setup.lean`)
- `example14_32ValuativeRel`, `isCoarsening_example14_32`, `valuativeExtension_example14_32Base_ratFunc`, `valuation_ratFunc_X_lt_of_mem_base`, `coarseningKernel_example14_32_eq_range`, `convexSubgroupCutUpper`, `example14_32BaseSubgroup`, `isConvexSubgroup_example14_32BaseSubgroup` (`ValuationTheory/Tame/Example14_32Field.lean`)
- `valuation_eta_sub_gt_of_mem_cutUpper`, `exists_valuation_eta_sub_lt_of_mem_baseSubgroup`, `distance_example14_32Eta`, `not_inCompletion_example14_32Eta` (`ValuationTheory/Tame/Example14_32Eta.lean`)
- `example14_32Theta_rhs_eq`, `valuation_theta_sub_eta_div_X_lt`, `valuation_sub_example14_32Theta_eq`, `not_mem_example14_32_theta`, `finrank_example14_32_theta`, `example14_32ThetaCut`, `distance_example14_32Theta`, `approxEquiv_example14_32Theta`, `not_isIdempotentDistance_example14_32Theta`, `distance_example14_32Theta_ne_cutLower`, `distance_example14_32Theta_ne_cutUpper` (`ValuationTheory/Tame/Example14_32Theta.lean`)
- `example14_32_theta_mul_X_pow_eq`, `example14_32_valuation_theta_mul_X_eq_one`, `example14_32_xadic_inertiaDeg_eq`, `example14_32_xadic_ramificationIdx_eq_one`, `example14_32_xadic_subsingleton_extensions` (`ValuationTheory/Tame/Example14_32Defect.lean`)
- `example14_32_xadic_residue_pow_mem`, `example14_32_xadic_residue_isPurelyInseparable`, `example14_32_coarsen_extension`, `example14_32_eq_composeValuativeRel`, `subsingleton_extensions_example14_32_theta` (`ValuationTheory/Tame/Example14_32Composite.lean`)
- `isImmediate_example14_32_theta`, `defect_example14_32_theta`, `example14_32ThetaCut_iff_cutLower_on_base` (`ValuationTheory/Tame/Example14_32Immediate.lean`)

Complete for the book's example (p. 377): `K₀ = k(t)^{sep}` with `t`-adic extension `v_t` (separably closed, henselian, separable-algebraically maximal, divisible value group, algebraically closed residue field when `[IsAlgClosed k]`), `η^p = 1/t` lying in `K₀^c \ K₀` via Corollary 14.44; `K = K₀(x)` with composed valuation `v = v_x ∘ v_t`, `distance η = convexSubgroupCutUpper H` encoding `(vK₀)⁺` and `¬ InCompletion K η`; dependent Artin–Schreier defect extension `X^p - X - (η/x)^p` with `ApproxEquiv ϑ (η/x)`, `distance ϑ = example14_32ThetaCut w` encoding `(-vx + vK₀)⁺`, `¬ IsIdempotentDistance p ϑ`, unique valuation extension, `IsImmediate`, and `defect = p`; plus both halves of the closing remark (`distance ϑ` is neither `H'⁻` nor `H'⁺` for any subgroup `H'` of `vK̃`, while on `vK` itself `(-vx + vK₀)⁺` coincides with `vK₀⁻`).

### Example 14.33

- `example14_33Seq`, `example14_33Level`, `example14_33Field`, `charP_example14_33Field`, `isSeparable_example14_33Field`, `artinSchreier_step_props`, `valuation_example14_33Seq_pow`, `valuation_pow_mem_ratFunc_of_mem_level` (`ValuationTheory/Tame/Example14_33Tower.lean`)
- `subsingleton_extensions_example14_33Field`, `example14_33FieldValuativeRel`, `valuativeExtension_example14_33Field`, `valueGroup_example14_33Field_p_divisible_hull`, `valueGroup_example14_33Field_p_divisible`, `isAlgClosed_residueField_example14_33Field`, `valuation_seq_not_mem_level` (`ValuationTheory/Tame/Example14_33Field.lean`)
- `example14_33PartialSum`, `example14_33PartialSum_mem_level`, `example14_33PartialSum_succ_pow`, `not_mem_example14_33Field_of_pow_eq_inv_X`, `isPurelyInseparable_example14_33Field_eta`, `finrank_example14_33Field_eta`, `subsingleton_extensions_example14_33Field_eta`, `isImmediate_example14_33Field_eta`, `defect_example14_33Field_eta`, `eta_sub_partialSum_succ_pow`, `valuation_eta_sub_partialSum_succ_pow`, `one_lt_valuation_sub_example14_33Eta`, `distance_example14_33Eta`, `not_isInseparablyDefectless_example14_33Field` (`ValuationTheory/Tame/Example14_33Eta.lean`)
- `example14_33Theta_rhs_eq`, `valuation_theta_sub_eta_div_X_lt_inv_X`, `valuation_sub_example14_33Theta_eq`, `inv_X_lt_valuation_sub_example14_33Theta`, `not_mem_example14_33Field_theta`, `finrank_example14_33Field_theta`, `distance_example14_33Theta`, `approxEquiv_example14_33Theta`, `not_isIdempotentDistance_example14_33Theta`, `subsingleton_extensions_example14_33Field_theta`, `isImmediate_example14_33Field_theta`, `defect_example14_33Field_theta` (`ValuationTheory/Tame/Example14_33Theta.lean`)

Complete for the book's example (p. 378): tower `K = k(a_i | i ∈ ℕ)` with `a_0^p - a_0 = 1/t` and `a_{i+1}^p - a_{i+1} = -a_i`, unique valuation extension, `vK = p^{-∞} ℤ` (`p`-divisible hull), algebraically closed residue field; purely inseparable extension `η^p = 1/t` with partial sums `c_i`, `distance η = LowerSet.Iic 1` with unattained infimum `1 < v(η - b)` encoding `0⁻`, immediate degree-`p` defect extension (`defect = p`), and `¬ IsInseparablyDefectless K`; dependent Artin–Schreier extension `X^p - X - (η/t)^p` (`1/t^{p+1}`) proved directly without `[IsHenselian K]`, with `ApproxEquiv ϑ (η/t)`, `distance ϑ = LowerSet.Iic (v(1/t))` with unattained infimum `v(1/t) < v(ϑ - b)` encoding `(-1)⁻`, `¬ IsIdempotentDistance p ϑ`, unique valuation extension, `IsImmediate`, and `defect = p`.

### Example 14.34

- `fixedIntermediateValuativeRel`, `IsImmediateInFixed`, `IsImmediateAdjoinFixed`, `distanceOver`, `ApproxEquivOver`, `IsDependentArtinSchreierDefectFixed`, `IsIndependentArtinSchreierDefectFixed`, `IsDependentArtinSchreierDefectFixedOver`, `IsIndependentArtinSchreierDefectFixedOver`, `HasNoIndependentArtinSchreierDefectFixedOver`, `HasNoIndependentArtinSchreierDefectFixed`, `distanceOver_bot_eq_distance` (`ValuationTheory/Tame/Example14_34Defect.lean`)
- `isRankLeOne_completion`, `isHenselian_completion_of_isRankLeOne`, `exists_henselization_algHom_completion`, `exists_henselization_sub_lt` (`ValuationTheory/Tame/Example14_34Completion.lean`)
- `intermediateAlgClosureEquiv`, `intermediateAlgClosureValuativeRel`, `distanceOver_eq_of_dense`, `approxEquivOver_of_dense`, `isRankLeOne_of_algebraic` (`ValuationTheory/Tame/Example14_34Independence.lean`)
- `intermediateAlgClosureValuativeRel_eq_absolute`, `approxEquiv_algClosureEquiv_iff`, `approxEquiv_iff_absolute_of_henselian` (`ValuationTheory/Tame/Example14_34Prop1418.lean`)
- `not_approxEquivOver_purelyInseparable_of_independent` (`ValuationTheory/Tame/Example14_34Prop1418Fixed.lean`)
- `isRankLeOne_example14_33Field`, `example14_34Extension`, `example14_34Henselization`, `example14_34Eta`, `example14_34Admissible`, `exists_maximal_example14_34Admissible`, `example14_34MaximalField`, `not_mem_example14_34MaximalField_eta`, `distanceOver_example14_34MaximalField_eta`, `isPurelyInseparable_example14_34MaximalField_eta` (`ValuationTheory/Tame/Example14_34Field.lean`)
- `isHenselian_example14_34MaximalField`, `hasNoIndependent_example14_34MaximalField` (`ValuationTheory/Tame/Example14_34Maximal.lean`)
- `distanceOver_example14_34MaximalField_eq_distance`, `isImmediateAdjoinFixed_example14_34MaximalField_eta` (`ValuationTheory/Tame/Example14_34Immediate.lean`)
- `example14_34Theta`, `isDependent_example14_34MaximalField_theta` (`ValuationTheory/Tame/Example14_34Dependent.lean`)
- `example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian`, `finrank_example14_34MaximalField_theta`, `subsingleton_extensions_example14_34MaximalField_theta`, `isImmediateAdjoinFixed_example14_34MaximalField_theta`, `defect_example14_34MaximalField_theta` (`ValuationTheory/Tame/Example14_34ThetaDefect.lean`)
- `example14_34PerfectHull`, `example14_34MaximalField_le_perfectHull`, `isPerfect_example14_34PerfectHull`, `isHenselian_example14_34PerfectHull`, `not_mem_example14_34PerfectHull_theta`, `finrank_example14_34PerfectHull_theta`, `subsingleton_extensions_example14_34PerfectHull_theta`, `isImmediateAdjoinFixed_example14_34PerfectHull_theta`, `defect_example14_34PerfectHull_theta`, `isIndependent_example14_34PerfectHull_theta`, `not_hasNoIndependent_example14_34PerfectHull`, `not_finiteDimensional_example14_34PerfectHull` (`ValuationTheory/Tame/Example14_34PerfectHull.lean`)

Complete for the book's example (pp. 378–379): `L` is chosen by Zorn's lemma as a maximal separable algebraic extension of the henselization of Example 14.33 keeping `dist(η, L) = 0⁻` (rather than as a transfinite tower). Proves `L` is henselian, admits no independent Artin–Schreier defect extension, keeps `η ∉ L` and `distanceOver L η = dist(η, K) = LowerSet.Iic 1` with `L(η) / L` purely inseparable and immediate, and admits the dependent Artin–Schreier defect extension `L(ϑ) / L` (`[L(ϑ) : L] = p`, unique extension, `IsImmediate`, `defect = p`). Also formalizes the closing perfect-hull paragraph: over `L^{1/p^∞}`, `L^{1/p^∞}(ϑ) / L^{1/p^∞}` is still an immediate Artin–Schreier defect extension of degree `p` with unique extension and `defect = p`, and is independent since `L^{1/p^∞}` is perfect, while `L^{1/p^∞} / L` is infinite. Printed citations Corollary 15.27, Lemma 15.29, and Corollary 15.23 map to Proposition 14.17, Lemma 14.28, and Corollary 14.16.

### Example 14.35

- `isPurelyWildField_of_divisible_of_isAlgClosed`, `isAlgClosed_of_isAlgebraicallyMaximal_of_divisible_of_isAlgClosed`, `isAlgClosed_of_isImmediate_of_isMaximalField` (`ValuationTheory/Tame/Example14_35General.lean`)
- `example14_35Henselization`, `example14_35RamField`, `example14_35Seq`, `isHenselian_example14_35RamField`, `isSeparable_example14_35RamField`, `example14_35RamField_isPPrimeDivisible`, `example14_35RamField_inv_X_val_props`, `isAlgClosed_residueField_example14_35RamField` (`ValuationTheory/Tame/Example14_35Base.lean`)
- `example14_35Level`, `example14_35Field`, `example14_35FieldValuativeRel`, `isHenselian_example14_35Field`, `isSeparable_example14_35Field`, `valuation_example14_35SeqInField_pow`, `valuation_pow_mem_ramField_of_mem_level`, `valuation_seq_not_mem_level_example14_35` (`ValuationTheory/Tame/Example14_35Tower.lean`)
- `valueGroup_example14_35Field_divisible`, `isAlgClosed_residueField_example14_35Field`, `isPurelyWildField_example14_35Field`, `isRankLeOne_example14_35Field` (`ValuationTheory/Tame/Example14_35Field.lean`)
- `example14_35Eta`, `example14_35Eta_pow`, `one_lt_valuation_sub_example14_35Eta`, `not_mem_example14_35Field_eta`, `distance_example14_35Eta`, `isPurelyInseparable_example14_35Field_eta`, `isImmediateIn_example14_35Field_eta`, `example14_35Theta`, `example14_35Theta_artinSchreier`, `approxEquiv_example14_35Theta`, `not_mem_example14_35Field_theta`, `isDependent_example14_35Field_theta` (`ValuationTheory/Tame/Example14_35Eta.lean`)

- `example14_35MaximalField`, `isHenselian_example14_35MaximalField`, `valueGroup_example14_35MaximalField_divisible`, `isAlgClosed_residueField_example14_35MaximalField`, `isPurelyWildField_example14_35MaximalField`, `hasNoIndependentFixed_example14_35MaximalField`, `hasNoIndependent_example14_35MaximalField` (`ValuationTheory/Tame/Example14_35Maximal.lean`)
- `example14_35L0`, `isHenselian_example14_35L0`, `valueGroup_example14_35L0_divisible`, `isAlgClosed_residueField_example14_35L0`, `isPurelyWildField_example14_35L0`, `isDependent_example14_35MaximalField_theta`, `finrank_example14_35MaximalField_theta`, `isImmediateAdjoinFixed_example14_35MaximalField_theta`, `defect_example14_35MaximalField_theta`, `isAlgClosed_of_isImmediate_isMaximalField_example14_35MaximalField`, `exists_algHom_example14_35L0_of_isMaximalField`, `not_separablyClosed_in_maximalImmediate_example14_35MaximalField` (`ValuationTheory/Tame/Example14_35L0.lean`)
- `isPurelyWildField_completion` (`ValuationTheory/Tame/Example14_35PurelyWildCompletion.lean`)
- `linearDisjoint_example14_35L0_completion`, `hasNoIndependent_completion_example14_35MaximalField`, `valueGroup_completion_example14_35MaximalField_divisible`, `isAlgClosed_residueField_completion_example14_35MaximalField`, `isPurelyWildField_completion_example14_35MaximalField`, `example14_35L0Comp`, `finrank_example14_35L0Comp`, `not_mem_completion_example14_35ThetaComp`, `exists_algHom_example14_35L0Comp_of_isMaximalField`, `not_separablyClosed_in_maximalImmediate_completion_example14_35` (`ValuationTheory/Tame/Example14_35Completion.lean`)
- `finrank_example14_35Field_theta`, `subsingleton_extensions_example14_35Field_theta`, `isImmediate_example14_35Field_theta`, `defect_example14_35Field_theta` (`ValuationTheory/Tame/Example14_35ThetaDefect.lean`)

Complete for the book's example (p. 379). General facts proved: a henselian valued field with divisible value group and algebraically closed residue field is `IsPurelyWildField`; an algebraically maximal henselian field with those properties, and every maximal immediate extension of a field with those properties, is algebraically closed; and the completion of a henselian `IsPurelyWildField` is again `IsPurelyWildField`. The base `k(t)^r` is realized as `absoluteRamificationField` of `Henselization (RatFunc k)` (since `absoluteRamificationField` requires a henselian base). The tower `K = k(t)^r(a_i | i ∈ ℕ)`, the Zorn maximal field `L`, and `L⁰ = L(ϑ)` are all henselian with divisible value group, algebraically closed residue field (when `k` is algebraically closed), and `IsPurelyWildField`. `L` admits no independent Artin–Schreier defect extension; `L⁰ / L` is an immediate dependent Artin–Schreier defect extension of degree and defect `p`; `L⁰` embeds over `L` into every maximal immediate extension of `L`, so `L` is not separable-algebraically closed in any maximal immediate extension. For the completion paragraph: `L⁰ / L` is linearly disjoint from `Lᶜ / L`, `Lᶜ` admits no independent Artin–Schreier defect extension by Lemma 14.21, `Lᶜ` is `IsPurelyWildField`, and `L⁰ · Lᶜ` has degree `p` over `Lᶜ` and embeds over `Lᶜ` into every maximal immediate extension of `Lᶜ`, so `Lᶜ` is not separable-algebraically closed in any maximal immediate extension. Also `[K(ϑ) : K] = p`, the valuation of `K` extends uniquely to `K(ϑ)`, and, when `k` is algebraically closed, `K(ϑ) / K` is immediate with `defect = p`.

### Theorem 14.36

- `isDefectless_of_isSeparablyDefectless_of_hasSeparableCompletion`, `HasSeparableCompletion`, `hasSeparableCompletion_completion` (`ValuationTheory/Tame/Theorem14_36.lean`)

Partial: Henselian case, with `HasSeparableCompletion` packaging the finite-defectless consequence of “`K^c | K` is separable”. The converse implication has not been checked, and the Lean statement assumes henselianity.

### Theorem 14.37

- `isSeparablyDefectless_iff_isDefectless_completion`, `isDefectless_completion_of_isSeparablyDefectless`, `isSeparablyDefectless_completion_of_isSeparablyDefectless` (`ValuationTheory/Tame/Section14_10.lean`)
- `irreducible_minpoly_map_completion`, `isHenselian_completion`, `mem_range_of_isSeparable_of_mem_completion` (`ValuationTheory/Tame/CompletionHenselian.lean`)
- `exists_root_valuation_sub_lt`, `exists_root_valuation_sub_lt_of_eval_lt`, `exists_stability_splittingField`, `mem_adjoin_simple_of_valuation_sub_lt`, `mem_adjoin_simple_of_valuation_sub_lt_kras`, `valuation_le_of_aeval_eq_zero` (`ValuationTheory/Tame/KrasnerSplitting.lean`)
- `isDefectless_completion_of_isSeparablyDefectless_completion` (`ValuationTheory/Tame/Theorem14_36.lean`)
- `isSeparablyDefectless_of_isDefectless_completion` (`ValuationTheory/Tame/Theorem14_37.lean`)

### Lemma 14.38

- `IsExtremal.isOExtremalPoly`, `IsKExtremalPoly`, `IsOExtremalPoly`, `isKExtremalPoly_iff_isKExtremal`, `isOExtremalPoly_iff_isOExtremal`, `lemma14_38_K`, `lemma14_38_O` (`ValuationTheory/Tame/Lemma14_38.lean`)

Lemma 14.38(1):

- `lemma14_38_K` (`ValuationTheory/Tame/Lemma14_38.lean`)

Lemma 14.38(2):

- `lemma14_38_O` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Corollary 14.39

- `isKExtremalPoly_of_forall_isOExtremalPoly`, `isKExtremalPoly_of_forall_separable_isOExtremalPoly`, `not_isOExtremalPoly_comp_inv_mul_X` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Proposition 14.40

- `isAlgebraicallyMaximal_iff_forall_isKExtremalPoly`, `isAlgebraicallyMaximal_iff_forall_isOExtremalPoly` (`ValuationTheory/Tame/Section14_11.lean`)

### Proposition 14.41

- `isHenselian_of_forall_separable_isOExtremalPoly` (`ValuationTheory/Tame/Section14_11.lean`)
- `isHenselian_of_forall_separable_isKExtremalPoly`, `isAlgebraicallyMaximal_of_forall_isKExtremalPoly`, `isSeparableAlgebraicallyMaximal_of_forall_separable_isKExtremalPoly` (`ValuationTheory/Tame/Proposition14_41K.lean`, with support in `ValuationTheory/Tame/FiniteRankConvex.lean`, `ValuationTheory/Tame/CoarseningHenselian.lean`, and `ValuationTheory/Tame/Proposition14_41KHelpers.lean`)

### Corollary 14.42

- `valuedFieldLanguage`, `valuedFieldStructure`, `kExtremalSentence` (`ValuationTheory/Tame/ValuedFieldLanguage.lean`)
- `algMaximalTheory`, `models_algMaximalTheory_iff` (`ValuationTheory/Tame/Elementarity14_12.lean`)

### Corollary 14.43

- `IsExtremal.isAlgebraicallyMaximal`, `IsExtremal.isHenselian` (`ValuationTheory/Tame/Section14_11.lean`)

### Corollary 14.44

- `HasTrivialBreadth`, `IsPseudoCauchy.eventually_val_sub_eq_of_not_isPseudoLimit`, `IsPseudoCauchy.exists_isPseudoLimit_of_isAlgebraicType`, `IsSeparableAlgebraicallyMaximal.existsUnique_isPseudoLimit_and_isPurelyInseparable`, `IsSeparableAlgebraicallyMaximal.hasTrivialBreadth_of_isAlgebraicType`, `IsSeparableAlgebraicallyMaximal.inCompletion_of_isImmediate`, `IsSeparableAlgebraicallyMaximal.isPurelyInseparable_of_isImmediate`, `hasTrivialBreadth_iff_breadth_eq_zero` (`ValuationTheory/Tame/Corollary14_44.lean`)

### Corollary 14.45

- `IsSeparableAlgebraicallyMaximal.isAlgebraicallyMaximal_completion` (`ValuationTheory/Tame/Corollary14_45.lean`)

### Corollary 14.46

- `vfBezoutFormula`, `sepKExtremalSentence`, `sepAlgMaximalTheory`, `models_sepAlgMaximalTheory_iff` (`ValuationTheory/Tame/Elementarity14_12.lean`)

### §§14.11–14.12 (`p`-polynomial remarks)

- `exists_separable_additivePoly_sub_C_not_isKExtremalPoly`, `exists_separable_additivePoly_sub_C_not_isOExtremalPoly`, `isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isKExtremalPoly`, `isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isOExtremalPoly`, `exists_additivePoly_sub_C_not_isKExtremalPoly`, `exists_additivePoly_sub_C_not_isOExtremalPoly`, `isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isKExtremalPoly`, `isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isOExtremalPoly` (`ValuationTheory/Tame/Section14_12PPoly.lean`) — for a henselian valued field `(K, v)` of prime characteristic `p`, characterizes `IsAlgebraicallyMaximal K` via `K`- and `𝒪`-extremality with respect to all `p`-polynomials `A - C c` (`IsAdditivePolynomial p A`), and `IsSeparableAlgebraicallyMaximal K` via all separable `p`-polynomials `A - C c`.

### Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields)

General field-theoretic results (Mathlib-upstream candidates) used in §§14.13–14.14:

- `not_charP_dvd_finrank_of_isSepClosed`, `not_odd_prime_dvd_finrank_of_isSepClosed`, `not_isSquare_neg_one_of_finrank_two_of_isSepClosed` (`ValuationTheory/FieldTheory/ArtinSchreierCyclic.lean`)
- `finrank_eq_two_of_isGalois_of_isSepClosed`, `isSemireal_of_isGalois_of_isSepClosed`, `isRealClosed_of_isGalois_of_isSepClosed`, `charZero_of_isSepClosed`, `isRealClosed_of_isSepClosed`, `isAlgClosed_of_isSepClosed_of_finiteDimensional`, `finrank_eq_two_of_isSepClosed`, `exists_sq_eq_neg_one_adjoin_eq_top_of_isSepClosed`, `artinSchreier_of_isSepClosed`, `not_isSepClosed_of_isAlgClosed_of_one_lt_finrank`, `artinSchreier_of_isAlgClosed`, `isRealClosed_of_isAlgClosed`, `finrank_eq_two_of_isAlgClosed`, `artinSchreier_algebraicClosure` (`ValuationTheory/FieldTheory/ArtinSchreierRealClosed.lean`)

### Theorem 14.47

- `IsHenselianByFinite`, `IsCompatibleWithOrder`, `theorem14_47`, `isRealClosed_and_isAlgClosed_henselianPart`, `henselization_eq_adjoin_sqrt_neg_one`, `natCard_extensions_henselization_eq_two`, `isDefectless_henselization_of_mem_extensions`, `isAlgClosed_residueField_of_between_henselianPart`, `isRealClosed_residueField_iff_isCoarsening_core` (`ValuationTheory/Tame/Theorem14_47.lean`, `Theorem14_47Core.lean`, `Theorem14_47Helpers.lean`, `Theorem14_47Residue.lean`; arbitrary-rank finite Weak Approximation in `ValuationTheory/Henselian/WeakApproximationFinite.lean`: `weakApproximation_finset`, `weakApproximation`). Note: the printed text says 'finest'; with `≤` meaning coarser-than, the proof gives that `v_c^K` is the coarsest such coarsening; we state the equivalence.

### Corollary 14.48

- `corollary14_48` (`ValuationTheory/Tame/Theorem14_47.lean`)

### Theorem 14.49

- `IsMaximalByFinite`, `IsAlmostMaximal`, `theorem14_49`, `isMaximalField_henselization_of_isMaximalByFinite`, `isMaximalField_henselianPart_of_isMaximalByFinite`, `completeSpace_of_isMaximalByFinite_of_not_isTrivial_henselianPart`, `isAlmostMaximal_of_isMaximalByFinite_of_isTrivial_henselianPart` (`ValuationTheory/Tame/Theorem14_49.lean`, `Theorem14_49Helpers.lean`, `Theorem14_49Density.lean`, `Theorem14_49Completion.lean`). Note: the statement of (4) says that `(K, v)` is almost maximal, while the last line of the proof says that `(K, v)` is almost complete.

### Examples 14.50

- `isTrivial_of_isHenselian_real`, `not_isHenselian_real_of_not_isTrivial`, `isTrivial_henselianPart_real`, `isAlgClosed_of_isMaximalField_of_isImmediate`, `continuum_le_mk_of_isMaximalField`, `mk_eq_continuum_of_countable_of_isMaximalField` (`ValuationTheory/Tame/Example14_50Base.lean`)
- `exists_example14_50_complex_of_countable`, `example14_50_complex_charZero`, `example14_50_complex_mixedChar` (`ValuationTheory/Tame/Example14_50.lean`)
- `isSphericallyComplete_composeValuativeRel_laurentSeries`, `isMaximalField_composeValuativeRel_laurentSeries`, `isHenselian_residue_of_isHenselian_composeValuativeRel`, `not_isTrivial_henselianPart_composeValuativeRel`, `laurentSeriesResidueEquiv` (`ValuationTheory/Tame/Example14_50CompositeBase.lean`)
- `laurentSeriesCompositeValuativeRel`, `laurentSeriesCompositeResidueEquiv`, `example14_50_composite_of_complex`, `example14_50_composite_charZero`, `example14_50_composite_mixedChar` (`ValuationTheory/Tame/Example14_50Composite.lean`)

Both the `ℂ|ℝ` examples (residue characteristic 0 and mixed characteristic `p`, with trivial henselian part) and the composite `ℂ((t))|ℝ((t))` variant (residue characteristic 0 and mixed characteristic `p`, with henselian part equal to `laurentSeriesValuativeRel ℝ`) are formalized. The paragraph after (14.22) (reducing a finite defectless-by-finite extension `(L|K, v)` to an immediate degree-`p` extension) remains out of scope pending Corollary 24.56 (Chapter 24: `L^r|K^r` as a tower of degree-`p` extensions).

### Theorem 14.51

- `charZero_residueField_of_isSemireal`, `isTameField_of_finiteDimensional_isTameField`, `theorem14_51` (`ValuationTheory/Tame/Theorem14_51.lean`)

### Corollary 14.52

- `perfectField_of_finiteDimensional`, `corollary14_52_of_perfectField`, `corollary14_52_of_isKaplanskyField` (`ValuationTheory/Tame/Theorem14_51.lean`)

### Corollary 14.53

- `corollary14_53`, `corollary14_53_not_perfectField` (`ValuationTheory/Tame/Theorem14_51.lean`)

### Example 14.54

- `example14_54CoeffField`, `instCharPExample14_54CoeffField`, `example14_54Var`, `linearIndependent_example14_54Var`, `not_finiteDimensional_pthPowers_example14_54CoeffField`, `isSphericallyComplete_laurentSeries`, `isMaximalField_laurentSeries` (`ValuationTheory/Tame/Example14_54Base.lean`)
- `instCharPLaurentSeries`, `example14_54BaseSub`, `mem_example14_54BaseSub_iff`, `isPurelyInseparable_laurentSeries_over_baseSub`, `isDenseIn_baseSub_laurentSeries`, `isImmediate_laurentSeries_over_baseSub`, `example14_54BaseSub_ne_top` (`ValuationTheory/Tame/Example14_54Subfield.lean`)
- `example14_54PIndep`, `exists_example14_54PBasis`, `example14_54PBasis`, `example14_54PBasis_nonempty`, `example14_54Elem`, `example14_54FieldK`, `isPurelyInseparable_example14_54`, `finrank_example14_54`, `isDenseIn_example14_54`, `isImmediate_example14_54`, `isDiscrete_example14_54`, `completeSpace_laurentSeries_example14_54`, `isMaximalField_laurentSeries_example14_54` (`ValuationTheory/Tame/Example14_54Field.lean`)

Complete for the book's example (p. 389). The coefficient field `k = 𝔽_p(t_i | i ∈ ℕ)` has characteristic `p` and infinite degree of inseparability `[k : k^p]`; for any field `k`, `k((t))` is spherically complete and hence maximally valued. A Laurent series lies in `k^p((t)).k` iff its coefficients generate a finite extension of `k^p`, and `k((t)) / k^p((t)).k` is purely inseparable, dense, and immediate, and nontrivial for this `k`. Choosing a `p`-independent generating set `X` of `k((t))` over `k^p((t)).k` via Zorn's lemma and exchange, and setting `K = k^p((t)).k(X \ {x})`, the extension `k((t)) / K` is purely inseparable of degree `p` and immediate, `K` is discretely valued, and `K` is dense in the complete maximally valued field `k((t))`. The paragraph after the ♦ is out of scope.

### Equations

#### (14.1)

- `IsKExtremal` (`ValuationTheory/Tame/Extremal.lean`)

#### (14.2)

- `IsOExtremal` (`ValuationTheory/Tame/Extremal.lean`)

#### (14.3)

- `pPolynomial` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

#### (14.4)

- `artinSchreier_generator_eq_mul_add` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

#### (14.5)

- `IsDependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

#### (14.11)

- `distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

#### (14.12)

- `deformPoly` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

#### (14.13)

- `deformASPoly` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

#### (14.17)

- `distance_pow_iff` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

#### (14.19)

- `artinSchreier_pow_prime_pow` (`ValuationTheory/Tame/ArtinSchreierPurelyInseparable.lean`)

#### (14.20)

- `natDegree_map_completion`, `minpoly_completion_eq_of_aeval_eq_zero`, `finrank_adjoin_completion_of_aeval_eq_zero`, `minpoly_completion_eq_map`, `finrank_adjoin_completion`, `finrank_adjoin_completion_eq_finrank` (`ValuationTheory/Tame/CompletionExtension.lean`)

#### (14.21)

- `ramificationIdx_completion_eq_of_isImmediate`, `inertiaDeg_completion_eq_of_isImmediate` (`ValuationTheory/Tame/CompletionExtension.lean`)

## Chapter 15 (printed cross-reference)

### Theorem 15.38

- `isDefectless_iff_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless`, `isDefectless_of_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless` (`ValuationTheory/Tame/Section14_8.lean`)

This is the printed number cited in the Lean sources for the §14.8 characterization.

## Chapter 24. Appendix

### Lemma 24.12

- `sup_inf_eq_right_of_linearDisjoint` (`ValuationTheory/Defect/ShiftingDefectBasic.lean`)

### Lemma 24.14

- `finrank_sup_eq_finrank_inf_of_isGalois` (`ValuationTheory/Ramification/AbsoluteIntersectionHelpers.lean`)

Partial: Cited as "cf." in the source docstring.

### Lemma 24.32

- `isValuationPBasis_henselization`, `span_pthPowers_of_isSeparable` (`ValuationTheory/Tame/Corollary14_11Insep.lean`)
- `finiteDimensional_pthPowers_iff_of_finiteDimensional`, `finrank_pthPowers_eq_of_finiteDimensional` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Lemma 24.37

- `exists_finiteDimensional_le_and_le_sup`, `exists_finiteDimensional_le_sup_henselization`, `exists_finiteDimensional_normal_le_and_le_sup`, `exists_finiteDimensional_normal_le_and_le_sup_henselization`, `exists_finiteDimensional_normal_le_sup_henselization` (`ValuationTheory/Defect/HenselizationFinite.lean`)

Partial: The finite-approximation fragment used in Lemma 11.11.

### Corollary 24.42

- `finrank_pthPowers_le_of_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

Index entries: 242.
