# Kuhlmann index

Numbered results from Franz-Viktor Kuhlmann, *Valuation Theory*
(July 14, 2011 chapter files) that are formalized in this repository.
Entries come from Lean declaration docstrings, checked against
[`ROADMAP.md`](../ROADMAP.md). Partial coverage is marked.
Declaration names are the Lean names in the listed files.

The book’s numbering is not final; each entry keeps the number used
in the Lean sources.

## Chapter 4

### Corollary 4.11

`instNonemptyLyingOver`, `instNonemptyExtensions` (`ValuationTheory/ExtensionDictionary.lean`); `subsingleton_lyingOver_of_algHom` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Theorem 4.14

`isIntegral_of_forall_mem` (`ValuationTheory/Conjugacy.lean`)

## Chapter 5

### Lemma 5.6

`exists_valuation_algebraMap_eq_of_unique_val_root` (`ValuationTheory/Henselian/Approximation.lean`)

### Lemma 5.6(d)

`exists_valuation_algebraMap_eq_of_unique_val_root` (`ValuationTheory/Henselian/Approximation.lean`)

## Chapter 6. Valued field extensions

### Lemma 6.1

`isImmediate_iff_forall_exists_valuation_sub_lt` (`ValuationTheory/Tame/CoarseningImmediate.lean`)

### Lemma 6.8

`isImmediate_sup_of_finite_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/ImmediateCompositum.lean`); `finrank_sup_eq_and_isDefectlessIn_of_isImmediate` (`ValuationTheory/Tame/ImmediateCompositumDefectless.lean`); `isImmediate_sup_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/ImmediateCompositumInfinite.lean`); `lifted_valuationBasis_independent`, `linearIndependent_lifted_valuationBasis` (`ValuationTheory/Tame/Lemma14_26.lean`); `isImmediate_compositum_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/Lemma14_26Immediacy.lean`); `isSeparableExtension_of_isInseparablyDefectless_of_isImmediate`, `isInseparablyDefectless_iff_exists_maximal_immediate_separable`, `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Lemma 6.12

`linearIndependent_of_val_distinct_coset`, `exists_max_val_mul`, `valuation_independence` (`ValuationTheory.lean`)

### Lemma 6.13

`isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one`, `finite_residueField_extension`, `inertiaDeg_pos`, `finite_valueGroup_quotient`, `isMulTorsion_valueGroupQuotient`, `ramificationIdx_ne_zero`, `ramificationIdx_mul_inertiaDeg_le_finrank` (`ValuationTheory.lean`); `ValuativeRel.IsRankLeOne.of_finiteDimensional` (`ValuationTheory/RankOne.lean`)

### Corollary 6.15

`mapValueGroupWithZero_surjective_of_divisible_of_finite`, `mapValueGroupWithZero_surjective_of_divisible_of_algebraic` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 6.16

`inertiaDeg_mul_inertiaDeg`, `ramificationIdx_mul_ramificationIdx` (`ValuationTheory.lean`); `extensionRamificationIdx_extensionsEquivSigma_symm`, `extensionInertiaDeg_extensionsEquivSigma_symm` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 6.17

`isDefectlessIn_of_isValuationBasis` (`ValuationTheory/Tame/FiniteInseparability.lean`); `IsValuationBasis`, `exists_isValuationBasis_of_mul_eq_finrank`, `exists_isValuationBasis_of_isDefectlessIn` (`ValuationTheory/Tame/ValuationBasis.lean`)

### Lemma 6.30

`algebraicIndependent_sum_elim` (`ValuationTheory/Tame/StandardValuationTranscendence.lean`)

Partial: Finite standard valuation-transcendence bases only.

### Lemma 6.35

`exists_val_eq_mul_zpow_of_mem_adjoin`, `eq_of_val_mul_zpow_eq`, `val_mem_sup_closure_of_mem_adjoin`, `mem_sup_closure_iff_exists_mem_adjoin`, `residueOfValOne_mem_adjoin_of_mem_adjoin`, `residue_mem_adjoin_of_mem_adjoin`, `mem_adjoin_residue_iff_exists_mem_adjoin` (`ValuationTheory/Tame/StandardValuationGroup.lean`); `exists_max_val_aeval`, `valuation_aeval_eq_sup'` (`ValuationTheory/Tame/StandardValuationTranscendence.lean`)

Partial: Finite standard valuation-transcendence bases only.

### Lemma 6.44

`exists_pow_eq_of_isAlgClosed`, `isAlgClosed_residueField` (`ValuationTheory/Ramification/Absolute.lean`)

### Lemma 6.49

`isMaximal_idealOfLyingOver` (`ValuationTheory/Conjugacy.lean`)

### Lemma 6.50

`exists_isIntegral_mul_eq`, `eq_of_mem_lyingOver`, `idealOfLyingOver_injective` (`ValuationTheory/Conjugacy.lean`); `isLocalization_atPrime_idealOfLyingOver` (`ValuationTheory/Ostrowski/IdealBridge.lean`)

### Lemma 6.51

`exists_smul_eq_of_mem_lyingOver`, `isPretransitive_lyingOver` (`ValuationTheory/Conjugacy.lean`)

Partial: Used in the compactness argument for Theorems 6.52–6.53; not packaged as a separate named lemma.

### Theorem 6.52

`exists_smul_eq_of_mem_lyingOver`, `isPretransitive_lyingOver`, `isPretransitive_extensions`, `exists_comap_eq_of_mem_extensions` (`ValuationTheory/Conjugacy.lean`); `subsingleton_lyingOver_iff_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_comap_eq`, `subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_mem_comap_eq` (`ValuationTheory/Henselian/Decomposition.lean`)

### Theorem 6.53

`exists_smul_eq_of_mem_lyingOver`, `exists_comap_eq_of_mem_extensions` (`ValuationTheory/Conjugacy.lean`)

### Corollary 6.54

`exists_comap_eq_of_mem_extensions`, `isPretransitive_extensions` (`ValuationTheory/Conjugacy.lean`)

### Corollary 6.55

`extensionRamificationIdx_eq_of_normal`, `extensionInertiaDeg_eq_of_normal` (`ValuationTheory/Ostrowski/Invariants.lean`)

### Corollary 6.56

`instFiniteLyingOver`, `instFiniteExtensions` (`ValuationTheory/Ostrowski/Finite.lean`); `natCard_extensions_le_finrank`, `natCard_lyingOver_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Corollary 6.57

`instSubsingletonLyingOver`, `instSubsingletonExtensions` (`ValuationTheory/Conjugacy.lean`); `subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 6.58

`lyingOverEquivPrimesOver` (`ValuationTheory/Ostrowski/IdealBridge.lean`)

### Corollary 6.59

`eq_of_le_of_mem_lyingOver` (`ValuationTheory/Conjugacy.lean`)

### Lemma 6.60

`exists_residue_eq_of_lyingOver` (`ValuationTheory/Henselian/Approximation.lean`)

### Lemma 6.61

`instNormalResidueField`, `exists_algEquiv_residue_eq_of_aeval_minpoly`, `exists_algEquiv_residue_eq` (`ValuationTheory/Ramification/ResidueNormal.lean`)

### Lemma 6.65

`IsSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

## Chapter 7. Ramification theory

### Equation (7.1)

`mem_decompositionSubgroup_iff_vle`, `mem_decompositionSubgroup_iff` (`ValuationTheory/ExtensionDictionary.lean`); `subsingleton_lyingOver_iff_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top`, `subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_comap_eq`, `subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_exists_decompositionSubgroup_eq_top`, `subsingleton_extensions_iff_forall_mem_comap_eq` (`ValuationTheory/Henselian/Decomposition.lean`)

### Theorem 7.2

`isClosed_decompositionSubgroup` (`ValuationTheory/Henselian/DecompositionField.lean`); `isClosed_inertiaGroup` (`ValuationTheory/Ramification/Inertia.lean`); `isClosed_ramificationGroup` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Theorem 7.2(a)

`isClosed_decompositionSubgroup` (`ValuationTheory/Henselian/DecompositionField.lean`)

### Theorem 7.2(b)

`instNormalInertiaSubgroup`, `mem_inertiaGroup_iff`, `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`, `isClosed_inertiaGroup` (`ValuationTheory/Ramification/Inertia.lean`)

### Theorem 7.2(c)

`ker_inertiaPairingHom` (`ValuationTheory/Ramification/InertiaPairing.lean`); `ramificationGroup`, `conj_mem_ramificationGroup_of_mem_decompositionSubgroup`, `instNormalRamificationGroupSubgroupOfDecomposition`, `instNormalRamificationGroupSubgroupOfInertia`, `mem_ramificationGroup_iff`, `isClosed_ramificationGroup`, `ker_ramificationPairingHom` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Equation (7.2)

`residueAutHom`, `ker_residueAutHom`, `map_ker_residueAutHom` (`ValuationTheory/Ramification/Inertia.lean`); `residueAutHom_surjective` (`ValuationTheory/Ramification/ResidueSurjective.lean`)

### Equation (7.3)

`inertiaGroup`, `mem_inertiaSubgroup_iff`, `mem_inertiaGroup_iff`, `mem_inertiaGroup_iff_valuation_lt`, `mem_inertiaGroup_iff_vlt`, `ker_residueAutHom`, `map_ker_residueAutHom` (`ValuationTheory/Ramification/Inertia.lean`)

### Corollary 7.4

`mem_decompositionSubgroup_smul_iff`, `decompositionSubgroup_smul`, `decompositionField_smul` (`ValuationTheory/Henselian/DecompositionField.lean`); `inertiaField_smul`, `ramificationField_smul` (`ValuationTheory/Ramification/FixedFields.lean`); `mem_inertiaGroup_smul_iff`, `inertiaGroup_smul` (`ValuationTheory/Ramification/Inertia.lean`); `mem_ramificationGroup_smul_iff`, `ramificationGroup_smul` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Equation (7.4)

`ramificationPairingHom` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Lemma 7.6

`decompositionField_le_inertiaField`, `inertiaField_le_ramificationField`, `decompositionField_le_ramificationField`, `isGalois_inertiaField_over_decompositionField`, `isGalois_ramificationField_over_decompositionField`, `isGalois_ramificationField_over_inertiaField` (`ValuationTheory/Ramification/FixedFields.lean`); `instNormalInertiaSubgroup`, `inertiaGroup_le_decompositionSubgroup`, `conj_mem_inertiaGroup_of_mem_decompositionSubgroup` (`ValuationTheory/Ramification/Inertia.lean`); `ramificationGroup_le_inertiaGroup`, `ramificationGroup_le_decompositionSubgroup`, `conj_mem_ramificationGroup_of_mem_decompositionSubgroup`, `instNormalRamificationGroupSubgroupOfDecomposition`, `instNormalRamificationGroupSubgroupOfInertia` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Equation (7.6)

`ramificationPairingHom` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Lemma 7.7

`mem_decompositionSubgroup_intermediateField_iff`, `map_decompositionSubgroup_intermediateField`, `mem_inertiaGroup_intermediateField_iff`, `map_inertiaGroup_intermediateField`, `mem_ramificationGroup_intermediateField_iff`, `map_ramificationGroup_intermediateField`, `decompositionField_intermediateField_restrictScalars`, `inertiaField_intermediateField_restrictScalars`, `ramificationField_intermediateField_restrictScalars` (`ValuationTheory/Ramification/Functorial.lean`)

### Corollary 7.8

`map_restrictNormalHom_inertiaGroup_le`, `map_restrictNormalHom_ramificationGroup_le`, `lift_inertiaField_le_inf`, `lift_ramificationField_le_inf` (`ValuationTheory/Ramification/Functorial.lean`)

### Equation (7.8)

`ramificationGroup`, `mem_ramificationGroup_iff`, `mem_ramificationGroup_iff_forall_mem`, `mem_ramificationGroup_iff_valuation_lt`, `mem_ramificationGroup_iff_vlt`, `mem_ramificationGroup_iff_forall_mem_vlt` (`ValuationTheory/Ramification/RamificationGroup.lean`)

### Lemma 7.9

`subsingleton_lyingOver_decompositionField`, `comap_smul_decompositionField_eq_iff`, `comap_smul_decompositionField_ne_of_notMem`, `subsingleton_lyingOver_iff_decompositionField_le` (`ValuationTheory/Henselian/DecompositionField.lean`); `natCard_lyingOver_eq_finrank_decompositionField`, `algHom_eq_of_comap_eq_smul` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Lemma 7.9(a)

`subsingleton_lyingOver_decompositionField`, `subsingleton_extensions_decompositionField` (`ValuationTheory/Henselian/DecompositionField.lean`)

### Lemma 7.9(b)

`comap_smul_decompositionField_eq_iff` (`ValuationTheory/Henselian/DecompositionField.lean`)

### Lemma 7.9(c)

`comap_smul_decompositionField_ne_of_notMem` (`ValuationTheory/Henselian/DecompositionField.lean`)

### Lemma 7.9(d)

`subsingleton_lyingOver_iff_decompositionField_le`, `subsingleton_lyingOver_iff_decompositionField_eq_bot`, `subsingleton_extensions_iff_decompositionField_le`, `subsingleton_extensions_iff_decompositionField_eq_bot` (`ValuationTheory/Henselian/DecompositionField.lean`)

### Lemma 7.9(e)

`natCard_lyingOver_eq_finrank_decompositionField`, `natCard_extensions_eq_finrank_decompositionField` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Lemma 7.9(f)

`algHom_eq_of_comap_eq_smul` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Theorem 7.9

`henselization_isHenselian` (`ValuationTheory/Henselian/Henselization.lean`)

### Equation (7.9)

`galoisValuationChar` (`ValuationTheory/Tame/ValuationIndependence.lean`)

### Lemma 7.10

`map_restrictNormalHom_decompositionSubgroup`, `decompositionField_inf_eq_lift` (`ValuationTheory/Henselian/DecompositionFieldProps.lean`)

### Equation (7.10)

`decompositionField` (`ValuationTheory/Henselian/DecompositionField.lean`); `inertiaField`, `ramificationField` (`ValuationTheory/Ramification/FixedFields.lean`)

### Equation (7.11)

`inertiaPairingHom` (`ValuationTheory/Ramification/InertiaPairing.lean`)

### Lemma 7.12

`isImmediate_decompositionField` (`ValuationTheory/Henselian/Immediate.lean`); `isImmediate_decompositionField_of_finiteDimensional` (`ValuationTheory/Henselian/ImmediateFinite.lean`)

### Theorem 7.13

`finrank_eq_inertiaDeg_of_le_inertiaField`, `ramificationIdx_eq_one_of_le_inertiaField` (`ValuationTheory/Ramification/InertiaDegree.lean`); `inertiaFieldGalEquiv`, `isPurelyInseparable_residueField_inertiaField`, `finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField`, `ramificationIdx_eq_one_of_finite_normal_le_inertiaField`, `isGalois_residueField_of_finite_normal_le_inertiaField`, `mapValueGroupWithZero_inertiaField_surjective`, `isSeparable_residueField_inertiaField`, `fieldRange_residueField_inertiaField_eq_separableClosure` (`ValuationTheory/Ramification/InertiaField.lean`); `residueAutHom_surjective`, `decompositionQuotientInertiaEquiv` (`ValuationTheory/Ramification/ResidueSurjective.lean`)

### Equation (7.13)

`ramificationPairingVHom` (`ValuationTheory/Ramification/RamificationPairing.lean`)

### Lemma 7.14

`map_restrictNormalHom_inertiaGroup`, `inertiaField_inf_eq_lift` (`ValuationTheory/Ramification/ResidueSurjective.lean`)

### Equation (7.14)

`ramificationCharHomPPrime`, `ramificationCharHomPPrime_injective` (`ValuationTheory/Ramification/RamificationPairing.lean`); `ramificationPairingVHom_surjective` (`ValuationTheory/Ramification/TameQuotient.lean`)

### Lemma 7.15

`isPGroup_valueGroupQuotient_of_isProPGroup`, `isPGroup_valueGroupQuotient_of_isPurelyInseparable`, `isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar` (`ValuationTheory/Ramification/ValueGroupPGroup.lean`)

### Equation (7.15)

`ramificationPairingLeftHom` (`ValuationTheory/Ramification/Characters.lean`)

### Theorem 7.16

`isPGroup_valueGroupQuotient_ramificationField`, `isPurelyInseparable_residueField_ramificationField`, `exists_finrank_ramificationField_eq_pow` (`ValuationTheory/Ramification/RamificationFieldP.lean`); `isProPGroup_gal_separableClosure_over_ramificationField`, `isProPGroup_ramificationGroup`, `isPGroup_ramificationGroup`, `ramificationGroup_eq_bot_of_charZero`, `ramificationField_eq_top_of_charZero` (`ValuationTheory/Ramification/RamificationGroupP.lean`)

### Corollary 7.17

`exists_tower_artinSchreier_or_purelyInseparable` (`ValuationTheory/Ramification/RamificationTowerArtinSchreier.lean`); `exists_normal_subgroup_index_eq_prime` (`ValuationTheory/Ramification/RamificationTowerPGroup.lean`); `exists_tower_normal_finrank_eq_residueExpChar` (`ValuationTheory/Ramification/RamificationTowerStep.lean`)

### Lemma 7.18

`isMulCommutative_inertiaQuotientRamification`, `isMulCommutative_gal_ramificationField_over_inertiaField` (`ValuationTheory/Ramification/RamificationPairing.lean`); `isProPPrimeGroup_gal_ramificationField_over_inertiaField`, `coprime_card_gal_ramificationField_over_inertiaField`, `sylow_eq_ramificationGroup_of_finite`, `le_ramificationGroup_of_isProPGroup` (`ValuationTheory/Ramification/RamificationSylow.lean`)

### Theorem 7.19

`tame_abelian_galois_properties` (`ValuationTheory/Ramification/TameAbelian.lean`); `tame_abelian_mem_fixingSubgroup_iff` (`ValuationTheory/Ramification/TameCore.lean`); `tame_finite_galois_core` (`ValuationTheory/Ramification/TameFinite.lean`); `residueField_ramificationField_surjective`, `residueFieldInertiaEquivRamification`, `isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField`, `valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure`, `ramificationPairingVHom_surjective`, `ramificationPairingVEquiv`, `inertiaQuotientRamificationEquivHom`, `gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient`, `finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension`, `mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one` (`ValuationTheory/Ramification/TameQuotient.lean`)

### Lemma 7.20

`map_restrictNormalHom_ramificationGroup`, `ramificationField_inf_eq_lift` (`ValuationTheory/Ramification/RamificationRestrict.lean`)

### Corollary 7.21

`isProPPrimeGroup_gal_inertiaField_over_decompositionField`, `isProPPrimeGroup_gal_ramificationField_over_decompositionField` (`ValuationTheory/Ramification/RamificationProPPrime.lean`)

### Corollary 7.22

`finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top`, `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`, `isDefectlessIn_of_le_ramificationField`, `natCard_extensions_eq_one_of_decompositionField_le` (`ValuationTheory/Ramification/RamificationSynopsis.lean`)

### Equation (7.22)

`sum_finrank_compositum_eq_of_isSeparable_right` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

Partial: Separable `K'/K` (`q_i = 1`).

### Equation (7.23)

`sum_finrank_compositum_of_isSeparable` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)

### Lemma 7.24

`ramificationPairingLeftHom_injective` (`ValuationTheory/Ramification/Characters.lean`)

### Equation (7.24)

`sum_localDegree_eq_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Corollary 7.25

`ramificationPairing_faithful_right`, `ramificationPairing_faithful_left` (`ValuationTheory/Ramification/Characters.lean`)

### Equation (7.25)

`one_le_defect` (`ValuationTheory/Defect/Basic.lean`); `extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree` (`ValuationTheory/Ostrowski/Sum.lean`)

### Lemma 7.26

`restrictToNormalSubfield`, `map_restrictToNormalSubfield_decompositionSubgroup_le`, `map_restrictToNormalSubfield_inertiaGroup_le`, `map_restrictToNormalSubfield_ramificationGroup_le`, `lift_decompositionField_le_restrictScalars_inf`, `lift_inertiaField_le_restrictScalars_inf`, `lift_ramificationField_le_restrictScalars_inf` (`ValuationTheory/Ramification/RestrictNormal.lean`)

### Equation (7.26)

`IsDefectlessIn` (`ValuationTheory/Defect/Defectless.lean`); `sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Theorem 7.27

`isGalois_absoluteInertiaField`, `isGalois_absoluteRamificationField`, `mapValueGroupWithZero_absoluteInertiaField_surjective`, `isSepClosed_residueField_absoluteInertiaField`, `absoluteInertiaFieldGalEquiv`, `valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure`, `residueFieldAbsoluteInertiaEquivRamification`, `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`, `isProPGroup_gal_separableClosure_over_absoluteRamificationField` (`ValuationTheory/Ramification/Absolute.lean`)

### Theorem 7.27(a)

`isGalois_absoluteInertiaField`, `isGalois_absoluteRamificationField` (`ValuationTheory/Ramification/Absolute.lean`)

### Theorem 7.27(b)

`mapValueGroupWithZero_absoluteInertiaField_surjective`, `fieldRange_residueField_absoluteInertiaField_eq_separableClosure`, `isSepClosed_residueField_absoluteInertiaField`, `absoluteInertiaFieldGalEquiv` (`ValuationTheory/Ramification/Absolute.lean`)

### Theorem 7.27(c)

`valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure`, `isPPrimeDivisible_valueGroup_absoluteRamificationField`, `residueField_absoluteRamificationField_surjective`, `residueFieldAbsoluteInertiaEquivRamification`, `isMulCommutative_gal_absoluteRamificationField_over_absoluteInertiaField`, `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField` (`ValuationTheory/Ramification/Absolute.lean`)

### Theorem 7.27(d)

`isProPGroup_gal_separableClosure_over_absoluteRamificationField` (`ValuationTheory/Ramification/Absolute.lean`)

### Equation (7.27)

`ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Lemma 7.28

`inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField`, `ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField` (`ValuationTheory/Ramification/AbsoluteProps.lean`)

### Equation (7.28)

`isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton` (`ValuationTheory/Defect/Defectless.lean`); `sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton` (`ValuationTheory/Ostrowski/Sum.lean`)

### Lemma 7.29

`isSeparable_of_le_absoluteRamificationField`, `isDefectlessIn_of_le_absoluteRamificationField`, `finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField`, `coprime_ramificationIdx_of_le_absoluteRamificationField` (`ValuationTheory/Ramification/AbsoluteProps.lean`); `ramificationIdxCoprime_of_le_absoluteRamificationField` (`ValuationTheory/Tame/Maximal.lean`)

### Lemma 7.30

`absoluteInertiaField_eq_adjoin_of_isImmediate`, `absoluteRamificationField_eq_adjoin_of_isImmediate` (`ValuationTheory/Ramification/AbsoluteImmediate.lean`)

### Lemma 7.31

`isPGroup_valueGroupQuotient_of_inf_absoluteRamificationField_le` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationDegree.lean`); `absoluteInertiaField_inf_eq_lift`, `absoluteRamificationField_inf_eq_lift` (`ValuationTheory/Ramification/AbsoluteProps.lean`)

### Lemma 7.32

`mapValueGroupWithZero_inf_absoluteInertiaField_surjective`, `isSeparable_residueField_inf_absoluteInertiaField` (`ValuationTheory/Ramification/AbsoluteIntersectionInertiaBasic.lean`); `isPurelyInseparable_residueField_over_inf_absoluteInertiaField` (`ValuationTheory/Ramification/AbsoluteIntersectionInertia.lean`); `residueField_inf_absoluteRamificationField_surjective`, `residueFieldInfAbsoluteInertiaEquivRamification` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationResidue.lean`); `valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure` (`ValuationTheory/Ramification/AbsoluteIntersectionRamification.lean`)

### Lemma 7.32(a)

`isPurelyInseparable_residueField_over_inf_absoluteInertiaField_of_finiteDimensional`, `isPurelyInseparable_residueField_over_inf_absoluteInertiaField`, `fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure`, `finrank_inf_absoluteInertiaField_eq_finSepDegree` (`ValuationTheory/Ramification/AbsoluteIntersectionInertia.lean`); `mapValueGroupWithZero_inf_absoluteInertiaField_surjective`, `isSeparable_residueField_inf_absoluteInertiaField`, `finSepDegree_residueField_eq_finrank_of_le_sup_inertia` (`ValuationTheory/Ramification/AbsoluteIntersectionInertiaBasic.lean`)

### Lemma 7.32(b)

`valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure`, `finrank_inf_absoluteRamificationField_over_inertia_eq` (`ValuationTheory/Ramification/AbsoluteIntersectionRamification.lean`); `finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationDegree.lean`); `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationPGroup.lean`); `residueField_inf_absoluteRamificationField_surjective`, `residueFieldInfAbsoluteInertiaEquivRamification` (`ValuationTheory/Ramification/AbsoluteIntersectionRamificationResidue.lean`)

### Lemma 7.33

`subsingleton_lyingOver_of_isAlgebraic`, `subsingleton_lyingOver_algebraicClosure_of_forall_finite_isGalois`, `HasUniqueExtensions.subsingleton_extensions`, `hasUniqueExtensions_iff_subsingleton_extensions_algebraicClosure`, `hasUniqueExtensions_iff_forall_finite_isGalois`, `HasUniqueExtensions.of_isSepClosed`, `HasUniqueExtensions.of_algebraic`, `isHenselian_iff_subsingleton_extensions_algebraicClosure`, `isHenselian_iff_forall_finite_isGalois`, `IsHenselian.subsingleton_extensions`, `IsHenselian.of_isSepClosed`, `IsHenselian.of_algebraic` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 7.34

`HasUniqueExtensions.comap_eq_of_ringHom`, `hasUniqueExtensions_iff_forall_comap_eq` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Lemma 7.35

`henselization_smul`, `henselizationEquivOfSmul`, `henselizationEquivOfSmul_comap`, `algHom_henselization_eq_of_comap_eq` (`ValuationTheory/Henselian/Henselization.lean`)

### Lemma 7.36

`henselization_le_of_isHenselian`, `existsUnique_algHom_of_isHenselian_intermediateField` (`ValuationTheory/Henselian/Henselization.lean`)

### Corollary 7.37

`isHenselian_iff_henselization_eq_bot` (`ValuationTheory/Henselian/Henselization.lean`); `isHenselization_self_iff_isHenselian` (`ValuationTheory/Henselian/IsHenselization.lean`)

### Corollary 7.38

`isHenselian_separableClosure` (`ValuationTheory/Henselian/UniversalProperty.lean`)

### Theorem 7.39

`IsHenselization`, `IsHenselization.existsUnique_algHom`, `IsHenselization.lift`, `IsHenselization.algHom_eq_lift`, `IsHenselization.equiv` (`ValuationTheory/Henselian/IsHenselization.lean`); `existsUnique_algHom_of_henselization` (`ValuationTheory/Henselian/UniversalProperty.lean`)

### Corollary 7.40

`decompositionField_intermediateField_eq_sup_henselization` (`ValuationTheory/Henselian/Henselization.lean`)

### Theorem 7.42

`henselization_isImmediate`, `Henselization.isImmediate`, `IsHenselization.isImmediate` (`ValuationTheory/Henselian/Immediate.lean`)

### Lemma 7.46

`sum_finrank_compositum_of_isSeparable`, `instFiniteDoubleCosetFixingSubgroup` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)

Partial: Parts (a) and (c) for separable extensions. Part (b) with general inseparable `K'/K` and part (d) are not formalized.

### Lemma 7.46(a)

`doubleCoset_mk_eq_iff_exists_fixing`, `doubleCoset_mk_eq_iff_exists_algEquiv` (`ValuationTheory/Ostrowski/DoubleCoset.lean`)

### Lemma 7.46(c)

`sum_finrank_compositum_eq_of_isSeparable_right` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

Partial: Separable `K'/K` (equation (7.22) with `q_i = 1`).

### Lemma 7.47

`comapExtension_eq_iff_doubleCoset_mk_eq`, `doubleCosetEquivExtensions`, `finrank_henselization_sup_eq` (`ValuationTheory/Ostrowski/LocalDegree.lean`)

### Corollary 7.48

`localDegree`, `sum_localDegree_eq_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Theorem 7.49

`isDefectlessIn_iff_finrank_le_finsum` (`ValuationTheory/Defect/Defectless.lean`); `sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`, `finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`, `natCard_extensions_le_finrank`, `natCard_lyingOver_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

### Corollary 7.50

`isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_normal` (`ValuationTheory/Defect/Defectless.lean`); `ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank` (`ValuationTheory/Ostrowski/Sum.lean`)

## Chapter 8

### Lemma 8.20

`chainCarrier` (`ValuationTheory/Tame/MaxUnion.lean`)

Partial: Union-of-chains construction used for Theorem 8.22; not a separately packaged statement of Lemma 8.20.

### Lemma 8.21

`gravettMap_injective`, `card_le_residue_pow_valueGroup` (`ValuationTheory/Tame/GravettBound.lean`)

### Theorem 8.22

`exists_maximal_immediate_extension` (`ValuationTheory/Tame/MaxMaximal.lean`); `exists_isMax_maxImm` (`ValuationTheory/Tame/MaxZorn.lean`); `isInseparablyDefectless_iff_exists_maximal_immediate_separable`, `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Theorem 8.28

`IsMaximalField.isSphericallyComplete` (`ValuationTheory/Tame/MaximalSphericallyComplete.lean`); `NestedBalls.isImmediate_adjoin_algLimit` (`ValuationTheory/Tame/NestedBallAlgLimit.lean`); `NestedBalls.isImmediate_ratFunc` (`ValuationTheory/Tame/NestedBallStable.lean`); `not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit` (`ValuationTheory/Tame/PseudoCauchy.lean`); `IsSphericallyComplete.isMaximalField` (`ValuationTheory/Tame/SphericalImpliesMaximal.lean`)

## Chapter 9. Hensel's Lemma

### Theorem 9.1

`IsHenselian` (`ValuationTheory/Henselian/Defs.lean`); `ValuationSubring.subsingleton_lyingOver_of_henselianLocalRing`, `ValuativeRel.HasUniqueExtensions.of_isHenselian`, `isHenselian_iff_subsingleton_extensions_algebraicClosure`, `isHenselian_iff_forall_finite_isGalois`, `IsHenselian.subsingleton_extensions`, `IsHenselian.of_isSepClosed`, `IsHenselian.of_algebraic` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Theorem 9.1(3)

`ValuationSubring.henselianLocalRing_of_subsingleton_lyingOver_algebraicClosure`, `ValuativeRel.IsHenselian.of_subsingleton_extensions_algebraicClosure`, `ValuativeRel.IsHenselian.of_hasUniqueExtensions`, `isHenselian_iff_hasUniqueExtensions` (`ValuationTheory/Henselian/UniqueExtension.lean`)

### Theorem 9.1(7)

`mem_adjoin_simple_of_valuation_sub_lt` (`ValuationTheory/Tame/KrasnerSplitting.lean`)

### Example 9.3

`exists_artinSchreier_root_of_residue_root` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 9.4

`mem_artinSchreierRange_of_valuation_lt_one`, `mem_artinSchreierRange_of_valuation_le_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Theorem 9.6

`IsHenselian.of_completeSpace_of_isDiscrete` (`ValuationTheory/Henselian/Complete.lean`)

### Equation (9.13)

`kummerTransformedPoly_aeval`, `pow_eq_of_isRoot_kummerTransformedPoly` (`ValuationTheory/Tame/KummerRoots.lean`)

### Equation (9.14)

`add_one_pow_eq_kummer`, `kummerTransformedPoly`, `kummerTransformedPoly_map`, `kummerTransformedPoly_aeval`, `exists_isRoot_kummerTransformedPoly_of_residue_root` (`ValuationTheory/Tame/KummerRoots.lean`)

### Equation (9.15)

`add_one_pow_eq_kummer`, `valuation_choose_mul_pow_div_lt_one`, `kummerCoeff`, `kummerG`, `kummerG_coeff_mem` (`ValuationTheory/Tame/KummerRoots.lean`)

### Lemma 9.35

`mem_bot_iff_forall_pow_eq_one` (`ValuationTheory/Tame/KummerRoots.lean`)

### Lemma 9.36

`exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast`, `exists_pow_eq_one_add` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37

`exists_one_add_eq_mul_pow_of_valuation_lt`, `exists_one_add_eq_mul_pow_of_isPow`, `exists_one_add_pow_add_mul_eq_pow`, `exists_one_add_sub_mul_eq_mul_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37(a)

`exists_one_add_eq_mul_pow_of_valuation_lt` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37(b)

`exists_one_add_eq_mul_pow_of_isPow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37(c)

`exists_one_add_pow_add_mul_eq_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

### Corollary 9.37(d)

`exists_one_add_sub_mul_eq_mul_pow` (`ValuationTheory/Tame/KummerOneUnitPowers.lean`)

## Chapter 11. Defect

### Lemma 11.1

`localDegree_eq_finrank_of_subsingleton`, `defect_eq_finrank_div_of_subsingleton`, `defect_eq_finrank_div_of_isHenselian`, `defect_mul_eq_finrank_of_subsingleton` (`ValuationTheory/Defect/Basic.lean`)

### Equation (11.1)

`defect`, `defect_eq_of_comap_eq`, `localDegree_eq_defect_mul` (`ValuationTheory/Defect/Basic.lean`)

### Lemma 11.2

`defect_extensionsEquivOfAlgEquiv` (`ValuationTheory/Defect/Basic.lean`)

### Equation (11.2)

`sum_defect_mul_eq_finrank`, `finsum_defect_mul_eq_finrank` (`ValuationTheory/Defect/Basic.lean`); `isDefectlessIn_iff_forall_defect_eq_one` (`ValuationTheory/Defect/Defectless.lean`)

### Lemma 11.3

`localDegree_eq_finrank_sup_of_normal`, `localDegree_eq_of_normal`, `defect_eq_of_normal`, `finrank_eq_defect_mul_of_normal` (`ValuationTheory/Defect/Basic.lean`)

### Lemma 11.4

`localDegree_pos_tower_iff`, `defect_tower` (`ValuationTheory/Defect/DefectTowerGeneral.lean`); `defect_tower_of_subsingleton`, `defect_tower_of_isHenselian` (`ValuationTheory/Defect/Tower.lean`)

### Equation (11.4)

`finrank_eq_defect_mul_of_normal` (`ValuationTheory/Defect/Basic.lean`)

### Lemma 11.6

`sum_extensionRamificationIdx_mul_extensionInertiaDeg_tower`, `finsum_extensionRamificationIdx_mul_extensionInertiaDeg_tower`, `isDefectlessIn_tower_iff`, `IsDefectlessIn.of_tower`, `IsDefectlessIn.tower_top`, `IsDefectlessIn.trans` (`ValuationTheory/Defect/Tower.lean`)

### Corollary 11.7

`finrank_eq_one_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Defect/Defectless.lean`)

### Corollary 11.8

`isDefectless_iff_forall_normal`, `isDefectless_iff_forall_normal_defect_eq_one` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 11.9

`isDefectless_iff_isDefectlessIn_and_forall_isDefectless`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal` (`ValuationTheory/Defect/DefectlessExtension.lean`)

### Lemma 11.9(a)

`isDefectless_iff_isDefectlessIn_and_forall_isDefectless` (`ValuationTheory/Defect/DefectlessExtension.lean`); `IsDefectless.of_finiteDimensional` (`ValuationTheory/Defect/Tower.lean`)

### Lemma 11.9(b)

`isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton`, `isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal` (`ValuationTheory/Defect/DefectlessExtension.lean`); `isDefectless_iff_of_isTame` (`ValuationTheory/Tame/DefectShift.lean`)

### Corollary 11.9

`IsInseparablyDefectless.of_isPurelyInseparable` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

### Lemma 11.10

`forall_isDefectlessIn_iff_defect_restrictExtension_eq_one_of_normal`, `isDefectless_iff_forall_defect_eq_one`, `isDefectless_iff_forall_defect_restrictExtension_eq_one` (`ValuationTheory/Defect/HenselizationDefectless.lean`)

### Lemma 11.11

`isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal`, `forall_isDefectlessIn_iff_henselization_sup_of_normal` (`ValuationTheory/Defect/HenselizationDefectless.lean`); `exists_finiteDimensional_normal_le_and_le_sup_henselization` (`ValuationTheory/Defect/HenselizationFinite.lean`)

### Theorem 11.12

`isDefectless_iff_isDefectless_henselization`, `isDefectless_henselization_iff`, `isDefectless_iff_of_isHenselization` (`ValuationTheory/Defect/HenselizationDefectless.lean`); `isInseparablyDefectless_iff_isInseparablyDefectless_henselization` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

Partial: Defectless form, plus the inseparably defectless variant. Separably defectless and inseparably defectless fields are not separate typeclasses in the Chapter 11 statement.

### Corollary 11.13

`isDefectlessIn_iff_defect_eq_one_of_normal`, `isDefectlessIn_iff_defect_eq_one_of_subsingleton`, `isDefectlessIn_iff_defect_eq_one_of_isHenselian` (`ValuationTheory/Defect/Defectless.lean`)

### Corollary 11.14

`defect_eq_one_tower_iff`, `defect_eq_one_of_le` (`ValuationTheory/Defect/DefectTowerGeneral.lean`)

### Theorem 11.16

`isTame_of_coprime_finrank` (`ValuationTheory/Tame/KummerRoots.lean`)

### Lemma 11.17

`defect` (`ValuationTheory/Defect/Basic.lean`); `exists_finrank_eq_pow_mul_of_isHenselian_of_normal`, `exists_finrank_eq_pow_mul_of_isHenselian` (`ValuationTheory/Defect/OstrowskiLemma.lean`); `exists_localDegree_eq_pow_mul_of_pos_localDegree`, `exists_localDegree_eq_pow_mul`, `exists_defect_eq_pow`, `exists_defect_eq_natCast`, `exists_defect_eq_pow_of_pos_localDegree`, `exists_defect_eq_natCast_of_pos_localDegree` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`); `defect_eq_one_of_charZero_residueField` (`ValuationTheory/Defect/ResidueCharZero.lean`)

### Corollary 11.18

`exists_finrank_eq_pow_mul_of_subsingleton`, `exists_finrank_eq_pow_mul_of_subsingleton_intermediate`, `exists_finrank_eq_pow_mul_natCard_of_normal_intermediate` (`ValuationTheory/Defect/OstrowskiInfinite.lean`); `exists_finrank_eq_pow_mul_natCard_of_normal` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`); `isTame_of_coprime_finrank` (`ValuationTheory/Tame/KummerRoots.lean`)

Partial: Finite normal case, and the identity on finite subextensions of an arbitrary-degree extension. Not packaged as one supernatural-number multiplication.

### Corollary 11.19

`exists_finrank_eq_pow_of_isImmediate_of_isHenselian_intermediate` (`ValuationTheory/Defect/OstrowskiInfinite.lean`); `exists_finrank_eq_pow_of_isImmediate_of_isHenselian` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)

Partial: Immediate algebraic extensions of henselian fields. The approximation-type sentence is not formalized.

### Corollary 11.20

`isDefectlessIn_of_prime_finrank_of_not_isImmediate_of_isHenselian`, `isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal` (`ValuationTheory/Defect/OstrowskiLemmaGeneral.lean`)

### Lemma 11.21

`finrank_div_eq_decompositionField`, `finrank_div_eq_inertiaField`, `finrank_div_eq_ramificationField`, `defect_eq_defect_decompositionField`, `defect_eq_defect_inertiaField`, `defect_eq_defect_ramificationField` (`ValuationTheory/Defect/RamificationDefect.lean`)

### Lemma 11.22

`isDefectlessIn_of_decompositionField_le_of_le_ramificationField`, `finrank_eq_mul_of_decompositionField_le_of_le_ramificationField`, `defect_eq_one_of_le_ramificationField` (`ValuationTheory/Defect/RamificationDefectless.lean`)

Partial: Type form above the decomposition field, and the defect form for `K_0 = K`. The general `K ⊆ K_0 ⊆ K_1 ⊆ (Ω|K)^r` defect form is not stated.

### Theorem 11.23

`IsDefectless.of_charZero_residueField`, `isDefectlessIn_of_charZero_residueField`, `ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian`, `ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_charZero_of_normal` (`ValuationTheory/Defect/ResidueCharZero.lean`); `isTame_of_charZero_residueField` (`ValuationTheory/Tame/Defs.lean`)

### Corollary 11.24

`isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian`, `isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible`, `isAlgClosed_henselization_of_charZero_residueField_of_divisible` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 11.25

`inertiaGroup_eq_bot_of_charZero_of_isHenselian_of_surjective`, `galEquivResidueGal_of_charZero_of_isHenselian`, `absoluteGalEquivResidueGal_of_charZero_of_divisible_of_isHenselian` (`ValuationTheory/Defect/ResidueCharZeroClosed.lean`)

### Lemma 11.26

`isSphericallyComplete_of_valuationIndependent_span` (`ValuationTheory/Tame/ValuationIndependentFamily.lean`)

### Theorem 11.27

`IsSphericallyComplete.of_finiteDimensional` (`ValuationTheory/Tame/FiniteExtensionMaximal.lean`); `IsSphericallyComplete.isDefectless` (`ValuationTheory/Tame/MaximalDefectless.lean`)

### Corollary 11.28

`isDefectless_laurentSeries` (`ValuationTheory/Tame/Corollary14_11.lean`)

### Corollary 11.29

`IsMaximalField.isDefectless` (`ValuationTheory/Tame/MaximalDefectless.lean`); `isInseparablyDefectless_iff_exists_maximal_immediate_separable`, `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Lemma 11.30

`IsAlgebraicallyMaximal` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`)

### Example 11.47

`one_lt_valuation_sub_of_artinSchreier_inv_X` (`ValuationTheory/Tame/Corollary14_12.lean`)

### Lemma 11.78

`finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq`, `isDefectlessIn_sup_iff`, `defect_sup_eq` (`ValuationTheory/Defect/ShiftingDefect.lean`); `finrank_ramificationIdx_inertiaDeg_eq_reduced` (`ValuationTheory/Defect/ShiftingDefectReduced.lean`); `isDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Defect/ShiftingDefectless.lean`); `finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq_of_isTame`, `isDefectlessIn_sup_iff_of_isTame`, `defect_sup_eq_of_isTame`, `isDefectless_iff_of_isTame` (`ValuationTheory/Tame/DefectShift.lean`)

Partial: Henselian base and `Ω = K̃`.

### Theorem 11.79

`isDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Defect/ShiftingDefectless.lean`); `isDefectless_iff_of_isTame` (`ValuationTheory/Tame/DefectShift.lean`); `isInseparablyDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

Partial: Henselian base and `Ω = K̃`. Separably / inseparably defectless variants of the Chapter 11 statement are not defined as such; an inseparably defectless form is in `InseparablyDefectlessTransfer.lean`.

## Chapter 12

### Corollary 12.3

`IsAdditivePolynomial.rootAddSubgroup` (`ValuationTheory/Tame/AdditivePolynomial.lean`)

## Chapter 13. The tame and the wild valuation theory

### Exercise 13.1

`not_dvd_finrank_of_isTame`, `isPurelyWild_of_finrank_eq_pow`, `isPurelyWild_of_finrank_eq_ringExpChar_pow`, `exercise13_1` (`ValuationTheory/Tame/Section13_11.lean`)

### Theorem 13.2

`ramificationIdxCoprime_of_le_absoluteRamificationField`, `residueFieldSeparable_of_le_absoluteRamificationField`, `isDefectlessIn_of_le_absoluteRamificationField_over_bot`, `isTame_absoluteRamificationField`, `le_absoluteRamificationField_of_satisfiesTameExtensionConditions`, `le_absoluteRamificationField_of_isTame`, `isTame_iff_le_absoluteRamificationField`, `IsTame.sup` (`ValuationTheory/Tame/Maximal.lean`)

### Theorem 13.3

`IsUnramified` (`ValuationTheory/Tame/Defs.lean`); `isUnramified_absoluteInertiaField`, `isTame_absoluteInertiaField`, `le_absoluteInertiaField_of_satisfiesTame_of_isUnramified`, `le_absoluteInertiaField_of_isTame_of_isUnramified`, `isTame_and_isUnramified_iff_le_absoluteInertiaField`, `IsUnramified.sup_of_isTame` (`ValuationTheory/Tame/Unramified.lean`)

### Lemma 13.4

`finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq_of_isTame`, `isDefectlessIn_sup_iff_of_isTame`, `defect_sup_eq_of_isTame`, `isDefectless_iff_of_isTame` (`ValuationTheory/Tame/DefectShift.lean`); `isInseparablyDefectless_iff_of_le_absoluteRamificationField` (`ValuationTheory/Tame/InseparablyDefectlessTransfer.lean`)

Partial: Henselian / `Ω = K̃` setting. The second sentence is read with the tame extension `F` in place of the finite `L`.

### Lemma 13.5

`inf_absoluteRamificationField_eq_bot_of_isPurelyWild`, `inf_absoluteRamificationField_eq_bot_of_linearDisjoint` (`ValuationTheory/Tame/PurelyWild.lean`); `isPurelyWild_of_inf_absoluteRamificationField_eq_bot`, `isPurelyWild_iff_inf_absoluteRamificationField_eq_bot`, `isPurelyWild_iff_linearDisjoint`, `linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic`, `isPurelyWild_iff_linearDisjoint'` (`ValuationTheory/Tame/PurelyWildConverse.lean`)

### Equation (13.5)

`valuation_eq_one_of_artinSchreier_eq_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.6

`IsClosedUnderPurelyWildArtinSchreier`, `IsClosedUnderPurelyWildArtinSchreier.exists_pow_eq`, `IsClosedUnderPurelyWildArtinSchreier.perfectField_residueField`, `IsClosedUnderPurelyWildArtinSchreier.exists_valuation_sub_lt_of_pow_mem`, `IsClosedUnderPurelyWildArtinSchreier.dense_in_perfectHull` (`ValuationTheory/Tame/ArtinSchreierPurelyWild.lean`)

### Equation (13.6)

`one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier`, `valuation_eq_one_of_artinSchreier_eq_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.7

`isValuationIndependent_iff` (`ValuationTheory/Tame/ValuationIndependence.lean`)

### Equation (13.7)

`one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Theorem 13.8

`galoisValuationChar_injective_iff`, `isValuationIndependent_iff_ramificationGroup_eq_bot`, `isTame_iff_ramificationGroup_eq_bot`, `isTame_iff_isValuationIndependent` (`ValuationTheory/Tame/ValuationIndependence.lean`)

### Equation (13.8)

`valuation_mixed_sub_one_sub_pow_sub_lt` (`ValuationTheory/Tame/KummerMixedValuation.lean`)

### Theorem 13.9

`diameter_le_valuation_sub_of_isHenselian`, `isHenselian_of_forall_isSeparable_kras_le`, `isHenselian_tfae` (`ValuationTheory/Tame/Diameter.lean`)

### Corollary 13.10

`Iic_diameter_le_distance` (`ValuationTheory/Tame/Diameter.lean`)

### Lemma 13.11

`valuation_sub_inv_finrank_mul_trace_le_diameter` (`ValuationTheory/Tame/Diameter.lean`)

### Corollary 13.12

`distance_le_Iic_diameter`, `Iic_diameter_eq_distance`, `isGLB_diameter_of_charZero` (`ValuationTheory/Tame/Diameter.lean`)

### Lemma 13.15

`isGalois_adjoin_artinSchreier`, `adjoin_eq_of_artinSchreier_sub_mem` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.16

`one_lt_valuation_of_irreducible_artinSchreierPoly`, `isPurelyWild_of_not_isTame_artinSchreier` (`ValuationTheory/Tame/ArtinSchreier.lean`); `isTame_and_isUnramified_of_valuation_eq_one` (`ValuationTheory/Tame/ArtinSchreierCases.lean`)

### Corollary 13.17

`adjoin_eq_of_valuation_sub_lt_one`, `adjoin_eq_of_valuation_sub_le_one` (`ValuationTheory/Tame/ArtinSchreier.lean`)

### Lemma 13.18

`one_le_of_mem_artinSchreierValueSet`, `artinSchreier_case1`, `artinSchreier_case2_1`, `artinSchreier_case2_2`, `artinSchreier_case2_iff`, `artinSchreier_case2` (`ValuationTheory/Tame/ArtinSchreierCases.lean`); `artinSchreier_case3` (`ValuationTheory/Tame/ArtinSchreierImmediate.lean`)

### Lemma 13.19

`adjoin_mul_eq_adjoin`, `adjoin_eq_of_kummer_mul_pow`, `adjoin_eq_of_kummer_mul_pow_of_isPrimitiveRoot`, `finrank_adjoin_eq_prime_of_kummer`, `normal_adjoin_kummer_iff` (`ValuationTheory/Tame/Kummer.lean`)

### Lemma 13.20

`kummer_case2`, `kummer_case2_2`, `kummer_case1`, `isPurelyWild_of_kummer_case1`, `kummer_case2_1`, `isPurelyWild_of_kummer_case2_1` (`ValuationTheory/Tame/KummerValuation.lean`)

### Lemma 13.21

`kummerOneUnit_case2`, `kummerOneUnit_max_dichotomy`, `kummerOneUnit_case1_1` (`ValuationTheory/Tame/KummerOneUnit.lean`); `kummerOneUnit_case1_2` (`ValuationTheory/Tame/KummerOneUnitImmediate.lean`)

### Lemma 13.22

`kummerMixedValueSet`, `kummerMixed_le_bound` (`ValuationTheory/Tame/KummerMixed.lean`); `kummerMixed_case1` (`ValuationTheory/Tame/KummerMixedCase1.lean`); `kummerMixed_case2_1`, `kummerMixed_case2_2`, `kummerMixed_case2_iff`, `kummerMixed_case2` (`ValuationTheory/Tame/KummerMixedCase2.lean`); `kummerMixed_case3` (`ValuationTheory/Tame/KummerMixedImmediate.lean`); `valuation_mixed_sub_one_sub_pow_sub_lt` (`ValuationTheory/Tame/KummerMixedValuation.lean`)

### Lemma 13.23

`normal_inf_of_isCoatom_of_isPGroup`, `isMulCommutative_and_pow_quotient_inf_of_isCoatom_of_isPGroup`, `exists_openNormalSubgroup_le_of_isCoatom`, `normal_inf_of_isCoatom_of_isProPGroup`, `structure_quotient_inf_of_isCoatom_of_isProPGroup`, `not_exists_closedNormal_between_inf_of_isCoatom` (`ValuationTheory/Tame/ProfiniteMaximalSubgroup.lean`)

### Theorem 13.24

`IsMinimalPurelyWild`, `minimalPurelyWild_ramification_structure` (`ValuationTheory/Tame/MinimalPurelyWild.lean`)

Partial: Part 1 only. Construction of the additive polynomial `A(X)` is not formalized.

### Theorem 13.25

`exists_complement_of_finite_abelian_normal_of_coprime_index`, `exists_open_complement_of_profinite_finite_abelian_normal` (`ValuationTheory/Ramification/Gaschutz.lean`)

### Theorem 13.26

`exists_conj_complement_of_finite_solvable` (`ValuationTheory/Ramification/FiniteSchurZassenhaus.lean`); `exists_and_conj_complement_of_profinite_finite_solvable`, `exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient` (`ValuationTheory/Ramification/ProfiniteComplements.lean`)

### Corollary 13.27

`exists_and_conj_complement_of_finite_pGroup_pPrimeQuotient` (`ValuationTheory/Ramification/FiniteSchurZassenhaus.lean`)

### Theorem 13.28

`exists_closedComplement_of_finite_normal_of_isProjectiveProP`, `exists_open_complement_of_finite_abelian_proP_of_sylow_isProjectiveProP` (`ValuationTheory/Ramification/ProfiniteProjective.lean`); `exists_closedNormal_lt_finite_abelian_quotient`, `exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP` (`ValuationTheory/Ramification/ProfiniteProjectiveComplement.lean`)

### Lemma 13.29

`exists_continuous_lift_of_isPGroup_gal`, `isProjectiveProP_gal_of_isProPGroup`, `isProjectiveProP_of_closedSubgroup_gal`, `isProjectiveProP_of_closedSubgroup_gal_algClosed` (`ValuationTheory/Ramification/ArtinSchreierProjective.lean`); `isProjectiveProP_of_isProfiniteSylow_gal_absoluteRamificationField`, `isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep` (`ValuationTheory/Tame/RamificationSylowProjective.lean`)

### Lemma 13.30

`perfectHull`, `mem_perfectHull_iff`, `le_perfectHull`, `perfectHull_mono`, `instPerfectField_perfectHull`, `isPurelyWild_perfectHull`, `perfectHull_eq_self_of_maximal_isPurelyWild`, `perfectField_of_maximal_isPurelyWild`, `perfectHull_sup_absoluteRamificationField_eq_top`, `sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top`, `isComplement_separableClosure_iff_perfectHull_isComplement` (`ValuationTheory/Tame/FieldComplements.lean`); `le_perfectHull_inf_separableClosure`, `perfectHull_perfectHull`, `perfectHull_inf_separableClosure`, `perfectHull_inf_separableClosure_eq_self`, `isPurelyWild_of_le`, `maximal_isPurelyWild_perfectHull`, `perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild`, `maximal_isPurelyWild_inf_separableClosure`, `maximal_isPurelyWild_iff_exists_perfectHull` (`ValuationTheory/Tame/PerfectHullMaximal.lean`)

### Theorem 13.31

`IsTameField.isAlgebraicallyMaximal_and_perfectField` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`); `exists_maximal_isPurelyWild`, `exists_maximal_isPurelyWild_le_separableClosure`, `perfectHull_isComplement_of_separableComplement`, `maximal_isPurelyWild_of_isComplement`, `maximal_isPurelyWild_le_separableClosure_of_isComplement` (`ValuationTheory/Tame/FieldComplements.lean`); `exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP`, `exists_fieldComplement_absoluteRamificationField_of_charP`, `maximal_isPurelyWild_le_separableClosure_iff_isComplement`, `maximal_isPurelyWild_iff_isComplement` (`ValuationTheory/Tame/RamificationFieldComplementExists.lean`)

### Theorem 13.32

`exists_fieldComplement_absoluteRamificationField_separableClosure`, `exists_fieldComplement_absoluteRamificationField` (`ValuationTheory/Tame/RamificationFieldComplements.lean`); `isProPPrimeGroup_gal_absoluteRamificationField` (`ValuationTheory/Tame/RamificationGalProPPrime.lean`); `exists_algEquiv_of_maximal_isPurelyWild_le_separableClosure`, `exists_algEquiv_of_maximal_isPurelyWild` (`ValuationTheory/Tame/UniquePurelyWild.lean`)

### Lemma 13.33

`isTameField_iff_absoluteRamificationField_eq_top`, `IsTameField.isTame`, `IsTameField.intermediateField`, `isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure`, `isPurelyWildField_iff_absoluteRamificationField_eq_bot`, `IsPurelyWildField.intermediateField`, `IsSeparablyTameField.intermediateField` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.34

`isTameField_of_charZero_residueField` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.35

`IsTameField.isDefectless`, `IsTameField.perfectField` (`ValuationTheory/Tame/TameFields.lean`)

### Corollary 13.36

`IsTameField.isDefectless_intermediateField` (`ValuationTheory/Tame/TameFields.lean`)

### Lemma 13.37

`IsClosedUnderPurelyWildPthRoots`, `IsTameField.eq_bot_of_isPurelyWild`, `isPurelyWild_of_isImmediate`, `isAlgebraicallyMaximal_of_forall_isPurelyWild`, `isClosedUnderPurelyWildPthRoots_of_forall_isPurelyWild`, `IsClosedUnderPurelyWildPthRoots.perfectField`, `IsClosedUnderPurelyWildPthRoots.exists_pow_eq`, `IsTameField.isAlgebraicallyMaximal`, `IsTameField.isClosedUnderPurelyWildPthRoots`, `IsTameField.exists_pow_eq` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`); `IsClosedUnderPurelyWildPthRoots.perfectField_residueField`, `isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField`, `isTameField_tfae` (`ValuationTheory/Tame/TameCharacterization.lean`)

### Corollary 13.38

`IsTameField.isAlgebraicallyMaximal_and_perfectField` (`ValuationTheory/Tame/AlgebraicallyMaximal.lean`); `isTameField_of_isAlgebraicallyMaximal_of_perfectField`, `isTameField_iff_isAlgebraicallyMaximal_and_perfectField`, `isAlgebraicallyMaximal_iff_isDefectless_of_perfectField`, `isTameField_of_maximal_isImmediate_perfectHull` (`ValuationTheory/Tame/TameCharacterization.lean`)

### Corollary 13.39

`exists_isTameField_with_valueGroup_residueField_card`, `exists_isTameField_with_addValueGroup_residueField_card` (`ValuationTheory/Tame/TameFieldExists.lean`)

Partial: Existence and cardinality. The valuation-transcendence-basis clause is not formalized.

### Lemma 13.43

`isDefectless_iff_forall_finiteDimensional_isPurelyWild`, `isSeparablyDefectless_iff_forall_finiteDimensional_isPurelyWild` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Lemma 13.44

`IsClosedUnderPurelyWildArtinSchreier` (`ValuationTheory/Tame/ArtinSchreierPurelyWild.lean`); `IsSeparablyTameField.eq_bot_of_isPurelyWild`, `isSeparableAlgebraicallyMaximal_of_forall_isPurelyWild`, `isClosedUnderPurelyWildArtinSchreier_of_forall_isPurelyWild`, `isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField`, `isSeparablyTameField_tfae_of_charP`, `isSeparablyTameField_tfae` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Corollary 13.45

`IsSeparablyTameField.maximal_isPurelyWild_perfectHull_bot`, `IsSeparablyTameField.eq_perfectHull_bot_of_maximal_isPurelyWild`, `IsSeparablyTameField.le_perfectHull_bot_of_isPurelyWild`, `IsSeparablyTameField.le_perfectHull_bot_of_isImmediate`, `IsSeparablyTameField.dense_in_perfectHull` (`ValuationTheory/Tame/SeparablyTame.lean`)

Partial: Uniqueness of the perfect hull, containment of immediate algebraic extensions, and density. The approximation-type remark is not formalized.

### Lemma 13.46

`isSeparablyTameField_iff_isTameField_perfectHull_bot`, `dense_in_perfectHull_of_isTameField_perfectHull_bot` (`ValuationTheory/Tame/SeparablyTame.lean`)

### Theorem 13.51

`IsPClosed`, `IsAdditivePolynomial.eval_add_of_eval_eq_zero` (`ValuationTheory/Tame/AdditivePolynomial.lean`); `exists_root_of_forall_not_dvd_finrank`, `not_dvd_finrank_of_isPClosed`, `isPClosed_iff_forall_not_dvd_finrank` (`ValuationTheory/Tame/Theorem13_51.lean`)

### Theorem 13.52

`isKaplanskyField_of_isPClosed`, `isDefectless_of_isPClosed`, `isAlgebraicallyMaximal_of_isPClosed`, `isPClosed_of_isAlgebraicallyMaximal_of_isKaplanskyField`, `theorem13_52` (`ValuationTheory/Tame/Theorem13_52.lean`)

### Theorem 13.53

`theorem13_53`, `isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField` (`ValuationTheory/Tame/Section13_11.lean`)

## Chapter 14. Extremality, maximality, and defectless fields

### Lemma 14.1

`isDefectlessInFiniteSubextensions_of_tower`, `isDefectlessOverFinite_pthRootIterate`, `isDefectlessInFiniteSubextensions_pthRootIterate`, `IsDefectlessInPthRootField.isInseparablyDefectless`, `isInseparablyDefectless_iff_isDefectlessInPthRootField`, `isInseparablyDefectless_iff_isDefectlessOverPthPowers` (`ValuationTheory/Tame/Lemma14_1Complete.lean`)

### Equation (14.1)

`IsKExtremal` (`ValuationTheory/Tame/Extremal.lean`)

### Theorem 14.2

`isInseparablyDefectless_iff_isKExtremal_pPolynomial`, `isInseparablyDefectless_iff_isOExtremal_pPolynomial` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

### Equation (14.2)

`IsOExtremal` (`ValuationTheory/Tame/Extremal.lean`)

### Corollary 14.3

`IsExtremal.isInseparablyDefectless` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

### Equation (14.3)

`pPolynomial` (`ValuationTheory/Tame/InseparablyDefectlessExtremal.lean`)

### Equation (14.4)

`artinSchreier_generator_eq_mul_add` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Theorem 14.5

`isInseparablyDefectless_iff_isDefectlessIn_pthPowers`, `isInseparablyDefectless_iff_isDefectlessIn_pthRootField` (`ValuationTheory/Tame/FiniteInseparability.lean`); `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension`, `isInseparablyDefectless_iff_exists_maximal_immediate_separable` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Theorem 14.5(a)

`isInseparablyDefectless_iff_isDefectlessIn_pthPowers`, `isInseparablyDefectless_iff_finrank_pthPowers_eq` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Theorem 14.5(b)

`isInseparablyDefectless_iff_isDefectlessIn_pthRootField` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Theorem 14.5(c)

`isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Theorem 14.5(d)

`isInseparablyDefectless_iff_exists_maximal_immediate_separable` (`ValuationTheory/Tame/Theorem14_5.lean`)

### Equation (14.5)

`IsDependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Corollary 14.6

`corollary14_6` (`ValuationTheory/Tame/Corollary14_6.lean`)

### Equation (14.6)

`artinSchreier_root_of_purelyInseparable`, `not_approxEquiv_of_not_cond14_6`, `artinSchreier_of_purelyInseparable_iff`, `exists_cond14_6_of_not_inCompletion` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Lemma 14.7

`isInseparablyDefectless_and_finiteDimensional_pthPowers_iff` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Corollary 14.8

`IsValuationPBasis`, `isInseparablyDefectless_iff_exists_isValuationPBasis` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Lemma 14.9

`IsInseparablyDefectless.of_finiteDimensional` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Theorem 14.10

`isInseparablyDefectless_of_adjoin_eq_top`, `isInseparablyDefectless_henselization_of_adjoin_eq_top` (`ValuationTheory/Tame/Theorem14_10.lean`)

Partial: Finite standard valuation transcendence basis, with `F = K(x, y)`. The infinite case is not formalized.

### Corollary 14.11

`isInseparablyDefectless_ratFunc_zmod`, `isInseparablyDefectless_henselization_ratFunc_zmod`, `isInseparablyDefectless_laurentSeries_zmod` (`ValuationTheory/Tame/Corollary14_11.lean`); `span_pthPowers_ratFunc_zmod`, `isValuationPBasis_ratFunc_zmod`, `finiteDimensional_pthPowers_ratFunc_zmod`, `finrank_pthPowers_ratFunc_zmod`, `henselizationRatFuncPBasis`, `isValuationPBasis_henselization_ratFunc_zmod`, `finiteDimensional_pthPowers_henselization_ratFunc_zmod`, `finrank_pthPowers_henselization_ratFunc_zmod` (`ValuationTheory/Tame/Corollary14_11Insep.lean`); `laurentSeriesPBasis`, `laurentSeriesPBasis_ne_zero`, `valued_laurentSeriesPBasis`, `span_pthPowers_laurentSeries_zmod`, `isValuationPBasis_laurentSeries_zmod`, `finiteDimensional_pthPowers_laurentSeries_zmod`, `finrank_pthPowers_laurentSeries_zmod`, `perfectClosure_laurentSeries_zmod_eq_adjoin`, `exists_perfectClosure_laurentSeries_zmod_eq_adjoin` (`ValuationTheory/Tame/Corollary14_11Laurent.lean`)

### Equation (14.11)

`distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Corollary 14.12

`isHenselian_laurentSeries`, `laurentSeriesPerfectHullValuativeRel`, `valuativeExtension_laurentSeriesPerfectHull`, `isHenselian_laurentSeriesPerfectHull`, `one_lt_valuation_sub_of_artinSchreier_inv_X`, `isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier`, `distance_laurentSeriesPerfectHull_artinSchreier`, `corollary14_12` (`ValuationTheory/Tame/Corollary14_12.lean`)

### Equation (14.12)

`deformPoly` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Example 14.13

`not_mem_perfectClosure_ratFunc_of_artinSchreier_X`, `irreducible_artinSchreierPoly_ratFunc_X`, `finrank_adjoin_artinSchreier_ratFunc_X`, `finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `valuation_le_one_of_artinSchreier_ratFunc_X`, `existsUnique_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`, `exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`, `adjoin_artinSchreier_ratFunc_X_le_henselization` (`ValuationTheory/Tame/Example14_13.lean`); `artinSchreier_ratFunc_X_approx_pow_sub`, `valuation_artinSchreier_ratFunc_X_approx`, `exists_valuation_sub_lt_of_artinSchreier_ratFunc_X`, `distance_artinSchreier_ratFunc_X_eq_Iic_zero` (`ValuationTheory/Tame/Example14_13Approx.lean`); `natCard_extensions_adjoin_artinSchreier_ratFunc_X`, `isImmediate_adjoin_artinSchreier_ratFunc_X`, `natCard_extensions_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `isImmediate_adjoin_artinSchreier_perfectClosure_ratFunc_X`, `isInseparablyDefectless_perfectClosure_ratFunc_zmod`, `not_isHenselian_perfectClosure_ratFunc_zmod` (`ValuationTheory/Tame/Example14_13Immediate.lean`)

Partial: Concrete non-membership, irreducibility, extension count, immediacy, non-henselianity of the perfect hull, and the partial-sum approximation with `distance a = LowerSet.Iic 0`. The abstract approximation-type predicate `at(a, K)` is not in the library. Printed formulae for `b_i` on p. 365 are corrected in the file docstring.

### Equation (14.13)

`deformASPoly` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Lemma 14.14

`distance_eq_of_artinSchreier_adjoin_eq` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Equation (14.14)

`theorem14_19_b`, `theorem14_19_b_not_approxEquiv` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Proposition 14.15

`isImmediate_adjoin_of_pow_mem_of_no_least`, `IsIdempotentDistance`, `isIndependentArtinSchreierDefect_iff_isIdempotentDistance` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Equation (14.15)

`theorem14_19_c_approxEquiv_iff`, `theorem14_19_c` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Corollary 14.16

`isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable` (`ValuationTheory/Tame/ArtinSchreierDefect.lean`)

### Proposition 14.17

`artinSchreier_root_of_purelyInseparable`, `not_approxEquiv_of_not_cond14_6`, `artinSchreier_of_purelyInseparable_iff`, `exists_cond14_6_of_not_inCompletion`, `exists_dependentArtinSchreierDefect_of_not_inCompletion` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Equation (14.17)

`distance_pow_iff` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Proposition 14.18

`not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect`, `distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect` (`ValuationTheory/Tame/ArtinSchreierCompletion.lean`)

### Theorem 14.19

`theorem14_19_a_defectless`, `theorem14_19_a_mem_bot`, `theorem14_19_b`, `theorem14_19_c` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Theorem 14.19(a)

`theorem14_19_a_defectless`, `theorem14_19_a_mem_bot` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Theorem 14.19(b)

`theorem14_19_b`, `theorem14_19_b_not_approxEquiv` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Theorem 14.19(c)

`theorem14_19_c_approxEquiv_iff`, `theorem14_19_c` (`ValuationTheory/Tame/ArtinSchreierDeformation.lean`)

### Equation (14.19)

`artinSchreier_pow_prime_pow` (`ValuationTheory/Tame/ArtinSchreierPurelyInseparable.lean`)

### Corollary 14.20

`inCompletion_of_pow_mem_of_isImmediate`, `inCompletion_of_isPurelyInseparable_of_isImmediate` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Equation (14.20)

`natDegree_map_completion`, `minpoly_completion_eq_of_aeval_eq_zero`, `finrank_adjoin_completion_of_aeval_eq_zero`, `minpoly_completion_eq_map`, `finrank_adjoin_completion`, `finrank_adjoin_completion_eq_finrank` (`ValuationTheory/Tame/CompletionExtension.lean`)

### Lemma 14.21

`IsArtinSchreierClosed.of_isDenseIn`, `HasNoDependentArtinSchreierDefect.of_isDenseIn`, `HasNoIndependentArtinSchreierDefect.of_isDenseIn` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Equation (14.21)

`ramificationIdx_completion_eq_of_isImmediate`, `inertiaDeg_completion_eq_of_isImmediate` (`ValuationTheory/Tame/CompletionExtension.lean`)

### Corollary 14.22

`IsSeparableAlgebraicallyMaximal.hasNoDependentArtinSchreierDefect`, `IsSeparableAlgebraicallyMaximal.hasNoIndependentArtinSchreierDefect`, `eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`, `IsSeparableAlgebraicallyMaximal.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn` (`ValuationTheory/Tame/ArtinSchreierNoDependent.lean`)

### Lemma 14.23

`exists_independentArtinSchreierDefect_in_algebraicallyMaximal` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Corollary 14.24

`not_independentArtinSchreierDefect_distance_one_of_exists_sepAlgClosed` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Lemma 14.25

`hasNoIndependentArtinSchreierDefect_of_forall_coarsening` (`ValuationTheory/Tame/ArtinSchreierPersistence.lean`)

### Lemma 14.26

`isDefectlessIn_of_coarsening` (`ValuationTheory/Tame/CoarseningDefectless.lean`); `isMaximalField_compositumInAlgClosure`, `isImmediate_compositum_of_isImmediate_of_isDefectlessIn` (`ValuationTheory/Tame/Lemma14_26Immediacy.lean`); `exists_pow_mem_compositum_separableClosure`, `mem_range_toCompositum_of_isSeparable`, `lemma14_26` (`ValuationTheory/Tame/Lemma14_26Packaged.lean`); `mem_image_of_isSeparable_of_mem_compositum` (`ValuationTheory/Tame/Lemma14_26SepClosed.lean`)

### Proposition 14.27

`IsSeparableAlgebraicallyMaximal.of_coarsening` (`ValuationTheory/Tame/CoarseningMaximal.lean`); `mem_range_of_isSeparable_of_isImmediate`, `hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal` (`ValuationTheory/Tame/Proposition14_27.lean`)

### Lemma 14.28

`exists_pow_prime_pow_mem_range`, `exists_artinSchreier_of_isPurelyInseparable`, `isIndependentArtinSchreierDefect_of_isPurelyInseparable`, `lemma14_28` (`ValuationTheory/Tame/ArtinSchreierPurelyInseparable.lean`)

### Lemma 14.29

`IsInseparablyDefectless.of_artinSchreier` (`ValuationTheory/Tame/InseparablyDefectlessArtinSchreier.lean`); `IsInseparablyDefectless.of_finiteDimensional_of_isHenselian`, `IsInseparablyDefectless.of_finiteDimensional_of_charP` (`ValuationTheory/Tame/InseparablyDefectlessFinite.lean`)

### Theorem 14.36

`HasSeparableCompletion`, `isDefectless_of_isSeparablyDefectless_of_hasSeparableCompletion`, `isDefectless_completion_of_isSeparablyDefectless_completion` (`ValuationTheory/Tame/Theorem14_36.lean`)

Partial: Henselian case, with `HasSeparableCompletion` packaging the finite-defectless consequence of “`K^c | K` is separable”. The converse implication has not been checked, and the Lean statement assumes henselianity.

### Theorem 14.37

`minpoly_completion_eq_of_aeval_eq_zero`, `ramificationIdx_completion`, `inertiaDeg_completion`, `ramificationIdx_completion_tower`, `inertiaDeg_completion_tower`, `isImmediate_completion_tower_iff` (`ValuationTheory/Tame/CompletionExtension.lean`); `isHenselian_completion`, `mem_range_of_isSeparable_of_mem_completion`, `irreducible_minpoly_map_completion` (`ValuationTheory/Tame/CompletionHenselian.lean`); `mem_adjoin_simple_of_valuation_sub_lt`, `mem_adjoin_simple_of_valuation_sub_lt_kras`, `valuation_le_of_aeval_eq_zero`, `exists_root_valuation_sub_lt_of_eval_lt`, `exists_root_valuation_sub_lt`, `exists_stability_splittingField` (`ValuationTheory/Tame/KrasnerSplitting.lean`); `isSeparablyDefectless_completion_of_isSeparablyDefectless`, `isDefectless_completion_of_isSeparablyDefectless`, `isSeparablyDefectless_iff_isDefectless_completion` (`ValuationTheory/Tame/Section14_10.lean`); `isDefectless_completion_of_isSeparablyDefectless_completion` (`ValuationTheory/Tame/Theorem14_36.lean`); `isSeparablyDefectless_of_isDefectless_completion` (`ValuationTheory/Tame/Theorem14_37.lean`)

### Lemma 14.38

`lemma14_38_K`, `lemma14_38_O` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Lemma 14.38(1)

`lemma14_38_K` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Lemma 14.38(2)

`lemma14_38_O` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Corollary 14.39

`not_isOExtremalPoly_comp_inv_mul_X`, `isKExtremalPoly_of_forall_isOExtremalPoly`, `isKExtremalPoly_of_forall_separable_isOExtremalPoly` (`ValuationTheory/Tame/Lemma14_38.lean`)

### Proposition 14.40

`isAlgebraicallyMaximal_iff_forall_isKExtremalPoly`, `isAlgebraicallyMaximal_iff_forall_isOExtremalPoly` (`ValuationTheory/Tame/Section14_11.lean`)

### Proposition 14.41

`isHenselian_of_forall_separable_isOExtremalPoly` (`ValuationTheory/Tame/Section14_11.lean`)

Partial: `𝒪`-extremal direction only. The `K`-extremal half is not formalized.

### Corollary 14.43

`IsExtremal.isHenselian`, `IsExtremal.isAlgebraicallyMaximal` (`ValuationTheory/Tame/Section14_11.lean`)

### Corollary 14.44

`IsSeparableAlgebraicallyMaximal.isPurelyInseparable_of_isImmediate`, `IsSeparableAlgebraicallyMaximal.inCompletion_of_isImmediate`, `IsSeparableAlgebraicallyMaximal.hasTrivialBreadth_of_isAlgebraicType`, `IsSeparableAlgebraicallyMaximal.existsUnique_isPseudoLimit_and_isPurelyInseparable` (`ValuationTheory/Tame/Corollary14_44.lean`)

### Corollary 14.45

`IsSeparableAlgebraicallyMaximal.isAlgebraicallyMaximal_completion` (`ValuationTheory/Tame/Corollary14_45.lean`)

## Chapter 15 (printed cross-reference)

### Theorem 15.38

`isDefectless_of_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless`, `isDefectless_iff_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless` (`ValuationTheory/Tame/Section14_8.lean`)

This is the printed number cited in the Lean sources for the §14.8 characterization.

## Chapter 24. Appendix

### Lemma 24.12

`sup_inf_eq_right_of_linearDisjoint` (`ValuationTheory/Defect/ShiftingDefectBasic.lean`)

### Lemma 24.14

`finrank_sup_eq_finrank_inf_of_isGalois` (`ValuationTheory/Ramification/AbsoluteIntersectionHelpers.lean`)

### Lemma 24.32

`span_pthPowers_of_isSeparable`, `isValuationPBasis_henselization` (`ValuationTheory/Tame/Corollary14_11Insep.lean`); `finiteDimensional_pthPowers_iff_of_finiteDimensional`, `finrank_pthPowers_eq_of_finiteDimensional` (`ValuationTheory/Tame/FiniteInseparability.lean`)

### Lemma 24.37

`exists_finiteDimensional_le_and_le_sup`, `exists_finiteDimensional_normal_le_and_le_sup`, `exists_finiteDimensional_normal_le_and_le_sup_henselization`, `exists_finiteDimensional_normal_le_sup_henselization`, `exists_finiteDimensional_le_sup_henselization` (`ValuationTheory/Defect/HenselizationFinite.lean`)

Partial: The finite-approximation fragment used in Lemma 11.11.

### Corollary 24.42

`finrank_pthPowers_le_of_isSeparableExtension`, `isInseparablyDefectless_iff_exists_maximal_immediate_separable`, `isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension` (`ValuationTheory/Tame/Theorem14_5.lean`)

Index entries: 279.
