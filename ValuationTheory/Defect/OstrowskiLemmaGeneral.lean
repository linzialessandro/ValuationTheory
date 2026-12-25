/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemma

/-!
# The Lemma of Ostrowski in defect form (Kuhlmann, Lemma 11.17, Cor. 11.18–11.20)

This file transfers the henselian Type-level core of **Kuhlmann, Lemma 11.17**
(`ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian`) to an arbitrary valued field `K`
(not necessarily henselian) via henselization, proving that the defect `d(L/K, v)` of any finite
intermediate field `L` of `AlgebraicClosure K / K` is a natural number equal to a power of the
residue characteristic exponent `p = ringExpChar 𝓀[K]`.

The finite-extension theorems below keep the original `[FiniteDimensional K L]` hypothesis. The
h-finite forms (`0 < localDegree L v`, i.e. `[L^h : K^h]` finite) are
`exists_localDegree_eq_pow_mul_of_pos_localDegree`, `exists_defect_eq_pow_of_pos_localDegree`,
and `exists_defect_eq_natCast_of_pos_localDegree`.

## Main results

* `ValuativeRel.exists_localDegree_eq_pow_mul_of_pos_localDegree`,
  `ValuativeRel.exists_defect_eq_pow_of_pos_localDegree`,
  `ValuativeRel.exists_defect_eq_natCast_of_pos_localDegree` :
  **Kuhlmann, Lemma 11.17** for h-finite extensions (`0 < localDegree L v`).
* `ValuativeRel.exists_localDegree_eq_pow_mul` : for any finite intermediate field `L` of
  `AlgebraicClosure K / K` and `v : extensions K L`, there exists `n : ℕ` such that
  `localDegree L v = ringExpChar 𝓀[K] ^ n * extensionRamificationIdx v * extensionInertiaDeg v`.
* `ValuativeRel.exists_defect_eq_pow` : **Kuhlmann, Lemma 11.17** (Lemma of Ostrowski):
  `∃ n : ℕ, defect L v = (ringExpChar 𝓀[K] : ℚ) ^ n`.
* `ValuativeRel.exists_defect_eq_natCast` : `defect L v` is a natural number
  (`∃ d : ℕ, defect L v = d`).
* `ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal` : **Kuhlmann, Corollary 11.18**
  (finite normal case): `[L : K] = p ^ n * e(L/K) * f(L/K) * g`.
* `ValuativeExtension.exists_finrank_eq_pow_of_isImmediate_of_isHenselian` :
  **Kuhlmann, Corollary 11.19** (finite case): a finite immediate extension of a henselian field
  has degree a power of `p`.
* `ValuativeRel.isDefectlessIn_of_prime_finrank_of_not_isImmediate_of_isHenselian` and
  `ValuativeRel.isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal` :
  **Kuhlmann, Corollary 11.20**: a prime-degree non-immediate extension over a henselian base or
  which is normal is defectless and admits a unique valuation extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.3 (“The Lemma of
  Ostrowski”), Lemma 11.17 and Corollaries 11.18–11.20.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeRel

section DefectForm

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 11.17** (local degree form, h-finite case): for an intermediate field `L` of
`K̃/K` and an extension `v : extensions K L` with `0 < localDegree L v` (that is, `(L/K, v)` is
h-finite), there exists `n : ℕ` such that
`localDegree L v = ringExpChar 𝓀[K] ^ n * extensionRamificationIdx v * extensionInertiaDeg v`. -/
theorem exists_localDegree_eq_pow_mul_of_pos_localDegree (L : IntermediateField K K̃)
    (v : extensions K L) (hpos : 0 < localDegree L v) :
    ∃ n : ℕ, localDegree L v =
      ringExpChar 𝓀[K] ^ n * extensionRamificationIdx v * extensionInertiaDeg v := by
  let u := chooseExtensionToAlgClosure L v
  let Kh := henselization u
  let Lh : IntermediateField Kh K̃ :=
    IntermediateField.extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
  have huL : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1 :=
    comap_chooseExtensionToAlgClosure L v
  have hfinrank : 0 < Module.finrank Kh Lh := by
    rw [← localDegree_eq_of_comap_eq L v u huL]
    exact hpos
  have hfin : FiniteDimensional Kh Lh := Module.finite_of_finrank_pos hfinrank
  let wKh : ValuativeRel Kh := henselizationValuativeRel u
  have hKKh : ValuativeExtension K Kh := henselization_valuativeExtension u
  have hhensKh : IsHenselian Kh := henselization_isHenselian u
  have himmKKh : ValuativeExtension.IsImmediate K Kh := henselization_isImmediate u
  let wL : ValuativeRel L := v.1
  have hKL : ValuativeExtension K L := v.2
  let wLh : ValuativeRel Lh := @ValuativeRel.comap Lh K̃ _ _ u.1 (algebraMap Lh K̃)
  have hKhLh : ValuativeExtension Kh Lh := ⟨fun x y ↦ by
    rw [@comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff Kh K̃ _ _ u.1]; rfl⟩
  have hKLh : ValuativeExtension K Lh :=
    ValuativeExtension.comp (K := K) (F := Kh) (L := Lh)
  let : Algebra L Lh :=
    (RingHom.codRestrict (algebraMap L K̃) Lh.toSubring fun x ↦
      (le_sup_left : L ≤ L ⊔ Kh) x.2).toAlgebra
  have : IsScalarTower K L Lh := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L Lh K̃ := .of_algebraMap_eq fun _ ↦ rfl
  have hLLh : ValuativeExtension L Lh := ⟨fun x y ↦ by
    change wLh.vle (algebraMap L Lh x) (algebraMap L Lh y) ↔ v.1.vle x y
    rw [← huL, @comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff L K̃ _ _ u.1]; rfl⟩
  let ZL : IntermediateField L K̃ := letI := u.1; decompositionField L (L := K̃)
  have hZL_eq : ZL.restrictScalars K = L ⊔ Kh :=
    decompositionField_intermediateField_eq_sup_henselization u L
  have himmLLh : ValuativeExtension.IsImmediate L Lh := by
    let : ValuativeRel K̃ := u.1
    have : ValuativeExtension L K̃ := ⟨fun x y ↦ by
      change u.1.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ v.1.vle x y
      rw [← huL, @comap_vle_iff L K̃ _ _ u.1]⟩
    have himmZL :
        letI := @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃)
        haveI : ValuativeExtension L ZL :=
          ⟨fun _ _ ↦ by
            rw [@comap_vle_iff ZL K̃ _ _ u.1, ← IsScalarTower.algebraMap_apply L ZL K̃,
              ← IsScalarTower.algebraMap_apply L ZL K̃, ValuativeExtension.vle_iff_vle]⟩
        ValuativeExtension.IsImmediate L ZL :=
      isImmediate_decompositionField (K := L) (L := K̃)
    let : ValuativeRel ZL := @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃)
    have : ValuativeExtension L ZL :=
      ⟨fun _ _ ↦ by
        rw [@comap_vle_iff ZL K̃ _ _ u.1, ← IsScalarTower.algebraMap_apply L ZL K̃,
          ← IsScalarTower.algebraMap_apply L ZL K̃, ValuativeExtension.vle_iff_vle]⟩
    let eZL : ZL ≃ₐ[L] Lh :=
      { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ L ⊔ Kh; rw [← hZL_eq]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by change y.1 ∈ ZL.restrictScalars K; rw [hZL_eq]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have heZL_comap : @ValuativeRel.comap ZL Lh _ _ wLh eZL.toRingHom =
        @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃) := by
      ext x y
      rw [@comap_vle_iff ZL Lh _ _ wLh, @comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff ZL K̃ _ _ u.1]
      rfl
    have he1 : ValuativeExtension.ramificationIdx L Lh = 1 := by
      rw [← ValuativeExtension.ramificationIdx_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).1
    have hf1 : ValuativeExtension.inertiaDeg L Lh = 1 := by
      rw [← ValuativeExtension.inertiaDeg_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).2
    exact ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨he1, hf1⟩
  have he_eq : ValuativeExtension.ramificationIdx Kh Lh = extensionRamificationIdx v :=
    ValuativeExtension.ramificationIdx_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  have hf_eq : ValuativeExtension.inertiaDeg Kh Lh = extensionInertiaDeg v :=
    ValuativeExtension.inertiaDeg_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  have hchar : ringExpChar 𝓀[Kh] = ringExpChar 𝓀[K] :=
    ValuativeExtension.ringExpChar_residueField_eq K Kh
  obtain ⟨n, hn⟩ := ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian (K := Kh) (L := Lh)
  rw [hchar, he_eq, hf_eq] at hn
  exact ⟨n, hn⟩

/-- **Kuhlmann, Lemma 11.17** (local degree form): for any finite intermediate field `L` of `K̃/K`
and any extension `v : extensions K L`, there exists `n : ℕ` such that
`localDegree L v = ringExpChar 𝓀[K] ^ n * extensionRamificationIdx v * extensionInertiaDeg v`. -/
theorem exists_localDegree_eq_pow_mul (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    ∃ n : ℕ, localDegree L v =
      ringExpChar 𝓀[K] ^ n * extensionRamificationIdx v * extensionInertiaDeg v :=
  exists_localDegree_eq_pow_mul_of_pos_localDegree L v (localDegree_pos L v)

/-- **Kuhlmann, Lemma 11.17** (Lemma of Ostrowski): for any valued field `K` (not necessarily
henselian), any finite intermediate field `L` of `AlgebraicClosure K / K`, and any extension
`v : extensions K L`, the defect `d(L/K, v)` is a power of the residue characteristic exponent
`ringExpChar 𝓀[K]`.

Note: Kuhlmann states this for h-finite extensions; here `L/K` is assumed finite. -/
theorem exists_defect_eq_pow (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    ∃ n : ℕ, defect L v = (ringExpChar 𝓀[K] : ℚ) ^ n := by
  obtain ⟨n, hn⟩ := exists_localDegree_eq_pow_mul L v
  refine ⟨n, ?_⟩
  rw [defect, hn]
  have hpos : ((extensionRamificationIdx v : ℚ) * extensionInertiaDeg v) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (extensionRamificationIdx_pos v).ne')
      (Nat.cast_ne_zero.mpr (extensionInertiaDeg_pos v).ne')
  push_cast
  rw [mul_assoc, mul_div_cancel_right₀ _ hpos]

/-- **Kuhlmann, Lemma 11.17** (integrality of the defect): for any finite intermediate field `L` of
`AlgebraicClosure K / K` and any extension `v : extensions K L`, `defect L v` is a natural
number. -/
theorem exists_defect_eq_natCast (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    ∃ d : ℕ, defect L v = d := by
  obtain ⟨n, hn⟩ := exists_defect_eq_pow L v
  exact ⟨ringExpChar 𝓀[K] ^ n, by rw [hn]; push_cast; rfl⟩

/-- **Kuhlmann, Lemma 11.17** (Lemma of Ostrowski, h-finite case): for an intermediate field `L` of
`AlgebraicClosure K / K` and an extension `v` with `0 < localDegree L v` (h-finite), the defect
`d(L/K, v)` is a power of `ringExpChar 𝓀[K]`. -/
theorem exists_defect_eq_pow_of_pos_localDegree (L : IntermediateField K K̃)
    (v : extensions K L) (hpos : 0 < localDegree L v) :
    ∃ n : ℕ, defect L v = (ringExpChar 𝓀[K] : ℚ) ^ n := by
  obtain ⟨n, hn⟩ := exists_localDegree_eq_pow_mul_of_pos_localDegree L v hpos
  refine ⟨n, ?_⟩
  have he : extensionRamificationIdx v ≠ 0 := by
    intro h0
    have : localDegree L v = 0 := by rw [hn, h0, mul_zero, zero_mul]
    exact hpos.ne' this
  have hf : extensionInertiaDeg v ≠ 0 := by
    intro h0
    have : localDegree L v = 0 := by rw [hn, h0, mul_zero]
    exact hpos.ne' this
  rw [defect, hn]
  have hden : ((extensionRamificationIdx v : ℚ) * extensionInertiaDeg v) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr he) (Nat.cast_ne_zero.mpr hf)
  push_cast
  rw [mul_assoc, mul_div_cancel_right₀ _ hden]

/-- **Kuhlmann, Lemma 11.17** (integrality of the defect, h-finite case): if `0 < localDegree L v`,
then `defect L v` is a natural number. -/
theorem exists_defect_eq_natCast_of_pos_localDegree (L : IntermediateField K K̃)
    (v : extensions K L) (hpos : 0 < localDegree L v) :
    ∃ d : ℕ, defect L v = d := by
  obtain ⟨n, hn⟩ := exists_defect_eq_pow_of_pos_localDegree L v hpos
  exact ⟨ringExpChar 𝓀[K] ^ n, by rw [hn]; push_cast; rfl⟩

end DefectForm

end ValuativeRel

namespace ValuativeExtension

section Corollaries

/-- **Kuhlmann, Corollary 11.18** (finite normal case): for a finite normal valuative extension
`L / K` (in full universe generality, without assuming `K` henselian), there exists `n : ℕ` such
that `[L : K] = ringExpChar 𝓀[K] ^ n * e(L/K) * f(L/K) * g`, where
`g = Nat.card (ValuativeRel.extensions K L)`. -/
theorem exists_finrank_eq_pow_mul_natCard_of_normal {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel K] [wL : ValuativeRel L] [hKL : ValuativeExtension K L] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K L * inertiaDeg K L *
        Nat.card (ValuativeRel.extensions K L) := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let eLE : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have hfinE : FiniteDimensional K E := eLE.toLinearEquiv.finiteDimensional
  have hnormE : Normal K E :=
    Normal.of_equiv_equiv (f := RingEquiv.refl K) (g := eLE.toRingEquiv) (by
      ext k
      change (algebraMap K E k : AlgebraicClosure K) = (eLE (algebraMap K L k) : _)
      rw [eLE.commutes k])
  let vL : ValuativeRel.extensions K L := ⟨wL, hKL⟩
  let vE : ValuativeRel.extensions K E := ValuativeRel.extensionsEquivOfAlgEquiv eLE vL
  obtain ⟨n, hn⟩ := ValuativeRel.exists_defect_eq_pow E vE
  have hrat := ValuativeRel.finrank_eq_defect_mul_of_normal E vE
  rw [hn] at hrat
  have hE_nat : Module.finrank K E =
      ringExpChar 𝓀[K] ^ n * ValuativeRel.extensionRamificationIdx vE *
        ValuativeRel.extensionInertiaDeg vE * Nat.card (ValuativeRel.extensions K E) := by
    exact_mod_cast hrat
  have hdeg : Module.finrank K L = Module.finrank K E := eLE.toLinearEquiv.finrank_eq
  have he : ValuativeRel.extensionRamificationIdx vE = ramificationIdx K L :=
    ValuativeRel.extensionRamificationIdx_extensionsEquivOfAlgEquiv eLE vL
  have hf : ValuativeRel.extensionInertiaDeg vE = inertiaDeg K L :=
    ValuativeRel.extensionInertiaDeg_extensionsEquivOfAlgEquiv eLE vL
  have hg : Nat.card (ValuativeRel.extensions K E) = Nat.card (ValuativeRel.extensions K L) :=
    (Nat.card_congr (ValuativeRel.extensionsEquivOfAlgEquiv eLE)).symm
  rw [he, hf, hg, ← hdeg] at hE_nat
  exact ⟨n, hE_nat⟩

/-- **Kuhlmann, Corollary 11.19** (finite case): every finite immediate valuative extension `L / K`
of a henselian valued field `K` has degree a power of `ringExpChar 𝓀[K]`. -/
theorem exists_finrank_eq_pow_of_isImmediate_of_isHenselian {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [ValuativeRel.IsHenselian K]
    (himm : IsImmediate K L) :
    ∃ n : ℕ, Module.finrank K L = ringExpChar 𝓀[K] ^ n := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := L)
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  exact ⟨n, by simpa [he, hf] using hn⟩

end Corollaries

end ValuativeExtension

namespace ValuativeRel

section Corollary1120

/-- **Kuhlmann, Corollary 11.20** (henselian case): a non-immediate valuative extension `L / K` of
prime degree over a henselian valued field `K` is defectless. -/
theorem isDefectlessIn_of_prime_finrank_of_not_isImmediate_of_isHenselian
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian K]
    (hp : (Module.finrank K L).Prime) (hni : ¬ ValuativeExtension.IsImmediate K L) :
    IsDefectlessIn K L := by
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L]
  obtain ⟨n, hn⟩ := ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := L)
  have hdvd : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L ∣
      Module.finrank K L := ⟨ringExpChar 𝓀[K] ^ n, by rw [hn]; ring⟩
  have hne1 : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L ≠ 1 := by
    intro h1
    have he1 : ValuativeExtension.ramificationIdx K L = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hf1 : ValuativeExtension.inertiaDeg K L = 1 := Nat.eq_one_of_mul_eq_one_left h1
    exact hni
      (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
        ⟨he1, hf1⟩)
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-- **Kuhlmann, Corollary 11.20** (normal case): a non-immediate normal valuative extension `L / K`
of prime degree is defectless and admits a unique extension of the valuation. -/
theorem isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Normal K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (hp : (Module.finrank K L).Prime) (hni : ¬ ValuativeExtension.IsImmediate K L) :
    IsDefectlessIn K L ∧ Subsingleton (extensions K L) := by
  obtain ⟨n, hn⟩ :=
    ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal (K := K) (L := L)
  have hdvd : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L ∣
      Module.finrank K L :=
    ⟨ringExpChar 𝓀[K] ^ n * Nat.card (extensions K L), by rw [hn]; ring⟩
  have hne1 : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L ≠ 1 := by
    intro h1
    have he1 : ValuativeExtension.ramificationIdx K L = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hf1 : ValuativeExtension.inertiaDeg K L = 1 := Nat.eq_one_of_mul_eq_one_left h1
    exact hni
      (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
        ⟨he1, hf1⟩)
  have hef : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L =
      Module.finrank K L := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hmul : (ringExpChar 𝓀[K] ^ n * Nat.card (extensions K L)) * Module.finrank K L =
      1 * Module.finrank K L := by
    rw [one_mul, ← hef]
    calc (ringExpChar 𝓀[K] ^ n * Nat.card (extensions K L)) *
            (ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L)
        = ringExpChar 𝓀[K] ^ n * ValuativeExtension.ramificationIdx K L *
            ValuativeExtension.inertiaDeg K L * Nat.card (extensions K L) := by ring
      _ = Module.finrank K L := hn.symm
      _ = ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L := hef.symm
  have hpg : ringExpChar 𝓀[K] ^ n * Nat.card (extensions K L) = 1 :=
    Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hg1 : Nat.card (extensions K L) = 1 := Nat.eq_one_of_mul_eq_one_left hpg
  have hsub : Subsingleton (extensions K L) :=
    (Nat.card_eq_one_iff_unique.mp hg1).1
  have hdef : IsDefectlessIn K L := by
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L]
    exact hef
  exact ⟨hdef, hsub⟩

end Corollary1120

end ValuativeRel
