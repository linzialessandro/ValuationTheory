/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ostrowski.IdealBridge
public import ValuationTheory.Ostrowski.Sum
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Equality in Ostrowski's sum over a discrete valuation ring

Building on `ValuationTheory.Ostrowski.IdealBridge`, this file proves the DVR bridge lemma
for `ramificationIdx` and deduces equality in Ostrowski's sum from Mathlib's
`Ideal.sum_ramification_inertia_eq_finrank` whenever the base valuation ring is a DVR and its
integral closure in `L` is finite over it (in particular, for every finite separable extension over
a DVR).

## Main results

* `ValuativeExtension.ramificationIdx_eq_ideal_ramificationIdx` : when `A` and `B` are DVRs and
  `L/K` is algebraic, `ValuativeExtension.ramificationIdx K L` equals
  `(idealOfLyingOver B).ramificationIdx A`.
* `ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank`,
  `ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank_of_isSeparable`,
  `ValuativeRel.finsum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank` :
  equality `∑ w, e(w) * f(w) = [L : K]` when `(valuation K).valuationSubring` is a DVR and its
  integral closure in `L` is finite over it (automatic when `L/K` is separable).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.9.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section DVRBridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K] [ValuativeRel L]
  [ValuativeExtension K L]

/-- An element of `(ValuativeRel.valuation F).valuationSubring` is a unit if and only if its
canonical valuation equals `1`. -/
private theorem isUnit_valuationSubring_iff_val_eq_one {F : Type*} [Field F] [ValuativeRel F]
    (x : (ValuativeRel.valuation F).valuationSubring) :
    IsUnit x ↔ ValuativeRel.valuation F (x : F) = 1 := by
  have h1 : IsUnit x ↔ IsUnit ((integerEquivValuationSubring F).symm x) :=
    ⟨fun h ↦ h.map (integerEquivValuationSubring F).symm.toRingHom,
     fun h ↦ by simpa using h.map (integerEquivValuationSubring F).toRingHom⟩
  rw [h1]
  exact (Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_iff_valuation_eq_one

/-- For a DVR `A = (valuation K).valuationSubring` with uniformizer `ϖ`, the valuation of `ϖ`
generates the unit group `(ValueGroupWithZero K)ˣ`, which is infinite cyclic
(`≃* Multiplicative ℤ`). -/
private theorem exists_mulEquiv_valueGroupWithZero_units (F : Type*) [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing (ValuativeRel.valuation F).valuationSubring]
    {ϖ : (ValuativeRel.valuation F).valuationSubring} (hϖ : Irreducible ϖ) :
    let vϖ : (ValuativeRel.ValueGroupWithZero F)ˣ :=
      Units.mk0 (ValuativeRel.valuation F (ϖ : F))
        ((ValuativeRel.valuation F).ne_zero_iff.mpr
          (fun h ↦ hϖ.ne_zero (Subtype.ext h)))
    ∃ e : Multiplicative ℤ ≃* (ValuativeRel.ValueGroupWithZero F)ˣ,
      e (Multiplicative.ofAdd (1 : ℤ)) = vϖ := by
  intro vϖ
  have hϖ_ne : (ϖ : F) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hvϖ_lt : ValuativeRel.valuation F (ϖ : F) < 1 :=
    lt_of_le_of_ne ϖ.2 fun heq ↦
      hϖ.not_isUnit ((isUnit_valuationSubring_iff_val_eq_one ϖ).mpr heq)
  let φ : Multiplicative ℤ →* (ValuativeRel.ValueGroupWithZero F)ˣ :=
    zpowersHom (ValuativeRel.ValueGroupWithZero F)ˣ vϖ
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    change vϖ ^ (Multiplicative.toAdd x) = 1 at hx
    have hval : (ValuativeRel.valuation F (ϖ : F)) ^ (Multiplicative.toAdd x) = 1 := by
      simpa [vϖ] using congrArg Units.val hx
    have hzero : Multiplicative.toAdd x = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : (0 : ℤ) < -Multiplicative.toAdd x := neg_pos.mpr hlt
        have h1 : (ValuativeRel.valuation F (ϖ : F)) ^ (-Multiplicative.toAdd x) < 1 := by
          lift -Multiplicative.toAdd x to ℕ using hpos.le with n hn
          have hn0 : n ≠ 0 := by omega
          simpa using pow_lt_one₀ zero_le hvϖ_lt hn0
        rw [zpow_neg, hval, inv_one] at h1
        exact lt_irrefl 1 h1
      · lift Multiplicative.toAdd x to ℕ using hgt.le with n hn
        have hn0 : n ≠ 0 := by omega
        have h1 : (ValuativeRel.valuation F (ϖ : F)) ^ n < 1 :=
          pow_lt_one₀ zero_le hvϖ_lt hn0
        exact h1.ne (by simpa using hval)
    exact Multiplicative.toAdd.injective hzero
  have hφ_surj : Function.Surjective φ := by
    intro γ
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := F)
      (γ : ValuativeRel.ValueGroupWithZero F)
    have hx0 : x ≠ 0 := fun h0 ↦ γ.ne_zero (by simpa [h0] using hx.symm)
    rcases (ValuativeRel.valuation F).valuationSubring.mem_or_inv_mem x with hxA | hxA
    · have hxA0 : (⟨x, hxA⟩ : (ValuativeRel.valuation F).valuationSubring) ≠ 0 :=
        fun h ↦ hx0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxA0 hϖ
      refine ⟨Multiplicative.ofAdd (n : ℤ), Units.ext ?_⟩
      change ((vϖ ^ (n : ℤ) : (ValuativeRel.ValueGroupWithZero F)ˣ) :
        ValuativeRel.ValueGroupWithZero F) = (γ : _)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← hx, zpow_natCast]
      have hval_u := (isUnit_valuationSubring_iff_val_eq_one u.1).mp u.isUnit
      have hx_eq : x = (u.1 : F) * (ϖ : F) ^ n := by simpa using congrArg Subtype.val hu
      rw [hx_eq, map_mul, map_pow, hval_u, one_mul]
    · have hxA0 : (⟨x⁻¹, hxA⟩ : (ValuativeRel.valuation F).valuationSubring) ≠ 0 :=
        fun h ↦ inv_ne_zero hx0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxA0 hϖ
      refine ⟨Multiplicative.ofAdd (-(n : ℤ)), Units.ext ?_⟩
      change ((vϖ ^ (-(n : ℤ)) : (ValuativeRel.ValueGroupWithZero F)ˣ) :
        ValuativeRel.ValueGroupWithZero F) = (γ : _)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← hx, zpow_neg, zpow_natCast]
      have hval_u := (isUnit_valuationSubring_iff_val_eq_one u.1).mp u.isUnit
      have hx_eq : x⁻¹ = (u.1 : F) * (ϖ : F) ^ n := by simpa using congrArg Subtype.val hu
      have hval_inv : (ValuativeRel.valuation F x)⁻¹ = (ValuativeRel.valuation F (ϖ : F)) ^ n := by
        rw [← map_inv₀, hx_eq, map_mul, map_pow, hval_u, one_mul]
      rw [← hval_inv, inv_inv]
  refine ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, ?_⟩
  change vϖ ^ (1 : ℤ) = vϖ
  exact zpow_one vϖ

/-- Bridge lemma for the ramification index in the DVR case: when
`A = (valuation K).valuationSubring` and `B = (valuation L).valuationSubring` are DVRs and `L/K`
is algebraic, `ramificationIdx K L` equals `(idealOfLyingOver B).ramificationIdx A`. -/
theorem ramificationIdx_eq_ideal_ramificationIdx [Algebra.IsAlgebraic K L]
    [IsDiscreteValuationRing (ValuativeRel.valuation K).valuationSubring]
    [IsDiscreteValuationRing (ValuativeRel.valuation L).valuationSubring] :
    let A := (ValuativeRel.valuation K).valuationSubring
    let B : A.lyingOver L :=
      ⟨(ValuativeRel.valuation L).valuationSubring,
        (iff_comap_valuationSubring_eq K L).mp inferInstance⟩
    ramificationIdx K L = (ValuationSubring.idealOfLyingOver B).ramificationIdx A := by
  intro A B
  let R := integralClosure A L
  let p := IsLocalRing.maximalIdeal A
  let q := ValuationSubring.idealOfLyingOver B
  have : q.IsPrime := (ValuationSubring.isMaximal_idealOfLyingOver B).isPrime
  have : q.LiesOver p := ⟨(ValuationSubring.under_idealOfLyingOver B).symm⟩
  let : Algebra R (B : ValuationSubring L) := ValuationSubring.algebraIntegralClosureOfLyingOver B
  have : IsLocalization.AtPrime (B : ValuationSubring L) q :=
    ValuationSubring.isLocalization_atPrime_idealOfLyingOver B
  let : Algebra A (B : ValuationSubring L) :=
    ((algebraMap R (B : ValuationSubring L)).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R (B : ValuationSubring L) := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨πK, hπK⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨πL, hπL⟩ := IsDiscreteValuationRing.exists_irreducible (B : ValuationSubring L)
  have hπK_ne : algebraMap A (B : ValuationSubring L) πK ≠ 0 := by
    intro h0
    have h1 : algebraMap K L (πK : K) = 0 := congrArg Subtype.val h0
    exact hπK.ne_zero (Subtype.ext ((map_eq_zero_iff _ (algebraMap K L).injective).mp h1))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπK_ne hπL
  have hideal_eq :
      p.map (algebraMap A (B : ValuationSubring L)) =
        IsLocalRing.maximalIdeal (B : ValuationSubring L) ^ n := by
    rw [show p = IsLocalRing.maximalIdeal A from rfl,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πK).mp hπK,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πL).mp hπL,
      Ideal.map_span, Set.image_singleton, hu, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_left_unit u.isUnit]
  have hideal_ram : q.ramificationIdx A = n := by
    rw [Ideal.ramificationIdx_def, ← Ideal.over_def q p]
    let eB : Localization.AtPrime q ≃ₐ[R] (B : ValuationSubring L) :=
      IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (B : ValuationSubring L)
    have hmap_eq : (p.map (algebraMap A (Localization.AtPrime q))).map
        (eB.toRingEquiv : Localization.AtPrime q →+* (B : ValuationSubring L)) =
        p.map (algebraMap A (B : ValuationSubring L)) := by
      rw [Ideal.map_map]
      congr 1
      ext a
      exact congrArg Subtype.val <| by
        change eB (algebraMap A (Localization.AtPrime q) a) =
          algebraMap A (B : ValuationSubring L) a
        rw [IsScalarTower.algebraMap_apply A R (Localization.AtPrime q), eB.commutes]
        rfl
    let eQuot : (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q))) ≃+*
        ((B : ValuationSubring L) ⧸ p.map (algebraMap A (B : ValuationSubring L))) :=
      Ideal.quotientEquiv _ _ eB.toRingEquiv hmap_eq.symm
    have : RingHomSurjective eB.toRingHom := ⟨eB.surjective⟩
    let f : (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q))) →ₛₗ[
          eB.toRingHom]
        ((B : ValuationSubring L) ⧸ p.map (algebraMap A (B : ValuationSubring L))) :=
      { toAddHom := eQuot.toAddEquiv.toAddHom
        map_smul' := fun r x ↦ map_mul eQuot (Ideal.Quotient.mk _ r) x }
    have hlen : Module.length (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q))) =
        Module.length (B : ValuationSubring L)
          ((B : ValuationSubring L) ⧸ p.map (algebraMap A (B : ValuationSubring L))) := by
      rw [Module.length, Module.length, WithBot.unbot_inj,
        Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f eQuot.bijective)]
    rw [hlen, hideal_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := (B : ValuationSubring L)) n,
      ENat.toNat_natCast]
  rw [hideal_ram]
  obtain ⟨eK, heK⟩ := exists_mulEquiv_valueGroupWithZero_units K hπK
  obtain ⟨eL, heL⟩ := exists_mulEquiv_valueGroupWithZero_units L hπL
  let H := (Units.map (mapValueGroupWithZero K L).toMonoidHom).range
  have hmap_πK : Units.map (mapValueGroupWithZero K L).toMonoidHom
      (eK (Multiplicative.ofAdd (1 : ℤ))) = (eL (Multiplicative.ofAdd (1 : ℤ))) ^ n := by
    rw [heK, heL]
    apply Units.ext
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, Units.val_mk0]
    change mapValueGroupWithZero K L (ValuativeRel.valuation K (πK : K)) = _
    rw [mapValueGroupWithZero_valuation]
    have hcoe : algebraMap K L (πK : K) = (u.1 : L) * (πL : L) ^ n := congrArg Subtype.val hu
    have hval_u := (isUnit_valuationSubring_iff_val_eq_one u.1).mp u.isUnit
    rw [hcoe, map_mul, map_pow, hval_u, one_mul]
  have hcomap_H : Subgroup.comap eL.toMonoidHom H =
      Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ)) := by
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨k, rfl⟩ := eK.surjective γ
      refine ⟨Multiplicative.toAdd k, ?_⟩
      apply eL.injective
      change eL ((Multiplicative.ofAdd (n : ℤ)) ^ (Multiplicative.toAdd k)) = eL x
      have hγ' : Units.map (mapValueGroupWithZero K L).toMonoidHom (eK k) = eL x := hγ
      rw [← hγ']
      have hk : k = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd k) := by
        apply Multiplicative.toAdd.injective
        simp
      conv_rhs => rw [hk, map_zpow, map_zpow, hmap_πK]
      rw [← zpow_natCast, ← zpow_mul, ← map_zpow eL]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [mul_comm]
    · rintro ⟨m, rfl⟩
      refine ⟨eK ((Multiplicative.ofAdd (1 : ℤ)) ^ m), ?_⟩
      rw [map_zpow, map_zpow, hmap_πK, ← zpow_natCast, ← zpow_mul]
      change eL (Multiplicative.ofAdd (1 : ℤ)) ^ ((n : ℤ) * m) =
        eL ((Multiplicative.ofAdd (n : ℤ)) ^ m)
      rw [← map_zpow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [mul_comm]
  rw [ramificationIdx,
    ← Subgroup.index_comap_of_surjective H (f := eL.toMonoidHom) eL.surjective, hcomap_H]
  have hadd : (Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))).index =
      (AddSubgroup.zmultiples (n : ℤ)).index := rfl
  rw [hadd, Int.index_zmultiples]
  exact Int.natAbs_natCast n

end DVRBridge

end ValuativeExtension

namespace ValuativeRel

section Equality

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [ValuativeRel K]

/-- **Ostrowski equality over a DVR**: if `(valuation K).valuationSubring` is a discrete valuation
ring and its integral closure in `L` is finite over it, then equality holds in Ostrowski's sum:
`∑ w : extensions K L, e(L/K, w) * f(L/K, w) = [L : K]`.

Proved by bridging to Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank
    [IsDiscreteValuationRing (valuation K).valuationSubring]
    [Module.Finite (valuation K).valuationSubring
      (integralClosure (valuation K).valuationSubring L)]
    [Fintype (extensions K L)] :
    ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
      Module.finrank K L := by
  let A := (valuation K).valuationSubring
  let R := integralClosure A L
  let p := IsLocalRing.maximalIdeal A
  have : IsNoetherianRing R :=
    isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A R)
  have : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension K L
  have : Module.Flat A R :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := A) (M := R)).mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  let eqv : extensions K L ≃ p.primesOver R :=
    (extensionsEquivLyingOver K L).trans (ValuationSubring.lyingOverEquivPrimesOver A)
  let : Fintype (p.primesOver R) := Fintype.ofEquiv (extensions K L) eqv
  have hfin : Module.finrank A R = Module.finrank K L :=
    (IsFractionRing.finrank_eq A K R L).symm
  rw [← hfin, ← Ideal.sum_ramification_inertia_eq_finrank p R]
  refine Fintype.sum_equiv eqv _ _ fun w ↦ ?_
  let := w.1
  have : ValuativeExtension K L := w.2
  let B : A.lyingOver L := extensionsEquivLyingOver K L w
  have : (ValuationSubring.idealOfLyingOver B).IsPrime :=
    (ValuationSubring.isMaximal_idealOfLyingOver B).isPrime
  let : Algebra R (B : ValuationSubring L) := ValuationSubring.algebraIntegralClosureOfLyingOver B
  have hloc :
      IsLocalization.AtPrime (B : ValuationSubring L) (ValuationSubring.idealOfLyingOver B) :=
    ValuationSubring.isLocalization_atPrime_idealOfLyingOver B
  have : IsNoetherianRing (B : ValuationSubring L) :=
    IsLocalization.isNoetherianRing (ValuationSubring.idealOfLyingOver B).primeCompl
      (B : ValuationSubring L) inferInstance
  have : IsPrincipalIdealRing (valuation L).valuationSubring :=
    inferInstanceAs (IsPrincipalIdealRing (B : ValuationSubring L))
  have hnotfield : IsLocalRing.maximalIdeal (valuation L).valuationSubring ≠ ⊥ := by
    obtain ⟨πK, hπK⟩ := IsDiscreteValuationRing.exists_irreducible A
    intro hbot
    have hmem : algebraMap K L (πK : K) ∈ (B : ValuationSubring L).nonunits :=
      (ValuationSubring.algebraMap_mem_nonunits_iff B.2).mpr
        (ValuationSubring.coe_mem_nonunits_iff.mpr hπK.not_isUnit)
    have hm : (⟨algebraMap K L (πK : K), (B : ValuationSubring L).nonunits_subset hmem⟩ :
        (valuation L).valuationSubring) ∈ IsLocalRing.maximalIdeal (valuation L).valuationSubring :=
      ValuationSubring.coe_mem_nonunits_iff.mp hmem
    have h0_sub : (⟨algebraMap K L (πK : K), (B : ValuationSubring L).nonunits_subset hmem⟩ :
        (valuation L).valuationSubring) = 0 := Ideal.mem_bot.mp (hbot ▸ hm)
    have h0 : algebraMap K L (πK : K) = 0 := congrArg Subtype.val h0_sub
    exact hπK.ne_zero (Subtype.ext ((map_eq_zero_iff _ (algebraMap K L).injective).mp h0))
  have : IsDiscreteValuationRing (valuation L).valuationSubring := ⟨hnotfield⟩
  have he := ValuativeExtension.ramificationIdx_eq_ideal_ramificationIdx (K := K) (L := L)
  have hf := ValuativeExtension.inertiaDeg_eq_ideal_inertiaDeg (K := K) (L := L)
  exact congrArg₂ (· * ·) he hf

/-- **Ostrowski equality over a DVR (separable case)**: for a finite separable extension `L/K`
over a field `K` whose valuation ring `(valuation K).valuationSubring` is a DVR, finiteness of the
integral closure is automatic (`IsIntegralClosure.finite`) and
`∑ w : extensions K L, e(L/K, w) * f(L/K, w) = [L : K]`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank_of_isSeparable
    [Algebra.IsSeparable K L] [IsDiscreteValuationRing (valuation K).valuationSubring]
    [Fintype (extensions K L)] :
    ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
      Module.finrank K L := by
  have : Module.Finite (valuation K).valuationSubring
      (integralClosure (valuation K).valuationSubring L) :=
    IsIntegralClosure.finite (valuation K).valuationSubring K L _
  exact sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank K L

/-- `Fintype`-free `finsum` form of Ostrowski's equality over a DVR. -/
theorem finsum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank
    [IsDiscreteValuationRing (valuation K).valuationSubring]
    [Module.Finite (valuation K).valuationSubring
      (integralClosure (valuation K).valuationSubring L)] :
    ∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
      Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [finsum_eq_sum_of_fintype]
  exact sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank K L

end Equality

end ValuativeRel
