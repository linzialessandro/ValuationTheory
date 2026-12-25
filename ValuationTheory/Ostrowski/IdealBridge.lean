/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory
public import ValuationTheory.Conjugacy
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Ideal-theoretic bridge: localization at the center, Lemma 6.58, and `inertiaDeg`

For an algebraic field extension `L/K` and a valuation subring `A` of `K` (of arbitrary rank), this
file connects valuation subrings of `L` lying over `A` to prime ideals of `R = integralClosure A L`
lying over `IsLocalRing.maximalIdeal A`:

* `ValuationSubring.isLocalization_atPrime_idealOfLyingOver` : every `B ∈ A.lyingOver L` is the
  localization of `R` at its center `idealOfLyingOver B` (consequence of Kuhlmann, Lemma 6.50).
* `ValuationSubring.lyingOverEquivPrimesOver` : bijection between `A.lyingOver L` and
  `(IsLocalRing.maximalIdeal A).primesOver R` (Kuhlmann, Lemma 6.58).
* `ValuativeExtension.inertiaDeg_eq_ideal_inertiaDeg` : for any algebraic valuative extension
  `L/K` of arbitrary rank, `ValuativeExtension.inertiaDeg K L` coincides with
  `(idealOfLyingOver B).inertiaDeg A`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6, Lemmas 6.50 and 6.58.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuationSubring

section Localization

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Inclusion of `integralClosure A L` into a valuation subring `B` of `L` lying over `A`. -/
@[instance_reducible]
def algebraIntegralClosureOfLyingOver {A : ValuationSubring K} (B : A.lyingOver L) :
    Algebra (integralClosure A L) (B : ValuationSubring L) :=
  (((integralClosure A L).val : integralClosure A L →+* L).codRestrict (B : ValuationSubring L)
    fun r ↦ mem_of_isIntegral (mem_lyingOver.mp B.2).ge
      ((mem_integralClosure_iff _ _).mp r.2)).toAlgebra

/-- For an algebraic extension `L/K` and `B` lying over `A`, `B` is the localization of
`integralClosure A L` at its center `idealOfLyingOver B`
(consequence of [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.50). -/
theorem isLocalization_atPrime_idealOfLyingOver [Algebra.IsAlgebraic K L]
    {A : ValuationSubring K} (B : A.lyingOver L) :
    letI := algebraIntegralClosureOfLyingOver B
    haveI : (idealOfLyingOver B).IsPrime := (isMaximal_idealOfLyingOver B).isPrime
    IsLocalization.AtPrime (B : ValuationSubring L) (idealOfLyingOver B) := by
  let := algebraIntegralClosureOfLyingOver B
  have : (idealOfLyingOver B).IsPrime := (isMaximal_idealOfLyingOver B).isPrime
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    change IsUnit (⟨(s : L), _⟩ : (B : ValuationSubring L))
    by_contra hnu
    have hmem : (s : L) ∈ (B : ValuationSubring L).nonunits := by
      have h1 : (⟨(s : L), mem_of_isIntegral (mem_lyingOver.mp B.2).ge
          ((mem_integralClosure_iff _ _).mp s.2)⟩ : (B : ValuationSubring L)) ∈
          IsLocalRing.maximalIdeal (B : ValuationSubring L) := hnu
      exact ValuationSubring.coe_mem_nonunits_iff.mpr h1
    exact hs ((mem_idealOfLyingOver_iff B).mpr hmem)
  · intro x
    obtain ⟨r, s, hr, hs, hsB, hxs⟩ := exists_isIntegral_mul_eq B.2 x.2
    have hrR : r ∈ integralClosure A L := (mem_integralClosure_iff A L).mpr hr
    have hsR : s ∈ integralClosure A L := (mem_integralClosure_iff A L).mpr hs
    have hsP : (⟨s, hsR⟩ : integralClosure A L) ∈ (idealOfLyingOver B).primeCompl := fun hmem ↦
      hsB ((mem_idealOfLyingOver_iff B).mp hmem)
    exact ⟨(⟨r, hrR⟩, ⟨⟨s, hsR⟩, hsP⟩), Subtype.ext hxs⟩
  · intro a b hab
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext (congrArg (fun x : (B : ValuationSubring L) ↦ (x : L)) hab)

/-- **Kuhlmann, Lemma 6.58**: for an algebraic extension `L/K` and a valuation subring `A` of `K`,
the valuation subrings of `L` lying over `A` correspond bijectively via `idealOfLyingOver` to the
prime ideals of `integralClosure A L` lying over `IsLocalRing.maximalIdeal A`. -/
noncomputable def lyingOverEquivPrimesOver [Algebra.IsAlgebraic K L] (A : ValuationSubring K) :
    A.lyingOver L ≃ (IsLocalRing.maximalIdeal A).primesOver (integralClosure A L) := by
  refine Equiv.ofBijective
    (fun B ↦ ⟨idealOfLyingOver B, (isMaximal_idealOfLyingOver B).isPrime,
      ⟨(under_idealOfLyingOver B).symm⟩⟩)
    ⟨?_, ?_⟩
  · intro B₁ B₂ h
    exact idealOfLyingOver_injective A (congrArg Subtype.val h)
  · rintro ⟨q, hq_prime, hq_over⟩
    let R := integralClosure A L
    let Rq := Localization.AtPrime q
    have hq_nz : ∀ s : q.primeCompl, IsUnit (R.val s.1) := fun s ↦ by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 ?_
      have hs0 : s.1 = 0 := Subtype.ext h0
      rw [hs0]
      exact q.zero_mem
    let g : Rq →+* L := IsLocalization.lift (M := q.primeCompl) (g := R.val) hq_nz
    obtain ⟨B, hBg, hBlocal⟩ := IsLocalRing.exists_factor_valuationRing g
    have hB_over_A : B ∈ A.lyingOver L := by
      rw [mem_lyingOver]
      apply ValuationSubring.toLocalSubring_injective
      symm
      apply A.isMax_toLocalSubring.eq_of_le
      have hincl : A.toSubring ≤ (B.comap (algebraMap K L)).toSubring := fun a ha ↦ by
        have h1 : g (algebraMap R Rq (algebraMap A R ⟨a, ha⟩)) = algebraMap K L a := by
          have hlift : g (algebraMap R Rq (algebraMap A R ⟨a, ha⟩)) =
              R.val (algebraMap A R ⟨a, ha⟩) :=
            IsLocalization.lift_eq (S := Rq) hq_nz (algebraMap A R ⟨a, ha⟩)
          exact hlift.trans (IsScalarTower.algebraMap_apply A K L ⟨a, ha⟩)
        have hmem : g (algebraMap R Rq (algebraMap A R ⟨a, ha⟩)) ∈ B := hBg _
        rwa [h1] at hmem
      refine ⟨hincl, ⟨fun a ha ↦ ?_⟩⟩
      change IsUnit a
      by_contra hnu
      have ha_m : a ∈ IsLocalRing.maximalIdeal A := hnu
      have ha_q : algebraMap A R a ∈ q := by
        rw [hq_over.over] at ha_m
        exact ha_m
      have ha_mRq : algebraMap R Rq (algebraMap A R a) ∈ IsLocalRing.maximalIdeal Rq := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ ha_q
      have hunit_B : IsUnit (⟨g (algebraMap R Rq (algebraMap A R a)), hBg _⟩ : B) := by
        have h1 : g (algebraMap R Rq (algebraMap A R a)) = algebraMap K L a.1 := by
          have hlift : g (algebraMap R Rq (algebraMap A R a)) = R.val (algebraMap A R a) :=
            IsLocalization.lift_eq (S := Rq) hq_nz (algebraMap A R a)
          exact hlift.trans (IsScalarTower.algebraMap_apply A K L a)
        let liftAB : (B.comap (algebraMap K L)).toSubring →+* B.toSubring :=
          ((algebraMap K L).comp (B.comap (algebraMap K L)).toSubring.subtype).codRestrict
            B.toSubring fun y ↦ y.2
        have hu := ha.map liftAB
        convert hu using 1
        exact Subtype.ext h1
      exact ha_mRq (hBlocal.map_nonunit _ hunit_B)
    refine ⟨⟨B, hB_over_A⟩, Subtype.ext ?_⟩
    have hq_max : q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) q
        (by rw [← hq_over.over]; exact IsLocalRing.maximalIdeal.isMaximal A)
    have hq_le : q ≤ idealOfLyingOver ⟨B, hB_over_A⟩ := by
      intro r hr
      rw [mem_idealOfLyingOver_iff]
      have hrB : (r : L) ∈ B := mem_of_isIntegral (mem_lyingOver.mp hB_over_A).ge
        ((mem_integralClosure_iff _ _).mp r.2)
      rw [show (r : L) = ((⟨(r : L), hrB⟩ : B) : L) from rfl, ValuationSubring.coe_mem_nonunits_iff]
      intro hu
      have hr_mRq : algebraMap R Rq r ∈ IsLocalRing.maximalIdeal Rq := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hr
      have hunit_B : IsUnit (⟨g (algebraMap R Rq r), hBg _⟩ : B) := by
        have h1 : g (algebraMap R Rq r) = r.1 := IsLocalization.lift_eq _ r
        convert hu using 1
        exact Subtype.ext h1
      exact hr_mRq (hBlocal.map_nonunit _ hunit_B)
    exact (hq_max.eq_of_le (isMaximal_idealOfLyingOver ⟨B, hB_over_A⟩).ne_top hq_le).symm

@[simp]
theorem coe_lyingOverEquivPrimesOver_apply [Algebra.IsAlgebraic K L] (A : ValuationSubring K)
    (B : A.lyingOver L) :
    (lyingOverEquivPrimesOver A B : Ideal (integralClosure A L)) = idealOfLyingOver B :=
  rfl

end Localization

end ValuationSubring

namespace ValuativeExtension

section Bridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K] [ValuativeRel L]
  [ValuativeExtension K L]

/-- The canonical ring isomorphism between `𝒪[K]` (`ValuativeRel.integer K`) and
`(ValuativeRel.valuation K).valuationSubring`. -/
noncomputable def integerEquivValuationSubring (F : Type*) [Field F] [ValuativeRel F] :
    𝒪[F] ≃+* (ValuativeRel.valuation F).valuationSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Bridge lemma for the inertia degree: for any algebraic valuative field extension `L/K`
(of arbitrary rank), `ValuativeExtension.inertiaDeg K L` equals `Ideal.inertiaDeg` of the center
`idealOfLyingOver B` on `integralClosure A L`. -/
theorem inertiaDeg_eq_ideal_inertiaDeg [Algebra.IsAlgebraic K L] :
    let A := (ValuativeRel.valuation K).valuationSubring
    let B : A.lyingOver L :=
      ⟨(ValuativeRel.valuation L).valuationSubring,
        (iff_comap_valuationSubring_eq K L).mp inferInstance⟩
    inertiaDeg K L = (ValuationSubring.idealOfLyingOver B).inertiaDeg A := by
  intro A B
  change Module.finrank 𝓀[K] 𝓀[L] = (ValuationSubring.idealOfLyingOver B).inertiaDeg A
  let R := integralClosure A L
  let p := IsLocalRing.maximalIdeal A
  let q := ValuationSubring.idealOfLyingOver B
  have : q.IsPrime := (ValuationSubring.isMaximal_idealOfLyingOver B).isPrime
  have : q.LiesOver p := ⟨(ValuationSubring.under_idealOfLyingOver B).symm⟩
  let : Algebra R (B : ValuationSubring L) := ValuationSubring.algebraIntegralClosureOfLyingOver B
  have : IsLocalization.AtPrime (B : ValuationSubring L) q :=
    ValuationSubring.isLocalization_atPrime_idealOfLyingOver B
  let eB : Localization.AtPrime q ≃ₐ[R] (B : ValuationSubring L) :=
    IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (B : ValuationSubring L)
  let eA : A ≃+* Localization.AtPrime p :=
    RingEquiv.ofBijective (algebraMap A (Localization.AtPrime p))
      ⟨IsLocalization.injective _ fun x hx ↦ mem_nonZeroDivisors_iff_ne_zero.mpr
        fun h0 ↦ (Ideal.mem_primeCompl_iff.mp hx) (h0 ▸ p.zero_mem),
       fun x ↦ by
         obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj p.primeCompl x
         have hs : IsUnit (s : A) := by
           have hs2 : (s : A) ∉ IsLocalRing.maximalIdeal A := s.2
           exact not_not.mp hs2
         refine ⟨a * ↑hs.unit⁻¹, ?_⟩
         rw [map_mul, ← hxs, mul_assoc, ← map_mul, hs.mul_val_inv, map_one, mul_one]⟩
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  rw [Ideal.inertiaDeg_eq p q]
  let iK : 𝓀[K] ≃+* p.ResidueField :=
    (IsLocalRing.ResidueField.mapEquiv (integerEquivValuationSubring K)).trans
      (IsLocalRing.ResidueField.mapEquiv eA)
  let iL : 𝓀[L] ≃+* q.ResidueField :=
    (IsLocalRing.ResidueField.mapEquiv (integerEquivValuationSubring L)).trans
      (IsLocalRing.ResidueField.mapEquiv eB.symm.toRingEquiv)
  refine Algebra.finrank_eq_of_equiv_equiv iK iL ?_
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  simp only [RingHom.comp_apply, iK, iL]
  change algebraMap p.ResidueField q.ResidueField
      (IsLocalRing.residue (Localization.AtPrime p) (algebraMap A (Localization.AtPrime p)
        (integerEquivValuationSubring K a))) =
    IsLocalRing.residue (Localization.AtPrime q)
      (eB.symm (integerEquivValuationSubring L (algebraMap 𝒪[K] 𝒪[L] a)))
  rw [IsLocalRing.ResidueField.algebraMap_residue]
  congr 1
  apply eB.injective
  rw [eB.apply_symm_apply]
  have h1 : algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
      (algebraMap A (Localization.AtPrime p) (integerEquivValuationSubring K a)) =
      algebraMap R (Localization.AtPrime q)
        (algebraMap A R (integerEquivValuationSubring K a)) := by
    rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime q),
      IsScalarTower.algebraMap_apply A R (Localization.AtPrime q)]
  rw [h1, eB.commutes]
  apply Subtype.ext
  exact (IsScalarTower.algebraMap_apply A K L (integerEquivValuationSubring K a)).symm

end Bridge

end ValuativeExtension
