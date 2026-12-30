/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_26Closed

/-!
# Separable-algebraic closedness in Lemma 14.26

If `K0` is separable-algebraically closed in an immediate extension `M`,
and `K/K0` is finite and defectless, then `K` is separable-algebraically
closed in the compositum of `M` and `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Lemma 14.26.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K0 : Type u} [Field K0]

/-- If `K0` is henselian and `K/K0` is a finite defectless intermediate extension of
`AlgebraicClosure K0`, then every subextension `L ≤ K` is also defectless over `K0`.
(Kuhlmann, Lemma 14.26) -/
theorem isDefectlessIn_of_le
    [ValuativeRel K0] [IsHenselian K0]
    {L K : IntermediateField K0 (AlgebraicClosure K0)} [FiniteDimensional K0 K]
    (hLK : L ≤ K)
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K) :
    letI := absoluteValuativeRel K0
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K0))
    IsDefectlessIn K0 L := by
  let := absoluteValuativeRel K0
  have := absoluteValuativeExtension K0
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K0))
  let := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
  have := valuativeExtension_of_intermediateField L
  have := valuativeExtension_of_intermediateField K
  let : Algebra L K := (IntermediateField.inclusion hLK).toRingHom.toAlgebra
  have : IsScalarTower K0 L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension L K := valExtOfLe hLK
  have : FiniteDimensional K0 L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hLK).toLinearMap
      fun _ _ h ↦ (IntermediateField.inclusion hLK).injective h
  have : FiniteDimensional L K := FiniteDimensional.right K0 L K
  have : Subsingleton (extensions K0 K) := IsHenselian.subsingleton_extensions
  have : Subsingleton (extensions K0 L) := IsHenselian.subsingleton_extensions
  have h1 : ramificationIdx K0 L * inertiaDeg K0 L ≤ Module.finrank K0 L :=
    ramificationIdx_mul_inertiaDeg_le_finrank
  have h2 : ramificationIdx L K * inertiaDeg L K ≤ Module.finrank L K :=
    ramificationIdx_mul_inertiaDeg_le_finrank
  have he : ramificationIdx K0 L * ramificationIdx L K = ramificationIdx K0 K :=
    ramificationIdx_mul_ramificationIdx
  have hf : inertiaDeg K0 L * inertiaDeg L K = inertiaDeg K0 K :=
    inertiaDeg_mul_inertiaDeg
  have hd : Module.finrank K0 L * Module.finrank L K = Module.finrank K0 K :=
    Module.finrank_mul_finrank K0 L K
  have hef : ramificationIdx K0 K * inertiaDeg K0 K = Module.finrank K0 K :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := K0) (L := K)).mp hdef
  have hprod :
      (ramificationIdx K0 L * inertiaDeg K0 L) *
        (ramificationIdx L K * inertiaDeg L K) =
      Module.finrank K0 L * Module.finrank L K := by
    calc (ramificationIdx K0 L * inertiaDeg K0 L) *
            (ramificationIdx L K * inertiaDeg L K)
        = (ramificationIdx K0 L * ramificationIdx L K) *
            (inertiaDeg K0 L * inertiaDeg L K) := by ring
      _ = ramificationIdx K0 K * inertiaDeg K0 K := by rw [he, hf]
      _ = Module.finrank K0 K := hef
      _ = Module.finrank K0 L * Module.finrank L K := hd.symm
  have hge : Module.finrank K0 L ≤ ramificationIdx K0 L * inertiaDeg K0 L := by
    by_contra hlt
    push Not at hlt
    have h1' :
        (ramificationIdx K0 L * inertiaDeg K0 L) *
          (ramificationIdx L K * inertiaDeg L K) ≤
        (ramificationIdx K0 L * inertiaDeg K0 L) * Module.finrank L K :=
      Nat.mul_le_mul_left _ h2
    have h2' :
        (ramificationIdx K0 L * inertiaDeg K0 L) * Module.finrank L K <
        Module.finrank K0 L * Module.finrank L K :=
      Nat.mul_lt_mul_of_pos_right hlt Module.finrank_pos
    exact (lt_of_le_of_lt h1' h2').ne hprod
  exact (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
    (K := K0) (L := L)).mpr (le_antisymm h1 hge)

/-- **Kuhlmann, Lemma 14.26** (relative separable-algebraic closedness):
if `K0` is separable-algebraically closed in the immediate extension `M`,
and `K/K0` is finite defectless, then every element of the compositum
that is separable over `K0` already lies in the image of `K`. -/
theorem mem_image_of_isSeparable_of_mem_compositum
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (hclosed : ∀ y : M, IsSeparable K0 y → y ∈ Set.range (algebraMap K0 M))
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K)
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K)
    (hsep : IsSeparable K0 x) :
    ∃ y : K, algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) = x := by
  let Ks : IntermediateField K0 (AlgebraicClosure K0) :=
    (separableClosure K0 K).map K.val
  have hKs_le : Ks ≤ K := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  let eKs : separableClosure K0 K ≃ₐ[K0] Ks :=
    IntermediateField.equivMap (separableClosure K0 K) K.val
  have : FiniteDimensional K0 Ks := eKs.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable K0 Ks := AlgEquiv.Algebra.isSeparable eKs
  have hdef_Ks :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap Ks (AlgebraicClosure K0))
      IsDefectlessIn K0 Ks :=
    isDefectlessIn_of_le (K0 := K0) hKs_le hdef
  let Cs : IntermediateField M (AlgebraicClosure M) :=
    compositumInAlgClosure (K0 := K0) M Ks
  have hx_Cs : x ∈ Cs := by
    obtain ⟨q, hq⟩ := ExpChar.exists K0
    have : ExpChar K0 q := hq
    have : ExpChar (AlgebraicClosure M) q :=
      expChar_of_injective_algebraMap
        (algebraMap K0 (AlgebraicClosure M)).injective q
    have : ExpChar Cs q :=
      expChar_of_injective_algebraMap
        ((algebraMap M Cs).comp (algebraMap K0 M)).injective q
    have : ExpChar (separableClosure K0 K) q :=
      expChar_of_injective_algebraMap
        (algebraMap K0 (separableClosure K0 K)).injective q
    let S : IntermediateField M (AlgebraicClosure M) :=
      { carrier := {z | ∃ n : ℕ, z ^ q ^ n ∈ Cs}
        algebraMap_mem' := fun m ↦ ⟨0, by
          simp [Cs.algebraMap_mem m]⟩
        mul_mem' := by
          rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
          refine ⟨na + nb, ?_⟩
          rw [mul_pow]
          refine mul_mem ?_ ?_
          · rw [pow_add, pow_mul]
            exact pow_mem ha (q ^ nb)
          · rw [add_comm, pow_add, pow_mul]
            exact pow_mem hb (q ^ na)
        add_mem' := by
          rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
          refine ⟨na + nb, ?_⟩
          change iterateFrobenius (AlgebraicClosure M) q (na + nb) (a + b) ∈ Cs
          rw [map_add]
          refine add_mem ?_ ?_
          · change a ^ q ^ (na + nb) ∈ Cs
            rw [pow_add, pow_mul]
            exact pow_mem ha (q ^ nb)
          · change b ^ q ^ (na + nb) ∈ Cs
            rw [add_comm, pow_add, pow_mul]
            exact pow_mem hb (q ^ na)
        inv_mem' := by
          rintro a ⟨n, ha⟩
          refine ⟨n, ?_⟩
          rw [inv_pow]
          exact inv_mem ha }
    have hC_le_S : compositumInAlgClosure (K0 := K0) M K ≤ S := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨n, a, ha⟩ :=
        IsPurelyInseparable.pow_mem (separableClosure K0 K) q (⟨y, hy⟩ : K)
      refine ⟨n, ?_⟩
      have ha_Ks : ((a : K) : AlgebraicClosure K0) ∈ Ks :=
        ⟨(a : K), a.2, rfl⟩
      have hpow :
          (algClosureLift (K0 := K0) M y) ^ q ^ n =
            algClosureLift (K0 := K0) M ((a : K) : AlgebraicClosure K0) := by
        rw [← map_pow]
        congr 1
        have ha' : (a : K) = (⟨y, hy⟩ : K) ^ q ^ n := ha
        have ha_val := congrArg (fun z : K ↦ (z : AlgebraicClosure K0)) ha'
        simpa using ha_val.symm
      exact hpow ▸ lift_mem_compositumInAlgClosure (K0 := K0) M Ks ⟨_, ha_Ks⟩
    obtain ⟨n, hxpow⟩ := hC_le_S hx
    have hsep_Cs : IsSeparable Cs x :=
      IsSeparable.tower_top Cs (IsSeparable.tower_top M hsep)
    have hdeg : (minpoly Cs x).natSepDegree = 1 :=
      (minpoly.natSepDegree_eq_one_iff_pow_mem (F := Cs) (E := AlgebraicClosure M)
        (x := x) q).mpr ⟨n, ⟨x ^ q ^ n, hxpow⟩, rfl⟩
    rw [hsep_Cs.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdeg
    obtain ⟨y, hy⟩ := hdeg
    exact hy ▸ y.2
  obtain ⟨y, hy⟩ := mem_image_of_isSeparable_of_mem_compositum_of_isSeparable
    (K0 := K0) M himm hclosed Ks hdef_Ks hx_Cs hsep
  exact ⟨⟨(y : AlgebraicClosure K0), hKs_le y.2⟩, hy⟩


end ValuativeRel
