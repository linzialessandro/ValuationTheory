/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkNoQuadratic
public import ValuationTheory.Tame.KaplanskyRemarkA4Resolvent
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Galois group of `X⁴ + t X + t` is `A₄`

The splitting field of `X⁴ + t X + t` over `𝔽₄(t)` has degree `12` and embeds
into `S₄`, so its Galois group is the alternating group. This group has no
subgroup of index `2` and no normal subgroup of order `3`. These facts give the
linear disjointness used in the Kaplansky counterexample of Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance : DecidableEq (a4Poly.rootSet a4SplittingField) :=
  Classical.decEq _

/-- The Galois action on the four roots, as a group homomorphism. -/
noncomputable def a4GalRootHom :
    (a4SplittingField ≃ₐ[F4t] a4SplittingField) →*
      Equiv.Perm (a4Poly.rootSet a4SplittingField) where
  toFun := a4GalRootPerm
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

lemma a4GalRootHom_injective : Function.Injective a4GalRootHom :=
  a4GalRootPerm_injective

lemma card_rootSet_a4_nat :
    Nat.card (a4Poly.rootSet a4SplittingField) = 4 := by
  classical
  rw [Nat.card_eq_fintype_card, card_rootSet_a4]

lemma card_perm_rootSet_a4 :
    Nat.card (Equiv.Perm (a4Poly.rootSet a4SplittingField)) = 24 := by
  classical
  rw [Nat.card_perm, card_rootSet_a4_nat]
  decide

lemma card_gal_a4SplittingField :
    Nat.card (a4SplittingField ≃ₐ[F4t] a4SplittingField) = 12 := by
  rw [IsGalois.card_aut_eq_finrank, finrank_a4SplittingField]

lemma card_range_a4GalRootHom :
    Nat.card a4GalRootHom.range = 12 := by
  change Nat.card (Set.range a4GalRootHom) = 12
  rw [Nat.card_range_of_injective a4GalRootHom_injective,
    card_gal_a4SplittingField]

lemma index_range_a4GalRootHom :
    a4GalRootHom.range.index = 2 := by
  classical
  have hmul := Subgroup.card_mul_index a4GalRootHom.range
  rw [card_range_a4GalRootHom, card_perm_rootSet_a4] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (by omega)

/-- The image of the Galois group in `S₄` is the alternating group.
(Kuhlmann, §13.11) -/
lemma range_a4GalRootHom_eq_alternating :
    a4GalRootHom.range =
      alternatingGroup (a4Poly.rootSet a4SplittingField) := by
  classical
  exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two index_range_a4GalRootHom

lemma alternating_rootSet_no_index_two
    (H : Subgroup (alternatingGroup (a4Poly.rootSet a4SplittingField)))
    (hH : H.index = 2) : False := by
  classical
  have hcardα : Nat.card (a4Poly.rootSet a4SplittingField) = 4 :=
    card_rootSet_a4_nat
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hH
  let _ := hN
  have hcomm : commutator (alternatingGroup
      (a4Poly.rootSet a4SplittingField)) ≤ H := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    have hcard : Nat.card
        (alternatingGroup (a4Poly.rootSet a4SplittingField) ⧸ H) = 2 := by
      rw [← Subgroup.index_eq_card, hH]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic
        (alternatingGroup (a4Poly.rootSet a4SplittingField) ⧸ H) :=
      isCyclic_of_prime_card hcard
    infer_instance
  have hV : alternatingGroup.kleinFour
      (a4Poly.rootSet a4SplittingField) ≤ H := by
    rw [← alternatingGroup.kleinFour_eq_commutator hcardα] at hcomm
    exact hcomm
  have h4 : Nat.card (alternatingGroup.kleinFour
      (a4Poly.rootSet a4SplittingField)) = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four hcardα
  have hdiv : 4 ∣ Nat.card H := by
    rw [← h4]
    exact Subgroup.card_dvd_of_le hV
  have hHcard : Nat.card H = 6 := by
    have hmul := Subgroup.card_mul_index H
    rw [hH, alternatingGroup.card_of_card_eq_four hcardα] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by omega)
  rw [hHcard] at hdiv
  exact (by decide : ¬ 4 ∣ 6) hdiv

lemma alternating_rootSet_no_normal_card_three
    (N : Subgroup (alternatingGroup (a4Poly.rootSet a4SplittingField)))
    [N.Normal] (hcardN : Nat.card N = 3) : False := by
  classical
  let A4 := alternatingGroup (a4Poly.rootSet a4SplittingField)
  have hcardα : Nat.card (a4Poly.rootSet a4SplittingField) = 4 :=
    card_rootSet_a4_nat
  let V : Subgroup A4 := alternatingGroup.kleinFour _
  have hVcard : Nat.card V = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four hcardα
  have hVnorm : V.Normal := alternatingGroup.normal_kleinFour hcardα
  have hinter : N ⊓ V = ⊥ := by
    have hdivN : Nat.card ↥(N ⊓ V) ∣ 3 := by
      rw [← hcardN]
      exact Subgroup.card_dvd_of_le inf_le_left
    have hdivV : Nat.card ↥(N ⊓ V) ∣ 4 := by
      rw [← hVcard]
      exact Subgroup.card_dvd_of_le inf_le_right
    exact Subgroup.card_eq_one.1
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4) hdivN hdivV)
  have hcommNV : ∀ n ∈ N, ∀ v ∈ V, n * v = v * n := by
    intro n hn v hv
    have hmemN : n * v * n⁻¹ * v⁻¹ ∈ N := by
      have hconj : v * n⁻¹ * v⁻¹ ∈ N :=
        ‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) v
      have heq : n * v * n⁻¹ * v⁻¹ = n * (v * n⁻¹ * v⁻¹) := by group
      rw [heq]
      exact N.mul_mem hn hconj
    have hmemV : n * v * n⁻¹ * v⁻¹ ∈ V := by
      have hconj : n * v * n⁻¹ ∈ V := hVnorm.conj_mem v hv n
      have heq : n * v * n⁻¹ * v⁻¹ = (n * v * n⁻¹) * v⁻¹ := by group
      rw [heq]
      exact V.mul_mem hconj (V.inv_mem hv)
    have hone : n * v * n⁻¹ * v⁻¹ = 1 := by
      have hmem : n * v * n⁻¹ * v⁻¹ ∈ N ⊓ V := ⟨hmemN, hmemV⟩
      have : n * v * n⁻¹ * v⁻¹ ∈ (⊥ : Subgroup A4) := by
        rwa [hinter] at hmem
      simpa using this
    calc n * v
        = n * v * n⁻¹ * v⁻¹ * (v * n) := by group
      _ = v * n := by rw [hone, one_mul]
  let f : N × V → A4 := fun p ↦ (p.1 : A4) * (p.2 : A4)
  have hinj : Function.Injective f := by
    intro p q hpq
    let n1 : A4 := p.1
    let n2 : A4 := q.1
    let v1 : A4 := p.2
    let v2 : A4 := q.2
    have hmul : n1 * v1 = n2 * v2 := hpq
    have hcross : n2⁻¹ * n1 = v2 * v1⁻¹ := by
      calc n2⁻¹ * n1
          = n2⁻¹ * (n1 * v1) * v1⁻¹ := by group
        _ = n2⁻¹ * (n2 * v2) * v1⁻¹ := by rw [hmul]
        _ = v2 * v1⁻¹ := by group
    have hmemN : n2⁻¹ * n1 ∈ N :=
      N.mul_mem (N.inv_mem q.1.property) p.1.property
    have hmemV : n2⁻¹ * n1 ∈ V := by
      rw [hcross]
      exact V.mul_mem q.2.property (V.inv_mem p.2.property)
    have hone : n2⁻¹ * n1 = 1 := by
      have hmem : n2⁻¹ * n1 ∈ N ⊓ V := ⟨hmemN, hmemV⟩
      have : n2⁻¹ * n1 ∈ (⊥ : Subgroup A4) := by rwa [hinter] at hmem
      simpa using this
    have hn : n1 = n2 := by
      have := congrArg (fun z ↦ n2 * z) hone
      simpa using this
    have hv : v1 = v2 := by
      have hmul' : n1 * v1 = n1 * v2 := by rw [hmul, hn]
      exact mul_left_cancel hmul'
    exact Prod.ext (Subtype.ext hn) (Subtype.ext hv)
  have hsurj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, by
      rw [Nat.card_prod, hcardN, hVcard,
        alternatingGroup.card_of_card_eq_four hcardα]⟩).2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic N := isCyclic_of_prime_card hcardN
  have : IsMulCommutative N := inferInstance
  have hsq : ∀ x : V, (x : A4) * x = 1 := by
    intro x
    have hexp : Monoid.exponent V = 2 :=
      (alternatingGroup.kleinFour_isKleinFour hcardα).exponent_two
    have hord : orderOf x ∣ 2 := by
      have := Monoid.order_dvd_exponent x
      rwa [hexp] at this
    have : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 hord
    simpa [pow_two] using congrArg Subtype.val this
  have hmulA4 : ∀ x y : A4, x * y = y * x := by
    intro x y
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    let n1 : A4 := p.1
    let v1 : A4 := p.2
    let n2 : A4 := q.1
    let v2 : A4 := q.2
    have hn : n1 * n2 = n2 * n1 :=
      congrArg Subtype.val (mul_comm' p.1 q.1)
    have hv1 : v1 * v1 = 1 := hsq p.2
    have hv2 : v2 * v2 = 1 := hsq q.2
    have hv12 : (v1 * v2) * (v1 * v2) = 1 := hsq (p.2 * q.2)
    have hv : v1 * v2 = v2 * v1 := by
      have hinv1 : v1⁻¹ = v1 := inv_eq_of_mul_eq_one_right hv1
      have hinv2 : v2⁻¹ = v2 := inv_eq_of_mul_eq_one_right hv2
      have hinv12 : (v1 * v2)⁻¹ = v1 * v2 :=
        inv_eq_of_mul_eq_one_right hv12
      calc v1 * v2
          = (v1 * v2)⁻¹ := hinv12.symm
        _ = v2⁻¹ * v1⁻¹ := by group
        _ = v2 * v1 := by rw [hinv1, hinv2]
    have h12 : n1 * v2 = v2 * n1 :=
      hcommNV n1 p.1.property v2 q.2.property
    have h21 : n2 * v1 = v1 * n2 :=
      hcommNV n2 q.1.property v1 p.2.property
    calc n1 * v1 * (n2 * v2)
        = n1 * (v1 * n2) * v2 := by group
      _ = n1 * (n2 * v1) * v2 := by rw [h21]
      _ = (n1 * n2) * (v1 * v2) := by group
      _ = (n2 * n1) * (v2 * v1) := by rw [hn, hv]
      _ = n2 * (n1 * v2) * v1 := by group
      _ = n2 * (v2 * n1) * v1 := by rw [h12]
      _ = n2 * v2 * (n1 * v1) := by group
  have hmul : IsMulCommutative A4 := ⟨⟨hmulA4⟩⟩
  have hcenter := Subgroup.center_eq_top_iff.2 hmul
  have hbot := alternatingGroup.center_eq_bot
    (α := a4Poly.rootSet a4SplittingField) (by rw [hcardα])
  have : Nontrivial A4 :=
    Finite.one_lt_card_iff_nontrivial.1 (by
      rw [alternatingGroup.card_of_card_eq_four hcardα]
      decide)
  exact (bot_ne_top : (⊥ : Subgroup A4) ≠ ⊤) (hbot.symm.trans hcenter)

end

end
