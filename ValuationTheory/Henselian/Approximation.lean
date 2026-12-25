/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Conjugacy
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Simultaneous residue approximation and root-value lemmas

This file establishes the two key tools used in Kuhlmann's proof of Lemma 7.12 (immediacy of the
decomposition field and hence of the henselization, Theorem 7.42):

* **Kuhlmann, Lemma 6.60** (`ValuationSubring.exists_residue_eq_of_lyingOver`): for an algebraic
  extension `E/K` and finitely many distinct valuation subrings `B i` of `E` lying over `A`, any
  prescribed tuple of residues `ζ i ∈ 𝓀(B i)` is simultaneously realized by an element of
  `integralClosure A E`.
* **Kuhlmann, Lemma 5.6(d)** (`ValuativeRel.exists_valuation_algebraMap_eq_of_unique_val_root`):
  if a monic polynomial `p ∈ K[X]` splits in `L` with simple roots and has a nonzero root `x₀`
  whose valuation differs from the valuation of every other root, then `valuation L x₀` lies in
  the image of `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 5.6(d) and Lemma 6.60.
-/

@[expose] public section

open Polynomial
open scoped ValuativeRel

/-! ### Kuhlmann, Lemma 6.60: Simultaneous residue approximation -/

namespace ValuationSubring

section Approximation

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]

private theorem exists_isIntegral_residue_eq {A : ValuationSubring K} (B : A.lyingOver E)
    (ζ : IsLocalRing.ResidueField (B : ValuationSubring E)) :
    ∃ r : integralClosure A E,
      IsLocalRing.residue (B : ValuationSubring E)
        ⟨r.1, mem_of_isIntegral (mem_lyingOver.mp B.2).ge r.2⟩ = ζ := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
  obtain ⟨r, s, hr, hs, hsB, hxsr⟩ := exists_isIntegral_mul_eq B.2 x.2
  let r' : integralClosure A E := ⟨r, hr⟩
  let s' : integralClosure A E := ⟨s, hs⟩
  have hsI : s' ∉ idealOfLyingOver B := by rwa [mem_idealOfLyingOver_iff]
  have hmax := isMaximal_idealOfLyingOver B
  have hcop : Ideal.span ({s'} : Set (integralClosure A E)) ⊔ idealOfLyingOver B = ⊤ := by
    by_contra hne
    exact hsI ((hmax.eq_of_le hne le_sup_right) ▸
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton s')))
  have h1 : (1 : integralClosure A E) ∈
      Ideal.span ({s'} : Set (integralClosure A E)) ⊔ idealOfLyingOver B :=
    hcop ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hu
  refine ⟨r' * t, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
  have hsub : (r' * t : integralClosure A E).1 - x.1 = -(x.1 * v.1) := by
    have hv1 : s * t.1 + v.1 = 1 := by
      have hval := congrArg Subtype.val huv
      have huval : u.1 = s * t.1 := congrArg Subtype.val ht
      rw [Subalgebra.coe_add, huval] at hval
      exact hval
    calc r * t.1 - x.1 = (x.1 * s) * t.1 - x.1 * 1 := by rw [hxsr, mul_one]
      _ = x.1 * (s * t.1 - 1) := by ring
      _ = x.1 * (-v.1) := by rw [show s * t.1 - 1 = -v.1 by linear_combination hv1]
      _ = -(x.1 * v.1) := by ring
  change (r' * t : integralClosure A E).1 - x.1 ∈ (B : ValuationSubring E).nonunits
  rw [hsub]
  refine (B : ValuationSubring E).nonunits.neg_mem ?_
  have hvB : v.1 ∈ (B : ValuationSubring E).nonunits := (mem_idealOfLyingOver_iff B).mp hv
  rw [mem_nonunits_iff] at hvB ⊢
  rw [map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le hvB ((B.1.valuation_le_one_iff _).mpr x.2)

/-- **Kuhlmann, Lemma 6.60**: for an algebraic extension `E/K` and finitely many distinct valuation
subrings `B i` of `E` lying over `A`, any tuple of residues `ζ i ∈ 𝓀(B i)` is simultaneously
realized by an element of `integralClosure A E`. -/
theorem exists_residue_eq_of_lyingOver {A : ValuationSubring K} {ι : Type*} [Finite ι]
    (B : ι → A.lyingOver E) (hB : Function.Injective B)
    (ζ : ∀ i, IsLocalRing.ResidueField (B i : ValuationSubring E)) :
    ∃ r : integralClosure A E, ∀ i,
      IsLocalRing.residue (B i : ValuationSubring E)
        ⟨r.1, mem_of_isIntegral (mem_lyingOver.mp (B i).2).ge r.2⟩ = ζ i := by
  let := Fintype.ofFinite ι
  choose a ha using fun i ↦ exists_isIntegral_residue_eq (B i) (ζ i)
  have hcop : Pairwise (Function.onFun IsCoprime (fun i ↦ idealOfLyingOver (B i))) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (isMaximal_idealOfLyingOver (B i)).coprime_of_ne
      (isMaximal_idealOfLyingOver (B j)) fun heq ↦ hij (hB (idealOfLyingOver_injective A heq))
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop a
  refine ⟨r, fun i ↦ ?_⟩
  rw [← ha i, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
  exact (mem_idealOfLyingOver_iff (B i)).mp (hr i)

end Approximation

end ValuationSubring

/-! ### Kuhlmann, Lemma 5.6(d): Unique root value lies in the base value group -/

namespace ValuativeRel

section UniqueRootValue

private theorem prod_lt_pow_of_forall_lt {α Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {s : Finset α} (hs : s.Nonempty) {f : α → Γ} {c : Γ} (hc : 0 < c)
    (hf : ∀ a ∈ s, f a < c) : ∏ a ∈ s, f a < c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t ha ih =>
    have hfa : f a < c := hf a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    by_cases ht : t.Nonempty
    · have hih := ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have h1 : f a * ∏ b ∈ t, f b ≤ f a * c ^ t.card := mul_le_mul' le_rfl hih.le
      have h2 : f a * c ^ t.card < c * c ^ t.card :=
        mul_lt_mul_of_pos_right hfa (pow_pos hc _)
      exact lt_of_le_of_lt h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hfa

private theorem pow_le_prod_of_forall_le {α Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {s : Finset α} {f : α → Γ} {c : Γ} (hf : ∀ a ∈ s, c ≤ f a) :
    c ^ s.card ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul' (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem prod_sdiff_mul_inter {α Γ : Type*} [CommMonoid Γ] [DecidableEq α]
    (u t : Finset α) (f : α → Γ) :
    (∏ r ∈ u \ t, f r) * ∏ r ∈ u ∩ t, f r = ∏ r ∈ u, f r := by
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter u t), Finset.sdiff_union_inter]

private theorem valuation_prod_lt_of_forall_lt {L : Type*} [Field L] [ValuativeRel L]
    [DecidableEq L] {s t u : Finset L} (hu : u ⊆ s) (hcard : u.card = t.card)
    (hne : u ≠ t) (hpos : ∀ r ∈ t, 0 < valuation L r)
    (hlt : ∀ a ∈ s \ t, ∀ b ∈ t, valuation L a < valuation L b) :
    ∏ r ∈ u, valuation L r < ∏ r ∈ t, valuation L r := by
  have htu_ne : (t \ u).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp hcard.le).symm
  have hcard_diff : (u \ t).card = (t \ u).card := by
    have h1 := Finset.card_sdiff_add_card_inter u t
    have h2 := Finset.card_sdiff_add_card_inter t u
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨b₀, hb₀_mem, hb₀_min⟩ := Finset.exists_min_image (t \ u) (valuation L) htu_ne
  have hb₀_t : b₀ ∈ t := (Finset.mem_sdiff.mp hb₀_mem).1
  have hb₀_pos : 0 < valuation L b₀ := hpos b₀ hb₀_t
  have hut_ne : (u \ t).Nonempty := Finset.card_pos.mp (hcard_diff ▸ htu_ne.card_pos)
  have hlt_pow : ∏ a ∈ u \ t, valuation L a < valuation L b₀ ^ (u \ t).card :=
    prod_lt_pow_of_forall_lt hut_ne hb₀_pos fun a ha ↦
      hlt a (Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩)
        b₀ hb₀_t
  have hle_pow : valuation L b₀ ^ (t \ u).card ≤ ∏ b ∈ t \ u, valuation L b :=
    pow_le_prod_of_forall_le fun b hb ↦ hb₀_min b hb
  have hdiff_lt : ∏ a ∈ u \ t, valuation L a < ∏ b ∈ t \ u, valuation L b :=
    lt_of_lt_of_le (hcard_diff ▸ hlt_pow) hle_pow
  have hinter_pos : 0 < ∏ c ∈ u ∩ t, valuation L c :=
    Finset.prod_pos fun c hc ↦ hpos c (Finset.mem_inter.mp hc).2
  rw [← prod_sdiff_mul_inter u t (valuation L), ← prod_sdiff_mul_inter t u (valuation L),
    Finset.inter_comm t u]
  exact mul_lt_mul_of_pos_right hdiff_lt hinter_pos

private theorem valuation_esymm_eq_prod {L : Type*} [Field L] [ValuativeRel L]
    [DecidableEq L] {s t : Finset L} (ht : t ⊆ s) (hpos : ∀ r ∈ t, 0 < valuation L r)
    (hlt : ∀ a ∈ s \ t, ∀ b ∈ t, valuation L a < valuation L b) :
    valuation L (s.val.esymm t.card) = ∏ r ∈ t, valuation L r := by
  have hesymm : s.val.esymm t.card = ∑ u ∈ s.powersetCard t.card, ∏ r ∈ u, r := by
    rw [Multiset.esymm, ← Finset.map_val_val_powersetCard, Multiset.map_map]
    simp only [Finset.sum_eq_multiset_sum, Finset.prod_eq_multiset_prod, Multiset.map_id',
      Function.comp_def]
  rw [hesymm]
  have ht_mem : t ∈ s.powersetCard t.card := Finset.mem_powersetCard.mpr ⟨ht, rfl⟩
  rw [← Finset.add_sum_erase _ _ ht_mem]
  have hmain_pos : 0 < valuation L (∏ r ∈ t, r) := by
    rw [map_prod]
    exact Finset.prod_pos hpos
  have hsum_lt : valuation L (∑ u ∈ (s.powersetCard t.card).erase t, ∏ r ∈ u, r) <
      valuation L (∏ r ∈ t, r) := by
    refine Valuation.map_sum_lt (valuation L) hmain_pos.ne' fun u hu ↦ ?_
    obtain ⟨hne, hu_mem⟩ := Finset.mem_erase.mp hu
    obtain ⟨hu_sub, hu_card⟩ := Finset.mem_powersetCard.mp hu_mem
    rw [map_prod, map_prod]
    exact valuation_prod_lt_of_forall_lt hu_sub hu_card hne hpos hlt
  rw [Valuation.map_add_eq_of_lt_left (valuation L) hsum_lt, map_prod]

/-- **Kuhlmann, Lemma 5.6(d)**: if a monic polynomial `p ∈ K[X]` splits in `L` with simple roots
and has a nonzero root `x₀ ∈ L` whose valuation differs from the valuation of every other root of
`p`, then `valuation L x₀` lies in the image of `K`. -/
theorem exists_valuation_algebraMap_eq_of_unique_val_root {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel L] {p : K[X]} (hp : p.Monic)
    (hsplit : (p.map (algebraMap K L)).Splits) (hnodup : (p.map (algebraMap K L)).roots.Nodup)
    {x₀ : L} (hx₀ : x₀ ∈ (p.map (algebraMap K L)).roots) (hx₀_ne : x₀ ≠ 0)
    (huniq : ∀ r ∈ (p.map (algebraMap K L)).roots, r ≠ x₀ → valuation L r ≠ valuation L x₀) :
    ∃ k : K, valuation L (algebraMap K L k) = valuation L x₀ := by
  classical
  let pL : L[X] := p.map (algebraMap K L)
  let s : Finset L := ⟨pL.roots, hnodup⟩
  have hpL_monic : pL.Monic := hp.map _
  have hdeg : pL.natDegree = s.card := (Polynomial.splits_iff_card_roots.mp hsplit).symm
  let s_gt : Finset L := s.filter fun r ↦ valuation L x₀ < valuation L r
  let s_ge : Finset L := insert x₀ s_gt
  have hx₀_pos : 0 < valuation L x₀ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx₀_ne)
  have hx₀_not_gt : x₀ ∉ s_gt := by simp [s_gt]
  have hs_gt_sub : s_gt ⊆ s := Finset.filter_subset _ _
  have hs_ge_sub : s_ge ⊆ s := Finset.insert_subset hx₀ hs_gt_sub
  have hle_deg_gt : s_gt.card ≤ pL.natDegree := hdeg ▸ Finset.card_le_card hs_gt_sub
  have hle_deg_ge : s_ge.card ≤ pL.natDegree := hdeg ▸ Finset.card_le_card hs_ge_sub
  have hcoeff_val (j : ℕ) (hj : j ≤ pL.natDegree) :
      valuation L (algebraMap K L (p.coeff (pL.natDegree - j))) = valuation L (s.val.esymm j) := by
    have h1 := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := pL.natDegree - j)
      (Nat.sub_le _ _)
    rw [hpL_monic.leadingCoeff, one_mul, Nat.sub_sub_self hj] at h1
    have h2 : algebraMap K L (p.coeff (pL.natDegree - j)) = pL.coeff (pL.natDegree - j) :=
      (Polynomial.coeff_map (algebraMap K L) _).symm
    rw [h2, h1, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  have hval_gt : valuation L (algebraMap K L (p.coeff (pL.natDegree - s_gt.card))) =
      ∏ r ∈ s_gt, valuation L r := by
    rw [hcoeff_val s_gt.card hle_deg_gt]
    refine valuation_esymm_eq_prod hs_gt_sub
      (fun r hr ↦ hx₀_pos.trans (Finset.mem_filter.mp hr).2) fun a ha b hb ↦ ?_
    obtain ⟨has, han⟩ := Finset.mem_sdiff.mp ha
    have ha_le : valuation L a ≤ valuation L x₀ := not_lt.mp fun hlt ↦
      han (Finset.mem_filter.mpr ⟨has, hlt⟩)
    exact lt_of_le_of_lt ha_le (Finset.mem_filter.mp hb).2
  have hval_ge : valuation L (algebraMap K L (p.coeff (pL.natDegree - s_ge.card))) =
      valuation L x₀ * ∏ r ∈ s_gt, valuation L r := by
    rw [hcoeff_val s_ge.card hle_deg_ge,
      valuation_esymm_eq_prod hs_ge_sub
        (fun r hr ↦ by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact hx₀_pos
          · exact hx₀_pos.trans (Finset.mem_filter.mp hr').2)
        (fun a ha b hb ↦ by
          obtain ⟨has, han⟩ := Finset.mem_sdiff.mp ha
          have ha_ne : a ≠ x₀ := fun h ↦ han (h ▸ Finset.mem_insert_self x₀ s_gt)
          have ha_le : valuation L a ≤ valuation L x₀ := not_lt.mp fun hlt ↦
            han (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨has, hlt⟩))
          have ha_lt : valuation L a < valuation L x₀ :=
            lt_of_le_of_ne ha_le (huniq a has ha_ne)
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ha_lt
          · exact ha_lt.trans (Finset.mem_filter.mp hb').2),
      Finset.prod_insert hx₀_not_gt]
  let c₁ : K := p.coeff (pL.natDegree - s_gt.card)
  let c₂ : K := p.coeff (pL.natDegree - s_ge.card)
  have hV_ne : (∏ r ∈ s_gt, valuation L r) ≠ 0 :=
    (Finset.prod_pos fun r hr ↦ hx₀_pos.trans (Finset.mem_filter.mp hr).2).ne'
  refine ⟨c₂ / c₁, ?_⟩
  rw [map_div₀, map_div₀, hval_ge, hval_gt, mul_div_cancel_right₀ _ hV_ne]

end UniqueRootValue

end ValuativeRel
