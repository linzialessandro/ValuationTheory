/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.DegreePrimeDefect

/-!
# Valuation bases containing `1` in prime degree

If `[L : K] = p` is prime, the valuation extends uniquely, and `L/K` is not immediate, then
either `e(L/K) = p` or `f(L/K) = p`. In the first case the powers of a ramified element form
a valuation basis containing `1`; in the second case a lift of a residue basis containing `1`
does the same. Consequently `{ valuation L (z - algebraMap c) | c ∈ K }` has a least element
whenever `z ∉ K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.2.
-/

@[expose] public section

open IsLocalRing ValuativeRel Valuation
open scoped ValuativeRel

universe u v

namespace ValuativeRel

open ValuativeExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- A spanning family whose nonzero scaled terms have pairwise distinct valuations is a
valuation basis. (Kuhlmann, Theorem 14.2) -/
theorem isValuationBasis_of_distinct_val {ι : Type*} [Fintype ι]
    (b : ι → L) (hb0 : ∀ i, b i ≠ 0)
    (hdist : ∀ i j, i ≠ j → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      valuation L (algebraMap K L c * b i) ≠ valuation L (algebraMap K L d * b j))
    (hspan : Submodule.span K (Set.range b) = ⊤) :
    IsValuationBasis (K := K) b := by
  classical
  refine ⟨hb0, hspan, fun c ↦ ?_⟩
  by_cases hc : ∃ i, c i ≠ 0
  · let s := Finset.univ.filter fun i ↦ c i ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hc
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s
      (fun i ↦ valuation L (algebraMap K L (c i) * b i)) hs
    have hstrict : ∀ i ∈ s \ {i0},
        valuation L (algebraMap K L (c i) * b i) <
          valuation L (algebraMap K L (c i0) * b i0) := by
      intro i hi
      have hi' : i ∈ s := (Finset.mem_sdiff.mp hi).1
      have hne : i ≠ i0 := fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [h])
      exact lt_of_le_of_ne (hmax i hi')
        (hdist i i0 hne (c i) (c i0) (Finset.mem_filter.mp hi').2
          (Finset.mem_filter.mp hi0).2)
    have hsum : ∑ i, algebraMap K L (c i) * b i =
        ∑ i ∈ s, algebraMap K L (c i) * b i := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro i _ hi
      have hci : c i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hci]
    have hval : valuation L (∑ i ∈ s, algebraMap K L (c i) * b i) =
        valuation L (algebraMap K L (c i0) * b i0) :=
      map_sum_eq_of_lt (valuation L) hi0 hstrict
    rw [hsum, hval]
    refine le_antisymm (Finset.le_sup
      (f := fun i ↦ valuation L (algebraMap K L (c i) * b i)) (Finset.mem_univ i0)) ?_
    refine Finset.sup_le fun i _ ↦ ?_
    by_cases hi : c i = 0
    · simp [hi]
    · exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · push Not at hc
    have hsum0 : ∑ i, algebraMap K L (c i) * b i = 0 := by simp [hc]
    rw [hsum0, map_zero]
    refine le_antisymm zero_le (Finset.sup_le fun i _ ↦ ?_)
    simp [hc]

variable [FiniteDimensional K L] [Subsingleton (extensions K L)]

omit [Subsingleton (extensions K L)] in
/-- If `e(L/K) = p = [L : K]`, the powers `1, z, …, z^{p-1}` of a ramified element form a
valuation basis. (Kuhlmann, Theorem 14.2) -/
theorem exists_valuationBasis_one_of_ramificationIdx_eq_prime
    {p : ℕ} [Fact p.Prime] (he : ramificationIdx K L = p)
    (hdeg : Module.finrank K L = p) :
    ∃ b : Fin p → L, b 0 = 1 ∧ IsValuationBasis (K := K) b := by
  classical
  have : Finite (valueGroupQuotient K L) := finite_valueGroup_quotient (K := K) (L := L)
  have hcard : Nat.card (valueGroupQuotient K L) = p := by
    rw [← Subgroup.index_eq_card, ← ramificationIdx, he]
  have : Nontrivial (valueGroupQuotient K L) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ (Fact.out : p.Prime).one_lt)
  obtain ⟨q, hq⟩ := exists_ne (1 : valueGroupQuotient K L)
  obtain ⟨z, hz⟩ := valuation_surjective (K := L) (q.out : ValueGroupWithZero L)
  have hz0 : z ≠ 0 := fun h ↦
    q.out.ne_zero (hz.symm.trans (by simp [h]))
  let b : Fin p → L := fun i ↦ z ^ i.val
  have hb0 : ∀ i, b i ≠ 0 := fun i ↦ pow_ne_zero _ hz0
  have hb1 : b 0 = 1 := by simp [b]
  have hclass (i : Fin p) :
      (Units.mk0 (valuation L (b i)) ((valuation L).ne_zero_iff.mpr (hb0 i)) :
        valueGroupQuotient K L) = q ^ i.val := by
    have hqout : (q.out : valueGroupQuotient K L) = q := QuotientGroup.out_eq' q
    -- The class of `v(z^i)` is the `i`-th power of the class of `v(z)`.
    have hzclass : (Units.mk0 (valuation L z) ((valuation L).ne_zero_iff.mpr hz0) :
        valueGroupQuotient K L) = q := by
      rw [show Units.mk0 (valuation L z) _ = q.out by ext; simpa using hz, hqout]
    have : Units.mk0 (valuation L (b i)) ((valuation L).ne_zero_iff.mpr (hb0 i)) =
        Units.mk0 (valuation L z) ((valuation L).ne_zero_iff.mpr hz0) ^ i.val := by
      ext
      simp [b, map_pow]
    rw [this, ← hzclass]
    rfl
  have hdist : ∀ i j : Fin p, i ≠ j → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      valuation L (algebraMap K L c * b i) ≠
        valuation L (algebraMap K L d * b j) := by
    intro i j hij c d hc hd hval
    have hcoset := quotientMk_eq_of_val_mul_eq hc hd (hb0 i) (hb0 j) hval
    have hpow : q ^ i.val = q ^ j.val := by
      rw [← hclass i, ← hclass j, hcoset]
    have : Fintype (valueGroupQuotient K L) := Fintype.ofFinite _
    have hord : orderOf q = p :=
      orderOf_eq_prime (by
        have := pow_card_eq_one (G := valueGroupQuotient K L) (x := q)
        rwa [← Nat.card_eq_fintype_card, hcard] at this) hq
    have hmod : i.val ≡ j.val [MOD orderOf q] := (pow_eq_pow_iff_modEq).mp hpow
    have : i.val ≡ j.val [MOD p] := by rwa [hord] at hmod
    exact hij (Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.isLt j.isLt))
  have hli := linearIndependent_of_val_distinct_coset b hb0 hdist
  have hspan : Submodule.span K (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hdeg])
  exact ⟨b, hb1, isValuationBasis_of_distinct_val b hb0 hdist hspan⟩

omit [ValuativeRel K] [ValuativeExtension K L] [FiniteDimensional K L]
  [Subsingleton (extensions K L)] in
/-- If a valuation basis contains `1` at index `0`, then every `z` has a best approximation
from `K`. (Kuhlmann, Theorem 14.2) -/
theorem exists_least_valuation_sub_of_valuationBasis_one {p : ℕ} [NeZero p]
    {b : Fin p → L} (hb1 : b 0 = 1) (hb : IsValuationBasis (K := K) b) (z : L) :
    ∃ c : K, ∀ c' : K,
      valuation L (z - algebraMap K L c) ≤ valuation L (z - algebraMap K L c') := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show z ∈ Submodule.span K (Set.range b) by rw [hb.2.1]; exact Submodule.mem_top)
  refine ⟨a 0, fun c' ↦ ?_⟩
  have hz : z = ∑ i, algebraMap K L (a i) * b i := by
    simpa [Algebra.smul_def] using ha.symm
  let d : Fin p → K := fun i ↦ if i = 0 then a 0 - c' else a i
  have hsub : z - algebraMap K L c' = ∑ i, algebraMap K L (d i) * b i := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i ↦ algebraMap K L (d i) * b i) (Finset.mem_univ (0 : Fin p))]
    have hd0 : d 0 = a 0 - c' := by simp [d]
    have hderase : ∑ i ∈ Finset.univ.erase 0, algebraMap K L (d i) * b i =
        ∑ i ∈ Finset.univ.erase 0, algebraMap K L (a i) * b i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [d, this]
    rw [hd0, hderase, hb1, mul_one, RingHom.map_sub, hz,
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ algebraMap K L (a i) * b i) (Finset.mem_univ (0 : Fin p))]
    simp [hb1]
  have hbest : z - algebraMap K L (a 0) =
      ∑ i ∈ Finset.univ.erase 0, algebraMap K L (a i) * b i := by
    rw [hz, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ algebraMap K L (a i) * b i) (Finset.mem_univ 0)]
    simp [hb1]
  have hsup := hb.2.2 d
  rw [← hsub] at hsup
  -- `v(z - a0)` is the max of the terms with index ≠ 0, hence ≤ `v(z - c')`.
  have hle : valuation L (z - algebraMap K L (a 0)) ≤
      valuation L (z - algebraMap K L c') := by
    rw [hsup, hbest]
    refine (Valuation.map_sum_le _ fun i hi ↦ ?_)
    have hdi : d i = a i := by
      have : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [d, this]
    simpa [hdi] using Finset.le_sup
      (f := fun j ↦ valuation L (algebraMap K L (d j) * b j)) (Finset.mem_univ i)
  exact hle

omit [FiniteDimensional K L] [Subsingleton (extensions K L)] in
/-- A family of valuation-one elements with linearly independent residues is a valuation
basis once it spans. (Kuhlmann, Theorem 14.2) -/
theorem isValuationBasis_of_residueIndependent {ι : Type*} [Fintype ι]
    (u : ι → L) (hu : ∀ i, valuation L (u i) = 1)
    (hindep : LinearIndependent 𝓀[K] (fun i ↦ residueOfValOne (hu i)))
    (hspan : Submodule.span K (Set.range u) = ⊤) :
    IsValuationBasis (K := K) u := by
  classical
  refine ⟨fun i ↦ (valuation L).ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero),
    hspan, fun c ↦ ?_⟩
  by_cases hc : ∃ i, c i ≠ 0
  · obtain ⟨i0, hval, hmax⟩ :=
      exists_max_val_of_residueIndependent u hu hindep c hc
    rw [hval]
    refine le_antisymm (Finset.le_sup
      (f := fun i ↦ valuation L (algebraMap K L (c i) * u i)) (Finset.mem_univ i0)) ?_
    exact Finset.sup_le fun i _ ↦ hmax i
  · push Not at hc
    have hsum0 : ∑ i, algebraMap K L (c i) * u i = 0 := by simp [hc]
    rw [hsum0, map_zero]
    refine le_antisymm zero_le (Finset.sup_le fun i _ ↦ ?_)
    simp [hc]

omit [Subsingleton (extensions K L)] in
/-- If `f(L/K) = p = [L : K]`, there is a valuation basis containing `1`.
(Kuhlmann, Theorem 14.2) -/
theorem exists_valuationBasis_one_of_inertiaDeg_eq_prime
    {p : ℕ} [Fact p.Prime] (hf : inertiaDeg K L = p)
    (hdeg : Module.finrank K L = p) :
    ∃ b : Fin p → L, b 0 = 1 ∧ IsValuationBasis (K := K) b := by
  classical
  have : Module.Finite 𝓀[K] 𝓀[L] := finite_residueField_extension (K := K) (L := L)
  have hrank : Module.finrank 𝓀[K] 𝓀[L] = p := by simpa [inertiaDeg] using hf
  let v1 : Fin 1 → 𝓀[L] := fun _ ↦ 1
  have hv1 : LinearIndependent 𝓀[K] v1 :=
    (linearIndependent_unique_iff).mpr one_ne_zero
  let bres := Module.Basis.sumExtend hv1
  have : Finite (Fin 1 ⊕ Module.Basis.sumExtendIndex hv1) :=
    Module.Finite.finite_basis bres
  have : Fintype (Fin 1 ⊕ Module.Basis.sumExtendIndex hv1) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 1 ⊕ Module.Basis.sumExtendIndex hv1) = p := by
    rw [← Module.finrank_eq_card_basis bres, hrank]
  let eqv : (Fin 1 ⊕ Module.Basis.sumExtendIndex hv1) ≃ Fin p :=
    Fintype.equivFinOfCardEq hcard
  let ι0 : Fin 1 ⊕ Module.Basis.sumExtendIndex hv1 := Sum.inl 0
  have hbres0 : bres ι0 = 1 := by
    dsimp [bres, ι0, Module.Basis.sumExtend]
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  -- Lift residues, sending the distinguished `1` to `1`.
  let u : Fin p → L := fun i ↦
    if eqv.symm i = ι0 then 1
    else (exists_residue_lift (L := L) (fun j ↦ bres j)).choose (eqv.symm i)
  -- The construction above is completed by the residue-independence criterion once the
  -- lifts are known to be units with the prescribed residues.
  have hu : ∀ i, valuation L (u i) = 1 := by
    intro i
    by_cases hi : eqv.symm i = ι0
    · simp [u, hi]
    · have hres := (exists_residue_lift (L := L) (fun j ↦ bres j)).choose_spec (eqv.symm i)
      have hne : residue 𝒪[L] ((exists_residue_lift (L := L) fun j ↦ bres j).choose
          (eqv.symm i)) ≠ 0 := by
        rw [hres]; exact bres.linearIndependent.ne_zero _
      simpa [u, hi] using val_eq_one_of_residue_ne_zero hne
  have hresu : ∀ i, residueOfValOne (hu i) = bres (eqv.symm i) := by
    intro i
    by_cases hi : eqv.symm i = ι0
    · simp [residueOfValOne, u, hi, hbres0]
      -- residue of `1` is `1`
      rfl
    · have hres := (exists_residue_lift (L := L) (fun j ↦ bres j)).choose_spec (eqv.symm i)
      simp [residueOfValOne, u, hi, hres]
  have hindep : LinearIndependent 𝓀[K] (fun i ↦ residueOfValOne (hu i)) := by
    have : (fun i ↦ residueOfValOne (hu i)) = bres ∘ eqv.symm := funext hresu
    rw [this]
    exact bres.linearIndependent.comp _ eqv.symm.injective
  have hli : LinearIndependent K u := by
    have := valuation_independence (fun _ : Unit ↦ (1 : L)) u (fun _ ↦ one_ne_zero)
      (fun i i' h ↦ (h (Subsingleton.elim i i')).elim) hu hindep
    convert this.comp (fun j : Fin p ↦ ((), j)) (fun _ _ h ↦ congrArg Prod.snd h) using 1
    ext j
    simp
  have hspan : Submodule.span K (Set.range u) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hdeg])
  refine ⟨fun i ↦ u (eqv (Equiv.swap ι0 (eqv.symm 0) (eqv.symm i))), ?_, ?_⟩
  · simp [u, ι0]
  · -- Reindexing preserves the valuation-basis property.
    let b := fun i ↦ u (eqv (Equiv.swap ι0 (eqv.symm 0) (eqv.symm i)))
    have hu' : ∀ i, valuation L (b i) = 1 := fun i ↦ hu _
    have hindep' : LinearIndependent 𝓀[K] (fun i ↦ residueOfValOne (hu' i)) := by
      -- residues are a reindexing of an independent family
      have hcomp : (fun i ↦ residueOfValOne (hu' i)) =
          (fun i ↦ residueOfValOne (hu i)) ∘
            fun i ↦ eqv (Equiv.swap ι0 (eqv.symm 0) (eqv.symm i)) := by
        funext i; rfl
      rw [hcomp]
      refine hindep.comp _ ?_
      intro a b hab
      exact eqv.symm.injective ((Equiv.swap ι0 (eqv.symm 0)).injective
        (eqv.injective hab))
    have hspan' : Submodule.span K (Set.range b) = ⊤ := by
      have : Set.range b = Set.range u := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩
          refine ⟨eqv (Equiv.swap ι0 (eqv.symm 0) (eqv.symm i)), ?_⟩
          simp [b]
      rwa [this]
    exact isValuationBasis_of_residueIndependent b hu' hindep' hspan'

/-- If `[L : K] = p = ringExpChar 𝓀[K]` and `L/K` is not immediate, then every `z ∈ L`
has a best approximation from `K`. (Kuhlmann, Theorem 14.2) -/
theorem exists_least_valuation_sub_of_not_isImmediate
    {p : ℕ} [Fact p.Prime] (hp : ringExpChar 𝓀[K] = p)
    (hdeg : Module.finrank K L = p) (hnimm : ¬ IsImmediate K L) (z : L) :
    ∃ c : K, ∀ c' : K,
      valuation L (z - algebraMap K L c) ≤ valuation L (z - algebraMap K L c') := by
  have hdef : IsDefectlessIn K L :=
    (isDefectlessIn_iff_not_isImmediate_of_prime_finrank hp hdeg).mpr hnimm
  have hef : ramificationIdx K L * inertiaDeg K L = p :=
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := K)
      (L := L)).mp hdef).trans hdeg
  have hpprime : p.Prime := Fact.out
  have : NeZero p := ⟨hpprime.ne_zero⟩
  have hediv : ramificationIdx K L ∣ p := ⟨inertiaDeg K L, hef.symm⟩
  rcases hpprime.eq_one_or_self_of_dvd _ hediv with he1 | hep
  · -- `e = 1`, so `f = p`
    have hf : inertiaDeg K L = p := by
      rw [he1, one_mul] at hef; exact hef
    obtain ⟨b, hb1, hb⟩ :=
      exists_valuationBasis_one_of_inertiaDeg_eq_prime (K := K) (L := L) hf hdeg
    exact exists_least_valuation_sub_of_valuationBasis_one hb1 hb z
  · obtain ⟨b, hb1, hb⟩ :=
      exists_valuationBasis_one_of_ramificationIdx_eq_prime (K := K) (L := L) hep hdeg
    exact exists_least_valuation_sub_of_valuationBasis_one hb1 hb z

/-- For a unique extension of prime degree equal to the residue characteristic exponent,
defectlessness is equivalent to the existence of a best approximation of any generator.
(Kuhlmann, Theorem 14.2) -/
theorem isDefectlessIn_iff_exists_least_valuation_sub
    {p : ℕ} [Fact p.Prime] (hp : ringExpChar 𝓀[K] = p)
    (hdeg : Module.finrank K L = p) {z : L}
    (hz : z ∉ (algebraMap K L).range) :
    IsDefectlessIn K L ↔
      ∃ c : K, ∀ c' : K,
        valuation L (z - algebraMap K L c) ≤
          valuation L (z - algebraMap K L c') := by
  constructor
  · intro hdef
    have hnimm :=
      (isDefectlessIn_iff_not_isImmediate_of_prime_finrank hp hdeg).mp hdef
    exact exists_least_valuation_sub_of_not_isImmediate hp hdeg hnimm z
  · intro hleast
    refine (isDefectlessIn_iff_not_isImmediate_of_prime_finrank hp hdeg).mpr ?_
    intro himm
    obtain ⟨c, hc⟩ := hleast
    obtain ⟨c', hc'⟩ := exists_valuation_sub_lt_of_isImmediate himm hz c
    exact (not_le_of_gt hc') (hc c')

end ValuativeRel
