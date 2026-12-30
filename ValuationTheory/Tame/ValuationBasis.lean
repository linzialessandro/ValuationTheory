/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory
public import ValuationTheory.Defect.Defectless
public import ValuationTheory.Conjugacy

/-!
# Valuation bases of finite defectless extensions (Kuhlmann, Lemma 6.17)

A family `b` in a valued extension `L/K` is a **valuation basis** when it spans `L` over `K`
and, in Mathlib's multiplicative convention,
`valuation L (∑ i, cᵢ bᵢ) = maxᵢ valuation L (cᵢ bᵢ)`.
In Kuhlmann's additive notation this is `v(∑ cᵢ bᵢ) = minᵢ v(cᵢ bᵢ)`.

The standard products of value-group representatives and residue-basis lifts from the
fundamental inequality form a valuation basis whenever `e(L/K) f(L/K) = [L : K]`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.12, Lemma 6.17.
-/

@[expose] public section

open ValuativeRel
open scoped ValuativeRel

universe u v

namespace ValuativeExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- A finite family is a **valuation basis** of `L/K` when it spans `L` and the valuation of
every linear combination is the maximum of the valuations of its terms
(Kuhlmann, Lemma 6.17). -/
def IsValuationBasis {ι : Type*} [Fintype ι] (b : ι → L) : Prop :=
  (∀ i, b i ≠ 0) ∧ Submodule.span K (Set.range b) = ⊤ ∧
    ∀ c : ι → K,
      valuation L (∑ i, algebraMap K L (c i) * b i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i)

end ValuativeExtension

namespace ValuativeRel

open ValuativeExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Unique-extension defectlessness is the equality `e(L/K) f(L/K) = [L : K]`.
(Kuhlmann, Lemma 6.17) -/
theorem isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
    [FiniteDimensional K L] [Subsingleton (extensions K L)] :
    IsDefectlessIn K L ↔
      ramificationIdx K L * inertiaDeg K L = Module.finrank K L :=
  isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L

/-- A valuation basis is linearly independent over `K`. (Kuhlmann, Lemma 6.17) -/
theorem linearIndependent_of_isValuationBasis {ι : Type*} [Fintype ι] {b : ι → L}
    (hb : IsValuationBasis (K := K) b) : LinearIndependent K b := by
  let _ := (inferInstance : ValuativeRel K)
  let _ := (inferInstance : ValuativeExtension K L)
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ j, algebraMap K L (c j) * b j = 0 := by
    simpa [Algebra.smul_def] using hc
  have hsup := hb.2.2 c
  rw [hsum, map_zero] at hsup
  have hle : valuation L (algebraMap K L (c i) * b i) ≤ 0 := by
    rw [hsup]
    exact Finset.le_sup (f := fun j ↦ valuation L (algebraMap K L (c j) * b j))
      (Finset.mem_univ i)
  have hterm : algebraMap K L (c i) * b i = 0 :=
    (valuation L).zero_iff.mp (le_antisymm hle zero_le)
  rcases mul_eq_zero.mp hterm with h | h
  · exact (map_eq_zero_iff _ (algebraMap K L).injective).mp h
  · exact (hb.1 i h).elim

variable [FiniteDimensional K L]

/-- Value-group representatives, residue-basis lifts, and the product family of size `e f`. -/
private theorem exists_standard_valuation_family :
    ∃ (z : Fin (ramificationIdx K L) → L) (u : Fin (inertiaDeg K L) → L)
      (hu : ∀ j, valuation L (u j) = 1),
      (∀ i, z i ≠ 0) ∧
        (∀ i i', i ≠ i' → ∀ c d : K, c ≠ 0 → d ≠ 0 →
          valuation L (algebraMap K L c * z i) ≠
            valuation L (algebraMap K L d * z i')) ∧
          LinearIndependent 𝓀[K] (fun j ↦ residueOfValOne (hu j)) ∧
            LinearIndependent K (fun p : Fin (ramificationIdx K L) ×
              Fin (inertiaDeg K L) ↦ z p.1 * u p.2) := by
  classical
  let e := ramificationIdx K L
  let f := inertiaDeg K L
  have : Module.Finite 𝓀[K] 𝓀[L] := finite_residueField_extension (K := K) (L := L)
  have hf_rank : Module.finrank 𝓀[K] 𝓀[L] = f := by simp [f, inertiaDeg]
  let b := Module.finBasisOfFinrankEq 𝓀[K] 𝓀[L] hf_rank
  obtain ⟨u_sub, hu_sub⟩ := exists_residue_lift (L := L) b
  let u : Fin f → L := fun j ↦ (u_sub j : L)
  have hu : ∀ j, valuation L (u j) = 1 := fun j ↦
    val_eq_one_of_residue_ne_zero (by rw [hu_sub]; exact b.linearIndependent.ne_zero j)
  have hindep : LinearIndependent 𝓀[K] (fun j ↦ residueOfValOne (hu j)) := by
    have h_eq : (fun j ↦ residueOfValOne (hu j)) = (b : Fin f → 𝓀[L]) := by
      funext j
      simp only [residueOfValOne]
      rw [show (⟨u j, _⟩ : 𝒪[L]) = u_sub j by ext; rfl, hu_sub]
    simpa [h_eq] using b.linearIndependent
  let Q := valueGroupQuotient K L
  have : Finite Q := finite_valueGroup_quotient (K := K) (L := L)
  have : Fintype Q := Fintype.ofFinite Q
  have h_card : Fintype.card Q = e := by
    unfold e
    rw [ramificationIdx, Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
  let eqv : Q ≃ Fin e := Fintype.equivFinOfCardEq h_card
  have hz_ex : ∀ i : Fin e, ∃ z : L, z ≠ 0 ∧
      valuation L z = ((eqv.symm i).out : ValueGroupWithZero L) := by
    intro i
    obtain ⟨z, hz⟩ := valuation_surjective (K := L)
      ((eqv.symm i).out : ValueGroupWithZero L)
    refine ⟨z, ?_, hz⟩
    intro hz0
    exact ((eqv.symm i).out).ne_zero (by simpa [hz0] using hz.symm)
  choose z hz_nz hz using hz_ex
  have hz_dist : ∀ i i' : Fin e, i ≠ i' → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      valuation L (algebraMap K L c * z i) ≠
        valuation L (algebraMap K L d * z i') := by
    intro i j hij c d hc hd h_eq
    have hcoset := quotientMk_eq_of_val_mul_eq hc hd (hz_nz i) (hz_nz j) h_eq
    have hi : (Units.mk0 (valuation L (z i))
        ((valuation L).ne_zero_iff.mpr (hz_nz i)) : Q) = eqv.symm i := by
      rw [show Units.mk0 (valuation L (z i)) _ = (eqv.symm i).out by
        ext; simpa using hz i, QuotientGroup.out_eq']
    have hj : (Units.mk0 (valuation L (z j))
        ((valuation L).ne_zero_iff.mpr (hz_nz j)) : Q) = eqv.symm j := by
      rw [show Units.mk0 (valuation L (z j)) _ = (eqv.symm j).out by
        ext; simpa using hz j, QuotientGroup.out_eq']
    exact hij ((eqv.symm).injective (hi.symm.trans (hcoset.trans hj)))
  exact ⟨z, u, hu, hz_nz, hz_dist, hindep,
    valuation_independence z u hz_nz hz_dist hu hindep⟩

/-- **Kuhlmann, Lemma 6.17**: if `e(L/K) f(L/K) = [L : K]`, then `L/K` admits a valuation
basis. -/
theorem exists_isValuationBasis_of_mul_eq_finrank
    (h : ramificationIdx K L * inertiaDeg K L = Module.finrank K L) :
    ∃ b : Fin (Module.finrank K L) → L, IsValuationBasis (K := K) b := by
  classical
  obtain ⟨z, u, hu, hz_nz, hz_dist, hindep, hli⟩ :=
    exists_standard_valuation_family (K := K) (L := L)
  let e := ramificationIdx K L
  let f := inertiaDeg K L
  let ι := Fin e × Fin f
  let b0 : ι → L := fun p ↦ z p.1 * u p.2
  have hspan : Submodule.span K (Set.range b0) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by
      simp [Fintype.card_prod, h])
  have hmax : ∀ c : ι → K,
      valuation L (∑ p, algebraMap K L (c p) * b0 p) =
        Finset.univ.sup fun p ↦ valuation L (algebraMap K L (c p) * b0 p) := by
    intro c
    by_cases hc : ∃ p, c p ≠ 0
    · obtain ⟨p0, _, hp0eq, hp0le⟩ :=
        exists_max_val_mul z u hz_nz hz_dist hu hindep c hc
      have hsup_le : Finset.univ.sup
          (fun p ↦ valuation L (algebraMap K L (c p) * b0 p)) ≤
            valuation L (∑ p, algebraMap K L (c p) * b0 p) := by
        refine Finset.sup_le fun p _ ↦ ?_
        exact (hp0le p).trans_eq hp0eq.symm
      have hle_sup : valuation L (∑ p, algebraMap K L (c p) * b0 p) ≤
          Finset.univ.sup fun p ↦ valuation L (algebraMap K L (c p) * b0 p) := by
        rw [hp0eq]
        exact Finset.le_sup
          (f := fun p ↦ valuation L (algebraMap K L (c p) * b0 p))
          (Finset.mem_univ p0)
      exact le_antisymm hle_sup hsup_le
    · push Not at hc
      have hsum0 : ∑ p, algebraMap K L (c p) * b0 p = 0 := by simp [hc]
      rw [hsum0, map_zero]
      refine le_antisymm zero_le (Finset.sup_le fun p _ ↦ ?_)
      simp [hc]
  let eqv : ι ≃ Fin (Module.finrank K L) :=
    Fintype.equivFinOfCardEq (by simp [ι, Fintype.card_prod, e, f, h])
  refine ⟨fun i ↦ b0 (eqv.symm i), ?_, ?_, ?_⟩
  · intro i
    exact mul_ne_zero (hz_nz _) ((valuation L).ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  · have : Set.range (fun i ↦ b0 (eqv.symm i)) = Set.range b0 :=
      eqv.symm.surjective.range_comp b0
    rwa [this]
  · intro c
    let c0 : ι → K := fun p ↦ c (eqv p)
    have hsum : ∑ i, algebraMap K L (c i) * b0 (eqv.symm i) =
        ∑ p, algebraMap K L (c0 p) * b0 p := by
      refine Fintype.sum_equiv eqv.symm _ _ fun i ↦ ?_
      simp [c0]
    have hsup : (Finset.univ.sup fun i ↦
        valuation L (algebraMap K L (c i) * b0 (eqv.symm i))) =
          Finset.univ.sup fun p ↦
            valuation L (algebraMap K L (c0 p) * b0 p) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        simpa [c0] using Finset.le_sup (s := Finset.univ)
          (f := fun p ↦ valuation L (algebraMap K L (c0 p) * b0 p))
          (Finset.mem_univ (eqv.symm i))
      · refine Finset.sup_le fun p _ ↦ ?_
        simpa [c0] using Finset.le_sup (s := Finset.univ)
          (f := fun i ↦ valuation L (algebraMap K L (c i) * b0 (eqv.symm i)))
          (Finset.mem_univ (eqv p))
    rw [hsum, hsup, hmax]

/-- A finite unique defectless extension admits a valuation basis (Kuhlmann, Lemma 6.17). -/
theorem exists_isValuationBasis_of_isDefectlessIn
    [Subsingleton (extensions K L)] (h : IsDefectlessIn K L) :
    ∃ b : Fin (Module.finrank K L) → L, IsValuationBasis (K := K) b :=
  exists_isValuationBasis_of_mul_eq_finrank
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := K) (L := L)).mp h)

end ValuativeRel
