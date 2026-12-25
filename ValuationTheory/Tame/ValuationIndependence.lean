/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Maximal
public import ValuationTheory.Ramification.RamificationGroup

/-!
# Valuation independence of Galois groups (Kuhlmann, §13.2)

For a henselian valued field `(K, v)` and a (possibly infinite) Galois extension `L/K` inside
`AlgebraicClosure K`, this file defines valuation independence of `Gal(L/K)` and proves:

* `ValuativeRel.isValuationIndependent_iff` (**Kuhlmann, §13.2, Lemma 13.7**): reduction of
  valuation independence to coefficients of valuation `1` (additive value `0`), for `n ≥ 1`.
* `ValuativeRel.isValuationIndependent_iff_ramificationGroup_eq_bot`: `Gal(L/K)` is valuation
  independent if and only if the ramification group `G^r(L/K, v)` is trivial.
* `ValuativeRel.isTame_iff_isValuationIndependent` (**Kuhlmann, §13.2, Theorem 13.8**): a
  (possibly infinite) Galois extension `L/K` of a henselian valued field is tame if and only if
  `Gal(L/K)` is valuation independent.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.2, Lemma 13.7 and Theorem 13.8.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable (K) in
/-- For a henselian valued field `(K, v)` and an intermediate field `L` of `AlgebraicClosure K / K`,
the Galois group `L ≃ₐ[K] L` is **valuation independent** when for every `n : ℕ`,
every injective
family `σ : Fin n → (L ≃ₐ[K] L)` of distinct `K`-automorphisms of `L`, and every family
`c : Fin n → AlgebraicClosure K`, there exists a nonzero `d : L` such that
`v(∑ i, σ i d * c i) = sup_i v(σ i d * c i)` for the unique extension `v` of the valuation to
`AlgebraicClosure K` (in multiplicative notation; `min` in Kuhlmann's additive notation)
(Kuhlmann, §13.2). -/
def IsValuationIndependent (L : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K
  ∀ (n : ℕ) (σ : Fin n → (L ≃ₐ[K] L)), Function.Injective σ →
    ∀ (c : Fin n → K̃), ∃ d : L, d ≠ 0 ∧
      valuation K̃ (∑ i, (σ i d : K̃) * c i) =
        Finset.univ.sup (fun i ↦ valuation K̃ ((σ i d : K̃) * c i))

section Helpers

private theorem mem_decompositionSubgroup_of_isHenselian (L : IntermediateField K K̃)
    (σ : L ≃ₐ[K] L) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    σ ∈ (valuation L).valuationSubring.decompositionSubgroup K := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let vL : ValuativeRel L := ValuativeRel.comap (algebraMap L K̃)
  have hKL : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have hKσ : @ValuativeExtension K L _ _ _ (ValuativeRel.comap σ.toRingHom) _ :=
    @ValuativeExtension.mk K L _ _ _ (ValuativeRel.comap σ.toRingHom) _ fun a b ↦ by
      have hc : @vle L _ (ValuativeRel.comap σ.toRingHom)
          (algebraMap K L a) (algebraMap K L b) ↔
          σ (algebraMap K L a) ≤ᵥ σ (algebraMap K L b) :=
        @ValuativeRel.comap_vle_iff L L _ _ vL σ.toRingHom _ _
      rw [hc, AlgEquiv.commutes, AlgEquiv.commutes]
      exact hKL.vle_iff_vle a b
  have hsub := IsHenselian.subsingleton_extensions (K := K) (L := L)
  have heq : ValuativeRel.comap σ.toRingHom = vL :=
    congrArg Subtype.val
      (Subsingleton.elim (⟨ValuativeRel.comap σ.toRingHom, hKσ⟩ : extensions K L)
        (⟨vL, hKL⟩ : extensions K L))
  rw [ValuationSubring.mem_decompositionSubgroup_iff_forall_mem]
  intro x
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff,
    ← map_one (valuation L), ← (valuation L).vle_iff_le, ← (valuation L).vle_iff_le]
  have hcomap : (@vle L _ (ValuativeRel.comap σ.toRingHom) x 1) ↔ (σ x ≤ᵥ (1 : L)) := by
    rw [ValuativeRel.comap_vle_iff]
    change (σ x ≤ᵥ σ 1) ↔ (σ x ≤ᵥ (1 : L))
    rw [map_one]
  rw [← hcomap, heq]

private theorem valuation_algEquiv_apply_L (L : IntermediateField K K̃)
    (σ : L ≃ₐ[K] L) (x : L) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    valuation L (σ x) = valuation L x := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hσ := mem_decompositionSubgroup_of_isHenselian L σ
    have hmem : σ x / x ∈ (valuation L).valuationSubring :=
      ValuationSubring.div_mem_of_mem_decompositionSubgroup hσ (Units.mk0 x hx)
    have hnot : σ x / x ∉ (valuation L).valuationSubring.nonunits :=
      ValuationSubring.div_notMem_nonunits_of_mem_decompositionSubgroup hσ (Units.mk0 x hx)
    have hle : valuation L (σ x / x) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hmem
    have hnotlt : ¬ valuation L (σ x / x) < 1 := fun h ↦
      hnot (mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr h)
    have heq : valuation L (σ x / x) = 1 := le_antisymm hle (le_of_not_gt hnotlt)
    rw [map_div₀] at heq
    exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hx)).mp heq

/-- For a henselian valued field `(K, v)`, every `K`-automorphism of `L` preserves the unique
extension of `v` to `AlgebraicClosure K` (Kuhlmann, §13.2). -/
theorem valuation_algEquiv_apply (L : IntermediateField K K̃) (σ : L ≃ₐ[K] L) (x : L) :
    letI := absoluteValuativeRel K
    valuation K̃ (σ x : K̃) = valuation K̃ (x : K̃) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension L K̃ := ValuativeExtension.of_comap L _
  change valuation K̃ (algebraMap L K̃ (σ x)) = valuation K̃ (algebraMap L K̃ x)
  rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃),
    ← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃),
    valuation_algEquiv_apply_L L σ x]

omit [ValuativeRel K] [IsHenselian K] in
private theorem valuation_sum_lt {ι : Type*} [ValuativeRel K̃] (s : Finset ι)
    (f : ι → K̃) {M : ValueGroupWithZero K̃} (hM : 0 < M)
    (hf : ∀ i ∈ s, valuation K̃ (f i) < M) :
    valuation K̃ (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K̃) _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

end Helpers

section Lemma137

/-- **Kuhlmann, §13.2, Lemma 13.7**: for a henselian valued field `(K, v)` and an intermediate
field `L` of `AlgebraicClosure K / K`, `Gal(L/K)` is valuation independent if and only if for
every `n ≥ 1`, every injective family `σ : Fin n → (L ≃ₐ[K] L)`, and every family
`c : Fin n → AlgebraicClosure K` with `v(c i) = 1` for all `i`, there exists a nonzero `d : L`
such that `v(∑ i, σ i d * c i) = v(d)`. -/
theorem isValuationIndependent_iff (L : IntermediateField K K̃) :
    IsValuationIndependent K L ↔
      letI := absoluteValuativeRel K
      ∀ (n : ℕ), 0 < n → ∀ (σ : Fin n → (L ≃ₐ[K] L)), Function.Injective σ →
        ∀ (c : Fin n → K̃), (∀ i, valuation K̃ (c i) = 1) →
          ∃ d : L, d ≠ 0 ∧
            valuation K̃ (∑ i, (σ i d : K̃) * c i) = valuation K̃ (d : K̃) := by
  let := absoluteValuativeRel K
  constructor
  · intro h n hn σ hσ c hc
    obtain ⟨d, hd0, hd⟩ := h n σ hσ c
    refine ⟨d, hd0, ?_⟩
    rw [hd]
    have hconst : ∀ i : Fin n,
        valuation K̃ ((σ i d : K̃) * c i) = valuation K̃ (d : K̃) := by
      intro i
      rw [map_mul, valuation_algEquiv_apply L (σ i) d, hc i, mul_one]
    simp_rw [hconst]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sup_const Finset.univ_nonempty (valuation K̃ (d : K̃))
  · intro h n σ hσ c
    classical
    set M : ValueGroupWithZero K̃ := Finset.univ.sup (fun i ↦ valuation K̃ (c i))
    by_cases hM : M = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      have hc0 : ∀ i : Fin n, c i = 0 := fun i ↦ by
        have hle : valuation K̃ (c i) ≤ 0 := by
          rw [← hM]
          exact Finset.le_sup (f := fun j ↦ valuation K̃ (c j)) (Finset.mem_univ i)
        exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
      simp only [hc0, mul_zero, Finset.sum_const_zero, map_zero]
      exact le_antisymm zero_le (Finset.sup_le fun _ _ ↦ le_rfl)
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hM (by simp [M, hempty, bot_eq_zero])
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ valuation K̃ (c i))
      have ha_val : valuation K̃ (c i₀) = M := hi₀.symm
      have ha0 : c i₀ ≠ 0 := (Valuation.ne_zero_iff _).mp (ha_val.symm ▸ hM)
      set S : Finset (Fin n) := Finset.univ.filter (fun i ↦ valuation K̃ (c i) = M)
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ha_val⟩
      have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀S⟩
      let e : Fin S.card ≃ S := S.equivFin.symm
      let σ' : Fin S.card → (L ≃ₐ[K] L) := fun j ↦ σ (e j).1
      have hσ' : Function.Injective σ' := hσ.comp (Subtype.val_injective.comp e.injective)
      let c' : Fin S.card → K̃ := fun j ↦ c (e j).1 / c i₀
      have hc' : ∀ j : Fin S.card, valuation K̃ (c' j) = 1 := fun j ↦ by
        have hj : valuation K̃ (c (e j).1) = M := (Finset.mem_filter.mp (e j).2).2
        rw [map_div₀, hj, ha_val, div_self hM]
      obtain ⟨d, hd0, hd⟩ := h S.card hS_pos σ' hσ' c' hc'
      refine ⟨d, hd0, ?_⟩
      have hsumS : ∑ i ∈ S, (σ i d : K̃) * c i =
          c i₀ * ∑ j : Fin S.card, (σ' j d : K̃) * c' j := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij' (fun j ↦ (e j).1)
          (fun i ↦ if hi : i ∈ S then e.symm ⟨i, hi⟩ else ⟨0, hS_pos⟩)
          (fun j _ ↦ (e j).2) (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ by simp) (fun i hi ↦ by simp [hi]) (fun j _ ↦ ?_)
        dsimp only [σ', c']
        field_simp [ha0]
      have hvalS : valuation K̃ (∑ i ∈ S, (σ i d : K̃) * c i) =
          M * valuation K̃ (d : K̃) := by
        rw [hsumS, map_mul, ha_val, hd]
      have hd_pos : 0 < valuation K̃ (d : K̃) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simpa using hd0))
      have hM_pos : 0 < M := zero_lt_iff.mpr hM
      have hvalSc : valuation K̃ (∑ i ∈ Sᶜ, (σ i d : K̃) * c i) <
          M * valuation K̃ (d : K̃) := by
        refine valuation_sum_lt Sᶜ _ (mul_pos hM_pos hd_pos) fun i hi ↦ ?_
        have hnotS : valuation K̃ (c i) ≠ M := by
          intro heq
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hlt : valuation K̃ (c i) < M :=
          lt_of_le_of_ne
            (Finset.le_sup (f := fun j ↦ valuation K̃ (c j)) (Finset.mem_univ i)) hnotS
        rw [map_mul, valuation_algEquiv_apply L (σ i) d, mul_comm]
        exact lt_of_le_of_ne (mul_le_mul' hlt.le le_rfl)
          (fun h ↦ hlt.ne (mul_right_cancel₀ hd_pos.ne' h))
      have hsplit : ∑ i : Fin n, (σ i d : K̃) * c i =
          (∑ i ∈ S, (σ i d : K̃) * c i) + ∑ i ∈ Sᶜ, (σ i d : K̃) * c i :=
        (Finset.sum_add_sum_compl S _).symm
      have hlhs : valuation K̃ (∑ i : Fin n, (σ i d : K̃) * c i) =
          M * valuation K̃ (d : K̃) := by
        rw [hsplit, Valuation.map_add_eq_of_lt_left (valuation K̃) (hvalS.symm ▸ hvalSc), hvalS]
      have hrhs : Finset.univ.sup (fun i ↦ valuation K̃ ((σ i d : K̃) * c i)) =
          M * valuation K̃ (d : K̃) := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ ↦ ?_
          rw [map_mul, valuation_algEquiv_apply L (σ i) d, mul_comm]
          exact mul_le_mul'
            (Finset.le_sup (f := fun j ↦ valuation K̃ (c j)) (Finset.mem_univ i)) le_rfl
        · calc M * valuation K̃ (d : K̃)
              = valuation K̃ (d : K̃) * valuation K̃ (c i₀) := by rw [ha_val, mul_comm]
            _ = valuation K̃ ((σ i₀ d : K̃) * c i₀) := by
                rw [map_mul, valuation_algEquiv_apply L (σ i₀) d]
            _ ≤ Finset.univ.sup (fun i ↦ valuation K̃ ((σ i d : K̃) * c i)) :=
                Finset.le_sup (f := fun i ↦ valuation K̃ ((σ i d : K̃) * c i))
                  (Finset.mem_univ i₀)
      rw [hlhs, hrhs]

end Lemma137

section Theorem138

/-- For a henselian base `K`, `σ d / d` lies in `𝒪[K̃]` for every `σ ∈ Gal(L/K)`
and `d ∈ Lˣ`
(Kuhlmann, §13.2). -/
theorem div_mem_valuationSubring_Ktilde (L : IntermediateField K K̃)
    (σ : L ≃ₐ[K] L) (d : Lˣ) :
    letI := absoluteValuativeRel K
    ((σ d / d : L) : K̃) ∈ 𝒪[K̃] := by
  let := absoluteValuativeRel K
  change valuation K̃ ((σ d : K̃) / (d : K̃)) ≤ 1
  rw [map_div₀, valuation_algEquiv_apply L σ d,
    div_self ((Valuation.ne_zero_iff _).mpr (by simp))]

/-- The character `χ_σ : Lˣ →* 𝓀[K̃]` sending `d ↦ (σ d / d)̄` in the residue field of
`AlgebraicClosure K` (Kuhlmann, §7.1 (7.9), §13.2). -/
noncomputable def galoisValuationChar (L : IntermediateField K K̃) (σ : L ≃ₐ[K] L) :
    letI := absoluteValuativeRel K
    Lˣ →* 𝓀[K̃] :=
  letI := absoluteValuativeRel K
  { toFun := fun d ↦
      IsLocalRing.residue 𝒪[K̃]
        ⟨((σ d / d : L) : K̃), div_mem_valuationSubring_Ktilde L σ d⟩
    map_one' := by
      have h1 : (⟨((σ (1 : Lˣ) / (1 : Lˣ) : L) : K̃),
          div_mem_valuationSubring_Ktilde L σ 1⟩ : 𝒪[K̃]) = 1 := by
        apply Subtype.ext
        simp
      rw [h1, map_one]
    map_mul' := fun a b ↦ by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      change ((σ (a * b : Lˣ) / (a * b : Lˣ) : L) : K̃) =
        ((σ a / a : L) : K̃) * ((σ b / b : L) : K̃)
      simp only [Units.val_mul, map_mul, IntermediateField.coe_mul, IntermediateField.coe_div]
      ring }

omit [ValuativeRel K] [IsHenselian K] in
private theorem mem_maximalIdeal_iff_valuation_lt_one [ValuativeRel K̃] (x : 𝒪[K̃]) :
    x ∈ 𝓂[K̃] ↔ valuation K̃ (x : K̃) < 1 := by
  change x ∈ IsLocalRing.maximalIdeal (valuation K̃).valuationSubring ↔ _
  rw [← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_valuationSubring_iff_valuation_lt_one]

/-- Two automorphisms `σ, τ ∈ Gal(L/K)` induce the same character `χ_σ = χ_τ` if and only if
`σ⁻¹ * τ` belongs to the ramification group `G^r(L/K, v)` (Kuhlmann, §7.1, §13.2). -/
theorem galoisValuationChar_eq_iff (L : IntermediateField K K̃) (σ τ : L ≃ₐ[K] L) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    galoisValuationChar L σ = galoisValuationChar L τ ↔
      σ⁻¹ * τ ∈ ramificationGroup K (L := L) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension L K̃ := ValuativeExtension.of_comap L _
  rw [MonoidHom.ext_iff, mem_ramificationGroup_iff_valuation_lt]
  constructor
  · intro h x hx0
    have hres := h (Units.mk0 x hx0)
    change IsLocalRing.residue 𝒪[K̃] ⟨((σ x / x : L) : K̃), _⟩ =
      IsLocalRing.residue 𝒪[K̃] ⟨((τ x / x : L) : K̃), _⟩ at hres
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_valuation_lt_one] at hres
    have hltK : valuation K̃ (algebraMap L K̃ ((τ x - σ x) / x)) < 1 := by
      have heq : ((⟨((σ x / x : L) : K̃),
            div_mem_valuationSubring_Ktilde L σ (Units.mk0 x hx0)⟩ -
          ⟨((τ x / x : L) : K̃),
            div_mem_valuationSubring_Ktilde L τ (Units.mk0 x hx0)⟩ : 𝒪[K̃]) : K̃) =
          -algebraMap L K̃ ((τ x - σ x) / x) := by
        change algebraMap L K̃ (σ x / x) - algebraMap L K̃ (τ x / x) =
          -algebraMap L K̃ ((τ x - σ x) / x)
        rw [← map_sub, ← map_neg]
        congr 1
        ring
      rwa [heq, Valuation.map_neg] at hres
    have hltL : valuation L ((τ x - σ x) / x) < 1 := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃),
        ← map_one (ValuativeExtension.mapValueGroupWithZero L K̃)] at hltK
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := K̃)).lt_iff_lt.mp
        hltK
    have hx_pos : 0 < valuation L x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
    rw [map_div₀, div_lt_one₀ hx_pos] at hltL
    have hinv : (σ⁻¹ * τ) x - x = σ⁻¹ (τ x - σ x) := by
      simp [AlgEquiv.mul_apply]
    rw [hinv, valuation_algEquiv_apply_L L σ⁻¹ (τ x - σ x)]
    exact hltL
  · intro h d
    have hltL : valuation L ((σ⁻¹ * τ) d - d) < valuation L d := h d.1 d.ne_zero
    have hinv : (σ⁻¹ * τ) d - d = σ⁻¹ (τ d - σ d) := by
      simp [AlgEquiv.mul_apply]
    rw [hinv, valuation_algEquiv_apply_L L σ⁻¹ (τ d - σ d)] at hltL
    have hd_pos : 0 < valuation L d := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr d.ne_zero)
    have hdivL : valuation L ((σ d - τ d) / d) < 1 := by
      rw [map_div₀, div_lt_one₀ hd_pos, ← Valuation.map_neg, neg_sub]
      exact hltL
    have hdivK : valuation K̃ ((σ d / d - τ d / d : L) : K̃) < 1 := by
      have heq : ((σ d / d - τ d / d : L) : K̃) = algebraMap L K̃ ((σ d - τ d) / d) := by
        change ((σ d / d - τ d / d : L) : K̃) = (((σ d - τ d) / d : L) : K̃)
        congr 1
        ring
      rw [heq, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃),
        ← map_one (ValuativeExtension.mapValueGroupWithZero L K̃)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := K̃) hdivL
    change IsLocalRing.residue 𝒪[K̃] ⟨((σ d / d : L) : K̃), _⟩ =
      IsLocalRing.residue 𝒪[K̃] ⟨((τ d / d : L) : K̃), _⟩
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_valuation_lt_one]
    exact hdivK

/-- The character map `σ ↦ χ_σ` is injective if and only if `G^r(L/K, v)` is trivial
(Kuhlmann, §13.2, Theorem 13.8). -/
theorem galoisValuationChar_injective_iff (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    Function.Injective (galoisValuationChar L) ↔
      ramificationGroup K (L := L) = ⊥ := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  constructor
  · intro hinj
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have h1 : (1 : L ≃ₐ[K] L)⁻¹ * σ ∈ ramificationGroup K (L := L) := by simpa using hσ
    exact (hinj ((galoisValuationChar_eq_iff L 1 σ).mpr h1)).symm
  · intro hbot σ τ hEq
    have hmem := (galoisValuationChar_eq_iff L σ τ).mp hEq
    rw [hbot, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem

/-- **Kuhlmann, §13.2, Theorem 13.8** (ramification group form): for a henselian valued field
`(K, v)` and an intermediate field `L` of `AlgebraicClosure K / K`, `Gal(L/K)` is valuation
independent if and only if the ramification group `G^r(L/K, v)` is trivial. -/
theorem isValuationIndependent_iff_ramificationGroup_eq_bot (L : IntermediateField K K̃) :
    IsValuationIndependent K L ↔
      (letI := absoluteValuativeRel K
       letI := ValuativeRel.comap (algebraMap L K̃)
       ramificationGroup K (L := L) = ⊥) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension L K̃ := ValuativeExtension.of_comap L _
  rw [isValuationIndependent_iff L]
  constructor
  · intro h
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    by_contra hne
    let τ : Fin 2 → (L ≃ₐ[K] L) := ![σ, 1]
    have hτ : Function.Injective τ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne (by simpa [τ] using hij)).elim
      · exact (hne (by simpa [τ] using hij.symm)).elim
      · rfl
    let c : Fin 2 → K̃ := ![1, -1]
    have hc : ∀ i : Fin 2, valuation K̃ (c i) = 1 := by
      intro i
      fin_cases i <;> simp [c]
    obtain ⟨d, hd0, hd⟩ := h 2 (by omega) τ hτ c hc
    have hsum : ∑ i : Fin 2, (τ i d : K̃) * c i = algebraMap L K̃ (σ d - d) := by
      simp [Fin.sum_univ_two, τ, c, sub_eq_add_neg]
    rw [hsum] at hd
    have hltL : valuation L (σ d - d) < valuation L d :=
      (mem_ramificationGroup_iff_valuation_lt.mp hσ) d hd0
    have hltK : valuation K̃ (algebraMap L K̃ (σ d - d)) < valuation K̃ (d : K̃) := by
      change valuation K̃ (algebraMap L K̃ (σ d - d)) < valuation K̃ (algebraMap L K̃ d)
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃),
        ← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := K̃)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := K̃) hltL
    exact hltK.ne hd
  · intro hbot n hn σ hσ c hc
    have hinj : Function.Injective (galoisValuationChar L) :=
      (galoisValuationChar_injective_iff L).mpr hbot
    have hcomp_inj : Function.Injective (fun i : Fin n ↦ galoisValuationChar L (σ i)) :=
      hinj.comp hσ
    have hli : LinearIndependent 𝓀[K̃]
        (fun i : Fin n ↦ (galoisValuationChar L (σ i) : Lˣ → 𝓀[K̃])) :=
      (linearIndependent_monoidHom Lˣ 𝓀[K̃]).comp _ hcomp_inj
    have hc_mem : ∀ i : Fin n, c i ∈ 𝒪[K̃] := fun i ↦
      (Valuation.mem_valuationSubring_iff _ _).mpr (hc i).le
    let cBar : Fin n → 𝓀[K̃] := fun i ↦ IsLocalRing.residue 𝒪[K̃] ⟨c i, hc_mem i⟩
    have hcBar_ne : cBar ⟨0, hn⟩ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one] at h0
      exact (hc ⟨0, hn⟩ ▸ h0).false
    have hcomb_ne :
        ∑ i : Fin n, cBar i • (galoisValuationChar L (σ i) : Lˣ → 𝓀[K̃]) ≠ 0 := by
      intro hzero
      exact hcBar_ne (Fintype.linearIndependent_iff.mp hli cBar hzero ⟨0, hn⟩)
    have ⟨d, hd_ne⟩ :
        ∃ d : Lˣ, ∑ i : Fin n, cBar i * galoisValuationChar L (σ i) d ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcomb_ne
      ext d
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall d
    refine ⟨d.1, d.ne_zero, ?_⟩
    let sElem : 𝒪[K̃] := ∑ i : Fin n,
      ⟨c i, hc_mem i⟩ *
        ⟨((σ i d / d : L) : K̃), div_mem_valuationSubring_Ktilde L (σ i) d⟩
    have hs_res : IsLocalRing.residue 𝒪[K̃] sElem ≠ 0 := by
      dsimp only [sElem]
      rw [map_sum]
      simp only [map_mul]
      exact hd_ne
    have hs_notlt : ¬ valuation K̃ (sElem : K̃) < 1 := fun hlt ↦
      hs_res ((IsLocalRing.residue_eq_zero_iff sElem).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one sElem).mpr hlt))
    have hs_le : valuation K̃ (sElem : K̃) ≤ 1 := sElem.2
    have hs_eq : valuation K̃ (sElem : K̃) = 1 := le_antisymm hs_le (le_of_not_gt hs_notlt)
    have hs_val : (sElem : K̃) = (∑ i : Fin n, (σ i d : K̃) * c i) / (d : K̃) := by
      have hcoe : (sElem : K̃) = ∑ i : Fin n, c i * ((σ i d / d : L) : K̃) := by
        change (𝒪[K̃].subtype sElem) = _
        rw [map_sum]
        rfl
      rw [hcoe, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [IntermediateField.coe_div]
      ring
    rw [hs_val, map_div₀] at hs_eq
    have hdK0 : valuation K̃ (d : K̃) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (by simp)
    exact (div_eq_one_iff_eq hdK0).mp hs_eq

/-- For a (possibly infinite) Galois extension `L/K` of a henselian valued field inside
`AlgebraicClosure K`, `L/K` is tame if and only if its ramification group `G^r(L/K, v)` is
trivial (Kuhlmann, §13.2, Theorem 13.8). -/
theorem isTame_iff_ramificationGroup_eq_bot (L : IntermediateField K K̃) [IsGalois K L] :
    IsTame K L ↔
      (letI := absoluteValuativeRel K
       letI := ValuativeRel.comap (algebraMap L K̃)
       ramificationGroup K (L := L) = ⊥) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  rw [isTame_iff_le_absoluteRamificationField L]
  constructor
  · intro hle
    have hinf : absoluteRamificationField K ⊓ L = L := inf_eq_right.mpr hle
    rw [absoluteRamificationField_inf_eq_lift L] at hinf
    have htop : ramificationField K (L := L) = ⊤ := by
      ext x
      simp only [IntermediateField.mem_top, iff_true]
      exact (IntermediateField.mem_lift x).mp (hinf.symm ▸ x.2)
    rw [← fixingSubgroup_ramificationField (K := K) (L := L), htop]
    ext σ; simp [AlgEquiv.ext_iff]
  · intro hbot
    have htop : ramificationField K (L := L) = ⊤ := by
      rw [ramificationField_eq_fixedField (K := K) (L := L), hbot]
      ext x; simp
    have hinf : absoluteRamificationField K ⊓ L = L := by
      rw [absoluteRamificationField_inf_eq_lift L, htop]
      ext x
      exact ⟨fun hx ↦ IntermediateField.lift_le _ hx,
        fun hx ↦ (IntermediateField.mem_lift (⟨x, hx⟩ : L)).mpr trivial⟩
    exact inf_eq_right.mp hinf

/-- **Kuhlmann, §13.2, Theorem 13.8**: a (possibly infinite) Galois extension `(L/K, v)` of a
henselian valued field is tame if and only if its Galois group `Gal(L/K)` is valuation
independent. -/
theorem isTame_iff_isValuationIndependent (L : IntermediateField K K̃) [IsGalois K L] :
    IsTame K L ↔ IsValuationIndependent K L :=
  (isTame_iff_ramificationGroup_eq_bot L).trans
    (isValuationIndependent_iff_ramificationGroup_eq_bot L).symm

end Theorem138

end ValuativeRel
