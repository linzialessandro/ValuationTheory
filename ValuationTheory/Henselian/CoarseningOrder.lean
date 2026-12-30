/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningBasic
public import ValuationTheory.Tame.ComposedValuation
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Coarsening order, independence, finest common coarsening, and chain bounds

Foundation for Kuhlmann §§9.13–9.14:

* Conversion `ValuativeRel.ofValuationSubring : ValuationSubring K → ValuativeRel K` and the
  order isomorphism between coarsenings of a valuative relation and overrings of its ring.
* Partial order properties of `IsCoarsening` (`isCoarsening_refl` is re-exported from
  `ValuationTheory.Tame.CoarseningImmediate`; we add `isCoarsening_trans`,
  `isCoarsening_antisymm`, and totality `isCoarsening_total` for coarsenings of a common `v`).
* Triviality (`IsTrivial`), comparability (`IsComparable`), and independence (`IsIndependent`).
* Finest common coarsening (`finestCommonCoarsening`) and its universal property.
* Chain infimum (`coarseningInf`, union of valuation rings) and chain supremum (`coarseningSup`,
  intersection of valuation rings) for a nonempty family of coarsenings of a fixed valuation.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §§9.13–9.14.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

/-! ### Conversion between `ValuationSubring K` and `ValuativeRel K` -/

/-- The valuative relation on `K` induced by a valuation subring `A : ValuationSubring K`.
(Kuhlmann, §§9.13–9.14) -/
@[instance_reducible]
def ofValuationSubring (A : ValuationSubring K) : ValuativeRel K :=
  ValuativeRel.ofValuation A.valuation

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem ofValuationSubring_vle_one_iff (A : ValuationSubring K) (x : K) :
    (ofValuationSubring A).vle x 1 ↔ x ∈ A := by
  change A.valuation x ≤ A.valuation 1 ↔ x ∈ A
  rw [map_one, ValuationSubring.valuation_le_one_iff]

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem ofValuationSubring_vle_iff (A : ValuationSubring K) (x y : K) :
    (ofValuationSubring A).vle x y ↔ (y = 0 → x = 0) ∧ (y ≠ 0 → x / y ∈ A) := by
  by_cases hy : y = 0
  · subst hy
    change A.valuation x ≤ A.valuation 0 ↔ _
    refine ⟨fun h ↦ ⟨fun _ ↦ A.valuation.zero_iff.mp (le_zero_iff.mp (by rwa [map_zero] at h)),
      fun h0 ↦ (h0 rfl).elim⟩, fun h ↦ by rw [h.1 rfl]⟩
  · rw [← @div_vle_one_iff K _ (ofValuationSubring A) x y hy, ofValuationSubring_vle_one_iff]
    exact ⟨fun h ↦ ⟨fun h0 ↦ (hy h0).elim, fun _ ↦ h⟩, fun h ↦ h.2 hy⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem integer_ofValuationSubring (A : ValuationSubring K) :
    (letI := ofValuationSubring A; 𝒪[K]) = A.toSubring :=
  congrArg ValuationSubring.toSubring (valuationSubring_ofValuation A)

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem ofValuationSubring_integer (v : ValuativeRel K) :
    ofValuationSubring (letI := v; (valuation K).valuationSubring) = v :=
  (valuationSubringEquiv K).left_inv v

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem mem_integer_iff_vle_one (v : ValuativeRel K) (x : K) :
    (letI := v; x ∈ 𝒪[K]) ↔ v.vle x 1 := by
  let := v
  rw [Valuation.mem_integer_iff, ← map_one (valuation K)]
  exact (valuation K).vle_iff_le.symm

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem mem_integer_ofValuationSubring_iff (A : ValuationSubring K) (x : K) :
    (letI := ofValuationSubring A; x ∈ 𝒪[K]) ↔ x ∈ A :=
  (mem_integer_iff_vle_one (ofValuationSubring A) x).trans (ofValuationSubring_vle_one_iff A x)

/-! ### Coarsening partial order -/

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_iff_integer_le (v w : ValuativeRel K) :
    IsCoarsening v w ↔ (letI := v; 𝒪[K]) ≤ (letI := w; 𝒪[K]) := by
  constructor
  · intro h x hx
    exact (mem_integer_iff_vle_one w x).mpr (h x 1 ((mem_integer_iff_vle_one v x).mp hx))
  · intro hle x y hxy
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := (@vle_zero_iff K _ v x).mp hxy
      subst hx
      exact w.vle_refl 0
    · have hdiv : v.vle (x / y) 1 := (@div_vle_one_iff K _ v x y hy).mpr hxy
      exact (@div_vle_one_iff K _ w x y hy).mp
        ((mem_integer_iff_vle_one w (x / y)).mp
          (hle ((mem_integer_iff_vle_one v (x / y)).mpr hdiv)))

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_iff_vle_one (v w : ValuativeRel K) :
    IsCoarsening v w ↔ ∀ x : K, v.vle x 1 → w.vle x 1 := by
  rw [isCoarsening_iff_integer_le]
  exact ⟨fun h x hx ↦ (mem_integer_iff_vle_one w x).mp (h ((mem_integer_iff_vle_one v x).mpr hx)),
    fun h x hx ↦ (mem_integer_iff_vle_one w x).mpr (h x ((mem_integer_iff_vle_one v x).mp hx))⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_trans {v w u : ValuativeRel K}
    (hvw : IsCoarsening v w) (hwu : IsCoarsening w u) : IsCoarsening v u :=
  IsCoarsening.trans hvw hwu

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_antisymm {v w : ValuativeRel K}
    (hvw : IsCoarsening v w) (hwv : IsCoarsening w v) : v = w := by
  ext x y
  exact ⟨hvw x y, hwv x y⟩

/-- Any two coarsenings of the same valuative relation are comparable. (Kuhlmann, §§9.13–9.14) -/
theorem isCoarsening_total {v w₁ w₂ : ValuativeRel K}
    (h₁ : IsCoarsening v w₁) (h₂ : IsCoarsening v w₂) :
    IsCoarsening w₁ w₂ ∨ IsCoarsening w₂ w₁ := by
  rw [isCoarsening_iff_vle_one, isCoarsening_iff_vle_one]
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha₁, ha₂⟩, ⟨b, hb₂, hb₁⟩⟩ := h
  rcases v.vle_total a b with hab | hba
  · exact ha₂ (w₂.vle_trans (h₂ a b hab) hb₂)
  · exact hb₁ (w₁.vle_trans (h₁ b a hba) ha₁)

/-! ### Triviality, comparability, and independence -/

/-- A valuative relation is trivial if its value group of units is a subsingleton.
(Kuhlmann, §§9.13–9.14) -/
def IsTrivial (w : ValuativeRel K) : Prop :=
  Subsingleton (letI := w; (ValueGroupWithZero K)ˣ)

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isTrivial_iff_integer_eq_top (w : ValuativeRel K) :
    IsTrivial w ↔ (letI := w; 𝒪[K]) = ⊤ := by
  let := w
  constructor
  · intro hw
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx
      exact 𝒪[K].zero_mem
    · let u : (ValueGroupWithZero K)ˣ :=
        Units.mk0 (valuation K x) ((Valuation.ne_zero_iff _).mpr hx)
      have hu : u = 1 := @Subsingleton.elim _ hw u 1
      have hv : valuation K x = 1 := by
        simpa [u] using congrArg Units.val hu
      exact (Valuation.mem_integer_iff _ _).mpr (le_of_eq hv)
  · intro htop
    have h1 (u : (ValueGroupWithZero K)ˣ) : u = 1 := by
      obtain ⟨x, hx⟩ := valuation_surjective (K := K) (u : ValueGroupWithZero K)
      have hx0 : x ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero])
      have hle : w.vle x 1 := (mem_integer_iff_vle_one w x).mp (htop ▸ Subring.mem_top x)
      have hinv : w.vle x⁻¹ 1 := (mem_integer_iff_vle_one w x⁻¹).mp (htop ▸ Subring.mem_top x⁻¹)
      have hge : w.vle 1 x := (@inv_vle_one K _ w x hx0).mp hinv
      have hv : valuation K x = 1 :=
        le_antisymm ((valuation K).vle_one_iff.mp hle) ((valuation K).one_vle_iff.mp hge)
      exact Units.ext (hx.symm.trans hv)
    exact ⟨fun u₁ u₂ ↦ (h1 u₁).trans (h1 u₂).symm⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isTrivial_of_isCoarsening {v w : ValuativeRel K}
    (h : IsCoarsening v w) (hv : IsTrivial v) : IsTrivial w := by
  rw [isTrivial_iff_integer_eq_top] at hv ⊢
  exact top_unique (hv ▸ (isCoarsening_iff_integer_le v w).mp h)

/-- Two valuative relations are comparable if one is a coarsening of the other.
(Kuhlmann, §§9.13–9.14) -/
def IsComparable (v₁ v₂ : ValuativeRel K) : Prop :=
  IsCoarsening v₁ v₂ ∨ IsCoarsening v₂ v₁

/-- Two valuative relations are independent if their only common coarsening is the trivial one.
(Kuhlmann, §§9.13–9.14) -/
def IsIndependent (v₁ v₂ : ValuativeRel K) : Prop :=
  ∀ w : ValuativeRel K, IsCoarsening v₁ w → IsCoarsening v₂ w → IsTrivial w

/-! ### Finest common coarsening -/

/-- The valuation subring generated by the valuation rings of `v₁` and `v₂`.
(Kuhlmann, §§9.13–9.14) -/
def finestCommonCoarseningSubring (v₁ v₂ : ValuativeRel K) : ValuationSubring K :=
  ValuationSubring.ofLE
    (letI := v₁; (valuation K).valuationSubring)
    (Subring.closure ((letI := v₁; (𝒪[K] : Set K)) ∪ (letI := v₂; (𝒪[K] : Set K))))
    (fun _ hx ↦ Subring.subset_closure (Or.inl hx))

/-- The finest common coarsening of two valuative relations `v₁` and `v₂`.
(Kuhlmann, Corollary 9.45) -/
@[instance_reducible]
def finestCommonCoarsening (v₁ v₂ : ValuativeRel K) : ValuativeRel K :=
  ofValuationSubring (finestCommonCoarseningSubring v₁ v₂)

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_finestCommonCoarsening_left (v₁ v₂ : ValuativeRel K) :
    IsCoarsening v₁ (finestCommonCoarsening v₁ v₂) :=
  (isCoarsening_iff_integer_le _ _).mpr fun x hx ↦
    (mem_integer_ofValuationSubring_iff (finestCommonCoarseningSubring v₁ v₂) x).mpr
      (Subring.subset_closure (Or.inl hx))

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_finestCommonCoarsening_right (v₁ v₂ : ValuativeRel K) :
    IsCoarsening v₂ (finestCommonCoarsening v₁ v₂) :=
  (isCoarsening_iff_integer_le _ _).mpr fun x hx ↦
    (mem_integer_ofValuationSubring_iff (finestCommonCoarseningSubring v₁ v₂) x).mpr
      (Subring.subset_closure (Or.inr hx))

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem finestCommonCoarsening_isCoarsening {v₁ v₂ w : ValuativeRel K}
    (h₁ : IsCoarsening v₁ w) (h₂ : IsCoarsening v₂ w) :
    IsCoarsening (finestCommonCoarsening v₁ v₂) w := by
  rw [isCoarsening_iff_integer_le] at h₁ h₂ ⊢
  intro x hx
  have hmem : x ∈ (finestCommonCoarseningSubring v₁ v₂).toSubring :=
    (mem_integer_ofValuationSubring_iff (finestCommonCoarseningSubring v₁ v₂) x).mp hx
  exact (Subring.closure_le.mpr (Set.union_subset h₁ h₂)) hmem

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isIndependent_iff_isTrivial_finestCommonCoarsening (v₁ v₂ : ValuativeRel K) :
    IsIndependent v₁ v₂ ↔ IsTrivial (finestCommonCoarsening v₁ v₂) :=
  ⟨fun h ↦ h _ (isCoarsening_finestCommonCoarsening_left v₁ v₂)
    (isCoarsening_finestCommonCoarsening_right v₁ v₂),
  fun h _ h₁ h₂ ↦ isTrivial_of_isCoarsening (finestCommonCoarsening_isCoarsening h₁ h₂) h⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem finestCommonCoarsening_comm (v₁ v₂ : ValuativeRel K) :
    finestCommonCoarsening v₁ v₂ = finestCommonCoarsening v₂ v₁ :=
  isCoarsening_antisymm
    (finestCommonCoarsening_isCoarsening
      (isCoarsening_finestCommonCoarsening_right v₂ v₁)
      (isCoarsening_finestCommonCoarsening_left v₂ v₁))
    (finestCommonCoarsening_isCoarsening
      (isCoarsening_finestCommonCoarsening_right v₁ v₂)
      (isCoarsening_finestCommonCoarsening_left v₁ v₂))

/-! ### Chain infimum and chain supremum -/

/-- The union of valuation rings of a nonempty family `V` of coarsenings of `v`.
(Kuhlmann, §§9.13–9.14) -/
def coarseningInfSubring (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) : ValuationSubring K where
  carrier := ⋃ w ∈ V, (letI := w; (𝒪[K] : Set K))
  zero_mem' := by
    obtain ⟨w, hw⟩ := hne
    let := w
    exact Set.mem_biUnion hw 𝒪[K].zero_mem
  one_mem' := by
    obtain ⟨w, hw⟩ := hne
    let := w
    exact Set.mem_biUnion hw 𝒪[K].one_mem
  neg_mem' hx := by
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
    let := w
    exact Set.mem_biUnion hw (𝒪[K].neg_mem hxw)
  add_mem' hx hy := by
    obtain ⟨w₁, hw₁, hxw₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w₂, hw₂, hyw₂⟩ := Set.mem_iUnion₂.mp hy
    rcases isCoarsening_total (hV w₁ hw₁) (hV w₂ hw₂) with hle | hle
    · have hxw₂ := (isCoarsening_iff_integer_le w₁ w₂).mp hle hxw₁
      let := w₂
      exact Set.mem_biUnion hw₂ (𝒪[K].add_mem hxw₂ hyw₂)
    · have hyw₁ := (isCoarsening_iff_integer_le w₂ w₁).mp hle hyw₂
      let := w₁
      exact Set.mem_biUnion hw₁ (𝒪[K].add_mem hxw₁ hyw₁)
  mul_mem' hx hy := by
    obtain ⟨w₁, hw₁, hxw₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w₂, hw₂, hyw₂⟩ := Set.mem_iUnion₂.mp hy
    rcases isCoarsening_total (hV w₁ hw₁) (hV w₂ hw₂) with hle | hle
    · have hxw₂ := (isCoarsening_iff_integer_le w₁ w₂).mp hle hxw₁
      let := w₂
      exact Set.mem_biUnion hw₂ (𝒪[K].mul_mem hxw₂ hyw₂)
    · have hyw₁ := (isCoarsening_iff_integer_le w₂ w₁).mp hle hyw₂
      let := w₁
      exact Set.mem_biUnion hw₁ (𝒪[K].mul_mem hxw₁ hyw₁)
  mem_or_inv_mem' x := by
    obtain ⟨w, hw⟩ := hne
    let := w
    rcases Valuation.val_le_one_or_val_inv_le_one (valuation K) x with hx | hx
    · exact Or.inl (Set.mem_biUnion hw hx)
    · exact Or.inr (Set.mem_biUnion hw hx)

/-- The finest common coarsening (chain infimum) of a nonempty family `V` of coarsenings of `v`,
whose valuation ring is the union of the valuation rings in `V`. (Kuhlmann, §§9.13–9.14) -/
@[instance_reducible]
def coarseningInf (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) : ValuativeRel K :=
  ofValuationSubring (coarseningInfSubring v V hV hne)

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem mem_integer_coarseningInf_iff (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) (x : K) :
    (letI := coarseningInf v V hV hne; x ∈ 𝒪[K]) ↔ ∃ w ∈ V, (letI := w; x ∈ 𝒪[K]) :=
  (mem_integer_ofValuationSubring_iff (coarseningInfSubring v V hV hne) x).trans <| by
    change x ∈ ⋃ w ∈ V, (letI := w; (𝒪[K] : Set K)) ↔ _
    exact ⟨fun hx ↦ by
      obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨w, hw, hxw⟩,
    fun ⟨w, hw, hxw⟩ ↦ Set.mem_biUnion hw hxw⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_coarseningInf (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) :
    ∀ w ∈ V, IsCoarsening w (coarseningInf v V hV hne) := by
  intro w hw
  rw [isCoarsening_iff_integer_le]
  intro x hx
  exact (mem_integer_coarseningInf_iff v V hV hne x).mpr ⟨w, hw, hx⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem coarseningInf_isCoarsening (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) {u : ValuativeRel K}
    (hu : ∀ w ∈ V, IsCoarsening w u) :
    IsCoarsening (coarseningInf v V hV hne) u := by
  rw [isCoarsening_iff_integer_le]
  intro x hx
  obtain ⟨w, hw, hxw⟩ := (mem_integer_coarseningInf_iff v V hV hne x).mp hx
  exact (isCoarsening_iff_integer_le w u).mp (hu w hw) hxw

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem (w : ValuativeRel K) (x : K) :
    (letI := w; valuation K x < 1) ↔ x = 0 ∨ (x ≠ 0 ∧ ¬ (letI := w; x⁻¹ ∈ 𝒪[K])) := by
  let := w
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by rw [map_zero]; exact zero_lt_one⟩
  · have hiff : valuation K x < 1 ↔ ¬ x⁻¹ ∈ 𝒪[K] := by
      rw [← (valuation K).vlt_one_iff, ← one_vlt_inv hx, ← not_vle, mem_integer_iff_vle_one]
    exact ⟨fun h ↦ Or.inr ⟨hx, hiff.mp h⟩, fun h ↦ hiff.mpr (h.resolve_left hx).2⟩

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem valuation_lt_one_coarseningInf_iff (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) (x : K) :
    (letI := coarseningInf v V hV hne; valuation K x < 1) ↔
      ∀ w ∈ V, (letI := w; valuation K x < 1) := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem]
  simp_rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem]
  by_cases hx : x = 0
  · exact ⟨fun _ _ _ ↦ Or.inl hx, fun _ ↦ Or.inl hx⟩
  · constructor
    · intro h w hw
      refine Or.inr ⟨hx, fun hmem ↦ (h.resolve_left hx).2 ?_⟩
      exact (mem_integer_coarseningInf_iff v V hV hne x⁻¹).mpr ⟨w, hw, hmem⟩
    · intro h
      refine Or.inr ⟨hx, fun hmem ↦ ?_⟩
      obtain ⟨w, hw, hmemw⟩ := (mem_integer_coarseningInf_iff v V hV hne x⁻¹).mp hmem
      exact ((h w hw).resolve_left hx).2 hmemw

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem mem_maximalIdeal_coarseningInf_iff (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty)
    (x : letI := coarseningInf v V hV hne; 𝒪[K]) :
    (letI := coarseningInf v V hV hne; x ∈ IsLocalRing.maximalIdeal 𝒪[K]) ↔
      ∀ w ∈ V, (letI := w; valuation K (x : K) < 1) := by
  refine Iff.trans ?_ (valuation_lt_one_coarseningInf_iff v V hV hne (x : K))
  let := coarseningInf v V hV hne
  exact mem_maximalIdeal_iff_valuation_lt_one x

/-- The intersection of valuation rings of a family `V` of coarsenings of `v`.
(Kuhlmann, §§9.13–9.14) -/
def coarseningSupSubring (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) : ValuationSubring K where
  carrier := ⋂ w ∈ V, (letI := w; (𝒪[K] : Set K))
  zero_mem' := Set.mem_iInter₂.mpr fun w _ ↦ (letI := w; 𝒪[K].zero_mem)
  one_mem' := Set.mem_iInter₂.mpr fun w _ ↦ (letI := w; 𝒪[K].one_mem)
  neg_mem' hx := Set.mem_iInter₂.mpr fun w hw ↦
    (letI := w; 𝒪[K].neg_mem (Set.mem_iInter₂.mp hx w hw))
  add_mem' hx hy := Set.mem_iInter₂.mpr fun w hw ↦
    (letI := w; 𝒪[K].add_mem (Set.mem_iInter₂.mp hx w hw) (Set.mem_iInter₂.mp hy w hw))
  mul_mem' hx hy := Set.mem_iInter₂.mpr fun w hw ↦
    (letI := w; 𝒪[K].mul_mem (Set.mem_iInter₂.mp hx w hw) (Set.mem_iInter₂.mp hy w hw))
  mem_or_inv_mem' x := by
    let := v
    rcases Valuation.val_le_one_or_val_inv_le_one (valuation K) x with hx | hx
    · exact Or.inl (Set.mem_iInter₂.mpr fun w hw ↦
        (isCoarsening_iff_integer_le v w).mp (hV w hw) hx)
    · exact Or.inr (Set.mem_iInter₂.mpr fun w hw ↦
        (isCoarsening_iff_integer_le v w).mp (hV w hw) hx)

/-- The coarsest common refinement (chain supremum) of a nonempty family `V` of coarsenings of `v`,
whose valuation ring is the intersection of the valuation rings in `V`. (Kuhlmann, §§9.13–9.14) -/
@[instance_reducible]
def coarseningSup (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (_hne : V.Nonempty) : ValuativeRel K :=
  ofValuationSubring (coarseningSupSubring v V hV)

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem mem_integer_coarseningSup_iff (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) (x : K) :
    (letI := coarseningSup v V hV hne; x ∈ 𝒪[K]) ↔ ∀ w ∈ V, (letI := w; x ∈ 𝒪[K]) :=
  (mem_integer_ofValuationSubring_iff (coarseningSupSubring v V hV) x).trans Set.mem_iInter₂

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_coarseningSup (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) :
    IsCoarsening v (coarseningSup v V hV hne) := by
  rw [isCoarsening_iff_integer_le]
  intro x hx
  exact (mem_integer_coarseningSup_iff v V hV hne x).mpr fun w hw ↦
    (isCoarsening_iff_integer_le v w).mp (hV w hw) hx

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem coarseningSup_isCoarsening (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) :
    ∀ w ∈ V, IsCoarsening (coarseningSup v V hV hne) w := by
  intro w hw
  rw [isCoarsening_iff_integer_le]
  intro x hx
  exact (mem_integer_coarseningSup_iff v V hV hne x).mp hx w hw

/-- Helper for Kuhlmann §§9.13–9.14. -/
theorem isCoarsening_coarseningSup_of (v : ValuativeRel K) (V : Set (ValuativeRel K))
    (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty) {u : ValuativeRel K}
    (hu : ∀ w ∈ V, IsCoarsening u w) :
    IsCoarsening u (coarseningSup v V hV hne) := by
  rw [isCoarsening_iff_integer_le]
  intro x hx
  exact (mem_integer_coarseningSup_iff v V hV hne x).mpr fun w hw ↦
    (isCoarsening_iff_integer_le u w).mp (hu w hw) hx

end ValuativeRel

end
