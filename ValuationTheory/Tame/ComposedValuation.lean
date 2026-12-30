/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningImmediate
public import ValuationTheory.Tame.Diameter

/-!
# Composed valuations (Kuhlmann, §14.6 & §14.9)

Given a valuative relation `v` on a field `K` and a valuative relation `v̄` on its residue
field `𝓀[K]`, defines the composed valuation `v ∘ v̄` via the pullback valuation subring
`{x ∈ 𝒪_v | π(x) ∈ 𝒪_{v̄}}`, proves `IsCoarsening (v ∘ v̄) v`, nontriviality of the
coarsening kernel when `v̄` is nontrivial, compatibility with `ValuativeExtension`,
immediacy inheritance from a coarsening, and the multiplicative lower-cut `H⁻` attached to
a convex subgroup `H`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1, §14.6, §14.9 (Example 14.31).
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K L : Type u} [Field K] [Field L]

/-- The valuation subring of `K` obtained by composing `v` with a valuative relation `vbar` on its
residue field `𝓀[K]`: `{ x ∈ 𝒪_v | π(x) ∈ 𝒪_{v̄} }`. (Kuhlmann, Example 14.31) -/
noncomputable def composeValuationSubring (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K]) : ValuationSubring K :=
  letI := v
  letI := vbar
  { carrier := { x : K | ∃ hx : x ∈ 𝒪[K], IsLocalRing.residue 𝒪[K] ⟨x, hx⟩ ∈ 𝒪[𝓀[K]] }
    one_mem' := ⟨𝒪[K].one_mem, by
      change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) ∈ 𝒪[𝓀[K]]
      rw [map_one]
      exact 𝒪[𝓀[K]].one_mem⟩
    zero_mem' := ⟨𝒪[K].zero_mem, by
      change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) ∈ 𝒪[𝓀[K]]
      rw [map_zero]
      exact 𝒪[𝓀[K]].zero_mem⟩
    mul_mem' := by
      rintro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
      refine ⟨𝒪[K].mul_mem ha hb, ?_⟩
      change IsLocalRing.residue 𝒪[K] (⟨a, ha⟩ * ⟨b, hb⟩) ∈ 𝒪[𝓀[K]]
      rw [map_mul]
      exact 𝒪[𝓀[K]].mul_mem hra hrb
    add_mem' := by
      rintro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
      refine ⟨𝒪[K].add_mem ha hb, ?_⟩
      change IsLocalRing.residue 𝒪[K] (⟨a, ha⟩ + ⟨b, hb⟩) ∈ 𝒪[𝓀[K]]
      rw [map_add]
      exact 𝒪[𝓀[K]].add_mem hra hrb
    neg_mem' := by
      rintro x ⟨hx, hrx⟩
      refine ⟨𝒪[K].neg_mem hx, ?_⟩
      change IsLocalRing.residue 𝒪[K] (-⟨x, hx⟩) ∈ 𝒪[𝓀[K]]
      rw [map_neg]
      exact 𝒪[𝓀[K]].neg_mem hrx
    mem_or_inv_mem' := by
      intro x
      by_cases hx : x ∈ 𝒪[K]
      · let r : 𝓀[K] := IsLocalRing.residue 𝒪[K] ⟨x, hx⟩
        by_cases hr : r = 0
        · exact Or.inl ⟨hx, by change r ∈ 𝒪[𝓀[K]]; rw [hr]; exact 𝒪[𝓀[K]].zero_mem⟩
        · have hx1 : valuation K x = 1 := by
            have hle : valuation K x ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hx
            have hnlt : ¬ valuation K x < 1 := fun hlt ↦
              hr ((IsLocalRing.residue_eq_zero_iff _).mpr
                ((mem_maximalIdeal_iff_valuation_lt_one ⟨x, hx⟩).mpr hlt))
            exact le_antisymm hle (le_of_not_gt hnlt)
          have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
          have hinv : x⁻¹ ∈ 𝒪[K] :=
            (Valuation.mem_valuationSubring_iff _ _).mpr (by rw [map_inv₀, hx1, inv_one])
          have hmul : (⟨x, hx⟩ : 𝒪[K]) * ⟨x⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
          have hres_inv : IsLocalRing.residue 𝒪[K] ⟨x⁻¹, hinv⟩ = r⁻¹ := by
            apply eq_inv_of_mul_eq_one_right
            change IsLocalRing.residue 𝒪[K] ⟨x, hx⟩ * IsLocalRing.residue 𝒪[K] ⟨x⁻¹, hinv⟩ = 1
            rw [← map_mul, hmul, map_one]
          rcases Valuation.val_le_one_or_val_inv_le_one (valuation 𝓀[K]) r with h | h
          · exact Or.inl ⟨hx, (Valuation.mem_valuationSubring_iff _ _).mpr h⟩
          · exact Or.inr ⟨hinv, by
              rw [hres_inv]; exact (Valuation.mem_valuationSubring_iff _ _).mpr h⟩
      · have hgt : 1 < valuation K x := lt_of_not_ge fun hle ↦
          hx ((Valuation.mem_valuationSubring_iff _ _).mpr hle)
        have hlt : valuation K x⁻¹ < 1 := by
          rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans hgt)]
          exact hgt
        have hinv : x⁻¹ ∈ 𝒪[K] := (Valuation.mem_valuationSubring_iff _ _).mpr hlt.le
        have hres0 : IsLocalRing.residue 𝒪[K] ⟨x⁻¹, hinv⟩ = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr
            ((mem_maximalIdeal_iff_valuation_lt_one ⟨x⁻¹, hinv⟩).mpr hlt)
        exact Or.inr ⟨hinv, by rw [hres0]; exact 𝒪[𝓀[K]].zero_mem⟩ }

/-- The composed valuative relation `v ∘ v̄` on `K` associated to `composeValuationSubring`.
(Kuhlmann, Example 14.31) -/
@[instance_reducible]
noncomputable def composeValuativeRel (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K]) : ValuativeRel K :=
  ValuativeRel.ofValuation (composeValuationSubring v vbar).valuation

/-- Kuhlmann, Example 14.31. -/
theorem composeValuativeRel_vle_one_iff (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K]) (x : K) :
    (composeValuativeRel v vbar).vle x 1 ↔ x ∈ composeValuationSubring v vbar := by
  change (composeValuationSubring v vbar).valuation x ≤
    (composeValuationSubring v vbar).valuation 1 ↔ _
  rw [map_one, ValuationSubring.valuation_le_one_iff]

/-- Kuhlmann, Example 14.31. -/
theorem composeValuativeRel_vle_iff (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K]) (x y : K) :
    (composeValuativeRel v vbar).vle x y ↔
      (v.vle x y ∧ ¬ v.vle y x) ∨
        (v.vle x y ∧ v.vle y x ∧
          (y = 0 ∨ ∀ h : (letI := v; x / y ∈ 𝒪[K]),
            vbar.vle (letI := v; IsLocalRing.residue 𝒪[K] ⟨x / y, h⟩) 1)) := by
  by_cases hy : y = 0
  · subst hy
    constructor
    · intro h
      have hx0 : x = 0 := (@vle_zero_iff K _ (composeValuativeRel v vbar) x).mp h
      subst hx0
      exact Or.inr ⟨v.vle_refl 0, v.vle_refl 0, Or.inl rfl⟩
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩)
      · have hx0 : x = 0 := (@vle_zero_iff K _ v x).mp h
        subst hx0
        exact (composeValuativeRel v vbar).vle_refl 0
      · have hx0 : x = 0 := (@vle_zero_iff K _ v x).mp h
        subst hx0
        exact (composeValuativeRel v vbar).vle_refl 0
  · rw [← @div_vle_one_iff K _ (composeValuativeRel v vbar) x y hy,
      composeValuativeRel_vle_one_iff]
    let := v
    let := vbar
    have hmemO : x / y ∈ 𝒪[K] ↔ v.vle x y := by
      refine (Valuation.mem_valuationSubring_iff (valuation K) (x / y)).trans ?_
      rw [← map_one (valuation K)]
      exact (valuation K).vle_iff_le.symm.trans (div_vle_one_iff hy)
    have hmemBar (r : 𝓀[K]) : r ∈ 𝒪[𝓀[K]] ↔ vbar.vle r 1 := by
      refine (Valuation.mem_valuationSubring_iff (valuation 𝓀[K]) r).trans ?_
      rw [← map_one (valuation 𝓀[K])]
      exact (valuation 𝓀[K]).vle_iff_le.symm
    constructor
    · rintro ⟨hdiv, hres⟩
      have hvxy : v.vle x y := hmemO.mp hdiv
      by_cases hvyx : v.vle y x
      · exact Or.inr ⟨hvxy, hvyx, Or.inr fun h ↦ (hmemBar _).mp hres⟩
      · exact Or.inl ⟨hvxy, hvyx⟩
    · rintro (⟨hvxy, hnvyx⟩ | ⟨hvxy, _, hy0 | hbar⟩)
      · have hdiv : x / y ∈ 𝒪[K] := hmemO.mpr hvxy
        have hn1 : ¬ v.vle 1 (x / y) := fun h ↦ hnvyx ((one_vle_div_iff hy).mp h)
        have hlt : valuation K (x / y) < 1 := lt_of_not_ge fun hle ↦
          hn1 ((valuation K).vle_iff_le.mpr (by rwa [map_one]))
        have hres0 : IsLocalRing.residue 𝒪[K] ⟨x / y, hdiv⟩ = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr
            ((mem_maximalIdeal_iff_valuation_lt_one ⟨x / y, hdiv⟩).mpr hlt)
        exact ⟨hdiv, by rw [hres0]; exact 𝒪[𝓀[K]].zero_mem⟩
      · exact (hy hy0).elim
      · have hdiv : x / y ∈ 𝒪[K] := hmemO.mpr hvxy
        exact ⟨hdiv, (hmemBar _).mpr (hbar hdiv)⟩

/-- Kuhlmann, Example 14.31. -/
theorem isCoarsening_composeValuativeRel (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K]) :
    IsCoarsening (composeValuativeRel v vbar) v := by
  intro x y h
  rcases (composeValuativeRel_vle_iff v vbar x y).mp h with ⟨hxy, _⟩ | ⟨hxy, _, _⟩ <;>
    exact hxy

/-- Kuhlmann, Example 14.31. -/
theorem coarseningKernel_composeValuativeRel_ne_bot (v : ValuativeRel K)
    (vbar : letI := v; ValuativeRel 𝓀[K])
    (hnt : letI := v; letI := vbar; ∃ r : 𝓀[K], r ≠ 0 ∧ valuation 𝓀[K] r ≠ 1) :
    letI := composeValuativeRel v vbar
    coarseningKernel (composeValuativeRel v vbar) v
      (isCoarsening_composeValuativeRel v vbar) ≠ ⊥ := by
  have hex : ∃ x : K, x ≠ 0 ∧ IsUnitFor v x ∧
      ¬ (x ∈ composeValuationSubring v vbar ∧ x⁻¹ ∈ composeValuationSubring v vbar) := by
    let := v
    let := vbar
    obtain ⟨r, hr0, hr1⟩ := hnt
    obtain ⟨⟨x, hxO⟩, hxres⟩ := IsLocalRing.residue_surjective r
    have hx1 : valuation K x = 1 := by
      have hle : valuation K x ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hxO
      have hnlt : ¬ valuation K x < 1 := fun hlt ↦
        hr0 (hxres ▸ (IsLocalRing.residue_eq_zero_iff _).mpr
          ((mem_maximalIdeal_iff_valuation_lt_one ⟨x, hxO⟩).mpr hlt))
      exact le_antisymm hle (le_of_not_gt hnlt)
    have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
    have hxu : IsUnitFor v x :=
      ⟨(valuation K).vle_iff_le.mpr (by rw [hx1, map_one]),
        (valuation K).vle_iff_le.mpr (by rw [hx1, map_one])⟩
    refine ⟨x, hx0, hxu, ?_⟩
    rintro ⟨⟨hxO', hrx⟩, ⟨hinvO, hrxi⟩⟩
    have hr_le : valuation 𝓀[K] r ≤ 1 := by
      have : r ∈ 𝒪[𝓀[K]] := by rwa [← hxres]
      exact (Valuation.mem_valuationSubring_iff _ _).mp this
    have hmul : (⟨x, hxO⟩ : 𝒪[K]) * ⟨x⁻¹, hinvO⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have hres_inv : IsLocalRing.residue 𝒪[K] ⟨x⁻¹, hinvO⟩ = r⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← hxres, ← map_mul, hmul, map_one]
    have hinv_le : valuation 𝓀[K] r⁻¹ ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).mp (hres_inv ▸ hrxi)
    have hr_ge : 1 ≤ valuation 𝓀[K] r := calc
      (1 : ValueGroupWithZero 𝓀[K]) = valuation 𝓀[K] (r⁻¹ * r) := by
        rw [inv_mul_cancel₀ hr0, map_one]
      _ = valuation 𝓀[K] r⁻¹ * valuation 𝓀[K] r := map_mul _ _ _
      _ ≤ 1 * valuation 𝓀[K] r := by gcongr
      _ = valuation 𝓀[K] r := one_mul _
    exact hr1 (le_antisymm hr_le hr_ge)
  obtain ⟨x, hx0, hxu, hnotboth⟩ := hex
  let := composeValuativeRel v vbar
  intro hbot
  let g : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K x) ((Valuation.ne_zero_iff _).mpr hx0)
  have hg_mem : g ∈ coarseningKernel (composeValuativeRel v vbar) v
      (isCoarsening_composeValuativeRel v vbar) := ⟨x, rfl, hxu⟩
  rw [hbot, Subgroup.mem_bot] at hg_mem
  have hv1 : valuation K x = 1 := congrArg Units.val hg_mem
  have hxm : x ∈ composeValuationSubring v vbar :=
    (composeValuativeRel_vle_one_iff v vbar x).mp
      ((valuation K).vle_iff_le.mpr (by rw [hv1, map_one]))
  have hxinvm : x⁻¹ ∈ composeValuationSubring v vbar :=
    (composeValuativeRel_vle_one_iff v vbar x⁻¹).mp
      ((valuation K).vle_iff_le.mpr (by rw [map_inv₀, hv1, inv_one, map_one]))
  exact hnotboth ⟨hxm, hxinvm⟩

/-- Kuhlmann, Example 14.31. -/
theorem valuativeExtension_composeValuativeRel [Algebra K L]
    [vK : ValuativeRel K] [vL : ValuativeRel L] [hKL : ValuativeExtension K L]
    (vKbar : ValuativeRel 𝓀[K]) (vLbar : ValuativeRel 𝓀[L])
    (hbar : letI := vKbar; letI := vLbar; ValuativeExtension 𝓀[K] 𝓀[L]) :
    letI := composeValuativeRel vK vKbar
    letI := composeValuativeRel vL vLbar
    ValuativeExtension K L := by
  have hmem (x : K) :
      algebraMap K L x ∈ composeValuationSubring vL vLbar ↔
        x ∈ composeValuationSubring vK vKbar := by
    let := vKbar
    let := vLbar
    have hO : algebraMap K L x ∈ 𝒪[L] ↔ x ∈ 𝒪[K] := by
      have h1 : algebraMap K L x ∈ 𝒪[L] ↔
          vL.vle (algebraMap K L x) (algebraMap K L 1) := by
        rw [map_one]
        refine (Valuation.mem_valuationSubring_iff (valuation L) _).trans ?_
        rw [← map_one (valuation L)]
        exact (valuation L).vle_iff_le.symm
      have h2 : x ∈ 𝒪[K] ↔ vK.vle x 1 := by
        refine (Valuation.mem_valuationSubring_iff (valuation K) x).trans ?_
        rw [← map_one (valuation K)]
        exact (valuation K).vle_iff_le.symm
      rw [h1, h2]
      exact hKL.vle_iff_vle x 1
    have hbar_mem (r : 𝓀[K]) : algebraMap 𝓀[K] 𝓀[L] r ∈ 𝒪[𝓀[L]] ↔ r ∈ 𝒪[𝓀[K]] := by
      have h1 : algebraMap 𝓀[K] 𝓀[L] r ∈ 𝒪[𝓀[L]] ↔
          vLbar.vle (algebraMap 𝓀[K] 𝓀[L] r) (algebraMap 𝓀[K] 𝓀[L] 1) := by
        rw [map_one]
        refine (Valuation.mem_valuationSubring_iff (valuation 𝓀[L]) _).trans ?_
        rw [← map_one (valuation 𝓀[L])]
        exact (valuation 𝓀[L]).vle_iff_le.symm
      have h2 : r ∈ 𝒪[𝓀[K]] ↔ vKbar.vle r 1 := by
        refine (Valuation.mem_valuationSubring_iff (valuation 𝓀[K]) r).trans ?_
        rw [← map_one (valuation 𝓀[K])]
        exact (valuation 𝓀[K]).vle_iff_le.symm
      rw [h1, h2]
      exact hbar.vle_iff_vle r 1
    constructor
    · rintro ⟨hxL, hresL⟩
      have hxK : x ∈ 𝒪[K] := hO.mp hxL
      have heq : (⟨algebraMap K L x, hxL⟩ : 𝒪[L]) = algebraMap 𝒪[K] 𝒪[L] ⟨x, hxK⟩ := by
        ext; simp
      have hres : IsLocalRing.residue 𝒪[L] ⟨algebraMap K L x, hxL⟩ =
          algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] ⟨x, hxK⟩) := by
        rw [heq]
        exact (IsLocalRing.ResidueField.algebraMap_residue
          (R := 𝒪[K]) (S := 𝒪[L]) ⟨x, hxK⟩).symm
      exact ⟨hxK, (hbar_mem _).mp (hres ▸ hresL)⟩
    · rintro ⟨hxK, hresK⟩
      have hxL : algebraMap K L x ∈ 𝒪[L] := hO.mpr hxK
      have heq : (⟨algebraMap K L x, hxL⟩ : 𝒪[L]) = algebraMap 𝒪[K] 𝒪[L] ⟨x, hxK⟩ := by
        ext; simp
      have hres : IsLocalRing.residue 𝒪[L] ⟨algebraMap K L x, hxL⟩ =
          algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] ⟨x, hxK⟩) := by
        rw [heq]
        exact (IsLocalRing.ResidueField.algebraMap_residue
          (R := 𝒪[K]) (S := 𝒪[L]) ⟨x, hxK⟩).symm
      exact ⟨hxL, hres.symm ▸ (hbar_mem _).mpr hresK⟩
  let := composeValuativeRel vK vKbar
  let := composeValuativeRel vL vLbar
  refine ⟨fun a b ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, vle_zero_iff, vle_zero_iff, map_eq_zero]
  · have hbL : algebraMap K L b ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
    rw [← div_vle_one_iff hbL, ← div_vle_one_iff hb, ← map_div₀,
      composeValuativeRel_vle_one_iff, composeValuativeRel_vle_one_iff]
    exact hmem (a / b)

/-- Kuhlmann, Example 14.31. -/
theorem isImmediate_of_coarsening [Algebra K L]
    (vK wK : ValuativeRel K) (vL wL : ValuativeRel L) (hL : IsCoarsening vL wL)
    (hv : letI := vK; letI := vL; ValuativeExtension K L)
    (hw : letI := wK; letI := wL; ValuativeExtension K L)
    (himm : letI := wK; letI := wL; IsImmediate K L) :
    letI := vK; letI := vL; IsImmediate K L := by
  have happ : ∀ a : L, a ≠ 0 → ∃ c : K,
      @valuation L _ wL (a - algebraMap K L c) < @valuation L _ wL a := by
    let := wK; let := wL; let := hw
    exact isImmediate_iff_forall_exists_valuation_sub_lt.mp himm
  let := vK; let := vL; let := hv
  refine isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun a ha ↦ ?_
  obtain ⟨c, hc⟩ := happ a ha
  exact ⟨c, valuation_lt_of_coarsening_lt hL hc⟩

/-- The multiplicative lower cut `H⁻` attached to a subgroup `H` of `(ValueGroupWithZero K)ˣ`.
(Kuhlmann, Example 14.31) -/
def convexSubgroupCutLower [ValuativeRel K]
    (H : Subgroup (ValueGroupWithZero K)ˣ) : LowerSet (ValueGroupWithZero K) where
  carrier := { γ | ∃ β ∈ H, γ ≤ (β : ValueGroupWithZero K) }
  lower' _ _ hle := fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, hle.trans h⟩

/-- Helper for Kuhlmann Example 14.31. -/
@[simp]
theorem mem_convexSubgroupCutLower_iff [ValuativeRel K]
    {H : Subgroup (ValueGroupWithZero K)ˣ} {γ : ValueGroupWithZero K} :
    γ ∈ convexSubgroupCutLower H ↔ ∃ β ∈ H, γ ≤ (β : ValueGroupWithZero K) :=
  Iff.rfl

/-- Kuhlmann, Example 14.31. -/
theorem Iic_one_lt_convexSubgroupCutLower [ValuativeRel K]
    {H : Subgroup (ValueGroupWithZero K)ˣ} (hH : H ≠ ⊥) :
    LowerSet.Iic (1 : ValueGroupWithZero K) < convexSubgroupCutLower H := by
  refine lt_of_le_not_ge (fun γ hγ ↦ ⟨1, H.one_mem, hγ⟩) ?_
  intro hge
  have hex : ∃ β ∈ H, β ≠ 1 := by
    by_contra h
    push Not at h
    exact hH (eq_bot_iff.mpr fun β hβ ↦ Subgroup.mem_bot.mpr (h β hβ))
  obtain ⟨β, hβ, hβ1⟩ := hex
  have hgt : ∃ α ∈ H, (1 : ValueGroupWithZero K) < (α : ValueGroupWithZero K) := by
    rcases lt_or_gt_of_ne (by simpa [Units.val_eq_one] using hβ1 :
        (β : ValueGroupWithZero K) ≠ 1) with hlt | hgt
    · refine ⟨β⁻¹, H.inv_mem hβ, ?_⟩
      simpa using mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr β⁻¹.ne_zero)
    · exact ⟨β, hβ, hgt⟩
  obtain ⟨α, hα, hα1⟩ := hgt
  exact not_lt_of_ge (hge ⟨α, hα, le_rfl⟩) hα1

/-- Kuhlmann, Example 14.31. -/
theorem lt_of_mem_coarseningKernel_of_one_lt {v w : ValuativeRel K} (h : IsCoarsening v w)
    {β : letI := v; (ValueGroupWithZero K)ˣ}
    (hβ : letI := v; β ∈ coarseningKernel v w h)
    {x : K} (hx : letI := w; 1 < valuation K x) :
    letI := v; (β : ValueGroupWithZero K) < valuation K x := by
  obtain ⟨u, hu, huw⟩ := hβ
  have hltw : @valuation K _ w u < @valuation K _ w x := by
    let := w
    have hu1 : valuation K u = 1 :=
      le_antisymm
        (by simpa using (valuation K).vle_iff_le.mp huw.1)
        (by simpa using (valuation K).vle_iff_le.mp huw.2)
    rwa [hu1]
  have hltv := valuation_lt_of_coarsening_lt h hltw
  let := v
  rwa [hu] at hltv

end ValuativeRel
