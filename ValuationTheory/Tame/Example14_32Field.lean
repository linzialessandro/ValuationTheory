/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Setup

/-!
# Example 14.32: Composed valuation on `K = K₀(x)` and `dist(η, K) = (vK₀)⁺` (Kuhlmann, §14.9)

Formalizes the field `K = K₀(x)` with composed valuation `v = v_x ∘ v_t` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377): the convex subgroup
`H ≅ vK₀`, the upper-edge cut `(vK₀)⁺` (multiplicatively `{γ | ∀ β ∈ H, γ < β}`),
`dist(η, K) = (vK₀)⁺`, and `¬ InCompletion K η`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### Composed valuation `v = v_x ∘ v_t` on `K₁ = K₀(x)` -/

private theorem example14_32_ratFunc_valuation_algebraMap {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) :
    letI := ratFuncValuativeRel F
    valuation (RatFunc F) (algebraMap F (RatFunc F) a) = 1 := by
  let := ratFuncValuativeRel F
  rw [valuation_ratFunc_eq_one_iff F, RatFunc.algebraMap_eq_C]
  exact valued_ratFunc_C F ha

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_ratFunc_algebraMap_mem_integer {F : Type u} [Field F] (a : F) :
    letI := ratFuncValuativeRel F
    algebraMap F (RatFunc F) a ∈ 𝒪[RatFunc F] := by
  let := ratFuncValuativeRel F
  rw [mem_integer_iff_valuation_le_one]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [example14_32_ratFunc_valuation_algebraMap ha]

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_residueEquivRatFunc_apply {F : Type u} [Field F] (a : F) :
    letI := ratFuncValuativeRel F
    residueEquivRatFunc F a =
      IsLocalRing.residue 𝒪[RatFunc F]
        ⟨algebraMap F (RatFunc F) a, example14_32_ratFunc_algebraMap_mem_integer a⟩ := rfl

private theorem example14_32_residueEquivRatFunc_symm_residue {F : Type u} [Field F] (a : F)
    (h : letI := ratFuncValuativeRel F; algebraMap F (RatFunc F) a ∈ 𝒪[RatFunc F]) :
    letI := ratFuncValuativeRel F
    (residueEquivRatFunc F).symm
      (IsLocalRing.residue 𝒪[RatFunc F] ⟨algebraMap F (RatFunc F) a, h⟩) = a := by
  let := ratFuncValuativeRel F
  rw [← example14_32_residueEquivRatFunc_apply a, RingEquiv.symm_apply_apply]

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_ratFunc_sub_residue_lt_one {F : Type u} [Field F] {f : RatFunc F}
    (hf : letI := ratFuncValuativeRel F; f ∈ 𝒪[RatFunc F]) :
    letI := ratFuncValuativeRel F
    let c : F := (residueEquivRatFunc F).symm (IsLocalRing.residue 𝒪[RatFunc F] ⟨f, hf⟩)
    valuation (RatFunc F) (f - algebraMap F (RatFunc F) c) < 1 := by
  let := ratFuncValuativeRel F
  let c : F := (residueEquivRatFunc F).symm (IsLocalRing.residue 𝒪[RatFunc F] ⟨f, hf⟩)
  have hc : algebraMap F (RatFunc F) c ∈ 𝒪[RatFunc F] :=
    example14_32_ratFunc_algebraMap_mem_integer c
  have hres :
      IsLocalRing.residue 𝒪[RatFunc F] (⟨f, hf⟩ - ⟨algebraMap F (RatFunc F) c, hc⟩) = 0 := by
    rw [map_sub, ← example14_32_residueEquivRatFunc_apply c, RingEquiv.apply_symm_apply, sub_self]
  exact (mem_maximalIdeal_iff_valuation_lt_one _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres)

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_valuation_ratFunc_X_lt_one {F : Type u} [Field F] :
    letI := ratFuncValuativeRel F
    valuation (RatFunc F) RatFunc.X < 1 := by
  let := ratFuncValuativeRel F
  have := ratFuncValuation_compatible F
  let v : Valuation (RatFunc F) ℤᵐ⁰ := Valued.v
  rw [← map_one (valuation (RatFunc F)), ← not_le, ← (valuation (RatFunc F)).vle_iff_le,
    v.vle_iff_le, map_one, valued_ratFunc_X F, ← WithZero.exp_zero, not_le]
  exact WithZero.exp_lt_exp.mpr (by omega : (-1 : ℤ) < 0)

/-- The composed valuation `v = v_x ∘ v_t` on `K₁ = K₀(x)` (Kuhlmann, §14.9, Example 14.32,
p. 377). -/
@[instance_reducible]
noncomputable def example14_32ValuativeRel (k : Type u) [Field k] :
    ValuativeRel (RatFunc (example14_32Base k)) :=
  composeValuativeRel (ratFuncValuativeRel (example14_32Base k))
    (letI := ratFuncValuativeRel (example14_32Base k)
     @ValuativeRel.comap 𝓀[RatFunc (example14_32Base k)] (example14_32Base k) _ _
       (example14_32BaseValuativeRel k)
       (residueEquivRatFunc (example14_32Base k)).symm.toRingHom)

/-- The `x`-adic valuation `v_x` is a coarsening of `v = v_x ∘ v_t` on `K₀(x)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isCoarsening_example14_32 (k : Type u) [Field k] :
    IsCoarsening (example14_32ValuativeRel k) (ratFuncValuativeRel (example14_32Base k)) :=
  isCoarsening_composeValuativeRel (ratFuncValuativeRel (example14_32Base k)) _

/-- `(K₀(x), v_x ∘ v_t)` is a valuative extension of `(K₀, v_t)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuativeExtension_example14_32Base_ratFunc (k : Type u) [Field k] :
    letI := example14_32BaseValuativeRel k
    letI := example14_32ValuativeRel k
    ValuativeExtension (example14_32Base k) (RatFunc (example14_32Base k)) := by
  let v_base := example14_32BaseValuativeRel k
  let v_comp := example14_32ValuativeRel k
  refine ⟨fun a b ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, vle_zero_iff, vle_zero_iff, map_eq_zero]
  · have hb1 : algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) b ≠ 0 :=
      (_root_.map_ne_zero _).mpr hb
    rw [← div_vle_one_iff hb1, ← div_vle_one_iff hb, ← map_div₀]
    change (composeValuativeRel _ _).vle _ 1 ↔ _
    rw [composeValuativeRel_vle_one_iff]
    clear v_comp
    let v_x := ratFuncValuativeRel (example14_32Base k)
    let v_res := @ValuativeRel.comap 𝓀[RatFunc (example14_32Base k)] (example14_32Base k) _ _
      v_base (residueEquivRatFunc (example14_32Base k)).symm.toRingHom
    constructor
    · rintro ⟨hmem, hres⟩
      have hbar :
          IsLocalRing.residue 𝒪[RatFunc (example14_32Base k)]
            ⟨algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) (a / b), hmem⟩ ≤ᵥ
          (1 : 𝓀[RatFunc (example14_32Base k)]) :=
        (valuation 𝓀[RatFunc (example14_32Base k)]).vle_iff_le.mpr (by
          rw [map_one]
          exact (Valuation.mem_valuationSubring_iff _ _).mp hres)
      rw [@comap_vle_iff 𝓀[RatFunc (example14_32Base k)] (example14_32Base k) _ _ v_base] at hbar
      change (residueEquivRatFunc (example14_32Base k)).symm
          (IsLocalRing.residue 𝒪[RatFunc (example14_32Base k)]
            ⟨algebraMap _ _ (a / b), hmem⟩) ≤ᵥ
        (residueEquivRatFunc (example14_32Base k)).symm 1 at hbar
      rwa [example14_32_residueEquivRatFunc_symm_residue, map_one] at hbar
    · intro hle
      refine ⟨example14_32_ratFunc_algebraMap_mem_integer (a / b), ?_⟩
      refine (Valuation.mem_valuationSubring_iff _ _).mpr ?_
      rw [← map_one (valuation 𝓀[RatFunc (example14_32Base k)]),
        ← (valuation 𝓀[RatFunc (example14_32Base k)]).vle_iff_le,
        @comap_vle_iff 𝓀[RatFunc (example14_32Base k)] (example14_32Base k) _ _ v_base]
      change (residueEquivRatFunc (example14_32Base k)).symm
          (IsLocalRing.residue 𝒪[RatFunc (example14_32Base k)]
            ⟨algebraMap _ _ (a / b), _⟩) ≤ᵥ
        (residueEquivRatFunc (example14_32Base k)).symm 1
      rwa [example14_32_residueEquivRatFunc_symm_residue, map_one]

/-- Under `v = v_x ∘ v_t`, `v(x) < v(a)` for every nonzero `a ∈ K₀`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuation_ratFunc_X_lt_of_mem_base (k : Type u) [Field k] {a : example14_32Base k}
    (ha : a ≠ 0) :
    letI := example14_32ValuativeRel k
    valuation (RatFunc (example14_32Base k)) RatFunc.X <
      valuation (RatFunc (example14_32Base k))
        (algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) a) :=
  valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) (by
    let := ratFuncValuativeRel (example14_32Base k)
    rw [example14_32_ratFunc_valuation_algebraMap ha]
    exact example14_32_valuation_ratFunc_X_lt_one)

/-- The coarsening kernel of `v = v_x ∘ v_t` over `v_x` on `K₀(x)` is the image of `vK₀`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem coarseningKernel_example14_32_eq_range (k : Type u) [Field k] :
    letI := example14_32BaseValuativeRel k
    letI := example14_32ValuativeRel k
    haveI := valuativeExtension_example14_32Base_ratFunc k
    (coarseningKernel (example14_32ValuativeRel k) (ratFuncValuativeRel (example14_32Base k))
      (isCoarsening_example14_32 k) : Set (ValueGroupWithZero (RatFunc (example14_32Base k)))ˣ) =
      Set.range (Units.map
        (mapValueGroupWithZero (example14_32Base k)
          (RatFunc (example14_32Base k))).toMonoidHom) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  ext g
  constructor
  · rintro ⟨f, hf, hfu⟩
    have hfx1 : @valuation (RatFunc (example14_32Base k)) _
        (ratFuncValuativeRel (example14_32Base k)) f = 1 := by
      let := ratFuncValuativeRel (example14_32Base k)
      exact le_antisymm
        (by simpa using (valuation (RatFunc (example14_32Base k))).vle_iff_le.mp hfu.1)
        (by simpa using (valuation (RatFunc (example14_32Base k))).vle_iff_le.mp hfu.2)
    have hfO :
        let := ratFuncValuativeRel (example14_32Base k)
        f ∈ 𝒪[RatFunc (example14_32Base k)] := by
      let := ratFuncValuativeRel (example14_32Base k)
      exact (mem_integer_iff_valuation_le_one).mpr hfx1.le
    let c : example14_32Base k :=
      let := ratFuncValuativeRel (example14_32Base k)
      (residueEquivRatFunc (example14_32Base k)).symm
        (IsLocalRing.residue 𝒪[RatFunc (example14_32Base k)] ⟨f, hfO⟩)
    have hlt_vx : @valuation (RatFunc (example14_32Base k)) _
        (ratFuncValuativeRel (example14_32Base k))
        (f - algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) c) < 1 :=
      example14_32_ratFunc_sub_residue_lt_one hfO
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, sub_zero, hfx1] at hlt_vx
      exact lt_irrefl _ hlt_vx
    have hlt_v : valuation (RatFunc (example14_32Base k))
        (f - algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) c) <
        valuation (RatFunc (example14_32Base k))
          (algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) c) :=
      valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) (by
        let := ratFuncValuativeRel (example14_32Base k)
        rwa [example14_32_ratFunc_valuation_algebraMap hc0])
    have hvf : valuation (RatFunc (example14_32Base k)) f =
        valuation (RatFunc (example14_32Base k))
          (algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) c) := by
      rw [show f = (f - algebraMap (example14_32Base k) _ c) +
          algebraMap (example14_32Base k) _ c by ring]
      exact Valuation.map_add_eq_of_lt_right (valuation _) hlt_v
    refine ⟨Units.mk0 (valuation (example14_32Base k) c) ((Valuation.ne_zero_iff _).mpr hc0),
      Units.ext ?_⟩
    change mapValueGroupWithZero (example14_32Base k) (RatFunc (example14_32Base k))
      (valuation (example14_32Base k) c) = g.1
    rw [mapValueGroupWithZero_valuation, ← hvf, hf]
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := valuation_surjective (K := example14_32Base k)
      (u : ValueGroupWithZero (example14_32Base k))
    have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha, h0, map_zero])
    refine ⟨algebraMap (example14_32Base k) (RatFunc (example14_32Base k)) a, ?_, ?_⟩
    · rw [← mapValueGroupWithZero_valuation (A := example14_32Base k)
        (B := RatFunc (example14_32Base k)), ha]
      rfl
    · let := ratFuncValuativeRel (example14_32Base k)
      have ha1 := example14_32_ratFunc_valuation_algebraMap ha0
      exact ⟨(valuation (RatFunc (example14_32Base k))).vle_iff_le.mpr (by rw [ha1, map_one]),
        (valuation (RatFunc (example14_32Base k))).vle_iff_le.mpr (by rw [ha1, map_one])⟩

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_ratFunc_trichotomy (k : Type u) [Field k]
    (f : RatFunc (example14_32Base k)) :
    letI := example14_32ValuativeRel k
    (∀ a : example14_32Base k, a ≠ 0 →
      valuation (RatFunc (example14_32Base k)) (algebraMap (example14_32Base k) _ a) <
        valuation (RatFunc (example14_32Base k)) f) ∨
    ∃ c : example14_32Base k, ∀ a : example14_32Base k, a ≠ 0 →
      valuation (RatFunc (example14_32Base k)) (f - algebraMap (example14_32Base k) _ c) <
        valuation (RatFunc (example14_32Base k)) (algebraMap (example14_32Base k) _ a) := by
  by_cases hgt : 1 < @valuation (RatFunc (example14_32Base k)) _
      (ratFuncValuativeRel (example14_32Base k)) f
  · refine Or.inl fun a ha ↦ valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) ?_
    let := ratFuncValuativeRel (example14_32Base k)
    rwa [example14_32_ratFunc_valuation_algebraMap ha]
  · have hle : @valuation (RatFunc (example14_32Base k)) _
        (ratFuncValuativeRel (example14_32Base k)) f ≤ 1 := not_lt.mp hgt
    let c : example14_32Base k :=
      let := ratFuncValuativeRel (example14_32Base k)
      (residueEquivRatFunc (example14_32Base k)).symm
        (IsLocalRing.residue 𝒪[RatFunc (example14_32Base k)]
          ⟨f, (mem_integer_iff_valuation_le_one).mpr hle⟩)
    refine Or.inr ⟨c, fun a ha ↦ valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) ?_⟩
    let := ratFuncValuativeRel (example14_32Base k)
    rw [example14_32_ratFunc_valuation_algebraMap ha]
    exact example14_32_ratFunc_sub_residue_lt_one ((mem_integer_iff_valuation_le_one).mpr hle)

/-! ### Upper-edge cut `H⁺` and convex subgroup `H ≅ vK₀` in `vKbar` -/

/-- The multiplicative upper-edge cut `H⁺` attached to a subgroup `H` of `(ValueGroupWithZero F)ˣ`:
all elements strictly below every element of `H` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
def convexSubgroupCutUpper {F : Type u} [Field F] [ValuativeRel F]
    (H : Subgroup (ValueGroupWithZero F)ˣ) : LowerSet (ValueGroupWithZero F) where
  carrier := { γ | ∀ β ∈ H, γ < (β : ValueGroupWithZero F) }
  lower' _ _ hle h β hβ := lt_of_le_of_lt hle (h β hβ)

/-- Helper for Kuhlmann Example 14.32. -/
@[simp]
theorem mem_convexSubgroupCutUpper_iff {F : Type u} [Field F] [ValuativeRel F]
    {H : Subgroup (ValueGroupWithZero F)ˣ} {γ : ValueGroupWithZero F} :
    γ ∈ convexSubgroupCutUpper H ↔ ∀ β ∈ H, γ < (β : ValueGroupWithZero F) :=
  Iff.rfl

section Example14_32Eta

variable {k : Type u} [Field k]

local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

/-- The subgroup `H ≅ vK₀` inside `(ValueGroupWithZero Kbar)ˣ`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
noncomputable def example14_32BaseSubgroup
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) :
    letI := w.1; Subgroup (ValueGroupWithZero Kbar)ˣ :=
  letI := example14_32BaseValuativeRel k
  letI := example14_32ValuativeRel k
  haveI := valuativeExtension_example14_32Base_ratFunc k
  letI := w.1
  haveI : ValuativeExtension K₁ Kbar := w.2
  (Units.map
    ((mapValueGroupWithZero K₁ Kbar).comp (mapValueGroupWithZero K₀ K₁)).toMonoidHom).range

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_mem_baseSubgroup_iff
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar)
    (g : letI := w.1; (ValueGroupWithZero Kbar)ˣ) :
    letI := w.1
    g ∈ example14_32BaseSubgroup (k := k) w ↔
      ∃ a : K₀, a ≠ 0 ∧ valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ a)) = g.1 := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, ha⟩ := valuation_surjective (K := K₀) (u : ValueGroupWithZero K₀)
    have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha, h0, map_zero])
    refine ⟨a, ha0, ?_⟩
    rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
      ← mapValueGroupWithZero_valuation (A := K₀) (B := K₁), ha]
    exact congrArg Units.val hu
  · rintro ⟨a, ha0, ha⟩
    refine ⟨Units.mk0 (valuation K₀ a) ((Valuation.ne_zero_iff _).mpr ha0), Units.ext ?_⟩
    change mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ (valuation K₀ a)) = g.1
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, ha]

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_mem_baseSubgroup_of_pow_mem
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {n : ℕ} (hn : n ≠ 0)
    {g : letI := w.1; (ValueGroupWithZero Kbar)ˣ}
    (hg : letI := w.1; g ^ n ∈ example14_32BaseSubgroup (k := k) w) :
    letI := w.1; g ∈ example14_32BaseSubgroup (k := k) w := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  obtain ⟨u, hu⟩ := hg
  obtain ⟨δ, hδ⟩ := valueGroup_example14_32Base_divisible k p n hn u
  let f := Units.map
    ((mapValueGroupWithZero K₁ Kbar).comp (mapValueGroupWithZero K₀ K₁)).toMonoidHom
  have hpow : (f δ).1 ^ n = g.1 ^ n := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hδ, hu, Units.val_pow_eq_pow_val]
  exact ⟨δ, Units.ext ((pow_left_inj₀ zero_le zero_le hn).mp hpow)⟩

/-- `H ≅ vK₀` is a convex subgroup of `vKbar` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isConvexSubgroup_example14_32BaseSubgroup
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) :
    letI := w.1; IsConvexSubgroup (example14_32BaseSubgroup (k := k) w) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  intro β hβ γ hγ1 hγβ
  obtain ⟨u, hu⟩ := hβ
  obtain ⟨z, hz⟩ := valuation_surjective (K := Kbar) (γ : ValueGroupWithZero Kbar)
  let E : IntermediateField K₁ Kbar := K₁⟮z⟯
  let : Algebra K₁ E := E.algebra' (R' := K₁)
  have : IsScalarTower K₁ E Kbar := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₁ E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K₁) z).isIntegral
  let := ValuativeRel.comap (algebraMap E Kbar)
  have : ValuativeExtension K₁ E := valuativeExtension_of_intermediateField E
  have : ValuativeExtension E Kbar := of_comap E _
  let zE : E := ⟨z, mem_adjoin_simple_self K₁ z⟩
  have hzE0 : zE ≠ 0 := fun h0 ↦
    γ.ne_zero (by rw [← hz, show z = 0 from congrArg Subtype.val h0, map_zero])
  let q : valueGroupQuotient K₁ E :=
    QuotientGroup.mk (Units.mk0 (valuation E zE) ((Valuation.ne_zero_iff _).mpr hzE0))
  have : Finite (valueGroupQuotient K₁ E) := finite_valueGroup_quotient (K := K₁) (L := E)
  let m : ℕ := orderOf q
  have hm0 : m ≠ 0 := (orderOf_pos q).ne'
  have hqm : q ^ m = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqm
  obtain ⟨δ, hδ⟩ := hqm
  obtain ⟨f, hf⟩ := valuation_surjective (K := K₁) (δ : ValueGroupWithZero K₁)
  have hfm : valuation Kbar (algebraMap K₁ Kbar f) = γ.1 ^ m := by
    have h1 : valuation E (algebraMap K₁ E f) = valuation E zE ^ m := by
      rw [← mapValueGroupWithZero_valuation (A := K₁) (B := E), hf]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hδ
    have h2 := congrArg (mapValueGroupWithZero E Kbar) h1
    rw [mapValueGroupWithZero_valuation (A := E) (B := Kbar),
      ← IsScalarTower.algebraMap_apply K₁ E Kbar, map_pow,
      mapValueGroupWithZero_valuation (A := E) (B := Kbar)] at h2
    exact h2.trans (by rw [show algebraMap E Kbar zE = z from rfl, hz])
  have hδ_map : mapValueGroupWithZero K₁ Kbar δ.1 = γ.1 ^ m := by
    rw [← hf, mapValueGroupWithZero_valuation, hfm]
  let u₁ : (ValueGroupWithZero K₁)ˣ :=
    Units.map (mapValueGroupWithZero K₀ K₁).toMonoidHom (u ^ m)
  have hu₁_map : mapValueGroupWithZero K₁ Kbar u₁.1 = β.1 ^ m := by
    have hu_val : mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ u.1) = β.1 :=
      congrArg Units.val hu
    change mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ (u ^ m).1) = β.1 ^ m
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, hu_val]
  have h1δ : 1 ≤ δ :=
    (mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).le_iff_le.mp (by
      rw [Units.val_one, map_one, hδ_map]
      exact one_le_pow₀ (show (1 : ValueGroupWithZero Kbar) ≤ γ.1 from hγ1))
  have hδu₁ : δ ≤ u₁ :=
    (mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).le_iff_le.mp (by
      rw [hδ_map, hu₁_map]
      exact pow_le_pow_left₀ zero_le (show (γ : ValueGroupWithZero Kbar) ≤ β.1 from hγβ) m)
  have hu₁_mem : u₁ ∈ coarseningKernel (example14_32ValuativeRel k) (ratFuncValuativeRel K₀)
      (isCoarsening_example14_32 k) :=
    (Set.ext_iff.mp (coarseningKernel_example14_32_eq_range k) u₁).mpr ⟨u ^ m, rfl⟩
  have hδ_mem : δ ∈ coarseningKernel (example14_32ValuativeRel k) (ratFuncValuativeRel K₀)
      (isCoarsening_example14_32 k) :=
    isConvexSubgroup_coarseningKernel (isCoarsening_example14_32 k) u₁ hu₁_mem δ h1δ hδu₁
  obtain ⟨v₀, hv₀⟩ := (Set.ext_iff.mp (coarseningKernel_example14_32_eq_range k) δ).mp hδ_mem
  have hγm : γ ^ m ∈ example14_32BaseSubgroup (k := k) w := by
    refine ⟨v₀, Units.ext ?_⟩
    change mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ v₀.1) = (γ ^ m).1
    rw [show mapValueGroupWithZero K₀ K₁ v₀.1 = δ.1 from congrArg Units.val hv₀, hδ_map,
      Units.val_pow_eq_pow_val]
  exact example14_32_mem_baseSubgroup_of_pow_mem (p := p) w hm0 hγm

/-! ### `dist(η, K₁) = (vK₀)⁺` and `¬ InCompletion K₁ η` -/

end Example14_32Eta

end ValuativeRel
