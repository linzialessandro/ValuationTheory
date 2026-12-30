/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Defect

/-!
# Example 14.32: composite uniqueness, immediacy, and defect (Kuhlmann, §14.9)

For the dependent Artin–Schreier extension `X^p - X - (η/x)^p` over `K = K₀(x)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377), proves that the composed
valuation `v = v_x ∘ v_t` extends uniquely to `K(ϑ)`, the extension is immediate, and
`defect = p`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section GeneralHelpers

private def example14_32_powMemSubfield (F E : Type*) [Field F] [Field E] [Algebra F E]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] : IntermediateField F E where
  carrier := { z : E | z ^ p ∈ (⊥ : IntermediateField F E) }
  mul_mem' := by
    intro a b ha hb
    change (a * b) ^ p ∈ (⊥ : IntermediateField F E)
    rw [mul_pow]
    exact mul_mem ha hb
  one_mem' := by
    change (1 : E) ^ p ∈ (⊥ : IntermediateField F E)
    simp
  add_mem' := by
    have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    intro a b ha hb
    change (a + b) ^ p ∈ (⊥ : IntermediateField F E)
    rw [add_pow_char]
    exact add_mem ha hb
  zero_mem' := by
    change (0 : E) ^ p ∈ (⊥ : IntermediateField F E)
    simp [zero_pow hp.out.ne_zero]
  algebraMap_mem' r := by
    change (algebraMap F E r) ^ p ∈ (⊥ : IntermediateField F E)
    rw [← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  inv_mem' := by
    intro a ha
    change a⁻¹ ^ p ∈ (⊥ : IntermediateField F E)
    rw [inv_pow]
    exact inv_mem ha

private theorem example14_32_pow_mem_and_purelyInsep
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] {y : E} {a : F}
    (hy : y ^ p = algebraMap F E a) (hnp : ∀ x : F, x ^ p ≠ a)
    (hfin : Module.finrank F E = p) :
    (∀ r : E, ∃ c : F, r ^ p = algebraMap F E c) ∧ IsPurelyInseparable F E := by
  have hrf : Module.finrank F F⟮y⟯ = p :=
    example14_32_finrank_adjoin_of_pow_prime hy fun ⟨x, hx⟩ ↦ hnp x hx
  have htop : F⟮y⟯.toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrf.trans hfin.symm)
  let M : IntermediateField F E := example14_32_powMemSubfield (p := p) F E
  have hyM : y ∈ M := IntermediateField.mem_bot.mpr ⟨a, hy.symm⟩
  have hle : F⟮y⟯ ≤ M :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyM)
  have hpow : ∀ r : E, ∃ c : F, r ^ p = algebraMap F E c := by
    intro r
    have hr : r ∈ F⟮y⟯ := by
      change r ∈ F⟮y⟯.toSubalgebra.toSubmodule
      rw [htop]
      trivial
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle hr)
    exact ⟨c, hc.symm⟩
  refine ⟨hpow, (isPurelyInseparable_iff_pow_mem F p).mpr fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hpow r
  exact ⟨1, c, by simpa [pow_one] using hc.symm⟩

/-- Helper for Kuhlmann Example 14.32. -/
noncomputable def example14_32_coarsenSubgroup {A B : Type u} [Field A] [Field B]
    [Algebra A B] (vA wA : ValuativeRel A) (hA : IsCoarsening vA wA)
    (vB : ValuativeRel B) (hv : letI := vA; letI := vB; ValuativeExtension A B) :
    letI := vB; Subgroup (ValueGroupWithZero B)ˣ := by
  let := vA
  let := vB
  have : ValuativeExtension A B := hv
  let H := coarseningKernel vA wA hA
  let m := mapValueGroupWithZero A B
  exact
    { carrier := { γ | ∃ β ∈ H, γ.1 ≤ m β.1 ∧ (γ⁻¹).1 ≤ m β.1 }
      one_mem' := ⟨1, H.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro γ₁ γ₂ ⟨β₁, hβ₁, h1, h1'⟩ ⟨β₂, hβ₂, h2, h2'⟩
        refine ⟨β₁ * β₂, H.mul_mem hβ₁ hβ₂, ?_, ?_⟩
        · rw [Units.val_mul, Units.val_mul, map_mul]
          exact (mul_le_mul_of_nonneg_right h1 zero_le).trans
            (mul_le_mul_of_nonneg_left h2 zero_le)
        · rw [mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, mul_comm (m β₁.1)]
          exact (mul_le_mul_of_nonneg_right h2' zero_le).trans
            (mul_le_mul_of_nonneg_left h1' zero_le)
      inv_mem' := by
        rintro γ ⟨β, hβ, h1, h2⟩
        exact ⟨β, hβ, h2, by simpa using h1⟩ }

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_coarsenSubgroup_valuativeExtension {A B : Type u}
    [Field A] [Field B] [Algebra A B]
    (vA wA : ValuativeRel A) (hA : IsCoarsening vA wA)
    (vB : ValuativeRel B) (hv : letI := vA; letI := vB; ValuativeExtension A B) :
    letI := wA
    letI := @coarseningByConvexSubgroup B _ vB
      (example14_32_coarsenSubgroup vA wA hA vB hv)
    ValuativeExtension A B := by
  let wB := @coarseningByConvexSubgroup B _ vB
    (example14_32_coarsenSubgroup vA wA hA vB hv)
  refine @ValuativeExtension.mk A B _ _ wA wB _ fun x y ↦ ?_
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, @vle_zero_iff B _ wB, @vle_zero_iff A _ wA, map_eq_zero]
  · have hyB : algebraMap A B y ≠ 0 := (map_ne_zero (algebraMap A B)).mpr hy
    rw [← @div_vle_one_iff B _ wB _ _ hyB, ← @div_vle_one_iff A _ wA _ _ hy, ← map_div₀]
    let z := x / y
    change wB.vle (algebraMap A B z) 1 ↔ wA.vle z 1
    by_cases hz : z = 0
    · rw [hz, map_zero]
      let := wA
      exact ⟨fun _ ↦ (valuation A).vle_iff_le.mpr (by simp), fun _ ↦ Or.inl rfl⟩
    · have hzB : algebraMap A B z ≠ 0 := (map_ne_zero (algebraMap A B)).mpr hz
      let := vA
      let := vB
      have : ValuativeExtension A B := hv
      have hm := mapValueGroupWithZero_strictMono (A := A) (B := B)
      rw [w_vle_one_iff_exists_kernel hA hz]
      constructor
      · rintro (h0 | ⟨_, γ, ⟨β, hβ, hγ, _⟩, hle⟩)
        · exact (hzB h0).elim
        · refine ⟨β, hβ, hm.le_iff_le.mp ?_⟩
          rw [mapValueGroupWithZero_valuation]
          rw [map_one, one_mul] at hle
          exact hle.trans hγ
      · rintro ⟨u, hu, hzu⟩
        refine Or.inr ⟨one_ne_zero, Units.map (mapValueGroupWithZero A B).toMonoidHom u, ?_, ?_⟩
        · rcases le_total u.1 (u⁻¹).1 with hle | hle
          · refine ⟨u⁻¹, Subgroup.inv_mem _ hu, hm.monotone hle, ?_⟩
            change ((Units.map (mapValueGroupWithZero A B).toMonoidHom u)⁻¹).1 ≤
              mapValueGroupWithZero A B (u⁻¹).1
            rw [← map_inv]
            exact le_rfl
          · refine ⟨u, hu, le_rfl, ?_⟩
            change ((Units.map (mapValueGroupWithZero A B).toMonoidHom u)⁻¹).1 ≤
              mapValueGroupWithZero A B u.1
            rw [← map_inv]
            exact hm.monotone hle
        · rw [map_one, one_mul, ← mapValueGroupWithZero_valuation (A := A) (B := B)]
          exact hm.monotone hzu

private theorem example14_32_mem_integer_ofValuation_iff {F : Type*} [Field F]
    (A : ValuationSubring F) (x : F) :
    (letI := ValuativeRel.ofValuation A.valuation; x ∈ 𝒪[F]) ↔ x ∈ A := by
  let := ValuativeRel.ofValuation A.valuation
  refine (Valuation.mem_valuationSubring_iff (valuation F) x).trans ?_
  rw [← map_one (valuation F), ← (valuation F).vle_iff_le]
  change A.valuation x ≤ A.valuation 1 ↔ x ∈ A
  rw [map_one, ValuationSubring.valuation_le_one_iff]

/-- The valuation subring of the `wx`-residue field `𝓀[F]` induced by a finer valuative
relation `w` with `IsCoarsening w wx`. (Kuhlmann, Example 14.32) -/
noncomputable def example14_32_residueValuationSubring {F : Type u} [Field F]
    (w wx : ValuativeRel F) (_h : IsCoarsening w wx) :
    letI := wx; ValuationSubring 𝓀[F] :=
  letI := wx
  { carrier := { r : 𝓀[F] | ∃ x : 𝒪[F], IsLocalRing.residue 𝒪[F] x = r ∧ w.vle x.1 1 }
    one_mem' := ⟨1, map_one _, w.vle_refl 1⟩
    zero_mem' := by
      refine ⟨0, map_zero _, ?_⟩
      change w.vle 0 1
      let := w
      exact (valuation F).vle_iff_le.mpr (by simp)
    mul_mem' := by
      rintro a b ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
      refine ⟨x * y, map_mul _ _ _, ?_⟩
      change w.vle (x.1 * y.1) 1
      exact w.vle_trans (w.mul_vle_mul_left hx y.1) (by simpa using hy)
    add_mem' := by
      rintro a b ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
      exact ⟨x + y, map_add _ _ _, w.vle_add hx hy⟩
    neg_mem' := by
      rintro a ⟨x, rfl, hx⟩
      refine ⟨-x, map_neg _ _, ?_⟩
      change w.vle (-x.1) 1
      let := w
      exact (valuation F).vle_iff_le.mpr (by
        rw [Valuation.map_neg]
        exact (valuation F).vle_iff_le.mp hx)
    mem_or_inv_mem' := by
      intro r
      by_cases hr : r = 0
      · refine Or.inl ⟨0, by rw [map_zero, hr], ?_⟩
        change w.vle 0 1
        let := w
        exact (valuation F).vle_iff_le.mpr (by simp)
      · obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective r
        have hx1 : valuation F x.1 = 1 := by
          have hle : valuation F x.1 ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp x.2
          have hnlt : ¬ valuation F x.1 < 1 := fun hlt ↦
            hr (hx ▸ (IsLocalRing.residue_eq_zero_iff _).mpr
              ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt))
          exact le_antisymm hle (le_of_not_gt hnlt)
        have hx0 : x.1 ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
        have hinv : x.1⁻¹ ∈ 𝒪[F] :=
          (Valuation.mem_valuationSubring_iff _ _).mpr (by rw [map_inv₀, hx1, inv_one])
        have hmul : x * ⟨x.1⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
        have hres_inv : IsLocalRing.residue 𝒪[F] ⟨x.1⁻¹, hinv⟩ = r⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← hx, ← map_mul, hmul, map_one]
        rcases w.vle_total x.1 1 with hle | hge
        · exact Or.inl ⟨x, hx, hle⟩
        · refine Or.inr ⟨⟨x.1⁻¹, hinv⟩, hres_inv, ?_⟩
          have h1 : w.vle (1 * x.1⁻¹) (x.1 * x.1⁻¹) := w.mul_vle_mul_left hge x.1⁻¹
          simpa [mul_inv_cancel₀ hx0] using h1 }

/-- The valuative relation on the `wx`-residue field `𝓀[F]` induced by `w` when
`IsCoarsening w wx`. (Kuhlmann, Example 14.32) -/
@[instance_reducible]
noncomputable def example14_32_residueValuativeRel {F : Type u} [Field F]
    (w wx : ValuativeRel F) (h : IsCoarsening w wx) :
    letI := wx; ValuativeRel 𝓀[F] :=
  letI := wx
  ValuativeRel.ofValuation (example14_32_residueValuationSubring w wx h).valuation

private theorem example14_32_vle_one_of_residue_mem {F : Type u} [Field F]
    (w wx : ValuativeRel F) (h : IsCoarsening w wx) (x : letI := wx; 𝒪[F])
    (hx : letI := wx; IsLocalRing.residue 𝒪[F] x ∈
      example14_32_residueValuationSubring w wx h) :
    w.vle x.1 1 := by
  let := wx
  obtain ⟨u, hu_res, hu_w⟩ := hx
  have hres0 : IsLocalRing.residue 𝒪[F] (x - u) = 0 := by
    rw [map_sub, hu_res, sub_self]
  have hlt : valuation F (x.1 - u.1) < 1 :=
    (mem_maximalIdeal_iff_valuation_lt_one (x - u)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
  have hnwx : ¬ wx.vle 1 (x.1 - u.1) := fun hle ↦
    not_le_of_gt hlt (by simpa using (valuation F).vle_iff_le.mp hle)
  have hnw : ¬ w.vle 1 (x.1 - u.1) := fun hle ↦ hnwx (h 1 (x.1 - u.1) hle)
  have hsub : w.vle (x.1 - u.1) 1 := (w.vle_total (x.1 - u.1) 1).resolve_right hnw
  simpa [sub_add_cancel] using w.vle_add hsub hu_w

/-- Every finer valuation `w` with coarsening `wx` is recovered as the composition of `wx`
with the induced valuative relation on `𝓀[F]`. (Kuhlmann, Example 14.32) -/
theorem example14_32_eq_composeValuativeRel {F : Type u} [Field F]
    (w wx : ValuativeRel F) (h : IsCoarsening w wx) :
    w = composeValuativeRel wx (example14_32_residueValuativeRel w wx h) := by
  ext x y
  by_cases hy : y = 0
  · subst hy
    rw [@vle_zero_iff F _ w, @vle_zero_iff F _ (composeValuativeRel _ _)]
  · rw [← @div_vle_one_iff F _ w x y hy,
      ← @div_vle_one_iff F _ (composeValuativeRel _ _) x y hy,
      composeValuativeRel_vle_one_iff]
    let z := x / y
    change w.vle z 1 ↔
      z ∈ composeValuationSubring wx (example14_32_residueValuativeRel w wx h)
    constructor
    · intro hw
      let := wx
      have hzO : z ∈ 𝒪[F] := (Valuation.mem_valuationSubring_iff (valuation F) z).mpr (by
        rw [← map_one (valuation F)]
        exact (valuation F).vle_iff_le.mp (h z 1 hw))
      exact ⟨hzO, (example14_32_mem_integer_ofValuation_iff
        (example14_32_residueValuationSubring w wx h) _).mpr ⟨⟨z, hzO⟩, rfl, hw⟩⟩
    · rintro ⟨hzO, hres⟩
      let := wx
      exact example14_32_vle_one_of_residue_mem w wx h ⟨z, hzO⟩
        ((example14_32_mem_integer_ofValuation_iff
          (example14_32_residueValuationSubring w wx h) _).mp hres)

/-- Compatible coarsenings of a valuative extension induce a valuative extension on the
coarsened residue fields. (Kuhlmann, Example 14.32) -/
theorem example14_32_residueValuativeRel_valuativeExtension {A B : Type u}
    [Field A] [Field B] [Algebra A B]
    (vA wA : ValuativeRel A) (hA : IsCoarsening vA wA)
    (vB wB : ValuativeRel B) (hB : IsCoarsening vB wB)
    (hv : letI := vA; letI := vB; ValuativeExtension A B)
    (hw : letI := wA; letI := wB; ValuativeExtension A B) :
    letI := wA
    letI := wB
    haveI : ValuativeExtension A B := hw
    letI := example14_32_residueValuativeRel vA wA hA
    letI := example14_32_residueValuativeRel vB wB hB
    ValuativeExtension 𝓀[A] 𝓀[B] := by
  let := wA
  let := wB
  have : ValuativeExtension A B := hw
  let vAbar := example14_32_residueValuativeRel vA wA hA
  let vBbar := example14_32_residueValuativeRel vB wB hB
  have hmem (r : 𝓀[A]) :
      algebraMap 𝓀[A] 𝓀[B] r ∈ example14_32_residueValuationSubring vB wB hB ↔
        r ∈ example14_32_residueValuationSubring vA wA hA := by
    constructor
    · intro hrB
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      have hres : IsLocalRing.residue 𝒪[B] (algebraMap 𝒪[A] 𝒪[B] x) =
          algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] x) :=
        (IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[A]) (S := 𝒪[B]) x).symm
      have hvB : vB.vle (algebraMap A B x.1) 1 :=
        example14_32_vle_one_of_residue_mem vB wB hB (algebraMap 𝒪[A] 𝒪[B] x) (hres.symm ▸ hrB)
      have hvA : vA.vle x.1 1 := (hv.vle_iff_vle x.1 1).mp (by rwa [map_one])
      exact ⟨x, rfl, hvA⟩
    · rintro ⟨x, rfl, hvA⟩
      have hres : IsLocalRing.residue 𝒪[B] (algebraMap 𝒪[A] 𝒪[B] x) =
          algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] x) :=
        (IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[A]) (S := 𝒪[B]) x).symm
      have hvB : vB.vle (algebraMap A B x.1) 1 := by
        simpa only [map_one] using (hv.vle_iff_vle x.1 1).mpr hvA
      exact ⟨algebraMap 𝒪[A] 𝒪[B] x, hres, hvB⟩
  let := vAbar
  let := vBbar
  refine ⟨fun a b ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, vle_zero_iff, vle_zero_iff, map_eq_zero]
  · have hbB : algebraMap 𝓀[A] 𝓀[B] b ≠ 0 := (map_ne_zero (algebraMap 𝓀[A] 𝓀[B])).mpr hb
    rw [← div_vle_one_iff hbB, ← div_vle_one_iff hb, ← map_div₀]
    change (example14_32_residueValuationSubring vB wB hB).valuation
        (algebraMap 𝓀[A] 𝓀[B] (a / b)) ≤
        (example14_32_residueValuationSubring vB wB hB).valuation 1 ↔
      (example14_32_residueValuationSubring vA wA hA).valuation (a / b) ≤
        (example14_32_residueValuationSubring vA wA hA).valuation 1
    rw [map_one, map_one, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.valuation_le_one_iff]
    exact hmem (a / b)

end GeneralHelpers

section Example14_32Composite

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

noncomputable local instance (E : IntermediateField K₁ Kbar) : Algebra K₁ E :=
  E.algebra' (R' := K₁)

/-- For any `x`-adic extension `wxL` to `K₁⟮ϑ⟯`, every element of the residue field
`𝓀[K₁⟮ϑ⟯]` has its `p`-th power in `𝓀[K₁]`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_residue_pow_mem {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    letI := wxL.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    ∀ r : 𝓀[K₁⟮ϑ⟯], ∃ c : 𝓀[K₁], r ^ p = algebraMap 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] c := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP 𝓀[K₁] p := charP_residueField_of_charP
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  have : FiniteDimensional 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K₁) (L := K₁⟮ϑ⟯))
  exact (example14_32_pow_mem_and_purelyInsep
    (example14_32_xadic_residue_theta_mul_X_pow_adjoin hη hϑ wxL)
    (fun x hx ↦ example14_32_xadic_residue_not_pow ⟨x, hx⟩)
    (example14_32_xadic_inertiaDeg_eq hη hϑ wxL)).1

/-- For any `x`-adic extension `wxL` to `K₁⟮ϑ⟯`, the residue field extension
`𝓀[K₁⟮ϑ⟯] / 𝓀[K₁]` is purely inseparable (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_residue_isPurelyInseparable {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    letI := wxL.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    IsPurelyInseparable 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP 𝓀[K₁] p := charP_residueField_of_charP
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  have : FiniteDimensional 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K₁) (L := K₁⟮ϑ⟯))
  exact (example14_32_pow_mem_and_purelyInsep
    (example14_32_xadic_residue_theta_mul_X_pow_adjoin hη hϑ wxL)
    (fun x hx ↦ example14_32_xadic_residue_not_pow ⟨x, hx⟩)
    (example14_32_xadic_inertiaDeg_eq hη hϑ wxL)).2

omit hp [CharP k p] in
/-- Coarsening an extension of `v = v_x ∘ v_t` on `K₁⟮ϑ⟯` yields an extension of the
`x`-adic valuation `v_x` on `K₁⟮ϑ⟯`. (Kuhlmann, Example 14.32) -/
noncomputable def example14_32_coarsen_extension {ϑ : Kbar}
    (w : letI := example14_32ValuativeRel k; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    extensions K₁ K₁⟮ϑ⟯ :=
  letI := ratFuncValuativeRel K₀
  ⟨@coarseningByConvexSubgroup K₁⟮ϑ⟯ _ w.1
      (example14_32_coarsenSubgroup (example14_32ValuativeRel k) (ratFuncValuativeRel K₀)
        (isCoarsening_example14_32 k) w.1 w.2),
    example14_32_coarsenSubgroup_valuativeExtension (example14_32ValuativeRel k)
      (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k) w.1 w.2⟩

omit hp [CharP k p] in
/-- `example14_32_coarsen_extension w` is a coarsening of `w`. (Kuhlmann, Example 14.32) -/
theorem example14_32_isCoarsening_coarsen_extension {ϑ : Kbar}
    (w : letI := example14_32ValuativeRel k; extensions K₁ K₁⟮ϑ⟯) :
    IsCoarsening w.1 (example14_32_coarsen_extension w).1 :=
  @isCoarsening_coarseningByConvexSubgroup K₁⟮ϑ⟯ _ w.1
    (example14_32_coarsenSubgroup (example14_32ValuativeRel k) (ratFuncValuativeRel K₀)
      (isCoarsening_example14_32 k) w.1 w.2)

/-- The composed valuation `v = v_x ∘ v_t` on `K₁ = K₀(x)` extends uniquely to `K₁⟮ϑ⟯`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem subsingleton_extensions_example14_32_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := example14_32ValuativeRel k
    Subsingleton (extensions K₁ K₁⟮ϑ⟯) := by
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  let wx₁ := example14_32_coarsen_extension w₁
  let wx₂ := example14_32_coarsen_extension w₂
  have hwx : wx₁ = wx₂ :=
    @Subsingleton.elim _ (example14_32_xadic_subsingleton_extensions hη hϑ) wx₁ wx₂
  have hwx_val : wx₁.1 = wx₂.1 := congrArg Subtype.val hwx
  have hc₁ : IsCoarsening w₁.1 wx₁.1 := example14_32_isCoarsening_coarsen_extension w₁
  have hc₂ : IsCoarsening w₂.1 wx₁.1 :=
    hwx_val.symm ▸ example14_32_isCoarsening_coarsen_extension w₂
  have hres_eq :
      example14_32_residueValuativeRel w₁.1 wx₁.1 hc₁ =
        example14_32_residueValuativeRel w₂.1 wx₁.1 hc₂ := by
    let := ratFuncValuativeRel K₀
    let := wx₁.1
    have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wx₁.2
    have : IsPurelyInseparable 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
      example14_32_xadic_residue_isPurelyInseparable hη hϑ wx₁
    let := example14_32_residueValuativeRel
      (example14_32ValuativeRel k) (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k)
    let e₁ : extensions 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
      ⟨example14_32_residueValuativeRel w₁.1 wx₁.1 hc₁,
        example14_32_residueValuativeRel_valuativeExtension
          (example14_32ValuativeRel k) (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k)
          w₁.1 wx₁.1 hc₁ w₁.2 wx₁.2⟩
    let e₂ : extensions 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
      ⟨example14_32_residueValuativeRel w₂.1 wx₁.1 hc₂,
        example14_32_residueValuativeRel_valuativeExtension
          (example14_32ValuativeRel k) (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k)
          w₂.1 wx₁.1 hc₂ w₂.2 wx₁.2⟩
    exact congrArg Subtype.val (Subsingleton.elim e₁ e₂)
  rw [example14_32_eq_composeValuativeRel w₁.1 wx₁.1 hc₁,
    example14_32_eq_composeValuativeRel w₂.1 wx₁.1 hc₂, hres_eq]

end Example14_32Composite

end ValuativeRel
