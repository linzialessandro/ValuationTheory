/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationGroup
public import Mathlib.Algebra.CharP.Lemmas

/-!
# The inertia and ramification fields (Kuhlmann, §7.1, §7.2)

Let `L/K` be a field extension and `B` a valuation subring of `L` (or `ValuativeRel L`).
Following Kuhlmann (§7.1, (7.10)), the *inertia field* `T = B.inertiaField K` and the
*ramification field* `V = B.ramificationField K` are defined as the fixed fields of `G^i` and
`G^r` inside `separableClosure K L`, matching the design of `ValuationSubring.decompositionField`.

This file establishes:

* `ValuationSubring.inertiaField`, `ValuationSubring.ramificationField`,
  `ValuativeRel.inertiaField`, `ValuativeRel.ramificationField` (**Kuhlmann, §7.1, (7.10)**).
* `ValuationSubring.decompositionField_le_inertiaField`,
  `ValuationSubring.inertiaField_le_ramificationField`,
  `ValuationSubring.decompositionField_le_ramificationField` and `ValuativeRel` versions:
  `Z ≤ T ≤ V` (**Kuhlmann, Lemma 7.6**).
* `ValuationSubring.inertiaField_smul`, `ValuationSubring.ramificationField_smul` : conjugacy of
  the inertia and ramification fields (**Kuhlmann, Corollary 7.4**).
* `ValuationSubring.fixingSubgroup_inertiaField`,
  `ValuationSubring.fixingSubgroup_ramificationField` : for any normal algebraic extension `L/K`
  (separable or inseparable, arbitrary degree), `Gal(L / T) = G^i` and `Gal(L / V) = G^r`
  (**Kuhlmann, §7.1, p. 174**).
* `ValuationSubring.isGalois_inertiaField_over_decompositionField`,
  `ValuationSubring.isGalois_ramificationField_over_decompositionField`,
  `ValuationSubring.isGalois_ramificationField_over_inertiaField` :
  `T/Z`, `V/Z`, and `V/T` are Galois extensions (**Kuhlmann, Lemma 7.6**).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1 ((7.10), p. 174),
  §7.2 (Corollary 7.4, Lemma 7.6).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuationSubring

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The inertia field `(L|K, B)^i` of a valuation subring `B` of `L` over `K`, defined as the
fixed field of `B.inertiaGroup K` inside `separableClosure K L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
noncomputable def inertiaField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (B.inertiaGroup K) ⊓ separableClosure K L

/-- The ramification field `(L|K, B)^r` of a valuation subring `B` of `L` over `K`, defined as the
fixed field of `B.ramificationGroup K` inside `separableClosure K L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
noncomputable def ramificationField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (B.ramificationGroup K) ⊓ separableClosure K L

/-- Membership in `B.inertiaField K`: fixed by `B.inertiaGroup K` and separable over `K`. -/
theorem mem_inertiaField_iff {B : ValuationSubring L} {x : L} :
    x ∈ B.inertiaField K ↔
      (∀ σ ∈ B.inertiaGroup K, σ x = x) ∧ IsSeparable K x := by
  simp only [inertiaField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff,
    mem_separableClosure_iff]

/-- Membership in `B.ramificationField K`: fixed by `B.ramificationGroup K` and separable
over `K`. -/
theorem mem_ramificationField_iff {B : ValuationSubring L} {x : L} :
    x ∈ B.ramificationField K ↔
      (∀ σ ∈ B.ramificationGroup K, σ x = x) ∧ IsSeparable K x := by
  simp only [ramificationField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff,
    mem_separableClosure_iff]

/-- The inertia field is contained in the fixed field of `B.inertiaGroup K`. -/
theorem inertiaField_le_fixedField (B : ValuationSubring L) :
    B.inertiaField K ≤ IntermediateField.fixedField (B.inertiaGroup K) :=
  inf_le_left

/-- The inertia field is contained in `separableClosure K L`. -/
theorem inertiaField_le_separableClosure (B : ValuationSubring L) :
    B.inertiaField K ≤ separableClosure K L :=
  inf_le_right

/-- The ramification field is contained in the fixed field of `B.ramificationGroup K`. -/
theorem ramificationField_le_fixedField (B : ValuationSubring L) :
    B.ramificationField K ≤ IntermediateField.fixedField (B.ramificationGroup K) :=
  inf_le_left

/-- The ramification field is contained in `separableClosure K L`. -/
theorem ramificationField_le_separableClosure (B : ValuationSubring L) :
    B.ramificationField K ≤ separableClosure K L :=
  inf_le_right

/-- The inertia field is separable over `K` by construction. -/
instance instIsSeparableInertiaField (B : ValuationSubring L) :
    Algebra.IsSeparable K (B.inertiaField K) :=
  (le_separableClosure_iff K L _).mp (inertiaField_le_separableClosure B)

/-- The ramification field is separable over `K` by construction. -/
instance instIsSeparableRamificationField (B : ValuationSubring L) :
    Algebra.IsSeparable K (B.ramificationField K) :=
  (le_separableClosure_iff K L _).mp (ramificationField_le_separableClosure B)

/-- When `L/K` is separable, the inertia field coincides with
`IntermediateField.fixedField (B.inertiaGroup K)`. -/
theorem inertiaField_eq_fixedField [Algebra.IsSeparable K L] (B : ValuationSubring L) :
    B.inertiaField K = IntermediateField.fixedField (B.inertiaGroup K) := by
  rw [inertiaField, (separableClosure.eq_top_iff K L).mpr inferInstance, inf_top_eq]

/-- When `L/K` is separable, the ramification field coincides with
`IntermediateField.fixedField (B.ramificationGroup K)`. -/
theorem ramificationField_eq_fixedField [Algebra.IsSeparable K L] (B : ValuationSubring L) :
    B.ramificationField K = IntermediateField.fixedField (B.ramificationGroup K) := by
  rw [ramificationField, (separableClosure.eq_top_iff K L).mpr inferInstance, inf_top_eq]

/-- **Kuhlmann, Lemma 7.6**: the decomposition field is contained in the inertia field
(`Z ≤ T`). -/
theorem decompositionField_le_inertiaField (B : ValuationSubring L) :
    B.decompositionField K ≤ B.inertiaField K := by
  intro x hx
  rw [mem_decompositionField_iff] at hx
  exact mem_inertiaField_iff.mpr
    ⟨fun σ hσ ↦ hx.1 σ (inertiaGroup_le_decompositionSubgroup B hσ), hx.2⟩

/-- **Kuhlmann, Lemma 7.6**: the inertia field is contained in the ramification field
(`T ≤ V`). -/
theorem inertiaField_le_ramificationField (B : ValuationSubring L) :
    B.inertiaField K ≤ B.ramificationField K := by
  intro x hx
  rw [mem_inertiaField_iff] at hx
  exact mem_ramificationField_iff.mpr
    ⟨fun σ hσ ↦ hx.1 σ (ramificationGroup_le_inertiaGroup B hσ), hx.2⟩

/-- **Kuhlmann, Lemma 7.6**: the decomposition field is contained in the ramification field
(`Z ≤ V`). -/
theorem decompositionField_le_ramificationField (B : ValuationSubring L) :
    B.decompositionField K ≤ B.ramificationField K :=
  (decompositionField_le_inertiaField B).trans (inertiaField_le_ramificationField B)

/-- **Kuhlmann, Corollary 7.4**: conjugacy of inertia fields under `L ≃ₐ[K] L`. -/
theorem inertiaField_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).inertiaField K = (B.inertiaField K).map ι.toAlgHom := by
  ext x
  rw [mem_inertiaField_iff, IntermediateField.mem_map]
  constructor
  · rintro ⟨hfix, hsep⟩
    refine ⟨ι.symm x, mem_inertiaField_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩, by simp⟩
    · have hconj : ι * τ * ι⁻¹ ∈ (ι • B).inertiaGroup K := by
        rw [mem_inertiaGroup_smul_iff]
        have : ι⁻¹ * (ι * τ * ι⁻¹) * ι = τ := by simp [mul_assoc]
        rwa [this]
      have := hfix (ι * τ * ι⁻¹) hconj
      simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
      exact ι.injective (by simpa using this)
    · exact (map_mem_separableClosure_iff ι.symm.toAlgHom).mpr hsep
  · rintro ⟨y, hy, rfl⟩
    rw [mem_inertiaField_iff] at hy
    refine ⟨fun σ hσ ↦ ?_, (map_mem_separableClosure_iff ι.toAlgHom).mpr hy.2⟩
    have := hy.1 (ι⁻¹ * σ * ι) ((mem_inertiaGroup_smul_iff ι σ B).mp hσ)
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
    exact ι.symm_apply_eq.mp this

/-- **Kuhlmann, Corollary 7.4**: conjugacy of ramification fields under `L ≃ₐ[K] L`. -/
theorem ramificationField_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).ramificationField K = (B.ramificationField K).map ι.toAlgHom := by
  ext x
  rw [mem_ramificationField_iff, IntermediateField.mem_map]
  constructor
  · rintro ⟨hfix, hsep⟩
    refine ⟨ι.symm x, mem_ramificationField_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩, by simp⟩
    · have hconj : ι * τ * ι⁻¹ ∈ (ι • B).ramificationGroup K := by
        rw [mem_ramificationGroup_smul_iff]
        have : ι⁻¹ * (ι * τ * ι⁻¹) * ι = τ := by simp [mul_assoc]
        rwa [this]
      have := hfix (ι * τ * ι⁻¹) hconj
      simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
      exact ι.injective (by simpa using this)
    · exact (map_mem_separableClosure_iff ι.symm.toAlgHom).mpr hsep
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ramificationField_iff] at hy
    refine ⟨fun σ hσ ↦ ?_, (map_mem_separableClosure_iff ι.toAlgHom).mpr hy.2⟩
    have := hy.1 (ι⁻¹ * σ * ι) ((mem_ramificationGroup_smul_iff ι σ B).mp hσ)
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
    exact ι.symm_apply_eq.mp this

end Basic

section Normal

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

private theorem pow_mem_nonunits_iff {B : ValuationSubring L} {z : L} {m : ℕ} (hm : m ≠ 0) :
    z ^ m ∈ B.nonunits ↔ z ∈ B.nonunits := by
  rw [mem_nonunits_iff, mem_nonunits_iff, map_pow]
  exact pow_lt_one_iff hm

private theorem mem_inertiaGroup_iff_restrictNormal_separableClosure
    (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ B.inertiaGroup K ↔
      AlgEquiv.restrictNormalHom (separableClosure K L) σ ∈
        (B.comap (algebraMap (separableClosure K L) L)).inertiaGroup K := by
  let S := separableClosure K L
  let BS := B.comap (algebraMap S L)
  rw [mem_inertiaGroup_iff, mem_inertiaGroup_iff]
  constructor
  · intro h y hy
    have hcomm := AlgEquiv.restrictNormal_commutes σ S y
    change ((AlgEquiv.restrictNormalHom S σ) y : L) = σ y.1 at hcomm
    have hsub : ((AlgEquiv.restrictNormalHom S σ) y - y : S).1 = σ y.1 - y.1 := by
      change ((AlgEquiv.restrictNormalHom S σ) y : L) - (y : L) = σ y.1 - y.1
      rw [hcomm]
    rw [mem_nonunits_iff_or]
    have hL := h y.1 hy
    rw [mem_nonunits_iff_or] at hL
    rcases hL with h0 | hinv
    · exact Or.inl (Subtype.ext (hsub.trans h0))
    · refine Or.inr fun hmem ↦ hinv ?_
      change S.val (((AlgEquiv.restrictNormalHom S σ) y - y)⁻¹) ∈ B at hmem
      rwa [map_inv₀,
        show S.val ((AlgEquiv.restrictNormalHom S σ) y - y) = σ y.1 - y.1 from hsub] at hmem
  · intro h x hx
    let p := ringExpChar S
    have hpL : ExpChar L p := expChar_of_injective_ringHom (algebraMap S L).injective p
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem S p x
    have ha_val : (a : L) = x ^ (p ^ n) := ha
    have haB : a ∈ BS := by
      dsimp only [BS]
      rw [mem_comap]
      change (a : L) ∈ B
      rw [ha_val]
      exact B.pow_mem hx _
    have hpn_ne : p ^ n ≠ 0 := pow_ne_zero _ (expChar_pos S p).ne'
    have ha_nu : (AlgEquiv.restrictNormalHom S σ) a - a ∈ BS.nonunits := h a haB
    have hcomm := AlgEquiv.restrictNormal_commutes σ S a
    change ((AlgEquiv.restrictNormalHom S σ) a : L) = σ a.1 at hcomm
    have hpow_nu : (σ x - x) ^ (p ^ n) ∈ B.nonunits := by
      have hpow_eq : (σ x - x) ^ (p ^ n) = ((AlgEquiv.restrictNormalHom S σ) a - a : S).1 := by
        rw [sub_pow_expChar_pow (p := p), ← map_pow, ← ha_val]
        change σ a.1 - a.1 = ((AlgEquiv.restrictNormalHom S σ) a : L) - a.1
        rw [hcomm]
      rw [hpow_eq]
      rw [mem_nonunits_iff_or] at ha_nu ⊢
      rcases ha_nu with h0 | hinv
      · exact Or.inl (by
          have := congrArg Subtype.val h0
          simpa using this)
      · refine Or.inr fun hmem ↦ hinv ?_
        dsimp only [BS]
        rw [mem_comap]
        change (((AlgEquiv.restrictNormalHom S σ) a - a)⁻¹ : S).1 ∈ B
        simpa [map_inv₀] using hmem
    exact (pow_mem_nonunits_iff hpn_ne).mp hpow_nu

private theorem mem_ramificationGroup_iff_restrictNormal_separableClosure
    (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ B.ramificationGroup K ↔
      AlgEquiv.restrictNormalHom (separableClosure K L) σ ∈
        (B.comap (algebraMap (separableClosure K L) L)).ramificationGroup K := by
  let S := separableClosure K L
  let BS := B.comap (algebraMap S L)
  rw [mem_ramificationGroup_iff, mem_ramificationGroup_iff]
  constructor
  · intro h y hy0
    have hy0' : (y : L) ≠ 0 := fun h0 ↦ hy0 (Subtype.ext h0)
    have hcomm := AlgEquiv.restrictNormal_commutes σ S y
    change ((AlgEquiv.restrictNormalHom S σ) y : L) = σ y.1 at hcomm
    have hsub : ((AlgEquiv.restrictNormalHom S σ) y / y - 1 : S).1 = σ y.1 / y.1 - 1 := by
      simp [hcomm]
    rw [mem_nonunits_iff_or]
    have hL := h y.1 hy0'
    rw [mem_nonunits_iff_or] at hL
    rcases hL with h0 | hinv
    · exact Or.inl (Subtype.ext (hsub.trans h0))
    · refine Or.inr fun hmem ↦ hinv ?_
      change S.val (((AlgEquiv.restrictNormalHom S σ) y / y - 1)⁻¹) ∈ B at hmem
      rwa [map_inv₀,
        show S.val ((AlgEquiv.restrictNormalHom S σ) y / y - 1) = σ y.1 / y.1 - 1 from hsub]
        at hmem
  · intro h x hx0
    let p := ringExpChar S
    have hpL : ExpChar L p := expChar_of_injective_ringHom (algebraMap S L).injective p
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem S p x
    have ha_val : (a : L) = x ^ (p ^ n) := ha
    have ha0 : a ≠ 0 := fun h0 ↦ by
      have := congrArg Subtype.val h0
      rw [ha_val] at this
      exact pow_ne_zero _ hx0 this
    have hpn_ne : p ^ n ≠ 0 := pow_ne_zero _ (expChar_pos S p).ne'
    have ha_nu : (AlgEquiv.restrictNormalHom S σ) a / a - 1 ∈ BS.nonunits := h a ha0
    have hcomm := AlgEquiv.restrictNormal_commutes σ S a
    change ((AlgEquiv.restrictNormalHom S σ) a : L) = σ a.1 at hcomm
    have hpow_nu : (σ x / x - 1) ^ (p ^ n) ∈ B.nonunits := by
      have hpow_eq : (σ x / x - 1) ^ (p ^ n) =
          ((AlgEquiv.restrictNormalHom S σ) a / a - 1 : S).1 := by
        rw [sub_pow_expChar_pow (p := p), one_pow, div_pow, ← map_pow, ← ha_val]
        change σ a.1 / a.1 - 1 = ((AlgEquiv.restrictNormalHom S σ) a : L) / a.1 - 1
        rw [hcomm]
      rw [hpow_eq]
      rw [mem_nonunits_iff_or] at ha_nu ⊢
      rcases ha_nu with h0 | hinv
      · exact Or.inl (by
          have := congrArg Subtype.val h0
          simpa using this)
      · refine Or.inr fun hmem ↦ hinv ?_
        dsimp only [BS]
        rw [mem_comap]
        change (((AlgEquiv.restrictNormalHom S σ) a / a - 1)⁻¹ : S).1 ∈ B
        simpa [map_inv₀] using hmem
    exact (pow_mem_nonunits_iff hpn_ne).mp hpow_nu

private theorem fixedField_inf_separableClosure_eq_lift
    (H : Subgroup (L ≃ₐ[K] L))
    (HS : Subgroup (separableClosure K L ≃ₐ[K] separableClosure K L))
    (hH : ∀ σ : L ≃ₐ[K] L,
      σ ∈ H ↔ AlgEquiv.restrictNormalHom (separableClosure K L) σ ∈ HS) :
    IntermediateField.fixedField H ⊓ separableClosure K L =
      IntermediateField.lift (IntermediateField.fixedField HS) := by
  let S := separableClosure K L
  ext x
  constructor
  · rintro ⟨hxfix, hxS⟩
    refine (IntermediateField.mem_lift (⟨x, hxS⟩ : S)).mpr ?_
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := S) (E := L) τ
    have hσH : σ ∈ H := (hH σ).mpr (hσ.symm ▸ hτ)
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hxS⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hxS⟩ : L) = σ x at h1
    rw [hσ, (IntermediateField.mem_fixedField_iff H x).mp hxfix σ hσH] at h1
    exact h1
  · intro hx
    have hxS : x ∈ S := IntermediateField.lift_le _ hx
    have hxfix := (IntermediateField.mem_lift (⟨x, hxS⟩ : S)).mp hx
    rw [IntermediateField.mem_fixedField_iff] at hxfix
    refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, hxS⟩
    have hres : AlgEquiv.restrictNormalHom S σ ∈ HS := (hH σ).mp hσ
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hxS⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hxS⟩ : L) = σ x at h1
    rw [hxfix _ hres] at h1
    exact h1.symm

private theorem fixingSubgroup_inf_separableClosure_eq
    (H : Subgroup (L ≃ₐ[K] L))
    (HS : Subgroup (separableClosure K L ≃ₐ[K] separableClosure K L))
    (hHS_closed : IsClosed (HS : Set (separableClosure K L ≃ₐ[K] separableClosure K L)))
    (hH : ∀ σ : L ≃ₐ[K] L,
      σ ∈ H ↔ AlgEquiv.restrictNormalHom (separableClosure K L) σ ∈ HS) :
    (IntermediateField.fixedField H ⊓ separableClosure K L).fixingSubgroup = H := by
  let S := separableClosure K L
  have hgal : (IntermediateField.fixedField HS).fixingSubgroup = HS :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨HS, hHS_closed⟩
  ext σ
  rw [hH σ, ← hgal, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff, fixedField_inf_separableClosure_eq_lift H HS hH]
  constructor
  · intro h y hy
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ S y
    change ((AlgEquiv.restrictNormalHom S σ) y : L) = σ y.1 at h1
    exact h1.trans (h y.1 ((IntermediateField.mem_lift y).mpr hy))
  · intro h x hx
    have hxS : x ∈ S := IntermediateField.lift_le _ hx
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hxS⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hxS⟩ : L) = σ x at h1
    rw [← h1]
    exact congrArg Subtype.val (h ⟨x, hxS⟩ ((IntermediateField.mem_lift ⟨x, hxS⟩).mp hx))

/-- The fixing subgroup of the inertia field equals the inertia group, for any normal algebraic
extension `L/K` of arbitrary degree
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, p. 174). -/
theorem fixingSubgroup_inertiaField (B : ValuationSubring L) :
    (B.inertiaField K).fixingSubgroup = B.inertiaGroup K :=
  fixingSubgroup_inf_separableClosure_eq (B.inertiaGroup K)
    ((B.comap (algebraMap (separableClosure K L) L)).inertiaGroup K)
    (isClosed_inertiaGroup _)
    (mem_inertiaGroup_iff_restrictNormal_separableClosure B)

/-- The fixing subgroup of the ramification field equals the ramification group, for any normal
algebraic extension `L/K` of arbitrary degree
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, p. 174). -/
theorem fixingSubgroup_ramificationField (B : ValuationSubring L) :
    (B.ramificationField K).fixingSubgroup = B.ramificationGroup K :=
  fixingSubgroup_inf_separableClosure_eq (B.ramificationGroup K)
    ((B.comap (algebraMap (separableClosure K L) L)).ramificationGroup K)
    (isClosed_ramificationGroup _)
    (mem_ramificationGroup_iff_restrictNormal_separableClosure B)

private theorem isGalois_extendScalars_of_stable {E F : IntermediateField K L} (hEF : E ≤ F)
    (hF_sep : Algebra.IsSeparable K F)
    (hstab : ∀ σ ∈ E.fixingSubgroup, F.map σ.toAlgHom = F) :
    IsGalois E (IntermediateField.extendScalars hEF) := by
  have hsep : Algebra.IsSeparable E (IntermediateField.extendScalars hEF) := ⟨fun x ↦ by
    have hxK : IsSeparable K (x.1 : L) := by
      have h1 := hF_sep.isSeparable K (⟨x.1, x.2⟩ : F)
      rwa [IsSeparable, ← minpoly.algHom_eq F.val F.val.injective ⟨x.1, x.2⟩] at h1
    have hxE : IsSeparable E (x.1 : L) := IsSeparable.tower_top E hxK
    change (minpoly E x).Separable
    rwa [← minpoly.algHom_eq (IntermediateField.extendScalars hEF).val
      (IntermediateField.extendScalars hEF).val.injective x]⟩
  have hnorm : Normal E (IntermediateField.extendScalars hEF) := by
    refine ⟨fun x ↦ ?_⟩
    have hmin_eq : minpoly E x = minpoly E (x.1 : L) :=
      (minpoly.algHom_eq (IntermediateField.extendScalars hEF).val
        (IntermediateField.extendScalars hEF).val.injective x).symm
    have hsplitsL : ((minpoly E x).map (algebraMap E L)).Splits := by
      rw [hmin_eq]
      exact (inferInstance : Normal E L).splits x.1
    rw [Polynomial.splits_iff_exists_multiset] at hsplitsL ⊢
    obtain ⟨s, hs⟩ := hsplitsL
    have hs_mem : ∀ y ∈ s, y ∈ F := fun y hy ↦ by
      have hy_root : ((minpoly E x).map (algebraMap E L)).IsRoot y := by
        rw [Polynomial.IsRoot.def, hs, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : L) ∈
            s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      have hy_aeval : Polynomial.aeval y (minpoly E (x.1 : L)) = 0 := by
        rw [← hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hy_root
      obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := E) (x.1 : L)) hy_aeval
      let σ : E.fixingSubgroup := E.fixingSubgroupEquiv.symm τ
      have hσx : σ.1 x.1 = y :=
        (congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x.1).trans hτ
      have hmem_map : y ∈ F.map σ.1.toAlgHom :=
        (IntermediateField.mem_map _).mpr ⟨x.1, x.2, hσx⟩
      rwa [hstab σ.1 σ.2] at hmem_map
    let sF : Multiset (IntermediateField.extendScalars hEF) :=
      s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h)
    refine ⟨sF, ?_⟩
    apply Polynomial.map_injective (algebraMap (IntermediateField.extendScalars hEF) L)
      Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq E _ L, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      simp [Polynomial.leadingCoeff_map_of_injective (algebraMap E _).injective]
    · congr 1
      symm
      dsimp only [sF]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Multiset.pmap_eq_map (p := (· ∈ s)) (fun r ↦ Polynomial.X - Polynomial.C r) s
        (fun _ h ↦ h)
  exact ⟨⟩

/-- **Kuhlmann, Lemma 7.6**: the inertia field `T` is a Galois extension of the decomposition field
`Z`. -/
theorem isGalois_inertiaField_over_decompositionField (B : ValuationSubring L) :
    IsGalois (B.decompositionField K)
      (IntermediateField.extendScalars (decompositionField_le_inertiaField (K := K) B)) := by
  refine isGalois_extendScalars_of_stable (decompositionField_le_inertiaField (K := K) B)
    inferInstance fun σ hσ ↦ ?_
  rw [fixingSubgroup_decompositionField] at hσ
  have hB : σ • B = B := MulAction.mem_stabilizer_iff.mp hσ
  rw [← inertiaField_smul σ B, hB]

/-- **Kuhlmann, Lemma 7.6**: the ramification field `V` is a Galois extension of the decomposition
field `Z`. -/
theorem isGalois_ramificationField_over_decompositionField (B : ValuationSubring L) :
    IsGalois (B.decompositionField K)
      (IntermediateField.extendScalars (decompositionField_le_ramificationField (K := K) B)) := by
  refine isGalois_extendScalars_of_stable (decompositionField_le_ramificationField (K := K) B)
    inferInstance fun σ hσ ↦ ?_
  rw [fixingSubgroup_decompositionField] at hσ
  have hB : σ • B = B := MulAction.mem_stabilizer_iff.mp hσ
  rw [← ramificationField_smul σ B, hB]

/-- **Kuhlmann, Lemma 7.6**: the ramification field `V` is a Galois extension of the inertia field
`T`. -/
theorem isGalois_ramificationField_over_inertiaField (B : ValuationSubring L) :
    IsGalois (B.inertiaField K)
      (IntermediateField.extendScalars (inertiaField_le_ramificationField (K := K) B)) := by
  refine isGalois_extendScalars_of_stable (inertiaField_le_ramificationField (K := K) B)
    inferInstance fun σ hσ ↦ ?_
  rw [fixingSubgroup_inertiaField] at hσ
  have hB : σ • B = B :=
    MulAction.mem_stabilizer_iff.mp (inertiaGroup_le_decompositionSubgroup B hσ)
  rw [← ramificationField_smul σ B, hB]

end Normal

end ValuationSubring

namespace ValuativeRel

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The inertia field `(L|K, v)^i` of a valued field extension `(L/K, v)` as an intermediate field
of `L/K` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
noncomputable abbrev inertiaField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : IntermediateField K L :=
  (valuation L).valuationSubring.inertiaField K

/-- The ramification field `(L|K, v)^r` of a valued field extension `(L/K, v)` as an intermediate
field of `L/K` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
noncomputable abbrev ramificationField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : IntermediateField K L :=
  (valuation L).valuationSubring.ramificationField K

/-- When `L/K` is separable, `inertiaField K` coincides with
`IntermediateField.fixedField (inertiaGroup K)`. -/
theorem inertiaField_eq_fixedField [ValuativeRel L] [Algebra.IsSeparable K L] :
    inertiaField K (L := L) =
      IntermediateField.fixedField (inertiaGroup K (L := L)) :=
  ValuationSubring.inertiaField_eq_fixedField _

/-- When `L/K` is separable, `ramificationField K` coincides with
`IntermediateField.fixedField (ramificationGroup K)`. -/
theorem ramificationField_eq_fixedField [ValuativeRel L] [Algebra.IsSeparable K L] :
    ramificationField K (L := L) =
      IntermediateField.fixedField (ramificationGroup K (L := L)) :=
  ValuationSubring.ramificationField_eq_fixedField _

/-- **Kuhlmann, Lemma 7.6** (`ValuativeRel` form): `Z ≤ T`. -/
theorem decompositionField_le_inertiaField [ValuativeRel L] :
    decompositionField K (L := L) ≤ inertiaField K (L := L) :=
  ValuationSubring.decompositionField_le_inertiaField _

/-- **Kuhlmann, Lemma 7.6** (`ValuativeRel` form): `T ≤ V`. -/
theorem inertiaField_le_ramificationField [ValuativeRel L] :
    inertiaField K (L := L) ≤ ramificationField K (L := L) :=
  ValuationSubring.inertiaField_le_ramificationField _

/-- **Kuhlmann, Lemma 7.6** (`ValuativeRel` form): `Z ≤ V`. -/
theorem decompositionField_le_ramificationField [ValuativeRel L] :
    decompositionField K (L := L) ≤ ramificationField K (L := L) :=
  ValuationSubring.decompositionField_le_ramificationField _

/-- **Kuhlmann, §7.1, p. 174** (`ValuativeRel` form): `Gal(L / T) = G^i`. -/
theorem fixingSubgroup_inertiaField [Normal K L] [ValuativeRel L] :
    (inertiaField K (L := L)).fixingSubgroup = inertiaGroup K (L := L) :=
  ValuationSubring.fixingSubgroup_inertiaField _

/-- **Kuhlmann, §7.1, p. 174** (`ValuativeRel` form): `Gal(L / V) = G^r`. -/
theorem fixingSubgroup_ramificationField [Normal K L] [ValuativeRel L] :
    (ramificationField K (L := L)).fixingSubgroup = ramificationGroup K (L := L) :=
  ValuationSubring.fixingSubgroup_ramificationField _

end Basic

end ValuativeRel
