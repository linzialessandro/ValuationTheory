/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteIntersectionRamificationDegree

/-!
# Intersection with the absolute ramification field, part 3 (Kuhlmann, Lemma 7.32(b))

The `p`-group statement of **Kuhlmann, Lemma 7.32(b)** for finite `L / K`, together with the
internal comparison lemmas between the inertia field and the normal closure.

* `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional`
  (`vL / v(L ∩ K^r)` is a `p`-group for finite `L / K`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(b).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

open AbsoluteIntersection

section RamificationIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- Helper for equation (7.20): for `T₀ ≤ V₀ ≤ V ≤ K^r` and `T₀ ≤ T ≤ V` with `𝓀[T₀] = 𝓀[V₀]` and
`𝓀[T] = 𝓀[V]`, `[V : V₀] = ramificationIdx V₀ V * inertiaDeg T₀ T`. -/
private theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_tower_le_ramification
    {T₀ V₀ T V : IntermediateField K (AlgebraicClosure K)}
    (hT₀V₀ : T₀ ≤ V₀) (hT₀T : T₀ ≤ T) (hV₀V : V₀ ≤ V) (hTV : T ≤ V)
    (hV_le : V ≤ ValuativeRel.absoluteRamificationField K) [FiniteDimensional K V]
    (hsurj₀ :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
      letI : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
      haveI : ValuativeExtension T₀ V₀ :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      Function.Surjective (algebraMap 𝓀[T₀] 𝓀[V₀]))
    (hsurj₁ :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
      letI : Algebra T V := RingHom.toAlgebra (IntermediateField.inclusion hTV).toRingHom
      haveI : ValuativeExtension T V :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      Function.Surjective (algebraMap 𝓀[T] 𝓀[V])) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
    letI : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
    letI : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
    haveI : ValuativeExtension V₀ V :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension T₀ T :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank V₀ (IntermediateField.extendScalars hV₀V) =
      ramificationIdx V₀ V * inertiaDeg T₀ T := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let V_V₀ := IntermediateField.extendScalars hV₀V
  let := ValuativeRel.comap (algebraMap V_V₀ (AlgebraicClosure K))
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra T V := RingHom.toAlgebra (IntermediateField.inclusion hTV).toRingHom
  let : Algebra T₀ V :=
    RingHom.toAlgebra (IntermediateField.inclusion (hT₀V₀.trans hV₀V)).toRingHom
  have : IsScalarTower K T₀ V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ V₀ V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ T V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀_ext : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTV_ext : ValuativeExtension T V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀V_ext : ValuativeExtension T₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext' : ValuativeExtension V₀ V_V₀ := valuativeExtension_extendScalars hV₀V
  have hfin_VV₀ : FiniteDimensional V₀ V_V₀ := by
    let e : V ≃ₐ[K] V_V₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K V_V₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K V₀ _
  have h729 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField hV₀V hV_le
  let eV : V_V₀ ≃+* V :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvV : ∀ x y : V_V₀, eV x ≤ᵥ eV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_eq := @ramificationIdx_eq_of_ringEquiv V₀ V_V₀ V₀ V _ _ _ _ _ _ _ _ _ _ hV₀V_ext'
    hV₀V_ext (RingEquiv.refl V₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_eq := @inertiaDeg_eq_of_ringEquiv V₀ V_V₀ V₀ V _ _ _ _ _ _ _ _ _ _ hV₀V_ext'
    hV₀V_ext (RingEquiv.refl V₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_T₀V₀ : inertiaDeg T₀ V₀ = 1 := inertiaDeg_eq_one_of_surjective hsurj₀
  have hf_TV : inertiaDeg T V = 1 := inertiaDeg_eq_one_of_surjective hsurj₁
  have : FiniteDimensional T₀ V := Module.Finite.of_restrictScalars_finite K T₀ V
  have hf_V₀V : inertiaDeg V₀ V = inertiaDeg T₀ T := by
    have hm1 := inertiaDeg_mul_inertiaDeg (K := T₀) (F := V₀) (L := V)
    have hm2 := inertiaDeg_mul_inertiaDeg (K := T₀) (F := T) (L := V)
    rw [hf_T₀V₀, one_mul] at hm1
    rw [hf_TV, mul_one] at hm2
    exact hm1.trans hm2.symm
  exact h729.trans (by rw [he_eq, hf_eq, hf_V₀V])

/-- Helper for Lemma 7.32(b): for `L ≤ LT ≤ L ⊔ K^i`, `[LT : L] = inertiaDeg L LT`. -/
private theorem finrank_eq_inertiaDeg_of_le_sup_inertia
    {L LT : IntermediateField K (AlgebraicClosure K)}
    (hLLT : L ≤ LT) (hLT_le : LT ≤ L ⊔ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional L (IntermediateField.extendScalars hLLT)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
    haveI : ValuativeExtension L LT :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank L (IntermediateField.extendScalars hLLT) = inertiaDeg L LT := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let LT_L := IntermediateField.extendScalars hLLT
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT_L (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLT_le_Li : LT_L ≤ ValuativeRel.inertiaField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteInertiaField K := hLT_le hx
    rw [← ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L] at hx'
    exact hx'
  have hZ_L : ValuativeRel.decompositionField L (L := AlgebraicClosure K) ≤
      (⊥ : IntermediateField L (AlgebraicClosure K)) := by
    rw [ValuativeRel.decompositionField_eq_bot_of_isHenselian]
  let LT_bot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField L _) ≤ LT_L)
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField L (AlgebraicClosure K))
    (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT_bot (AlgebraicClosure K))
  have : ValuativeExtension (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot :=
    valuativeExtension_extendScalars bot_le
  have hfin_bot : FiniteDimensional (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot := by
    let eAlg : LT_L ≃ₐ[L] LT_bot :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional L LT_bot := eAlg.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite L _ _
  have hbot := finrank_eq_inertiaDeg_of_le_inertiaField (K := L) (L := AlgebraicClosure K)
    hZ_L bot_le hLT_le_Li
  let eBot : (⊥ : IntermediateField L (AlgebraicClosure K)) ≃+* L :=
    (IntermediateField.botEquiv L (AlgebraicClosure K)).toRingEquiv
  let eTop : LT_bot ≃+* LT :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hcomm : ∀ a : (⊥ : IntermediateField L (AlgebraicClosure K)),
      eTop (algebraMap _ LT_bot a) = algebraMap L LT (eBot a) := by
    intro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    apply Subtype.ext
    change algebraMap L (AlgebraicClosure K) c =
      algebraMap L (AlgebraicClosure K) (eBot ⟨algebraMap L (AlgebraicClosure K) c, _⟩)
    congr 1
    exact ((IntermediateField.botEquiv L (AlgebraicClosure K)).commutes c).symm
  have hvBot : ∀ x y : (⊥ : IntermediateField L (AlgebraicClosure K)),
      eBot x ≤ᵥ eBot y ↔ x ≤ᵥ y := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hy
    have ha : eBot ⟨algebraMap L _ a, hx⟩ = a :=
      (IntermediateField.botEquiv L (AlgebraicClosure K)).commutes a
    have hb : eBot ⟨algebraMap L _ b, hy⟩ = b :=
      (IntermediateField.botEquiv L (AlgebraicClosure K)).commutes b
    rw [ha, hb, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  have hvTop : ∀ x y : LT_bot, eTop x ≤ᵥ eTop y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hfin_eq : Module.finrank (⊥ : IntermediateField L (AlgebraicClosure K)) LT_bot =
      Module.finrank L LT_L := by
    let eTop' : LT_bot ≃+* LT_L :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBot eTop' (RingHom.ext fun a ↦
      Subtype.ext (congrArg Subtype.val (hcomm a).symm))
  have hf_eq := inertiaDeg_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
  rw [← hfin_eq, ← hf_eq]
  exact hbot

/-- Helper for Lemma 7.32(b): for `T₀ ≤ T ≤ K^i`, `[T : T₀] = inertiaDeg T₀ T`. -/
private theorem finrank_eq_inertiaDeg_of_le_absoluteInertia
    {T₀ T : IntermediateField K (AlgebraicClosure K)}
    (hT₀T : T₀ ≤ T) (hT_le : T ≤ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional K T] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
    letI : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
    haveI : ValuativeExtension T₀ T :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank T₀ (IntermediateField.extendScalars hT₀T) = inertiaDeg T₀ T := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T_T₀ := IntermediateField.extendScalars hT₀T
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T_T₀ (AlgebraicClosure K))
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : ValuativeExtension T₀ T_T₀ := valuativeExtension_extendScalars hT₀T
  have hfin_TT₀ : FiniteDimensional T₀ T_T₀ := by
    let e : T ≃ₐ[K] T_T₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K T_T₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ _
  have hZ : ValuativeRel.decompositionField K (L := AlgebraicClosure K) ≤ T₀ := by
    rw [ValuativeRel.decompositionField_algebraicClosure_eq_bot K]; exact bot_le
  have hdeg := finrank_eq_inertiaDeg_of_le_inertiaField (K := K) (L := AlgebraicClosure K)
    hZ hT₀T hT_le
  let eT : T_T₀ ≃+* T :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvT : ∀ x y : T_T₀, eT x ≤ᵥ eT y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  exact hdeg.trans (inertiaDeg_eq_of_ringEquiv (RingEquiv.refl T₀) eT (fun _ _ ↦ Iff.rfl) hvT
    (fun _ ↦ rfl))

/-- Helper for Lemma 7.32(b): pure inseparability of `𝓀[LV] / 𝓀[LT]` when
`N ⊓ K^i ≤ LT ≤ LV ≤ N`. -/
private theorem isPurelyInseparable_residueField_between_inertia_normal
    {N LT LV : IntermediateField K (AlgebraicClosure K)}
    (hTLT : N ⊓ ValuativeRel.absoluteInertiaField K ≤ LT) (hLTLV : LT ≤ LV) (hLVN : LV ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
    haveI : ValuativeExtension LT LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPurelyInseparable 𝓀[LT] 𝓀[LV] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let : Algebra T LT := RingHom.toAlgebra (IntermediateField.inclusion hTLT).toRingHom
  let : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
  let : Algebra LV N := RingHom.toAlgebra (IntermediateField.inclusion hLVN).toRingHom
  let : Algebra LT N :=
    RingHom.toAlgebra (IntermediateField.inclusion (hLTLV.trans hLVN)).toRingHom
  let : Algebra T N :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
  have : IsScalarTower T LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower LT LV N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hTLT_ext : ValuativeExtension T LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTLV_ext : ValuativeExtension LT LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLVN_ext : ValuativeExtension LV N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTN_ext : ValuativeExtension LT N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTN_ext : ValuativeExtension T N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hpi_N : IsPurelyInseparable 𝓀[T] 𝓀[N] :=
    isPurelyInseparable_residueField_over_inf_absoluteInertiaField N
  have hpi_LTN : IsPurelyInseparable 𝓀[LT] 𝓀[N] :=
    IsPurelyInseparable.tower_top 𝓀[T] 𝓀[LT] 𝓀[N]
  have hKLT : ValuativeExtension K LT := valuativeExtension_of_intermediateField LT
  have hExpLT : ExpChar 𝓀[LT] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[LT]).injective (ringExpChar 𝓀[K])
  refine (isPurelyInseparable_iff_pow_mem 𝓀[LT] (ringExpChar 𝓀[K])).mpr fun x ↦ ?_
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem 𝓀[LT] (ringExpChar 𝓀[K])).mp hpi_LTN
    (algebraMap 𝓀[LV] 𝓀[N] x)
  refine ⟨n, a, (algebraMap 𝓀[LV] 𝓀[N]).injective ?_⟩
  rw [map_pow, ← IsScalarTower.algebraMap_apply 𝓀[LT] 𝓀[LV] 𝓀[N], ha]

/-- **Kuhlmann, Lemma 7.32(b)** (finite case, `p`-group quotient): for a finite extension `L / K`
of a henselian valued field, `vL / v(L ∩ K^r)` is a `p`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
        valueGroupSubgroup (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) L) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfinN : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have hnormN : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let V : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteRamificationField K
  let LT : IntermediateField K (AlgebraicClosure K) := L ⊔ T
  let LV : IntermediateField K (AlgebraicClosure K) := L ⊔ V
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  have hTV : T ≤ V :=
    inf_le_inf_left N (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  have hT₀T : T₀ ≤ T := inf_le_inf_right _ hLN
  have hV₀V : V₀ ≤ V := inf_le_inf_right _ hLN
  have hLTLV : LT ≤ LV := sup_le_sup_left hTV L
  have hLVN : LV ≤ N := sup_le hLN inf_le_left
  have hV₀_eq : L ⊓ V = V₀ := by
    change L ⊓ (N ⊓ ValuativeRel.absoluteRamificationField K) =
      L ⊓ ValuativeRel.absoluteRamificationField K
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hT₀_eq : L ⊓ T = T₀ := by
    change L ⊓ (N ⊓ ValuativeRel.absoluteInertiaField K) = L ⊓ ValuativeRel.absoluteInertiaField K
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hgalT : IsGalois K T := ValuativeRel.isGalois_inf_of_normal_of_isGalois
  have hgalV : IsGalois K V := ValuativeRel.isGalois_inf_of_normal_of_isGalois
  have hfinT : FiniteDimensional K T := by
    let : Algebra T N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T ≤ N)).toRingHom
    have : IsScalarTower K T N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K T N
  have hfinV : FiniteDimensional K V := by
    let : Algebra V N :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V ≤ N)).toRingHom
    have : IsScalarTower K V N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K V N
  have hfinLV : FiniteDimensional K LV := by
    let : Algebra LV N := RingHom.toAlgebra (IntermediateField.inclusion hLVN).toRingHom
    have : IsScalarTower K LV N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K LV N
  have hfin_LT_L :
      FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) := by
    have hLTN : LT ≤ N := hLTLV.trans hLVN
    let : Algebra LT N := RingHom.toAlgebra (IntermediateField.inclusion hLTN).toRingHom
    have : IsScalarTower K LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional K LT := Module.Finite.left K LT N
    let e : LT ≃ₐ[K] IntermediateField.extendScalars (le_sup_left : L ≤ LT) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  have hfin_LV_L :
      FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) := by
    let e : LV ≃ₐ[K] IntermediateField.extendScalars (le_sup_left : L ≤ LV) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) :=
      e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  have hnorm_LV_L : Normal L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) :=
    (ValuativeRel.isGalois_sup_over_left L V).to_normal
  -- Galois diamonds: [LV : L] = [V : V₀] and [LT : L] = [T : T₀]
  have hdiam_V :
      Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LV)) =
        Module.finrank V₀ (IntermediateField.extendScalars hV₀V) := by
    have hd := ValuativeRel.finrank_sup_eq_finrank_inf_of_isGalois L V
    refine hd.trans ?_
    let eBase : (L ⊓ V : IntermediateField K (AlgebraicClosure K)) ≃+* V₀ :=
      { toFun := fun x ↦ ⟨x.1, hV₀_eq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hV₀_eq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eTop : IntermediateField.extendScalars (inf_le_right : L ⊓ V ≤ V) ≃+*
        IntermediateField.extendScalars hV₀V :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBase eTop rfl
  have hdiam_T :
      Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) =
        Module.finrank T₀ (IntermediateField.extendScalars hT₀T) := by
    have hd := ValuativeRel.finrank_sup_eq_finrank_inf_of_isGalois L T
    refine hd.trans ?_
    let eBase : (L ⊓ T : IntermediateField K (AlgebraicClosure K)) ≃+* T₀ :=
      { toFun := fun x ↦ ⟨x.1, hT₀_eq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hT₀_eq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eTop : IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T) ≃+*
        IntermediateField.extendScalars hT₀T :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Algebra.finrank_eq_of_equiv_equiv eBase eTop rfl
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  let : Algebra L LT :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LT)).toRingHom
  let : Algebra L LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LV)).toRingHom
  let : Algebra V LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : V ≤ LV)).toRingHom
  have hT₀T_ext : ValuativeExtension T₀ T :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVLV_ext : ValuativeExtension V LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  -- Equations (7.20) and (7.21)
  have h720 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_tower_le_ramification
    (T₀ := T₀) (V₀ := V₀) (T := T) (V := V) hT₀V₀ hT₀T hV₀V hTV inf_le_right
    (residueField_inf_absoluteRamificationField_surjective L)
    (residueField_inf_absoluteRamificationField_surjective N)
  have h721 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification
    (L := L) (LT := LT) (LV := LV) le_sup_left hLTLV (sup_le_sup_left inf_le_right L)
    (isPurelyInseparable_residueField_between_inertia_normal le_sup_right hLTLV hLVN)
  have hf_LT : Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ LT)) =
      inertiaDeg L LT :=
    finrank_eq_inertiaDeg_of_le_sup_inertia le_sup_left (sup_le_sup_left inf_le_right L)
  have hf_T : Module.finrank T₀ (IntermediateField.extendScalars hT₀T) = inertiaDeg T₀ T :=
    finrank_eq_inertiaDeg_of_le_absoluteInertia hT₀T inf_le_right
  have heq_e : ramificationIdx V₀ V = ramificationIdx L LV := by
    have : IsScalarTower K T₀ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional T₀ T := Module.Finite.of_restrictScalars_finite K T₀ T
    have hf_pos : 0 < inertiaDeg T₀ T := inertiaDeg_pos (K := T₀) (L := T)
    have hf_eq : inertiaDeg L LT = inertiaDeg T₀ T := by rw [← hf_LT, hdiam_T, hf_T]
    have hprod : ramificationIdx V₀ V * inertiaDeg T₀ T =
        ramificationIdx L LV * inertiaDeg T₀ T := by
      rw [← h720, ← hdiam_V, h721, hf_eq]
    exact Nat.eq_of_mul_eq_mul_right hf_pos hprod
  have he_V₀L : ramificationIdx V₀ L = ramificationIdx V LV :=
    ramificationIdx_eq_of_diamond (V₀ := V₀) (L := L) (V := V) (LV := LV)
      inf_le_left hV₀V le_sup_left le_sup_right heq_e
  have hp_VLV := isPGroup_valueGroupQuotient_of_inf_absoluteRamificationField_le
    (N := N) (M := LV) le_sup_right hLVN
  have : IsScalarTower K V LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional V LV := Module.Finite.of_restrictScalars_finite K V LV
  have : Finite ((ValuativeRel.ValueGroupWithZero LV)ˣ ⧸ valueGroupSubgroup V LV) :=
    Nat.finite_of_card_ne_zero (ramificationIdx_ne_zero (K := V) (L := LV))
  obtain ⟨k, hk⟩ := exists_natCard_eq_pow_of_isPGroup (R := 𝓀[K]) (ringExpChar 𝓀[K]) hp_VLV
  have hk' : Nat.card ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V₀ L) =
      (ringExpChar 𝓀[K]) ^ k := by
    change ramificationIdx V₀ L = (ringExpChar 𝓀[K]) ^ k
    rw [he_V₀L]
    exact hk
  exact isPGroup_of_natCard_eq_pow (R := 𝓀[K]) (ringExpChar 𝓀[K]) hk'

end RamificationIntersection

end ValuativeExtension
