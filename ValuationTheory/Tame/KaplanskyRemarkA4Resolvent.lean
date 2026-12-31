/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkA4Degree

/-!
# The splitting field of `X⁴ + t X + t` has degree `12`

The cubic resolvent generates a degree-`3` Galois extension, and a
transposition of roots cannot fix the resolvent field. Hence the splitting
field has degree `12`. (Kuhlmann, §13.11)

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

instance : IsSplittingField F4t F4t⟮a4ResolventRoot⟯ a4CubicResolvent := by
  refine ⟨?_, ?_⟩
  · -- splits
    let βF : F4t⟮a4ResolventRoot⟯ :=
      ⟨a4ResolventRoot, IntermediateField.mem_adjoin_simple_self _ _⟩
    let ωβ : F4t⟮a4ResolventRoot⟯ :=
      ⟨a4Omega * a4ResolventRoot,
        mul_mem a4Omega_mem_adjoin
          (IntermediateField.mem_adjoin_simple_self _ _)⟩
    let ω2β : F4t⟮a4ResolventRoot⟯ :=
      ⟨a4Omega ^ 2 * a4ResolventRoot,
        mul_mem (pow_mem a4Omega_mem_adjoin 2)
          (IntermediateField.mem_adjoin_simple_self _ _)⟩
    have hprod :
        a4CubicResolvent.map (algebraMap F4t F4t⟮a4ResolventRoot⟯) =
          (X - C βF) * (X - C ωβ) * (X - C ω2β) := by
      apply Polynomial.map_injective
        (algebraMap F4t⟮a4ResolventRoot⟯ a4SplittingField)
        Subtype.val_injective
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        a4Cubic_map_eq_prod]
      simp [βF, ωβ, ω2β, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    rw [hprod]
    exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  · -- `β` is a root and generates `𝔽₄(t)(β)`.
    let βF : F4t⟮a4ResolventRoot⟯ :=
      ⟨a4ResolventRoot, IntermediateField.mem_adjoin_simple_self _ _⟩
    have hβmem : βF ∈ a4CubicResolvent.rootSet F4t⟮a4ResolventRoot⟯ := by
      refine mem_rootSet.mpr ⟨a4CubicResolvent_separable.ne_zero, ?_⟩
      have hcoe :
          ((aeval βF a4CubicResolvent : F4t⟮a4ResolventRoot⟯) :
            a4SplittingField) =
            aeval a4ResolventRoot a4CubicResolvent :=
        (IntermediateField.aeval_coe
          (S := F4t⟮a4ResolventRoot⟯) βF a4CubicResolvent).symm
      have : ((aeval βF a4CubicResolvent : F4t⟮a4ResolventRoot⟯) :
          a4SplittingField) = 0 := by
        rw [hcoe, a4ResolventRoot_aeval]
      exact Subtype.ext this
    have htop : Algebra.adjoin F4t ({βF} : Set F4t⟮a4ResolventRoot⟯) = ⊤ := by
      have hβalg : IsAlgebraic F4t βF :=
        Algebra.IsAlgebraic.isAlgebraic (R := F4t) βF
      refine (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hβalg).mp ?_
      apply IntermediateField.lift_injective (F4t⟮a4ResolventRoot⟯)
      rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rw [eq_top_iff, ← htop]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hβmem)

instance : IsGalois F4t F4t⟮a4ResolventRoot⟯ :=
  IsGalois.of_separable_splitting_field a4CubicResolvent_separable

lemma finrank_adjoin_a4ResolventRoot :
    Module.finrank F4t F4t⟮a4ResolventRoot⟯ = 3 := by
  have hβ : IsIntegral F4t a4ResolventRoot := .of_finite F4t a4ResolventRoot
  rw [IntermediateField.adjoin.finrank hβ, a4ResolventRoot_minpoly,
    a4CubicResolvent_natDegree]

def a4ResolventRoot03 : a4SplittingField :=
  a4Root 0 * a4Root 3 + a4Root 1 * a4Root 2

lemma a4ResolventRoot02_ne_03 : a4ResolventRoot02 ≠ a4ResolventRoot03 := by
  intro h
  have hsum : a4ResolventRoot02 + a4ResolventRoot03 =
      (a4Root 0 + a4Root 1) * (a4Root 2 + a4Root 3) := by
    unfold a4ResolventRoot02 a4ResolventRoot03
    ring
  have hu : a4Root 0 + a4Root 1 =
      algebraMap F4t a4SplittingField f4t / a4ResolventRoot := a4_sum_pair_eq
  have hsum01 : a4Root 2 + a4Root 3 = a4Root 0 + a4Root 1 :=
    (CharTwo.add_eq_zero.mp (by linear_combination a4_sum_roots)).symm
  have : a4ResolventRoot02 + a4ResolventRoot03 = 0 := by
    rw [h, CharTwo.add_self_eq_zero]
  rw [hsum, hsum01, hu] at this
  have hu0 : algebraMap F4t a4SplittingField f4t / a4ResolventRoot ≠ 0 :=
    div_ne_zero
      ((map_ne_zero_iff _ (algebraMap F4t a4SplittingField).injective).mpr
        f4t_ne_zero)
      a4ResolventRoot_ne_zero
  exact mul_ne_zero hu0 hu0 (by simpa [pow_two] using this)

lemma a4ResolventRoot02_mem :
    a4ResolventRoot02 ∈ F4t⟮a4ResolventRoot⟯ :=
  a4ResolventRoot02_mem_adjoin


lemma a4Root_mem_rootSet (i : Fin 4) :
    a4Root i ∈ a4Poly.rootSet a4SplittingField :=
  mem_rootSet.mpr ⟨a4Poly_monic.ne_zero, a4Root_aeval i⟩

/-- The natural action of a splitting-field automorphism on the four roots. -/
noncomputable def a4GalRootPerm
    (σ : a4SplittingField ≃ₐ[F4t] a4SplittingField) :
    Equiv.Perm (a4Poly.rootSet a4SplittingField) where
  toFun x := ⟨σ x, (rootSet_mapsTo σ.toAlgHom) x.property⟩
  invFun x := ⟨σ.symm x, (rootSet_mapsTo σ.symm.toAlgHom) x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)

lemma a4GalRootPerm_injective : Function.Injective a4GalRootPerm := by
  intro σ τ h
  apply AlgEquiv.ext
  have hroots : ∀ x ∈ a4Poly.rootSet a4SplittingField, σ x = τ x := by
    intro x hx
    have := congrArg (fun e : Equiv.Perm (a4Poly.rootSet a4SplittingField) ↦
      ((e ⟨x, hx⟩ : a4Poly.rootSet a4SplittingField) : a4SplittingField)) h
    exact this
  have hadj : Algebra.adjoin F4t (a4Poly.rootSet a4SplittingField) = ⊤ :=
    SplittingField.adjoin_rootSet a4Poly
  have hhom : (σ : a4SplittingField →ₐ[F4t] a4SplittingField) = τ :=
    AlgHom.ext_of_adjoin_eq_top hadj hroots
  intro x
  exact congrArg (fun φ : a4SplittingField →ₐ[F4t] a4SplittingField ↦ φ x) hhom

lemma finrank_a4SplittingField_ne_twenty_four :
    Module.finrank F4t a4SplittingField ≠ 24 := by
  classical
  intro h24
  have hcardG :
      Nat.card (a4SplittingField ≃ₐ[F4t] a4SplittingField) = 24 := by
    rw [a4Gal_card_eq_finrank, h24]
  have hcardP :
      Nat.card (Equiv.Perm (a4Poly.rootSet a4SplittingField)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, card_rootSet_a4]
    decide
  have hbij : Function.Bijective a4GalRootPerm :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨a4GalRootPerm_injective, by rw [hcardG, hcardP]⟩
  let r0 : a4Poly.rootSet a4SplittingField := ⟨a4Root 0, a4Root_mem_rootSet 0⟩
  let r1 : a4Poly.rootSet a4SplittingField := ⟨a4Root 1, a4Root_mem_rootSet 1⟩
  let r2 : a4Poly.rootSet a4SplittingField := ⟨a4Root 2, a4Root_mem_rootSet 2⟩
  let r3 : a4Poly.rootSet a4SplittingField := ⟨a4Root 3, a4Root_mem_rootSet 3⟩
  obtain ⟨σ, hσ⟩ := hbij.2 (Equiv.swap r0 r1)
  have himg (x : a4Poly.rootSet a4SplittingField) :
      σ (x : a4SplittingField) =
        ((a4GalRootPerm σ x : a4Poly.rootSet a4SplittingField) :
          a4SplittingField) :=
    rfl
  have hσr0' : σ (a4Root 0) = a4Root 1 := by
    rw [himg r0, hσ, Equiv.swap_apply_left]
  have hσr1' : σ (a4Root 1) = a4Root 0 := by
    rw [himg r1, hσ, Equiv.swap_apply_right]
  have hfix2 : σ (a4Root 2) = a4Root 2 := by
    have hr : r2 ≠ r0 ∧ r2 ≠ r1 := by
      constructor
      · intro h; exact a4Root_injective.ne (by decide) (congrArg Subtype.val h)
      · intro h; exact a4Root_injective.ne (by decide) (congrArg Subtype.val h)
    rw [himg r2, hσ, Equiv.swap_apply_of_ne_of_ne hr.1 hr.2]
  have hfix3 : σ (a4Root 3) = a4Root 3 := by
    have hr : r3 ≠ r0 ∧ r3 ≠ r1 := by
      constructor
      · intro h; exact a4Root_injective.ne (by decide) (congrArg Subtype.val h)
      · intro h; exact a4Root_injective.ne (by decide) (congrArg Subtype.val h)
    rw [himg r3, hσ, Equiv.swap_apply_of_ne_of_ne hr.1 hr.2]
  have hσ02 : σ a4ResolventRoot02 = a4ResolventRoot03 := by
    unfold a4ResolventRoot02 a4ResolventRoot03
    simp [map_add, map_mul, hσr0', hσr1', hfix2, hfix3]
    ring
  have hσsq : σ ^ 2 = 1 := by
    apply a4GalRootPerm_injective
    rw [show a4GalRootPerm (σ ^ 2) = a4GalRootPerm σ * a4GalRootPerm σ by
      ext x; rfl]
    rw [hσ, Equiv.swap_mul_self]
    ext x; rfl
  let Fβ := F4t⟮a4ResolventRoot⟯
  have hβ02 : a4ResolventRoot02 ∈ Fβ := a4ResolventRoot02_mem
  let τ : Fβ ≃ₐ[F4t] Fβ := AlgEquiv.restrictNormalHom Fβ σ
  have hτ_apply :
      ((τ ⟨a4ResolventRoot02, hβ02⟩ : Fβ) : a4SplittingField) =
        σ a4ResolventRoot02 :=
    AlgEquiv.restrictNormalHom_apply Fβ σ _
  have hcardτ : Nat.card (Fβ ≃ₐ[F4t] Fβ) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_adjoin_a4ResolventRoot]
  have hτ3 : τ ^ 3 = 1 := by
    have h := pow_card_eq_one (G := Fβ ≃ₐ[F4t] Fβ) (x := τ)
    rwa [← Nat.card_eq_fintype_card, hcardτ] at h
  have hτ2 : τ ^ 2 = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have hx : ((τ ^ 2) x : a4SplittingField) =
        σ (σ (x : a4SplittingField)) := by
      rw [pow_two]
      change ((AlgEquiv.restrictNormalHom Fβ σ)
          ((AlgEquiv.restrictNormalHom Fβ σ) x) : a4SplittingField) = _
      erw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    have hσ2 : σ (σ (x : a4SplittingField)) = (x : a4SplittingField) := by
      have h := congrArg (fun φ : a4SplittingField ≃ₐ[F4t] a4SplittingField ↦
        φ (x : a4SplittingField)) hσsq
      change (σ * σ) (x : a4SplittingField) =
        (1 : a4SplittingField ≃ₐ[F4t] a4SplittingField)
          (x : a4SplittingField) at h
      exact h
    rw [hx, hσ2]
    rfl
  have hτ1 : τ = 1 := by
    have hord2 : orderOf τ ∣ 2 := orderOf_dvd_of_pow_eq_one hτ2
    have hord3 : orderOf τ ∣ 3 := orderOf_dvd_of_pow_eq_one hτ3
    have hord1 : orderOf τ = 1 :=
      Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 3) hord2 hord3
    exact orderOf_eq_one_iff.mp hord1
  have hfix : σ a4ResolventRoot02 = a4ResolventRoot02 := by
    have : τ ⟨a4ResolventRoot02, hβ02⟩ = ⟨a4ResolventRoot02, hβ02⟩ := by
      rw [hτ1]
      rfl
    exact hτ_apply.symm.trans (congrArg Subtype.val this)
  exact a4ResolventRoot02_ne_03 (hfix.symm.trans hσ02)

lemma finrank_a4SplittingField :
    Module.finrank F4t a4SplittingField = 12 := by
  have h12 : 12 ∣ Module.finrank F4t a4SplittingField :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
      four_dvd_finrank_a4SplittingField three_dvd_finrank_a4SplittingField
  have h24 := a4_finrank_dvd_twenty_four
  obtain ⟨k, hk⟩ := h12
  have hkdiv : k ∣ 2 := by
    have : 12 * k ∣ 24 := by rwa [← hk]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 12)).mp
      (by simpa using this)
  have hkpos : k ≠ 0 := by
    intro hk0
    have : Module.finrank F4t a4SplittingField = 0 := by simp [hk, hk0]
    exact Module.finrank_pos.ne' this
  have hkle : k ≤ 2 := Nat.le_of_dvd (by decide) hkdiv
  interval_cases k
  · exact absurd hkpos (by decide)
  · omega
  · have : Module.finrank F4t a4SplittingField = 24 := by omega
    exact absurd this finrank_a4SplittingField_ne_twenty_four



end

end
