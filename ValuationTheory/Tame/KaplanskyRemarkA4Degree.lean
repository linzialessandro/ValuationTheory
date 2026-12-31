/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkA4

/-!
# Degree of the splitting field of `X⁴ + t X + t`

The cubic resolvent is irreducible and the Galois group embeds into `S₄`,
so the splitting field has degree `12`. This is the even-degree extension
used for the Kaplansky remark in Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

lemma sq_injective_char_two {K : Type*} [Field K] [CharP K 2] :
    Function.Injective (fun x : K ↦ x ^ 2) := by
  intro x y hxy
  have hxy' : x ^ 2 = y ^ 2 := hxy
  have h : (x + y) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hxy', CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h)

lemma a4_sum_pair_eq :
    a4Root 0 + a4Root 1 =
      algebraMap F4t a4SplittingField f4t / a4ResolventRoot := by
  have hθ : a4ResolventRoot = (a4Root 0 + a4Root 1) ^ 2 := by
    have hsum : a4Root 0 + a4Root 1 = a4Root 2 + a4Root 3 :=
      CharTwo.add_eq_zero.mp (by linear_combination a4_sum_roots)
    have hpairs :
        a4Root 0 * a4Root 1 + a4Root 2 * a4Root 3 +
          (a4Root 0 + a4Root 1) * (a4Root 2 + a4Root 3) =
          a4Root 0 * a4Root 1 + a4Root 0 * a4Root 2 + a4Root 0 * a4Root 3 +
            a4Root 1 * a4Root 2 + a4Root 1 * a4Root 3 +
            a4Root 2 * a4Root 3 := by
      ring
    have hzero : a4Root 0 * a4Root 1 + a4Root 2 * a4Root 3 +
        (a4Root 0 + a4Root 1) ^ 2 = 0 := by
      rw [pow_two,
        show (a4Root 0 + a4Root 1) * (a4Root 0 + a4Root 1) =
          (a4Root 0 + a4Root 1) * (a4Root 2 + a4Root 3) by rw [hsum],
        hpairs, a4_esymm_two]
    change a4Root 0 * a4Root 1 + a4Root 2 * a4Root 3 =
      (a4Root 0 + a4Root 1) ^ 2
    exact CharTwo.add_eq_zero.mp hzero
  have hsq :
      (algebraMap F4t a4SplittingField f4t / a4ResolventRoot) ^ 2 =
        a4ResolventRoot := by
    rw [div_pow, ← a4ResolventRoot_cube]
    field_simp [a4ResolventRoot_ne_zero]
  exact sq_injective_char_two (hθ.symm.trans hsq.symm)

lemma a4_sum_roots_swap :
    a4Root 0 + a4Root 2 + a4Root 1 + a4Root 3 = 0 := by
  convert a4_sum_roots using 1
  ring

lemma a4_esymm_two_swap :
    a4Root 0 * a4Root 2 + a4Root 0 * a4Root 1 + a4Root 0 * a4Root 3 +
      a4Root 2 * a4Root 1 + a4Root 2 * a4Root 3 + a4Root 1 * a4Root 3 = 0 := by
  convert a4_esymm_two using 1
  ring

lemma a4_esymm_three_swap :
    a4Root 0 * a4Root 2 * a4Root 1 + a4Root 0 * a4Root 2 * a4Root 3 +
      a4Root 0 * a4Root 1 * a4Root 3 + a4Root 2 * a4Root 1 * a4Root 3 =
      algebraMap F4t a4SplittingField f4t := by
  convert a4_esymm_three using 1
  ring

def a4ResolventRoot02 : a4SplittingField :=
  a4Root 0 * a4Root 2 + a4Root 1 * a4Root 3

lemma a4ResolventRoot02_aeval :
    aeval a4ResolventRoot02 a4CubicResolvent = 0 := by
  have h := resolvent_identity_char_two (a4Root 0) (a4Root 2) (a4Root 1)
    (a4Root 3) (algebraMap F4t a4SplittingField f4t) a4_sum_roots_swap
    a4_esymm_two_swap a4_esymm_three_swap
  simpa [a4CubicResolvent, a4ResolventRoot02, map_pow] using h

def a4Omega : a4SplittingField :=
  algebraMap F4t a4SplittingField (algebraMap F4 F4t f4Omega)

lemma a4Omega_rel : a4Omega ^ 2 + a4Omega + 1 = 0 := by
  have h := congrArg (algebraMap F4t a4SplittingField)
    (congrArg (algebraMap F4 F4t) f4Omega_rel)
  simpa [a4Omega, map_add, map_pow, map_one, map_zero] using h

lemma a4Omega_sq : a4Omega ^ 2 = a4Omega + 1 :=
  CharTwo.add_eq_zero.mp (by linear_combination a4Omega_rel)

lemma a4Omega_cube : a4Omega ^ 3 = 1 := by
  calc
    a4Omega ^ 3 = a4Omega * a4Omega ^ 2 := by ring
    _ = a4Omega * (a4Omega + 1) := by rw [a4Omega_sq]
    _ = a4Omega ^ 2 + a4Omega := by ring
    _ = 1 := CharTwo.add_eq_zero.mp (by linear_combination a4Omega_rel)

lemma a4Omega_ne_one : a4Omega ≠ 1 := by
  intro h
  have hrel := a4Omega_rel
  rw [h] at hrel
  simp only [one_pow, add_assoc] at hrel
  have h2 : (2 : a4SplittingField) = 0 := CharP.cast_eq_zero _ 2
  have h3 : (1 + 1 + 1 : a4SplittingField) = 1 := by
    calc
      (1 + 1 + 1 : a4SplittingField) = 2 + 1 := by ring
      _ = 1 := by rw [h2, zero_add]
  have hrel' : (1 + 1 + 1 : a4SplittingField) = 0 := by
    convert hrel using 1
    ring
  exact one_ne_zero (h3.symm.trans hrel')

lemma a4ResolventRoot02_cube :
    a4ResolventRoot02 ^ 3 = (algebraMap F4t a4SplittingField f4t) ^ 2 := by
  have h := a4ResolventRoot02_aeval
  simp only [a4CubicResolvent, map_add, map_pow, aeval_X, aeval_C] at h
  exact CharTwo.add_eq_zero.mp h

lemma cubic_root_eq_omega_multiples {x : a4SplittingField}
    (hx : x ^ 3 = (algebraMap F4t a4SplittingField f4t) ^ 2) :
    x = a4ResolventRoot ∨ x = a4Omega * a4ResolventRoot ∨
      x = a4Omega ^ 2 * a4ResolventRoot := by
  have hratio : (x / a4ResolventRoot) ^ 3 = 1 := by
    rw [div_pow, hx, a4ResolventRoot_cube, div_self]
    exact pow_ne_zero 2
      ((map_ne_zero_iff _ (algebraMap F4t a4SplittingField).injective).mpr
        f4t_ne_zero)
  set ζ := x / a4ResolventRoot
  have hfact : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
    have : ζ ^ 3 - 1 = 0 := by rw [hratio, sub_self]
    convert this using 1
    ring
  rcases mul_eq_zero.mp hfact with h1 | h2
  · left
    have hζ : ζ = 1 := sub_eq_zero.mp h1
    exact (div_eq_one_iff_eq a4ResolventRoot_ne_zero).mp hζ
  · have hdiff : (ζ + a4Omega) * (ζ + a4Omega ^ 2) = 0 := by
      have hsum : a4Omega + a4Omega ^ 2 = 1 := by
        rw [a4Omega_sq]
        calc
          a4Omega + (a4Omega + 1) = a4Omega + a4Omega + 1 := by ring
          _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
      have hprod : a4Omega * a4Omega ^ 2 = 1 := by
        rw [← pow_succ', a4Omega_cube]
      calc
        (ζ + a4Omega) * (ζ + a4Omega ^ 2)
            = ζ ^ 2 + (a4Omega + a4Omega ^ 2) * ζ + a4Omega * a4Omega ^ 2 := by
              ring
        _ = ζ ^ 2 + ζ + 1 := by rw [hsum, hprod, one_mul]
        _ = 0 := h2
    rcases mul_eq_zero.mp hdiff with h | h
    · right; left
      have hζ : ζ = a4Omega := CharTwo.add_eq_zero.mp h
      exact (div_eq_iff a4ResolventRoot_ne_zero).mp hζ
    · right; right
      have hζ : ζ = a4Omega ^ 2 := CharTwo.add_eq_zero.mp h
      exact (div_eq_iff a4ResolventRoot_ne_zero).mp hζ

lemma a4ResolventRoot02_mem_adjoin :
    a4ResolventRoot02 ∈ F4t⟮a4ResolventRoot⟯ := by
  have hω : a4Omega ∈ F4t⟮a4ResolventRoot⟯ :=
    IntermediateField.algebraMap_mem _ _
  rcases cubic_root_eq_omega_multiples a4ResolventRoot02_cube with h | h | h
  · rw [h]
    exact IntermediateField.mem_adjoin_simple_self _ _
  · rw [h]
    exact mul_mem hω (IntermediateField.mem_adjoin_simple_self _ _)
  · rw [h]
    exact mul_mem (pow_mem hω 2) (IntermediateField.mem_adjoin_simple_self _ _)

instance : Fact ((a4Poly.map (algebraMap F4t a4SplittingField)).Splits) :=
  ⟨a4Poly_splits_splittingField⟩

instance : IsGalois F4t a4SplittingField :=
  IsGalois.of_separable_splitting_field a4Poly_separable

lemma a4Gal_card_eq_finrank :
    Nat.card (a4SplittingField ≃ₐ[F4t] a4SplittingField) =
      Module.finrank F4t a4SplittingField :=
  IsGalois.card_aut_eq_finrank F4t a4SplittingField

lemma a4_finrank_dvd_twenty_four :
    Module.finrank F4t a4SplittingField ∣ 24 := by
  have hinj := Gal.galActionHom_injective a4Poly a4SplittingField
  have hcard :
      Nat.card (a4SplittingField ≃ₐ[F4t] a4SplittingField) ∣
        Nat.card (Equiv.Perm (a4Poly.rootSet a4SplittingField)) :=
    Subgroup.card_dvd_of_injective
      (Gal.galActionHom a4Poly a4SplittingField) hinj
  have hperm :
      Nat.card (Equiv.Perm (a4Poly.rootSet a4SplittingField)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, card_rootSet_a4]
    decide
  rwa [a4Gal_card_eq_finrank, hperm] at hcard

lemma a4Omega_mem_adjoin :
    a4Omega ∈ F4t⟮a4ResolventRoot⟯ :=
  IntermediateField.algebraMap_mem _ _

lemma a4_cubic_roots_mem_adjoin :
    a4ResolventRoot ∈ F4t⟮a4ResolventRoot⟯ ∧
      a4Omega * a4ResolventRoot ∈ F4t⟮a4ResolventRoot⟯ ∧
      a4Omega ^ 2 * a4ResolventRoot ∈ F4t⟮a4ResolventRoot⟯ :=
  ⟨IntermediateField.mem_adjoin_simple_self _ _,
    mul_mem a4Omega_mem_adjoin (IntermediateField.mem_adjoin_simple_self _ _),
    mul_mem (pow_mem a4Omega_mem_adjoin 2)
      (IntermediateField.mem_adjoin_simple_self _ _)⟩

lemma a4Omega_sq_ne_one : a4Omega ^ 2 ≠ 1 := by
  intro h
  have hrel := a4Omega_rel
  rw [h] at hrel
  have hsum : (1 + 1 + a4Omega : a4SplittingField) = 0 := by
    convert hrel using 1
    ring
  have : a4Omega = 0 := by
    have h2 : (1 + 1 : a4SplittingField) = 0 := CharTwo.add_self_eq_zero 1
    have : a4Omega = 1 + 1 + a4Omega := by rw [h2, zero_add]
    rw [this, hsum]
  have hΩ0 : a4Omega = 0 := this
  have := a4Omega_cube
  simp [hΩ0] at this

lemma a4_resolvent_roots_distinct :
    a4ResolventRoot ≠ a4Omega * a4ResolventRoot ∧
      a4ResolventRoot ≠ a4Omega ^ 2 * a4ResolventRoot ∧
      a4Omega * a4ResolventRoot ≠ a4Omega ^ 2 * a4ResolventRoot := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : a4Omega = 1 := by
      have := congrArg (fun z ↦ z / a4ResolventRoot) h
      field_simp [a4ResolventRoot_ne_zero] at this
      exact this.symm
    exact a4Omega_ne_one this
  · intro h
    have : a4Omega ^ 2 = 1 := by
      have := congrArg (fun z ↦ z / a4ResolventRoot) h
      field_simp [a4ResolventRoot_ne_zero] at this
      exact this.symm
    exact a4Omega_sq_ne_one this
  · intro h
    have hω : a4Omega = a4Omega ^ 2 := by
      have := congrArg (fun z ↦ z / a4ResolventRoot) h
      field_simp [a4ResolventRoot_ne_zero] at this
      exact this
    have : a4Omega * (1 + a4Omega) = 0 := by
      rw [mul_add, mul_one, ← pow_two, ← hω, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp this with h0 | h1
    · have := a4Omega_cube
      simp [h0] at this
    · have : a4Omega = 1 :=
        CharTwo.add_eq_zero.mp (by simpa [add_comm] using h1)
      exact a4Omega_ne_one this

lemma X_sub_C_not_dvd_X_sub_C {R : Type*} [Field R] {a b : R} (h : a ≠ b) :
    ¬ X - C a ∣ X - C b := by
  intro hdvd
  have hroot : (X - C b).eval a = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp)
  exact h (sub_eq_zero.mp (by simpa using hroot))

lemma a4Cubic_map_eq_prod :
    a4CubicResolvent.map (algebraMap F4t a4SplittingField) =
      (X - C a4ResolventRoot) * (X - C (a4Omega * a4ResolventRoot)) *
        (X - C (a4Omega ^ 2 * a4ResolventRoot)) := by
  have hmonL :
      (a4CubicResolvent.map (algebraMap F4t a4SplittingField)).Monic :=
    (show a4CubicResolvent.Monic by unfold a4CubicResolvent; monicity!).map _
  have hmonR :
      ((X - C a4ResolventRoot) * (X - C (a4Omega * a4ResolventRoot)) *
        (X - C (a4Omega ^ 2 * a4ResolventRoot)) :
          a4SplittingField[X]).Monic := by
    monicity!
  have hroot (z : a4SplittingField)
      (hz : z ^ 3 = (algebraMap F4t a4SplittingField f4t) ^ 2) :
      (a4CubicResolvent.map (algebraMap F4t a4SplittingField)).eval z = 0 := by
    simp [a4CubicResolvent, hz, CharTwo.add_self_eq_zero]
  have hdvd1 : X - C a4ResolventRoot ∣
      a4CubicResolvent.map (algebraMap F4t a4SplittingField) :=
    dvd_iff_isRoot.mpr (hroot _ a4ResolventRoot_cube)
  have hdvd2 : X - C (a4Omega * a4ResolventRoot) ∣
      a4CubicResolvent.map (algebraMap F4t a4SplittingField) := by
    refine dvd_iff_isRoot.mpr (hroot _ ?_)
    rw [mul_pow, a4Omega_cube, one_mul, a4ResolventRoot_cube]
  have hdvd3 : X - C (a4Omega ^ 2 * a4ResolventRoot) ∣
      a4CubicResolvent.map (algebraMap F4t a4SplittingField) := by
    refine dvd_iff_isRoot.mpr (hroot _ ?_)
    rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul,
      a4Omega_cube, one_pow, one_mul, a4ResolventRoot_cube]
  have hcop12 : IsCoprime (X - C a4ResolventRoot)
      (X - C (a4Omega * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.1)
  have hcop13 : IsCoprime (X - C a4ResolventRoot)
      (X - C (a4Omega ^ 2 * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.2.1)
  have hcop23 : IsCoprime (X - C (a4Omega * a4ResolventRoot))
      (X - C (a4Omega ^ 2 * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.2.2)
  have hdvd12 := hcop12.mul_dvd hdvd1 hdvd2
  have hcop123 : IsCoprime
      ((X - C a4ResolventRoot) * (X - C (a4Omega * a4ResolventRoot)))
      (X - C (a4Omega ^ 2 * a4ResolventRoot)) :=
    hcop13.mul_left hcop23
  have hdvd := hcop123.mul_dvd hdvd12 hdvd3
  have hdegL :
      (a4CubicResolvent.map (algebraMap F4t a4SplittingField)).natDegree = 3 := by
    rw [natDegree_map, a4CubicResolvent_natDegree]
  have hdegR :
      ((X - C a4ResolventRoot) * (X - C (a4Omega * a4ResolventRoot)) *
        (X - C (a4Omega ^ 2 * a4ResolventRoot)) :
          a4SplittingField[X]).natDegree = 3 := by
    compute_degree!
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonR hmonL hdvd
    (by rw [hdegL, hdegR]))

lemma a4CubicResolvent_separable : a4CubicResolvent.Separable := by
  refine (separable_map (algebraMap F4t a4SplittingField)).mp ?_
  rw [a4Cubic_map_eq_prod]
  have h12 : IsCoprime (X - C a4ResolventRoot)
      (X - C (a4Omega * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.1)
  have h13 : IsCoprime (X - C a4ResolventRoot)
      (X - C (a4Omega ^ 2 * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.2.1)
  have h23 : IsCoprime (X - C (a4Omega * a4ResolventRoot))
      (X - C (a4Omega ^ 2 * a4ResolventRoot)) :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (X_sub_C_not_dvd_X_sub_C a4_resolvent_roots_distinct.2.2)
  refine Separable.mul (Separable.mul (separable_X_sub_C) (separable_X_sub_C) h12)
    (separable_X_sub_C) (h13.mul_left h23)

end

end
