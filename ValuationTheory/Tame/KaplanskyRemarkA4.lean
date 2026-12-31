/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# An `A₄` extension of `𝔽₄(t)` (Kuhlmann, §13.11)

The polynomial `X⁴ + t X + t` over `𝔽₄(t)` is Eisenstein at `t`, hence irreducible.
Its quadratic resolvent splits over `𝔽₄(t)` and its cubic resolvent is irreducible,
so the splitting field has degree `12`. This supplies the even-degree separable
extension used to refute the Kaplansky remark in Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

/-- The quadratic `X² + X + 1` over `𝔽₂`. -/
def f4Minpoly : (ZMod 2)[X] := X ^ 2 + X + 1

lemma f4Minpoly_natDegree : f4Minpoly.natDegree = 2 := by
  unfold f4Minpoly
  compute_degree!

lemma irreducible_f4Minpoly : Irreducible f4Minpoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f4Minpoly_natDegree]
    decide
  · intro x
    fin_cases x
    · intro hx
      have hx' : f4Minpoly.eval 0 = 0 := hx
      simp [f4Minpoly] at hx'
    · intro hx
      have hx' : f4Minpoly.eval 1 = 0 := hx
      have : (1 + 1 + 1 : ZMod 2) = 0 := by
        simpa [f4Minpoly] using hx'
      exact absurd this (by decide)

instance : Fact (Irreducible f4Minpoly) := ⟨irreducible_f4Minpoly⟩

/-- The field `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)`. -/
abbrev F4 : Type := AdjoinRoot f4Minpoly

instance : CharP F4 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F4).injective 2

/-- The chosen root of `X² + X + 1` in `𝔽₄`. -/
def f4Omega : F4 := AdjoinRoot.root f4Minpoly

lemma f4Omega_rel : f4Omega ^ 2 + f4Omega + 1 = 0 := by
  have h : aeval f4Omega f4Minpoly = 0 := by
    simp [f4Omega, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [f4Minpoly] using h

lemma f4Omega_sq : f4Omega ^ 2 = f4Omega + 1 := by
  have h := f4Omega_rel
  have hsum : f4Omega ^ 2 + f4Omega = 1 := by
    apply_fun (· + (1 : F4)) at h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h
  calc
    f4Omega ^ 2 = f4Omega ^ 2 + f4Omega + f4Omega := by
      rw [add_assoc, CharTwo.add_self_eq_zero f4Omega, add_zero]
    _ = 1 + f4Omega := by rw [hsum]
    _ = f4Omega + 1 := add_comm _ _

lemma f4Omega_mul_succ : f4Omega * (f4Omega + 1) = 1 := by
  rw [mul_add, mul_one, ← sq, f4Omega_sq, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- The rational function field `𝔽₄(t)`. -/
abbrev F4t : Type := RatFunc F4

instance : CharP F4t 2 := inferInstance

/-- The indeterminate `t ∈ 𝔽₄(t)`. -/
def f4t : F4t := RatFunc.X

lemma f4t_ne_zero : f4t ≠ 0 := RatFunc.X_ne_zero

/-- The `A₄` polynomial `X⁴ + t X + t`. -/
def a4Poly : F4t[X] := X ^ 4 + C f4t * X + C f4t

lemma a4Poly_monic : a4Poly.Monic := by
  unfold a4Poly
  monicity!

/-- Lift of `X⁴ + t X + t` to `𝔽₄[t][X]`. -/
def a4Lift : (Polynomial F4)[X] :=
  X ^ 4 + C (Polynomial.X : Polynomial F4) * X + C Polynomial.X

lemma a4Lift_monic : a4Lift.Monic := by
  unfold a4Lift
  monicity!

lemma a4Lift_map : a4Lift.map (algebraMap (Polynomial F4) F4t) = a4Poly := by
  simp [a4Lift, a4Poly, f4t, RatFunc.algebraMap_X]

lemma span_X_prime : (Ideal.span ({Polynomial.X} : Set (Polynomial F4))).IsPrime := by
  rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X

lemma a4Lift_eisenstein :
    a4Lift.IsEisensteinAt (Ideal.span ({Polynomial.X} : Set (Polynomial F4))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a4Lift_monic.leadingCoeff]
    intro h
    exact Polynomial.not_isUnit_X
      (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h))
  · intro n hn
    have hdeg : a4Lift.natDegree = 4 := by
      unfold a4Lift
      compute_degree!
    rw [hdeg] at hn
    interval_cases n <;> simp [a4Lift]
  · intro h
    have hX : a4Lift.coeff 0 = Polynomial.X := by simp [a4Lift]
    rw [hX, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    have hmul : Polynomial.X * (Polynomial.X * q) = Polynomial.X * 1 := by
      rw [mul_one, ← mul_assoc, ← pow_two, ← hq]
    have hxq : Polynomial.X * q = 1 :=
      mul_left_cancel₀ Polynomial.X_ne_zero hmul
    exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one _ hxq)

lemma irreducible_a4Lift : Irreducible a4Lift :=
  a4Lift_eisenstein.irreducible span_X_prime a4Lift_monic.isPrimitive (by
    have : a4Lift.natDegree = 4 := by unfold a4Lift; compute_degree!
    omega)

lemma irreducible_a4Poly : Irreducible a4Poly := by
  have h := (a4Lift_monic.irreducible_iff_irreducible_map_fraction_map
    (K := F4t)).mp irreducible_a4Lift
  rwa [a4Lift_map] at h

lemma a4Poly_natDegree : a4Poly.natDegree = 4 := by
  unfold a4Poly
  compute_degree!

lemma a4Poly_derivative : a4Poly.derivative = C f4t := by
  have h4 : (4 : F4t) = 0 := by
    have : ((4 : ℕ) : F4t) = 0 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, CharP.cast_eq_zero F4t 2,
        zero_mul]
    exact this
  simp [a4Poly, derivative_pow, h4]

lemma a4Poly_separable : a4Poly.Separable := by
  rw [separable_def, a4Poly_derivative]
  obtain ⟨u, hu⟩ := isUnit_C.mpr (Ne.isUnit f4t_ne_zero)
  refine ⟨0, ↑u⁻¹, ?_⟩
  simp [hu]

/-- Quadratic resolvent of `X⁴ + t X + t`. -/
def a4QuadResolvent : F4t[X] :=
  X ^ 2 + C (f4t ^ 2) * X + C (f4t ^ 4)

/-- Cubic resolvent of `X⁴ + t X + t`. -/
def a4CubicResolvent : F4t[X] := X ^ 3 + C (f4t ^ 2)

lemma a4CubicResolvent_natDegree : a4CubicResolvent.natDegree = 3 := by
  unfold a4CubicResolvent
  compute_degree!

lemma irreducible_a4CubicResolvent : Irreducible a4CubicResolvent := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [a4CubicResolvent_natDegree]
    decide
  · intro x hx
    have hx' : x ^ 3 + f4t ^ 2 = 0 := by
      simpa [a4CubicResolvent, IsRoot.def] using hx
    have hx3 : x ^ 3 = f4t ^ 2 := by
      have := congrArg (· + f4t ^ 2) hx'
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hx3
      exact pow_ne_zero 2 f4t_ne_zero hx3.symm
    have hpow (y : F4t) (hy : y ≠ 0) (n : ℕ) :
        RatFunc.intDegree (y ^ n) = n * RatFunc.intDegree y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy) hy, ih]
        simp [Nat.cast_succ, add_mul, add_comm]
    have hdeg : (3 : ℤ) * RatFunc.intDegree x = 2 := by
      have := congrArg RatFunc.intDegree hx3
      rw [hpow x hx0 3, hpow f4t f4t_ne_zero 2, show f4t = RatFunc.X from rfl,
        RatFunc.intDegree_X] at this
      simpa using this
    have : (3 : ℤ) ∣ 2 := ⟨RatFunc.intDegree x, hdeg.symm⟩
    exact (by decide : ¬ (3 : ℤ) ∣ 2) this

/-- Splitting field of `X⁴ + t X + t`. -/
abbrev a4SplittingField : Type := a4Poly.SplittingField

lemma a4Poly_splits_splittingField :
    (a4Poly.map (algebraMap F4t a4SplittingField)).Splits :=
  SplittingField.splits a4Poly

lemma card_rootSet_a4 :
    Fintype.card (a4Poly.rootSet a4SplittingField) = 4 := by
  classical
  rw [card_rootSet_eq_natDegree a4Poly_separable a4Poly_splits_splittingField,
    a4Poly_natDegree]

/-- An enumeration of the four roots. -/
noncomputable def a4Root (i : Fin 4) : a4SplittingField :=
  letI := Classical.decEq a4SplittingField
  ((Fintype.equivFinOfCardEq card_rootSet_a4).symm i :
    a4Poly.rootSet a4SplittingField)

lemma a4Root_injective : Function.Injective a4Root := by
  intro i j h
  exact (Fintype.equivFinOfCardEq card_rootSet_a4).symm.injective (Subtype.ext h)

lemma a4Root_aeval (i : Fin 4) : aeval (a4Root i) a4Poly = 0 := by
  let := Classical.decEq a4SplittingField
  exact (mem_rootSet.mp
    ((Fintype.equivFinOfCardEq card_rootSet_a4).symm i).property).2

lemma four_dvd_finrank_a4SplittingField :
    4 ∣ Module.finrank F4t a4SplittingField := by
  let α : a4SplittingField := a4Root 0
  have hα : IsIntegral F4t α := .of_finite F4t α
  have hmin : minpoly F4t α = a4Poly :=
    (minpoly.eq_of_irreducible_of_monic irreducible_a4Poly (a4Root_aeval 0)
      a4Poly_monic).symm
  have hdeg : Module.finrank F4t (F4t⟮α⟯) = 4 := by
    rw [IntermediateField.adjoin.finrank hα, hmin, a4Poly_natDegree]
  have hmul := Module.finrank_mul_finrank F4t (F4t⟮α⟯) a4SplittingField
  exact ⟨Module.finrank (F4t⟮α⟯) a4SplittingField, by rw [← hmul, hdeg]⟩

/-- A root of the cubic resolvent inside the splitting field. -/
def a4ResolventRoot : a4SplittingField :=
  a4Root 0 * a4Root 1 + a4Root 2 * a4Root 3

lemma a4Poly_coeff_zero : a4Poly.coeff 0 = f4t := by
  simp [a4Poly]

lemma a4Poly_coeff_one : a4Poly.coeff 1 = f4t := by
  simp [a4Poly]

lemma a4Poly_coeff_two : a4Poly.coeff 2 = 0 := by
  simp [a4Poly]

lemma a4Poly_coeff_three : a4Poly.coeff 3 = 0 := by
  simp [a4Poly]

lemma a4_mapped_splits_prod :
    a4Poly.map (algebraMap F4t a4SplittingField) =
      (Finset.univ.prod fun i : Fin 4 ↦ X - C (a4Root i)) := by
  let := Classical.decEq a4SplittingField
  have hmon : (a4Poly.map (algebraMap F4t a4SplittingField)).Monic :=
    a4Poly_monic.map _
  have hprod := a4Poly_splits_splittingField.eq_prod_roots_of_monic hmon
  have hnodup : (a4Poly.map (algebraMap F4t a4SplittingField)).roots.Nodup :=
    nodup_roots (a4Poly_separable.map)
  have hmem : ∀ i, a4Root i ∈ (a4Poly.map (algebraMap F4t a4SplittingField)).roots := by
    intro i
    rw [mem_roots (a4Poly_monic.map _).ne_zero]
    simpa [IsRoot, eval_map, aeval_def] using a4Root_aeval i
  have himage :
      (Finset.univ.image a4Root).val =
        (a4Poly.map (algebraMap F4t a4SplittingField)).roots := by
    have hle :
        (Finset.univ.image a4Root).val ≤
          (a4Poly.map (algebraMap F4t a4SplittingField)).roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro x hx
      have hx' : x ∈ Finset.univ.image a4Root := hx
      rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact hmem i
    have hcard :
        (a4Poly.map (algebraMap F4t a4SplittingField)).roots.card = 4 := by
      rw [splits_iff_card_roots.mp a4Poly_splits_splittingField, natDegree_map,
        a4Poly_natDegree]
    have himg : (Finset.univ.image a4Root).card = 4 := by
      rw [Finset.card_image_of_injective _ a4Root_injective, Finset.card_univ,
        Fintype.card_fin]
    refine Multiset.eq_of_le_of_card_le hle ?_
    have : (Finset.univ.image a4Root).val.card = 4 := himg
    rw [hcard, this]
  rw [hprod, ← himage]
  simp [Finset.prod_eq_multiset_prod]
  simp [a4Root_injective.eq_iff]

/-- Expansion of a monic quartic as a product of linear factors. -/
lemma prod_four_expand {R : Type*} [CommRing R] (a b c d : R) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d) : R[X]) =
      X ^ 4 - C (a + b + c + d) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 -
        C (a * b * c + a * b * d + a * c * d + b * c * d) * X +
        C (a * b * c * d) := by
  simp only [map_add, map_mul]
  ring

lemma prod_four_coeff_three {R : Type*} [CommRing R] (a b c d : R) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d) : R[X]).coeff 3 =
      -(a + b + c + d) := by
  rw [prod_four_expand]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C]
  simp

lemma prod_four_coeff_two {R : Type*} [CommRing R] (a b c d : R) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d) : R[X]).coeff 2 =
      a * b + a * c + a * d + b * c + b * d + c * d := by
  rw [prod_four_expand]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C]
  simp

lemma prod_four_coeff_one {R : Type*} [CommRing R] (a b c d : R) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d) : R[X]).coeff 1 =
      -(a * b * c + a * b * d + a * c * d + b * c * d) := by
  rw [prod_four_expand]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C]
  simp

lemma prod_four_coeff_zero {R : Type*} [CommRing R] (a b c d : R) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d) : R[X]).coeff 0 =
      a * b * c * d := by
  rw [prod_four_expand]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C]
  simp

lemma a4_prod_expand :
    a4Poly.map (algebraMap F4t a4SplittingField) =
      (X - C (a4Root 0)) * (X - C (a4Root 1)) * (X - C (a4Root 2)) *
        (X - C (a4Root 3)) := by
  simpa [Fin.prod_univ_four] using a4_mapped_splits_prod

lemma a4_sum_roots :
    a4Root 0 + a4Root 1 + a4Root 2 + a4Root 3 = 0 := by
  have h := congrArg (fun p : a4SplittingField[X] ↦ p.coeff 3) a4_prod_expand
  have hL : (a4Poly.map (algebraMap F4t a4SplittingField)).coeff 3 = 0 := by
    rw [coeff_map, a4Poly_coeff_three, map_zero]
  rw [hL, prod_four_coeff_three] at h
  have hneg : -(a4Root 0 + a4Root 1 + a4Root 2 + a4Root 3) = 0 := h.symm
  rwa [CharTwo.neg_eq] at hneg

lemma a4_esymm_two :
    a4Root 0 * a4Root 1 + a4Root 0 * a4Root 2 + a4Root 0 * a4Root 3 +
      a4Root 1 * a4Root 2 + a4Root 1 * a4Root 3 + a4Root 2 * a4Root 3 = 0 := by
  have h := congrArg (fun p : a4SplittingField[X] ↦ p.coeff 2) a4_prod_expand
  have hL : (a4Poly.map (algebraMap F4t a4SplittingField)).coeff 2 = 0 := by
    rw [coeff_map, a4Poly_coeff_two, map_zero]
  rw [hL, prod_four_coeff_two] at h
  exact h.symm

lemma a4_esymm_three :
    a4Root 0 * a4Root 1 * a4Root 2 + a4Root 0 * a4Root 1 * a4Root 3 +
      a4Root 0 * a4Root 2 * a4Root 3 + a4Root 1 * a4Root 2 * a4Root 3 =
      algebraMap F4t a4SplittingField f4t := by
  have h := congrArg (fun p : a4SplittingField[X] ↦ p.coeff 1) a4_prod_expand
  have hL : (a4Poly.map (algebraMap F4t a4SplittingField)).coeff 1 =
      algebraMap F4t a4SplittingField f4t := by
    rw [coeff_map, a4Poly_coeff_one]
  rw [hL, prod_four_coeff_one] at h
  have hneg :
      -(a4Root 0 * a4Root 1 * a4Root 2 + a4Root 0 * a4Root 1 * a4Root 3 +
        a4Root 0 * a4Root 2 * a4Root 3 + a4Root 1 * a4Root 2 * a4Root 3) =
        algebraMap F4t a4SplittingField f4t := h.symm
  rwa [CharTwo.neg_eq] at hneg

lemma a4_esymm_four :
    a4Root 0 * a4Root 1 * a4Root 2 * a4Root 3 =
      algebraMap F4t a4SplittingField f4t := by
  have h := congrArg (fun p : a4SplittingField[X] ↦ p.coeff 0) a4_prod_expand
  have hL : (a4Poly.map (algebraMap F4t a4SplittingField)).coeff 0 =
      algebraMap F4t a4SplittingField f4t := by
    rw [coeff_map, a4Poly_coeff_zero]
  rw [hL, prod_four_coeff_zero] at h
  exact h.symm

/-- The cubic resolvent identity in characteristic `2`, for a depressed quartic
with vanishing quadratic coefficient. -/
lemma resolvent_identity_char_two {K : Type*} [Field K] [CharP K 2]
    (a b c d t : K)
    (hs : a + b + c + d = 0)
    (hp : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (ht : a * b * c + a * b * d + a * c * d + b * c * d = t) :
    (a * b + c * d) ^ 3 + t ^ 2 = 0 := by
  have hsum : a + b = c + d :=
    CharTwo.add_eq_zero.mp (by linear_combination hs)
  have hpairs : a * b + c * d + (a + b) * (c + d) =
      a * b + a * c + a * d + b * c + b * d + c * d := by
    ring
  have hθ : a * b + c * d = (a + b) ^ 2 := by
    have : a * b + c * d + (a + b) ^ 2 = 0 := by
      rw [pow_two, show (a + b) * (a + b) = (a + b) * (c + d) by rw [hsum],
        hpairs, hp]
    exact CharTwo.add_eq_zero.mp this
  have hfact : (a * b + c * d) * (a + b) = t := by
    calc
      (a * b + c * d) * (a + b)
          = a * b * (a + b) + c * d * (a + b) := by ring
      _ = a * b * (c + d) + c * d * (a + b) := by rw [hsum]
      _ = a * b * c + a * b * d + a * c * d + b * c * d := by ring
      _ = t := ht
  have hcube : (a + b) ^ 3 = t := by
    rw [← hfact, hθ]
    ring
  rw [hθ]
  have hpow : ((a + b) ^ 2) ^ 3 = ((a + b) ^ 3) ^ 2 := by ring
  rw [hpow, hcube]
  exact CharTwo.add_self_eq_zero _

lemma a4ResolventRoot_aeval :
    aeval a4ResolventRoot a4CubicResolvent = 0 := by
  have h := resolvent_identity_char_two (a4Root 0) (a4Root 1) (a4Root 2)
    (a4Root 3) (algebraMap F4t a4SplittingField f4t) a4_sum_roots a4_esymm_two
    a4_esymm_three
  simpa [a4CubicResolvent, a4ResolventRoot, map_pow] using h

lemma a4ResolventRoot_minpoly :
    minpoly F4t a4ResolventRoot = a4CubicResolvent :=
  (minpoly.eq_of_irreducible_of_monic irreducible_a4CubicResolvent
    a4ResolventRoot_aeval (by
      unfold a4CubicResolvent
      monicity!)).symm

lemma three_dvd_finrank_a4SplittingField :
    3 ∣ Module.finrank F4t a4SplittingField := by
  have hβ : IsIntegral F4t a4ResolventRoot := .of_finite F4t a4ResolventRoot
  have hdeg : Module.finrank F4t (F4t⟮a4ResolventRoot⟯) = 3 := by
    rw [IntermediateField.adjoin.finrank hβ, a4ResolventRoot_minpoly,
      a4CubicResolvent_natDegree]
  have hmul :=
    Module.finrank_mul_finrank F4t (F4t⟮a4ResolventRoot⟯) a4SplittingField
  exact ⟨Module.finrank (F4t⟮a4ResolventRoot⟯) a4SplittingField, by
    rw [← hmul, hdeg]⟩

lemma a4ResolventRoot_ne_zero : a4ResolventRoot ≠ 0 := by
  intro h0
  have h := a4ResolventRoot_aeval
  rw [h0] at h
  simp only [a4CubicResolvent, map_add, map_pow, aeval_X, aeval_C, zero_pow,
    OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, zero_add] at h
  exact pow_ne_zero 2
    ((map_ne_zero_iff _ (algebraMap F4t a4SplittingField).injective).mpr f4t_ne_zero) h

lemma a4ResolventRoot_cube :
    a4ResolventRoot ^ 3 = (algebraMap F4t a4SplittingField f4t) ^ 2 := by
  have h := a4ResolventRoot_aeval
  simp only [a4CubicResolvent, map_add, map_pow, aeval_X, aeval_C] at h
  exact CharTwo.add_eq_zero.mp h

end

end
