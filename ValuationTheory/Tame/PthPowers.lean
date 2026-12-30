/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Comap
public import ValuationTheory.Defect.Defectless
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# `p`-th powers and `p`-th roots of a valued field

For a field `K` of characteristic `p`, this file records the subfield `K^p` of `p`-th powers,
the intermediate field `K^{1/p}` of `p`-th roots inside `AlgebraicClosure K`, and the
valuation-preserving comparison of finite extensions induced by the Frobenius endomorphism.

## Main definitions

* `ValuativeRel.pthPowers` : the subfield `K^p ⊆ K`.
* `ValuativeRel.pthRootField` : the field `K^{1/p}` inside `AlgebraicClosure K`.
* `ValuativeRel.pthPowersIterate` : the subfield `K^{p^n} ⊆ K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The subfield `K^p` of `p`-th powers in `K` (Kuhlmann, §14.2). -/
abbrev pthPowers : Subfield K :=
  (frobenius K p).fieldRange

/-- The subfield `K^{p^n}` of `p^n`-th powers in `K`. (Kuhlmann, §14.2.) -/
abbrev pthPowersIterate (n : ℕ) : Subfield K :=
  (iterateFrobenius K p n).fieldRange

variable {K p}

/-- Membership in `K^p`. (Kuhlmann, §14.2.) -/
theorem mem_pthPowers {x : K} : x ∈ pthPowers K p ↔ ∃ y : K, y ^ p = x :=
  RingHom.mem_fieldRange

/-- Membership in `K^{p^n}`. (Kuhlmann, §14.2.) -/
theorem mem_pthPowersIterate {n : ℕ} {x : K} :
    x ∈ pthPowersIterate K p n ↔ ∃ y : K, y ^ p ^ n = x :=
  RingHom.mem_fieldRange

/-- The Frobenius endomorphism identifies `K` with `K^p`. (Kuhlmann, §14.2.) -/
noncomputable def frobeniusEquivPthPowers : K ≃+* pthPowers K p :=
  RingEquiv.ofBijective (frobenius K p).rangeRestrict <| by
    refine ⟨fun x y h ↦ frobenius_inj K p (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨y, Subtype.ext hy⟩

/-- Helper for Kuhlmann §14.2.. -/
@[simp]
theorem frobeniusEquivPthPowers_apply (x : K) :
    (frobeniusEquivPthPowers (K := K) (p := p) x : K) = x ^ p :=
  rfl

/-- The iterated Frobenius identifies `K` with `K^{p^n}`. (Kuhlmann, §14.2.) -/
noncomputable def iterateFrobeniusEquivPthPowers (n : ℕ) :
    K ≃+* pthPowersIterate K p n :=
  RingEquiv.ofBijective (iterateFrobenius K p n).rangeRestrict <| by
    refine ⟨fun x y h ↦ iterateFrobenius_inj K p n (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨y, Subtype.ext hy⟩

variable (K p)

/-- The valuative relation on `K^p` obtained by restriction from `K`. (Kuhlmann, §14.2.) -/
@[instance_reducible]
noncomputable def pthPowersValuativeRel [ValuativeRel K] : ValuativeRel (pthPowers K p) :=
  ValuativeRel.comap (algebraMap (pthPowers K p) K)

/-- The valuative relation on `K^{p^n}` obtained by restriction from `K`. (Kuhlmann, §14.2.) -/
@[instance_reducible]
noncomputable def pthPowersIterateValuativeRel [ValuativeRel K] (n : ℕ) :
    ValuativeRel (pthPowersIterate K p n) :=
  ValuativeRel.comap (algebraMap (pthPowersIterate K p n) K)

variable {K p}

/-- `K` is a valuative extension of `K^p` for the restricted relation. (Kuhlmann, §14.2.) -/
theorem valuativeExtension_pthPowers [ValuativeRel K] :
    letI := pthPowersValuativeRel K p
    ValuativeExtension (pthPowers K p) K :=
  ValuativeExtension.of_comap _ _

/-- `K / K^p` is purely inseparable. -/
instance isPurelyInseparable_pthPowers : IsPurelyInseparable (pthPowers K p) K := by
  rw [isPurelyInseparable_iff_pow_mem (pthPowers K p) p]
  intro x
  refine ⟨1, ⟨x ^ p, ⟨x, rfl⟩⟩, ?_⟩
  simp [pow_one]
  rfl

variable (K)

/-- The field `K^{1/p}` of `p`-th roots of elements of `K`, inside `AlgebraicClosure K`.
(Kuhlmann, §14.2.) -/
noncomputable def pthRootField : IntermediateField K (AlgebraicClosure K) where
  carrier := { x | x ^ p ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) }
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ p ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [mul_pow]
    exact mul_mem hx hy
  one_mem' := by
    change (1 : AlgebraicClosure K) ^ p ∈ (⊥ : IntermediateField K _)
    simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ^ p ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    rw [add_pow_char]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : AlgebraicClosure K) ^ p ∈ (⊥ : IntermediateField K _)
    simp [zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))]
  algebraMap_mem' := by
    intro r
    change (algebraMap K (AlgebraicClosure K) r) ^ p ∈
      (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ p ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [inv_pow]
    exact inv_mem hx

variable {K}

/-- Membership in `K^{1/p}`. (Kuhlmann, §14.2.) -/
theorem mem_pthRootField {x : AlgebraicClosure K} :
    x ∈ pthRootField K ↔ x ^ p ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) :=
  Iff.rfl

/-- `K^{1/p} / K` is purely inseparable. -/
instance isPurelyInseparable_pthRootField :
    IsPurelyInseparable K (pthRootField K) := by
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have : ExpChar (pthRootField (K := K)) p :=
    expChar_of_injective_algebraMap (algebraMap K (pthRootField K)).injective p
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro x
  refine ⟨1, ?_⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp x.2)
  refine ⟨y, ?_⟩
  apply Subtype.ext
  simpa [pow_one] using hy

/-- A finite purely inseparable extension of `K` embeds into some iterate of `K^{1/p}`.
(Kuhlmann, §14.2.) -/
theorem exists_pow_mem_of_finiteDimensional_purelyInseparable
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsPurelyInseparable K L] :
    ∃ n : ℕ, ∀ x : L, x ^ p ^ n ∈ (algebraMap K L).range := by
  classical
  let b := Module.finBasis K L
  have hpow : ∀ i, ∃ n : ℕ, b i ^ p ^ n ∈ (algebraMap K L).range := fun i ↦
    IsPurelyInseparable.pow_mem K p (b i)
  choose n hn using hpow
  refine ⟨Finset.univ.sup n, fun x ↦ ?_⟩
  let N := Finset.univ.sup n
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : ExpChar L p := inferInstance
  rw [hx, sum_pow_char_pow]
  refine sum_mem fun i _ ↦ ?_
  have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  have : (b.repr x i • b i) ^ p ^ N =
      (algebraMap K L (b.repr x i)) ^ p ^ N * (b i) ^ p ^ N := by
    rw [Algebra.smul_def, mul_pow]
  rw [this]
  refine mul_mem (pow_mem (RingHom.mem_range.mpr ⟨_, rfl⟩) _) ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have : (b i) ^ p ^ N = ((b i) ^ p ^ n i) ^ p ^ k := by
    rw [hk, pow_add, pow_mul]
  rw [this]
  exact pow_mem (hn i) _

end ValuativeRel
