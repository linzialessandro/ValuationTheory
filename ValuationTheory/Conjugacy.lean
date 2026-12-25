/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.ExtensionDictionary
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Conjugacy of extensions of a valuation

Let `L/K` be a field extension, `A` a valuation subring of `K` and `R = integralClosure A L`.
This file proves that the valuation subrings of `L` lying over `A` are determined by their
centers on `R`, that they are unique when `L/K` is purely inseparable, and that they are
conjugate under `L ≃ₐ[K] L` when `L/K` is normal (of arbitrary degree). The same statements are
transported to the extensions `ValuativeRel.extensions K L` of a valuative relation on `K`.

## Main definitions

* `ValuationSubring.idealOfLyingOver` : the center `M_B ∩ R` on `R` of a valuation subring `B`
  of `L` lying over `A`, as an ideal of `R`.

## Main results

* `ValuationSubring.isMaximal_idealOfLyingOver` : the center is a maximal ideal of `R`
  (Kuhlmann, Lemmas 6.49 and 6.50).
* `ValuationSubring.exists_isIntegral_mul_eq`, `ValuationSubring.idealOfLyingOver_injective` :
  for algebraic `L/K`, every element of `B` is a quotient `r / s` of elements of `R` with
  `s ∉ M_B`, so `B` is determined by its center (Kuhlmann, Lemma 6.50).
* `ValuationSubring.eq_of_le_of_mem_lyingOver` : incomparability (Kuhlmann, Corollary 6.59).
* `ValuationSubring.instSubsingletonLyingOver`, `ValuativeRel.instSubsingletonExtensions` :
  uniqueness of the extension for purely inseparable `L/K` (Kuhlmann, Corollary 6.57).
* `ValuationSubring.exists_smul_eq_of_mem_lyingOver`, `ValuationSubring.isPretransitive_lyingOver`,
  `ValuativeRel.isPretransitive_extensions`, `ValuativeRel.exists_comap_eq_of_mem_extensions` :
  for normal `L/K`, any two extensions are conjugate under `L ≃ₐ[K] L`
  (Kuhlmann, Theorem 6.52; Theorem 6.53 is its consequence for arbitrary algebraic extensions,
  phrased with embeddings into an algebraic closure).

## Implementation notes

For Galois `L/K` we use Mathlib's transitivity of a profinite group on the primes of an
invariant extension (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`), applied to
`Gal(L/K)` with its Krull topology acting on `R` with the discrete topology; this replaces
Kuhlmann's Lemma 6.51 and his compactness argument. The normal case is reduced to the Galois
case through the separable closure of `K` in `L`, over which `L` is purely inseparable.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6 (“Extensions of a valuation to
  an algebraic field extension”), Lemmas 6.49–6.51, Theorems 6.52 and 6.53, Corollaries 6.57
  and 6.59, and Theorem 4.14.
-/

@[expose] public section

open Polynomial

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For `B` lying over `A`, an element of `K` lies in the nonunits of `B` exactly when it lies
in the nonunits of `A`. -/
theorem algebraMap_mem_nonunits_iff {A : ValuationSubring K} {B : ValuationSubring L}
    (hB : B ∈ A.lyingOver L) {a : K} : algebraMap K L a ∈ B.nonunits ↔ a ∈ A.nonunits := by
  rw [mem_lyingOver] at hB
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, ← map_inv₀, ← mem_comap, hB, map_eq_zero]

/-- An element of `L` integral over `A` lies in every valuation subring of `L` whose
pullback to `K` contains `A`. -/
theorem mem_of_isIntegral {A : ValuationSubring K} {V : ValuationSubring L}
    (hV : A ≤ V.comap (algebraMap K L)) {x : L} (hx : IsIntegral A x) : x ∈ V := by
  let : Algebra A V :=
    (((algebraMap K L).comp (algebraMap A K)).codRestrict V.toSubring
      fun a ↦ hV a.2).toAlgebra
  have : IsScalarTower A V L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
  exact hy ▸ y.2

/-- An element of `L` lying in every valuation subring of `L` whose pullback to `K` contains
`A` is integral over `A` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation],
Theorem 4.14). -/
theorem isIntegral_of_forall_mem {A : ValuationSubring K} {x : L}
    (hx : ∀ V : ValuationSubring L, A ≤ V.comap (algebraMap K L) → x ∈ V) :
    IsIntegral A x := by
  by_contra h
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) (x := x) h
  refine hxV (hx V fun a ha ↦ hRV ?_)
  exact (integralClosure A L).algebraMap_mem ⟨a, ha⟩

/-- The center `M_B ∩ R` on `R = integralClosure A L` of a valuation subring `B` of `L`
lying over `A`, as an ideal of `R`. -/
def idealOfLyingOver {A : ValuationSubring K} (B : A.lyingOver L) :
    Ideal (integralClosure A L) :=
  (IsLocalRing.maximalIdeal (B : ValuationSubring L)).comap
    (((integralClosure A L).val : integralClosure A L →+* L).codRestrict (B : ValuationSubring L)
      fun r ↦ mem_of_isIntegral (mem_lyingOver.mp B.2).ge ((mem_integralClosure_iff _ _).mp r.2))

/-- An element of `integralClosure A L` lies in the center of `B` if and only if it is a nonunit
of `B`. -/
theorem mem_idealOfLyingOver_iff {A : ValuationSubring K} (B : A.lyingOver L)
    {r : integralClosure A L} :
    r ∈ idealOfLyingOver B ↔ (r : L) ∈ (B : ValuationSubring L).nonunits := by
  rw [idealOfLyingOver, Ideal.mem_comap, ← coe_mem_nonunits_iff]
  rfl

/-- The pullback to `A` of the center of `B` is the maximal ideal of `A`. -/
theorem under_idealOfLyingOver {A : ValuationSubring K} (B : A.lyingOver L) :
    (idealOfLyingOver B).under A = IsLocalRing.maximalIdeal A := by
  ext a
  rw [Ideal.under, Ideal.mem_comap, mem_idealOfLyingOver_iff, ← coe_mem_nonunits_iff]
  change algebraMap A L a ∈ (B : ValuationSubring L).nonunits ↔ (a : K) ∈ A.nonunits
  rw [IsScalarTower.algebraMap_apply A K L, algebraMap_mem_nonunits_iff B.2]
  rfl

/-- The center on `integralClosure A L` of a valuation subring lying over `A` is a maximal ideal
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemmas 6.49 and 6.50). -/
theorem isMaximal_idealOfLyingOver {A : ValuationSubring K} (B : A.lyingOver L) :
    (idealOfLyingOver B).IsMaximal := by
  have : (idealOfLyingOver B).IsPrime := Ideal.IsPrime.comap _
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) (idealOfLyingOver B)
    (by rw [under_idealOfLyingOver]; exact IsLocalRing.maximalIdeal.isMaximal A)

/-- For algebraic `L/K` and `B` lying over `A`, every element `x ∈ B` can be written as a
quotient `r / s` (`x * s = r`) of elements of `integralClosure A L` with `s` a unit of `B`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.50). -/
theorem exists_isIntegral_mul_eq [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    {B : ValuationSubring L} (hB : B ∈ A.lyingOver L) {x : L} (hx : x ∈ B) :
    ∃ r s : L, IsIntegral A r ∧ IsIntegral A s ∧ s ∉ B.nonunits ∧ x * s = r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨0, 1, isIntegral_zero, isIntegral_one, fun h ↦ ?_, by simp⟩
    simp [mem_nonunits_iff] at h
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  set n := p.natDegree
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i ↦ toLex (A.valuation (p.coeff i), i)) ⟨0, by simp⟩
  have hle (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      A.valuation (p.coeff i) ≤ A.valuation (p.coeff m) :=
    (Prod.Lex.le_iff.mp (hmax i hi)).elim le_of_lt fun h ↦ h.1.le
  have hlt (i : ℕ) (hi : i ∈ Finset.range (n + 1)) (hmi : m < i) :
      A.valuation (p.coeff i) < A.valuation (p.coeff m) :=
    (Prod.Lex.le_iff.mp (hmax i hi)).resolve_right fun h ↦ (h.2.trans_lt hmi).false
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpos : 0 < A.valuation (p.coeff m) := by
    refine lt_of_lt_of_le ?_ (hle n (by simp))
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact leadingCoeff_ne_zero.mpr hp0
  have ham : p.coeff m ≠ 0 := by
    rintro h
    simp [h] at hpos
  set b : ℕ → K := fun i ↦ p.coeff i / p.coeff m with hb_def
  have hb (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : b i ∈ A := by
    rw [← valuation_le_one_iff, hb_def, map_div₀, div_le_one₀ hpos]
    exact hle i hi
  have hb' (i : ℕ) (hi : i ∈ Finset.range (n + 1)) (hmi : m < i) : b i ∈ A.nonunits := by
    rw [mem_nonunits_iff, hb_def, map_div₀, div_lt_one₀ hpos]
    exact hlt i hi hmi
  set y := ∑ i ∈ (Finset.range (n + 1)).filter (m ≤ ·), algebraMap K L (b i) * x ^ (i - m)
    with hy_def
  set z := ∑ i ∈ Finset.range m, algebraMap K L (b i) * x⁻¹ ^ (m - 1 - i) with hz_def
  have hc : algebraMap K L (p.coeff m) ≠ 0 := by simpa using ham
  have key : x * y + z = 0 := by
    have h1 : algebraMap K L (p.coeff m) * x ^ m * y =
        ∑ i ∈ (Finset.range (n + 1)).filter (m ≤ ·), algebraMap K L (p.coeff i) * x ^ i := by
      rw [hy_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_filter.mp hi).2
      simp only [hb_def, map_div₀, Nat.add_sub_cancel_left, pow_add]
      field_simp
    have h2 : algebraMap K L (p.coeff m) * x ^ m * (x⁻¹ * z) =
        ∑ i ∈ Finset.range m, algebraMap K L (p.coeff i) * x ^ i := by
      rw [hz_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, m = i + k + 1 := ⟨m - 1 - i, by grind⟩
      simp only [hb_def, map_div₀, show i + k + 1 - 1 - i = k by omega, pow_add, inv_pow]
      field_simp
    have hsplit : (Finset.range (n + 1)).filter (fun i ↦ ¬ m ≤ i) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have h3 : algebraMap K L (p.coeff m) * x ^ m * (y + x⁻¹ * z) = 0 := by
      rw [mul_add, h1, h2, ← hsplit, Finset.sum_filter_add_sum_filter_not, ← hpx,
        aeval_eq_sum_range]
      simp [Algebra.smul_def, n]
    have h4 : y + x⁻¹ * z = 0 :=
      (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hc (pow_ne_zero _ hx0))
    calc x * y + z = x * (y + x⁻¹ * z) := by rw [mul_add, mul_inv_cancel_left₀ hx0]
      _ = 0 := by rw [h4, mul_zero]
  have hmem (V : ValuationSubring L) (hV : A ≤ V.comap (algebraMap K L)) : y ∈ V ∧ z ∈ V := by
    have hbV (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : algebraMap K L (b i) ∈ V :=
      hV (hb i hi)
    rcases V.mem_or_inv_mem x with hxV | hxV
    · have hyV : y ∈ V := _root_.sum_mem fun i hi ↦
        MulMemClass.mul_mem (hbV i (Finset.mem_filter.mp hi).1) (_root_.pow_mem hxV _)
      refine ⟨hyV, ?_⟩
      rw [eq_neg_of_add_eq_zero_right key]
      exact NegMemClass.neg_mem (MulMemClass.mul_mem hxV hyV)
    · have hzV : z ∈ V := _root_.sum_mem fun i hi ↦
        MulMemClass.mul_mem (hbV i (by simp at hi ⊢; omega)) (_root_.pow_mem hxV _)
      refine ⟨?_, hzV⟩
      have : y = -(x⁻¹ * z) := by
        rw [eq_neg_iff_add_eq_zero, ← mul_right_inj' hx0, mul_add, mul_inv_cancel_left₀ hx0,
          key, mul_zero]
      rw [this]
      exact NegMemClass.neg_mem (MulMemClass.mul_mem hxV hzV)
  refine ⟨-z, y, (isIntegral_of_forall_mem fun V hV ↦ (hmem V hV).2).neg,
    isIntegral_of_forall_mem fun V hV ↦ (hmem V hV).1, fun hyB ↦ ?_,
    eq_neg_of_add_eq_zero_left key⟩
  have hmS : m ∈ (Finset.range (n + 1)).filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hm, le_rfl⟩
  rw [hy_def, ← Finset.add_sum_erase _ _ hmS] at hyB
  have ht : ∑ i ∈ ((Finset.range (n + 1)).filter (m ≤ ·)).erase m,
      algebraMap K L (b i) * x ^ (i - m) ∈ B.nonunits := by
    refine B.nonunits.sum_mem fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_filter] at hi
    have hbi := (algebraMap_mem_nonunits_iff hB).mpr
      (hb' i hi.2.1 (lt_of_le_of_ne hi.2.2 (Ne.symm hi.1)))
    rw [mem_nonunits_iff] at hbi ⊢
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hbi ((B.valuation_le_one_iff _).mpr (B.pow_mem hx _))
  have h1 := B.nonunits.sub_mem hyB ht
  simp [hb_def, div_self ham, mem_nonunits_iff] at h1

/-- For algebraic `L/K` and `B, B'` lying over `A`, if every integral nonunit of `B'` is a
nonunit of `B`, then `B ≤ B'`. -/
theorem le_of_mem_lyingOver [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    {B B' : ValuationSubring L} (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L)
    (h : ∀ x : L, IsIntegral A x → x ∈ B'.nonunits → x ∈ B.nonunits) : B ≤ B' := by
  intro x hx
  obtain ⟨r, s, hr, hs, hsB, rfl⟩ := exists_isIntegral_mul_eq hB hx
  have hs' := mt (h s hs) hsB
  rw [mem_nonunits_iff_or, not_or, not_not] at hs'
  have hA : A ≤ B'.comap (algebraMap K L) := (mem_lyingOver.mp hB').ge
  rw [← mul_div_cancel_right₀ x hs'.1, div_eq_mul_inv]
  exact B'.mul_mem _ _ (mem_of_isIntegral hA hr) hs'.2

/-- For algebraic `L/K`, a valuation subring of `L` lying over `A` is determined by its center
(the integral elements that are nonunits)
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.50). -/
theorem eq_of_mem_lyingOver [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    {B B' : ValuationSubring L} (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L)
    (h : ∀ x : L, IsIntegral A x → (x ∈ B.nonunits ↔ x ∈ B'.nonunits)) : B = B' :=
  le_antisymm (le_of_mem_lyingOver hB hB' fun x hx ↦ (h x hx).2)
    (le_of_mem_lyingOver hB' hB fun x hx ↦ (h x hx).1)

/-- For algebraic `L/K`, the map sending a valuation subring of `L` lying over `A` to its center
on `integralClosure A L` is injective
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.50). -/
theorem idealOfLyingOver_injective [Algebra.IsAlgebraic K L] (A : ValuationSubring K) :
    Function.Injective (idealOfLyingOver (A := A) (L := L)) := by
  intro B B' h
  refine Subtype.ext (eq_of_mem_lyingOver B.2 B'.2 fun x hx ↦ ?_)
  rw [← mem_idealOfLyingOver_iff B (r := ⟨x, hx⟩), ← mem_idealOfLyingOver_iff B' (r := ⟨x, hx⟩), h]

/-- Incomparability: for algebraic `L/K`, if two valuation subrings of `L` lying over `A` satisfy
`B ≤ B'`, then `B = B'`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.59). -/
theorem eq_of_le_of_mem_lyingOver [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    {B B' : ValuationSubring L} (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L)
    (h : B ≤ B') : B = B' := by
  have hle : idealOfLyingOver ⟨B', hB'⟩ ≤ idealOfLyingOver ⟨B, hB⟩ := by
    intro r hr
    rw [mem_idealOfLyingOver_iff] at hr ⊢
    rw [mem_nonunits_iff_or] at hr ⊢
    exact hr.imp_right fun hinv hBinv ↦ hinv (h hBinv)
  have heq : idealOfLyingOver ⟨B', hB'⟩ = idealOfLyingOver ⟨B, hB⟩ :=
    (isMaximal_idealOfLyingOver ⟨B', hB'⟩).eq_of_le
      (isMaximal_idealOfLyingOver ⟨B, hB⟩).ne_top hle
  exact (congrArg Subtype.val (idealOfLyingOver_injective A heq)).symm

/-- For a purely inseparable extension `L/K`, there is at most one valuation subring of `L` lying
over `A` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.57). -/
instance instSubsingletonLyingOver [IsPurelyInseparable K L] (A : ValuationSubring K) :
    Subsingleton (A.lyingOver L) := by
  refine ⟨fun B B' ↦ Subtype.ext (SetLike.ext fun x ↦ ?_)⟩
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) x
  have hq : ringExpChar K ^ n ≠ 0 := pow_ne_zero _ (expChar_pos K _).ne'
  have key (C : A.lyingOver L) : x ∈ (C : ValuationSubring L) ↔ a ∈ A := by
    rw [← valuation_le_one_iff, ← pow_le_one_iff hq, ← map_pow, valuation_le_one_iff, ← ha,
      ← mem_comap, C.2]
  rw [key B, key B']

open scoped Pointwise

/-- Membership in the nonunits of a Galois-translated valuation subring. -/
theorem mem_nonunits_smul_iff {σ : L ≃ₐ[K] L} {B : ValuationSubring L} {x : L} :
    x ∈ (σ • B).nonunits ↔ σ⁻¹ x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    map_inv₀, map_eq_zero_iff _ (σ⁻¹).injective]

section Galois

variable (A : ValuationSubring K)

/-- The Galois group acts on the integral closure of `A` in `L`. -/
@[instance_reducible]
private noncomputable def integralClosureAction :
    MulSemiringAction Gal(L/K) (integralClosure A L) where
  smul σ r := ⟨σ r, r.2.map ((σ : L →ₐ[K] L).restrictScalars A)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ _ _ := Subtype.ext (map_mul _ _ _)

attribute [local instance] integralClosureAction

private theorem coe_smul_integralClosure (σ : Gal(L/K)) (r : integralClosure A L) :
    ((σ • r : integralClosure A L) : L) = σ r :=
  rfl

private instance : SMulCommClass Gal(L/K) A (integralClosure A L) where
  smul_comm σ a r := Subtype.ext <| by
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A K L]

private instance [IsGalois K L] : Algebra.IsInvariant A (integralClosure A L) Gal(L/K) where
  isInvariant r hr := by
    have hfix : ∀ σ : Gal(L/K), σ r = r := fun σ ↦ congrArg Subtype.val (hr σ)
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)
    have hint : IsIntegral A k := by
      have := r.2
      rw [mem_integralClosure_iff, ← hk, isIntegral_algebraMap_iff] at this
      exact this
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact ⟨a, Subtype.ext (by simpa [IsScalarTower.algebraMap_apply A K L] using hk)⟩

private theorem exists_smul_eq_of_isGalois [IsGalois K L] {B B' : ValuationSubring L}
    (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L) : ∃ σ : Gal(L/K), σ • B = B' := by
  let R := integralClosure A L
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) R := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun r ↦ ?_
    convert stabilizer_isOpen_of_isIntegral (K := K) (r : L) using 2
    ext σ
    rw [MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_integralClosure]
    rfl
  have : (idealOfLyingOver (A := A) ⟨B, hB⟩).IsPrime :=
    (isMaximal_idealOfLyingOver ⟨B, hB⟩).isPrime
  have : (idealOfLyingOver (A := A) ⟨B', hB'⟩).IsPrime :=
    (isMaximal_idealOfLyingOver ⟨B', hB'⟩).isPrime
  have hunder : (idealOfLyingOver ⟨B, hB⟩).under A = (idealOfLyingOver ⟨B', hB'⟩).under A :=
    (under_idealOfLyingOver ⟨B, hB⟩).trans (under_idealOfLyingOver ⟨B', hB'⟩).symm
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A)
    (G := Gal(L/K)) (idealOfLyingOver ⟨B, hB⟩) (idealOfLyingOver ⟨B', hB'⟩) hunder
  refine ⟨σ, eq_of_mem_lyingOver (smul_mem_lyingOver σ hB) hB' fun x hx ↦ ?_⟩
  rw [mem_nonunits_smul_iff, ← mem_idealOfLyingOver_iff ⟨B', hB'⟩ (r := ⟨x, hx⟩), hσ,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_idealOfLyingOver_iff ⟨B, hB⟩]
  rfl

end Galois

/-- For a normal extension `L/K` (of arbitrary degree), any two valuation subrings of `L` lying
over `A` are conjugate under `L ≃ₐ[K] L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52; see also Theorem 6.53 for
the consequence for arbitrary algebraic extensions). -/
theorem exists_smul_eq_of_mem_lyingOver [Normal K L] {A : ValuationSubring K}
    {B B' : ValuationSubring L} (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L) :
    ∃ σ : L ≃ₐ[K] L, σ • B = B' := by
  let S := separableClosure K L
  have hS {C : ValuationSubring L} (hC : C ∈ A.lyingOver L) :
      C.comap (algebraMap S L) ∈ A.lyingOver S := by
    rw [mem_lyingOver, comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hC
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isGalois A (hS hB) (hS hB')
  let σ := τ.liftNormal L
  have hσ : (σ • B).comap (algebraMap S L) = τ • B.comap (algebraMap S L) := by
    ext x
    simp only [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    suffices σ⁻¹ (algebraMap S L x) = algebraMap S L (τ⁻¹ x) by rw [this]
    rw [AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq,
      AlgEquiv.liftNormal_commutes, AlgEquiv.apply_symm_apply]
  have hmem : σ • B ∈ (B'.comap (algebraMap S L)).lyingOver L := by
    rw [mem_lyingOver, hσ, hτ]
  exact ⟨σ, congrArg Subtype.val
    (Subsingleton.elim (⟨σ • B, hmem⟩ : (B'.comap (algebraMap S L)).lyingOver L) ⟨B', rfl⟩)⟩

/-- For a normal extension `L/K`, the Galois group `L ≃ₐ[K] L` acts transitively on the valuation
subrings of `L` lying over `A`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52). -/
instance isPretransitive_lyingOver [Normal K L] (A : ValuationSubring K) :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (A.lyingOver L) :=
  ⟨fun B B' ↦
    let ⟨σ, hσ⟩ := exists_smul_eq_of_mem_lyingOver B.2 B'.2
    ⟨σ, Subtype.ext hσ⟩⟩

end ValuationSubring

namespace ValuativeRel

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a purely inseparable extension `L/K`, there is at most one extension of a valuative
relation from `K` to `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.57). -/
instance instSubsingletonExtensions (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [IsPurelyInseparable K L] : Subsingleton (extensions K L) :=
  ⟨fun _ _ ↦ (extensionsEquivLyingOver K L).injective (Subsingleton.elim _ _)⟩

/-- For a normal extension `L/K` (of arbitrary degree), the Galois group `L ≃ₐ[K] L` acts
transitively on the extensions of a valuative relation from `K` to `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52). -/
instance isPretransitive_extensions (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Normal K L] [ValuativeRel K] :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (extensions K L) := by
  refine ⟨fun w w' ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L)
    (extensionsEquivLyingOver K L w) (extensionsEquivLyingOver K L w')
  exact ⟨σ, (extensionsEquivLyingOver K L).injective (by rw [extensionsEquivLyingOver_smul, hσ])⟩

/-- For a normal extension `L/K` (of arbitrary degree), any two extensions `w, w'` of a valuative
relation from `K` to `L` are conjugate by a `K`-automorphism `σ` of `L`, in the form `w' = w ∘ σ`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52; see also Theorem 6.53 for
arbitrary algebraic extensions). -/
theorem exists_comap_eq_of_mem_extensions [Normal K L] [ValuativeRel K]
    {w w' : ValuativeRel L} (hw : w ∈ extensions K L) (hw' : w' ∈ extensions K L) :
    ∃ σ : L ≃ₐ[K] L, @ValuativeRel.comap L L _ _ w (σ : L →+* L) = w' := by
  obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) (⟨w, hw⟩ : extensions K L) ⟨w', hw'⟩
  exact ⟨τ.symm, congrArg Subtype.val hτ⟩

end ValuativeRel
