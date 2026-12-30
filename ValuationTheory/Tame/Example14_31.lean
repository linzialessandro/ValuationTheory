/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ComposedValuation
public import ValuationTheory.Tame.Example14_30Approx

/-!
# Example 14.31: Artin–Schreier defect extension with distance `H⁻ < 0⁻` (Kuhlmann, §14.9)

Formalizes **Kuhlmann, *Valuation Theory*, §14.9, Example 14.31** (p. 377): starting from
Example 14.30 over `K = k(t)^{1/p^∞}` with `k` algebraically closed carrying a nontrivial
valuation `v̄`, forms the composed valuation `v' = v ∘ v̄` on `K̃`, proves `(K(ϑ)/K, v')` is
immediate, the coarsening kernel `H` is a nontrivial convex subgroup of `v'K̃`, and
`dist_{v'}(ϑ, K) = H⁻` (strictly larger than `LowerSet.Iic 1` in Mathlib's multiplicative
convention, i.e., strictly smaller than `0⁻` additively) with unattained bound and idempotent
distance.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.31 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension IsDedekindDomain.HeightOneSpectrum
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### Canonical residue field equivalences `k ≃+* 𝓀[k(t)] ≃+* 𝓀[k(t)^{1/p^∞}] ≃+* 𝓀[K̃]` -/

/-- Helper for Kuhlmann Example 14.31. -/
noncomputable def example14_31_ringEquiv_of_isAlgClosed_algebraic {A B : Type*} [Field A]
    [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] [IsAlgClosed A] : A ≃+* B :=
  RingEquiv.ofBijective (algebraMap A B) ⟨(algebraMap A B).injective, fun y ↦ by
    have hint : IsIntegral A y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly A y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly A y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp (dvd_iff_isRoot.mpr hc)).resolve_left
          (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval A y; rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

/-- Helper for Kuhlmann Example 14.31. -/
theorem example14_31_isAlgebraic_residueField {F L : Type u} [Field F] [Field L]
    [Algebra F L] [ValuativeRel F] [ValuativeRel L] [ValuativeExtension F L]
    [Algebra.IsAlgebraic F L] : Algebra.IsAlgebraic 𝓀[F] 𝓀[L] := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[L]) r
  let E : IntermediateField F L := F⟮(y : L)⟯
  have : FiniteDimensional F E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) (y : L)).isIntegral
  let := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  have : ValuativeExtension E L := of_comap E _
  have := finite_residueField_extension (K := F) (L := E)
  have hyE : (⟨(y : L), mem_adjoin_simple_self F (y : L)⟩ : E) ∈ 𝒪[E] := by
    rw [mem_integer_iff_valuation_le_one]
    refine (mapValueGroupWithZero_strictMono (A := E) (B := L)).le_iff_le.mp ?_
    rw [map_one, mapValueGroupWithZero_valuation]
    exact mem_integer_iff_valuation_le_one.mp y.2
  have : IsScalarTower 𝓀[F] 𝓀[E] 𝓀[L] := .of_algebraMap_eq fun z ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[F]) z
    rw [IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[F]) (S := 𝒪[L]),
      IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[F]) (S := 𝒪[E]),
      IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[E]) (S := 𝒪[L])]
    exact congrArg (IsLocalRing.residue 𝒪[L]) (Subtype.ext rfl)
  let rE : 𝓀[E] := IsLocalRing.residue 𝒪[E] ⟨⟨(y : L), mem_adjoin_simple_self F (y : L)⟩, hyE⟩
  have hint : IsIntegral 𝓀[F] rE := Algebra.IsIntegral.isIntegral rE
  have hmap : algebraMap 𝓀[E] 𝓀[L] rE = IsLocalRing.residue 𝒪[L] y := by
    rw [IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[E]) (S := 𝒪[L])]
    exact congrArg (IsLocalRing.residue 𝒪[L]) (Subtype.ext rfl)
  rw [← hmap]
  exact (hint.map (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[L])).isAlgebraic

/-- Helper for Kuhlmann Example 14.31. -/
theorem example14_31_intVal_idealX_eq_one {k : Type u} [Field k] (P : k[X]) :
    (idealX k).intValuation P = 1 ↔ P.eval 0 ≠ 0 := by
  rw [intValuation_eq_one_iff, idealX_span, Ideal.mem_span_singleton, X_dvd_iff,
    coeff_zero_eq_eval_zero]

/-- Helper for Kuhlmann Example 14.31. -/
theorem example14_31_intVal_idealX_lt_one {k : Type u} [Field k] {P : k[X]} (h : P.eval 0 = 0) :
    (idealX k).intValuation P < 1 :=
  lt_of_le_of_ne ((idealX k).intValuation_le_one P) fun h1 ↦
    (example14_31_intVal_idealX_eq_one P).mp h1 h

/-- Helper for Kuhlmann Example 14.31. -/
theorem example14_31_ratFunc_exists_eval_zero_ne {k : Type u} [Field k] {x : RatFunc k}
    (hx : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) x ≤ 1) :
    ∀ n (P Q : k[X]), Q ≠ 0 → Q.natDegree = n →
      x = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q →
      ∃ P' Q' : k[X], Q'.eval 0 ≠ 0 ∧
        x = algebraMap k[X] (RatFunc k) P' / algebraMap k[X] (RatFunc k) Q' := fun n ↦
  Nat.strong_induction_on n fun n ih P Q hQ0 hdeg hxeq ↦ by
    by_cases hQe : Q.eval 0 = 0
    · have hXdQ : (X : k[X]) ∣ Q := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
      obtain ⟨Q₁, rfl⟩ := hXdQ; have hQ₁0 : Q₁ ≠ 0 := right_ne_zero_of_mul hQ0
      have hXdP : X ∣ P := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]; by_contra hP0
        exact not_lt_of_ge hx (by
          rw [hxeq, map_div₀, RatFunc.v_def, RatFunc.v_def, (idealX k).valuation_of_algebraMap,
            (idealX k).valuation_of_algebraMap, (example14_31_intVal_idealX_eq_one P).mpr hP0,
            lt_div_iff₀ (zero_lt_iff.mpr ((idealX k).intValuation_ne_zero (X * Q₁) hQ0)), one_mul]
          exact example14_31_intVal_idealX_lt_one (by simp))
      obtain ⟨P₁, rfl⟩ := hXdP
      exact ih Q₁.natDegree (by rw [← hdeg, natDegree_mul X_ne_zero hQ₁0, natDegree_X]; omega)
        P₁ Q₁ hQ₁0 rfl (by rw [hxeq, map_mul, map_mul, mul_div_mul_left _ _
          ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr X_ne_zero)])
    · exact ⟨P, Q, hQe, hxeq⟩

/-- Canonical ring equivalence `k ≃+* 𝓀[k(t)]` for the `t`-adic valuation.
(Kuhlmann, Example 14.31) -/
noncomputable def residueEquivRatFunc (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k; k ≃+* 𝓀[RatFunc k] := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hv_le (x : RatFunc k) : valuation (RatFunc k) x ≤ 1 ↔ v x ≤ 1 := by
    rw [← map_one (valuation (RatFunc k)), ← (valuation (RatFunc k)).vle_iff_le, v.vle_iff_le,
      map_one]
  have hC_mem (c : k) : algebraMap k (RatFunc k) c ∈ 𝒪[RatFunc k] := by
    rw [mem_integer_iff_valuation_le_one, hv_le, RatFunc.algebraMap_eq_C]
    rcases eq_or_ne c 0 with rfl | hc; exacts [by simp, by rw [valued_ratFunc_C k hc]]
  let f : k →+* 𝓀[RatFunc k] := (IsLocalRing.residue 𝒪[RatFunc k]).comp
    ((algebraMap k (RatFunc k)).codRestrict 𝒪[RatFunc k] hC_mem)
  refine RingEquiv.ofBijective f ⟨f.injective, fun r ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[RatFunc k]) r
  obtain ⟨⟨P₀, Q₀, hQ₀⟩, hPQ₀⟩ := IsLocalization.surj (nonZeroDivisors k[X]) x.1
  have hQ₀0 : Q₀ ≠ 0 := nonZeroDivisors.ne_zero hQ₀
  obtain ⟨P, Q, hQe, hxeq⟩ := example14_31_ratFunc_exists_eval_zero_ne ((hv_le x.1).mp x.2)
    Q₀.natDegree P₀ Q₀ hQ₀0 rfl ((eq_div_iff ((map_ne_zero_iff _
      (IsFractionRing.injective k[X] (RatFunc k))).mpr hQ₀0)).mpr hPQ₀)
  let c : k := P.eval 0 / Q.eval 0; refine ⟨c, ?_⟩; rw [← sub_eq_zero]
  change IsLocalRing.residue 𝒪[RatFunc k] ⟨algebraMap k (RatFunc k) c, hC_mem c⟩ -
    IsLocalRing.residue 𝒪[RatFunc k] x = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one,
    lt_iff_le_and_ne, hv_le, ne_eq, valuation_ratFunc_eq_one_iff, ← lt_iff_le_and_ne]
  change v (algebraMap k (RatFunc k) c - x.1) < 1
  let aF := algebraMap k[X] (RatFunc k)
  rw [← neg_sub, Valuation.map_neg, hxeq,
    show algebraMap k (RatFunc k) c = aF (C c) from
      IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c,
    show aF P / aF Q - aF (C c) = aF (P - C c * Q) / aF Q by
      rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ ((map_ne_zero_iff _
        (IsFractionRing.injective k[X] (RatFunc k))).mpr fun h0 ↦ hQe (by simp [h0]))],
    map_div₀, show v = (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) from rfl,
    RatFunc.v_def, RatFunc.v_def, (idealX k).valuation_of_algebraMap,
    (idealX k).valuation_of_algebraMap, (example14_31_intVal_idealX_eq_one Q).mpr hQe, div_one]
  exact example14_31_intVal_idealX_lt_one
    (by rw [eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hQe, sub_self])

/-- Canonical ring equivalence `k ≃+* 𝓀[k(t)^{1/p^∞}]` for the `t`-adic valuation.
(Kuhlmann, Example 14.31) -/
noncomputable def residueEquivRatFuncPerfectHull (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] :
    letI := ratFuncPerfectHullValuativeRel k; k ≃+* 𝓀[ratFuncPerfectHull k] := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k
  have := isAlgClosed_residueField_ratFunc k
  have := example14_31_isAlgebraic_residueField (F := RatFunc k) (L := ratFuncPerfectHull k)
  exact (residueEquivRatFunc k).trans
    (example14_31_ringEquiv_of_isAlgClosed_algebraic
      (A := 𝓀[RatFunc k]) (B := 𝓀[ratFuncPerfectHull k]))

/-- Canonical ring equivalence `k ≃+* 𝓀[K̃]` for an extension `w` of the `t`-adic valuation.
(Kuhlmann, Example 14.31) -/
noncomputable def residueEquivRatFuncPerfectHullBar (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (w : letI := ratFuncPerfectHullValuativeRel k
      extensions (ratFuncPerfectHull k) (AlgebraicClosure (ratFuncPerfectHull k))) :
    letI := w.1; k ≃+* 𝓀[AlgebraicClosure (ratFuncPerfectHull k)] := by
  let := ratFuncPerfectHullValuativeRel k; let := w.1
  have : ValuativeExtension (ratFuncPerfectHull k) (AlgebraicClosure (ratFuncPerfectHull k)) := w.2
  have := isAlgClosed_residueField_ratFuncPerfectHull k (p := p)
  have := example14_31_isAlgebraic_residueField
    (F := ratFuncPerfectHull k) (L := AlgebraicClosure (ratFuncPerfectHull k))
  exact (residueEquivRatFuncPerfectHull k (p := p)).trans
    (example14_31_ringEquiv_of_isAlgClosed_algebraic (A := 𝓀[ratFuncPerfectHull k])
      (B := 𝓀[AlgebraicClosure (ratFuncPerfectHull k)]))

private theorem residueEquivRatFuncPerfectHullBar_apply (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (w : letI := ratFuncPerfectHullValuativeRel k
      extensions (ratFuncPerfectHull k) (AlgebraicClosure (ratFuncPerfectHull k))) (c : k) :
    letI := ratFuncPerfectHullValuativeRel k; letI := w.1
    haveI : ValuativeExtension (ratFuncPerfectHull k) (AlgebraicClosure (ratFuncPerfectHull k)) :=
      w.2
    residueEquivRatFuncPerfectHullBar k (p := p) w c =
      algebraMap 𝓀[ratFuncPerfectHull k] 𝓀[AlgebraicClosure (ratFuncPerfectHull k)]
        (residueEquivRatFuncPerfectHull k (p := p) c) := rfl

section Example14_31

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => ratFuncPerfectHull k
local notation "Kbar" => AlgebraicClosure (ratFuncPerfectHull k)

/-! ### Composed valuations `v' = v ∘ v̄` -/

/-- The composed valuation `v' = v ∘ v̄` on `K₀ = k(t)^{1/p^∞}`
(Kuhlmann, §14.9, Example 14.31). -/
@[instance_reducible]
noncomputable def example14_31BaseValuativeRel (vbar : ValuativeRel k) : ValuativeRel K₀ :=
  composeValuativeRel (ratFuncPerfectHullValuativeRel k)
    (letI := ratFuncPerfectHullValuativeRel k
     @ValuativeRel.comap 𝓀[K₀] k _ _ vbar
       (residueEquivRatFuncPerfectHull k (p := p)).symm.toRingHom)

/-- The composed valuation `v' = v ∘ v̄` on `Kbar = K₀̃` (Kuhlmann, §14.9, Example 14.31). -/
@[instance_reducible]
noncomputable def example14_31ValuativeRel (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) : ValuativeRel Kbar :=
  composeValuativeRel w.1
    (letI := w.1
     @ValuativeRel.comap 𝓀[Kbar] k _ _ vbar
       (residueEquivRatFuncPerfectHullBar k (p := p) w).symm.toRingHom)

/-- `w.1` is a coarsening of `example14_31ValuativeRel vbar w`
(Kuhlmann, §14.9, Example 14.31). -/
theorem isCoarsening_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) :
    IsCoarsening (example14_31ValuativeRel (p := p) vbar w) w.1 :=
  isCoarsening_composeValuativeRel w.1 _

/-- `(Kbar, v') / (K₀, v')` is a valuative extension (Kuhlmann, §14.9, Example 14.31). -/
theorem valuativeExtension_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) :
    letI := example14_31BaseValuativeRel (p := p) vbar
    letI := example14_31ValuativeRel (p := p) vbar w
    ValuativeExtension K₀ Kbar := by
  let := ratFuncPerfectHullValuativeRel k; let := w.1
  have : ValuativeExtension K₀ Kbar := w.2
  refine valuativeExtension_composeValuativeRel (K := K₀) (L := Kbar) _ _ ?_
  let := @ValuativeRel.comap 𝓀[K₀] k _ _ vbar
    (residueEquivRatFuncPerfectHull k (p := p)).symm.toRingHom
  let := @ValuativeRel.comap 𝓀[Kbar] k _ _ vbar
    (residueEquivRatFuncPerfectHullBar k (p := p) w).symm.toRingHom
  refine ⟨fun a b ↦ ?_⟩
  have hsymm (r : 𝓀[K₀]) :
      (residueEquivRatFuncPerfectHullBar k (p := p) w).symm (algebraMap 𝓀[K₀] 𝓀[Kbar] r) =
        (residueEquivRatFuncPerfectHull k (p := p)).symm r := by
    apply (residueEquivRatFuncPerfectHullBar k (p := p) w).injective
    rw [RingEquiv.apply_symm_apply, residueEquivRatFuncPerfectHullBar_apply,
      RingEquiv.apply_symm_apply]
  let := vbar
  rw [@comap_vle_iff 𝓀[Kbar] k _ _ vbar, @comap_vle_iff 𝓀[K₀] k _ _ vbar]
  change (residueEquivRatFuncPerfectHullBar k (p := p) w).symm (algebraMap 𝓀[K₀] 𝓀[Kbar] a) ≤ᵥ
      (residueEquivRatFuncPerfectHullBar k (p := p) w).symm (algebraMap 𝓀[K₀] 𝓀[Kbar] b) ↔
    (residueEquivRatFuncPerfectHull k (p := p)).symm a ≤ᵥ
      (residueEquivRatFuncPerfectHull k (p := p)).symm b
  rw [hsymm, hsymm]

/-! ### Immediacy and nontrivial convex subgroup `H` -/

/-- `(K₀(ϑ) / K₀, v')` is immediate for `ϑ ^ p - ϑ = 1 / t ^ m` with `¬ p ∣ m`
(Kuhlmann, §14.9, Example 14.31). -/
theorem isImmediate_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {m : ℕ} (hm : ¬ p ∣ m)
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ m))) :
    letI := example14_31BaseValuativeRel (p := p) vbar
    letI := @ValuativeRel.comap K₀⟮ϑ⟯ Kbar _ _ (example14_31ValuativeRel (p := p) vbar w)
      (algebraMap K₀⟮ϑ⟯ Kbar)
    haveI : ValuativeExtension K₀ K₀⟮ϑ⟯ :=
      letI := example14_31ValuativeRel (p := p) vbar w
      haveI := valuativeExtension_example14_31 (p := p) vbar w
      valuativeExtension_of_intermediateField K₀⟮ϑ⟯
    ValuativeExtension.IsImmediate K₀ K₀⟮ϑ⟯ := by
  let vK := example14_31BaseValuativeRel (p := p) vbar
  let wK := ratFuncPerfectHullValuativeRel k
  let vL := @ValuativeRel.comap K₀⟮ϑ⟯ Kbar _ _ (example14_31ValuativeRel (p := p) vbar w)
    (algebraMap K₀⟮ϑ⟯ Kbar)
  let wL := @ValuativeRel.comap K₀⟮ϑ⟯ Kbar _ _ w.1 (algebraMap K₀⟮ϑ⟯ Kbar)
  have hL : IsCoarsening vL wL := fun x y hxy ↦ by
    rw [@comap_vle_iff K₀⟮ϑ⟯ Kbar _ _ w.1]
    rw [@comap_vle_iff K₀⟮ϑ⟯ Kbar _ _ (example14_31ValuativeRel (p := p) vbar w)] at hxy
    exact isCoarsening_example14_31 (p := p) vbar w _ _ hxy
  have hv : letI := vK; letI := vL; ValuativeExtension K₀ K₀⟮ϑ⟯ := by
    let := vK; let := example14_31ValuativeRel (p := p) vbar w
    have := valuativeExtension_example14_31 (p := p) vbar w
    exact valuativeExtension_of_intermediateField K₀⟮ϑ⟯
  have hw : letI := wK; letI := wL; ValuativeExtension K₀ K₀⟮ϑ⟯ := by
    let := wK; let := w.1; have : ValuativeExtension K₀ Kbar := w.2
    exact valuativeExtension_of_intermediateField K₀⟮ϑ⟯
  exact isImmediate_of_coarsening vK wK vL wL hL hv hw
    (isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ ⟨wL, hw⟩)

/-- The coarsening kernel `H` is a convex subgroup of the value group of `v'`
(Kuhlmann, §14.9, Example 14.31). -/
theorem isConvexSubgroup_coarseningKernel_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) :
    letI := example14_31ValuativeRel (p := p) vbar w
    IsConvexSubgroup (coarseningKernel (example14_31ValuativeRel (p := p) vbar w) w.1
      (isCoarsening_example14_31 (p := p) vbar w)) :=
  isConvexSubgroup_coarseningKernel (isCoarsening_example14_31 (p := p) vbar w)

/-- When `v̄` on `k` is nontrivial, the coarsening kernel `H` is nontrivial
(Kuhlmann, §14.9, Example 14.31). -/
theorem coarseningKernel_example14_31_ne_bot (vbar : ValuativeRel k)
    (hnt : letI := vbar; ∃ c : k, c ≠ 0 ∧ valuation k c ≠ 1)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) :
    letI := example14_31ValuativeRel (p := p) vbar w
    coarseningKernel (example14_31ValuativeRel (p := p) vbar w) w.1
      (isCoarsening_example14_31 (p := p) vbar w) ≠ ⊥ := by
  refine coarseningKernel_composeValuativeRel_ne_bot w.1 _ ?_
  let := w.1
  let e : k ≃+* 𝓀[Kbar] := residueEquivRatFuncPerfectHullBar k (p := p) w
  let := @ValuativeRel.comap 𝓀[Kbar] k _ _ vbar e.symm.toRingHom
  obtain ⟨c, hc0, hc1⟩ := hnt
  refine ⟨e c, (map_ne_zero e).mpr hc0, fun h1 ↦ hc1 ?_⟩
  have hle : (@ValuativeRel.comap 𝓀[Kbar] k _ _ vbar e.symm.toRingHom).vle (e c) 1 :=
    (valuation 𝓀[Kbar]).vle_iff_le.mpr (by rw [h1, map_one])
  have hge : (@ValuativeRel.comap 𝓀[Kbar] k _ _ vbar e.symm.toRingHom).vle 1 (e c) :=
    (valuation 𝓀[Kbar]).vle_iff_le.mpr (by rw [h1, map_one])
  let := vbar
  rw [@comap_vle_iff 𝓀[Kbar] k _ _ vbar] at hle hge
  change e.symm (e c) ≤ᵥ e.symm 1 at hle
  change e.symm 1 ≤ᵥ e.symm (e c) at hge
  rw [RingEquiv.symm_apply_apply, map_one] at hle hge
  exact le_antisymm
    (by simpa using (valuation k).vle_iff_le.mp hle)
    (by simpa using (valuation k).vle_iff_le.mp hge)

/-! ### Distance `H⁻`, unattained bound, `0⁻ < H⁻` (multiplicative), and idempotence -/

/-- Unattained bound: every `β ∈ H` satisfies `β < v'(ϑ - b)` for all `b ∈ K₀`
(Kuhlmann, §14.9, Example 14.31). -/
theorem mem_coarseningKernel_lt_valuation_sub_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (b : K₀)
    {β : letI := example14_31ValuativeRel (p := p) vbar w; (ValueGroupWithZero Kbar)ˣ}
    (hβ : letI := example14_31ValuativeRel (p := p) vbar w
      β ∈ coarseningKernel (example14_31ValuativeRel (p := p) vbar w) w.1
        (isCoarsening_example14_31 (p := p) vbar w)) :
    letI := example14_31ValuativeRel (p := p) vbar w
    (β : ValueGroupWithZero Kbar) < valuation Kbar (ϑ - algebraMap K₀ Kbar b) :=
  lt_of_mem_coarseningKernel_of_one_lt (isCoarsening_example14_31 (p := p) vbar w) hβ
    (one_lt_valuation_sub_example14_30 w hϑ b)

/-- `dist_{v'}(ϑ, K₀) = H⁻` in Mathlib's multiplicative convention
(Kuhlmann, §14.9, Example 14.31). -/
theorem distance_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_31ValuativeRel (p := p) vbar w
    distance (K := K₀) ϑ = convexSubgroupCutLower
      (coarseningKernel (example14_31ValuativeRel (p := p) vbar w) w.1
        (isCoarsening_example14_31 (p := p) vbar w)) := by
  let v' := example14_31ValuativeRel (p := p) vbar w
  let := v'
  have hcoars : IsCoarsening v' w.1 := isCoarsening_example14_31 (p := p) vbar w
  refine le_antisymm ?_ ?_
  · intro γ hγ
    refine mem_convexSubgroupCutLower_iff.mpr ?_
    by_cases hγ0 : γ = 0
    · exact ⟨1, Subgroup.one_mem _, hγ0.symm ▸ zero_le⟩
    · obtain ⟨z, hz⟩ := valuation_surjective (K := Kbar) γ
      have hzw_le : letI := w.1; valuation Kbar z ≤ 1 := by
        let := w.1
        by_contra hgt
        push Not at hgt
        have hnotmem : ¬ valuation Kbar z ∈ distance (K := K₀) ϑ := by
          rw [distance_example14_30 w hϑ]
          exact not_le_of_gt hgt
        rw [mem_distance_iff] at hnotmem
        push Not at hnotmem
        obtain ⟨b, hb⟩ := hnotmem
        have hlt' : letI := v'; valuation Kbar (ϑ - algebraMap K₀ Kbar b) < valuation Kbar z :=
          valuation_lt_of_coarsening_lt hcoars hb
        exact not_lt_of_ge (hγ b) (hz ▸ hlt')
      rcases eq_or_lt_of_le hzw_le with hzw1 | hzwlt
      · have hzu : IsUnitFor w.1 z := by
          let := w.1
          exact ⟨(valuation Kbar).vle_iff_le.mpr (by rw [hzw1, map_one]),
            (valuation Kbar).vle_iff_le.mpr (by rw [hzw1, map_one])⟩
        exact ⟨Units.mk0 γ hγ0, ⟨z, hz, hzu⟩, le_rfl⟩
      · have hlt' : valuation Kbar z < valuation Kbar (1 : Kbar) :=
          valuation_lt_of_coarsening_lt hcoars (by let := w.1; rwa [map_one])
        rw [hz, map_one] at hlt'
        exact ⟨1, Subgroup.one_mem _, hlt'.le⟩
  · intro γ hγ b
    obtain ⟨β, hβ, hγβ⟩ := mem_convexSubgroupCutLower_iff.mp hγ
    exact hγβ.trans (mem_coarseningKernel_lt_valuation_sub_example14_31
      (p := p) vbar w hϑ b hβ).le

/-- When `v̄` is nontrivial, `LowerSet.Iic 1 < distance ϑ` (i.e. `H⁻ < 0⁻` additively,
Kuhlmann, §14.9, Example 14.31). -/
theorem Iic_one_lt_distance_example14_31 (vbar : ValuativeRel k)
    (hnt : letI := vbar; ∃ c : k, c ≠ 0 ∧ valuation k c ≠ 1)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_31ValuativeRel (p := p) vbar w
    LowerSet.Iic (1 : ValueGroupWithZero Kbar) < distance (K := K₀) ϑ := by
  let := example14_31ValuativeRel (p := p) vbar w
  rw [distance_example14_31 (p := p) vbar w hϑ]
  exact Iic_one_lt_convexSubgroupCutLower
    (coarseningKernel_example14_31_ne_bot (p := p) vbar hnt w)

/-- `dist_{v'}(ϑ, K₀) = H⁻` is idempotent (`p · H⁻ = H⁻` additively,
Kuhlmann, §14.9, Example 14.31). -/
theorem isIdempotentDistance_example14_31 (vbar : ValuativeRel k)
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_31ValuativeRel (p := p) vbar w
    IsIdempotentDistance (K := K₀) p ϑ := by
  let := example14_31ValuativeRel (p := p) vbar w
  intro γ hγ
  rw [distance_example14_31 (p := p) vbar w hϑ, mem_convexSubgroupCutLower_iff] at hγ ⊢
  obtain ⟨β, hβ, hγβ⟩ := hγ
  exact ⟨β ^ p, Subgroup.pow_mem _ hβ p, by
    simpa [Units.val_pow_eq_pow_val] using pow_le_pow_left₀ zero_le hγβ p⟩

end Example14_31

end ValuativeRel
