/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_33Tower
public import ValuationTheory.Ramification.Absolute
public import ValuationTheory.Henselian.Immediate

/-!
# Example 14.35: base ramification field `k(t)^r` and Artin–Schreier sequence (Kuhlmann, §14.9)

Sets up the base field `k(t)^r` for **Kuhlmann, *Valuation Theory*, §14.9, Example 14.35**
(p. 379): passing to the henselization `H = Henselization (RatFunc k)` of `(k(t), v_t)`
(which is immediate and separable algebraic over `k(t)`), its absolute ramification field
`example14_35RamField k := absoluteRamificationField H` is the absolute ramification field
of `k(t)` with respect to the default extension of `v_t`. Transports `example14_33Seq` into
`AlgebraicClosure H` and establishes the `p'`-divisibility, `p`-th power non-membership of
`v(1/t)`, henselianity, and algebraically closed residue field of `k(t)^r`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7 (Theorem 7.27),
  §7.8 (Theorem 7.42), and §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_35Base

/-- The henselization of `(k(t), v_t)` with respect to `ratFuncValuativeRel k`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
abbrev example14_35Henselization (k : Type u) [Field k] : Type u :=
  letI := ratFuncValuativeRel k
  Henselization (RatFunc k)

/-- The absolute ramification field `k(t)^r = (k(t)^h)^r` of `(k(t), v_t)` inside
`AlgebraicClosure (Henselization (RatFunc k))` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35RamField (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k
    IntermediateField (Henselization (RatFunc k))
      (AlgebraicClosure (Henselization (RatFunc k))) :=
  letI := ratFuncValuativeRel k
  absoluteRamificationField (Henselization (RatFunc k))

/-- The `t`-adic valuative relation on `k(t)^r` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
@[instance_reducible]
noncomputable def example14_35RamFieldValuativeRel (k : Type u) [Field k] :
    ValuativeRel (example14_35RamField k) :=
  letI := ratFuncValuativeRel k
  absoluteRamificationFieldValuativeRel (Henselization (RatFunc k))

/-- Identification of `AlgebraicClosure (RatFunc k)` with
`AlgebraicClosure (Henselization (RatFunc k))` over `RatFunc k`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35AlgEquiv (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k
    AlgebraicClosure (RatFunc k) ≃ₐ[RatFunc k]
      AlgebraicClosure (Henselization (RatFunc k)) :=
  letI := ratFuncValuativeRel k
  haveI : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) :=
    Algebra.IsAlgebraic.trans (RatFunc k) (Henselization (RatFunc k)) _
  haveI : IsAlgClosure (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) :=
    ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equiv (RatFunc k) (AlgebraicClosure (RatFunc k))
    (AlgebraicClosure (Henselization (RatFunc k)))

/-- The Artin–Schreier sequence `(a_i)` from Example 14.33 transported into
`AlgebraicClosure (Henselization (RatFunc k))` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35Seq (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    ℕ → AlgebraicClosure (Henselization (RatFunc k)) :=
  fun i ↦ example14_35AlgEquiv k (example14_33Seq k p i)

private theorem example14_35_ringExpChar (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] :
    letI := ratFuncValuativeRel k
    ringExpChar 𝓀[Henselization (RatFunc k)] = p := by
  let := ratFuncValuativeRel k
  have := charP_ratFunc k p
  have : CharP (Henselization (RatFunc k)) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc k) (Henselization (RatFunc k))).injective p
  have : CharP 𝓀[Henselization (RatFunc k)] p :=
    charP_residueField_of_charP (K := Henselization (RatFunc k)) (p := p)
  have : ExpChar 𝓀[Henselization (RatFunc k)] p := .prime hp.out
  exact ringExpChar.eq 𝓀[Henselization (RatFunc k)] p

private theorem example14_35_isAlgClosed_of_ringEquiv {A B : Type*} [Field A] [Field B]
    [IsAlgClosed A] (e : A ≃+* B) : IsAlgClosed B := by
  refine IsAlgClosed.of_exists_root B fun q _ hq ↦ ?_
  have hdeg : q.degree ≠ 0 := fun h0 ↦ hq.1 (by
    rw [eq_C_of_degree_eq_zero h0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hq.ne_zero
      (by rw [eq_C_of_degree_eq_zero h0, hc, map_zero])))
  let r := q.map e.symm.toRingHom
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root r
    (by rwa [degree_map_eq_of_injective e.symm.injective])
  have hmap : r.map e.toRingHom = q := by
    rw [Polynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from
      RingHom.ext fun y ↦ e.apply_symm_apply y, Polynomial.map_id]
  have heval : (r.map e.toRingHom).eval (e x) = e (r.eval x) := by
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective e.injective, eval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_map, map_mul, map_pow]; rfl
  exact ⟨e x, by rw [← hmap, heval, hx.eq_zero, map_zero]⟩

/-- Defining equation for `a_0`: `a_0 ^ p - a_0 = 1 / t`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Seq_zero (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    example14_35Seq k p 0 ^ p - example14_35Seq k p 0 =
      algebraMap (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) RatFunc.X⁻¹ := by
  let := ratFuncValuativeRel k
  have h := congrArg (example14_35AlgEquiv k) (example14_33Seq_zero k p)
  simpa only [example14_35Seq, map_sub, map_pow, AlgEquiv.commutes] using h

/-- Defining equation for `a_{i+1}`: `a_{i+1} ^ p - a_{i+1} = -a_i`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Seq_succ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : ℕ) :
    letI := ratFuncValuativeRel k
    example14_35Seq k p (i + 1) ^ p - example14_35Seq k p (i + 1) =
      -(example14_35Seq k p i) := by
  let := ratFuncValuativeRel k
  have h := congrArg (example14_35AlgEquiv k) (example14_33Seq_succ k p i)
  simpa only [example14_35Seq, map_sub, map_pow, map_neg] using h

/-- `k(t)^r` is henselian (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isHenselian_example14_35RamField (k : Type u) [Field k] :
    letI := example14_35RamFieldValuativeRel k
    IsHenselian (example14_35RamField k) := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let := absoluteValuativeRel H
  have := absoluteValuativeExtension H
  let := example14_35RamFieldValuativeRel k
  have : ValuativeExtension H (example14_35RamField k) :=
    valuativeExtension_of_intermediateField (absoluteRamificationField H)
  exact IsHenselian.of_algebraic (K := H) (L := example14_35RamField k)

/-- `k(t)^r` is separable algebraic over `k(t)` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isSeparable_example14_35RamField (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k
    letI : Algebra (RatFunc k) (example14_35RamField k) :=
      (example14_35RamField k).algebra' (R' := RatFunc k)
    Algebra.IsSeparable (RatFunc k) (example14_35RamField k) := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let : Algebra (RatFunc k) (example14_35RamField k) :=
    (example14_35RamField k).algebra' (R' := RatFunc k)
  have : IsScalarTower (RatFunc k) H (example14_35RamField k) :=
    .of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply (RatFunc k) H _ x)
  have : Algebra.IsSeparable H (example14_35RamField k) :=
    instIsSeparableAbsoluteRamificationField H
  exact Algebra.IsSeparable.trans (RatFunc k) H (example14_35RamField k)

/-- Every element of `v(k(t)^r)` has a positive `p'`-power in `v(k(t))`
(Kuhlmann, Theorem 7.27(c) and §14.9, Example 14.35, p. 379). -/
theorem example14_35RamField_val_pPrime_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := ratFuncValuativeRel k
    letI := example14_35RamFieldValuativeRel k
    letI : Algebra (RatFunc k) (example14_35RamField k) :=
      (example14_35RamField k).algebra' (R' := RatFunc k)
    ∀ x : example14_35RamField k, x ≠ 0 →
      ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ ∃ y : RatFunc k,
        valuation (example14_35RamField k) x ^ m =
          valuation (example14_35RamField k)
            (algebraMap (RatFunc k) (example14_35RamField k) y) := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let R := example14_35RamField k
  let : Algebra (RatFunc k) R := R.algebra' (R' := RatFunc k)
  let := absoluteValuativeRel H
  have := absoluteValuativeExtension H
  let := example14_35RamFieldValuativeRel k
  have : ValuativeExtension H R := valuativeExtension_of_intermediateField R
  have : ValuativeExtension R (AlgebraicClosure H) := ValuativeExtension.of_comap R _
  have : IsScalarTower (RatFunc k) H R :=
    .of_algebraMap_eq fun z ↦ Subtype.ext (IsScalarTower.algebraMap_apply (RatFunc k) H _ z)
  have hchar : ringExpChar 𝓀[H] = p := example14_35_ringExpChar k p
  intro x hx
  let u : (ValueGroupWithZero R)ˣ := Units.mk0 (valuation R x) ((valuation R).ne_zero_iff.mpr hx)
  let ι : (ValueGroupWithZero R)ˣ →* (ValueGroupWithZero (AlgebraicClosure H))ˣ :=
    Units.map (mapValueGroupWithZero R (AlgebraicClosure H)).toMonoidHom
  have hmem : ι u ∈ pPrimeDivisibleClosure (ringExpChar 𝓀[H])
      (valueGroupSubgroup H (AlgebraicClosure H)) := by
    rw [← valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure H]
    exact ⟨u, rfl⟩
  obtain ⟨m, hm_pos, hm_cop, γH, hγH⟩ := hmem
  rw [hchar] at hm_cop
  obtain ⟨γ₀, hγ₀⟩ := (Henselization.isImmediate (RatFunc k)).1 (γH : ValueGroupWithZero H)
  obtain ⟨y, hy⟩ := valuation_surjective (K := RatFunc k) γ₀
  have hval : mapValueGroupWithZero H (AlgebraicClosure H) γH.1 =
      mapValueGroupWithZero R (AlgebraicClosure H) (valuation R x) ^ m :=
    congrArg Units.val hγH
  refine ⟨m, hm_pos, hm_cop, y,
    (mapValueGroupWithZero_strictMono (A := R) (B := AlgebraicClosure H)).injective ?_⟩
  rw [map_pow, ← hval, ← hγ₀, ← hy, mapValueGroupWithZero_valuation (A := RatFunc k) (B := H),
    mapValueGroupWithZero_valuation (A := H) (B := AlgebraicClosure H),
    mapValueGroupWithZero_valuation (A := R) (B := AlgebraicClosure H),
    IsScalarTower.algebraMap_apply (RatFunc k) H R,
    ← IsScalarTower.algebraMap_apply H R (AlgebraicClosure H)]

/-- `v(k(t)^r)` is `p'`-divisible (Kuhlmann, Theorem 7.27(c) and §14.9, Example 14.35, p. 379). -/
theorem example14_35RamField_isPPrimeDivisible (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := example14_35RamFieldValuativeRel k
    ∀ (γ : (ValueGroupWithZero (example14_35RamField k))ˣ) {m : ℕ},
      0 < m → Nat.Coprime m p →
      ∃ δ : (ValueGroupWithZero (example14_35RamField k))ˣ, δ ^ m = γ := by
  let := ratFuncValuativeRel k
  let := example14_35RamFieldValuativeRel k
  intro γ m hm hcop
  rw [← example14_35_ringExpChar k p] at hcop
  exact isPPrimeDivisible_valueGroup_absoluteRamificationField
    (Henselization (RatFunc k)) γ hm hcop

/-- In `k(t)^r`, `1 < v(1/t)` and `v(1/t)` is not a `p`-th power
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35RamField_inv_X_val_props (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := ratFuncValuativeRel k
    letI := example14_35RamFieldValuativeRel k
    letI : Algebra (RatFunc k) (example14_35RamField k) :=
      (example14_35RamField k).algebra' (R' := RatFunc k)
    1 < valuation (example14_35RamField k)
        (algebraMap (RatFunc k) (example14_35RamField k) RatFunc.X⁻¹) ∧
      ∀ x : example14_35RamField k,
        valuation (example14_35RamField k) x ^ p ≠
          valuation (example14_35RamField k)
            (algebraMap (RatFunc k) (example14_35RamField k) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let R := example14_35RamField k
  let : Algebra (RatFunc k) R := R.algebra' (R' := RatFunc k)
  let := absoluteValuativeRel H
  have := absoluteValuativeExtension H
  let := example14_35RamFieldValuativeRel k
  have hHR : ValuativeExtension H R := valuativeExtension_of_intermediateField R
  have : IsScalarTower (RatFunc k) H R :=
    .of_algebraMap_eq fun z ↦ Subtype.ext (IsScalarTower.algebraMap_apply (RatFunc k) H _ z)
  have : ValuativeExtension (RatFunc k) R := ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) H R,
      IsScalarTower.algebraMap_apply (RatFunc k) H R,
      hHR.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩
  have h1 : 1 < valuation R (algebraMap (RatFunc k) R RatFunc.X⁻¹) := by
    rw [← mapValueGroupWithZero_valuation (A := RatFunc k) (B := R),
      ← map_one (mapValueGroupWithZero (RatFunc k) R)]
    exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1
  refine ⟨h1, fun x hx ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.ne_zero] at hx
    exact (lt_trans zero_lt_one h1).ne hx
  obtain ⟨m, _, hm_cop, y, hy⟩ := example14_35RamField_val_pPrime_pow k p x hx0
  have hpow : valuation (RatFunc k) (y ^ p) = valuation (RatFunc k) (RatFunc.X⁻¹ ^ m) := by
    apply (mapValueGroupWithZero_strictMono (A := RatFunc k) (B := R)).injective
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_pow, map_pow, map_pow, map_pow, ← hy, ← pow_mul, mul_comm, pow_mul, hx]
  have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hexp (z : ℤ) (n : ℕ) : (WithZero.exp z) ^ n = WithZero.exp ((n : ℤ) * z) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ, ih, ← WithZero.exp_add, Nat.cast_succ, add_mul, one_mul]) n
  have hvy : v y ^ p = WithZero.exp (m : ℤ) := by
    have hv : v (y ^ p) = v (RatFunc.X⁻¹ ^ m) :=
      le_antisymm (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hpow.le))
        (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hpow.ge))
    rw [map_pow, map_pow, valued_ratFunc_X_inv k, hexp, mul_one] at hv
    exact hv
  obtain ⟨z, hz⟩ : ∃ z : ℤ, v y = WithZero.exp z := by
    cases h : v y with
    | zero => exact (WithZero.exp_ne_zero (by rw [← hvy, h, zero_pow hp.ne_zero])).elim
    | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
  rw [hz, hexp] at hvy
  have hdvd : p ∣ m := Int.ofNat_dvd.mp ⟨z, (WithZero.exp_inj.mp hvy).symm⟩
  exact hp.not_dvd_one (hm_cop ▸ Nat.dvd_gcd hdvd (dvd_refl p))

/-- Every algebraic intermediate field over a henselian valued field with algebraically closed
residue field has algebraically closed residue field (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35_isAlgClosed_residueField_of_intermediateField
    {H : Type u} [Field H] [ValuativeRel H] [IsHenselian H]
    (hH : IsAlgClosed 𝓀[H]) (M : IntermediateField H (AlgebraicClosure H)) :
    letI := absoluteValuativeRel H
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure H))
    IsAlgClosed 𝓀[M] := by
  let := absoluteValuativeRel H
  have := absoluteValuativeExtension H
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure H))
  have : ValuativeExtension H M := valuativeExtension_of_intermediateField M
  have : IsAlgClosed 𝓀[H] := hH
  have hsurj : Function.Surjective (algebraMap 𝓀[H] 𝓀[M]) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[M]) r
    let F : IntermediateField H (AlgebraicClosure H) := H⟮x.1.1⟯
    let := ValuativeRel.comap (algebraMap F (AlgebraicClosure H))
    have : ValuativeExtension H F := valuativeExtension_of_intermediateField F
    have : FiniteDimensional H F :=
      adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := H) x.1.1).isIntegral
    have := finite_residueField_extension (K := H) (L := F)
    have hFM : F ≤ M := adjoin_simple_le_iff.mpr x.1.2
    let : Algebra F M := RingHom.toAlgebra (IntermediateField.inclusion hFM).toRingHom
    have : IsScalarTower H F M := .of_algebraMap_eq fun _ ↦ rfl
    have : ValuativeExtension F M := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
      rfl⟩
    let xF : 𝒪[F] := ⟨⟨x.1.1, mem_adjoin_simple_self H x.1.1⟩, x.2⟩
    have hint : IsIntegral 𝓀[H] (IsLocalRing.residue 𝒪[F] xF) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
      (minpoly 𝓀[H] (IsLocalRing.residue 𝒪[F] xF)) (by
        rw [degree_eq_natDegree (minpoly.ne_zero hint)]
        exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[H] (IsLocalRing.residue 𝒪[F] xF) = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp
          (dvd_iff_isRoot.mpr hc)).resolve_left
            (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[H] (IsLocalRing.residue 𝒪[F] xF)
    rw [hmin] at hev
    have hresF : algebraMap 𝓀[H] 𝓀[F] c = IsLocalRing.residue 𝒪[F] xF :=
      (sub_eq_zero.mp (by simpa using hev)).symm
    have hxF : algebraMap 𝒪[F] 𝒪[M] xF = x := Subtype.ext (Subtype.ext rfl)
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply 𝓀[H] 𝓀[F] 𝓀[M], hresF, ← hxF]
    exact IsLocalRing.ResidueField.map_residue (algebraMap 𝒪[F] 𝒪[M]) xF
  exact example14_35_isAlgClosed_of_ringEquiv
    (RingEquiv.ofBijective (algebraMap 𝓀[H] 𝓀[M]) ⟨RingHom.injective _, hsurj⟩)

/-- When `k` is algebraically closed, the residue field of `k(t)^r` is algebraically closed
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_example14_35RamField (k : Type u) [Field k] [IsAlgClosed k] :
    letI := example14_35RamFieldValuativeRel k
    IsAlgClosed 𝓀[example14_35RamField k] := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  have : IsAlgClosed 𝓀[RatFunc k] := isAlgClosed_residueField_ratFunc k
  have hH : IsAlgClosed 𝓀[H] := example14_35_isAlgClosed_of_ringEquiv
    (RingEquiv.ofBijective (algebraMap 𝓀[RatFunc k] 𝓀[H])
      ⟨(algebraMap 𝓀[RatFunc k] 𝓀[H]).injective, (Henselization.isImmediate (RatFunc k)).2⟩)
  exact example14_35_isAlgClosed_residueField_of_intermediateField hH (example14_35RamField k)

end Example14_35Base

end ValuativeRel
