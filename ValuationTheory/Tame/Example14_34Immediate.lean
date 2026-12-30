/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Maximal
public import ValuationTheory.Tame.Example14_33Eta

/-!
# Example 14.34: `L(η) / L` is immediate

The Example 14.33 field has `p`-divisible value group. Finite extensions
preserve `p`-divisibility of a torsion-free value group, and if `k` is
algebraically closed then every algebraic extension has algebraically closed
residue field. Consequently `L(η) / L` is immediate, as in the book.

The printed citations Corollary 15.27, Lemma 15.29 and Corollary 15.23 are
Proposition 14.17, Lemma 14.28 and Corollary 14.16.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-- Helper for Kuhlmann Example 14.34. -/
theorem exists_units_pow_prime_pow
    {G : Type*} [CommGroup G] {p : ℕ}
    (hdiv : ∀ γ : G, ∃ δ : G, δ ^ p = γ) :
    ∀ (k : ℕ) (γ : G), ∃ δ : G, δ ^ p ^ k = γ := by
  intro k
  induction k with
  | zero =>
    intro γ
    exact ⟨γ, by simp⟩
  | succ k ih =>
    intro γ
    obtain ⟨δ, hδ⟩ := hdiv γ
    obtain ⟨ε, hε⟩ := ih δ
    refine ⟨ε, ?_⟩
    rw [pow_succ, pow_mul, hε, hδ]

/-- Helper for Kuhlmann Example 14.34. -/
theorem units_eq_one_of_pow_eq_one
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γˣ} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : x = 1 := by
  have hxval : (x : Γ) ^ n = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hx
  have hx0 : (0 : Γ) ≤ x := zero_le
  rcases lt_trichotomy (x : Γ) 1 with hlt | heq | hgt
  · exact (ne_of_lt (pow_lt_one₀ hx0 hlt hn) hxval).elim
  · exact Units.ext heq
  · exact (ne_of_gt (one_lt_pow₀ hgt hn) hxval).elim

/-- A finite extension of a field with `p`-divisible value group still has
`p`-divisible value group. (Kuhlmann, Example 14.34) -/
theorem exists_valueGroup_pth_root_of_finiteDimensional
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L] {p : ℕ} [hp : Fact p.Prime]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ)
    (γ : (ValueGroupWithZero L)ˣ) :
    ∃ δ : (ValueGroupWithZero L)ˣ, δ ^ p = γ := by
  have : Finite (valueGroupQuotient K L) :=
    finite_valueGroup_quotient (K := K) (L := L)
  let q : valueGroupQuotient K L := QuotientGroup.mk γ
  let n : ℕ := orderOf q
  have hnpos : 0 < n := orderOf_pos q
  have hqn : q ^ n = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
  obtain ⟨δ0, hδ0⟩ := hqn
  let k := n.factorization p
  let m := n / p ^ k
  have hnm : n = p ^ k * m :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hnpos.ne'
  obtain ⟨δ1, hδ1⟩ :=
    exists_units_pow_prime_pow hdiv k δ0
  let μ : (ValueGroupWithZero L)ˣ :=
    Units.map (mapValueGroupWithZero K L).toMonoidHom δ1
  have hmapδ0 :
      Units.map (mapValueGroupWithZero K L).toMonoidHom δ0 = γ ^ n :=
    hδ0
  have hμpow : μ ^ p ^ k = γ ^ n := by
    rw [← hmapδ0, ← hδ1, map_pow]
  have hγm : γ ^ m = μ := by
    have hpow : (γ ^ m / μ) ^ p ^ k = 1 := by
      rw [div_pow, ← pow_mul, mul_comm m, ← hnm, hμpow]
      simp
    exact div_eq_one.mp
      (units_eq_one_of_pow_eq_one (pow_ne_zero k hp.out.ne_zero) hpow)
  have hcop : Nat.Coprime m p :=
    (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  have hbez : (1 : ℤ) =
      m * Nat.gcdA m p + p * Nat.gcdB m p := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab m p
  obtain ⟨ε, hε⟩ := hdiv (δ1 ^ (Nat.gcdA m p))
  refine ⟨Units.map (mapValueGroupWithZero K L).toMonoidHom ε *
      γ ^ (Nat.gcdB m p), ?_⟩
  rw [mul_pow, ← map_pow, hε, map_zpow]
  change μ ^ Nat.gcdA m p * (γ ^ Nat.gcdB m p) ^ p = γ
  rw [← hγm]
  have hpowA : (γ ^ m) ^ Nat.gcdA m p = γ ^ ((m : ℤ) * Nat.gcdA m p) := by
    rw [← zpow_natCast, ← zpow_mul]
  have hpowB : (γ ^ Nat.gcdB m p) ^ p = γ ^ ((p : ℤ) * Nat.gcdB m p) := by
    rw [← zpow_natCast (γ ^ Nat.gcdB m p) p, ← zpow_mul, mul_comm]
  rw [hpowA, hpowB, ← zpow_add, ← hbez, zpow_one]

section ExampleField

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

/-- Every algebraic extension of the Example 14.33 field has `p`-divisible
value group. -/
theorem exists_valueGroup_pth_root_example14_34
    (M : IntermediateField K₀ Kbar)
    (γ : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      letI := fixedIntermediateValuativeRel (K := K₀) M
      (ValueGroupWithZero M)ˣ) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) M
    ∃ δ : (ValueGroupWithZero M)ˣ, δ ^ p = γ := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have hVE : ValuativeExtension K₀ Kbar := w.2
  let := fixedIntermediateValuativeRel (K := K₀) M
  have : ValuativeExtension K₀ M :=
    valuativeExtension_of_intermediateField M
  obtain ⟨x, hx⟩ := valuation_surjective (K := M) (γ : ValueGroupWithZero M)
  let F : IntermediateField K₀ Kbar := K₀⟮x.1⟯
  let := fixedIntermediateValuativeRel (K := K₀) F
  have : ValuativeExtension K₀ F :=
    valuativeExtension_of_intermediateField F
  have : FiniteDimensional K₀ F :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₀) x.1).isIntegral
  let xF : F := ⟨x.1, mem_adjoin_simple_self K₀ x.1⟩
  have hxF0 : xF ≠ 0 := fun h0 ↦ γ.ne_zero (by
    have : x = 0 := Subtype.ext (congrArg (fun z : F ↦ (z : Kbar)) h0)
    rw [← hx, this, map_zero])
  have hFM : F ≤ M :=
    adjoin_simple_le_iff.mpr x.2
  let : Algebra F M :=
    RingHom.toAlgebra (IntermediateField.inclusion hFM).toRingHom
  have : ValuativeExtension F M := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  obtain ⟨δF, hδF⟩ :=
    exists_valueGroup_pth_root_of_finiteDimensional
      (K := K₀) (L := F)
      (valueGroup_example14_33Field_p_divisible k p)
      (Units.mk0 (valuation F xF)
        ((Valuation.ne_zero_iff _).mpr hxF0))
  let δ : (ValueGroupWithZero M)ˣ :=
    Units.map (mapValueGroupWithZero F M).toMonoidHom δF
  refine ⟨δ, Units.ext ?_⟩
  have hxM : algebraMap F M xF = x := Subtype.ext rfl
  have hδval : (δF : ValueGroupWithZero F) ^ p = valuation F xF := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hδF
  have := congrArg (mapValueGroupWithZero F M) hδval
  rw [map_pow, mapValueGroupWithZero_valuation, hxM, hx] at this
  simpa [δ, Units.val_pow_eq_pow_val] using this

/-- If `k` is algebraically closed, every intermediate field of the algebraic
closure has algebraically closed residue field. (Kuhlmann, Example 14.34) -/
theorem isAlgClosed_residueField_intermediate_example14_34
    [IsAlgClosed k] (M : IntermediateField K₀ Kbar) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) M
    IsAlgClosed 𝓀[M] := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have hVE : ValuativeExtension K₀ Kbar := w.2
  let := fixedIntermediateValuativeRel (K := K₀) M
  have : ValuativeExtension K₀ M :=
    valuativeExtension_of_intermediateField M
  have := isAlgClosed_residueField_example14_33Field k p
  have hsurj : Function.Surjective (algebraMap 𝓀[K₀] 𝓀[M]) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[M]) r
    let F : IntermediateField K₀ Kbar := K₀⟮x.1.1⟯
    let := fixedIntermediateValuativeRel (K := K₀) F
    have : ValuativeExtension K₀ F :=
      valuativeExtension_of_intermediateField F
    have : FiniteDimensional K₀ F :=
      adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := K₀) x.1.1).isIntegral
    have := finite_residueField_extension (K := K₀) (L := F)
    have hFM : F ≤ M := adjoin_simple_le_iff.mpr x.1.2
    let : Algebra F M :=
      RingHom.toAlgebra (IntermediateField.inclusion hFM).toRingHom
    have : ValuativeExtension F M := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
      rfl⟩
    let xF : 𝒪[F] := ⟨⟨x.1.1, mem_adjoin_simple_self K₀ x.1.1⟩, x.2⟩
    have hint : IsIntegral 𝓀[K₀] (IsLocalRing.residue 𝒪[F] xF) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
      (minpoly 𝓀[K₀] (IsLocalRing.residue 𝒪[F] xF)) (by
        rw [degree_eq_natDegree (minpoly.ne_zero hint)]
        exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[K₀] (IsLocalRing.residue 𝒪[F] xF) = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp
          (dvd_iff_isRoot.mpr hc)).resolve_left
            (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[K₀] (IsLocalRing.residue 𝒪[F] xF)
    rw [hmin] at hev
    have hresF : algebraMap 𝓀[K₀] 𝓀[F] c =
        IsLocalRing.residue 𝒪[F] xF :=
      (sub_eq_zero.mp (by simpa using hev)).symm
    have hxF : algebraMap F M (xF : F) = (x : M) := Subtype.ext rfl
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply 𝓀[K₀] 𝓀[F] 𝓀[M], hresF]
    exact IsLocalRing.ResidueField.map_residue
      (algebraMap 𝒪[F] 𝒪[M]) xF
  have hbij : Function.Bijective (algebraMap 𝓀[K₀] 𝓀[M]) :=
    ⟨RingHom.injective _, hsurj⟩
  exact IsAlgClosed.of_ringEquiv (k := 𝓀[K₀]) (k' := 𝓀[M])
    (RingEquiv.ofBijective (algebraMap 𝓀[K₀] 𝓀[M]) hbij)

/-- `dist(η, L) = dist(η, K) = 0⁻` (Kuhlmann, §14.9, Example 14.34). -/
theorem distanceOver_example14_34MaximalField_eq_distance :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    distanceOver (example14_34MaximalField k p) (example14_34Eta k p) =
      distance (K := K₀) (example14_34Eta k p) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  rw [distanceOver_example14_34MaximalField_eta,
    distance_example14_33Eta (example14_34Extension k p)
      example14_34Eta_pow]

/-- When `k` is algebraically closed, `L(η) / L` is immediate
(Kuhlmann, §14.9, Example 14.34). -/
theorem isImmediateAdjoinFixed_example14_34MaximalField_eta
    [IsAlgClosed k] :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    IsImmediateAdjoinFixed (K := K₀)
      (example14_34MaximalField k p) (example14_34Eta k p) := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have hVE : ValuativeExtension K₀ Kbar := w.2
  have := charP_example14_33Field k p
  let L := example14_34MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L Kbar
  let N : IntermediateField L Kbar := L⟮example14_34Eta k p⟯
  let := ValuativeRel.comap (algebraMap N Kbar)
  have : ValuativeExtension L N :=
    valuativeExtension_of_intermediateField (K := L) (L := Kbar) N
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic
        (R := L) (example14_34Eta k p)).isIntegral
  have hdiv := exists_valueGroup_pth_root_example14_34 (k := k) (p := p) L
  have := isAlgClosed_residueField_intermediate_example14_34
    (k := k) (p := p) L
  have hpi := isPurelyInseparable_example14_34MaximalField_eta (k := k) (p := p)
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : ExpChar L p := .prime hp.out
  change IsImmediate L N
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := N) γ
    obtain ⟨n, c, hc⟩ :=
      (isPurelyInseparable_iff_pow_mem L p).mp hpi x
    have hxp : x ^ p ^ n = algebraMap L N c := hc.symm
    have hc0 : valuation L c ≠ 0 := fun h0 ↦
      pow_ne_zero (p ^ n) hγ0 (by
        rw [← map_pow, hxp, ← mapValueGroupWithZero_valuation
          (A := L) (B := N), h0, map_zero])
    obtain ⟨δ, hδ⟩ := exists_units_pow_prime_pow hdiv n
      (Units.mk0 (valuation L c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le
      (pow_ne_zero n hp.out.ne_zero)).mp ?_⟩
    have h1 : mapValueGroupWithZero L N δ.1 ^ p ^ n =
        valuation N x ^ p ^ n := by
      rw [← map_pow, show δ.1 ^ p ^ n = valuation L c from
        congrArg Units.val hδ, mapValueGroupWithZero_valuation,
        ← hxp, map_pow]
    exact h1, fun y ↦ by
    have := finite_residueField_extension (K := L) (L := N)
    have hint : IsIntegral 𝓀[L] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[L] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[L] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp
          (dvd_iff_isRoot.mpr hc)).resolve_left
            (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[L] y
    rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

end ExampleField

end ValuativeRel

