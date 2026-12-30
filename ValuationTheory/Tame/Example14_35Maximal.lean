/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35Eta
public import ValuationTheory.Tame.Example14_34Prop1418
public import ValuationTheory.Tame.Example14_34Immediate
public import ValuationTheory.Tame.ArtinSchreierNoDependent
public import Mathlib.Order.Zorn

/-!
# Example 14.35: maximal field `L` preserving `dist(η, ·) = 0⁻` (Kuhlmann, §14.9)

Starting from the Example 14.35 base field `K = example14_35Field k p` (which is
already henselian with divisible value group and, when `k` is algebraically closed,
algebraically closed residue field), we apply Zorn's lemma to obtain a maximal
separable algebraic extension `L` of `K` preserving `dist(η, L) = 0⁻`.

We show that `L` is henselian, has divisible value group, and (when `k` is
algebraically closed) has algebraically closed residue field, is `IsPurelyWildField`,
and admits no independent Artin–Schreier defect extension (both in the fixed-valuation
form and in the standard henselian form `HasNoIndependentArtinSchreierDefect`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section MaximalField

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_35Field k p
local notation "Kbar" => AlgebraicClosure (example14_35Field k p)

/-- Admissible separable algebraic extensions of `K = example14_35Field k p`
preserving `dist(η, ·) = 0⁻` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
def example14_35Admissible (M : IntermediateField K₀ Kbar) : Prop :=
  letI := example14_35FieldValuativeRel k p
  haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
  letI := absoluteValuativeRel K₀
  Algebra.IsSeparable K₀ M ∧
    ∀ ζ : M, (1 : ValueGroupWithZero Kbar) <
      valuation Kbar (example14_35Eta k p - ζ.1)

/-- `K₀` itself (as `⊥`) is admissible (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Admissible_bot :
    example14_35Admissible (k := k) (p := p) ⊥ := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  refine ⟨⟨fun x ↦ ?_⟩, fun ζ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp x.2
    have hb_sep : IsSeparable K₀ b := Algebra.IsSeparable.isSeparable K₀ b
    refine hb_sep.of_dvd (minpoly.dvd K₀ x ?_)
    have hxb : x = (Algebra.ofId K₀ (⊥ : IntermediateField K₀ Kbar)) b :=
      Subtype.ext hb.symm
    rw [hxb, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp ζ.2
    rw [← hb]
    exact one_lt_valuation_sub_example14_35Eta b

private noncomputable def example14_35_chainUnionField
    (c : Set (IntermediateField K₀ Kbar)) (hc : IsChain (· ≤ ·) c)
    {M₀ : IntermediateField K₀ Kbar} (hM₀ : M₀ ∈ c) :
    IntermediateField K₀ Kbar where
  carrier := ⋃ M ∈ c, (M : Set Kbar)
  mul_mem' := by
    rintro x y hx hy
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, hM₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨M₂, hM₂, hy₂⟩
    rcases hc.total hM₁ hM₂ with h | h
    · exact Set.mem_iUnion₂.mpr ⟨M₂, hM₂, M₂.mul_mem (h hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨M₁, hM₁, M₁.mul_mem hx₁ (h hy₂)⟩
  add_mem' := by
    rintro x y hx hy
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, hM₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨M₂, hM₂, hy₂⟩
    rcases hc.total hM₁ hM₂ with h | h
    · exact Set.mem_iUnion₂.mpr ⟨M₂, hM₂, M₂.add_mem (h hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨M₁, hM₁, M₁.add_mem hx₁ (h hy₂)⟩
  algebraMap_mem' a := Set.mem_iUnion₂.mpr ⟨M₀, hM₀, M₀.algebraMap_mem a⟩
  inv_mem' := by
    rintro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨M, hM, hxM⟩
    exact Set.mem_iUnion₂.mpr ⟨M, hM, M.inv_mem hxM⟩

/-- Zorn's lemma yields a maximal admissible extension `L` of `K`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem exists_maximal_example14_35Admissible :
    ∃ L : IntermediateField K₀ Kbar,
      Maximal (example14_35Admissible (k := k) (p := p)) L := by
  have hchain : ∀ c : Set (IntermediateField K₀ Kbar),
      c ⊆ {M | example14_35Admissible (k := k) (p := p) M} →
      IsChain (· ≤ ·) c → ∀ M₀ ∈ c,
        ∃ ub ∈ {M | example14_35Admissible (k := k) (p := p) M},
          ∀ M ∈ c, M ≤ ub := by
    intro c hcsub hc M₀ hM₀
    refine ⟨example14_35_chainUnionField c hc hM₀, ?_,
      fun M hM _ hx ↦ Set.mem_iUnion₂.mpr ⟨M, hM, hx⟩⟩
    let := example14_35FieldValuativeRel k p
    have := isHenselian_example14_35Field k p
    let := absoluteValuativeRel K₀
    refine ⟨⟨fun x ↦ ?_⟩, fun ζ ↦ ?_⟩
    · rcases Set.mem_iUnion₂.mp x.2 with ⟨M, hM, hxM⟩
      have := (hcsub hM).1; let y : M := ⟨x.1, hxM⟩
      have hy : IsSeparable K₀ y := Algebra.IsSeparable.isSeparable (F := K₀) (K := M) y
      refine hy.of_dvd (minpoly.dvd K₀ x ?_)
      have haeval : aeval y (minpoly K₀ y) = 0 := minpoly.aeval K₀ y
      apply Subtype.ext
      change (example14_35_chainUnionField c hc hM₀).val (aeval x (minpoly K₀ y)) = 0
      rw [← Polynomial.aeval_algHom_apply (example14_35_chainUnionField c hc hM₀).val x]
      change aeval (y : Kbar) (minpoly K₀ y) = 0; simp [haeval]
    · rcases Set.mem_iUnion₂.mp ζ.2 with ⟨M, hM, hxM⟩
      exact (hcsub hM).2 ⟨ζ.1, hxM⟩
  obtain ⟨L, -, hL⟩ := zorn_le_nonempty₀
    {M | example14_35Admissible (k := k) (p := p) M} hchain
    ⊥ (example14_35Admissible_bot (k := k) (p := p))
  exact ⟨L, hL⟩

/-- A chosen maximal admissible separable extension `L` of `K = example14_35Field k p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35MaximalField (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : IntermediateField
      (example14_35Field k p)
      (AlgebraicClosure (example14_35Field k p)) :=
  Classical.choose (exists_maximal_example14_35Admissible (k := k) (p := p))

/-- `example14_35MaximalField k p` is maximal among admissible extensions.
(Kuhlmann, Example 14.35) -/
theorem example14_35MaximalField_maximal :
    Maximal (example14_35Admissible (k := k) (p := p))
      (example14_35MaximalField k p) :=
  Classical.choose_spec (exists_maximal_example14_35Admissible (k := k) (p := p))

/-- `example14_35MaximalField k p` is admissible. (Kuhlmann, Example 14.35) -/
theorem example14_35MaximalField_admissible :
    example14_35Admissible (k := k) (p := p) (example14_35MaximalField k p) :=
  (example14_35MaximalField_maximal (k := k) (p := p)).prop

/-- `L / K` is separable algebraic (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isSeparable_example14_35MaximalField :
    Algebra.IsSeparable K₀ (example14_35MaximalField k p) :=
  (example14_35MaximalField_admissible (k := k) (p := p)).1

/-- `η ∉ L` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_mem_example14_35MaximalField_eta :
    example14_35Eta k p ∉ example14_35MaximalField k p := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  intro h
  have := (example14_35MaximalField_admissible (k := k) (p := p)).2 ⟨_, h⟩
  simp at this

/-- `distanceOver L η = LowerSet.Iic 1`, encoding `dist(η, L) = 0⁻`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem distanceOver_example14_35MaximalField_eta :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    distanceOver (example14_35MaximalField k p) (example14_35Eta k p) =
      LowerSet.Iic 1 := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  refine le_antisymm ?_ ?_
  · intro γ hγ
    have hK : γ ∈ distance (K := K₀) (example14_35Eta k p) := by
      intro b
      exact hγ ⟨algebraMap K₀ Kbar b,
        (example14_35MaximalField k p).algebraMap_mem b⟩
    have hdist : distance (K := K₀) (example14_35Eta k p) = LowerSet.Iic 1 :=
      distance_example14_35Eta
    rwa [hdist] at hK
  · intro γ hγ ζ
    exact hγ.trans
      ((example14_35MaximalField_admissible (k := k) (p := p)).2 ζ).le

/-- `L(η) / L` is purely inseparable (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyInseparable_example14_35MaximalField_eta :
    IsPurelyInseparable (example14_35MaximalField k p)
      (example14_35MaximalField k p)⟮example14_35Eta k p⟯ := by
  let L := example14_35MaximalField k p
  have := charP_example14_35Field k p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : ExpChar L p := .prime hp.out
  rw [isPurelyInseparable_iff_pow_mem L p]
  intro z
  let S : IntermediateField L Kbar :=
    { carrier := {x | x ^ p ∈ L}
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, mul_pow]; exact mul_mem hx hy
      one_mem' := by simp
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, add_pow_char]; exact add_mem hx hy
      zero_mem' := by simp [zero_pow hp.out.ne_zero]
      inv_mem' := fun _ hx ↦ by simp only [Set.mem_ofPred_eq, inv_pow]; exact inv_mem hx
      algebraMap_mem' := fun c ↦ by simp only [Set.mem_ofPred_eq]; exact pow_mem c.2 p }
  have hle : (L⟮example14_35Eta k p⟯ : IntermediateField L Kbar) ≤ S :=
    adjoin_simple_le_iff.mpr (by
      change example14_35Eta k p ^ p ∈ L; rw [example14_35Eta_pow]; exact L.algebraMap_mem _)
  exact ⟨1, ⟨z.1 ^ p, hle z.2⟩, Subtype.ext (by simp)⟩

/-- Any intermediate field `M` of `Kbar / K₀` is henselian
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isHenselian_intermediate_example14_35 (M : IntermediateField K₀ Kbar) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) M
    IsHenselian M := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  let := fixedIntermediateValuativeRel (K := K₀) M
  have : ValuativeExtension K₀ M := valuativeExtension_of_intermediateField M
  exact IsHenselian.of_algebraic (K := K₀) (L := M)

/-- `L` is henselian (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isHenselian_example14_35MaximalField :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    IsHenselian (example14_35MaximalField k p) :=
  isHenselian_intermediate_example14_35 (example14_35MaximalField k p)

/-- The value group of any intermediate field `M` of `Kbar / K₀` is divisible
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valueGroup_intermediate_example14_35_divisible (M : IntermediateField K₀ Kbar) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) M
    ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero M)ˣ,
      ∃ δ : (ValueGroupWithZero M)ˣ, δ ^ n = γ := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; have := absoluteValuativeExtension K₀
  let := fixedIntermediateValuativeRel (K := K₀) M
  have : ValuativeExtension K₀ M := valuativeExtension_of_intermediateField M
  intro n hn γ
  obtain ⟨x, hx⟩ := valuation_surjective (K := M) (γ : ValueGroupWithZero M)
  let E : IntermediateField K₀ Kbar := K₀⟮x.1⟯
  let := fixedIntermediateValuativeRel (K := K₀) E
  have : ValuativeExtension K₀ E := valuativeExtension_of_intermediateField E
  have : FiniteDimensional K₀ E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K₀) x.1).isIntegral
  let xE : E := ⟨x.1, mem_adjoin_simple_self K₀ x.1⟩
  have hxE0 : xE ≠ 0 := fun h0 ↦ γ.ne_zero (by
    have : x = 0 := Subtype.ext (congrArg (fun z : E ↦ (z : Kbar)) h0)
    rw [← hx, this, map_zero])
  have hEM : E ≤ M := adjoin_simple_le_iff.mpr x.2
  let : Algebra E M := RingHom.toAlgebra (IntermediateField.inclusion hEM).toRingHom
  have : ValuativeExtension E M := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  let γE : (ValueGroupWithZero E)ˣ :=
    Units.mk0 (valuation E xE) ((Valuation.ne_zero_iff _).mpr hxE0)
  have : Finite (valueGroupQuotient K₀ E) := finite_valueGroup_quotient (K := K₀) (L := E)
  let q : valueGroupQuotient K₀ E := QuotientGroup.mk γE
  let e : ℕ := orderOf q; have he_pos : 0 < e := orderOf_pos q
  have hqe : q ^ e = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqe
  obtain ⟨δ0, hδ0⟩ := hqe
  obtain ⟨δ1, hδ1⟩ :=
    valueGroup_example14_35Field_divisible k p (n * e) (Nat.mul_pos hn he_pos) δ0
  let δE : (ValueGroupWithZero E)ˣ := Units.map (mapValueGroupWithZero K₀ E).toMonoidHom δ1
  have hδE : δE ^ n = γE := by
    have hpow : (δE ^ n / γE) ^ e = 1 := by
      have hmapδ0 : Units.map (mapValueGroupWithZero K₀ E).toMonoidHom δ0 = γE ^ e := hδ0
      rw [div_pow, ← pow_mul]; dsimp only [δE]; rw [← map_pow, hδ1, hmapδ0]; simp
    exact div_eq_one.mp (units_eq_one_of_pow_eq_one he_pos.ne' hpow)
  let δ : (ValueGroupWithZero M)ˣ := Units.map (mapValueGroupWithZero E M).toMonoidHom δE
  refine ⟨δ, Units.ext ?_⟩
  have hxM : algebraMap E M xE = x := Subtype.ext rfl
  have hδval : (δE : ValueGroupWithZero E) ^ n = valuation E xE := by
    simpa [γE, Units.val_pow_eq_pow_val] using congrArg Units.val hδE
  have := congrArg (mapValueGroupWithZero E M) hδval
  rw [map_pow, mapValueGroupWithZero_valuation, hxM, hx] at this
  simpa [δ, Units.val_pow_eq_pow_val] using this

/-- The value group of `L` is divisible (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valueGroup_example14_35MaximalField_divisible :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero (example14_35MaximalField k p))ˣ,
      ∃ δ : (ValueGroupWithZero (example14_35MaximalField k p))ˣ, δ ^ n = γ :=
  valueGroup_intermediate_example14_35_divisible (example14_35MaximalField k p)

/-- When `k` is algebraically closed, the residue field of any intermediate field `M`
of `Kbar / K₀` is algebraically closed (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_intermediate_example14_35 [IsAlgClosed k]
    (M : IntermediateField K₀ Kbar) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) M
    IsAlgClosed 𝓀[M] := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; have := absoluteValuativeExtension K₀
  let := fixedIntermediateValuativeRel (K := K₀) M
  have : ValuativeExtension K₀ M := valuativeExtension_of_intermediateField M
  have := isAlgClosed_residueField_example14_35Field k p
  have hsurj : Function.Surjective (algebraMap 𝓀[K₀] 𝓀[M]) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[M]) r
    let F : IntermediateField K₀ Kbar := K₀⟮x.1.1⟯
    let := fixedIntermediateValuativeRel (K := K₀) F
    have : ValuativeExtension K₀ F := valuativeExtension_of_intermediateField F
    have : FiniteDimensional K₀ F :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K₀) x.1.1).isIntegral
    have : Module.Finite 𝓀[K₀] 𝓀[F] := finite_residueField_extension (K := K₀) (L := F)
    have : Algebra.IsAlgebraic 𝓀[K₀] 𝓀[F] :=
      Algebra.IsAlgebraic.of_finite 𝓀[K₀] 𝓀[F]
    have hFM : F ≤ M := adjoin_simple_le_iff.mpr x.1.2
    let : Algebra F M := RingHom.toAlgebra (IntermediateField.inclusion hFM).toRingHom
    have : ValuativeExtension F M := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let xF : 𝒪[F] := ⟨⟨x.1.1, mem_adjoin_simple_self K₀ x.1.1⟩, x.2⟩
    obtain ⟨c, hc⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝓀[K₀]) (K := 𝓀[F])).2
        (IsLocalRing.residue 𝒪[F] xF)
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply 𝓀[K₀] 𝓀[F] 𝓀[M], hc]
    exact IsLocalRing.ResidueField.map_residue (algebraMap 𝒪[F] 𝒪[M]) xF
  exact IsAlgClosed.of_ringEquiv (k := 𝓀[K₀]) (k' := 𝓀[M])
    (RingEquiv.ofBijective (algebraMap 𝓀[K₀] 𝓀[M]) ⟨RingHom.injective _, hsurj⟩)

/-- When `k` is algebraically closed, the residue field of `L` is algebraically closed
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_example14_35MaximalField [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    IsAlgClosed 𝓀[example14_35MaximalField k p] :=
  isAlgClosed_residueField_intermediate_example14_35 (example14_35MaximalField k p)

/-- When `k` is algebraically closed, any intermediate field `M` of `Kbar / K₀` is
equal to its absolute ramification field (`IsPurelyWildField`)
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_intermediate_example14_35 [IsAlgClosed k]
    (M : IntermediateField K₀ Kbar) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) M
    haveI : IsHenselian M := isHenselian_intermediate_example14_35 M
    IsPurelyWildField M := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  let := fixedIntermediateValuativeRel (K := K₀) M
  have := isHenselian_intermediate_example14_35 M
  exact isPurelyWildField_of_divisible_of_isAlgClosed
    (valueGroup_intermediate_example14_35_divisible M)
    (isAlgClosed_residueField_intermediate_example14_35 M)

/-- When `k` is algebraically closed, `L` is equal to its absolute ramification field
(`IsPurelyWildField`) (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_example14_35MaximalField [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    haveI : IsHenselian (example14_35MaximalField k p) :=
      isHenselian_example14_35MaximalField (k := k) (p := p)
    IsPurelyWildField (example14_35MaximalField k p) :=
  isPurelyWildField_intermediate_example14_35 (example14_35MaximalField k p)

/-- Adjoin an element `ϑ ∈ Kbar` to an intermediate field `M` as an intermediate field
of `Kbar / K₀`. (Kuhlmann, Example 14.35) -/
noncomputable def example14_35Adjoin (M : IntermediateField K₀ Kbar) (ϑ : Kbar) :
    IntermediateField K₀ Kbar :=
  (M⟮ϑ⟯ : IntermediateField M Kbar).restrictScalars K₀

/-- `L` admits no independent Artin–Schreier defect extension in the fixed-valuation
form (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem hasNoIndependentFixed_example14_35MaximalField :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    HasNoIndependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_35MaximalField k p) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; have := absoluteValuativeExtension K₀
  have := charP_example14_35Field k p
  intro a ϑ hϑ hmem himm hind
  let L := example14_35MaximalField k p
  let N := example14_35Adjoin L ϑ
  have hLN : L ≤ N :=
    fun _ hx ↦ (L⟮ϑ⟯ : IntermediateField L Kbar).algebraMap_mem ⟨_, hx⟩
  have hNL : ¬ N ≤ L := fun h ↦ hmem (h (mem_adjoin_simple_self L ϑ))
  have hdist := (example14_35MaximalField_admissible (k := k) (p := p)).2
  have hadm : example14_35Admissible (k := k) (p := p) N := by
    refine ⟨?_, fun ζ ↦ ?_⟩
    · have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
      have : Algebra.IsSeparable L (L⟮ϑ⟯ : IntermediateField L Kbar) :=
        (isGalois_adjoin_artinSchreier hϑ).to_isSeparable
      have : Algebra.IsSeparable K₀ L := (example14_35MaximalField_admissible (k := k) (p := p)).1
      have : Algebra.IsSeparable K₀ (L⟮ϑ⟯ : IntermediateField L Kbar) :=
        Algebra.IsSeparable.trans K₀ L _
      exact ⟨fun x ↦ Algebra.IsSeparable.isSeparable K₀
        (⟨x.1, x.2⟩ : (L⟮ϑ⟯ : IntermediateField L Kbar))⟩
    · by_cases hζL : ζ.1 ∈ L
      · exact hdist ⟨ζ.1, hζL⟩
      · have hnot : ¬ ApproxEquivOver L ζ.1 (example14_35Eta k p) :=
          not_approxEquivOver_purelyInseparable_of_independent (K := K₀) (p := p) L
            (isHenselian_example14_35MaximalField (k := k) (p := p)) hϑ hmem himm hind
            ζ.2 hζL (isPurelyInseparable_example14_35MaximalField_eta (k := k) (p := p))
        by_contra hgt
        have hle : valuation Kbar (ζ.1 - example14_35Eta k p) ≤ 1 := by
          rwa [Valuation.map_sub_swap, not_lt] at hgt
        have hval (b : L) :
            valuation Kbar (ζ.1 - b.1) = valuation Kbar (example14_35Eta k p - b.1) := by
          rw [show ζ.1 - b.1 = (ζ.1 - example14_35Eta k p) + (example14_35Eta k p - b.1) by ring]
          exact Valuation.map_add_eq_of_lt_right (valuation Kbar) (hle.trans_lt (hdist b))
        exact hnot ⟨fun b ↦ by rw [hval b]; exact hle.trans (hdist b).le,
          fun b ↦ by rw [hval b]; exact hle.trans_lt (hdist b)⟩
  exact hNL ((example14_35MaximalField_maximal (k := k) (p := p)).2 hadm hLN)

/-- `L` admits no independent Artin–Schreier defect extension
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem hasNoIndependent_example14_35MaximalField :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    haveI : IsHenselian (example14_35MaximalField k p) :=
      isHenselian_example14_35MaximalField (k := k) (p := p)
    haveI : CharP (example14_35MaximalField k p) p :=
      haveI := charP_example14_35Field k p
      charP_of_injective_algebraMap (algebraMap K₀ _).injective p
    HasNoIndependentArtinSchreierDefect (example14_35MaximalField k p) p := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; have := absoluteValuativeExtension K₀
  let L := example14_35MaximalField k p; let := fixedIntermediateValuativeRel (K := K₀) L
  have hH : IsHenselian L := isHenselian_example14_35MaximalField (k := k) (p := p)
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L Kbar
  intro a ϑ hϑ hmem himm hind
  let e := intermediateAlgClosureEquiv (K := K₀) L; let ϑ' : Kbar := e ϑ
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap L Kbar a := by
    change e ϑ ^ p - e ϑ = algebraMap L Kbar a
    rw [← map_pow, ← map_sub, hϑ, e.commutes]
  have hmem' : ϑ' ∉ L := fun h ↦ hmem ((mem_bot_algClosureEquiv_iff (K := K₀) L).mpr h)
  have himm' : IsImmediateAdjoinFixed (K := K₀) L ϑ' := by
    refine isImmediateAdjoinFixed_of_isImmediateIn (K := K₀) L hH ?_
    change IsImmediateIn L L⟮e.symm (e ϑ)⟯; rwa [e.symm_apply_apply]
  have hind' : IsIndependentArtinSchreierDefectFixedOver (K := K₀) p L ϑ' := by
    intro ⟨η', hη'mem, hη'pow, hη'imm, hη'approx⟩
    refine hind ⟨e.symm η', fun h ↦ hη'mem (by
        have h1 := (mem_bot_algClosureEquiv_iff (K := K₀) L).mp h
        rwa [e.apply_symm_apply] at h1),
      ⟨⟨η' ^ p, hη'pow⟩,
        e.injective (by rw [e.commutes, map_pow, e.apply_symm_apply]; rfl)⟩,
      isImmediateIn_of_isImmediateAdjoinFixed (K := K₀) L hH hη'imm, ?_⟩
    let := intermediateAlgClosureValuativeRel (K := K₀) L
    have hfix : ApproxEquiv (K := L) ϑ (e.symm η') := by
      have h1 :=
        (approxEquiv_algClosureEquiv_iff (K := K₀) L (ϑ := ϑ') (η := η')).mpr hη'approx
      change ApproxEquiv (K := L) (e.symm (e ϑ)) (e.symm η') at h1
      rwa [e.symm_apply_apply] at h1
    exact (approxEquiv_iff_absolute_of_henselian (K := K₀) L).mp hfix
  exact hasNoIndependentFixed_example14_35MaximalField (k := k) (p := p)
    a ϑ' hϑ' hmem' himm' hind'

end MaximalField

end ValuativeRel
