/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaximalDefectless
public import ValuationTheory.Tame.FiniteInseparability
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Degree of inseparability of maximal immediate extensions (Kuhlmann, §14.2)

This file formalizes **Kuhlmann, Corollary 14.6**: for a valued field `(K, v)` of
characteristic `p > 0` and finite degree of inseparability `[K : K^p]`, a maximal
immediate extension `(M, v)` has finite degree of inseparability
`[M : M^p] = (vK : p vK) * [𝓀[K] : 𝓀[K]^p]`, and hence `[M : M^p] = [K : K^p]`
if and only if `(K, v)` is inseparably defectless.

## Main results

* `ValuativeRel.finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate`:
  a maximal immediate extension `M` of a valued field `K` with `[K : K^p] < ∞`
  also satisfies `[M : M^p] < ∞`.
* `ValuativeRel.finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate`:
  for such `M`, `[M : M^p] = (vK : p vK) * [𝓀[K] : 𝓀[K]^p]`.
* `ValuativeRel.corollary14_6`: `[M : M^p] = [K : K^p] ↔ IsInseparablyDefectless K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.6.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section ImmediateInvariants

variable {K M : Type u} [Field K] [Field M] [Algebra K M]
  [ValuativeRel K] [ValuativeRel M] [ValuativeExtension K M]

/-- Value-group isomorphism `(ValueGroupWithZero K)ˣ ≃* (ValueGroupWithZero M)ˣ`
for an immediate valuative extension `M / K`. -/
private noncomputable def valueGroupEquivOfIsImmediate
    (himm : IsImmediate K M) :
    (ValueGroupWithZero K)ˣ ≃* (ValueGroupWithZero M)ˣ := by
  let f : (ValueGroupWithZero K)ˣ →* (ValueGroupWithZero M)ˣ :=
    Units.map (mapValueGroupWithZero K M).toMonoidHom
  have hinj : Function.Injective f := fun a b h ↦
    Units.ext ((mapValueGroupWithZero_strictMono (A := K) (B := M)).injective
      (congrArg Units.val h))
  have hsurj : Function.Surjective f := fun u ↦ by
    obtain ⟨γ, hγ⟩ := himm.1 u.1
    have hγ0 : γ ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hγ, h0, map_zero])
    exact ⟨Units.mk0 γ hγ0, Units.ext hγ⟩
  exact MulEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Residue-field isomorphism `𝓀[K] ≃+* 𝓀[M]` for an immediate valuative extension
`M / K`. -/
private noncomputable def residueFieldEquivOfIsImmediate
    (himm : IsImmediate K M) : 𝓀[K] ≃+* 𝓀[M] :=
  RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[M])
    ⟨(algebraMap 𝓀[K] 𝓀[M]).injective, himm.2⟩

/-- An immediate extension preserves the value-group `p`-th power index `(vK : p vK)`.
(Kuhlmann, Corollary 14.6) -/
theorem pow_index_eq_of_isImmediate {p : ℕ} (himm : IsImmediate K M) :
    (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index =
      (powMonoidHom (α := (ValueGroupWithZero M)ˣ) p).range.index := by
  let e : (ValueGroupWithZero K)ˣ ≃* (ValueGroupWithZero M)ˣ :=
    valueGroupEquivOfIsImmediate himm
  rw [← Subgroup.index_map_equiv _ e]
  congr 1
  ext y
  simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
  refine ⟨fun ⟨_, ⟨a, ha⟩, hEq⟩ ↦ ⟨e a, by rw [← map_pow, ha]; exact hEq⟩,
    fun ⟨b, hb⟩ ↦ ⟨(e.symm b) ^ p, ⟨e.symm b, rfl⟩, by
      change e _ = _; rw [map_pow, e.apply_symm_apply, hb]⟩⟩

/-- An immediate extension preserves the residue-field degree of inseparability
`[𝓀[K] : 𝓀[K]^p]`. (Kuhlmann, Corollary 14.6) -/
theorem finrank_pthPowers_residueField_eq_of_isImmediate
    {p : ℕ} [Fact p.Prime] [CharP K p] (himm : IsImmediate K M) :
    haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    haveI := charP_residueField_of_charP (K := K) (p := p)
    haveI := charP_residueField_of_charP (K := M) (p := p)
    Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] = Module.finrank (pthPowers 𝓀[M] p) 𝓀[M] := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have := charP_residueField_of_charP (K := K) (p := p)
  have := charP_residueField_of_charP (K := M) (p := p)
  let e : 𝓀[K] ≃+* 𝓀[M] := residueFieldEquivOfIsImmediate himm
  let f : pthPowers 𝓀[K] p →+* pthPowers 𝓀[M] p :=
    (e.toRingHom.comp (algebraMap (pthPowers 𝓀[K] p) 𝓀[K])).codRestrict (pthPowers 𝓀[M] p)
      fun x ↦ by
        obtain ⟨y, hy⟩ := mem_pthPowers.mp x.2
        exact mem_pthPowers.mpr ⟨e y, by rw [← map_pow, hy]; rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := mem_pthPowers.mp hy
    refine ⟨⟨(e.symm z) ^ p, mem_pthPowers.mpr ⟨e.symm z, rfl⟩⟩, Subtype.ext ?_⟩
    change e ((e.symm z) ^ p) = z ^ p
    rw [map_pow, e.apply_symm_apply]
  let eBase : pthPowers 𝓀[K] p ≃+* pthPowers 𝓀[M] p := RingEquiv.ofBijective f hf_bij
  exact Algebra.finrank_eq_of_equiv_equiv eBase e (RingHom.ext fun _ ↦ rfl)

end ImmediateInvariants

section Corollary14_6

/-- An inseparably defectless valued field of characteristic `p > 0` whose invariants
`(vM : p vM)` and `[𝓀[M] : 𝓀[M]^p]` are finite has finite degree of inseparability. -/
private theorem finiteDimensional_pthPowers_of_isInseparablyDefectless
    {M : Type u} [Field M] [ValuativeRel M] {p : ℕ} [Fact p.Prime] [CharP M p]
    (hdef : IsInseparablyDefectless M)
    (he_pos : 0 < (powMonoidHom (α := (ValueGroupWithZero M)ˣ) p).range.index)
    (hf_pos : haveI := charP_residueField_of_charP (K := M) (p := p)
      0 < Module.finrank (pthPowers 𝓀[M] p) 𝓀[M]) :
    FiniteDimensional (pthPowers M p) M := by
  let := pthPowersValuativeRel M p
  have := valuativeExtension_pthPowers (K := M) (p := p)
  have := charP_residueField_of_charP (K := M) (p := p)
  have heM : ramificationIdx (pthPowers M p) M =
      (powMonoidHom (α := (ValueGroupWithZero M)ˣ) p).range.index :=
    ramificationIdx_pthPowers_eq_pow_index (K := M) (p := p)
  have hfM : inertiaDeg (pthPowers M p) M = Module.finrank (pthPowers 𝓀[M] p) 𝓀[M] :=
    inertiaDeg_pthPowers_eq_finrank_pthPowers (K := M) (p := p)
  set N := ramificationIdx (pthPowers M p) M * inertiaDeg (pthPowers M p) M
  have hbound : ∀ (E : IntermediateField (pthPowers M p) M)
      [FiniteDimensional (pthPowers M p) E],
      Module.finrank (pthPowers M p) E ≤ N := by
    intro E _
    let := pthPowersIntermediateValuativeRel E
    have := valuativeExtension_pthPowersIntermediate E
    have : ValuativeExtension E M := ValuativeExtension.of_comap _ _
    have : IsPurelyInseparable (pthPowers M p) E :=
      isPurelyInseparable_pthPowersIntermediate E
    have hEdef : IsDefectlessIn (pthPowers M p) E :=
      hdef.isDefectlessOverPthPowers E
    have hEeq : ramificationIdx (pthPowers M p) E * inertiaDeg (pthPowers M p) E =
        Module.finrank (pthPowers M p) E :=
      (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
        (K := pthPowers M p) (L := E)).mp hEdef
    have hmul_e : ramificationIdx (pthPowers M p) E * ramificationIdx E M =
        ramificationIdx (pthPowers M p) M :=
      ramificationIdx_mul_ramificationIdx (K := pthPowers M p) (F := E) (L := M)
    have hmul_f : inertiaDeg (pthPowers M p) E * inertiaDeg E M =
        inertiaDeg (pthPowers M p) M :=
      inertiaDeg_mul_inertiaDeg (K := pthPowers M p) (F := E) (L := M)
    have he_le : ramificationIdx (pthPowers M p) E ≤ ramificationIdx (pthPowers M p) M :=
      Nat.le_of_dvd (by rw [heM]; exact he_pos) ⟨ramificationIdx E M, hmul_e.symm⟩
    have hf_le : inertiaDeg (pthPowers M p) E ≤ inertiaDeg (pthPowers M p) M :=
      Nat.le_of_dvd (by rw [hfM]; exact hf_pos) ⟨inertiaDeg E M, hmul_f.symm⟩
    rw [← hEeq]
    exact Nat.mul_le_mul he_le hf_le
  have hrank : Module.rank (pthPowers M p) M ≤ N := by
    refine rank_le fun s hs ↦ ?_
    have : Finite (s : Set M) := s.finite_toSet.to_subtype
    let E : IntermediateField (pthPowers M p) M :=
      IntermediateField.adjoin (pthPowers M p) (s : Set M)
    have : FiniteDimensional (pthPowers M p) E :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    let f : s → E := fun i ↦
      ⟨i.1, IntermediateField.subset_adjoin (pthPowers M p) (s : Set M) i.2⟩
    have hli : LinearIndependent (pthPowers M p) f :=
      LinearIndependent.of_comp E.val.toLinearMap hs
    have hcard : s.card ≤ Module.finrank (pthPowers M p) E := by
      simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
    exact hcard.trans (hbound E)
  let b := Module.Basis.ofVectorSpace (pthPowers M p) M
  have : Finite _ := b.finite_index_of_rank_lt_aleph0
    (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact Module.Finite.of_basis b

variable {K M : Type u} [Field K] [Field M] [Algebra K M]
  [ValuativeRel K] [ValuativeRel M] [ValuativeExtension K M]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A maximal immediate extension of a valued field of characteristic `p > 0`
and finite degree of inseparability also has finite degree of inseparability.
(Kuhlmann, Corollary 14.6) -/
theorem finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate
    [FiniteDimensional (pthPowers K p) K]
    (himm : IsImmediate K M) (hmax : IsMaximalField M) :
    haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    FiniteDimensional (pthPowers M p) M := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  let := pthPowersValuativeRel K p
  have := valuativeExtension_pthPowers (K := K) (p := p)
  have := charP_residueField_of_charP (K := K) (p := p)
  have := charP_residueField_of_charP (K := M) (p := p)
  have heK : 0 < (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index := by
    rw [← ramificationIdx_pthPowers_eq_pow_index (K := K) (p := p)]
    exact Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := pthPowers K p) (L := K))
  have hfK : 0 < Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] := by
    rw [← inertiaDeg_pthPowers_eq_finrank_pthPowers (K := K) (p := p)]
    exact inertiaDeg_pos (K := pthPowers K p) (L := K)
  have heM : 0 < (powMonoidHom (α := (ValueGroupWithZero M)ˣ) p).range.index := by
    rwa [← pow_index_eq_of_isImmediate (K := K) (M := M) (p := p) himm]
  have hfM : 0 < Module.finrank (pthPowers 𝓀[M] p) 𝓀[M] := by
    rwa [← finrank_pthPowers_residueField_eq_of_isImmediate (K := K) (M := M) (p := p) himm]
  exact finiteDimensional_pthPowers_of_isInseparablyDefectless
    hmax.isInseparablyDefectless heM hfM

/-- For a maximal immediate extension `M` of a valued field `K` of characteristic
`p > 0` and finite degree of inseparability,
`[M : M^p] = (vK : p vK) * [𝓀[K] : 𝓀[K]^p]`. (Kuhlmann, Corollary 14.6) -/
theorem finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate
    [FiniteDimensional (pthPowers K p) K]
    (himm : IsImmediate K M) (hmax : IsMaximalField M) :
    haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    haveI := charP_residueField_of_charP (K := K) (p := p)
    Module.finrank (pthPowers M p) M =
      (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index *
        Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have : FiniteDimensional (pthPowers M p) M :=
    finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate himm hmax
  have := charP_residueField_of_charP (K := K) (p := p)
  have := charP_residueField_of_charP (K := M) (p := p)
  have hM := (isInseparablyDefectless_iff_finrank_pthPowers_eq (K := M) (p := p)).mp
    hmax.isInseparablyDefectless
  rw [hM, ← pow_index_eq_of_isImmediate (K := K) (M := M) (p := p) himm,
    ← finrank_pthPowers_residueField_eq_of_isImmediate (K := K) (M := M) (p := p) himm]

/-- **Kuhlmann, Corollary 14.6**: a given maximal immediate extension `M` of a
valued field `(K, v)` of characteristic `p > 0` and finite degree of
inseparability has the same degree of inseparability as `K` if and only if
`(K, v)` is inseparably defectless. -/
theorem corollary14_6 [FiniteDimensional (pthPowers K p) K]
    (himm : IsImmediate K M) (hmax : IsMaximalField M) :
    haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    Module.finrank (pthPowers M p) M = Module.finrank (pthPowers K p) K ↔
      IsInseparablyDefectless K := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have := charP_residueField_of_charP (K := K) (p := p)
  rw [finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate himm hmax,
    isInseparablyDefectless_iff_finrank_pthPowers_eq (K := K) (p := p), eq_comm]

end Corollary14_6

end ValuativeRel

end
