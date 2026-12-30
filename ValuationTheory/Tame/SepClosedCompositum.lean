/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ImmediateCompositumDefectless
public import ValuationTheory.Tame.SeparablyTame
public import ValuationTheory.Tame.DefectlessCompositum

/-!
# Separable closedness in an immediate compositum
(Kuhlmann, §14.6, Lemma 14.26)

If `K₀` is separable-algebraically maximal, a maximal immediate
algebraic extension `N/K₀` is purely inseparable. After adjoining a
finite defectless extension `K/K₀`, the compositum `N.K` is immediate
over `K` and `K` is separable-algebraically closed in `N.K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Lemma 14.26 and Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension Polynomial

universe u

namespace ValuativeRel

variable {K0 : Type u} [Field K0] [ValuativeRel K0] [IsHenselian K0]

local notation "K̃" => AlgebraicClosure K0

/-- Immediate algebraic extensions of a separable-algebraically maximal
field are purely inseparable. (Kuhlmann, Lemma 14.26) -/
theorem isPurelyInseparable_of_isImmediate_of_sepMax
    (hmax : IsSeparableAlgebraicallyMaximal K0)
    {L : IntermediateField K0 K̃}
    (himm : IsImmediateIntermediate (K := K0) L) :
    IsPurelyInseparable K0 L := by
  by_contra hpi
  have hsepcl : separableClosure K0 L ≠ ⊥ := by
    intro hbot
    exact hpi ((separableClosure.eq_bot_iff (F := K0)
      (E := L)).mp hbot)
  obtain ⟨x, hx, hxbot⟩ :=
    IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hsepcl)
  have hxsepL : IsSeparable K0 x := mem_separableClosure_iff.mp hx
  have hxsep : IsSeparable K0 (x : K̃) := by
    change (minpoly K0 ((algebraMap L K̃) x)).Separable
    rwa [minpoly.algebraMap_eq (algebraMap L K̃).injective]
  let E : IntermediateField K0 K̃ := K0⟮(x : K̃)⟯
  have hEL : E ≤ L := adjoin_simple_le_iff.mpr x.2
  have himmE : IsImmediateIntermediate (K := K0) E :=
    isImmediateIntermediate_of_le hEL himm
  have hEsep : E ≤ separableClosure K0 K̃ :=
    adjoin_simple_le_iff.mpr hxsep
  have hEbot : E = ⊥ := hmax E hEsep himmE
  have hxbot' : (x : K̃) ∈ (⊥ : IntermediateField K0 K̃) :=
    hEbot ▸ mem_adjoin_simple_self K0 (x : K̃)
  obtain ⟨c, hc⟩ := mem_bot.mp hxbot'
  exact hxbot (mem_bot.mpr ⟨c, Subtype.ext hc⟩)

/-- A maximal immediate algebraic extension of a
separable-algebraically maximal field is purely inseparable. (Kuhlmann, Lemma 14.26) -/
theorem isPurelyInseparable_of_maximal_isImmediate
    (hmax : IsSeparableAlgebraicallyMaximal K0)
    {N : IntermediateField K0 K̃}
    (hN : Maximal (IsImmediateIntermediate (K := K0)) N) :
    IsPurelyInseparable K0 N :=
  isPurelyInseparable_of_isImmediate_of_sepMax hmax hN.prop

omit [ValuativeRel K0] [IsHenselian K0] in
/-- Adjoining a purely inseparable extension yields a purely
inseparable extension of the second field. (Kuhlmann, Lemma 14.26) -/
theorem isPurelyInseparable_extendScalars_sup
    (N K : IntermediateField K0 K̃) [FiniteDimensional K0 K]
    (hN : IsPurelyInseparable K0 N) :
    IsPurelyInseparable K
      (extendScalars (le_sup_right : K ≤ N ⊔ K)) := by
  let q := ringExpChar K0
  have : ExpChar K0 q := inferInstance
  have : ExpChar K q :=
    expChar_of_injective_algebraMap (algebraMap K0 K).injective q
  rw [isPurelyInseparable_iff_pow_mem K q]
  intro y
  obtain ⟨c, hc⟩ := exists_sum_basis_of_mem_sup N K y.2
  have hn : ∀ i, ∃ n : ℕ, ∃ a : K0,
      (c i : K̃) ^ q ^ n = algebraMap K0 K̃ a := by
    intro i
    obtain ⟨n, a, ha⟩ :=
      (isPurelyInseparable_iff_pow_mem K0 q).mp hN (c i)
    refine ⟨n, a, ?_⟩
    simpa using (congrArg Subtype.val ha).symm
  choose n a ha using hn
  let m := Finset.univ.sup n
  have hm (i) : (c i : K̃) ^ q ^ m =
      algebraMap K0 K̃ (a i ^ q ^ (m - n i)) := by
    have hle : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
    have : q ^ m = q ^ (n i) * q ^ (m - n i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [this, pow_mul, ha i, ← map_pow]
  refine ⟨m, ∑ i, algebraMap K0 K (a i ^ q ^ (m - n i)) *
      (Module.finBasis K0 K i) ^ q ^ m, ?_⟩
  apply Subtype.ext
  have hy : (y : K̃) = ∑ i, (c i : K̃) *
      ((Module.finBasis K0 K i : K) : K̃) := hc
  have : ExpChar K̃ q :=
    expChar_of_injective_algebraMap (algebraMap K0 K̃).injective q
  have hpow : (y : K̃) ^ q ^ m =
      ∑ i, algebraMap K0 K̃ (a i ^ q ^ (m - n i)) *
        ((Module.finBasis K0 K i : K) : K̃) ^ q ^ m := by
    rw [hy, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, hm i]
  refine Eq.trans ?_ hpow.symm
  change algebraMap K K̃
      (∑ i, algebraMap K0 K (a i ^ q ^ (m - n i)) *
        (Module.finBasis K0 K i) ^ q ^ m) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ← map_pow (algebraMap K0 K),
    ← IsScalarTower.algebraMap_apply K0 K K̃, map_pow]
  rfl

omit [ValuativeRel K0] [IsHenselian K0] in
/-- A separable element of a purely inseparable compositum already
lies in the second field. (Kuhlmann, Lemma 14.26) -/
theorem mem_of_isSeparable_of_mem_sup_of_isPurelyInseparable
    (N K : IntermediateField K0 K̃) [FiniteDimensional K0 K]
    (hN : IsPurelyInseparable K0 N) {x : K̃}
    (hx : x ∈ (N ⊔ K : IntermediateField K0 K̃))
    (hxsep : IsSeparable K x) : x ∈ K := by
  have hPI := isPurelyInseparable_extendScalars_sup N K hN
  let y : extendScalars (le_sup_right : K ≤ N ⊔ K) := ⟨x, hx⟩
  have hysep : IsSeparable K y := by
    rw [IsSeparable, ← minpoly.algebraMap_eq
      (algebraMap (extendScalars
        (le_sup_right : K ≤ N ⊔ K)) K̃).injective]
    exact hxsep
  obtain ⟨c, hc⟩ := IsPurelyInseparable.inseparable K y hysep
  have hxeq : x = (c : K̃) :=
    (congrArg Subtype.val hc).symm
  exact hxeq ▸ c.2

end ValuativeRel
