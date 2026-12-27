/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PseudoCauchy
public import ValuationTheory.Tame.ArtinSchreierNoDependent

/-!
# Corollary 14.44: Immediate extensions and pseudo-Cauchy sequences (Kuhlmann, §14.12)

Formalization of **Kuhlmann, §14.12, Corollary 14.44** and its pseudo-Cauchy breadth and
algebraic-type helpers:

* `ValuativeRel.HasTrivialBreadth` and `ValuativeRel.hasTrivialBreadth_iff_breadth_eq_zero`:
  characterization of trivial breadth for pseudo-Cauchy sequences.
* `ValuativeRel.IsPseudoCauchy.eventually_val_sub_eq_of_not_isPseudoLimit`: non-pseudo-limits
  have eventually constant distance to a pseudo-Cauchy sequence.
* `ValuativeRel.IsPseudoCauchy.exists_isPseudoLimit_of_isAlgebraicType`: every pseudo-Cauchy
  sequence of algebraic type has a pseudo-limit in `AlgebraicClosure K`.
* `ValuativeRel.IsSeparableAlgebraicallyMaximal.isPurelyInseparable_of_isImmediate` and
  `ValuativeRel.IsSeparableAlgebraicallyMaximal.inCompletion_of_isImmediate`: every immediate
  algebraic extension of a separable-algebraically maximal henselian valued field `(K, v)` is
  purely inseparable and contained in the completion `K^c` (Kuhlmann, §14.12, Corollary 14.44).
* `IsSeparableAlgebraicallyMaximal.hasTrivialBreadth_of_isAlgebraicType` and
  `IsSeparableAlgebraicallyMaximal.existsUnique_isPseudoLimit_and_isPurelyInseparable`:
  every pseudo-Cauchy sequence of algebraic type in a separable-algebraically maximal henselian
  valued field `(K, v)` without a pseudo-limit in `K` has trivial breadth and a unique
  pseudo-limit in `AlgebraicClosure K`, which is purely inseparable over `K`
  (Kuhlmann, §14.12, Corollary 14.44).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.12, Corollary 14.44.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial IntermediateField ValuativeExtension

universe u v

namespace ValuativeRel

section BreadthAndAlgebraicType

/-- A sequence `c : ι → K` indexed by a linear order `ι` has **trivial breadth** (breadth `{0}`)
if the valuations `v(c j - c i)` (`i < j`) are cofinal below every nonzero element of the value
group of `K` (in Mathlib's multiplicative convention) (Kuhlmann, §14.11–14.12). -/
def HasTrivialBreadth {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι]
    (c : ι → K) : Prop :=
  ∀ γ : (ValueGroupWithZero K)ˣ, ∃ i j : ι, i < j ∧
    valuation K (c j - c i) < (γ : ValueGroupWithZero K)

/-- A pseudo-Cauchy sequence indexed without maximum has trivial breadth if and only if its
breadth `{x ∈ K | ∀ i < j, v(x) < v(c j - c i)}` equals `{0}` (Kuhlmann, §14.11–14.12). -/
theorem hasTrivialBreadth_iff_breadth_eq_zero {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K} (hc : IsPseudoCauchy c) :
    HasTrivialBreadth c ↔
      ∀ x : K, (∀ ⦃i j : ι⦄, i < j → valuation K x < valuation K (c j - c i)) → x = 0 := by
  constructor
  · intro h x hx
    by_contra hx0
    let γ : (ValueGroupWithZero K)ˣ :=
      Units.mk0 (valuation K x) ((Valuation.ne_zero_iff _).mpr hx0)
    obtain ⟨i, j, hij, hlt⟩ := h γ
    exact lt_asymm hlt (hx hij)
  · intro h γ
    obtain ⟨x, hx⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact γ.ne_zero hx.symm
    have hnot : ¬ ∀ ⦃i j : ι⦄, i < j → valuation K x < valuation K (c j - c i) :=
      fun hall ↦ hx0 (h x hall)
    push Not at hnot
    obtain ⟨i, j, hij, hle⟩ := hnot
    obtain ⟨k, hjk⟩ := exists_gt j
    refine ⟨j, k, hjk, ?_⟩
    rw [← hx]
    have hlt : valuation K (c k - c j) < valuation K (c j - c i) := by
      rw [← neg_sub (c j) (c k), Valuation.map_neg, ← neg_sub (c i) (c j), Valuation.map_neg]
      exact hc hij hjk
    exact hlt.trans_le hle

/-- If `a` in a valued extension `L / K` is not a pseudo-limit of a pseudo-Cauchy sequence
`c : ι → K`, then `v(a - c i)` is eventually constant (Kuhlmann, §14.11). -/
theorem IsPseudoCauchy.eventually_val_sub_eq_of_not_isPseudoLimit
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {ι : Type*} [LinearOrder ι] {c : ι → K} (hc : IsPseudoCauchy c)
    {a : L} (ha : ¬ IsPseudoLimit c a) :
    ∃ i₀ : ι, ∀ i : ι, i₀ < i →
      valuation L (a - algebraMap K L (c i)) = valuation L (a - algebraMap K L (c i₀)) := by
  unfold IsPseudoLimit at ha
  push Not at ha
  obtain ⟨i₁, i₀, h10, hle⟩ := ha
  refine ⟨i₀, fun i h0i ↦ ?_⟩
  have h1 : valuation L (algebraMap K L (c i₁ - c i₀)) ≤
      valuation L (a - algebraMap K L (c i₀)) := by
    rw [show algebraMap K L (c i₁ - c i₀) =
        (a - algebraMap K L (c i₀)) - (a - algebraMap K L (c i₁)) by rw [map_sub]; ring]
    exact Valuation.map_sub_le (valuation L) le_rfl hle
  have h2 : valuation L (algebraMap K L (c i₀ - c i)) <
      valuation L (algebraMap K L (c i₁ - c i₀)) := by
    rw [← mapValueGroupWithZero_valuation (A := K) (B := L),
      ← mapValueGroupWithZero_valuation (A := K) (B := L)]
    exact mapValueGroupWithZero_strictMono (hc h10 h0i)
  have hlt : valuation L (algebraMap K L (c i₀ - c i)) <
      valuation L (a - algebraMap K L (c i₀)) := h2.trans_le h1
  rw [show a - algebraMap K L (c i) =
      algebraMap K L (c i₀ - c i) + (a - algebraMap K L (c i₀)) by rw [map_sub]; ring]
  exact Valuation.map_add_eq_of_lt_right (valuation L) hlt

/-- Every pseudo-Cauchy sequence of algebraic type (indexed by a nonempty linear order without
maximum) admits a pseudo-limit in `AlgebraicClosure K` (Kuhlmann, §14.11–14.12). -/
theorem IsPseudoCauchy.exists_isPseudoLimit_of_isAlgebraicType
    {K : Type u} [Field K] [ValuativeRel K]
    [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) (halg : IsAlgebraicType c) :
    ∃ a : AlgebraicClosure K, IsPseudoLimit c a := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨f, _hf0, i₀, hi₀⟩ := halg
  let aK := algebraMap K (AlgebraicClosure K)
  set s : Multiset (AlgebraicClosure K) := (f.map aK).roots
  have hev (i : ι) :
      aK (f.eval (c i)) = aK f.leadingCoeff * (s.map (aK (c i) - ·)).prod := by
    have h1 : aK (f.eval (c i)) = (f.map aK).eval (aK (c i)) := by
      rw [eval_map, ← aeval_def, aeval_algebraMap_apply]
      simp [aK, aeval_def]
    rw [h1]
    conv_lhs =>
      rw [(IsAlgClosed.splits (f.map aK)).eq_prod_roots,
        leadingCoeff_map_of_injective aK.injective]
    simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, s]
  choose ir hir using fun r : AlgebraicClosure K ↦
    hc.eventually_val_sub_eq_of_not_isPseudoLimit (hno r)
  let t : Finset ι := insert i₀ (s.toFinset.image ir)
  have ht : t.Nonempty := Finset.insert_nonempty _ _
  let m : ι := t.max' ht
  obtain ⟨iStar, hmi⟩ := exists_gt m
  obtain ⟨j, hij⟩ := exists_gt iStar
  have hi0_le : i₀ ≤ iStar :=
    (Finset.le_max' t i₀ (Finset.mem_insert_self _ _)).trans hmi.le
  have hval_eq : valuation (AlgebraicClosure K) (aK (f.eval (c j))) =
      valuation (AlgebraicClosure K) (aK (f.eval (c iStar))) := by
    rw [hev j, hev iStar, map_mul, map_mul, map_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    have hrmem : ir r ∈ t := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩)
    have hr_lt_i : ir r < iStar := (Finset.le_max' t (ir r) hrmem).trans_lt hmi
    change valuation (AlgebraicClosure K) (aK (c j) - r) =
      valuation (AlgebraicClosure K) (aK (c iStar) - r)
    rw [← neg_sub r (aK (c j)), Valuation.map_neg,
      ← neg_sub r (aK (c iStar)), Valuation.map_neg,
      hir r j (hr_lt_i.trans hij), hir r iStar hr_lt_i]
  have hval_lt : valuation (AlgebraicClosure K) (aK (f.eval (c j))) <
      valuation (AlgebraicClosure K) (aK (f.eval (c iStar))) := by
    rw [← mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K),
      ← mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K)]
    exact mapValueGroupWithZero_strictMono (hi₀ hi0_le hij)
  exact hval_lt.ne hval_eq

end BreadthAndAlgebraicType

section Helpers

private theorem isImmediateIntermediate_of_le
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {A B : IntermediateField K (AlgebraicClosure K)} (hAB : A ≤ B)
    (himm : IsImmediateIntermediate (K := K) B) :
    IsImmediateIntermediate (K := K) A := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap A (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap B (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField A
  have := valuativeExtension_of_intermediateField B
  let : Algebra A B := (inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe hAB
  refine ⟨fun γ ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := valuation_surjective (K := A) γ
    obtain ⟨k, hk⟩ := himm.1 (valuation B (algebraMap A B a))
    obtain ⟨c, rfl⟩ := valuation_surjective (K := K) k
    refine ⟨valuation K c, (mapValueGroupWithZero_strictMono (A := A) (B := B)).injective ?_⟩
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply K A B,
      ← mapValueGroupWithZero_valuation (A := K) (B := B), hk]
  · obtain ⟨x, hx⟩ := himm.2 (algebraMap 𝓀[A] 𝓀[B] y)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨IsLocalRing.residue 𝒪[K] r, (algebraMap 𝓀[A] 𝓀[B]).injective ?_⟩
    have hcomp : algebraMap 𝓀[K] 𝓀[B] (IsLocalRing.residue 𝒪[K] r) =
        algebraMap 𝓀[A] 𝓀[B] (algebraMap 𝓀[K] 𝓀[A] (IsLocalRing.residue 𝒪[K] r)) := by
      change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[B]) (IsLocalRing.residue 𝒪[K] r) =
        IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B])
          (IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[A]) (IsLocalRing.residue 𝒪[K] r))
      simp [IsLocalRing.ResidueField.map_residue,
        ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[A] 𝒪[B]]
    exact hcomp.symm.trans hx

private theorem eq_zero_of_forall_valuation_lt_mapValueGroupWithZero
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {z : AlgebraicClosure K}
    (hz : letI := absoluteValuativeRel K
      haveI := absoluteValuativeExtension K
      ∀ γ : (ValueGroupWithZero K)ˣ,
        valuation (AlgebraicClosure K) z <
          mapValueGroupWithZero K (AlgebraicClosure K) (γ : ValueGroupWithZero K)) :
    z = 0 := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  by_contra hz0
  have hz_lt1 : valuation (AlgebraicClosure K) z < 1 := by
    simpa using hz 1
  let L : IntermediateField K (AlgebraicClosure K) := K⟮z⟯
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField L
  have := of_comap L (AlgebraicClosure K)
  have hint : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have : FiniteDimensional K L := adjoin.finiteDimensional hint
  have : Finite (ValuativeExtension.valueGroupQuotient K L) :=
    ValuativeExtension.finite_valueGroup_quotient (K := K) (L := L)
  let zL : L := ⟨z, mem_adjoin_simple_self K z⟩
  have hzL0 : zL ≠ 0 := fun h ↦ hz0 (congrArg Subtype.val h)
  let u : (ValueGroupWithZero L)ˣ :=
    Units.mk0 (valuation L zL) ((Valuation.ne_zero_iff _).mpr hzL0)
  let q : ValuativeExtension.valueGroupQuotient K L := QuotientGroup.mk u
  have hcard_ne : Nat.card (ValuativeExtension.valueGroupQuotient K L) ≠ 0 := by
    have hcard_eq : Nat.card (ValuativeExtension.valueGroupQuotient K L) =
        ValuativeExtension.ramificationIdx K L := by
      rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card]
    rw [hcard_eq]
    exact ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := L)
  have hn_ne : orderOf q ≠ 0 := ne_zero_of_dvd_ne_zero hcard_ne (orderOf_dvd_natCard q)
  have hqp : q ^ orderOf q = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqp
  obtain ⟨γ₀, hγ₀⟩ := hqp
  obtain ⟨c, hc⟩ := valuation_surjective (K := K) (γ₀ : ValueGroupWithZero K)
  have hval_L : valuation L (algebraMap K L c) = valuation L zL ^ orderOf q := by
    have h1 := congrArg Units.val hγ₀
    rw [Units.val_pow_eq_pow_val] at h1
    simpa [u, ← hc, mapValueGroupWithZero_valuation (A := K) (B := L)] using h1
  have hval_Kbar :
      mapValueGroupWithZero K (AlgebraicClosure K) (γ₀ : ValueGroupWithZero K) =
        valuation (AlgebraicClosure K) z ^ orderOf q := by
    rw [← hc, mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K),
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure K),
      ← mapValueGroupWithZero_valuation (A := L) (B := AlgebraicClosure K),
      hval_L, map_pow, mapValueGroupWithZero_valuation (A := L) (B := AlgebraicClosure K)]
    rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hle : valuation (AlgebraicClosure K) z ^ orderOf q ≤
      valuation (AlgebraicClosure K) z := by
    rw [hm, pow_succ]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hz_lt1.le)
  exact not_lt_of_ge (hval_Kbar.symm ▸ hle) (hz γ₀)

private theorem exists_minDegree_algLimit_of_isPseudoCauchy
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) (hno : ∀ a : K, ¬ IsPseudoLimitIn c a)
    {α : AlgebraicClosure K}
    (hα : letI := absoluteValuativeRel K
      haveI := absoluteValuativeExtension K
      IsPseudoLimit c α) :
    ∃ (ix jx : K → ι) (α₀ : AlgebraicClosure K),
      (∀ x : K, ix x < jx x ∧ x ∉ closedBall (c (ix x)) (c (jx x) - c (ix x))) ∧
      (∀ x : K, α₀ ∈ algClosedBall (c (ix x)) (c (jx x) - c (ix x))) ∧
      IsImmediateIntermediate (K := K) K⟮α₀⟯ := by
  have hmiss : ∀ x : K, ∃ i j : ι, i < j ∧ x ∉ closedBall (c i) (c j - c i) :=
    fun x ↦ hc.exists_not_mem_closedBall_of_not_isPseudoLimit (hno x)
  let ix : K → ι := fun x ↦ Classical.choose (hmiss x)
  let jx : K → ι := fun x ↦ Classical.choose (Classical.choose_spec (hmiss x))
  have hspec : ∀ x : K, ix x < jx x ∧ x ∉ closedBall (c (ix x)) (c (jx x) - c (ix x)) :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hmiss x))
  let B : NestedBalls K :=
    { centre := fun x ↦ c (ix x)
      radius := fun x ↦ c (jx x) - c (ix x)
      nonempty := fun x ↦ ⟨c (ix x), by
        change (c (ix x) - c (ix x)) ≤ᵥ (c (jx x) - c (ix x))
        simp⟩
      nested := fun x y ↦ by
        rcases le_total (ix x) (ix y) with hle | hle
        · exact Or.inr (hc.closedBall_subset_of_le (hspec x).1 (hspec y).1 hle)
        · exact Or.inl (hc.closedBall_subset_of_le (hspec y).1 (hspec x).1 hle) }
  have hlim : B.HasAlgLimit :=
    ⟨α, fun x ↦ IsPseudoLimit.mem_algClosedBall hα (hspec x).1⟩
  obtain ⟨α₀, hα₀, hmin⟩ := B.exists_minDegree_algLimit hlim
  exact ⟨ix, jx, α₀, hspec, hα₀, B.isImmediate_adjoin_algLimit hα₀ hmin⟩

end Helpers

section Corollary14_44

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

/-- **Kuhlmann, §14.12, Corollary 14.44** (immediate algebraic extensions, part 1): every
immediate algebraic extension of a separable-algebraically maximal henselian valued field `(K, v)`
is purely inseparable over `K`. -/
theorem IsSeparableAlgebraicallyMaximal.isPurelyInseparable_of_isImmediate
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {L : IntermediateField K (AlgebraicClosure K)}
    (himm : IsImmediateIntermediate (K := K) L) :
    IsPurelyInseparable K L := by
  have hS_imm :
      IsImmediateIntermediate (K := K) (L ⊓ separableClosure K (AlgebraicClosure K)) :=
    isImmediateIntermediate_of_le inf_le_left himm
  have hS_bot : L ⊓ separableClosure K (AlgebraicClosure K) = ⊥ :=
    hmax _ inf_le_right hS_imm
  refine ⟨⟨fun y ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral⟩, fun y hy ↦ ?_⟩
  have hy_sep : IsSeparable K (y : AlgebraicClosure K) := by
    change Polynomial.Separable (minpoly K (L.val y))
    rw [minpoly.algHom_eq L.val L.val.injective]
    exact hy
  have hy_mem : (y : AlgebraicClosure K) ∈ L ⊓ separableClosure K (AlgebraicClosure K) :=
    ⟨y.2, mem_separableClosure_iff.mpr hy_sep⟩
  rw [hS_bot] at hy_mem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hy_mem
  exact ⟨c, Subtype.ext hc⟩

/-- **Kuhlmann, §14.12, Corollary 14.44** (immediate algebraic extensions, part 2): every
immediate algebraic extension of a separable-algebraically maximal henselian valued field `(K, v)`
is contained in the completion `K^c`. -/
theorem IsSeparableAlgebraicallyMaximal.inCompletion_of_isImmediate
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {L : IntermediateField K (AlgebraicClosure K)}
    (himm : IsImmediateIntermediate (K := K) L)
    {x : AlgebraicClosure K} (hx : x ∈ L) :
    InCompletion K x := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize ringExpChar K = p at hExpK
  cases hExpK with
  | zero =>
    have hsep : L ≤ separableClosure K (AlgebraicClosure K) := by
      rw [(separableClosure.eq_top_iff K (AlgebraicClosure K)).mpr inferInstance]
      exact le_top
    have hbot : L = ⊥ := hmax L hsep himm
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hbot ▸ hx)
    intro γ
    refine ⟨c, ?_⟩
    simpa [hc] using mapValueGroupWithZero_strictMono (A := K) (B := AlgebraicClosure K)
      (zero_lt_iff.mpr γ.ne_zero)
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact inCompletion_of_isPurelyInseparable_of_isImmediate
      (p := p) hmax.hasNoDependentArtinSchreierDefect
      (hmax.isPurelyInseparable_of_isImmediate himm) himm hx

/-- **Kuhlmann, §14.12, Corollary 14.44** (pseudo-Cauchy sequences of algebraic type, part 1):
in a separable-algebraically maximal henselian valued field `(K, v)`, every pseudo-Cauchy sequence
of algebraic type without a pseudo-limit in `K` has trivial breadth. -/
theorem IsSeparableAlgebraicallyMaximal.hasTrivialBreadth_of_isAlgebraicType
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) (halg : IsAlgebraicType c)
    (hno : ∀ a : K, ¬ IsPseudoLimitIn c a) :
    HasTrivialBreadth c := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  obtain ⟨α, hα⟩ := hc.exists_isPseudoLimit_of_isAlgebraicType halg
  obtain ⟨ix, jx, α₀, hspec, hα₀, himm⟩ :=
    exists_minDegree_algLimit_of_isPseudoCauchy hc hno hα
  have hcomp : InCompletion K α₀ :=
    hmax.inCompletion_of_isImmediate himm (mem_adjoin_simple_self K α₀)
  by_contra hnot
  unfold HasTrivialBreadth at hnot
  push Not at hnot
  obtain ⟨γ, hγ⟩ := hnot
  obtain ⟨x₀, hx₀⟩ := hcomp γ
  have h1 : valuation (AlgebraicClosure K) (α₀ - algebraMap K (AlgebraicClosure K) (c (ix x₀))) ≤
      valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (c (jx x₀) - c (ix x₀))) :=
    (valuation (AlgebraicClosure K)).vle_iff_le.mp (hα₀ x₀)
  have h2 : valuation (AlgebraicClosure K) (α₀ - algebraMap K (AlgebraicClosure K) x₀) ≤
      valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (c (jx x₀) - c (ix x₀))) := by
    rw [← mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K)]
    exact hx₀.le.trans
      ((mapValueGroupWithZero_strictMono (A := K) (B := AlgebraicClosure K)).monotone
        (hγ (ix x₀) (jx x₀) (hspec x₀).1))
  apply (hspec x₀).2
  change (x₀ - c (ix x₀)) ≤ᵥ (c (jx x₀) - c (ix x₀))
  rw [(valuation K).vle_iff_le,
    ← (mapValueGroupWithZero_strictMono (A := K) (B := AlgebraicClosure K)).le_iff_le,
    mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
  rw [show algebraMap K (AlgebraicClosure K) (x₀ - c (ix x₀)) =
      (α₀ - algebraMap K (AlgebraicClosure K) (c (ix x₀))) -
        (α₀ - algebraMap K (AlgebraicClosure K) x₀) by rw [map_sub]; ring]
  exact Valuation.map_sub_le (valuation (AlgebraicClosure K)) h1 h2

/-- **Kuhlmann, §14.12, Corollary 14.44** (pseudo-Cauchy sequences of algebraic type, part 2):
in a separable-algebraically maximal henselian valued field `(K, v)`, every pseudo-Cauchy sequence
of algebraic type without a pseudo-limit in `K` has a unique pseudo-limit in `AlgebraicClosure K`,
and this pseudo-limit is purely inseparable over `K`. -/
theorem IsSeparableAlgebraicallyMaximal.existsUnique_isPseudoLimit_and_isPurelyInseparable
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) (halg : IsAlgebraicType c)
    (hno : ∀ a : K, ¬ IsPseudoLimitIn c a) :
    letI := absoluteValuativeRel K
    haveI := absoluteValuativeExtension K
    (∃! a : AlgebraicClosure K, IsPseudoLimit c a) ∧
      ∀ a : AlgebraicClosure K, IsPseudoLimit c a → IsPurelyInseparable K K⟮a⟯ := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hbr : HasTrivialBreadth c :=
    hmax.hasTrivialBreadth_of_isAlgebraicType hc halg hno
  obtain ⟨α, hα⟩ := hc.exists_isPseudoLimit_of_isAlgebraicType halg
  have huniq : ∀ β : AlgebraicClosure K, IsPseudoLimit c β → β = α := by
    intro β hβ
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_valuation_lt_mapValueGroupWithZero
    intro γ
    obtain ⟨i, j, hij, hlt⟩ := hbr γ
    have hswap : valuation K (c i - c j) = valuation K (c j - c i) := by
      rw [← neg_sub (c j) (c i), Valuation.map_neg]
    have hβi : valuation (AlgebraicClosure K) (β - algebraMap K (AlgebraicClosure K) (c i)) =
        mapValueGroupWithZero K (AlgebraicClosure K) (valuation K (c j - c i)) := by
      rw [hβ.val_sub_eq hij, hswap]
    have hαi : valuation (AlgebraicClosure K) (α - algebraMap K (AlgebraicClosure K) (c i)) =
        mapValueGroupWithZero K (AlgebraicClosure K) (valuation K (c j - c i)) := by
      rw [hα.val_sub_eq hij, hswap]
    have hle : valuation (AlgebraicClosure K) (β - α) ≤
        mapValueGroupWithZero K (AlgebraicClosure K) (valuation K (c j - c i)) := by
      rw [show β - α =
          (β - algebraMap K (AlgebraicClosure K) (c i)) -
            (α - algebraMap K (AlgebraicClosure K) (c i)) by ring]
      exact Valuation.map_sub_le (valuation (AlgebraicClosure K)) hβi.le hαi.le
    exact hle.trans_lt (mapValueGroupWithZero_strictMono hlt)
  obtain ⟨ix, jx, α₀, hspec, hα₀, himm⟩ :=
    exists_minDegree_algLimit_of_isPseudoCauchy hc hno hα
  have hα_eq : α = α₀ := by
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_valuation_lt_mapValueGroupWithZero
    intro γ
    obtain ⟨i, j, hij, hlt⟩ := hbr γ
    have hi_lt : i < ix (c i) := by
      by_contra hle
      push Not at hle
      apply (hspec (c i)).2
      change (c i - c (ix (c i))) ≤ᵥ (c (jx (c i)) - c (ix (c i)))
      rw [(valuation K).vle_iff_le]
      rcases hle.eq_or_lt with heq | hlt'
      · rw [heq, sub_self, map_zero]
        exact zero_le
      · refine le_of_eq ?_
        rw [← neg_sub (c (ix (c i))) (c i), Valuation.map_neg,
          ← neg_sub (c (ix (c i))) (c (jx (c i))), Valuation.map_neg]
        exact hc.val_sub_eq_of_lt hlt' (hspec (c i)).1
    have hrad_lt : valuation K (c (jx (c i)) - c (ix (c i))) < (γ : ValueGroupWithZero K) := by
      have h1 : valuation K (c (ix (c i)) - c (jx (c i))) <
          valuation K (c i - c (ix (c i))) := hc hi_lt (hspec (c i)).1
      rw [hc.val_sub_eq_of_lt hi_lt hij] at h1
      rw [← neg_sub (c (ix (c i))) (c (jx (c i))), Valuation.map_neg]
      rw [← neg_sub (c j) (c i), Valuation.map_neg] at h1
      exact h1.trans hlt
    have hα_mem : α ∈ algClosedBall (c (ix (c i))) (c (jx (c i)) - c (ix (c i))) :=
      IsPseudoLimit.mem_algClosedBall hα (hspec (c i)).1
    have h1 : valuation (AlgebraicClosure K)
        (α - algebraMap K (AlgebraicClosure K) (c (ix (c i)))) ≤
        valuation (AlgebraicClosure K)
          (algebraMap K (AlgebraicClosure K) (c (jx (c i)) - c (ix (c i)))) :=
      (valuation (AlgebraicClosure K)).vle_iff_le.mp hα_mem
    have h2 : valuation (AlgebraicClosure K)
        (α₀ - algebraMap K (AlgebraicClosure K) (c (ix (c i)))) ≤
        valuation (AlgebraicClosure K)
          (algebraMap K (AlgebraicClosure K) (c (jx (c i)) - c (ix (c i)))) :=
      (valuation (AlgebraicClosure K)).vle_iff_le.mp (hα₀ (c i))
    have hle : valuation (AlgebraicClosure K) (α - α₀) ≤
        mapValueGroupWithZero K (AlgebraicClosure K)
          (valuation K (c (jx (c i)) - c (ix (c i)))) := by
      rw [mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K),
        show α - α₀ =
          (α - algebraMap K (AlgebraicClosure K) (c (ix (c i)))) -
            (α₀ - algebraMap K (AlgebraicClosure K) (c (ix (c i)))) by ring]
      exact Valuation.map_sub_le (valuation (AlgebraicClosure K)) h1 h2
    exact hle.trans_lt (mapValueGroupWithZero_strictMono hrad_lt)
  exact ⟨⟨α, hα, huniq⟩, fun a ha ↦ by
    rw [huniq a ha, hα_eq]
    exact hmax.isPurelyInseparable_of_isImmediate himm⟩

end Corollary14_44

end ValuativeRel
