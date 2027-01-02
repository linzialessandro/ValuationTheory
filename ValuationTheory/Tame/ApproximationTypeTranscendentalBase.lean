/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ApproximationType
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Valuation induced by a transcendental approximation type (Kuhlmann, §8.6–§8.7)

Constructs the polynomial and rational-function valuations induced by a nontrivial transcendental
approximation type `A` over a valued field `(K, v)`, proves that `K(X) | K` is a valuative
extension, and shows that `at(X, K) = A`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§8.6–§8.7, Theorem 8.24).
-/

@[expose] public section

noncomputable section
open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u

namespace ValuativeRel

section Basic
variable {K : Type u} [Field K] [ValuativeRel K]

/-- Conjunction of two properties that hold eventually along an approximation type. -/
lemma ApproximationType.Eventually.and {A : ApproximationType K} {P Q : K → Prop}
    (hP : A.Eventually P) (hQ : A.Eventually Q) : A.Eventually (fun c ↦ P c ∧ Q c) := by
  obtain ⟨α, hα0, hαs, hα⟩ := hP
  obtain ⟨β, hβ0, hβs, hβ⟩ := hQ
  exact (le_total α β).elim
    (fun h ↦ ⟨α, hα0, hαs, fun z hz ↦ ⟨hα z hz, hβ z (A.ball_mono h hz)⟩⟩)
    (fun h ↦ ⟨β, hβ0, hβs, fun z hz ↦ ⟨hα z (A.ball_mono h hz), hβ z hz⟩⟩)

/-- Monotonicity for `ApproximationType.Eventually`. -/
lemma ApproximationType.Eventually.mono {A : ApproximationType K} {P Q : K → Prop}
    (hP : A.Eventually P) (hPQ : ∀ c, P c → Q c) : A.Eventually Q :=
  let ⟨α, hα0, hαs, hα⟩ := hP
  ⟨α, hα0, hαs, fun z hz ↦ hPQ z (hα z hz)⟩

/-- Any property that holds eventually along `A` holds at some `c : K`. -/
lemma ApproximationType.Eventually.exists {A : ApproximationType K} {P : K → Prop}
    (hP : A.Eventually P) : ∃ c : K, P c := by
  obtain ⟨_, _, hαs, hα⟩ := hP
  obtain ⟨c, hc⟩ := Set.mem_ofPred_eq.mp hαs
  exact ⟨c, hα c hc⟩

private lemma ApproximationType.eventually_of_forall {A : ApproximationType K}
    (himm : A.IsImmediateType) {P : K → Prop} (hP : ∀ c : K, P c) : A.Eventually P := by
  obtain ⟨α, h0, _⟩ := himm.1 0
  exact (eq_or_ne α 0).elim
    (fun hα ↦ ⟨1, one_ne_zero,
      Set.mem_ofPred_eq.mpr ⟨0, A.ball_mono zero_le (by rwa [hα] at h0)⟩,
      fun z _ ↦ hP z⟩)
    (fun hα ↦ ⟨α, hα, Set.mem_ofPred_eq.mpr ⟨0, h0⟩, fun z _ ↦ hP z⟩)

/-- Finite conjunction of properties that hold eventually along an immediate type. -/
lemma ApproximationType.Eventually.finset {ι : Type*} {A : ApproximationType K}
    (himm : A.IsImmediateType) (s : Finset ι) {P : ι → K → Prop}
    (hP : ∀ i ∈ s, A.Eventually (P i)) : A.Eventually (fun c ↦ ∀ i ∈ s, P i c) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact eventually_of_forall himm fun _ _ hi ↦ by simp at hi
  | insert a t _ ih =>
    exact ((hP a (Finset.mem_insert_self a t)).and
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))).mono fun c ⟨ha, ht⟩ i hi ↦
        (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ ha) (ht i)

/-- Every radius in the support of a nontrivial immediate type admits a strictly smaller nonzero
radius in the support. -/
lemma ApproximationType.exists_lt_ball {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {α : ValueGroupWithZero K}
    (hα : α ∈ A.support) : ∃ β, β ≠ 0 ∧ β ∈ A.support ∧ β < α := by
  have hne : (A.ball α).Nonempty := Set.mem_ofPred_eq.mp hα
  obtain ⟨y, hyα⟩ := himm.2 α (fun h0 ↦ hnt (by rwa [h0] at hne)) hne
  obtain ⟨β, hyβ, hy_not⟩ := himm.1 y
  refine ⟨β, fun h0 ↦ hnt ⟨y, by rwa [h0] at hyβ⟩, Set.mem_ofPred_eq.mpr ⟨y, hyβ⟩,
    by_contra fun hle ↦ ?_⟩
  exact (le_of_not_gt hle).eq_or_lt.elim (fun e ↦ hy_not (e ▸ hyα)) fun hgt ↦
    hy_not (A.ball_subset_openBall hgt (A.openBall_subset_ball α hyα))

/-- The value fixed by `A` for a polynomial `f` is unique. -/
lemma ApproximationType.FixesVal.unique {A : ApproximationType K} {f : K[X]}
    {γ₁ γ₂ : ValueGroupWithZero K}
    (h₁ : A.Eventually (fun c ↦ valuation K (f.eval c) = γ₁))
    (h₂ : A.Eventually (fun c ↦ valuation K (f.eval c) = γ₂)) : γ₁ = γ₂ := by
  obtain ⟨c, hc₁, hc₂⟩ := (h₁.and h₂).exists
  exact hc₁.symm.trans hc₂

/-- The eventual value `v(f(c))` along a transcendental approximation type `A`. -/
def ApproximationType.fixedVal (A : ApproximationType K) (hA : A.IsTranscendentalType)
    (f : K[X]) : ValueGroupWithZero K := Classical.choose (hA.2 f)

/-- Along a transcendental type `A`, `v(f(c))` eventually equals `A.fixedVal hA f`. -/
lemma ApproximationType.fixedVal_eq (A : ApproximationType K) (hA : A.IsTranscendentalType)
    (f : K[X]) : A.Eventually (fun c ↦ valuation K (f.eval c) = A.fixedVal hA f) :=
  Classical.choose_spec (hA.2 f)

/-- Uniqueness characterization of `A.fixedVal hA f`. -/
lemma ApproximationType.fixedVal_eq_of_eventually {A : ApproximationType K}
    (hA : A.IsTranscendentalType) {f : K[X]} {γ : ValueGroupWithZero K}
    (h : A.Eventually (fun c ↦ valuation K (f.eval c) = γ)) : A.fixedVal hA f = γ :=
  FixesVal.unique (A.fixedVal_eq hA f) h

/-- `A.fixedVal hA 0 = 0`. -/
lemma ApproximationType.fixedVal_zero {A : ApproximationType K}
    (hA : A.IsTranscendentalType) : A.fixedVal hA 0 = 0 :=
  fixedVal_eq_of_eventually hA (eventually_of_forall hA.1 fun _ ↦ by simp)

/-- `A.fixedVal hA (C c) = valuation K c`. -/
lemma ApproximationType.fixedVal_C {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (c : K) : A.fixedVal hA (C c) = valuation K c :=
  fixedVal_eq_of_eventually hA (eventually_of_forall hA.1 fun _ ↦ by simp)

/-- `A.fixedVal hA` is multiplicative. -/
lemma ApproximationType.fixedVal_mul {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (f g : K[X]) :
    A.fixedVal hA (f * g) = A.fixedVal hA f * A.fixedVal hA g :=
  fixedVal_eq_of_eventually hA (((A.fixedVal_eq hA f).and
    (A.fixedVal_eq hA g)).mono fun _ ⟨hf, hg⟩ ↦ by rw [eval_mul, map_mul, hf, hg])

/-- `A.fixedVal hA` satisfies the ultrametric inequality. -/
lemma ApproximationType.fixedVal_add_le_max {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (f g : K[X]) :
    A.fixedVal hA (f + g) ≤ max (A.fixedVal hA f) (A.fixedVal hA g) := by
  obtain ⟨c, ⟨hf, hg⟩, hfg⟩ := (((A.fixedVal_eq hA f).and
    (A.fixedVal_eq hA g)).and (A.fixedVal_eq hA (f + g))).exists
  rw [← hf, ← hg, ← hfg, eval_add]
  exact Valuation.map_add_le_max' (valuation K) _ _

/-- For a nontrivial transcendental type `A`, every nonzero polynomial has nonzero fixed value. -/
lemma ApproximationType.fixedVal_ne_zero {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : f ≠ 0) :
    A.fixedVal hA f ≠ 0 := by
  classical
  have hev : ∀ r ∈ f.roots.toFinset, A.Eventually (fun c ↦ c ≠ r) := fun r _ ↦ by
    obtain ⟨α, hrα, hr_not⟩ := hA.1.1 r
    obtain ⟨β, hβ0, hβs, hβα⟩ :=
      exists_lt_ball hA.1 hnt (Set.mem_ofPred_eq.mpr ⟨r, hrα⟩)
    exact ⟨β, hβ0, hβs, fun c hc hcr ↦ hr_not (A.ball_subset_openBall hβα (hcr ▸ hc))⟩
  obtain ⟨c, hfc, hnr⟩ := ((A.fixedVal_eq hA f).and
    (Eventually.finset hA.1 f.roots.toFinset hev)).exists
  rw [← hfc, ne_eq, Valuation.zero_iff]
  exact fun h0 ↦ hnr c (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr h0)) rfl

/-- If `c₀` lies on the boundary of `A.ball α`, then `A.fixedVal hA (X - C c₀) = α`. -/
lemma ApproximationType.fixedVal_X_sub_C {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) {c₀ : K}
    {α : ValueGroupWithZero K} (hball : c₀ ∈ A.ball α) (hnot : c₀ ∉ A.openBall α) :
    A.fixedVal hA (X - C c₀) = α := by
  obtain ⟨β, hβ0, hβs, hβα⟩ :=
    exists_lt_ball hA.1 hnt (Set.mem_ofPred_eq.mpr ⟨c₀, hball⟩)
  refine fixedVal_eq_of_eventually hA ⟨β, hβ0, hβs, fun c hc ↦ ?_⟩
  have hc_open : c ∈ A.openBall α := A.ball_subset_openBall hβα hc
  have hle : valuation K (c - c₀) ≤ α :=
    Set.mem_ofPred_eq.mp (show c ∈ closedBallV c₀ α by
      rw [← A.ball_eq_closedBallV hball]
      exact A.openBall_subset_ball α hc_open)
  have hge : α ≤ valuation K (c₀ - c) := le_of_not_gt (mt Set.mem_ofPred_eq.mpr
    (show c₀ ∉ openBallV c α by
      rw [← A.openBall_eq_openBallV hc_open]
      exact hnot))
  rw [← Valuation.map_neg (valuation K), neg_sub] at hge
  dsimp only
  rw [eval_sub, eval_X, eval_C]
  exact le_antisymm hle hge

/-- The polynomial valuation induced by a transcendental approximation type. -/
def ApproximationType.polyValuation (A : ApproximationType K) (hA : A.IsTranscendentalType) :
    Valuation K[X] (ValueGroupWithZero K) where
  toFun := A.fixedVal hA
  map_one' := by simpa using A.fixedVal_C hA 1
  map_mul' := A.fixedVal_mul hA
  map_zero' := A.fixedVal_zero hA
  map_add_le_max' := A.fixedVal_add_le_max hA

/-- Nonzero polynomials lie outside the support of `A.polyValuation hA`. -/
lemma ApproximationType.nonZeroDivisors_le_polyValuation (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    nonZeroDivisors K[X] ≤ (A.polyValuation hA).supp.primeCompl := by
  intro f hf
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  change A.fixedVal hA f ≠ 0
  exact A.fixedVal_ne_zero hA hnt hf0

/-- The valuation on `K(X)` induced by a nontrivial transcendental approximation type. -/
def ApproximationType.ratFuncValuation (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    Valuation (RatFunc K) (ValueGroupWithZero K) :=
  (A.polyValuation hA).extendToLocalization
    (A.nonZeroDivisors_le_polyValuation hA hnt) (RatFunc K)

/-- The valuative relation on `K(X)` induced by a nontrivial transcendental approximation type. -/
@[instance_reducible]
def ApproximationType.ratFuncValuativeRel (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) : ValuativeRel (RatFunc K) :=
  ValuativeRel.ofValuation (A.ratFuncValuation hA hnt)

private lemma ApproximationType.ratFuncValuation_algebraMap (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) (f : K[X]) :
    A.ratFuncValuation hA hnt (algebraMap K[X] (RatFunc K) f) = A.fixedVal hA f := by
  unfold ApproximationType.ratFuncValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

private lemma ApproximationType.ratFuncValuation_C (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) (c : K) :
    A.ratFuncValuation hA hnt (RatFunc.C c) = valuation K c := by
  rw [← RatFunc.algebraMap_C, A.ratFuncValuation_algebraMap hA hnt, A.fixedVal_C hA]

/-- The induced valuation on `K(X)` is the quotient of fixed values of numerator and denominator. -/
lemma ApproximationType.ratFuncValuation_eq_div (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) (φ : RatFunc K) :
    A.ratFuncValuation hA hnt φ = A.fixedVal hA φ.num / A.fixedVal hA φ.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom φ]
  rw [map_div₀, A.ratFuncValuation_algebraMap, A.ratFuncValuation_algebraMap]

/-- `K(X)` with the valuation induced by `A` is a valuative extension of `K`. -/
theorem ApproximationType.ratFuncValuativeExtension (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    letI := A.ratFuncValuativeRel hA hnt
    ValuativeExtension K (RatFunc K) := by
  let := A.ratFuncValuativeRel hA hnt
  have := Valuation.Compatible.ofValuation (A.ratFuncValuation hA hnt)
  refine ⟨fun a b ↦ ?_⟩
  rw [Valuation.Compatible.vle_iff_le (v := A.ratFuncValuation hA hnt)]
  change A.ratFuncValuation hA hnt (algebraMap K (RatFunc K) a) ≤
    A.ratFuncValuation hA hnt (algebraMap K (RatFunc K) b) ↔ a ≤ᵥ b
  rw [RatFunc.algebraMap_eq_C, A.ratFuncValuation_C, A.ratFuncValuation_C]
  exact (valuation K).vle_iff_le.symm

/-- Under `A.ratFuncValuativeRel hA hnt`, `valuation (RatFunc K)` agrees with
`A.ratFuncValuation hA hnt` via `mapValueGroupWithZero`. -/
lemma ApproximationType.valuation_ratFunc_eq (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) (x : RatFunc K) :
    letI := A.ratFuncValuativeRel hA hnt
    haveI := A.ratFuncValuativeExtension hA hnt
    valuation (RatFunc K) x =
      mapValueGroupWithZero K (RatFunc K) (A.ratFuncValuation hA hnt x) := by
  let := A.ratFuncValuativeRel hA hnt
  have := A.ratFuncValuativeExtension hA hnt
  have := Valuation.Compatible.ofValuation (A.ratFuncValuation hA hnt)
  obtain ⟨a, ha⟩ := valuation_surjective (K := K) (A.ratFuncValuation hA hnt x)
  rw [← ha, mapValueGroupWithZero_valuation]
  have hiff := Valuation.Compatible.vle_iff_le (v := A.ratFuncValuation hA hnt)
  exact le_antisymm
    ((valuation (RatFunc K)).vle_iff_le.mp
      ((hiff _ _).mpr (by rw [RatFunc.algebraMap_eq_C, A.ratFuncValuation_C, ha])))
    ((valuation (RatFunc K)).vle_iff_le.mp
      ((hiff _ _).mpr (by rw [RatFunc.algebraMap_eq_C, A.ratFuncValuation_C, ha])))

private lemma ApproximationType.ext {A B : ApproximationType K}
    (hb : ∀ α, A.ball α = B.ball α) (ho : ∀ α, A.openBall α = B.openBall α) : A = B := by
  rcases A with ⟨b₁, o₁, _, _, _, _⟩
  rcases B with ⟨b₂, o₂, _, _, _, _⟩
  obtain rfl : b₁ = b₂ := funext hb
  obtain rfl : o₁ = o₂ := funext ho
  rfl

/-- Under the valuation induced by `A`, the approximation type of `X ∈ K(X)` over `K` is `A`. -/
theorem ApproximationType.approxType_ratFuncX (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    letI := A.ratFuncValuativeRel hA hnt
    haveI := A.ratFuncValuativeExtension hA hnt
    approxType K (RatFunc.X : RatFunc K) = A := by
  let := A.ratFuncValuativeRel hA hnt
  have := A.ratFuncValuativeExtension hA hnt
  have hX : ∀ c : K, A.ratFuncValuation hA hnt
      (RatFunc.X - algebraMap K (RatFunc K) c) = A.fixedVal hA (X - C c) := fun c ↦ by
    rw [show RatFunc.X - algebraMap K (RatFunc K) c = algebraMap K[X] (RatFunc K) (X - C c) by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]]
    exact A.ratFuncValuation_algebraMap hA hnt (X - C c)
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := RatFunc K)
  refine ApproximationType.ext (fun α ↦ ?_) (fun α ↦ ?_) <;> ext c
  · rw [mem_approxType_ball, A.valuation_ratFunc_eq hA hnt, hm.le_iff_le, hX]
    obtain ⟨γ, hc_ball, hc_not⟩ := hA.1.1 c
    rw [A.fixedVal_X_sub_C hA hnt hc_ball hc_not]
    exact ⟨fun h ↦ A.ball_mono h hc_ball, fun hcα ↦
      le_of_not_gt fun hlt ↦ hc_not (A.ball_subset_openBall hlt hcα)⟩
  · rw [mem_approxType_openBall, A.valuation_ratFunc_eq hA hnt, hm.lt_iff_lt, hX]
    obtain ⟨γ, hc_ball, hc_not⟩ := hA.1.1 c
    rw [A.fixedVal_X_sub_C hA hnt hc_ball hc_not]
    refine ⟨fun h ↦ A.ball_subset_openBall h hc_ball, fun hcα ↦ by_contra fun hle ↦ ?_⟩
    exact (le_of_not_gt hle).eq_or_lt.elim (fun e ↦ hc_not (e ▸ hcα)) fun hgt ↦
      hc_not (A.ball_subset_openBall hgt (A.openBall_subset_ball α hcα))
end Basic

end ValuativeRel
