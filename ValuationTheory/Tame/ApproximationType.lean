/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary6_10Arbitrary
public import ValuationTheory.Tame.MaximalSphericallyComplete
public import ValuationTheory.DiscreteComplete

/-!
# Approximation types (Kuhlmann, Chapter 8)

Formalizes approximation types over a valued field `K` (Kuhlmann, §1.11 / Chapter 8) in
Mathlib's multiplicative valuation convention: balls, `ApproximationType`, support, triviality,
classification (`trichotomy`), `approxType` (`at(a, K)`), §8.1 (Lemmas 8.1–8.4), §8.6
(`Eventually`, `FixesVal`, `IsTranscendentalType`, `IsAlgebraicType`), and §8.7 (Theorem 8.27).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§8.1, §8.6, §8.7).
-/

@[expose] public section

noncomputable section
open scoped ValuativeRel
open ValuativeExtension
universe u

namespace ValuativeRel

/-- Closed ball of centre `c` and radius `α : ValueGroupWithZero K` (`v(a - c) ≤ α`). -/
def closedBallV {K : Type u} [Field K] [ValuativeRel K]
    (c : K) (α : ValueGroupWithZero K) : Set K := {a | valuation K (a - c) ≤ α}

/-- Open ball of centre `c` and radius `α : ValueGroupWithZero K` (`v(a - c) < α`). -/
def openBallV {K : Type u} [Field K] [ValuativeRel K]
    (c : K) (α : ValueGroupWithZero K) : Set K := {a | valuation K (a - c) < α}

/-- An *approximation type* over `(K, v)` (Kuhlmann, §1.11 / Ch. 8) assigns to each
`α : ValueGroupWithZero K` a closed ball `ball α` and an open ball `openBall α` (possibly
empty) compatible with the ultrametric ball structure in multiplicative convention. -/
structure ApproximationType (K : Type u) [Field K] [ValuativeRel K] where
  ball : ValueGroupWithZero K → Set K
  openBall : ValueGroupWithZero K → Set K
  openBall_subset_ball : ∀ α, openBall α ⊆ ball α
  ball_subset_openBall : ∀ {β α}, β < α → ball β ⊆ openBall α
  ball_eq_closedBallV : ∀ {α c}, c ∈ ball α → ball α = closedBallV c α
  openBall_eq_openBallV : ∀ {α c}, c ∈ openBall α → openBall α = openBallV c α

section Basic
variable {K : Type u} [Field K] [ValuativeRel K]

/-- The closed balls of an approximation type are monotone in the radius. -/
lemma ApproximationType.ball_mono (A : ApproximationType K) {β α : ValueGroupWithZero K}
    (h : β ≤ α) : A.ball β ⊆ A.ball α :=
  h.eq_or_lt.elim (fun h ↦ by subst h; exact Set.Subset.rfl) fun hlt ↦
    (A.ball_subset_openBall hlt).trans (A.openBall_subset_ball α)

/-- The support `Λ(A)` of an approximation type: radii with nonempty closed ball. -/
def ApproximationType.support (A : ApproximationType K) : Set (ValueGroupWithZero K) :=
  {α | (A.ball α).Nonempty}

/-- The support of an approximation type is upward-closed in multiplicative convention. -/
lemma ApproximationType.mem_support_of_le (A : ApproximationType K)
    {β α : ValueGroupWithZero K} (h : β ≤ α) (hβ : β ∈ A.support) : α ∈ A.support :=
  Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hβ).mono (A.ball_mono h))

/-- An approximation type is *trivial* if its ball of radius `0` (additive `∞`) is nonempty. -/
def ApproximationType.IsTrivial (A : ApproximationType K) : Prop := (A.ball 0).Nonempty

/-- A nonempty ball of radius `0` in an approximation type is a singleton. -/
lemma ApproximationType.ball_zero_eq_singleton (A : ApproximationType K) {c : K}
    (hc : c ∈ A.ball 0) : A.ball 0 = {c} := by
  rw [A.ball_eq_closedBallV hc]; ext a
  simp only [closedBallV, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ sub_eq_zero.mp ((Valuation.zero_iff _).mp (le_antisymm h bot_le)),
    fun h ↦ by simp [h]⟩

/-- Condition `(ATVI)`: every `c : K` lies on the boundary of some ball of `A`. -/
def ApproximationType.IsValueImmediate (A : ApproximationType K) : Prop :=
  ∀ c : K, ∃ α, c ∈ A.ball α ∧ c ∉ A.openBall α

/-- Condition `(ATRI)`: every nonempty closed ball of nonzero radius has nonempty interior. -/
def ApproximationType.IsResidueImmediate (A : ApproximationType K) : Prop :=
  ∀ α, α ≠ 0 → (A.ball α).Nonempty → (A.openBall α).Nonempty

/-- An approximation type is *immediate* if it satisfies both `(ATVI)` and `(ATRI)`. -/
def ApproximationType.IsImmediateType (A : ApproximationType K) : Prop :=
  A.IsValueImmediate ∧ A.IsResidueImmediate

/-- An approximation type is *value transcendental* if `(ATVI)` fails. -/
def ApproximationType.IsValueTranscendental (A : ApproximationType K) : Prop :=
  ¬ A.IsValueImmediate

/-- An approximation type is *residue transcendental* if `(ATVI)` holds and `(ATRI)` fails. -/
def ApproximationType.IsResidueTranscendental (A : ApproximationType K) : Prop :=
  A.IsValueImmediate ∧ ¬ A.IsResidueImmediate

/-- A *completion type* is an immediate type whose support contains all nonzero values. -/
def ApproximationType.IsCompletionType (A : ApproximationType K) : Prop :=
  A.IsImmediateType ∧ ∀ α, α ≠ 0 → α ∈ A.support

/-- Trichotomy: every approximation type is exclusively immediate, value transcendental, or
residue transcendental. -/
theorem ApproximationType.trichotomy (A : ApproximationType K) :
    (A.IsImmediateType ∨ A.IsValueTranscendental ∨ A.IsResidueTranscendental) ∧
    ¬ (A.IsImmediateType ∧ A.IsValueTranscendental) ∧
    ¬ (A.IsImmediateType ∧ A.IsResidueTranscendental) ∧
    ¬ (A.IsValueTranscendental ∧ A.IsResidueTranscendental) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h2 h1.1,
    fun ⟨h1, h2⟩ ↦ h2.2 h1.2, fun ⟨h1, h2⟩ ↦ h1 h2.1⟩
  exact (Classical.em A.IsValueImmediate).elim
    (fun hvi ↦ (Classical.em A.IsResidueImmediate).elim
      (fun hri ↦ Or.inl ⟨hvi, hri⟩) fun hri ↦ Or.inr (Or.inr ⟨hvi, hri⟩))
    fun hvi ↦ Or.inr (Or.inl hvi)
end Basic

/-- `K` is *valuatively dense* in `L` if every `a : L` is approximated arbitrarily closely
by `K`. -/
def IsValuativelyDenseIn (K L : Type u) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] : Prop :=
  ∀ (a : L) (β : ValueGroupWithZero L), β ≠ 0 →
    ∃ c : K, valuation L (a - algebraMap K L c) < β

/-- The approximation type `at(a, K)` of an element `a : L` over a valued subfield `K`. -/
def approxType (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] (a : L) :
    ApproximationType K where
  ball α := {c : K | valuation L (a - algebraMap K L c) ≤ mapValueGroupWithZero K L α}
  openBall α := {c : K | valuation L (a - algebraMap K L c) < mapValueGroupWithZero K L α}
  openBall_subset_ball _ _ h := Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
  ball_subset_openBall hlt _ hc := Set.mem_ofPred_eq.mpr
    (lt_of_le_of_lt (Set.mem_ofPred_eq.mp hc)
      ((mapValueGroupWithZero_strictMono (A := K) (B := L)) hlt))
  ball_eq_closedBallV {α c} hc := by
    rw [Set.mem_ofPred_eq] at hc; ext b; simp only [closedBallV, Set.mem_ofPred_eq]
    have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rw [← hm.le_iff_le, mapValueGroupWithZero_valuation, show algebraMap K L (b - c) =
        (a - algebraMap K L c) - (a - algebraMap K L b) by rw [map_sub]; ring]
      exact Valuation.map_sub_le (valuation L) hc hb
    · rw [show a - algebraMap K L b =
        (a - algebraMap K L c) - algebraMap K L (b - c) by rw [map_sub]; ring]
      exact Valuation.map_sub_le (valuation L) hc
        (by rw [← mapValueGroupWithZero_valuation]; exact hm.monotone hb)
  openBall_eq_openBallV {α c} hc := by
    rw [Set.mem_ofPred_eq] at hc; ext b; simp only [openBallV, Set.mem_ofPred_eq]
    have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rw [← hm.lt_iff_lt, mapValueGroupWithZero_valuation, show algebraMap K L (b - c) =
        (a - algebraMap K L c) - (a - algebraMap K L b) by rw [map_sub]; ring]
      exact (Valuation.map_sub (valuation L) _ _).trans_lt (max_lt hc hb)
    · rw [show a - algebraMap K L b =
        (a - algebraMap K L c) - algebraMap K L (b - c) by rw [map_sub]; ring]
      exact (Valuation.map_sub (valuation L) _ _).trans_lt
        (max_lt hc (by rw [← mapValueGroupWithZero_valuation]; exact hm hb))

section Extension
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

@[simp] lemma mem_approxType_ball {a : L} {α : ValueGroupWithZero K} {c : K} :
    c ∈ (approxType K a).ball α ↔
    valuation L (a - algebraMap K L c) ≤ mapValueGroupWithZero K L α := Set.mem_ofPred_eq.to_iff

@[simp] lemma mem_approxType_openBall {a : L} {α : ValueGroupWithZero K} {c : K} :
    c ∈ (approxType K a).openBall α ↔
    valuation L (a - algebraMap K L c) < mapValueGroupWithZero K L α := Set.mem_ofPred_eq.to_iff

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in
private lemma finiteDimensional_adjoin [Algebra.IsAlgebraic K L] (S : Set L) (hS : S.Finite) :
    FiniteDimensional K (IntermediateField.adjoin K S) := by
  have : Finite S := hS.to_subtype
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K S) :=
    ⟨fun y ↦ IntermediateField.isAlgebraic_iff.mpr (Algebra.IsAlgebraic.isAlgebraic (y : L))⟩
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- `at(a, K)` is trivial if and only if `a` lies in `K`. -/
theorem approxType_isTrivial_iff (a : L) :
    (approxType K a).IsTrivial ↔ a ∈ Set.range (algebraMap K L) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c, by simp [← hc]⟩⟩
  rw [mem_approxType_ball, map_zero] at hc
  exact ⟨c, (sub_eq_zero.mp ((Valuation.zero_iff _).mp (le_antisymm hc bot_le))).symm⟩

/-- `at(a, K)` satisfies `(ATVI)` iff every `v(a - c)` lies in `vK`. -/
theorem approxType_isValueImmediate_iff (a : L) :
    (approxType K a).IsValueImmediate ↔ ∀ c : K, ∃ α : ValueGroupWithZero K,
      valuation L (a - algebraMap K L c) = mapValueGroupWithZero K L α := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨α, hle, hnlt⟩ := h c
    exact ⟨α, le_antisymm (mem_approxType_ball.mp hle)
      (le_of_not_gt (mt mem_approxType_openBall.mpr hnlt))⟩
  · obtain ⟨α, hα⟩ := h c
    exact ⟨α, mem_approxType_ball.mpr (le_of_eq hα), by simp [hα]⟩

/-- Every element of `K` has a completion type over `K`. -/
theorem approxType_isCompletionType_algebraMap (c : K) :
    (approxType K (algebraMap K L c)).IsCompletionType := by
  refine ⟨⟨(approxType_isValueImmediate_iff _).mpr fun d ↦
      ⟨valuation K (c - d), by rw [← map_sub, mapValueGroupWithZero_valuation]⟩,
    fun α hα _ ↦ ⟨c, ?_⟩⟩, fun α _ ↦ Set.mem_ofPred_eq.mpr ⟨c, ?_⟩⟩
  · rw [mem_approxType_openBall, sub_self, map_zero]
    exact bot_lt_iff_ne_bot.mpr ((map_ne_zero (mapValueGroupWithZero K L)).mpr hα)
  · rw [mem_approxType_ball, sub_self, map_zero]; exact bot_le

/-- Every element of `K` has an immediate approximation type over `K`. -/
theorem approxType_isImmediateType_algebraMap (c : K) :
    (approxType K (algebraMap K L c)).IsImmediateType :=
  (approxType_isCompletionType_algebraMap c).1

/-- **Kuhlmann, Lemma 8.1(a)**: an algebraic extension `L | K` is immediate iff every finite
subextension `E | K` is immediate. -/
theorem isImmediate_iff_forall_finite_intermediateField [Algebra.IsAlgebraic K L] :
    IsImmediate K L ↔
      ∀ (E : IntermediateField K L), FiniteDimensional K E →
        letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
        haveI : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
        IsImmediate K E := by
  constructor
  · intro himm E _
    let := ValuativeRel.comap (algebraMap E L); have := ValuativeExtension.of_comap E L
    have := valuativeExtension_comap_intermediateField E
    refine isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun a ha ↦ ?_
    obtain ⟨c, hc⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp himm
      (algebraMap E L a) ((map_ne_zero (algebraMap E L)).mpr ha)
    refine ⟨c, (mapValueGroupWithZero_strictMono (A := E) (B := L)).lt_iff_lt.mp ?_⟩
    rwa [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_sub, ← IsScalarTower.algebraMap_apply K E L]
  · intro h
    refine isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun a ha ↦ ?_
    let E : IntermediateField K L := IntermediateField.adjoin K ({a} : Set L)
    have hE := finiteDimensional_adjoin (K := K) {a} (Set.finite_singleton a)
    let := ValuativeRel.comap (algebraMap E L); have := ValuativeExtension.of_comap E L
    have := valuativeExtension_comap_intermediateField E
    let aE : E := ⟨a, IntermediateField.subset_adjoin K ({a} : Set L) (Set.mem_singleton a)⟩
    obtain ⟨c, hc⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp (h E hE) aE
      (fun h0 ↦ ha (congrArg Subtype.val h0))
    have hlt := (mapValueGroupWithZero_strictMono (A := E) (B := L)) hc
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_sub, ← IsScalarTower.algebraMap_apply K E L] at hlt
    exact ⟨c, hlt⟩

/-- **Kuhlmann, Lemma 8.1(b)**: in an immediate extension `L | K`, the support of `at(a, K)`
for `a ∉ K` has no least element (additive: no maximum). -/
theorem not_isLeast_support_of_isImmediate
    (himm : IsImmediate K L) {a : L} (ha : a ∉ Set.range (algebraMap K L))
    {α : ValueGroupWithZero K} (hα : α ∈ (approxType K a).support) :
    ∃ β ∈ (approxType K a).support, β < α := by
  obtain ⟨c, hc⟩ := Set.mem_ofPred_eq.mp hα; rw [mem_approxType_ball] at hc
  have hne : a - algebraMap K L c ≠ 0 := fun h0 ↦ ha ⟨c, (sub_eq_zero.mp h0).symm⟩
  obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp himm _ hne
  rw [show (a - algebraMap K L c) - algebraMap K L d =
    a - algebraMap K L (c + d) by rw [map_add]; ring] at hd
  obtain ⟨β, hβ⟩ := himm.1 (valuation L (a - algebraMap K L (c + d)))
  exact ⟨β, Set.mem_ofPred_eq.mpr ⟨c + d, mem_approxType_ball.mpr (le_of_eq hβ.symm)⟩,
    (mapValueGroupWithZero_strictMono (A := K) (B := L)).lt_iff_lt.mp
      (by rw [hβ]; exact lt_of_lt_of_le hd hc)⟩

/-- **Kuhlmann, Lemma 8.1(c)**: `L | K` is immediate iff every `a : L` has an immediate
approximation type over `K`. -/
theorem isImmediate_iff_forall_isImmediateType :
    IsImmediate K L ↔ ∀ a : L, (approxType K a).IsImmediateType := by
  constructor
  · intro himm a
    refine ⟨(approxType_isValueImmediate_iff a).mpr fun c ↦ ?_, fun α hα ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨α, hα⟩ := himm.1 (valuation L (a - algebraMap K L c)); exact ⟨α, hα.symm⟩
    · rw [mem_approxType_ball] at hc
      by_cases h0 : a - algebraMap K L c = 0
      · refine ⟨c, mem_approxType_openBall.mpr ?_⟩
        rw [h0, map_zero]
        exact bot_lt_iff_ne_bot.mpr ((map_ne_zero (mapValueGroupWithZero K L)).mpr hα)
      · obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp himm _ h0
        refine ⟨c + d, mem_approxType_openBall.mpr ?_⟩
        rw [show a - algebraMap K L (c + d) =
          (a - algebraMap K L c) - algebraMap K L d by rw [map_add]; ring]
        exact lt_of_lt_of_le hd hc
  · intro h
    refine isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun a ha ↦ ?_
    obtain ⟨α, hle, hnlt⟩ := (h a).1 0
    have hval : valuation L a = mapValueGroupWithZero K L α := by
      simpa using le_antisymm (mem_approxType_ball.mp hle)
        (le_of_not_gt (mt mem_approxType_openBall.mpr hnlt))
    have hα : α ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hval; exact ha ((Valuation.zero_iff _).mp hval)
    obtain ⟨c, hc⟩ := (h a).2 α hα ⟨0, hle⟩; rw [mem_approxType_openBall] at hc
    exact ⟨c, by rwa [← hval] at hc⟩

/-- **Kuhlmann, Lemma 8.1(d)**: for `a ∉ K`, `at(a, K)` is immediate iff `{v(a - c) | c ∈ K}`
has no least element (additive: no maximum). -/
theorem isImmediateType_approxType_iff {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    (approxType K a).IsImmediateType ↔
      ∀ c : K, ∃ c' : K,
        valuation L (a - algebraMap K L c') < valuation L (a - algebraMap K L c) := by
  constructor
  · intro himm c
    obtain ⟨α, hle, hnlt⟩ := himm.1 c
    have hval : valuation L (a - algebraMap K L c) = mapValueGroupWithZero K L α :=
      le_antisymm (mem_approxType_ball.mp hle)
        (le_of_not_gt (mt mem_approxType_openBall.mpr hnlt))
    have hα : α ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hval
      exact ha ⟨c, (sub_eq_zero.mp ((Valuation.zero_iff _).mp hval)).symm⟩
    obtain ⟨c', hc'⟩ := himm.2 α hα ⟨c, hle⟩; rw [mem_approxType_openBall] at hc'
    exact ⟨c', by rwa [← hval] at hc'⟩
  · intro h
    refine ⟨(approxType_isValueImmediate_iff a).mpr fun c ↦ ?_, fun α _ ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨c', hc'⟩ := h c
      refine ⟨valuation K (c' - c), ?_⟩
      rw [mapValueGroupWithZero_valuation, show algebraMap K L (c' - c) =
        (a - algebraMap K L c) - (a - algebraMap K L c') by rw [map_sub]; ring]
      exact (Valuation.map_sub_eq_of_lt_left (valuation L) hc').symm
    · obtain ⟨c', hc'⟩ := h c
      exact ⟨c', mem_approxType_openBall.mpr (lt_of_lt_of_le hc' (mem_approxType_ball.mp hc))⟩

/-- **Kuhlmann, Lemma 8.2**: in a vs-defectless extension `L | K`, no `a ∉ K` has an
immediate approximation type over `K`. -/
theorem not_isImmediateType_of_isVsDefectless
    (h : IsVsDefectless K L) {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    ¬ (approxType K a).IsImmediateType := fun himm ↦ by
  obtain ⟨c, hc⟩ := exists_min_valuation_sub_of_isVsDefectless h a
  obtain ⟨c', hc'⟩ := (isImmediateType_approxType_iff ha).mp himm c
  exact not_lt_of_ge (hc c') hc'

/-- **Kuhlmann, Lemma 8.3(a)**: an algebraic extension `L | K` is dense iff `K` is dense in
every finite subextension `E | K`. -/
theorem isValuativelyDenseIn_iff_forall_finite_intermediateField [Algebra.IsAlgebraic K L] :
    IsValuativelyDenseIn K L ↔
      ∀ (E : IntermediateField K L), FiniteDimensional K E →
        letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
        haveI : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
        IsValuativelyDenseIn K E := by
  constructor
  · intro hd E _
    let := ValuativeRel.comap (algebraMap E L); have := ValuativeExtension.of_comap E L
    have := valuativeExtension_comap_intermediateField E
    intro a β hβ
    obtain ⟨c, hc⟩ := hd (algebraMap E L a) (mapValueGroupWithZero E L β)
      ((map_ne_zero (mapValueGroupWithZero E L)).mpr hβ)
    refine ⟨c, (mapValueGroupWithZero_strictMono (A := E) (B := L)).lt_iff_lt.mp ?_⟩
    rwa [mapValueGroupWithZero_valuation, map_sub, ← IsScalarTower.algebraMap_apply K E L]
  · intro h a β hβ
    obtain ⟨b, hb⟩ := valuation_surjective (K := L) β
    let E : IntermediateField K L := IntermediateField.adjoin K ({a, b} : Set L)
    have hE := finiteDimensional_adjoin (K := K) {a, b} ((Set.finite_singleton b).insert a)
    let := ValuativeRel.comap (algebraMap E L); have := ValuativeExtension.of_comap E L
    have := valuativeExtension_comap_intermediateField E
    let aE : E := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_insert a {b})⟩
    let bE : E :=
      ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
    have hβE : valuation E bE ≠ 0 := fun h0 ↦ by
      have h1 : mapValueGroupWithZero E L (valuation E bE) = 0 := by rw [h0, map_zero]
      rw [mapValueGroupWithZero_valuation] at h1; exact hβ (hb.symm.trans h1)
    obtain ⟨c, hc⟩ := h E hE aE (valuation E bE) hβE
    have hlt := (mapValueGroupWithZero_strictMono (A := E) (B := L)) hc
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_sub, ← IsScalarTower.algebraMap_apply K E L] at hlt
    change valuation L (a - algebraMap K L c) < valuation L b at hlt; exact ⟨c, hb ▸ hlt⟩

/-- **Kuhlmann, Lemma 8.3(b)**: if `K` is dense in `L` and `a ∉ K`, then the support of
`at(a, K)` is `{α | α ≠ 0}`. -/
theorem support_eq_ne_zero_of_isValuativelyDenseIn
    (hd : IsValuativelyDenseIn K L) {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    (approxType K a).support = {α | α ≠ 0} := by
  ext α; simp only [ApproximationType.support, Set.mem_ofPred_eq]
  refine ⟨fun hne h0 ↦ ha ((approxType_isTrivial_iff a).mp (by rwa [h0] at hne)),
    fun hα ↦ ?_⟩
  obtain ⟨c, hc⟩ := hd a (mapValueGroupWithZero K L α)
    ((map_ne_zero (mapValueGroupWithZero K L)).mpr hα)
  exact ⟨c, mem_approxType_ball.mpr (le_of_lt hc)⟩

/-- **Kuhlmann, Lemma 8.3(c)**: `K` is dense in `L` iff every `a : L` has a completion type
over `K`. -/
theorem isValuativelyDenseIn_iff_forall_isCompletionType :
    IsValuativelyDenseIn K L ↔ ∀ a : L, (approxType K a).IsCompletionType := by
  constructor
  · intro hd a
    have himm : IsImmediate K L :=
      isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun x hx ↦
        hd x (valuation L x) ((Valuation.ne_zero_iff _).mpr hx)
    refine ⟨isImmediate_iff_forall_isImmediateType.mp himm a, fun α hα ↦ ?_⟩
    obtain ⟨c, hc⟩ := hd a (mapValueGroupWithZero K L α)
      ((map_ne_zero (mapValueGroupWithZero K L)).mpr hα)
    exact Set.mem_ofPred_eq.mpr ⟨c, mem_approxType_ball.mpr (le_of_lt hc)⟩
  · intro h a β hβ
    obtain ⟨α, hα⟩ := (isImmediate_iff_forall_isImmediateType.mpr fun x ↦ (h x).1).1 β
    have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hα; exact hβ hα.symm
    obtain ⟨c, hc⟩ := (h a).1.2 α hα0 (Set.mem_ofPred_eq.mp ((h a).2 α hα0))
    exact ⟨c, by rwa [mem_approxType_openBall, hα] at hc⟩

/-- **Kuhlmann, Lemma 8.4**: every immediate extension of a discrete rank-at-most-one valued
field is dense. -/
theorem isValuativelyDenseIn_of_isImmediate_of_isDiscrete
    [IsDiscrete K] [IsRankLeOne K] (himm : IsImmediate K L) :
    IsValuativelyDenseIn K L := by
  refine isValuativelyDenseIn_iff_forall_isCompletionType.mpr fun a ↦ ?_
  by_cases ha : a ∈ Set.range (algebraMap K L)
  · rcases ha with ⟨c, rfl⟩; exact approxType_isCompletionType_algebraMap c
  refine ⟨isImmediate_iff_forall_isImmediateType.mp himm a, fun α hα ↦ ?_⟩
  obtain ⟨γ₀, hγ₀_mem, _⟩ := (isImmediate_iff_forall_isImmediateType.mp himm a).1 0
  have hγ₀_supp : γ₀ ∈ (approxType K a).support := Set.mem_ofPred_eq.mpr ⟨0, hγ₀_mem⟩
  have hne0 : ∀ γ ∈ (approxType K a).support, γ ≠ 0 := fun γ hγ h0 ↦
    ha ((approxType_isTrivial_iff a).mp (by
      rw [ApproximationType.support, Set.mem_ofPred_eq, h0] at hγ; exact hγ))
  have hstep : ∀ n : ℕ, ∃ γ ∈ (approxType K a).support,
      γ ≤ γ₀ * uniformizer K ^ n := by
    intro n; induction n with
    | zero => exact ⟨γ₀, hγ₀_supp, by simp⟩
    | succ n ih =>
      obtain ⟨γ, hγ_supp, hγ_le⟩ := ih; have hγ : γ ≠ 0 := hne0 γ hγ_supp
      obtain ⟨δ, hδ_supp, hδγ⟩ := not_isLeast_support_of_isImmediate himm ha hγ_supp
      have hdiv_le : δ / γ ≤ uniformizer K :=
        le_uniformizer_iff.mpr ((div_lt_one₀ (bot_lt_iff_ne_bot.mpr hγ)).mpr hδγ)
      refine ⟨δ, hδ_supp, ?_⟩
      calc δ = γ * (δ / γ) := (mul_div_cancel₀ δ hγ).symm
        _ ≤ γ * uniformizer K := by gcongr
        _ ≤ (γ₀ * uniformizer K ^ n) * uniformizer K := by gcongr
        _ = γ₀ * uniformizer K ^ (n + 1) := by rw [pow_succ, mul_assoc]
  rcases eq_or_ne (uniformizer K) 0 with hπ | hπ
  · obtain ⟨γ, hγ_supp, hγ_le⟩ := hstep 1; rw [pow_one, hπ, mul_zero] at hγ_le
    exact (hne0 γ hγ_supp (le_antisymm hγ_le bot_le)).elim
  · let π : (ValueGroupWithZero K)ˣ := Units.mk0 (uniformizer K) hπ
    have hπlt : π < 1 := by change uniformizer K < 1; exact uniformizer_lt_one
    let u₀ : (ValueGroupWithZero K)ˣ := Units.mk0 γ₀ (hne0 γ₀ hγ₀_supp)
    let uα : (ValueGroupWithZero K)ˣ := Units.mk0 α hα
    obtain ⟨N, hN⟩ := exists_pow_lt hπlt (uα / u₀)
    have hNu : u₀ * π ^ N < uα := by rw [mul_comm]; exact (lt_div_iff_mul_lt).mp hN
    have hNle : γ₀ * uniformizer K ^ N ≤ α := by
      change u₀.val * (π ^ N).val < uα.val at hNu; simpa [u₀, uα, π] using le_of_lt hNu
    obtain ⟨γ, hγ_supp, hγ_le⟩ := hstep N
    exact (approxType K a).mem_support_of_le (hγ_le.trans hNle) hγ_supp
end Extension

section AlgebraicAndMaximality
variable {K : Type u} [Field K] [ValuativeRel K]

/-- `A.Eventually P` (`c ↗ A ⇒ P(c)`): `P` holds on some nonempty closed ball of nonzero
radius in `A`. (Kuhlmann, §8.6) -/
def ApproximationType.Eventually (A : ApproximationType K) (P : K → Prop) : Prop :=
  ∃ α, α ≠ 0 ∧ α ∈ A.support ∧ ∀ z ∈ A.ball α, P z

/-- `A` *fixes the value* of `f` if `v(f(c))` is eventually constant along `A`. -/
def ApproximationType.FixesVal (A : ApproximationType K) (f : Polynomial K) : Prop :=
  ∃ γ, A.Eventually (fun c ↦ valuation K (f.eval c) = γ)

/-- An immediate type is *transcendental* if it fixes the value of every `f : Polynomial K`. -/
def ApproximationType.IsTranscendentalType (A : ApproximationType K) : Prop :=
  A.IsImmediateType ∧ ∀ f : Polynomial K, A.FixesVal f

/-- An immediate type is *algebraic* if some `f : Polynomial K` does not have fixed value. -/
def ApproximationType.IsAlgebraicType (A : ApproximationType K) : Prop :=
  A.IsImmediateType ∧ ¬ ∀ f : Polynomial K, A.FixesVal f

private lemma isTrivial_of_isSphericallyComplete (hSC : IsSphericallyComplete (K := K))
    (A : ApproximationType K) (himm : A.IsImmediateType) : A.IsTrivial := by
  by_contra hnt
  choose α hα_mem hα_not using himm.1
  have hα_ne : ∀ i : K, α i ≠ 0 := fun i h0 ↦ hnt ⟨i, h0 ▸ hα_mem i⟩
  choose y hy using fun i : K ↦ himm.2 (α i) (hα_ne i) ⟨i, hα_mem i⟩
  let γ : K → K := fun i ↦ y i - i
  have hγ_val : ∀ i : K, valuation K (γ i) = α i := fun i ↦ le_antisymm
    (Set.mem_ofPred_eq.mp (show y i ∈ closedBallV i (α i) by
      rw [← A.ball_eq_closedBallV (hα_mem i)]; exact A.openBall_subset_ball (α i) (hy i)))
    (by have hni : i ∉ openBallV (y i) (α i) := by
          rw [← A.openBall_eq_openBallV (hy i)]; exact hα_not i
        have hge' : α i ≤ valuation K (i - y i) := le_of_not_gt (mt Set.mem_ofPred_eq.mpr hni)
        rwa [← Valuation.map_neg (valuation K), neg_sub] at hge')
  have hball_eq : ∀ i : K, closedBall i (γ i) = A.ball (α i) := fun i ↦ by
    rw [A.ball_eq_closedBallV (hα_mem i)]; ext a
    simp only [closedBall, closedBallV, Set.mem_ofPred_eq, (valuation K).vle_iff_le, hγ_val]
  obtain ⟨x, hx⟩ :=
    hSC (fun i ↦ i) γ (fun i ↦ ⟨i, centre_mem_closedBall i (γ i)⟩) fun i j ↦ by
      dsimp only; rw [hball_eq i, hball_eq j]
      exact (le_total (α i) (α j)).imp A.ball_mono A.ball_mono
  have hlt : α (y x) < α x := by
    by_contra hle
    exact (le_of_not_gt hle).eq_or_lt.elim (fun heq ↦ hα_not (y x) (heq ▸ hy x)) fun hgt ↦
      hα_not (y x) (A.ball_subset_openBall hgt (A.openBall_subset_ball (α x) (hy x)))
  exact hα_not x (A.ball_subset_openBall hlt (hball_eq (y x) ▸ Set.mem_iInter.mp hx (y x)))

/-- **Kuhlmann, Theorem 8.27**: a valued field is maximal iff every immediate approximation
type over `K` is trivial. -/
theorem isMaximalField_iff_forall_isTrivial_of_isImmediateType :
    IsMaximalField K ↔ ∀ A : ApproximationType K, A.IsImmediateType → A.IsTrivial :=
  ⟨fun hK ↦ isTrivial_of_isSphericallyComplete hK.isSphericallyComplete,
   fun h _ _ _ _ _ himm x ↦ (approxType_isTrivial_iff x).mp
     (h (approxType K x) (isImmediate_iff_forall_isImmediateType.mp himm x))⟩

/-- A valued field is spherically complete iff every immediate approximation type over `K` is
trivial. (Kuhlmann, Lemma 1.38 / Theorems 8.27–8.28) -/
theorem isSphericallyComplete_iff_forall_isTrivial_of_isImmediateType :
    IsSphericallyComplete (K := K) ↔
      ∀ A : ApproximationType K, A.IsImmediateType → A.IsTrivial :=
  ⟨isTrivial_of_isSphericallyComplete,
   fun h ↦ (isMaximalField_iff_forall_isTrivial_of_isImmediateType.mpr h).isSphericallyComplete⟩
end AlgebraicAndMaximality

end ValuativeRel
