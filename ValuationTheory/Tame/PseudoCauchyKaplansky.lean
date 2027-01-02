/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PseudoCauchyBasic
public import ValuationTheory.Tame.ApproximationTypeAlgebraic

/-!
# Pseudo-Cauchy sequences: polynomials and Kaplansky's theorems (Kuhlmann, §§8.3–8.4)

Formalizes Kuhlmann Chapter 8 §8.3 (Proposition 8.11, Lemmas 8.12–8.13, transcendental type and
associated minimal polynomials) and §8.4 (Kaplansky Theorems 8.17, 8.18, and 8.19), bridged
through the approximation-type theorems 8.24, 8.26, and 8.27.

## References

* [I. Kaplansky, *Maximal fields with valuations*][kaplansky1942].
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§§8.3–8.4).
-/

@[expose] public section

open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u

namespace ValuativeRel

section Section8_3
variable {K : Type u} [Field K] [ValuativeRel K]

private lemma exists_ge_finset' {ι α : Type*} [LinearOrder ι] (s : Finset α) (i₀ : ι)
    (f : α → ι) : ∃ j : ι, i₀ ≤ j ∧ ∀ x ∈ s, f x ≤ j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, le_rfl, fun _ h ↦ by simp at h⟩
  | insert a t _ ih =>
    obtain ⟨j, hj0, hjt⟩ := ih
    exact ⟨max j (f a), hj0.trans (le_max_left _ _), fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ le_max_right _ _)
        fun hxt ↦ (hjt x hxt).trans (le_max_left _ _)⟩

private lemma pow_lt_pow_of_lt' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} (hab : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa only [zero_add, pow_one] using hab
    | succ m =>
      calc a ^ (m + 1 + 1) = a ^ (m + 1) * a := by rw [pow_succ]
        _ ≤ a ^ (m + 1) * b := mul_le_mul_of_nonneg_left hab.le zero_le
        _ < b ^ (m + 1) * b :=
          mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) (lt_of_le_of_lt zero_le hab)
        _ = b ^ (m + 1 + 1) := by rw [← pow_succ]

/-- **Kuhlmann, Lemma 8.12**: if a pseudo-Cauchy sequence `c` has no pseudo-limit in `K` and does
not fix the value of `f : K[X]`, then in any algebraically closed valued extension `Ω | K`, `f`
has a root that is a pseudo-limit of `c`. -/
theorem IsPseudoCauchy.exists_root_isPseudoLimit_of_not_fixesVal
    {Ω : Type u} [Field Ω] [Algebra K Ω] [ValuativeRel Ω] [ValuativeExtension K Ω]
    [IsAlgClosed Ω] {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ a : K, IsPseudoLimitIn c a)
    {f : K[X]} (hf : ¬ IsPseudoCauchy.FixesVal c f) :
    ∃ r : Ω, aeval r f = 0 ∧ IsPseudoLimit c r := by
  have hfA : ¬ hc.toApproximationType.FixesVal f :=
    mt (hc.fixesVal_iff_toApproximationType_fixesVal hnl f).mpr hf
  have hnt : ¬ hc.toApproximationType.IsTrivial :=
    mt hc.toApproximationType_isTrivial_iff.mp hnl
  obtain ⟨r, hrf, hrA⟩ := exists_root_approxType_eq_of_not_fixesVal (Ω := Ω)
    hc.toApproximationType_isImmediateType hnt hfA
  exact ⟨r, hrf, (hc.isPseudoLimit_iff_approxType_eq hnl).mpr hrA⟩

/-- **Kuhlmann, Proposition 8.11 (valuation dichotomy)**: for any pseudo-Cauchy sequence `c` and
polynomial `f : K[X]`, either `v(f(c i))` is eventually constant, or `v(f(c i))` is eventually
strictly decreasing (multiplicative convention). -/
theorem IsPseudoCauchy.fixesVal_or_eventually_strictAnti_eval
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (f : K[X]) :
    IsPseudoCauchy.FixesVal c f ∨
      ∃ i₀ : ι, ∀ ⦃i j : ι⦄, i₀ ≤ i → i < j →
        valuation K (f.eval (c j)) < valuation K (f.eval (c i)) := by
  classical
  obtain ⟨i_init⟩ := ‹Nonempty ι›
  by_cases hf : f = 0
  · exact Or.inl ⟨0, i_init, fun _ _ ↦ by simp [hf]⟩
  let Ω := AlgebraicClosure K
  obtain ⟨wΩ, hwΩ⟩ := ValuativeExtension.exists_valuativeRel K Ω
  let : ValuativeRel Ω := wΩ; have : ValuativeExtension K Ω := hwΩ
  let f' : Polynomial Ω := f.map (algebraMap K Ω); have hf' : f' ≠ 0 := map_ne_zero hf
  have hsp : f'.Splits := IsAlgClosed.splits f'
  let s₁ : Multiset Ω := f'.roots.filter (fun z ↦ IsPseudoLimit c z)
  let s₂ : Multiset Ω := f'.roots.filter (fun z ↦ ¬ IsPseudoLimit c z)
  have hiz_ex : ∀ z : Ω, ∃ j : ι, z ∈ s₂ → ∀ i : ι, j ≤ i →
      valuation Ω (z - algebraMap K Ω (c i)) =
        valuation Ω (z - algebraMap K Ω (c j)) := fun z ↦
    if hz : z ∈ s₂ then (hc.isPseudoLimit_or_eventually_val_sub_eq z).elim
      (fun hlim ↦ ((Multiset.mem_filter.mp hz).2 hlim).elim)
      fun ⟨j, hj⟩ ↦ ⟨j, fun _ ↦ hj⟩
    else ⟨i_init, fun h ↦ (hz h).elim⟩
  choose iz hiz using hiz_ex
  obtain ⟨i₀, _, hi₀⟩ := exists_ge_finset' s₂.toFinset i_init iz
  let C₀ : ValueGroupWithZero Ω := valuation Ω f'.leadingCoeff *
    (s₂.map (fun z ↦ valuation Ω (z - algebraMap K Ω (c (iz z))))).prod
  have hC₀ : C₀ ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr (leadingCoeff_ne_zero.mpr hf'))
    (Multiset.prod_ne_zero fun h0 ↦ by
      obtain ⟨z, hz, hv0⟩ := Multiset.mem_map.mp h0; obtain ⟨j, hj⟩ := exists_gt (iz z)
      have h1 : z = algebraMap K Ω (c (iz z)) :=
        sub_eq_zero.mp ((Valuation.zero_iff _).mp hv0)
      have h2 : z = algebraMap K Ω (c j) :=
        sub_eq_zero.mp ((Valuation.zero_iff _).mp ((hiz z hz j hj.le).trans hv0))
      have heq : c (iz z) = c j := (algebraMap K Ω).injective (h1.symm.trans h2)
      exact hc.radius_ne_zero (iz z) (by rw [← hc.radius_eq hj, heq, sub_self, map_zero]))
  have hprod : ∀ i : ι, i₀ ≤ i → mapValueGroupWithZero K Ω (valuation K (f.eval (c i))) =
      C₀ * (mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card := fun i hi ↦ by
    rw [mapValueGroupWithZero_valuation]
    have hev := hsp.eval_eq_prod_roots (algebraMap K Ω (c i))
    rw [eval_map_algebraMap, aeval_algebraMap_apply] at hev
    rw [show algebraMap K Ω (f.eval (c i)) =
        f'.leadingCoeff * (f'.roots.map (algebraMap K Ω (c i) - ·)).prod from hev,
      map_mul, map_multiset_prod, Multiset.map_map,
      ← Multiset.filter_add_not (fun z ↦ IsPseudoLimit c z) f'.roots,
      Multiset.map_add, Multiset.prod_add]
    have hs₁ : (s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod =
        (mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card := by
      rw [show s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·)) =
          s₁.map (fun _ ↦ mapValueGroupWithZero K Ω (hc.radius i)) from
        Multiset.map_congr rfl fun z hz ↦
          (Valuation.map_sub_swap (valuation Ω) (algebraMap K Ω (c i)) z).trans
            (hc.isPseudoLimit_iff_val_sub_eq_radius.mp (Multiset.mem_filter.mp hz).2 i),
        Multiset.map_const', Multiset.prod_replicate]
    have hs₂ : (s₂.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod =
        (s₂.map (fun z ↦ valuation Ω (z - algebraMap K Ω (c (iz z))))).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦
        (Valuation.map_sub_swap (valuation Ω) (algebraMap K Ω (c i)) z).trans
          (hiz z hz i ((hi₀ z (Multiset.mem_toFinset.mpr hz)).trans hi)))
    change valuation Ω f'.leadingCoeff *
      ((s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod *
       (s₂.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod) = _
    rw [hs₁, hs₂,
      mul_comm ((mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card), ← mul_assoc]
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := Ω)
  rcases Nat.eq_zero_or_pos s₁.card with h0 | hpos
  · exact Or.inl ⟨valuation K (f.eval (c i₀)), i₀, fun i hi ↦ hm.injective (by
      rw [hprod i hi, hprod i₀ le_rfl, h0, pow_zero, pow_zero])⟩
  · exact Or.inr ⟨i₀, fun i j hi hij ↦ hm.lt_iff_lt.mp (by
      rw [hprod j (hi.trans hij.le), hprod i hi]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_of_lt' (hm (hc.radius_strictAnti hij)) hpos)
        (bot_lt_iff_ne_bot.mpr hC₀))⟩

/-- **Kuhlmann, Lemma 8.13**: `a ∈ K` is a pseudo-limit of `c` in `K` iff `c` does not fix the
value of `X - C a`. -/
lemma IsPseudoCauchy.isPseudoLimitIn_iff_not_fixesVal_X_sub_C
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (a : K) :
    IsPseudoLimitIn c a ↔ ¬ IsPseudoCauchy.FixesVal c (X - Polynomial.C a) := by
  constructor
  · intro ha ⟨γ, i₀, hi₀⟩
    obtain ⟨j, hj⟩ := exists_gt i₀
    have h1 := hi₀ i₀ le_rfl; have h2 := hi₀ j hj.le
    simp only [eval_sub, eval_X, eval_C] at h1 h2
    rw [Valuation.map_sub_swap (valuation K) (c i₀) a] at h1
    rw [Valuation.map_sub_swap (valuation K) (c j) a] at h2
    exact (ha hj).ne (h2.trans h1.symm)
  · intro hnot
    rcases hc.isPseudoLimitIn_or_eventually_val_sub_eq a with ha | ⟨i₀, hi₀⟩
    · exact ha
    · exfalso
      refine hnot ⟨valuation K (a - c i₀), i₀, fun i hi ↦ ?_⟩
      simp only [eval_sub, eval_X, eval_C]
      rw [Valuation.map_sub_swap (valuation K) (c i) a]
      exact hi₀ i hi

/-- A pseudo-Cauchy sequence `c` is of *transcendental type* if it fixes the value of every
polynomial `f : K[X]` (Kuhlmann, §8.3). -/
def IsPseudoCauchy.IsTranscendentalType {ι : Type*} [LinearOrder ι] (c : ι → K) : Prop :=
  ∀ f : K[X], IsPseudoCauchy.FixesVal c f

/-- A polynomial `f : K[X]` is an *associated minimal polynomial* of a pseudo-Cauchy sequence `c`
if `f` is monic, `c` does not fix the value of `f`, and `c` fixes the value of every polynomial
of strictly smaller degree (Kuhlmann, §8.3). -/
def IsPseudoCauchy.IsAssocMinPoly {ι : Type*} [LinearOrder ι] (c : ι → K) (f : K[X]) : Prop :=
  f.Monic ∧ ¬ IsPseudoCauchy.FixesVal c f ∧
    ∀ g : K[X], g.natDegree < f.natDegree → IsPseudoCauchy.FixesVal c g

/-- When `c` has no pseudo-limit in `K`, `f` is an associated minimal polynomial of `c` iff it is
an associated minimal polynomial of `hc.toApproximationType`. -/
lemma IsPseudoCauchy.isAssocMinPoly_iff_toApproximationType
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ a : K, IsPseudoLimitIn c a) {f : K[X]} :
    IsPseudoCauchy.IsAssocMinPoly c f ↔ hc.toApproximationType.IsAssocMinPoly f := by
  simp only [IsPseudoCauchy.IsAssocMinPoly, ApproximationType.IsAssocMinPoly,
    hc.fixesVal_iff_toApproximationType_fixesVal hnl]

/-- A pseudo-Cauchy sequence of transcendental type has no pseudo-limit in `K`. -/
lemma IsPseudoCauchy.not_exists_isPseudoLimitIn_of_isTranscendentalType
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (htr : IsPseudoCauchy.IsTranscendentalType c) :
    ¬ ∃ a : K, IsPseudoLimitIn c a := fun ⟨a, ha⟩ ↦
  (hc.isPseudoLimitIn_iff_not_fixesVal_X_sub_C a).mp ha (htr (X - Polynomial.C a))

/-- A pseudo-Cauchy sequence with an associated minimal polynomial of degree `> 1` has no
pseudo-limit in `K`. -/
lemma IsPseudoCauchy.not_exists_isPseudoLimitIn_of_isAssocMinPoly
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) {f : K[X]} (hf : IsPseudoCauchy.IsAssocMinPoly c f)
    (hdeg : 1 < f.natDegree) :
    ¬ ∃ a : K, IsPseudoLimitIn c a := fun ⟨a, ha⟩ ↦
  (hc.isPseudoLimitIn_iff_not_fixesVal_X_sub_C a).mp ha
    (hf.2.2 (X - Polynomial.C a) (by rwa [natDegree_X_sub_C]))

end Section8_3

section Section8_4
variable {K : Type u} [Field K] [ValuativeRel K]

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.17, existence)**: if `c` is a pseudo-Cauchy
sequence of transcendental type over `K`, there exists a valuation on `K(X)` making `K(X) | K`
an immediate extension with `X` a pseudo-limit of `c`. -/
theorem theorem8_17_exists {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (htr : IsPseudoCauchy.IsTranscendentalType c) :
    ∃ (v : ValuativeRel (RatFunc K)), letI := v;
      ∃ (_ : ValuativeExtension K (RatFunc K)),
        IsImmediate K (RatFunc K) ∧ IsPseudoLimit c (RatFunc.X : RatFunc K) := by
  have hnl := hc.not_exists_isPseudoLimitIn_of_isTranscendentalType htr
  have hA : hc.toApproximationType.IsTranscendentalType :=
    ⟨hc.toApproximationType_isImmediateType,
      fun f ↦ (hc.fixesVal_iff_toApproximationType_fixesVal hnl f).mp (htr f)⟩
  have hnt : ¬ hc.toApproximationType.IsTrivial :=
    mt hc.toApproximationType_isTrivial_iff.mp hnl
  obtain ⟨v, hv, himm, hX⟩ := theorem8_24_exists hA hnt
  let : ValuativeRel (RatFunc K) := v; have : ValuativeExtension K (RatFunc K) := hv
  exact ⟨v, hv, himm, (hc.isPseudoLimit_iff_approxType_eq hnl).mpr hX⟩

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.17, uniqueness)**: any pseudo-limit `y : L` of a
transcendental-type pseudo-Cauchy sequence `c` over `K` is transcendental over `K`, and
`K(X) ≃ₐ[K] K(y)` sending `X ↦ y` preserves the valuation. -/
theorem theorem8_17_unique {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) (htr : IsPseudoCauchy.IsTranscendentalType c)
    {y : L} (hy : IsPseudoLimit c y) :
    Transcendental K y ∧
      ∃ e : RatFunc K ≃ₐ[K] IntermediateField.adjoin K ({y} : Set L),
        (e RatFunc.X : L) = y ∧
        ∀ φ : RatFunc K,
          valuation L (e φ : L) =
            mapValueGroupWithZero K L
              (hc.toApproximationType.ratFuncValuation
                ⟨hc.toApproximationType_isImmediateType, fun f ↦
                  (hc.fixesVal_iff_toApproximationType_fixesVal
                    (hc.not_exists_isPseudoLimitIn_of_isTranscendentalType htr) f).mp (htr f)⟩
                (mt hc.toApproximationType_isTrivial_iff.mp
                  (hc.not_exists_isPseudoLimitIn_of_isTranscendentalType htr)) φ) := by
  have hnl := hc.not_exists_isPseudoLimitIn_of_isTranscendentalType htr
  exact theorem8_24_unique
    ⟨hc.toApproximationType_isImmediateType,
      fun f ↦ (hc.fixesVal_iff_toApproximationType_fixesVal hnl f).mp (htr f)⟩
    (mt hc.toApproximationType_isTrivial_iff.mp hnl)
    ((hc.isPseudoLimit_iff_approxType_eq hnl).mp hy)

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.18, existence)**: if `f` is an associated minimal
polynomial of degree `> 1` of a pseudo-Cauchy sequence `c` over `K`, and `y` is a root of `f` in
a field extension `E | K`, then the valuation of `K` extends to `K⟮y⟯` making `K⟮y⟯ | K`
immediate with `y` a pseudo-limit of `c`. -/
theorem theorem8_18_exists {E : Type u} [Field E] [Algebra K E]
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) {f : K[X]} (hf : IsPseudoCauchy.IsAssocMinPoly c f)
    (hdeg : 1 < f.natDegree) {y : E} (hyf : aeval y f = 0) :
    ∃ (v : ValuativeRel (IntermediateField.adjoin K ({y} : Set E))), letI := v;
      ∃ (_ : ValuativeExtension K (IntermediateField.adjoin K ({y} : Set E))),
        IsImmediate K (IntermediateField.adjoin K ({y} : Set E)) ∧
          IsPseudoLimit c (⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ :
            IntermediateField.adjoin K ({y} : Set E)) := by
  have hnl := hc.not_exists_isPseudoLimitIn_of_isAssocMinPoly hf hdeg
  have hfA := (hc.isAssocMinPoly_iff_toApproximationType hnl).mp hf
  have hA : hc.toApproximationType.IsAlgebraicType :=
    ⟨hc.toApproximationType_isImmediateType, fun h ↦ hfA.2.1 (h f)⟩
  have hnt : ¬ hc.toApproximationType.IsTrivial :=
    mt hc.toApproximationType_isTrivial_iff.mp hnl
  obtain ⟨v, hv, himm, hyA⟩ := theorem8_26_exists hA hnt hfA hyf
  let : ValuativeRel (IntermediateField.adjoin K ({y} : Set E)) := v
  have : ValuativeExtension K (IntermediateField.adjoin K ({y} : Set E)) := hv
  exact ⟨v, hv, himm, (hc.isPseudoLimit_iff_approxType_eq hnl).mpr hyA⟩

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.18, uniqueness)**: any `K`-algebra equivalence
`K⟮y⟯ ≃ₐ[K] K⟮z⟯` sending `y ↦ z` between two pseudo-limit realizations of an
associated minimal polynomial `f` of degree `> 1` preserves the valuation. -/
theorem theorem8_18_unique {L₁ L₂ : Type u} [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [ValuativeRel L₁] [ValuativeRel L₂]
    [ValuativeExtension K L₁] [ValuativeExtension K L₂]
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {c : ι → K}
    (hc : IsPseudoCauchy c) {f : K[X]} (hf : IsPseudoCauchy.IsAssocMinPoly c f)
    (hdeg : 1 < f.natDegree) {y : L₁} {z : L₂}
    (hyf : aeval y f = 0) (hy : IsPseudoLimit c y) (hz : IsPseudoLimit c z)
    (e : IntermediateField.adjoin K ({y} : Set L₁) ≃ₐ[K]
      IntermediateField.adjoin K ({z} : Set L₂))
    (he : (e ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ : L₂) = z) :
    ∀ a b : IntermediateField.adjoin K ({y} : Set L₁),
      (a : L₁) ≤ᵥ (b : L₁) ↔ (e a : L₂) ≤ᵥ (e b : L₂) := by
  have hnl := hc.not_exists_isPseudoLimitIn_of_isAssocMinPoly hf hdeg
  exact theorem8_26_unique hc.toApproximationType_isImmediateType
    (mt hc.toApproximationType_isTrivial_iff.mp hnl)
    ((hc.isAssocMinPoly_iff_toApproximationType hnl).mp hf)
    hyf ((hc.isPseudoLimit_iff_approxType_eq hnl).mp hy)
    ((hc.isPseudoLimit_iff_approxType_eq hnl).mp hz) e he

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.19)**: a valued field `K` is maximal iff every
pseudo-Cauchy sequence in `K` (indexed by a nonempty linear order without maximum) admits a
pseudo-limit in `K`. -/
theorem isMaximalField_iff_forall_exists_isPseudoLimitIn :
    IsMaximalField K ↔
      ∀ (ι : Type u) [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι] (c : ι → K),
        IsPseudoCauchy c → ∃ a : K, IsPseudoLimitIn c a := by
  constructor
  · intro hK ι _ _ _ c hc
    exact hc.toApproximationType_isTrivial_iff.mp
      (isMaximalField_iff_forall_isTrivial_of_isImmediateType.mp hK
        hc.toApproximationType hc.toApproximationType_isImmediateType)
  · intro h
    refine isMaximalField_iff_forall_isTrivial_of_isImmediateType.mpr fun A himm ↦ ?_
    by_contra hnt
    let S := {α : ValueGroupWithZero K // α ≠ 0 ∧ (A.ball α \ A.openBall α).Nonempty}
    let ι := OrderDual S
    obtain ⟨α₀, h0_ball, h0_not⟩ := himm.1 0
    have hα₀ : α₀ ≠ 0 := fun h0 ↦ hnt ⟨0, by rwa [h0] at h0_ball⟩
    have : Nonempty ι := ⟨OrderDual.toDual ⟨α₀, hα₀, ⟨0, h0_ball, h0_not⟩⟩⟩
    have : NoMaxOrder ι := ⟨fun x ↦ by
      obtain ⟨z, hz_ball, _⟩ := (OrderDual.ofDual x).2.2
      obtain ⟨y, hy_open⟩ :=
        himm.2 (OrderDual.ofDual x).1 (OrderDual.ofDual x).2.1 ⟨z, hz_ball⟩
      obtain ⟨β, hy_ball, hy_not⟩ := himm.1 y
      have hβ0 : β ≠ 0 := fun h0 ↦ hnt ⟨y, by rwa [h0] at hy_ball⟩
      have hβα : β < (OrderDual.ofDual x).1 := by_contra fun hle ↦
        (le_of_not_gt hle).eq_or_lt.elim (fun e ↦ hy_not (e ▸ hy_open)) fun hgt ↦
          hy_not (A.ball_subset_openBall hgt (A.openBall_subset_ball _ hy_open))
      exact ⟨OrderDual.toDual ⟨β, hβ0, ⟨y, hy_ball, hy_not⟩⟩, hβα⟩⟩
    let c : ι → K := fun x ↦ Classical.choose (OrderDual.ofDual x).2.2
    have hc_mem : ∀ x : ι,
        c x ∈ A.ball (OrderDual.ofDual x).1 ∧ c x ∉ A.openBall (OrderDual.ofDual x).1 :=
      fun x ↦ Classical.choose_spec (OrderDual.ofDual x).2.2
    have hval_eq : ∀ ⦃x y : ι⦄, x < y →
        valuation K (c x - c y) = (OrderDual.ofDual x).1 := by
      intro x y hxy
      have hy_open : c y ∈ A.openBall (OrderDual.ofDual x).1 :=
        A.ball_subset_openBall hxy (hc_mem y).1
      have hle : valuation K (c x - c y) ≤ (OrderDual.ofDual x).1 := by
        rw [Valuation.map_sub_swap (valuation K) (c x) (c y)]
        exact Set.mem_ofPred_eq.mp (show c y ∈ closedBallV (c x) (OrderDual.ofDual x).1 by
          rw [← A.ball_eq_closedBallV (hc_mem x).1]; exact A.openBall_subset_ball _ hy_open)
      have hge : (OrderDual.ofDual x).1 ≤ valuation K (c x - c y) :=
        le_of_not_gt (mt Set.mem_ofPred_eq.mpr
          (show c x ∉ openBallV (c y) (OrderDual.ofDual x).1 by
            rw [← A.openBall_eq_openBallV hy_open]; exact (hc_mem x).2))
      exact le_antisymm hle hge
    have hc : IsPseudoCauchy c :=
      isPseudoCauchy_of_strictAnti_radius (γ := fun x ↦ (OrderDual.ofDual x).1)
        (fun _ _ hxy ↦ hxy) hval_eq
    obtain ⟨a, ha⟩ := h ι c hc
    obtain ⟨β, ha_ball, ha_not⟩ := himm.1 a
    have hβ0 : β ≠ 0 := fun h0 ↦ hnt ⟨a, by rwa [h0] at ha_ball⟩
    obtain ⟨y, hy_open⟩ := himm.2 β hβ0 ⟨a, ha_ball⟩
    obtain ⟨δ, hy_ball, hy_not⟩ := himm.1 y
    have hδ0 : δ ≠ 0 := fun h0 ↦ hnt ⟨y, by rwa [h0] at hy_ball⟩
    have hδβ : δ < β := by_contra fun hle ↦
      (le_of_not_gt hle).eq_or_lt.elim (fun e ↦ hy_not (e ▸ hy_open)) fun hgt ↦
        hy_not (A.ball_subset_openBall hgt (A.openBall_subset_ball β hy_open))
    let x : ι := OrderDual.toDual ⟨δ, hδ0, ⟨y, hy_ball, hy_not⟩⟩
    obtain ⟨x', hxx'⟩ := exists_gt x
    have hv : valuation K (a - c x) = δ := (ha.val_sub_eq hxx').trans (hval_eq hxx')
    have haδ : a ∈ A.ball δ := by
      have hcx : c x ∈ A.ball δ := (hc_mem x).1
      rw [A.ball_eq_closedBallV hcx]
      exact Set.mem_ofPred_eq.mpr hv.le
    exact ha_not (A.ball_subset_openBall hδβ haδ)

/-- **Kaplansky's Theorem (Kuhlmann, Theorem 8.19)**: alias for
`isMaximalField_iff_forall_exists_isPseudoLimitIn`. -/
alias theorem8_19 := isMaximalField_iff_forall_exists_isPseudoLimitIn

end Section8_4

end ValuativeRel
