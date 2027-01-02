/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ApproximationTypeTranscendental
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic approximation types: associated minimal polynomials and root limits (Kuhlmann, §8.6)

Establishes general `FixesVal` lemmas for immediate approximation types, defines associated
minimal polynomials (`ApproximationType.IsAssocMinPoly`) of algebraic approximation types,
proves their existence, degree bound `> 1`, and irreducibility, and proves the Ostrowski
root-limit lemma (`exists_root_approxType_eq_of_not_fixesVal`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§8.6).
-/

@[expose] public section

noncomputable section
open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u

namespace ValuativeRel

section FixesVal
variable {K : Type u} [Field K] [ValuativeRel K]

private lemma eventually_of_forall {A : ApproximationType K}
    (himm : A.IsImmediateType) {P : K → Prop} (hP : ∀ c : K, P c) : A.Eventually P := by
  obtain ⟨α, h0, _⟩ := himm.1 0
  exact (eq_or_ne α 0).elim
    (fun hα ↦ ⟨1, one_ne_zero,
      Set.mem_ofPred_eq.mpr ⟨0, A.ball_mono zero_le (by rwa [hα] at h0)⟩,
      fun z _ ↦ hP z⟩)
    (fun hα ↦ ⟨α, hα, Set.mem_ofPred_eq.mpr ⟨0, h0⟩, fun z _ ↦ hP z⟩)

/-- Two approximation types with the same closed and open balls are equal. -/
lemma ApproximationType.ext {A B : ApproximationType K}
    (hb : ∀ α, A.ball α = B.ball α) (ho : ∀ α, A.openBall α = B.openBall α) : A = B := by
  rcases A with ⟨b₁, o₁, _, _, _, _⟩
  rcases B with ⟨b₂, o₂, _, _, _, _⟩
  obtain rfl : b₁ = b₂ := funext hb
  obtain rfl : o₁ = o₂ := funext ho
  rfl

private lemma valuation_sub_eq_of_boundary {A : ApproximationType K} {c₀ c : K}
    {α β : ValueGroupWithZero K} (hball : c₀ ∈ A.ball α) (hnot : c₀ ∉ A.openBall α)
    (hβα : β < α) (hc : c ∈ A.ball β) : valuation K (c - c₀) = α := by
  have hc_open : c ∈ A.openBall α := A.ball_subset_openBall hβα hc
  have hle : valuation K (c - c₀) ≤ α :=
    Set.mem_ofPred_eq.mp (show c ∈ closedBallV c₀ α by
      rw [← A.ball_eq_closedBallV hball]; exact A.openBall_subset_ball α hc_open)
  have hge : α ≤ valuation K (c₀ - c) := le_of_not_gt (mt Set.mem_ofPred_eq.mpr
    (show c₀ ∉ openBallV c α by rw [← A.openBall_eq_openBallV hc_open]; exact hnot))
  rw [← Valuation.map_neg (valuation K), neg_sub] at hge
  exact le_antisymm hle hge

/-- Every immediate approximation type fixes the value of every constant polynomial. -/
lemma ApproximationType.FixesVal.C {A : ApproximationType K}
    (himm : A.IsImmediateType) (c : K) : A.FixesVal (C c) :=
  ⟨valuation K c, eventually_of_forall himm fun _ ↦ by simp⟩

/-- If `A` fixes the values of `f` and `g`, then `A` fixes the value of `f * g`. -/
lemma ApproximationType.FixesVal.mul {A : ApproximationType K} {f g : K[X]}
    (hf : A.FixesVal f) (hg : A.FixesVal g) : A.FixesVal (f * g) := by
  obtain ⟨γ₁, h₁⟩ := hf
  obtain ⟨γ₂, h₂⟩ := hg
  exact ⟨γ₁ * γ₂, (h₁.and h₂).mono fun _ ⟨h1, h2⟩ ↦ by
    rw [eval_mul, map_mul, h1, h2]⟩

/-- Every nontrivial immediate approximation type fixes the value of `X - C c₀`. -/
lemma ApproximationType.FixesVal.X_sub_C {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) (c₀ : K) :
    A.FixesVal (X - Polynomial.C c₀) := by
  obtain ⟨α, hball, hnot⟩ := himm.1 c₀
  obtain ⟨β, hβ0, hβs, hβα⟩ :=
    ApproximationType.exists_lt_ball himm hnt (Set.mem_ofPred_eq.mpr ⟨c₀, hball⟩)
  refine ⟨α, β, hβ0, hβs, fun c hc ↦ ?_⟩
  dsimp only; rw [eval_sub, eval_X, eval_C]
  exact valuation_sub_eq_of_boundary hball hnot hβα hc

/-- The eventual value `v(f(c))` of a polynomial whose value is fixed by `A`. -/
def ApproximationType.FixesVal.val {A : ApproximationType K} {f : K[X]}
    (h : A.FixesVal f) : ValueGroupWithZero K := Classical.choose h

/-- Along `A`, `v(f(c))` eventually equals `h.val`. -/
lemma ApproximationType.FixesVal.eventually_eq {A : ApproximationType K} {f : K[X]}
    (h : A.FixesVal f) : A.Eventually (fun c ↦ valuation K (f.eval c) = h.val) :=
  Classical.choose_spec h

/-- Uniqueness characterization of `h.val`. -/
lemma ApproximationType.FixesVal.val_eq_of_eventually {A : ApproximationType K} {f : K[X]}
    (h : A.FixesVal f) {γ : ValueGroupWithZero K}
    (hγ : A.Eventually (fun c ↦ valuation K (f.eval c) = γ)) : h.val = γ :=
  ApproximationType.FixesVal.unique h.eventually_eq hγ

/-- For a nontrivial immediate type `A`, any nonzero polynomial whose value is fixed by `A`
has nonzero fixed value. -/
lemma ApproximationType.FixesVal.val_ne_zero {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : f ≠ 0)
    (h : A.FixesVal f) : h.val ≠ 0 := by
  classical
  have hev : ∀ r ∈ f.roots.toFinset, A.Eventually (fun c ↦ c ≠ r) := fun r _ ↦ by
    obtain ⟨α, hrα, hr_not⟩ := himm.1 r
    obtain ⟨β, hβ0, hβs, hβα⟩ :=
      ApproximationType.exists_lt_ball himm hnt (Set.mem_ofPred_eq.mpr ⟨r, hrα⟩)
    exact ⟨β, hβ0, hβs, fun c hc hcr ↦ hr_not (A.ball_subset_openBall hβα (hcr ▸ hc))⟩
  obtain ⟨c, hfc, hnr⟩ := (h.eventually_eq.and
    (ApproximationType.Eventually.finset himm f.roots.toFinset hev)).exists
  rw [← hfc, ne_eq, Valuation.zero_iff]
  exact fun h0 ↦ hnr c (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr h0)) rfl

private lemma fixesVal_C_mul_iff {A : ApproximationType K} {u : K} (hu : u ≠ 0) {g : K[X]} :
    A.FixesVal (C u * g) ↔ A.FixesVal g := by
  refine ⟨fun ⟨γ, h⟩ ↦ ⟨(valuation K u)⁻¹ * γ, h.mono fun c hc ↦ ?_⟩,
    fun ⟨γ, h⟩ ↦ ⟨valuation K u * γ, h.mono fun c hc ↦ ?_⟩⟩
  · rw [eval_mul, eval_C, map_mul] at hc
    rw [← hc, inv_mul_cancel_left₀ ((Valuation.ne_zero_iff _).mpr hu)]
  · rw [eval_mul, eval_C, map_mul, hc]

/-- `f : K[X]` is an *associated minimal polynomial* of an approximation type `A` (Kuhlmann,
§8.6) if `f` is monic, `A` does not fix the value of `f`, and `A` fixes the value of every
polynomial of strictly smaller degree. -/
def ApproximationType.IsAssocMinPoly (A : ApproximationType K) (f : K[X]) : Prop :=
  f.Monic ∧ ¬ A.FixesVal f ∧ ∀ g : K[X], g.natDegree < f.natDegree → A.FixesVal g

/-- Every algebraic approximation type admits an associated minimal polynomial. -/
theorem ApproximationType.exists_isAssocMinPoly {A : ApproximationType K}
    (hA : A.IsAlgebraicType) : ∃ f : K[X], A.IsAssocMinPoly f := by
  classical
  have hex : ∃ d : ℕ, ∃ g : K[X], g.natDegree = d ∧ ¬ A.FixesVal g := by
    have hnot := hA.2
    push Not at hnot
    obtain ⟨g, hg⟩ := hnot
    exact ⟨g.natDegree, g, rfl, hg⟩
  obtain ⟨g, hgd, hg⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hg0 : g ≠ 0 := fun h0 ↦ hg (h0 ▸ by simpa using ApproximationType.FixesVal.C hA.1 0)
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  let f : K[X] := C g.leadingCoeff⁻¹ * g
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hf_deg : f.natDegree = d := by
    rw [← hgd, natDegree_mul (C_ne_zero.mpr (inv_ne_zero hlc)) hg0, natDegree_C, zero_add]
  refine ⟨f, hf_monic, fun hf ↦ hg ((fixesVal_C_mul_iff (inv_ne_zero hlc)).mp hf),
    fun q hq ↦ by_contra fun hqn ↦
      Nat.find_min hex (by rwa [hf_deg] at hq) ⟨q, rfl, hqn⟩⟩

/-- Every associated minimal polynomial of a nontrivial immediate type has degree at least `2`. -/
theorem ApproximationType.one_lt_natDegree_of_isAssocMinPoly {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : A.IsAssocMinPoly f) :
    1 < f.natDegree := by
  rcases h : f.natDegree with _ | _ | n
  · exfalso
    exact hf.2.1 (eq_C_of_natDegree_eq_zero h ▸ ApproximationType.FixesVal.C himm (f.coeff 0))
  · have hf_eq : f = X - C (-f.coeff 0) := by
      ext m
      rcases m with _ | _ | m
      · simp
      · have h1 : f.coeff 1 = 1 := by
          simpa [Polynomial.leadingCoeff, h] using hf.1.leadingCoeff
        simp [h1]
      · have hgt : f.natDegree < m + 2 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    exfalso
    exact hf.2.1 (hf_eq ▸ ApproximationType.FixesVal.X_sub_C himm hnt (-f.coeff 0))
  · omega

/-- Every associated minimal polynomial of an immediate approximation type is irreducible. -/
theorem ApproximationType.irreducible_of_isAssocMinPoly {A : ApproximationType K}
    (himm : A.IsImmediateType) {f : K[X]} (hf : A.IsAssocMinPoly f) : Irreducible f := by
  refine ⟨fun hu ↦ hf.2.1 ?_, fun g h hgh ↦ ?_⟩
  · rw [hf.1.eq_one_of_isUnit hu]
    simpa using ApproximationType.FixesVal.C himm 1
  · by_contra hnu
    push Not at hnu
    obtain ⟨hg_nu, hh_nu⟩ := hnu
    have hg0 : g ≠ 0 := fun h0 ↦ hf.1.ne_zero (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 ↦ hf.1.ne_zero (by rw [hgh, h0, mul_zero])
    have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hg_nu <| by
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (Ne.isUnit fun hc ↦
        hg0 (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have hh_pos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hh_nu <| by
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (Ne.isUnit fun hc ↦
        hh0 (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have hdeg : f.natDegree = g.natDegree + h.natDegree := by
      rw [hgh, natDegree_mul hg0 hh0]
    exact hf.2.1 (hgh ▸ (hf.2.2 g (by omega)).mul (hf.2.2 h (by omega)))
end FixesVal

section RootLimit
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [ValuativeRel K] [ValuativeRel Ω] [ValuativeExtension K Ω]

/-- **Ostrowski root-limit lemma for approximation types**: if `A` is a nontrivial immediate
approximation type over `K` that does not fix the value of `f : K[X]`, then in any algebraically
closed valuative extension `Ω | K`, `f` has a root `r : Ω` with `approxType K r = A`. -/
theorem exists_root_approxType_eq_of_not_fixesVal [IsAlgClosed Ω]
    {A : ApproximationType K} (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial)
    {f : K[X]} (hf : ¬ A.FixesVal f) :
    ∃ r : Ω, aeval r f = 0 ∧ approxType K r = A := by
  classical
  have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ by simpa using ApproximationType.FixesVal.C himm 0)
  let f' : Polynomial Ω := f.map (algebraMap K Ω)
  have hf'0 : f' ≠ 0 := map_ne_zero hf0
  have hsp : f'.Splits := IsAlgClosed.splits f'
  have hex : ∃ r ∈ f'.roots, ∀ α ∈ A.support, α ≠ 0 → ∀ c ∈ A.ball α,
      valuation Ω (r - algebraMap K Ω c) ≤ mapValueGroupWithZero K Ω α := by
    by_contra hnot
    push Not at hnot
    have hconst : ∀ r : Ω, ∃ γ : ValueGroupWithZero Ω, r ∈ f'.roots.toFinset →
        A.Eventually (fun c ↦ valuation Ω (algebraMap K Ω c - r) = γ) := fun r ↦ by
      by_cases hr : r ∈ f'.roots.toFinset
      · obtain ⟨α, hαs, hα0, c₀, hc₀, hlt⟩ := hnot r (Multiset.mem_toFinset.mp hr)
        refine ⟨valuation Ω (r - algebraMap K Ω c₀),
          fun _ ↦ ⟨α, hα0, hαs, fun c hc ↦ ?_⟩⟩
        have hcc₀ : valuation Ω (algebraMap K Ω c - algebraMap K Ω c₀) ≤
            mapValueGroupWithZero K Ω α := by
          rw [← map_sub, ← mapValueGroupWithZero_valuation]
          exact (mapValueGroupWithZero_strictMono (A := K) (B := Ω)).monotone
            (Set.mem_ofPred_eq.mp
              (by rwa [A.ball_eq_closedBallV hc₀] at hc : c ∈ closedBallV c₀ α))
        dsimp only
        rw [Valuation.map_sub_swap (valuation Ω) (algebraMap K Ω c) r,
          show r - algebraMap K Ω c =
            (r - algebraMap K Ω c₀) - (algebraMap K Ω c - algebraMap K Ω c₀) by ring]
        exact Valuation.map_sub_eq_of_lt_left (valuation Ω) (hcc₀.trans_lt hlt)
      · exact ⟨0, fun h ↦ (hr h).elim⟩
    choose γ hγ using hconst
    obtain ⟨β, hβ0, hβs, hβ⟩ :=
      ApproximationType.Eventually.finset himm f'.roots.toFinset (fun r hr ↦ hγ r hr)
    have hev : ∀ c ∈ A.ball β, mapValueGroupWithZero K Ω (valuation K (f.eval c)) =
        valuation Ω f'.leadingCoeff * (f'.roots.map γ).prod := fun c hc ↦ by
      rw [mapValueGroupWithZero_valuation]
      have hfc := hsp.eval_eq_prod_roots (algebraMap K Ω c)
      rw [eval_map_algebraMap, aeval_algebraMap_apply] at hfc
      rw [show algebraMap K Ω (f.eval c) =
        f'.leadingCoeff * (f'.roots.map (algebraMap K Ω c - ·)).prod from hfc,
        map_mul, map_multiset_prod, Multiset.map_map]
      congr 1
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦
        hβ c hc r (Multiset.mem_toFinset.mpr hr))
    obtain ⟨c₁, hc₁⟩ := Set.mem_ofPred_eq.mp hβs
    refine hf ⟨valuation K (f.eval c₁), β, hβ0, hβs, fun c hc ↦ ?_⟩
    exact (mapValueGroupWithZero_strictMono (A := K) (B := Ω)).injective
      ((hev c hc).trans (hev c₁ hc₁).symm)
  obtain ⟨r, hr, hr_le⟩ := hex
  have hval_eq : ∀ {c₀ : K} {α : ValueGroupWithZero K},
      c₀ ∈ A.ball α → c₀ ∉ A.openBall α →
      valuation Ω (r - algebraMap K Ω c₀) = mapValueGroupWithZero K Ω α :=
    fun {c₀ α} hball hnot ↦ by
      obtain ⟨β, hβ0, hβs, hβα⟩ :=
        ApproximationType.exists_lt_ball himm hnt (Set.mem_ofPred_eq.mpr ⟨c₀, hball⟩)
      obtain ⟨c₁, hc₁⟩ := Set.mem_ofPred_eq.mp hβs
      have hr₁ : valuation Ω (r - algebraMap K Ω c₁) ≤ mapValueGroupWithZero K Ω β :=
        hr_le β hβs hβ0 c₁ hc₁
      have hc₁c₀ := valuation_sub_eq_of_boundary hball hnot hβα hc₁
      have hv₁ : valuation Ω (algebraMap K Ω c₁ - algebraMap K Ω c₀) =
          mapValueGroupWithZero K Ω α := by
        rw [← map_sub, ← mapValueGroupWithZero_valuation, hc₁c₀]
      have hlt : valuation Ω (algebraMap K Ω c₁ - r) <
          valuation Ω (algebraMap K Ω c₁ - algebraMap K Ω c₀) := by
        rw [← Valuation.map_neg (valuation Ω), neg_sub, hv₁]
        exact hr₁.trans_lt ((mapValueGroupWithZero_strictMono (A := K) (B := Ω)) hβα)
      rw [show r - algebraMap K Ω c₀ =
        (algebraMap K Ω c₁ - algebraMap K Ω c₀) - (algebraMap K Ω c₁ - r) by ring,
        Valuation.map_sub_eq_of_lt_left (valuation Ω) hlt, hv₁]
  refine ⟨r, by rw [← eval_map_algebraMap]; exact (mem_roots hf'0).mp hr, ?_⟩
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := Ω)
  refine ApproximationType.ext (fun α ↦ ?_) (fun α ↦ ?_) <;> ext c
  · rw [mem_approxType_ball]
    obtain ⟨γ, hc_ball, hc_not⟩ := himm.1 c
    rw [hval_eq hc_ball hc_not, hm.le_iff_le]
    exact ⟨fun h ↦ A.ball_mono h hc_ball, fun hcα ↦
      le_of_not_gt fun hlt ↦ hc_not (A.ball_subset_openBall hlt hcα)⟩
  · rw [mem_approxType_openBall]
    obtain ⟨γ, hc_ball, hc_not⟩ := himm.1 c
    rw [hval_eq hc_ball hc_not, hm.lt_iff_lt]
    refine ⟨fun h ↦ A.ball_subset_openBall h hc_ball, fun hcα ↦ by_contra fun hle ↦ ?_⟩
    exact (le_of_not_gt hle).eq_or_lt.elim (fun e ↦ hc_not (e ▸ hcα)) fun hgt ↦
      hc_not (A.ball_subset_openBall hgt (A.openBall_subset_ball α hcα))
end RootLimit

section RootApprox
variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [ValuativeRel K] [ValuativeRel L] [ValuativeRel Ω]
  [ValuativeExtension K L] [ValuativeExtension L Ω] [ValuativeExtension K Ω]
  {A : ApproximationType K} {z : L}

private lemma pow_lt_pow_of_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} (hab : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa only [zero_add, pow_one] using hab
    | succ m =>
      calc a ^ (m + 1 + 1) = a ^ (m + 1) * a := pow_succ a (m + 1)
        _ ≤ a ^ (m + 1) * b := mul_le_mul_of_nonneg_left hab.le zero_le
        _ < b ^ (m + 1) * b :=
            mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) (lt_of_le_of_lt zero_le hab)
        _ = b ^ (m + 1 + 1) := (pow_succ b (m + 1)).symm

private lemma valuation_sub_eq_of_approxType_eq (hz : approxType K z = A) {c : K}
    {α : ValueGroupWithZero K} (hball : c ∈ A.ball α) (hnot : c ∉ A.openBall α) :
    valuation Ω (algebraMap L Ω z - algebraMap K Ω c) = mapValueGroupWithZero K Ω α := by
  have hL : valuation L (z - algebraMap K L c) = mapValueGroupWithZero K L α :=
    le_antisymm (mem_approxType_ball.mp (hz.symm ▸ hball))
      (le_of_not_gt (mt (fun h ↦ hz ▸ mem_approxType_openBall.mpr h) hnot))
  rw [IsScalarTower.algebraMap_apply K L Ω, ← map_sub, ← mapValueGroupWithZero_valuation,
    hL, ← MonoidWithZeroHom.comp_apply, mapValueGroupWithZero_comp]

private lemma valuation_sub_le_of_approxType_eq (hz : approxType K z = A) {c : K}
    {α : ValueGroupWithZero K} (hball : c ∈ A.ball α) :
    valuation Ω (algebraMap L Ω z - algebraMap K Ω c) ≤ mapValueGroupWithZero K Ω α := by
  rw [IsScalarTower.algebraMap_apply K L Ω, ← map_sub, ← mapValueGroupWithZero_valuation,
    ← mapValueGroupWithZero_comp (K := K) (F := L) (L := Ω), MonoidWithZeroHom.comp_apply]
  exact (mapValueGroupWithZero_strictMono (A := L) (B := Ω)).monotone
    (mem_approxType_ball.mp (hz.symm ▸ hball))

private lemma valuation_sub_root_eq_of_not_eventually (himm : A.IsImmediateType)
    (hnt : ¬ A.IsTrivial) (hz : approxType K z = A) {w : Ω}
    (hnot : ¬ A.Eventually (fun c ↦
      valuation Ω (algebraMap L Ω z - algebraMap K Ω c) < valuation Ω (algebraMap L Ω z - w)))
    (c : K) :
    valuation Ω (algebraMap K Ω c - w) =
      valuation Ω (algebraMap L Ω z - algebraMap K Ω c) := by
  obtain ⟨α, hc_ball, hc_not⟩ := himm.1 c
  obtain ⟨β, hβ0, hβs, hβα⟩ :=
    ApproximationType.exists_lt_ball himm hnt (Set.mem_ofPred_eq.mpr ⟨c, hc_ball⟩)
  have hle : valuation Ω (algebraMap L Ω z - w) ≤ mapValueGroupWithZero K Ω β :=
    by_contra fun hgt ↦ hnot ⟨β, hβ0, hβs, fun d hd ↦
      (valuation_sub_le_of_approxType_eq hz hd).trans_lt (lt_of_not_ge hgt)⟩
  have hlt : valuation Ω (algebraMap L Ω z - w) <
      valuation Ω (algebraMap L Ω z - algebraMap K Ω c) := by
    rw [valuation_sub_eq_of_approxType_eq hz hc_ball hc_not]
    exact hle.trans_lt ((mapValueGroupWithZero_strictMono (A := K) (B := Ω)) hβα)
  rw [← Valuation.map_neg (valuation Ω), show -(algebraMap K Ω c - w) =
    (algebraMap L Ω z - algebraMap K Ω c) - (algebraMap L Ω z - w) by ring]
  exact Valuation.map_sub_eq_of_lt_left (valuation Ω) hlt

/-- If `A` is a nontrivial immediate type fixing the value of `minpoly K r`, then along `A`,
`c` eventually approximates `z` strictly closer than `r` does. -/
lemma eventually_valuation_sub_lt_root_of_fixesVal [IsAlgClosed Ω]
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) (hz : approxType K z = A)
    {r : Ω} (hr : IsIntegral K r) (hfix : A.FixesVal (minpoly K r)) :
    A.Eventually (fun c ↦
      valuation Ω (algebraMap L Ω z - algebraMap K Ω c) <
        valuation Ω (algebraMap L Ω z - r)) := by
  classical
  by_contra hnot
  set z' := algebraMap L Ω z
  let h : K[X] := minpoly K r
  have hm : h.Monic := minpoly.monic hr
  let h' : Polynomial Ω := h.map (algebraMap K Ω)
  have hsp : h'.Splits := IsAlgClosed.splits h'
  let P : Ω → Prop := fun w ↦
    A.Eventually (fun c ↦ valuation Ω (z' - algebraMap K Ω c) < valuation Ω (z' - w))
  let s₁ : Multiset Ω := h'.roots.filter (fun w ↦ ¬ P w)
  let s₂ : Multiset Ω := h'.roots.filter P
  have hs₁_pos : 0 < s₁.card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨by
      rw [mem_roots (map_ne_zero hm.ne_zero), IsRoot.def, eval_map_algebraMap]
      exact minpoly.aeval K r, hnot⟩⟩
  have hs₂_ev : A.Eventually (fun c ↦ ∀ w ∈ s₂.toFinset,
      valuation Ω (z' - algebraMap K Ω c) < valuation Ω (z' - w)) :=
    ApproximationType.Eventually.finset himm s₂.toFinset fun w hw ↦
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
  let C₀ : ValueGroupWithZero Ω := (s₂.map (fun w ↦ valuation Ω (z' - w))).prod
  have hC₀_ne : C₀ ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
    obtain ⟨w, hw, hval0⟩ := Multiset.mem_map.mp h0
    obtain ⟨c, hc⟩ := (Multiset.mem_filter.mp hw).2.exists
    exact (lt_of_le_of_lt zero_le hc).ne' hval0
  obtain ⟨α, _, hαs, hα⟩ := hfix.eventually_eq.and hs₂_ev
  have hprod : ∀ c ∈ A.ball α, valuation Ω (z' - algebraMap K Ω c) ^ s₁.card * C₀ =
      mapValueGroupWithZero K Ω hfix.val := fun c hc ↦ by
    obtain ⟨hfc, hs₂c⟩ := hα c hc
    have hv : valuation Ω (algebraMap K Ω (h.eval c)) =
        (h'.roots.map (fun w ↦ valuation Ω (algebraMap K Ω c - w))).prod := by
      have hev := hsp.eval_eq_prod_roots_of_monic (hm.map (algebraMap K Ω)) (algebraMap K Ω c)
      rw [eval_map_algebraMap, aeval_algebraMap_apply] at hev
      rw [show algebraMap K Ω (h.eval c) = (h'.roots.map (algebraMap K Ω c - ·)).prod from hev,
        map_multiset_prod, Multiset.map_map]; rfl
    have hs₁_val : (s₁.map (fun w ↦ valuation Ω (algebraMap K Ω c - w))).prod =
        valuation Ω (z' - algebraMap K Ω c) ^ s₁.card := by
      rw [Multiset.map_congr rfl fun w hw ↦ valuation_sub_root_eq_of_not_eventually himm hnt hz
        (Multiset.mem_filter.mp hw).2 c, Multiset.map_const', Multiset.prod_replicate]
    have hs₂_val : (s₂.map (fun w ↦ valuation Ω (algebraMap K Ω c - w))).prod = C₀ := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun w hw ↦ ?_)
      rw [show algebraMap K Ω c - w = (z' - w) - (z' - algebraMap K Ω c) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation Ω)
        (hs₂c w (Multiset.mem_toFinset.mpr hw))
    rw [← hs₁_val, ← hs₂_val, ← Multiset.prod_add, ← Multiset.map_add,
      add_comm s₁ s₂, Multiset.filter_add_not P h'.roots, ← hv,
      ← mapValueGroupWithZero_valuation, hfc]
  obtain ⟨c₁, hc₁⟩ := Set.mem_ofPred_eq.mp hαs
  obtain ⟨γ₁, hc₁_ball, hc₁_not⟩ := himm.1 c₁
  have hγ₁α : γ₁ ≤ α :=
    le_of_not_gt fun hlt ↦ hc₁_not (A.ball_subset_openBall hlt hc₁)
  obtain ⟨β, _, hβs, hβγ₁⟩ :=
    ApproximationType.exists_lt_ball himm hnt (Set.mem_ofPred_eq.mpr ⟨c₁, hc₁_ball⟩)
  obtain ⟨c₂, hc₂⟩ := Set.mem_ofPred_eq.mp hβs
  have hlt_c : valuation Ω (z' - algebraMap K Ω c₂) <
      valuation Ω (z' - algebraMap K Ω c₁) := by
    rw [valuation_sub_eq_of_approxType_eq hz hc₁_ball hc₁_not]
    exact (valuation_sub_le_of_approxType_eq hz hc₂).trans_lt
      ((mapValueGroupWithZero_strictMono (A := K) (B := Ω)) hβγ₁)
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_of_lt hlt_c hs₁_pos)
    (bot_lt_iff_ne_bot.mpr hC₀_ne)).ne
    ((hprod c₂ (A.ball_mono (hβγ₁.le.trans hγ₁α) hc₂)).trans (hprod c₁ hc₁).symm)
end RootApprox

end ValuativeRel
