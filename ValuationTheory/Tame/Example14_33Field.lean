/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_33Tower

/-!
# Example 14.33: unique valuation, `p^{-∞} ℤ` value group, and residue field (Kuhlmann, §14.9)

Continues **Kuhlmann, *Valuation Theory*, §14.9, Example 14.33** (p. 378): unique extension of
`v_t` to `K = example14_33Field k p`, `vK = p^{-∞} ℤ` (`p`-divisible hull of `ℤ`),
algebraic closedness of `𝓀[K]`, and non-membership of `v(a_n)` in `v(K_n)`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.33 (p. 378).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero Pointwise RatFunc

universe u

namespace ValuativeRel

private theorem example14_33Rhs_val_props (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (w : letI := ratFuncValuativeRel k
      letI := (example14_33Level k p n).algebra' (R' := RatFunc k)
      extensions (RatFunc k) (example14_33Level k p n)) :
    letI := w.1
    1 < valuation (example14_33Level k p n) (example14_33Rhs k p n) ∧
      ∀ z : example14_33Level k p n, valuation (example14_33Level k p n) z ^ p ≠
        valuation (example14_33Level k p n) (example14_33Rhs k p n) := by
  let K₀ := RatFunc k; let Kbar := AlgebraicClosure K₀
  let := ratFuncValuativeRel k; let L := example14_33Level k p n
  let := L.algebra' (R' := RatFunc k)
  let := w.1; have : ValuativeExtension K₀ L := w.2
  let wK := Classical.choice (instNonemptyExtensions L Kbar)
  let := wK.1; have : ValuativeExtension L Kbar := wK.2
  have hK₀K : ValuativeExtension K₀ Kbar := ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ L Kbar, IsScalarTower.algebraMap_apply K₀ L Kbar,
      wK.2.vle_iff_vle, w.2.vle_iff_vle]⟩
  let wKbar : extensions K₀ Kbar := ⟨wK.1, hK₀K⟩
  have hrhs_pow : valuation Kbar (algebraMap L Kbar (example14_33Rhs k p n)) ^ (p ^ n) =
      valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) := by
    cases n with
    | zero => change valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) ^ 1 = _; rw [pow_one]
    | succ i =>
      change valuation Kbar (-(example14_33Seq k p i)) ^ (p ^ (i + 1)) = _
      rw [Valuation.map_neg]; exact (valuation_example14_33Seq_pow k p wKbar i).2
  refine ⟨(mapValueGroupWithZero_strictMono (A := L) (B := Kbar)).lt_iff_lt.mp ?_, fun z hz ↦ ?_⟩
  · rw [map_one, mapValueGroupWithZero_valuation]
    cases n with
    | zero =>
      rw [show algebraMap L Kbar (example14_33Rhs k p 0) = algebraMap K₀ Kbar RatFunc.X⁻¹ from rfl,
        ← mapValueGroupWithZero_valuation (A := K₀), ← map_one (mapValueGroupWithZero K₀ Kbar)]
      exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1
    | succ i =>
      change 1 < valuation Kbar (-(example14_33Seq k p i))
      rw [Valuation.map_neg]; exact (valuation_example14_33Seq_pow k p wKbar i).1
  · have hzK := congrArg (mapValueGroupWithZero L Kbar) hz
    rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hzK
    change valuation Kbar z.1 ^ p = _ at hzK
    obtain ⟨y, hy⟩ := valuation_pow_mem_ratFunc_of_mem_level k p wKbar n z.2
    have hpow : valuation Kbar (algebraMap K₀ Kbar y) ^ p =
        valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) := by
      rw [← hy, ← pow_mul, mul_comm, pow_mul, hzK, hrhs_pow]
    refine (ratFunc_inv_X_val_props k (p := p)).2 y
      ((mapValueGroupWithZero_strictMono (A := K₀) (B := Kbar)).injective ?_)
    rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, hpow]

private theorem subsingleton_extensions_example14_33Level (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (n : ℕ) :
    letI := ratFuncValuativeRel k; letI := (example14_33Level k p n).algebra' (R' := RatFunc k)
    Subsingleton (extensions (RatFunc k) (example14_33Level k p n)) := by
  let := ratFuncValuativeRel k
  induction n with
  | zero =>
    let := (example14_33Level k p 0).algebra' (R' := RatFunc k)
    refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
    ext x y
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.2
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp y.2
    have hx : x = algebraMap (RatFunc k) (example14_33Level k p 0) a := Subtype.ext ha.symm
    have hy : y = algebraMap (RatFunc k) (example14_33Level k p 0) b := Subtype.ext hb.symm
    rw [hx, hy]; exact (w₁.2.vle_iff_vle a b).trans (w₂.2.vle_iff_vle a b).symm
  | succ n ih =>
    let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
    let L' := example14_33Level k p (n + 1); let := L'.algebra' (R' := RatFunc k)
    let M := L⟮example14_33Seq k p n⟯
    have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
    let ι : L →+* L' :=
      { toFun := fun z ↦ ⟨z.1, (le_sup_left : L ≤ L') z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let e : M →+* L' :=
      { toFun := fun z ↦ ⟨z.1, by
          change z.1 ∈ example14_33Level k p (n + 1)
          rw [← level_succ_eq_restrictScalars]; exact z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
    let u₁ : extensions (RatFunc k) L :=
      ⟨@ValuativeRel.comap L L' _ _ w₁.1 ι, by
        let := @ValuativeRel.comap L L' _ _ w₁.1 ι; let := w₁.1
        exact ⟨fun a b ↦ by rw [@comap_vle_iff L L' _ _ w₁.1 ι]; exact w₁.2.vle_iff_vle a b⟩⟩
    let u₂ : extensions (RatFunc k) L :=
      ⟨@ValuativeRel.comap L L' _ _ w₂.1 ι, by
        let := @ValuativeRel.comap L L' _ _ w₂.1 ι; let := w₂.1
        exact ⟨fun a b ↦ by rw [@comap_vle_iff L L' _ _ w₂.1 ι]; exact w₂.2.vle_iff_vle a b⟩⟩
    have hu : u₁.1 = u₂.1 := congrArg Subtype.val (ih.elim u₁ u₂)
    let := u₁.1
    let v₁ : extensions L M :=
      ⟨@ValuativeRel.comap M L' _ _ w₁.1 e, by
        let := @ValuativeRel.comap M L' _ _ w₁.1 e; let := w₁.1
        exact ⟨fun a b ↦ by
          rw [@comap_vle_iff M L' _ _ w₁.1 e, @comap_vle_iff L L' _ _ w₁.1 ι]; rfl⟩⟩
    let v₂ : extensions L M :=
      ⟨@ValuativeRel.comap M L' _ _ w₂.1 e, by
        let := @ValuativeRel.comap M L' _ _ w₂.1 e; let := w₂.1
        exact ⟨fun a b ↦ by
          change (@ValuativeRel.comap M L' _ _ w₂.1 e).vle (algebraMap L M a) (algebraMap L M b) ↔
            u₁.1.vle a b
          rw [hu, @comap_vle_iff M L' _ _ w₂.1 e, @comap_vle_iff L L' _ _ w₂.1 ι]; rfl⟩⟩
    obtain ⟨h1, hnp⟩ := example14_33Rhs_val_props k p n u₁
    have hv_sub := (artinSchreier_step_props (example14_33Seq_eq_rhs k p n) h1 hnp v₁).2.2.2.1
    have hv : v₁.1 = v₂.1 := congrArg Subtype.val (hv_sub.elim v₁ v₂)
    refine ValuativeRel.ext (funext₂ fun x y ↦ propext ?_)
    have hx : x.1 ∈ M := by
      change _ ∈ M.restrictScalars (RatFunc k); rw [level_succ_eq_restrictScalars]; exact x.2
    have hy : y.1 ∈ M := by
      change _ ∈ M.restrictScalars (RatFunc k); rw [level_succ_eq_restrictScalars]; exact y.2
    have hiff := iff_of_eq
      (congrFun (congrFun (congrArg (fun r : ValuativeRel M ↦ r.vle) hv) ⟨x.1, hx⟩) ⟨y.1, hy⟩)
    rw [@comap_vle_iff M L' _ _ w₁.1 e, @comap_vle_iff M L' _ _ w₂.1 e] at hiff
    exact hiff

/-- The `t`-adic valuation extends uniquely to `example14_33Field k p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem subsingleton_extensions_example14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := ratFuncValuativeRel k
    Subsingleton (extensions (RatFunc k) (example14_33Field k p)) := by
  let := ratFuncValuativeRel k
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  refine ValuativeRel.ext (funext₂ fun x y ↦ propext ?_)
  obtain ⟨nx, hnx⟩ := exists_mem_example14_33Level k p x
  obtain ⟨ny, hny⟩ := exists_mem_example14_33Level k p y
  let n := max nx ny
  have hmono := example14_33Level_mono k p
  have hx : x.1 ∈ example14_33Level k p n := hmono (le_max_left nx ny) hnx
  have hy : y.1 ∈ example14_33Level k p n := hmono (le_max_right nx ny) hny
  let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
  let ι : L →+* example14_33Field k p :=
    { toFun := fun z ↦ ⟨z.1, le_iSup (example14_33Level k p) n z.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let u₁ : extensions (RatFunc k) L :=
    ⟨@ValuativeRel.comap L (example14_33Field k p) _ _ w₁.1 ι, by
      let := @ValuativeRel.comap L (example14_33Field k p) _ _ w₁.1 ι; let := w₁.1
      exact ⟨fun a b ↦ by
        rw [@comap_vle_iff L (example14_33Field k p) _ _ w₁.1 ι]; exact w₁.2.vle_iff_vle a b⟩⟩
  let u₂ : extensions (RatFunc k) L :=
    ⟨@ValuativeRel.comap L (example14_33Field k p) _ _ w₂.1 ι, by
      let := @ValuativeRel.comap L (example14_33Field k p) _ _ w₂.1 ι; let := w₂.1
      exact ⟨fun a b ↦ by
        rw [@comap_vle_iff L (example14_33Field k p) _ _ w₂.1 ι]; exact w₂.2.vle_iff_vle a b⟩⟩
  have hu : u₁.1 = u₂.1 :=
    congrArg Subtype.val ((subsingleton_extensions_example14_33Level k p n).elim u₁ u₂)
  have hiff := iff_of_eq
    (congrFun (congrFun (congrArg (fun r : ValuativeRel L ↦ r.vle) hu) ⟨x.1, hx⟩) ⟨y.1, hy⟩)
  rw [@comap_vle_iff L (example14_33Field k p) _ _ w₁.1 ι,
    @comap_vle_iff L (example14_33Field k p) _ _ w₂.1 ι] at hiff
  exact hiff

/-- The unique `t`-adic valuative relation on `example14_33Field k p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
@[instance_reducible]
noncomputable def example14_33FieldValuativeRel (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : ValuativeRel (example14_33Field k p) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (example14_33Field k p))).1

/-- `example14_33Field k p` is a valuative extension of `k(t)`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuativeExtension_example14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := ratFuncValuativeRel k; letI := example14_33FieldValuativeRel k p
    ValuativeExtension (RatFunc k) (example14_33Field k p) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (example14_33Field k p))).2

/-! ### Value group `p^{-∞} ℤ` and algebraically closed residue field -/

private theorem valuation_example14_33Field_props (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := example14_33FieldValuativeRel k p
    (∀ i : ℕ, 1 < valuation (example14_33Field k p) (example14_33SeqInField k p i) ∧
      valuation (example14_33Field k p) (example14_33SeqInField k p i) ^ (p ^ (i + 1)) =
        valuation (example14_33Field k p)
          (algebraMap (RatFunc k) (example14_33Field k p) RatFunc.X⁻¹)) ∧
    (∀ (n : ℕ) {x : example14_33Field k p}, x.1 ∈ example14_33Level k p n →
      ∃ y : RatFunc k, valuation (example14_33Field k p) x ^ (p ^ n) =
        valuation (example14_33Field k p) (algebraMap (RatFunc k) (example14_33Field k p) y)) := by
  let K₀ := RatFunc k; let Kbar := AlgebraicClosure K₀; let K₁ := example14_33Field k p
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have hK₀K₁ := valuativeExtension_example14_33Field k p
  let : Algebra K₁ Kbar := (⨆ n : ℕ, example14_33Level k p n).toSubring.subtype.toAlgebra
  have : IsScalarTower K₀ K₁ Kbar := .of_algebraMap_eq fun _ ↦ rfl
  let wK := Classical.choice (instNonemptyExtensions K₁ Kbar)
  let := wK.1; have : ValuativeExtension K₁ Kbar := wK.2
  have hK₀K : ValuativeExtension K₀ Kbar := ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K₁ Kbar, IsScalarTower.algebraMap_apply K₀ K₁ Kbar,
      wK.2.vle_iff_vle, hK₀K₁.vle_iff_vle]⟩
  let wKbar : extensions K₀ Kbar := ⟨wK.1, hK₀K⟩
  refine ⟨fun i ↦ ?_, fun n x hx ↦ ?_⟩
  · obtain ⟨h1, hpow⟩ := valuation_example14_33Seq_pow k p wKbar i
    refine ⟨(mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).lt_iff_lt.mp ?_,
      (mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).injective ?_⟩
    · rw [map_one, mapValueGroupWithZero_valuation]; exact h1
    · rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]; exact hpow
  · obtain ⟨y, hy⟩ := valuation_pow_mem_ratFunc_of_mem_level k p wKbar n hx
    refine ⟨y, (mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).injective ?_⟩
    rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]; exact hy

/-- Every element of the value group of `example14_33Field k p` has a `p ^ n`-th power equal to
an integer power of `v(1 / t)` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valueGroup_example14_33Field_p_divisible_hull (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := example14_33FieldValuativeRel k p
    ∀ γ : (ValueGroupWithZero (example14_33Field k p))ˣ,
      ∃ (n : ℕ) (m : ℤ),
        (γ : ValueGroupWithZero (example14_33Field k p)) ^ (p ^ n) =
          valuation (example14_33Field k p)
            (algebraMap (RatFunc k) (example14_33Field k p) RatFunc.X⁻¹) ^ m := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p; have := ratFuncValuation_compatible k
  intro γ
  obtain ⟨x, hx⟩ := valuation_surjective (K := example14_33Field k p) (γ : ValueGroupWithZero _)
  obtain ⟨n, hn⟩ := exists_mem_example14_33Level k p x
  obtain ⟨y, hy⟩ := (valuation_example14_33Field_props k p).2 n hn
  have hy0 : y ≠ 0 := fun h0 ↦
    pow_ne_zero (p ^ n) γ.ne_zero (by rw [← hx, hy, h0, map_zero, map_zero])
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v y = WithZero.exp m := by
    cases h : v y with
    | zero => exact ((v.ne_zero_iff.mpr hy0) h).elim
    | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
  have hexp_zpow (m : ℤ) : (WithZero.exp (1 : ℤ)) ^ m = WithZero.exp m := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one₀ WithZero.exp_ne_zero, ih, ← WithZero.exp_add]
    | pred i ih =>
      rw [zpow_sub_one₀ WithZero.exp_ne_zero, ih,
        ← mul_left_inj' (WithZero.exp_ne_zero (a := (1 : ℤ))), mul_assoc,
        inv_mul_cancel₀ WithZero.exp_ne_zero, mul_one, ← WithZero.exp_add, sub_add_cancel]
  have hvy : v y = v (RatFunc.X⁻¹ ^ m) := by
    rw [hm, map_zpow₀, valued_ratFunc_X_inv k, hexp_zpow]
  have hval : valuation (RatFunc k) y = valuation (RatFunc k) (RatFunc.X⁻¹ ^ m) :=
    le_antisymm ((valuation (RatFunc k)).vle_iff_le.mp (v.vle_iff_le.mpr hvy.le))
      ((valuation (RatFunc k)).vle_iff_le.mp (v.vle_iff_le.mpr hvy.ge))
  refine ⟨n, m, ?_⟩
  rw [← hx, hy, ← mapValueGroupWithZero_valuation (A := RatFunc k), hval,
    mapValueGroupWithZero_valuation, map_zpow₀, map_zpow₀]

/-- The value group of `example14_33Field k p` is `p`-divisible
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valueGroup_example14_33Field_p_divisible (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] :
    letI := example14_33FieldValuativeRel k p
    ∀ γ : (ValueGroupWithZero (example14_33Field k p))ˣ,
      ∃ δ : (ValueGroupWithZero (example14_33Field k p))ˣ, δ ^ p = γ := by
  let := example14_33FieldValuativeRel k p
  intro γ
  obtain ⟨n, m, hnm⟩ := valueGroup_example14_33Field_p_divisible_hull k p γ
  obtain ⟨hv1, hvpow⟩ := (valuation_example14_33Field_props k p).1 n
  let u := Units.mk0 (valuation (example14_33Field k p) (example14_33SeqInField k p n))
    (lt_trans zero_lt_one hv1).ne'
  refine ⟨u ^ m, Units.ext ?_⟩
  refine (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero)).mp ?_
  rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, ← pow_mul, ← pow_succ',
    ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  change (valuation (example14_33Field k p) (example14_33SeqInField k p n) ^ (p ^ (n + 1))) ^ m = _
  rw [hvpow, ← hnm]

private theorem valuation_comap_le_one_iff {A B : Type*} [Field A] [Field B] [wB : ValuativeRel B]
    (f : A →+* B) (x : A) :
    letI := @ValuativeRel.comap A B _ _ wB f
    valuation A x ≤ 1 ↔ valuation B (f x) ≤ 1 := by
  let := @ValuativeRel.comap A B _ _ wB f
  rw [← map_one (valuation A), ← map_one (valuation B), ← (valuation A).vle_iff_le,
    ← (valuation B).vle_iff_le, @comap_vle_iff A B _ _ wB f, map_one]

private theorem valuation_comap_lt_one_iff {A B : Type*} [Field A] [Field B] [wB : ValuativeRel B]
    (f : A →+* B) (x : A) :
    letI := @ValuativeRel.comap A B _ _ wB f
    valuation A x < 1 ↔ valuation B (f x) < 1 := by
  let := @ValuativeRel.comap A B _ _ wB f
  simp only [lt_iff_le_not_ge, ← map_one (valuation A), ← map_one (valuation B),
    ← (valuation A).vle_iff_le, ← (valuation B).vle_iff_le, ← map_one f,
    @comap_vle_iff A B _ _ wB f]

private theorem exists_approx_of_surjective_residue {A B : Type*} [Field A] [Field B] [Algebra A B]
    [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B]
    (hsurj : Function.Surjective (algebraMap 𝓀[A] 𝓀[B])) (y : B) (hy : valuation B y ≤ 1) :
    ∃ a : A, valuation A a ≤ 1 ∧ valuation B (y - algebraMap A B a) < 1 := by
  obtain ⟨s, hs⟩ := hsurj (IsLocalRing.residue 𝒪[B] ⟨y, mem_integer_iff_valuation_le_one.mpr hy⟩)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[A]) s
  refine ⟨a.1, mem_integer_iff_valuation_le_one.mp a.2, ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one] at hs
  change valuation B (algebraMap A B a.1 - y) < 1 at hs
  rwa [← Valuation.map_neg (valuation B), neg_sub] at hs

private theorem exists_ratFunc_approx_of_mem_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) {x : example14_33Field k p} (hx : x.1 ∈ example14_33Level k p n)
    (hvx : letI := example14_33FieldValuativeRel k p; valuation (example14_33Field k p) x ≤ 1) :
    letI := ratFuncValuativeRel k; letI := example14_33FieldValuativeRel k p
    ∃ c : RatFunc k, valuation (RatFunc k) c ≤ 1 ∧
      valuation (example14_33Field k p)
        (x - algebraMap (RatFunc k) (example14_33Field k p) c) < 1 := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have hve := valuativeExtension_example14_33Field k p
  induction n generalizing x with
  | zero =>
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx
    have hxc : x = algebraMap (RatFunc k) (example14_33Field k p) c := Subtype.ext hc.symm
    have hvc : valuation (RatFunc k) c ≤ 1 := by
      refine (mapValueGroupWithZero_strictMono (A := RatFunc k)
        (B := example14_33Field k p)).le_iff_le.mp ?_
      rw [map_one, mapValueGroupWithZero_valuation, ← hxc]; exact hvx
    exact ⟨c, hvc, by rw [hxc, sub_self, map_zero]; exact zero_lt_one⟩
  | succ n ih =>
    let K₁ := example14_33Field k p
    let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
    let M := L⟮example14_33Seq k p n⟯
    have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
    let ιL : L →+* K₁ :=
      { toFun := fun z ↦ ⟨z.1, le_iSup (example14_33Level k p) n z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let ιM : M →+* K₁ :=
      { toFun := fun z ↦ ⟨z.1, le_iSup (example14_33Level k p) (n + 1) (by
          rw [← level_succ_eq_restrictScalars]; exact z.2)⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let wL : extensions (RatFunc k) L :=
      ⟨@ValuativeRel.comap L K₁ _ _ (example14_33FieldValuativeRel k p) ιL, by
        let := @ValuativeRel.comap L K₁ _ _ (example14_33FieldValuativeRel k p) ιL
        exact ⟨fun a b ↦ by
          rw [@comap_vle_iff L K₁ _ _ (example14_33FieldValuativeRel k p) ιL]
          exact hve.vle_iff_vle a b⟩⟩
    let := wL.1; have : ValuativeExtension (RatFunc k) L := wL.2
    let wM : extensions L M :=
      ⟨@ValuativeRel.comap M K₁ _ _ (example14_33FieldValuativeRel k p) ιM, by
        let := @ValuativeRel.comap M K₁ _ _ (example14_33FieldValuativeRel k p) ιM
        exact ⟨fun a b ↦ by
          rw [@comap_vle_iff M K₁ _ _ (example14_33FieldValuativeRel k p) ιM,
            @comap_vle_iff L K₁ _ _ (example14_33FieldValuativeRel k p) ιL]; rfl⟩⟩
    have hprops := example14_33Rhs_val_props k p n wL
    have hsurjM :=
      (artinSchreier_step_props (example14_33Seq_eq_rhs k p n) hprops.1 hprops.2 wM).2.2.2.2.2
    let := wM.1; have : ValuativeExtension L M := wM.2
    have hxM : x.1 ∈ M := by
      change _ ∈ M.restrictScalars (RatFunc k); rw [level_succ_eq_restrictScalars]; exact hx
    have hvy : valuation M ⟨x.1, hxM⟩ ≤ 1 :=
      (valuation_comap_le_one_iff ιM ⟨x.1, hxM⟩).mpr hvx
    obtain ⟨a, hva, hltM⟩ := exists_approx_of_surjective_residue hsurjM ⟨x.1, hxM⟩ hvy
    have hvaK : valuation K₁ (ιL a) ≤ 1 := (valuation_comap_le_one_iff ιL a).mp hva
    have hltK : valuation K₁ (x - ιL a) < 1 := by
      let yM : M := ⟨x.1, hxM⟩
      have h := (valuation_comap_lt_one_iff ιM (yM - algebraMap L M a)).mp hltM
      have heq : ιM (yM - algebraMap L M a) = x - ιL a := by rw [map_sub]; rfl
      rwa [heq] at h
    obtain ⟨c, hvc, hltC⟩ := ih (x := ιL a) a.2 hvaK
    refine ⟨c, hvc, ?_⟩
    rw [← sub_add_sub_cancel x (ιL a) (algebraMap (RatFunc k) K₁ c)]
    exact lt_of_le_of_lt ((valuation K₁).map_add _ _) (max_lt hltK hltC)

private theorem isAlgClosed_of_ringEquiv {A B : Type*} [Field A] [Field B] [IsAlgClosed A]
    (e : A ≃+* B) : IsAlgClosed B := by
  refine IsAlgClosed.of_exists_root B fun q _ hq ↦ ?_
  have hdeg : q.degree ≠ 0 := fun h0 ↦ hq.1 (by
    rw [eq_C_of_degree_eq_zero h0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hq.ne_zero
      (by rw [eq_C_of_degree_eq_zero h0, hc, map_zero])))
  let r := q.map e.symm.toRingHom
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root r (by rwa [degree_map_eq_of_injective e.symm.injective])
  have hmap : r.map e.toRingHom = q := by
    rw [Polynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from
      RingHom.ext fun y ↦ e.apply_symm_apply y, Polynomial.map_id]
  have heval : (r.map e.toRingHom).eval (e x) = e (r.eval x) := by
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective e.injective, eval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_map, map_mul, map_pow]; rfl
  exact ⟨e x, by rw [← hmap, heval, hx.eq_zero, map_zero]⟩

/-- The residue field of `example14_33Field k p` is algebraically closed when `k` is
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem isAlgClosed_residueField_example14_33Field (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := example14_33FieldValuativeRel k p
    IsAlgClosed 𝓀[example14_33Field k p] := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  have := isAlgClosed_residueField_ratFunc k
  refine isAlgClosed_of_ringEquiv (RingEquiv.ofBijective
    (algebraMap 𝓀[RatFunc k] 𝓀[example14_33Field k p])
    ⟨(algebraMap 𝓀[RatFunc k] 𝓀[example14_33Field k p]).injective, fun r ↦ ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[example14_33Field k p]) r
  obtain ⟨n, hn⟩ := exists_mem_example14_33Level k p x.1
  obtain ⟨c, hvc, hlt⟩ := exists_ratFunc_approx_of_mem_level k p n hn
    (mem_integer_iff_valuation_le_one.mp x.2)
  refine ⟨IsLocalRing.residue 𝒪[RatFunc k] ⟨c, mem_integer_iff_valuation_le_one.mpr hvc⟩, ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
  change valuation (example14_33Field k p)
    (algebraMap (RatFunc k) (example14_33Field k p) c - x.1) < 1
  rw [← Valuation.map_neg (valuation (example14_33Field k p)), neg_sub]; exact hlt

/-- For every `n` and `x ∈ K_n`, `v(x) ≠ v(a_n)` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_seq_not_mem_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) {x : example14_33Field k p} (hx : x.1 ∈ example14_33Level k p n) :
    letI := example14_33FieldValuativeRel k p
    valuation (example14_33Field k p) x ≠
      valuation (example14_33Field k p) (example14_33SeqInField k p n) := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  intro heq
  obtain ⟨y, hy⟩ := (valuation_example14_33Field_props k p).2 n hx
  have hpow := (valuation_example14_33Field_props k p).1 n
  refine (ratFunc_inv_X_val_props k (p := p)).2 y
    ((mapValueGroupWithZero_strictMono (A := RatFunc k) (B := example14_33Field k p)).injective ?_)
  rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, ← hy, ← pow_mul,
    ← pow_succ, heq, hpow.2]

end ValuativeRel
