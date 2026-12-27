/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_33Eta
public import ValuationTheory.Tame.ArtinSchreierDefect

/-!
# Example 14.33: Dependent Artin–Schreier defect extension `K(ϑ) / K` (Kuhlmann, §14.9)

Formalizes the dependent Artin–Schreier extension `X^p - X - (η/t)^p` (`1/t^{p+1}`) over
`K = k(a_i | i ∈ ℕ)` in **Kuhlmann, *Valuation Theory*, §14.9, Example 14.33** (p. 378):
`ApproxEquiv ϑ (η/t)`, `dist(ϑ, K) = (-1)⁻` (unattained infimum `v(1/t) < v(ϑ - b)`),
`¬ IsIdempotentDistance p ϑ`, unique valuation extension, `IsImmediate K K⟮ϑ⟯`, and
`defect = p`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.33 (p. 378).
-/

@[expose] public section
open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc
universe u
namespace ValuativeRel
section Theta
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

private theorem one_lt_valuation_inv_X
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) :
    letI := w.1
    1 < valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  let := w.1; have : ValuativeExtension K₀ Kbar := w.2
  rw [← mapValueGroupWithZero_valuation (A := K₀) (B := Kbar),
    ← mapValueGroupWithZero_valuation (A := RatFunc k) (B := K₀),
    ← map_one (mapValueGroupWithZero K₀ Kbar),
    ← map_one (mapValueGroupWithZero (RatFunc k) K₀)]
  exact mapValueGroupWithZero_strictMono
    (mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1)

/-- `(η / t) ^ p = 1 / t ^ (p + 1)` when `η ^ p = 1 / t`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33Theta_rhs_eq {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1))) := by
  rw [div_pow, hη, div_eq_mul_inv, ← map_pow, ← map_pow, ← map_inv₀, ← map_inv₀, ← inv_pow,
    ← map_mul, ← map_mul, ← pow_succ']

/-- `v(ϑ - η / t) < v(1 / t)` in multiplicative convention
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_theta_sub_eta_div_X_lt_inv_X
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    letI := w.1
    valuation Kbar (ϑ - η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) <
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := w.1; have := charP_example14_33Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  have hu1 := one_lt_valuation_inv_X w
  have hdiff_pow :
      (ϑ - η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p = ϑ := by
    rw [sub_pow_char, ← hϑ]; ring
  have hv_rhs : valuation Kbar (ϑ ^ p - ϑ) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ^ (p + 1) := by
    rw [hϑ, example14_33Theta_rhs_eq hη, map_pow, map_pow, map_pow]
  have hvϑ : valuation Kbar ϑ ^ p = valuation Kbar (ϑ ^ p - ϑ) :=
    (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p)
      (hv_rhs ▸ one_lt_pow₀ hu1 (Nat.succ_ne_zero p))).2
  have hpow_eq : valuation Kbar
      (ϑ - η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ (p * p) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ^ (p + 1) := by
    rw [pow_mul, ← map_pow, hdiff_pow, hvϑ, hv_rhs]
  have hlt_exp : p + 1 < p * p :=
    ((Nat.add_lt_add_left hp.out.one_lt p).trans_eq (mul_two p).symm).trans_le
      (Nat.mul_le_mul_left p hp.out.two_le)
  by_contra hge; push Not at hge
  exact not_lt_of_ge (hpow_eq ▸ pow_le_pow_left₀ zero_le hge (p * p))
    (pow_lt_pow_right₀ hu1 hlt_exp)

/-- For every `b ∈ K₀`, `v(ϑ - b) = v(1 / t) * v(η - t * b)`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_sub_example14_33Theta_eq
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p)
    (b : K₀) :
    letI := w.1
    valuation Kbar (ϑ - algebraMap K₀ Kbar b) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) *
        valuation Kbar (η - algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X * b)) := by
  let := w.1
  have ht0 : algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hdiv :
      η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) - algebraMap K₀ Kbar b =
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
          (η - algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X * b)) := by
    rw [map_mul, map_inv₀, map_inv₀, mul_sub, ← div_eq_inv_mul, ← mul_assoc,
      inv_mul_cancel₀ ht0, one_mul]
  have hval_div : valuation Kbar
      (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) - algebraMap K₀ Kbar b) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) *
        valuation Kbar (η - algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X * b)) := by
    rw [hdiv, map_mul]
  have hlt_right : valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
      valuation Kbar (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) -
        algebraMap K₀ Kbar b) := by
    rw [hval_div]; simpa [mul_one] using mul_lt_mul_of_pos_left
      (one_lt_valuation_sub_example14_33Eta w hη (algebraMap (RatFunc k) K₀ RatFunc.X * b))
      (lt_trans zero_lt_one (one_lt_valuation_inv_X w))
  have hsplit : ϑ - algebraMap K₀ Kbar b =
      (ϑ - η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) +
        (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) - algebraMap K₀ Kbar b) := by
    ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar)
    ((valuation_theta_sub_eta_div_X_lt_inv_X w hη hϑ).trans hlt_right), hval_div]

/-- Unattained infimum: `v(1 / t) < v(ϑ - b)` for all `b ∈ K₀`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem inv_X_lt_valuation_sub_example14_33Theta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p)
    (b : K₀) :
    letI := w.1
    valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
      valuation Kbar (ϑ - algebraMap K₀ Kbar b) := by
  let := w.1
  rw [valuation_sub_example14_33Theta_eq w hη hϑ b]
  simpa [mul_one] using mul_lt_mul_of_pos_left
    (one_lt_valuation_sub_example14_33Eta w hη (algebraMap (RatFunc k) K₀ RatFunc.X * b))
    (lt_trans zero_lt_one (one_lt_valuation_inv_X w))

/-- `ϑ ∉ K₀` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem not_mem_example14_33Field_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    ϑ ∉ (⊥ : IntermediateField K₀ Kbar) := by
  let := example14_33FieldValuativeRel k p
  let w : extensions K₀ Kbar := Classical.choice (instNonemptyExtensions K₀ Kbar)
  let := w.1; intro hmem; obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hlt := inv_X_lt_valuation_sub_example14_33Theta w hη hϑ b
  rw [hb, sub_self, map_zero] at hlt; exact not_lt_of_ge zero_le hlt

/-- `[K₀(ϑ) : K₀] = p` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem finrank_example14_33Field_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    Module.finrank K₀ K₀⟮ϑ⟯ = p := by
  have := charP_example14_33Field k p
  exact (finrank_adjoin_eq_prime_of_artinSchreier
    (hϑ.trans (example14_33Theta_rhs_eq hη)) (not_mem_example14_33Field_theta hη hϑ)).1

/-- `distance ϑ = LowerSet.Iic (v(1 / t))` over `K₀`, expressing `dist(ϑ, K₀) = (-1)⁻` together
with `inv_X_lt_valuation_sub_example14_33Theta` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem distance_example14_33Theta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    letI := w.1
    distance (K := K₀) ϑ = LowerSet.Iic
      (valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) := by
  let := w.1; set u := valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
  have hu_pos : 0 < u := lt_trans zero_lt_one (one_lt_valuation_inv_X w); have hu0 := hu_pos.ne'
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨fun _ ⟨b, hb⟩ ↦ hb ▸
    (inv_X_lt_valuation_sub_example14_33Theta w hη hϑ b).le, fun γ hγ ↦ ?_⟩).symm
  have hglb_η := Iic_eq_distance_iff_isGLB.mp (distance_example14_33Eta w hη).symm
  have hle : u⁻¹ * γ ≤ 1 := hglb_η.2 fun _ ⟨c, hc⟩ ↦ by
    rw [← hc]; have h1 := hγ ⟨algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ * c, rfl⟩
    dsimp only at h1 ⊢
    rw [valuation_sub_example14_33Theta_eq w hη hϑ, ← mul_assoc,
      ← map_mul (algebraMap (RatFunc k) K₀), mul_inv_cancel₀ RatFunc.X_ne_zero,
      map_one, one_mul] at h1
    change γ ≤ u * _ at h1
    calc u⁻¹ * γ ≤ u⁻¹ * (u * valuation Kbar (η - algebraMap K₀ Kbar c)) :=
          h1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
            (mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr (inv_ne_zero hu0))).le
      _ = valuation Kbar (η - algebraMap K₀ Kbar c) := inv_mul_cancel_left₀ hu0 _
  calc γ = u * (u⁻¹ * γ) := (mul_inv_cancel_left₀ hu0 γ).symm
    _ ≤ u * 1 := hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
          (mul_lt_mul_of_pos_left hlt hu_pos).le
    _ = u := mul_one u

/-- `ϑ` is approximation equivalent to `η / t` over `K₀`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem approxEquiv_example14_33Theta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    letI := w.1
    ApproxEquiv (K := K₀) ϑ (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) := by
  let := w.1
  refine ⟨?_, fun b ↦ (valuation_theta_sub_eta_div_X_lt_inv_X w hη hϑ).trans
    (inv_X_lt_valuation_sub_example14_33Theta w hη hϑ b)⟩
  rw [distance_example14_33Theta w hη hϑ]; exact (valuation_theta_sub_eta_div_X_lt_inv_X w hη hϑ).le

/-- The distance of `ϑ` over `K₀` is not `p`-idempotent
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem not_isIdempotentDistance_example14_33Theta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    letI := w.1
    ¬ IsIdempotentDistance (K := K₀) p ϑ := by
  let := w.1; intro hidem
  have hmem :
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ^ p ∈
        distance (K := K₀) ϑ :=
    hidem _ (by rw [distance_example14_33Theta w hη hϑ]; exact Set.mem_Iic.mpr le_rfl)
  rw [distance_example14_33Theta w hη hϑ] at hmem
  have hlt := pow_lt_pow_right₀ (one_lt_valuation_inv_X w) (hp.out.one_lt : (1 : ℕ) < p)
  rw [pow_one] at hlt; exact (not_le.mpr hlt) (Set.mem_Iic.mp hmem)

private theorem valuation_K₀_props :
    letI := example14_33FieldValuativeRel k p
    (∀ i : ℕ, 1 < valuation K₀ (example14_33SeqInField k p i) ∧
      valuation K₀ (example14_33SeqInField k p i) ^ (p ^ (i + 1)) =
        valuation K₀ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ∧
    (∀ (n : ℕ) {x : K₀}, x.1 ∈ example14_33Level k p n → ∃ y : RatFunc k,
      valuation K₀ x ^ (p ^ n) = valuation K₀ (algebraMap (RatFunc k) K₀ y)) := by
  let F := RatFunc k; let Fbar := AlgebraicClosure F
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have hFK₀ := valuativeExtension_example14_33Field k p
  let : Algebra K₀ Fbar := (⨆ n : ℕ, example14_33Level k p n).toSubring.subtype.toAlgebra
  have : IsScalarTower F K₀ Fbar := .of_algebraMap_eq fun _ ↦ rfl
  let wK := Classical.choice (instNonemptyExtensions K₀ Fbar)
  let := wK.1; have : ValuativeExtension K₀ Fbar := wK.2
  let wF : extensions F Fbar := ⟨wK.1, ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply F K₀ Fbar, IsScalarTower.algebraMap_apply F K₀ Fbar,
      wK.2.vle_iff_vle, hFK₀.vle_iff_vle]⟩⟩
  have hmono := mapValueGroupWithZero_strictMono (A := K₀) (B := Fbar)
  refine ⟨fun i ↦ ?_, fun n x hx ↦ ?_⟩
  · obtain ⟨h1, hpow⟩ := valuation_example14_33Seq_pow k p wF i
    exact ⟨hmono.lt_iff_lt.mp (by rw [map_one, mapValueGroupWithZero_valuation]; exact h1),
      hmono.injective (by simp only [map_pow, mapValueGroupWithZero_valuation]; exact hpow)⟩
  · obtain ⟨y, hy⟩ := valuation_pow_mem_ratFunc_of_mem_level k p wF n hx
    exact ⟨y, hmono.injective (by simp only [map_pow, mapValueGroupWithZero_valuation]; exact hy)⟩

private theorem valuation_theta_shift_props (n : ℕ) :
    letI := example14_33FieldValuativeRel k p
    let c : K₀ := example14_33PartialSum k p n * algebraMap (RatFunc k) K₀ RatFunc.X⁻¹
    let r : K₀ := algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1)) - (c ^ p - c)
    1 < valuation K₀ r ∧ valuation K₀ r ^ (p ^ n) =
      valuation K₀ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) ^ (p * p ^ n + 1) := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p; set t := algebraMap (RatFunc k) K₀ RatFunc.X⁻¹
  have ht1 : 1 < valuation K₀ t := by
    rw [← mapValueGroupWithZero_valuation (A := RatFunc k) (B := K₀),
      ← map_one (mapValueGroupWithZero (RatFunc k) K₀)]
    exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1
  cases n with
  | zero =>
    have hr : algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1)) -
        ((example14_33PartialSum k p 0 * t) ^ p - example14_33PartialSum k p 0 * t) =
        t ^ (p + 1) := by simp [example14_33PartialSum, zero_pow hp.out.ne_zero, t]
    dsimp only; rw [hr, map_pow, pow_zero, pow_one, mul_one]
    exact ⟨one_lt_pow₀ ht1 (Nat.succ_ne_zero p), rfl⟩
  | succ m =>
    have hprops := (valuation_K₀_props (k := k) (p := p)).1
    have ha0p : valuation K₀ (example14_33SeqInField k p 0) ^ p = valuation K₀ t := by
      simpa only [zero_add, pow_one] using (hprops 0).2
    have ha_le (i : ℕ) : valuation K₀ (example14_33SeqInField k p i) ≤
        valuation K₀ (example14_33SeqInField k p 0) := by
      by_contra hlt; push Not at hlt
      have h1 : valuation K₀ (example14_33SeqInField k p i) ^ p ≤ valuation K₀ t := by
        rw [← (hprops i).2]
        exact (Nat.le_self_pow (Nat.succ_ne_zero i) p).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
          fun h ↦ (pow_lt_pow_right₀ (hprops i).1 h).le
      have h2 : valuation K₀ t < valuation K₀ (example14_33SeqInField k p i) ^ p := by
        rw [← ha0p]; exact lt_of_le_of_ne (pow_le_pow_left₀ zero_le hlt.le p) fun heq ↦
          hlt.ne ((pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp heq)
      exact not_lt_of_ge h1 h2
    have hcs_le : ∀ j : ℕ, valuation K₀ (example14_33PartialSum k p j) ≤
        valuation K₀ (example14_33SeqInField k p 0) := fun j ↦ Nat.rec
      (by simp [example14_33PartialSum]) (fun j ih ↦ by
        rw [example14_33PartialSum, Finset.sum_range_succ, ← example14_33PartialSum]
        exact ((valuation K₀).map_add _ _).trans (max_le ih (ha_le j))) j
    set c : K₀ := example14_33PartialSum k p (m + 1) * t; set a := example14_33SeqInField k p m
    have hr : algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1)) - (c ^ p - c) =
        c + -(a * t ^ p) := by
      have hcp : c ^ p = t ^ (p + 1) + a * t ^ p := by
        rw [mul_pow, example14_33PartialSum_succ_pow m, add_mul, ← pow_succ']
      rw [map_pow]; change t ^ (p + 1) - (c ^ p - c) = _; rw [hcp]; ring
    have hlt_c : valuation K₀ c < valuation K₀ (-(a * t ^ p)) := by
      rw [Valuation.map_neg]; by_contra hge; push Not at hge
      have hle_c : valuation K₀ c ≤
          valuation K₀ (example14_33SeqInField k p 0) * valuation K₀ t := by
        rw [map_mul]
        exact (hcs_le (m + 1)).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
          (mul_lt_mul_of_pos_right h (lt_trans zero_lt_one ht1)).le
      have hcp_le : valuation K₀ c ^ p ≤ valuation K₀ t ^ (p + 1) :=
        (pow_le_pow_left₀ zero_le hle_c p).trans (by rw [mul_pow, ha0p, ← pow_succ'])
      have hlt_exp : p + 1 < p * p := ((Nat.add_lt_add_left hp.out.one_lt p).trans_eq
        (mul_two p).symm).trans_le (Nat.mul_le_mul_left p hp.out.two_le)
      have hlt2 : valuation K₀ t ^ (p * p) < valuation K₀ (a * t ^ p) ^ p := by
        rw [map_mul, map_pow, mul_pow, ← pow_mul]
        simpa [one_mul] using mul_lt_mul_of_pos_right (one_lt_pow₀ (hprops m).1 hp.out.ne_zero)
          (lt_trans zero_lt_one (one_lt_pow₀ ht1 (mul_ne_zero hp.out.ne_zero hp.out.ne_zero)))
      exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge p)
        ((hcp_le.trans_lt (pow_lt_pow_right₀ ht1 hlt_exp)).trans hlt2)
    dsimp only; rw [hr, Valuation.map_add_eq_of_lt_right (valuation K₀) hlt_c, Valuation.map_neg,
      map_mul, map_pow]
    exact ⟨(hprops m).1.trans (by
        simpa [mul_one] using mul_lt_mul_of_pos_left (one_lt_pow₀ ht1 hp.out.ne_zero)
          (lt_trans zero_lt_one (hprops m).1)),
      by rw [mul_pow, (hprops m).2, ← pow_mul, ← pow_succ']⟩

/-- The valuation on `K₀` extends uniquely to `K₀(ϑ)`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem subsingleton_extensions_example14_33Field_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p) :
    letI := example14_33FieldValuativeRel k p; Subsingleton (extensions K₀ K₀⟮ϑ⟯) := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  have := charP_ratFunc k p; have := charP_example14_33Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  refine ⟨fun w₁ w₂ ↦ Subtype.ext (ValuativeRel.ext (funext₂ fun x y ↦ propext ?_))⟩
  have hrange : ∀ z : K₀⟮ϑ⟯, ∃ q : K₀[X], Polynomial.aeval ϑ q = z.1 := fun z ↦ by
    have hz : z.1 ∈ Algebra.adjoin K₀ ({ϑ} : Set Kbar) :=
      (adjoin_simple_le_iff.mpr (Algebra.subset_adjoin (R := K₀) (Set.mem_singleton ϑ)) :
        K₀⟮ϑ⟯ ≤ subalgebraEquivIntermediateField (Algebra.adjoin K₀ ({ϑ} : Set Kbar))) z.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz; exact hz
  obtain ⟨px, hpx⟩ := hrange x; obtain ⟨py, hpy⟩ := hrange y
  choose nx hnx using fun i : ℕ ↦ exists_mem_example14_33Level k p (px.coeff i)
  choose ny hny using fun i : ℕ ↦ exists_mem_example14_33Level k p (py.coeff i)
  let n : ℕ := max (px.support.sup nx) (py.support.sup ny)
  let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
  let ιL : L →+* K₀ :=
    { toFun := fun z ↦ ⟨z.1, le_iSup (example14_33Level k p) n z.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let jL : L →+* Kbar := (algebraMap K₀ Kbar).comp ιL; let : Algebra L Kbar := jL.toAlgebra
  let : ValuativeRel L := @ValuativeRel.comap L K₀ _ _ (example14_33FieldValuativeRel k p) ιL
  let c : K₀ := example14_33PartialSum k p n * algebraMap (RatFunc k) K₀ RatFunc.X⁻¹
  have hcL : c.1 ∈ L := mul_mem (example14_33PartialSum_mem_level n) (L.algebraMap_mem RatFunc.X⁻¹)
  let r : K₀ := algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1)) - (c ^ p - c)
  have hrL : r.1 ∈ L := sub_mem (L.algebraMap_mem _) (sub_mem (pow_mem hcL p) hcL)
  let rL : L := ⟨r.1, hrL⟩; let ϑn : Kbar := ϑ - algebraMap K₀ Kbar c
  have hϑn : ϑn ^ p - ϑn = algebraMap L Kbar rL := by
    change (ϑ - algebraMap K₀ Kbar c) ^ p - (ϑ - algebraMap K₀ Kbar c) = algebraMap K₀ Kbar r
    rw [sub_pow_char, map_sub, map_sub, map_pow (algebraMap K₀ Kbar) c,
      show ϑ ^ p - algebraMap K₀ Kbar c ^ p - (ϑ - algebraMap K₀ Kbar c) =
        (ϑ ^ p - ϑ) - (algebraMap K₀ Kbar c ^ p - algebraMap K₀ Kbar c) by ring,
      hϑ, example14_33Theta_rhs_eq hη]
  have hLprops : 1 < valuation L rL ∧ ∀ z : L, valuation L z ^ p ≠ valuation L rL := by
    let : Algebra L K₀ := ιL.toAlgebra
    have : ValuativeExtension L K₀ :=
      ⟨fun a b ↦ (@comap_vle_iff L K₀ _ _ (example14_33FieldValuativeRel k p) ιL a b).symm⟩
    obtain ⟨h1r, hpowr⟩ := valuation_theta_shift_props (k := k) (p := p) n
    refine ⟨(mapValueGroupWithZero_strictMono (A := L) (B := K₀)).lt_iff_lt.mp
      (by rw [map_one, mapValueGroupWithZero_valuation]; exact h1r), fun z hz ↦ ?_⟩
    have hzK := congrArg (mapValueGroupWithZero L K₀) hz
    rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hzK
    change valuation K₀ (ιL z) ^ p = valuation K₀ r at hzK
    obtain ⟨q, hq⟩ := (valuation_K₀_props (k := k) (p := p)).2 n (x := ιL z) z.2
    have hqF : valuation (RatFunc k) q ^ p =
        valuation (RatFunc k) RatFunc.X⁻¹ ^ (p * p ^ n + 1) :=
      (mapValueGroupWithZero_strictMono (A := RatFunc k) (B := K₀)).injective (by
        rw [map_pow, map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
          ← hq, ← pow_mul, mul_comm, pow_mul, hzK, hpowr])
    refine (ratFunc_inv_X_val_props k (p := p)).2 (q * RatFunc.X ^ (p ^ n)) ?_
    rw [map_mul, mul_pow, hqF, map_pow, ← pow_mul, mul_comm (p ^ n) p, ← map_pow, ← map_pow,
      ← map_mul, pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero,
      one_pow, one_mul]
  let M : IntermediateField L Kbar := L⟮ϑn⟯; let : Algebra L M := M.algebra
  have hϑM : ϑ ∈ M := by
    rw [show ϑ = ϑn + algebraMap L Kbar ⟨c.1, hcL⟩ from (sub_add_cancel ϑ _).symm]
    exact add_mem (mem_adjoin_simple_self L ϑn) (M.algebraMap_mem ⟨c.1, hcL⟩)
  have hmemM (q : K₀[X]) (hq : ∀ i ∈ q.support, (q.coeff i).1 ∈ L) :
      Polynomial.aeval ϑ q ∈ M := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    refine sum_mem fun i hi ↦ mul_mem ?_ (pow_mem hϑM _)
    have hEq : algebraMap K₀ Kbar (q.coeff i) = algebraMap L Kbar ⟨(q.coeff i).1, hq i hi⟩ :=
      congrArg (algebraMap K₀ Kbar) (Subtype.ext rfl)
    rw [hEq]; exact M.algebraMap_mem ⟨(q.coeff i).1, hq i hi⟩
  have hxM : x.1 ∈ M := hpx ▸ hmemM px fun i hi ↦ example14_33Level_mono k p
    ((Finset.le_sup hi).trans (le_max_left _ _)) (hnx i)
  have hyM : y.1 ∈ M := hpy ▸ hmemM py fun i hi ↦ example14_33Level_mono k p
    ((Finset.le_sup hi).trans (le_max_right _ _)) (hny i)
  let eM : M →+* K₀⟮ϑ⟯ :=
    { toFun := fun z ↦ ⟨z.1, by
        let S : IntermediateField L Kbar :=
          { K₀⟮ϑ⟯.toSubfield with algebraMap_mem' := fun a ↦ K₀⟮ϑ⟯.algebraMap_mem (ιL a) }
        exact (adjoin_simple_le_iff.mpr
          (sub_mem (mem_adjoin_simple_self K₀ ϑ) (K₀⟮ϑ⟯.algebraMap_mem c)) : M ≤ S) z.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let mkV (w : extensions K₀ K₀⟮ϑ⟯) : extensions L M :=
    ⟨@ValuativeRel.comap M K₀⟮ϑ⟯ _ _ w.1 eM, by
      let := @ValuativeRel.comap M K₀⟮ϑ⟯ _ _ w.1 eM; let := w.1
      exact ⟨fun a b ↦ by
        rw [@comap_vle_iff M K₀⟮ϑ⟯ _ _ w.1 eM,
          @comap_vle_iff L K₀ _ _ (example14_33FieldValuativeRel k p) ιL]
        exact w.2.vle_iff_vle (ιL a) (ιL b)⟩⟩
  have hv : (mkV w₁).1 = (mkV w₂).1 := congrArg Subtype.val
    (((artinSchreier_step_props hϑn hLprops.1 hLprops.2 (mkV w₁)).2.2.2.1).elim (mkV w₁) (mkV w₂))
  have hiff := iff_of_eq
    (congrFun (congrFun (congrArg (fun r : ValuativeRel M ↦ r.vle) hv) ⟨x.1, hxM⟩) ⟨y.1, hyM⟩)
  rw [@comap_vle_iff M K₀⟮ϑ⟯ _ _ w₁.1 eM, @comap_vle_iff M K₀⟮ϑ⟯ _ _ w₂.1 eM] at hiff; exact hiff

/-- When `k` is algebraically closed, `K₀(ϑ) / K₀` is an immediate extension
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem isImmediate_example14_33Field_theta [IsAlgClosed k] {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p)
    (v : letI := example14_33FieldValuativeRel k p; extensions K₀ K₀⟮ϑ⟯) :
    letI := example14_33FieldValuativeRel k p; letI := v.1
    haveI : ValuativeExtension K₀ K₀⟮ϑ⟯ := v.2; ValuativeExtension.IsImmediate K₀ K₀⟮ϑ⟯ := by
  let := example14_33FieldValuativeRel k p; let := v.1; have : ValuativeExtension K₀ K₀⟮ϑ⟯ := v.2
  have := charP_example14_33Field k p; have := isAlgClosed_residueField_example14_33Field k p
  have := isGalois_adjoin_artinSchreier (hϑ.trans (example14_33Theta_rhs_eq hη))
  have : FiniteDimensional K₀ K₀⟮ϑ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ϑ)
  have := subsingleton_extensions_example14_33Field_theta hη hϑ
  have hdeg : Module.finrank K₀ K₀⟮ϑ⟯ = p := finrank_example14_33Field_theta hη hϑ
  have : Finite (K₀⟮ϑ⟯ ≃ₐ[K₀] K₀⟮ϑ⟯) := Nat.finite_of_card_ne_zero
    (by rw [IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos.ne')
  let : Fintype (K₀⟮ϑ⟯ ≃ₐ[K₀] K₀⟮ϑ⟯) := Fintype.ofFinite _
  have hle_aut (σ : K₀⟮ϑ⟯ ≃ₐ[K₀] K₀⟮ϑ⟯) (z : K₀⟮ϑ⟯) :
      valuation K₀⟮ϑ⟯ (σ z) ≤ valuation K₀⟮ϑ⟯ z := by
    let wσ : extensions K₀ K₀⟮ϑ⟯ :=
      ⟨@ValuativeRel.comap K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1 (σ.symm : K₀⟮ϑ⟯ →+* K₀⟮ϑ⟯), by
        let := @ValuativeRel.comap K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1 (σ.symm : K₀⟮ϑ⟯ →+* K₀⟮ϑ⟯)
        exact ⟨fun a b ↦ by
          rw [@comap_vle_iff K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1]
          simpa [AlgEquiv.commutes] using v.2.vle_iff_vle a b⟩⟩
    have heq : @ValuativeRel.comap K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1 (σ.symm : K₀⟮ϑ⟯ →+* K₀⟮ϑ⟯) = v.1 :=
      congrArg Subtype.val (Subsingleton.elim wσ v)
    have hstrict (a b : K₀⟮ϑ⟯) :
        valuation K₀⟮ϑ⟯ (σ a) < valuation K₀⟮ϑ⟯ (σ b) ↔ valuation K₀⟮ϑ⟯ a < valuation K₀⟮ϑ⟯ b := by
      have hvle (u s : K₀⟮ϑ⟯) : σ u ≤ᵥ σ s ↔ u ≤ᵥ s := by
        have h : (@ValuativeRel.comap K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1 (σ.symm : K₀⟮ϑ⟯ →+* K₀⟮ϑ⟯)).vle
            (σ u) (σ s) ↔ v.1.vle (σ u) (σ s) := by rw [heq]
        rw [@comap_vle_iff K₀⟮ϑ⟯ K₀⟮ϑ⟯ _ _ v.1] at h; simpa using h.symm
      simp only [lt_iff_le_not_ge, ← (valuation K₀⟮ϑ⟯).vle_iff_le, hvle]
    by_contra hnot; push Not at hnot
    have hiter : ∀ m : ℕ, valuation K₀⟮ϑ⟯ z < valuation K₀⟮ϑ⟯ ((σ ^ (m + 1)) z) := fun m ↦ Nat.rec
      (by simpa using hnot)
      (fun _ ih ↦ by rw [pow_succ']; exact hnot.trans ((hstrict _ _).mpr ih)) m
    have hc := hiter (orderOf σ - 1)
    rw [Nat.sub_add_cancel (isOfFinOrder_of_finite σ).orderOf_pos, pow_orderOf_eq_one,
      AlgEquiv.one_apply] at hc; exact lt_irrefl _ hc
  have hval_aut (σ : K₀⟮ϑ⟯ ≃ₐ[K₀] K₀⟮ϑ⟯) (z : K₀⟮ϑ⟯) : valuation K₀⟮ϑ⟯ (σ z) = valuation K₀⟮ϑ⟯ z :=
    le_antisymm (hle_aut σ z) (by simpa [AlgEquiv.aut_inv] using hle_aut σ⁻¹ (σ z))
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := K₀⟮ϑ⟯) γ
    let y : K₀⟮ϑ⟯ := ∏ σ : K₀⟮ϑ⟯ ≃ₐ[K₀] K₀⟮ϑ⟯, σ x
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed y).mpr
      fun τ ↦ by
        simp only [y, map_prod]; exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl)
    have hvy : valuation K₀⟮ϑ⟯ y = valuation K₀⟮ϑ⟯ x ^ p := by
      simp only [y, map_prod, hval_aut, Finset.prod_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hc0 : valuation K₀ c ≠ 0 := fun h0 ↦ pow_ne_zero p hγ0 (by
      rw [← hvy, ← hc, ← mapValueGroupWithZero_valuation (A := K₀), h0, map_zero])
    obtain ⟨δ, hδ⟩ := valueGroup_example14_33Field_p_divisible k p (Units.mk0 (valuation K₀ c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp ?_⟩
    have h1 : mapValueGroupWithZero K₀ K₀⟮ϑ⟯ δ.1 ^ p = valuation K₀⟮ϑ⟯ x ^ p := by
      rw [← map_pow, show δ.1 ^ p = valuation K₀ c from congrArg Units.val hδ,
        mapValueGroupWithZero_valuation, hc, hvy]
    exact h1, fun y ↦ by
    have := finite_residueField_extension (K := K₀) (L := K₀⟮ϑ⟯)
    have hint : IsIntegral 𝓀[K₀] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[K₀] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[K₀] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp (dvd_iff_isRoot.mpr hc)).resolve_left
          (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[K₀] y; rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

/-- When `k` is algebraically closed, `defect K₀⟮ϑ⟯ v = p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem defect_example14_33Field_theta [IsAlgClosed k] {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p)
    (v : letI := example14_33FieldValuativeRel k p; extensions K₀ K₀⟮ϑ⟯) :
    letI := example14_33FieldValuativeRel k p; defect K₀⟮ϑ⟯ v = (p : ℚ) := by
  let := example14_33FieldValuativeRel k p; let := v.1; have : ValuativeExtension K₀ K₀⟮ϑ⟯ := v.2
  have := subsingleton_extensions_example14_33Field_theta hη hϑ
  have : FiniteDimensional K₀ K₀⟮ϑ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ϑ)
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
    (isImmediate_example14_33Field_theta hη hϑ v)
  rw [defect_eq_finrank_div_of_subsingleton K₀⟮ϑ⟯ v, finrank_example14_33Field_theta hη hϑ]
  change (p : ℚ) / ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]; norm_num
end Theta
end ValuativeRel
