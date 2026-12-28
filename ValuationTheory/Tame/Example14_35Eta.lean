/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35Field
public import ValuationTheory.Tame.ArtinSchreierDefect
public import ValuationTheory.Tame.Example14_34ThetaDefect

/-!
# Example 14.35: `η`, `dist(η, K) = 0⁻`, and dependent Artin–Schreier `ϑ` (Kuhlmann, §14.9)

Carries over the Example 14.33 approximation and dependent Artin–Schreier constructions to
`K = example14_35Field k p = k(t)^r(a_i | i ∈ ℕ)` for **Kuhlmann, *Valuation Theory*, §14.9,
Example 14.35** (p. 379): partial sums `c_n = ∑_{i < n} a_i`, `η ^ p = 1 / t`,
`1 < v(η - b)` for all `b ∈ K`, `η ∉ K`, `dist(η, K) = 0⁻` (`distance η = LowerSet.Iic 1`),
`K(η) / K` purely inseparable and immediate, and the dependent Artin–Schreier generator `ϑ`
with `ϑ ^ p - ϑ = (η / t) ^ p = 1 / t ^ (p + 1)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_35Eta

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_35Field k p
local notation "Kbar" => AlgebraicClosure (example14_35Field k p)

/-- The `n`-th partial sum `c_n = ∑_{i < n} a_i` in `example14_35Field k p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35PartialSum (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) : example14_35Field k p :=
  ∑ i ∈ Finset.range n, example14_35SeqInField k p i

/-- The `n`-th partial sum `c_n` lies in the `n`-th level `K_n`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35PartialSum_mem_level (n : ℕ) :
    (example14_35PartialSum k p n).1 ∈ example14_35Level k p n := by
  induction n with
  | zero =>
    rw [example14_35PartialSum, Finset.sum_range_zero]
    exact zero_mem (example14_35Level k p 0)
  | succ n ih =>
    rw [example14_35PartialSum, Finset.sum_range_succ]
    exact add_mem (example14_35Level_mono k p (Nat.le_succ n) ih) (example14_35Seq_mem_level k p n)

/-- For every `n`, `c_{n+1} ^ p = 1 / t + a_n` in `example14_35Field k p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35PartialSum_succ_pow (n : ℕ) :
    (example14_35PartialSum k p (n + 1)) ^ p =
      algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ + example14_35SeqInField k p n := by
  have := charP_example14_35Field k p
  induction n with
  | zero =>
    have h0 : example14_35SeqInField k p 0 ^ p - example14_35SeqInField k p 0 =
        algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ :=
      Subtype.ext (example14_35Seq_zero k p)
    rw [example14_35PartialSum, zero_add, Finset.sum_range_one]
    exact eq_add_of_sub_eq h0
  | succ n ih =>
    have hs : example14_35SeqInField k p (n + 1) ^ p - example14_35SeqInField k p (n + 1) =
        -(example14_35SeqInField k p n) :=
      Subtype.ext (example14_35Seq_succ k p n)
    rw [example14_35PartialSum, Finset.sum_range_succ, add_pow_char, ← example14_35PartialSum,
      ih, eq_add_of_sub_eq hs]
    ring

/-- A root `η` of `X ^ p - 1 / t` in `AlgebraicClosure (example14_35Field k p)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35Eta (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] : AlgebraicClosure (example14_35Field k p) :=
  Classical.choose <| IsAlgClosed.exists_pow_nat_eq
    (algebraMap (example14_35Field k p) (AlgebraicClosure (example14_35Field k p))
      (algebraMap (RatFunc k) (example14_35Field k p) RatFunc.X⁻¹)) hp.out.pos

/-- `η ^ p = 1 / t` in `AlgebraicClosure (example14_35Field k p)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Eta_pow :
    example14_35Eta k p ^ p =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) :=
  Classical.choose_spec <| IsAlgClosed.exists_pow_nat_eq
    (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) hp.out.pos

private theorem example14_35_eta_sub_partialSum_succ_pow (n : ℕ) :
    (example14_35Eta k p - algebraMap K₀ Kbar (example14_35PartialSum k p (n + 1))) ^ p =
      -algebraMap K₀ Kbar (example14_35SeqInField k p n) := by
  have := charP_example14_35Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  rw [sub_pow_char, example14_35Eta_pow, ← map_pow, example14_35PartialSum_succ_pow, map_add]
  ring

/-- Unattained infimum: `1 < v(η - b)` for all `b ∈ K`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem one_lt_valuation_sub_example14_35Eta (b : K₀) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    1 < valuation Kbar (example14_35Eta k p - algebraMap K₀ Kbar b) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  obtain ⟨n, hb⟩ := exists_mem_example14_35Level k p b
  let d : K₀ := example14_35PartialSum k p n - b
  have hle : valuation Kbar (algebraMap K₀ Kbar (example14_35SeqInField k p n)) ≤
      valuation Kbar (algebraMap K₀ Kbar (example14_35SeqInField k p n + d)) := by
    rw [← mapValueGroupWithZero_valuation (A := K₀), ← mapValueGroupWithZero_valuation (A := K₀)]
    refine (mapValueGroupWithZero_strictMono (A := K₀) (B := Kbar)).monotone ?_
    rcases lt_or_gt_of_ne (valuation_seq_not_mem_level_example14_35 k p n (x := d)
      (sub_mem (example14_35PartialSum_mem_level n) hb)) with hlt | hgt
    · rw [add_comm, Valuation.map_add_eq_of_lt_right (valuation K₀) hlt]
    · rw [Valuation.map_add_eq_of_lt_right (valuation K₀) hgt]; exact hgt.le
  have ha1 : 1 < valuation Kbar (algebraMap K₀ Kbar (example14_35SeqInField k p n)) := by
    rw [← mapValueGroupWithZero_valuation (A := K₀), ← map_one (mapValueGroupWithZero K₀ Kbar)]
    exact mapValueGroupWithZero_strictMono (valuation_example14_35SeqInField_pow k p n).1
  have hη_lt :
      valuation Kbar (example14_35Eta k p -
          algebraMap K₀ Kbar (example14_35PartialSum k p (n + 1))) <
        valuation Kbar (algebraMap K₀ Kbar (example14_35SeqInField k p n)) := by
    by_contra hge; push Not at hge
    have h2 := pow_lt_pow_right₀ (lt_of_lt_of_le ha1 hge) hp.out.one_lt
    rw [pow_one, ← map_pow, example14_35_eta_sub_partialSum_succ_pow n, Valuation.map_neg] at h2
    exact not_lt_of_ge hge h2
  have hsplit : example14_35Eta k p - algebraMap K₀ Kbar b =
      (example14_35Eta k p - algebraMap K₀ Kbar (example14_35PartialSum k p (n + 1))) +
        algebraMap K₀ Kbar (example14_35SeqInField k p n + d) := by
    simp only [d, example14_35PartialSum, Finset.sum_range_succ, map_add, map_sub]; ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar) (lt_of_lt_of_le hη_lt hle)]
  exact lt_of_lt_of_le ha1 hle

/-- `η ∉ K` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_mem_example14_35Field_eta :
    example14_35Eta k p ∉ (⊥ : IntermediateField K₀ Kbar) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  intro hmem
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hlt := one_lt_valuation_sub_example14_35Eta (k := k) (p := p) b
  rw [hb, sub_self, map_zero] at hlt
  exact not_lt_of_ge zero_le hlt

/-- `distance η = LowerSet.Iic 1` over `K`, encoding `dist(η, K) = 0⁻`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem distance_example14_35Eta :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    distance (K := K₀) (example14_35Eta k p) = LowerSet.Iic 1 := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨fun _ ⟨b, hb⟩ ↦ hb ▸
    (one_lt_valuation_sub_example14_35Eta b).le, fun γ hγ ↦ ?_⟩).symm
  by_contra hlt; push Not at hlt
  have := isRankLeOne_example14_35Field k p
  have : MulArchimedean (ValueGroupWithZero Kbar) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp
      (isRankLeOne_of_algebraic (K := K₀) (L := Kbar))
  obtain ⟨N, hN⟩ := MulArchimedean.arch
    (valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) hlt
  have hpow : valuation Kbar (example14_35Eta k p -
        algebraMap K₀ Kbar (example14_35PartialSum k p (N + 1))) ^ (p ^ (N + 2)) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
    rw [show p ^ (N + 2) = p * p ^ (N + 1) from pow_succ' p (N + 1), pow_mul, ← map_pow,
      example14_35_eta_sub_partialSum_succ_pow N, Valuation.map_neg,
      ← mapValueGroupWithZero_valuation (A := K₀), ← map_pow,
      (valuation_example14_35SeqInField_pow k p N).2, mapValueGroupWithZero_valuation]
  exact not_lt_of_ge
    ((pow_le_pow_left₀ zero_le (hγ ⟨example14_35PartialSum k p (N + 1), rfl⟩) _).trans
      (hpow.le.trans hN))
    (pow_lt_pow_right₀ hlt
      ((Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le N)).trans
        (Nat.pow_lt_pow_right hp.out.one_lt (by omega : N < N + 2))))

/-- `K(η) / K` is purely inseparable (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyInseparable_example14_35Field_eta :
    IsPurelyInseparable K₀ K₀⟮example14_35Eta k p⟯ := by
  have := charP_example14_35Field k p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  have : ExpChar K₀ p := .prime hp.out
  rw [isPurelyInseparable_iff_pow_mem K₀ p]
  intro z
  let S : IntermediateField K₀ Kbar :=
    { carrier := {x | x ^ p ∈ (⊥ : IntermediateField K₀ Kbar)}
      mul_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, mul_pow]; exact mul_mem hx hy
      one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, add_pow_char]; exact add_mem hx hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.out.ne_zero]; exact zero_mem _
      inv_mem' := fun _ hx ↦ by
        simp only [Set.mem_ofPred_eq, inv_pow]; exact inv_mem hx
      algebraMap_mem' := fun c ↦ by
        simp only [Set.mem_ofPred_eq, ← map_pow]; exact IntermediateField.algebraMap_mem _ _ }
  have hle : K₀⟮example14_35Eta k p⟯ ≤ S :=
    adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨_, example14_35Eta_pow.symm⟩)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle z.2)
  exact ⟨1, c, Subtype.ext (by rw [pow_one]; exact hc)⟩

/-- When `k` is algebraically closed, `K(η) / K` is immediate
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isImmediateIn_example14_35Field_eta [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    IsImmediateIn K₀ K₀⟮example14_35Eta k p⟯ := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  let E : IntermediateField K₀ Kbar := K₀⟮example14_35Eta k p⟯
  let := ValuativeRel.comap (algebraMap E Kbar)
  have : ValuativeExtension K₀ E := valuativeExtension_of_intermediateField E
  have := charP_example14_35Field k p
  have : IsAlgClosed 𝓀[K₀] := isAlgClosed_residueField_example14_35Field k p
  have : FiniteDimensional K₀ E :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K₀) (example14_35Eta k p))
  have hfin : Module.finrank K₀ E = p :=
    finrank_adjoin_eq_prime_of_pow_mem (example14_35Eta_pow (k := k) (p := p))
      (not_mem_example14_35Field_eta (k := k) (p := p))
  exact example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := K₀) (E := E) (p := p)
    hfin (valueGroup_example14_35Field_divisible k p p hp.out.pos)

/-- Right-hand side `(η / t) ^ p = 1 / t ^ (p + 1)` of the dependent Artin–Schreier polynomial
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35ThetaRhs : Kbar :=
  (example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p

/-- `(η / t) ^ p = 1 / t ^ (p + 1)` in `AlgebraicClosure K`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35ThetaRhs_eq :
    example14_35ThetaRhs (k := k) (p := p) =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1))) := by
  rw [example14_35ThetaRhs, div_pow, example14_35Eta_pow, div_eq_mul_inv, ← map_pow, ← map_pow,
    ← map_inv₀, ← map_inv₀, ← inv_pow, ← map_mul, ← map_mul, ← pow_succ']

/-- A root `ϑ` of `X ^ p - X - (η / t) ^ p` in `AlgebraicClosure K`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35Theta : Kbar :=
  Classical.choose <| IsAlgClosed.exists_root
    (artinSchreierPoly p (example14_35ThetaRhs (k := k) (p := p)))
    (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero, artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero)

/-- `ϑ ^ p - ϑ = (η / t) ^ p` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Theta_artinSchreier :
    example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p) =
      example14_35ThetaRhs (k := k) (p := p) := by
  have h := Classical.choose_spec <| IsAlgClosed.exists_root
    (artinSchreierPoly p (example14_35ThetaRhs (k := k) (p := p)))
    (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero, artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero)
  simpa [IsRoot, example14_35Theta, artinSchreierPoly, sub_eq_zero] using h

private theorem example14_35_one_lt_valuation_inv_X :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    1 < valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  rw [← mapValueGroupWithZero_valuation (A := K₀), ← map_one (mapValueGroupWithZero K₀ Kbar),
    ← (valuation_example14_35SeqInField_pow k p 0).2]
  exact mapValueGroupWithZero_strictMono
    (one_lt_pow₀ (valuation_example14_35SeqInField_pow k p 0).1 (pow_ne_zero _ hp.out.ne_zero))

/-- `v(ϑ - η / t) < v(1 / t)` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    valuation Kbar (example14_35Theta (k := k) (p := p) -
        example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) <
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := charP_example14_35Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  have hu1 := example14_35_one_lt_valuation_inv_X (k := k) (p := p)
  have hϑ : example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p) =
      (example14_35Eta k p /
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p :=
    example14_35Theta_artinSchreier
  have hdiff_pow :
      (example14_35Theta (k := k) (p := p) -
        example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p =
        example14_35Theta (k := k) (p := p) := by
    rw [sub_pow_char, ← hϑ]; ring
  have hv_rhs : valuation Kbar
      (example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p)) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ^ (p + 1) := by
    rw [example14_35Theta_artinSchreier, example14_35ThetaRhs_eq, map_pow, map_pow, map_pow]
  have hvϑ : valuation Kbar (example14_35Theta (k := k) (p := p)) ^ p =
      valuation Kbar (example14_35Theta (k := k) (p := p) ^ p -
        example14_35Theta (k := k) (p := p)) :=
    (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p)
      (hv_rhs ▸ one_lt_pow₀ hu1 (Nat.succ_ne_zero p))).2
  have hpow_eq : valuation Kbar (example14_35Theta (k := k) (p := p) -
        example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ (p * p) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) ^ (p + 1) := by
    rw [pow_mul, ← map_pow, hdiff_pow, hvϑ, hv_rhs]
  have hlt_exp : p + 1 < p * p :=
    ((Nat.add_lt_add_left hp.out.one_lt p).trans_eq (mul_two p).symm).trans_le
      (Nat.mul_le_mul_left p hp.out.two_le)
  by_contra hge; push Not at hge
  exact not_lt_of_ge (hpow_eq ▸ pow_le_pow_left₀ zero_le hge (p * p))
    (pow_lt_pow_right₀ hu1 hlt_exp)

/-- For all `b ∈ K`, `v(1 / t) < v(ϑ - b)` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem inv_X_lt_valuation_sub_example14_35Theta (b : K₀) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
      valuation Kbar (example14_35Theta (k := k) (p := p) - algebraMap K₀ Kbar b) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have ht0 : algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hdiv :
      example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) -
          algebraMap K₀ Kbar b =
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
          (example14_35Eta k p -
            algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X * b)) := by
    rw [map_mul, map_inv₀, map_inv₀, mul_sub, ← div_eq_inv_mul, ← mul_assoc,
      inv_mul_cancel₀ ht0, one_mul]
  have hright :
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
        valuation Kbar (example14_35Eta k p /
          algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) - algebraMap K₀ Kbar b) := by
    rw [hdiv, map_mul]
    simpa [mul_one] using mul_lt_mul_of_pos_left
      (one_lt_valuation_sub_example14_35Eta (algebraMap (RatFunc k) K₀ RatFunc.X * b))
      (lt_trans zero_lt_one (example14_35_one_lt_valuation_inv_X (k := k) (p := p)))
  have hsplit : example14_35Theta (k := k) (p := p) - algebraMap K₀ Kbar b =
      (example14_35Theta (k := k) (p := p) -
        example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) +
      (example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) -
        algebraMap K₀ Kbar b) := by
    ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar)
    ((valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)).trans hright)]
  exact hright

/-- `ϑ ∉ K` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_mem_example14_35Field_theta :
    example14_35Theta (k := k) (p := p) ∉ (⊥ : IntermediateField K₀ Kbar) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  intro hmem
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hlt := inv_X_lt_valuation_sub_example14_35Theta (k := k) (p := p) b
  rw [hb, sub_self, map_zero] at hlt
  exact not_lt_of_ge zero_le hlt

/-- `ϑ ~_K η / t` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem approxEquiv_example14_35Theta :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    ApproxEquiv (K := K₀) (example14_35Theta (k := k) (p := p))
      (example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · exact ((valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)).trans
      (inv_X_lt_valuation_sub_example14_35Theta b)).le
  · exact (valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)).trans
      (inv_X_lt_valuation_sub_example14_35Theta b)

/-- When `k` is algebraically closed, `ϑ` generates a dependent Artin–Schreier defect
extension of `K` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isDependent_example14_35Field_theta [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    IsDependentArtinSchreierDefect p (example14_35Theta (k := k) (p := p)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  have ht0 : algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  refine ⟨example14_35Eta k p / algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X),
    ?_, ⟨algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1)),
      (example14_35ThetaRhs_eq (k := k) (p := p)).symm⟩, ?_,
    approxEquiv_example14_35Theta⟩
  · intro h
    refine not_mem_example14_35Field_eta (k := k) (p := p) ?_
    rw [← div_mul_cancel₀ (example14_35Eta k p) ht0]
    exact mul_mem h ((⊥ : IntermediateField K₀ Kbar).algebraMap_mem _)
  · have hadj : K₀⟮example14_35Eta k p /
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)⟯ =
        K₀⟮example14_35Eta k p⟯ := by
      apply le_antisymm
      · refine adjoin_simple_le_iff.mpr ?_
        exact div_mem (mem_adjoin_simple_self K₀ _) (IntermediateField.algebraMap_mem _ _)
      · refine adjoin_simple_le_iff.mpr ?_
        have hmem : example14_35Eta k p /
            algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) *
            algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ∈
            K₀⟮example14_35Eta k p /
              algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)⟯ :=
          mul_mem (mem_adjoin_simple_self K₀ _) (IntermediateField.algebraMap_mem _ _)
        rwa [div_mul_cancel₀ (example14_35Eta k p) ht0] at hmem
    rw [hadj]
    exact isImmediateIn_example14_35Field_eta

end Example14_35Eta

end ValuativeRel
