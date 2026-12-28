/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34ThetaDefect

/-!
# Example 14.34: perfect hull `L^{1/p^∞}` and independent Artin–Schreier defect (Kuhlmann, §14.9)

Formalizes the closing paragraph of **Kuhlmann, *Valuation Theory*, §14.9, Example 14.34**
(pp. 378–379): for the Zorn-maximal field `L = example14_34MaximalField k p` and its
perfect hull `L^{1/p^∞} = example14_34PerfectHull k p`, the Artin–Schreier extension
`L^{1/p^∞}(ϑ) / L^{1/p^∞}` is still immediate of degree `p` with unique valuation extension
and `defect = p`, and since `L^{1/p^∞}` is perfect it is independent. Thus `L^{1/p^∞}`
admits an independent Artin–Schreier defect extension whereas `L` does not, showing that
Lemma 14.28 (printed as Lemma 15.29) fails without finiteness: `L^{1/p^∞} / L` is infinite.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_34PerfectHull

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

private theorem example14_34_add_pow_prime_pow {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (x y : R) :
    ∀ n : ℕ, (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul,
      example14_34_add_pow_prime_pow x y n, add_pow_char]

private theorem example14_34_sub_pow_prime_pow {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (x y : R) :
    ∀ n : ℕ, (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul,
      example14_34_sub_pow_prime_pow x y n, sub_pow_char]

private theorem example14_34_pow_mem_of_le
    {L : IntermediateField K₀ Kbar} {x : Kbar} {n N : ℕ}
    (hx : x ^ (p ^ n) ∈ L) (h : n ≤ N) : x ^ (p ^ N) ∈ L := by
  have hN : p ^ N = p ^ n * p ^ (N - n) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hN, pow_mul]
  exact pow_mem hx (p ^ (N - n))

/-- The perfect hull `L^{1/p^∞}` of the Zorn-maximal field `L` inside `Kbar`
(Kuhlmann, §14.9, Example 14.34). -/
noncomputable def example14_34PerfectHull (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IntermediateField (example14_33Field k p)
      (AlgebraicClosure (example14_33Field k p)) where
  carrier := {x | ∃ n : ℕ, x ^ (p ^ n) ∈ example14_34MaximalField k p}
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, ?_⟩
    rw [mul_pow]
    exact mul_mem (example14_34_pow_mem_of_le hn (le_max_left n m))
      (example14_34_pow_mem_of_le hm (le_max_right n m))
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    have := charP_example14_33Field k p
    have : CharP (AlgebraicClosure (example14_33Field k p)) p :=
      charP_of_injective_algebraMap
        (algebraMap (example14_33Field k p) _).injective p
    refine ⟨max n m, ?_⟩
    rw [example14_34_add_pow_prime_pow]
    exact add_mem (example14_34_pow_mem_of_le hn (le_max_left n m))
      (example14_34_pow_mem_of_le hm (le_max_right n m))
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' _ := ⟨0, by simp⟩
  inv_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow]; exact inv_mem hn⟩

/-- `L ≤ L^{1/p^∞}` (Kuhlmann, §14.9, Example 14.34). -/
theorem example14_34MaximalField_le_perfectHull :
    example14_34MaximalField k p ≤ example14_34PerfectHull k p :=
  fun _ hx ↦ ⟨0, by simpa using hx⟩

/-- `L^{1/p^∞}` is perfect: every element has a `p`-th root
(Kuhlmann, §14.9, Example 14.34). -/
theorem isPerfect_example14_34PerfectHull :
    ∀ x : example14_34PerfectHull k p,
      ∃ y : example14_34PerfectHull k p, y ^ p = x := by
  intro x
  obtain ⟨n, hn⟩ := x.2
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x.1 hp.out.pos
  have hy_mem : y ∈ example14_34PerfectHull k p :=
    ⟨n + 1, by rwa [pow_succ', pow_mul, hy]⟩
  exact ⟨⟨y, hy_mem⟩, Subtype.ext (by simpa using hy)⟩

/-- `L^{1/p^∞}` is henselian, being algebraic over the henselization of `K₀`
(Kuhlmann, §14.9, Example 14.34). -/
theorem isHenselian_example14_34PerfectHull :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀)
      (example14_34PerfectHull k p)
    IsHenselian (example14_34PerfectHull k p) := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have := w.2
  let H := henselization w
  let P := example14_34PerfectHull k p
  let := henselizationValuativeRel w
  let := fixedIntermediateValuativeRel (K := K₀) P
  have : IsHenselian H := henselization_isHenselian w
  have hHP : H ≤ P :=
    example14_34MaximalField_admissible.1.trans
      (example14_34MaximalField_le_perfectHull (k := k) (p := p))
  let : Algebra H P :=
    RingHom.toAlgebra (IntermediateField.inclusion hHP).toRingHom
  have : ValuativeExtension H P := ⟨fun x y ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  have : Algebra.IsAlgebraic H P :=
    Algebra.IsAlgebraic.tower_top (K := K₀) (L := H) (A := P)
  exact IsHenselian.of_algebraic (K := H) (L := P)

private theorem example14_34_thetaRhs_mem_maximalField :
    example14_34ThetaRhs (k := k) (p := p) ∈ example14_34MaximalField k p := by
  change (example14_34Eta k p /
    algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p ∈
      example14_34MaximalField k p
  rw [example14_33Theta_rhs_eq example14_34Eta_pow]
  exact (example14_34MaximalField k p).algebraMap_mem _

private theorem example14_34_thetaRhs_mem_perfectHull :
    example14_34ThetaRhs (k := k) (p := p) ∈ example14_34PerfectHull k p :=
  example14_34MaximalField_le_perfectHull
    (example14_34_thetaRhs_mem_maximalField (k := k) (p := p))

/-- `ϑ ∉ L^{1/p^∞}` (Kuhlmann, §14.9, Example 14.34). -/
theorem not_mem_example14_34PerfectHull_theta :
    example14_34Theta (k := k) (p := p) ∉ example14_34PerfectHull k p := by
  have := charP_example14_33Field k p
  have : CharP Kbar p :=
    charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  rintro ⟨n, hn⟩
  have hrhs := example14_34_thetaRhs_mem_maximalField (k := k) (p := p)
  have hmem : ∀ m : ℕ,
      example14_34Theta (k := k) (p := p) ^ (p ^ m) ∈
        example14_34MaximalField k p →
      example14_34Theta (k := k) (p := p) ∈ example14_34MaximalField k p := by
    intro m
    induction m with
    | zero =>
      intro h
      simpa using h
    | succ m ih =>
      intro h
      apply ih
      have hsub :
          example14_34Theta (k := k) (p := p) ^ (p ^ m) =
            example14_34Theta (k := k) (p := p) ^ (p ^ (m + 1)) -
              example14_34ThetaRhs (k := k) (p := p) ^ (p ^ m) := by
        rw [← example14_34Theta_artinSchreier (k := k) (p := p),
          example14_34_sub_pow_prime_pow, ← pow_mul, ← pow_succ']
        ring
      rw [hsub]
      exact sub_mem h (pow_mem hrhs (p ^ m))
  exact not_mem_example14_34MaximalField_theta (hmem n hn)

/-- `[L^{1/p^∞}(ϑ) : L^{1/p^∞}] = p` (Kuhlmann, §14.9, Example 14.34). -/
theorem finrank_example14_34PerfectHull_theta :
    Module.finrank (example14_34PerfectHull k p)
      (example14_34PerfectHull k p)⟮example14_34Theta (k := k) (p := p)⟯ = p := by
  let P := example14_34PerfectHull k p
  have := charP_example14_33Field k p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap K₀ P).injective p
  let a : P := ⟨example14_34ThetaRhs (k := k) (p := p),
    example14_34_thetaRhs_mem_perfectHull (k := k) (p := p)⟩
  have hϑ : example14_34Theta (k := k) (p := p) ^ p - example14_34Theta (k := k) (p := p) =
      algebraMap P Kbar a :=
    example14_34Theta_artinSchreier (k := k) (p := p)
  have hmem : example14_34Theta (k := k) (p := p) ∉ (⊥ : IntermediateField P Kbar) := by
    intro h
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp h
    exact not_mem_example14_34PerfectHull_theta (by rw [← hb]; exact b.2)
  exact (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1

/-- The valuation on `L^{1/p^∞}` extends uniquely to `L^{1/p^∞}(ϑ)`
(Kuhlmann, §14.9, Example 14.34). -/
theorem subsingleton_extensions_example14_34PerfectHull_theta :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_34PerfectHull k p)
    Subsingleton (extensions (example14_34PerfectHull k p)
      (example14_34PerfectHull k p)⟮example14_34Theta (k := k) (p := p)⟯) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  let := fixedIntermediateValuativeRel (K := K₀) (example14_34PerfectHull k p)
  have : IsHenselian (example14_34PerfectHull k p) :=
    isHenselian_example14_34PerfectHull (k := k) (p := p)
  have : FiniteDimensional (example14_34PerfectHull k p)
      (example14_34PerfectHull k p)⟮example14_34Theta (k := k) (p := p)⟯ :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := example14_34PerfectHull k p)
        (example14_34Theta (k := k) (p := p))).isIntegral
  exact IsHenselian.subsingleton_extensions

/-- When `k` is algebraically closed, `L^{1/p^∞}(ϑ) / L^{1/p^∞}` is immediate
(Kuhlmann, §14.9, Example 14.34). -/
theorem isImmediateAdjoinFixed_example14_34PerfectHull_theta [IsAlgClosed k] :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    IsImmediateAdjoinFixed (K := K₀) (example14_34PerfectHull k p)
      (example14_34Theta (k := k) (p := p)) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have : ValuativeExtension K₀ Kbar := (example14_34Extension k p).2
  have := charP_example14_33Field k p
  let P := example14_34PerfectHull k p
  let := fixedIntermediateValuativeRel (K := K₀) P
  have : ValuativeExtension P Kbar := ValuativeExtension.of_comap P Kbar
  let N : IntermediateField P Kbar := P⟮example14_34Theta (k := k) (p := p)⟯
  let := ValuativeRel.comap (algebraMap N Kbar)
  have : ValuativeExtension P N :=
    valuativeExtension_of_intermediateField (K := P) (L := Kbar) N
  have : FiniteDimensional P N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic
        (R := P) (example14_34Theta (k := k) (p := p))).isIntegral
  have : IsHenselian P := isHenselian_example14_34PerfectHull (k := k) (p := p)
  have : IsAlgClosed 𝓀[P] :=
    isAlgClosed_residueField_intermediate_example14_34 (k := k) (p := p) P
  have : CharP P p := charP_of_injective_algebraMap (algebraMap K₀ P).injective p
  change IsImmediate P N
  exact example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := P) (E := N) (p := p)
    (finrank_example14_34PerfectHull_theta (k := k) (p := p))
    (exists_valueGroup_pth_root_example14_34 (k := k) (p := p) P)

/-- When `k` is algebraically closed, `defect L^{1/p^∞}⟮ϑP⟯ v = p`
(Kuhlmann, §14.9, Example 14.34). -/
theorem defect_example14_34PerfectHull_theta [IsAlgClosed k]
    (v : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_34PerfectHull k p)
      extensions (example14_34PerfectHull k p)
        (IntermediateField.adjoin (example14_34PerfectHull k p)
          {(intermediateAlgClosureEquiv (K := K₀) (example14_34PerfectHull k p)).symm
            (example14_34Theta (k := k) (p := p))})) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_34PerfectHull k p)
    defect (IntermediateField.adjoin (example14_34PerfectHull k p)
      {(intermediateAlgClosureEquiv (K := K₀) (example14_34PerfectHull k p)).symm
        (example14_34Theta (k := k) (p := p))}) v = (p : ℚ) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := charP_example14_33Field k p
  let P := example14_34PerfectHull k p
  let := fixedIntermediateValuativeRel (K := K₀) P
  let ϑP : AlgebraicClosure P :=
    (intermediateAlgClosureEquiv (K := K₀) P).symm (example14_34Theta (k := k) (p := p))
  let N : IntermediateField P (AlgebraicClosure P) := P⟮ϑP⟯
  let := v.1
  have : ValuativeExtension P N := v.2
  have : IsHenselian P := isHenselian_example14_34PerfectHull (k := k) (p := p)
  have : IsAlgClosed 𝓀[P] :=
    isAlgClosed_residueField_intermediate_example14_34 (k := k) (p := p) P
  have : CharP P p := charP_of_injective_algebraMap (algebraMap K₀ P).injective p
  have : FiniteDimensional P N :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := P) ϑP).isIntegral
  let a : P := ⟨example14_34ThetaRhs (k := k) (p := p),
    example14_34_thetaRhs_mem_perfectHull (k := k) (p := p)⟩
  have hϑ : example14_34Theta (k := k) (p := p) ^ p - example14_34Theta (k := k) (p := p) =
      algebraMap P Kbar a :=
    example14_34Theta_artinSchreier (k := k) (p := p)
  have hϑP : ϑP ^ p - ϑP = algebraMap P (AlgebraicClosure P) a :=
    artinSchreier_symm_algClosureEquiv (K := K₀) P hϑ
  have hmemP : ϑP ∉ (⊥ : IntermediateField P (AlgebraicClosure P)) := fun h ↦
    not_mem_example14_34PerfectHull_theta (by
      have := (mem_bot_algClosureEquiv_iff (K := K₀) P).mp h
      rwa [(intermediateAlgClosureEquiv (K := K₀) P).apply_symm_apply] at this)
  have hdeg : Module.finrank P N = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier hϑP hmemP).1
  have himm : IsImmediate P N :=
    example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := P) (E := N) (p := p)
      hdeg (exists_valueGroup_pth_root_example14_34 (k := k) (p := p) P)
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  rw [defect_eq_finrank_div_of_isHenselian N v, hdeg]
  change (p : ℚ) / ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

/-- Since `L^{1/p^∞}` is perfect, `ϑ` generates an independent Artin–Schreier
defect extension of `L^{1/p^∞}` (Kuhlmann, §14.9, Example 14.34). -/
theorem isIndependent_example14_34PerfectHull_theta :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    IsIndependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_34PerfectHull k p) (example14_34Theta (k := k) (p := p)) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := charP_example14_33Field k p
  have : CharP Kbar p :=
    charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  rintro ⟨η', hη'_not, hη'_pow, -, -⟩
  obtain ⟨y, hy⟩ :=
    isPerfect_example14_34PerfectHull (k := k) (p := p) ⟨η' ^ p, hη'_pow⟩
  have hyp : y.1 ^ p = η' ^ p := by
    simpa using congrArg Subtype.val hy
  have heq : η' = y.1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p) (by
    rw [sub_pow_char, hyp, sub_self]))
  exact hη'_not (heq ▸ y.2)

/-- When `k` is algebraically closed, `L^{1/p^∞}` admits an independent
Artin–Schreier defect extension (Kuhlmann, §14.9, Example 14.34). -/
theorem not_hasNoIndependent_example14_34PerfectHull [IsAlgClosed k] :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    ¬ HasNoIndependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_34PerfectHull k p) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  intro hno
  let a : example14_34PerfectHull k p :=
    ⟨example14_34ThetaRhs (k := k) (p := p),
      example14_34_thetaRhs_mem_perfectHull (k := k) (p := p)⟩
  exact hno a (example14_34Theta (k := k) (p := p))
    (example14_34Theta_artinSchreier (k := k) (p := p))
    (not_mem_example14_34PerfectHull_theta (k := k) (p := p))
    (isImmediateAdjoinFixed_example14_34PerfectHull_theta (k := k) (p := p))
    (isIndependent_example14_34PerfectHull_theta (k := k) (p := p))

private noncomputable def example14_34_invXRootSeq
    (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ℕ → AlgebraicClosure (example14_33Field k p)
  | 0 => algebraMap (example14_33Field k p)
      (AlgebraicClosure (example14_33Field k p))
      (algebraMap (RatFunc k) (example14_33Field k p) RatFunc.X⁻¹)
  | n + 1 => Classical.choose <|
      IsAlgClosed.exists_pow_nat_eq (example14_34_invXRootSeq k p n) hp.out.pos

private theorem example14_34_invXRootSeq_succ_pow (n : ℕ) :
    example14_34_invXRootSeq k p (n + 1) ^ p = example14_34_invXRootSeq k p n :=
  Classical.choose_spec <|
    IsAlgClosed.exists_pow_nat_eq (example14_34_invXRootSeq k p n) hp.out.pos

private theorem example14_34_invXRootSeq_pow (n : ℕ) :
    example14_34_invXRootSeq k p n ^ (p ^ n) =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
  induction n with
  | zero => simp [example14_34_invXRootSeq]
  | succ n ih =>
    rw [pow_succ', pow_mul, example14_34_invXRootSeq_succ_pow, ih]

private theorem example14_34_invXRootSeq_mem_perfectHull (n : ℕ) :
    example14_34_invXRootSeq k p n ∈ example14_34PerfectHull k p :=
  ⟨n, by
    rw [example14_34_invXRootSeq_pow]
    exact (example14_34MaximalField k p).algebraMap_mem _⟩

/-- The extension `L^{1/p^∞} / L` is infinite, showing that Lemma 14.28
(printed as Lemma 15.29) fails without finiteness
(Kuhlmann, §14.9, Example 14.34). -/
theorem not_finiteDimensional_example14_34PerfectHull :
    letI : Algebra (example14_34MaximalField k p) (example14_34PerfectHull k p) :=
      RingHom.toAlgebra
        (IntermediateField.inclusion
          (example14_34MaximalField_le_perfectHull (k := k) (p := p))).toRingHom
    ¬ FiniteDimensional (example14_34MaximalField k p)
      (example14_34PerfectHull k p) := by
  let L := example14_34MaximalField k p
  let P := example14_34PerfectHull k p
  let : Algebra L P :=
    RingHom.toAlgebra
      (IntermediateField.inclusion
        (example14_34MaximalField_le_perfectHull (k := k) (p := p))).toRingHom
  have := charP_example14_33Field k p
  have : CharP Kbar p :=
    charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  intro hfin
  let ηP : ℕ → P := fun n ↦
    ⟨example14_34_invXRootSeq k p n,
      example14_34_invXRootSeq_mem_perfectHull n⟩
  let F : ℕ → IntermediateField L P := fun n ↦ L⟮ηP n⟯
  let V : ℕ → Submodule L P := fun n ↦ (F n).toSubalgebra.toSubmodule
  have hF_le : ∀ n : ℕ, F n ≤ F (n + 1) := fun n ↦ by
    refine adjoin_simple_le_iff.mpr ?_
    have heq : ηP n = ηP (n + 1) ^ p :=
      Subtype.ext (by simpa [ηP] using (example14_34_invXRootSeq_succ_pow n).symm)
    rw [heq]
    exact pow_mem (mem_adjoin_simple_self L (ηP (n + 1))) p
  have hnot_mem : ∀ n : ℕ, ηP (n + 1) ∉ F n := fun n hmem ↦ by
    let S : IntermediateField L P :=
      { carrier := {z : P | z.1 ^ (p ^ n) ∈ L}
        mul_mem' := fun {x y} hx hy ↦ by
          change (x.1 * y.1) ^ (p ^ n) ∈ L
          rw [mul_pow]
          exact mul_mem hx hy
        one_mem' := by
          change (1 : Kbar) ^ (p ^ n) ∈ L
          rw [one_pow]
          exact one_mem L
        add_mem' := fun {x y} hx hy ↦ by
          change (x.1 + y.1) ^ (p ^ n) ∈ L
          rw [example14_34_add_pow_prime_pow]
          exact add_mem hx hy
        zero_mem' := by
          change (0 : Kbar) ^ (p ^ n) ∈ L
          rw [zero_pow (pow_ne_zero n hp.out.ne_zero)]
          exact zero_mem L
        inv_mem' := fun {x} hx ↦ by
          change x.1⁻¹ ^ (p ^ n) ∈ L
          rw [inv_pow]
          exact inv_mem hx
        algebraMap_mem' := fun c ↦ by
          change c.1 ^ (p ^ n) ∈ L
          exact pow_mem c.2 (p ^ n) }
    have hFS : F n ≤ S := adjoin_simple_le_iff.mpr (by
      change example14_34_invXRootSeq k p n ^ (p ^ n) ∈ L
      rw [example14_34_invXRootSeq_pow]
      exact L.algebraMap_mem _)
    have hc : example14_34_invXRootSeq k p (n + 1) ^ (p ^ n) ∈ L := hFS hmem
    have hcp : (example14_34_invXRootSeq k p (n + 1) ^ (p ^ n)) ^ p =
        example14_34Eta k p ^ p := by
      rw [← pow_mul, ← pow_succ, example14_34_invXRootSeq_pow,
        example14_34Eta_pow]
    have hηeq : example14_34Eta k p =
        example14_34_invXRootSeq k p (n + 1) ^ (p ^ n) :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p) (by
        rw [sub_pow_char, hcp, sub_self]))
    exact not_mem_example14_34MaximalField_eta (hηeq ▸ hc)
  have hV_lt : ∀ n : ℕ, V n < V (n + 1) := fun n ↦
    lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ hF_le n hx,
      fun hge ↦ hnot_mem n (hge (mem_adjoin_simple_self L (ηP (n + 1))))⟩
  have hge : ∀ n : ℕ, n ≤ Module.finrank L (V n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (Submodule.finrank_lt_finrank_of_lt (hV_lt n)))
  exact not_lt_of_ge (Submodule.finrank_le (V (Module.finrank L P + 1)))
    (Nat.lt_of_succ_le (hge (Module.finrank L P + 1)))

end Example14_34PerfectHull

end ValuativeRel
