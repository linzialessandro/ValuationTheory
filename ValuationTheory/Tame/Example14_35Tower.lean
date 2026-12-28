/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35Base

/-!
# Example 14.35: iterated Artin–Schreier tower `K = k(t)^r(a_i | i ∈ ℕ)` (Kuhlmann, §14.9)

Constructs the tower `K_0 = k(t)^r`, `K_{n+1} = K_n(a_n)` and its union `K = example14_35Field k p`
for **Kuhlmann, *Valuation Theory*, §14.9, Example 14.35** (p. 379). Establishes henselianity,
separability over `k(t)`, the inductive value-group relation `v(K_n)^{p^n} ⊆ v(k(t)^r)`, and
non-membership `v(a_n) ∉ v(K_n)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_35Tower

/-- The `n`-th level `K_n = k(t)^r(a_0, ..., a_{n-1})` of the Example 14.35 tower
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35Level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    ℕ → IntermediateField (Henselization (RatFunc k))
      (AlgebraicClosure (Henselization (RatFunc k)))
  | 0 => example14_35RamField k
  | n + 1 =>
    letI := ratFuncValuativeRel k
    example14_35Level k p n ⊔ (Henselization (RatFunc k))⟮example14_35Seq k p n⟯

/-- The tower `example14_35Level` is monotone (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Level_mono (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Monotone (example14_35Level k p) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- `k(t)^r ≤ K_n` for all `n` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35RamField_le_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) : example14_35RamField k ≤ example14_35Level k p n :=
  example14_35Level_mono k p (Nat.zero_le n)

/-- `a_i ∈ K_{i+1}` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem example14_35Seq_mem_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : ℕ) : example14_35Seq k p i ∈ example14_35Level k p (i + 1) :=
  letI := ratFuncValuativeRel k
  (le_sup_right : (Henselization (RatFunc k))⟮example14_35Seq k p i⟯ ≤
    example14_35Level k p (i + 1)) (mem_adjoin_simple_self _ _)

/-- The union intermediate field `K = ⋃_n K_n` inside `AlgebraicClosure (Henselization k(t))`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35FieldSub (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    IntermediateField (Henselization (RatFunc k))
      (AlgebraicClosure (Henselization (RatFunc k))) :=
  ⨆ n : ℕ, example14_35Level k p n

/-- The tower field `K = k(t)^r(a_i | i ∈ ℕ)` as a standalone `Type u`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Type u :=
  ↥(example14_35FieldSub k p)

noncomputable instance instFieldExample14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : Field (example14_35Field k p) :=
  IntermediateField.toField _

noncomputable instance instAlgebraHenselizationExample14_35Field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    Algebra (example14_35Henselization k) (example14_35Field k p) :=
  letI := ratFuncValuativeRel k
  (example14_35FieldSub k p).algebra' (R' := Henselization (RatFunc k))

noncomputable instance instAlgebraRatFuncExample14_35Field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    Algebra (RatFunc k) (example14_35Field k p) :=
  letI := ratFuncValuativeRel k
  (example14_35FieldSub k p).algebra' (R' := RatFunc k)

instance instIsScalarTowerRatFuncHenselizationExample14_35Field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IsScalarTower (RatFunc k) (example14_35Henselization k) (example14_35Field k p) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl

/-- `example14_35Field k p` has characteristic `p` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem charP_example14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    CharP (example14_35Field k p) p :=
  have := charP_ratFunc k p
  charP_of_injective_algebraMap (algebraMap (RatFunc k) (example14_35Field k p)).injective p

/-- The `t`-adic valuative relation on `example14_35Field k p`, restricted from
`AlgebraicClosure (Henselization (RatFunc k))` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
@[instance_reducible]
noncomputable def example14_35FieldValuativeRel (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : ValuativeRel (example14_35Field k p) :=
  letI := ratFuncValuativeRel k
  letI := absoluteValuativeRel (Henselization (RatFunc k))
  ValuativeRel.comap (algebraMap (example14_35FieldSub k p)
    (AlgebraicClosure (Henselization (RatFunc k))))

/-- `example14_35Field k p` is a valuative extension of `Henselization (RatFunc k)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuativeExtension_henselization_example14_35Field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    letI := example14_35FieldValuativeRel k p
    ValuativeExtension (Henselization (RatFunc k)) (example14_35Field k p) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  let := absoluteValuativeRel H; have hH := absoluteValuativeExtension H
  let := example14_35FieldValuativeRel k p
  exact ⟨fun a b ↦ by
    have h1 := @comap_vle_iff (example14_35Field k p) (AlgebraicClosure H) _ _ _
      (algebraMap (example14_35FieldSub k p) (AlgebraicClosure H))
      (algebraMap H (example14_35Field k p) a) (algebraMap H (example14_35Field k p) b)
    have h2 : algebraMap H (AlgebraicClosure H) a ≤ᵥ algebraMap H (AlgebraicClosure H) b ↔
        a ≤ᵥ b := hH.vle_iff_vle a b
    exact h1.trans h2⟩

/-- `example14_35Field k p` is a valuative extension of `k(t)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuativeExtension_ratFunc_example14_35Field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k
    letI := example14_35FieldValuativeRel k p
    ValuativeExtension (RatFunc k) (example14_35Field k p) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  let := example14_35FieldValuativeRel k p
  have hHK := valuativeExtension_henselization_example14_35Field k p
  exact ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) H (example14_35Field k p),
      IsScalarTower.algebraMap_apply (RatFunc k) H (example14_35Field k p),
      hHK.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩

/-- `example14_35Field k p` is henselian, being algebraic over `Henselization (RatFunc k)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isHenselian_example14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    IsHenselian (example14_35Field k p) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  let := example14_35FieldValuativeRel k p
  have := valuativeExtension_henselization_example14_35Field k p
  have : Algebra.IsAlgebraic H (example14_35Field k p) := by
    let g : example14_35Field k p →ₐ[H] AlgebraicClosure H :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    refine ⟨fun x ↦ let ⟨q, hq0, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := H) x.1
      ⟨q, hq0, Subtype.ext ?_⟩⟩
    change g (aeval x q) = 0; rw [← Polynomial.aeval_algHom_apply g x q]; exact hqx
  exact IsHenselian.of_algebraic (K := H) (L := example14_35Field k p)

/-- Every element of `example14_35Field k p` lies in some level `K_n`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem exists_mem_example14_35Level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : example14_35Field k p) : ∃ n : ℕ, x.1 ∈ example14_35Level k p n := by
  let := ratFuncValuativeRel k; have hmono := example14_35Level_mono k p
  let S : IntermediateField (Henselization (RatFunc k))
      (AlgebraicClosure (Henselization (RatFunc k))) :=
    { carrier := { z | ∃ n : ℕ, z ∈ example14_35Level k p n }
      one_mem' := ⟨0, one_mem _⟩, zero_mem' := ⟨0, zero_mem _⟩,
      inv_mem' := fun _ ⟨n, hn⟩ ↦ ⟨n, inv_mem hn⟩
      algebraMap_mem' := fun c ↦ ⟨0, (example14_35Level k p 0).algebraMap_mem c⟩
      mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦
        ⟨max n m, mul_mem (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩
      add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦
        ⟨max n m, add_mem (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩ }
  exact (iSup_le fun n _ hz ↦ ⟨n, hz⟩ : example14_35FieldSub k p ≤ S) x.2

private noncomputable def example14_35_rhs (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : (n : ℕ) → example14_35Level k p n
  | 0 =>
    let := ratFuncValuativeRel k; let := (example14_35Level k p 0).algebra' (R' := RatFunc k)
    algebraMap (RatFunc k) (example14_35Level k p 0) RatFunc.X⁻¹
  | i + 1 => -⟨example14_35Seq k p i, example14_35Seq_mem_level k p i⟩

private theorem example14_35_seq_eq_rhs (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) : letI := ratFuncValuativeRel k
    example14_35Seq k p n ^ p - example14_35Seq k p n =
      algebraMap (example14_35Level k p n) (AlgebraicClosure (Henselization (RatFunc k)))
        (example14_35_rhs k p n) := by
  let := ratFuncValuativeRel k
  cases n with
  | zero => rw [example14_35_rhs]; exact example14_35Seq_zero k p
  | succ i => simpa [example14_35_rhs] using example14_35Seq_succ k p i

private theorem example14_35_level_succ_eq_restrictScalars (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (n : ℕ) : letI := ratFuncValuativeRel k
    ((example14_35Level k p n)⟮example14_35Seq k p n⟯).restrictScalars
        (Henselization (RatFunc k)) = example14_35Level k p (n + 1) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  let L := example14_35Level k p n; let a := example14_35Seq k p n
  refine le_antisymm ?_ (sup_le (fun x hx ↦ (L⟮a⟯).algebraMap_mem ⟨x, hx⟩)
    (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L a)))
  let S : IntermediateField L (AlgebraicClosure H) :=
    { (example14_35Level k p (n + 1)).toSubfield with
      algebraMap_mem' := fun x ↦ (le_sup_left : L ≤ example14_35Level k p (n + 1)) x.2 }
  exact fun _ hx ↦ (adjoin_simple_le_iff.mpr (example14_35Seq_mem_level k p n : a ∈ S) :
    L⟮a⟯ ≤ S) hx

private theorem example14_35_isSeparable_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    letI := ratFuncValuativeRel k; letI := (example14_35Level k p n).algebra' (R' := RatFunc k)
    Algebra.IsSeparable (RatFunc k) (example14_35Level k p n) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  induction n with
  | zero => exact isSeparable_example14_35RamField k
  | succ n ih =>
    let L := example14_35Level k p n; let := L.algebra' (R' := RatFunc k)
    have : Algebra.IsSeparable (RatFunc k) L := ih; let M := L⟮example14_35Seq k p n⟯
    have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
    have : IsGalois L M := isGalois_adjoin_artinSchreier (example14_35_seq_eq_rhs k p n)
    let : Algebra (RatFunc k) M := ((algebraMap L M).comp (algebraMap (RatFunc k) L)).toAlgebra
    have : IsScalarTower (RatFunc k) L M := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsSeparable (RatFunc k) M := Algebra.IsSeparable.trans (RatFunc k) L M
    let := (example14_35Level k p (n + 1)).algebra' (R' := RatFunc k)
    let f : M →ₐ[RatFunc k] AlgebraicClosure H :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    let g : example14_35Level k p (n + 1) →ₐ[RatFunc k] AlgebraicClosure H :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    refine ⟨fun x ↦ ?_⟩
    let y : M := ⟨x.1, by
      change x.1 ∈ M.restrictScalars H; rw [example14_35_level_succ_eq_restrictScalars]; exact x.2⟩
    refine (Algebra.IsSeparable.isSeparable (RatFunc k) y).of_dvd (minpoly.dvd (RatFunc k) x
      (Subtype.ext ?_))
    change g (aeval x (minpoly (RatFunc k) y)) = 0; rw [← Polynomial.aeval_algHom_apply g x]
    change aeval (f y) (minpoly (RatFunc k) y) = 0
    rw [Polynomial.aeval_algHom_apply f y, minpoly.aeval, map_zero]

/-- `example14_35Field k p` is separable algebraic over `k(t)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isSeparable_example14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Algebra.IsSeparable (RatFunc k) (example14_35Field k p) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k)
  let g : example14_35Field k p →ₐ[RatFunc k] AlgebraicClosure H :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_example14_35Level k p x
  let := (example14_35Level k p n).algebra' (R' := RatFunc k)
  have := example14_35_isSeparable_level k p n
  let f : example14_35Level k p n →ₐ[RatFunc k] AlgebraicClosure H :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let y : example14_35Level k p n := ⟨x.1, hn⟩
  refine (Algebra.IsSeparable.isSeparable (RatFunc k) y).of_dvd (minpoly.dvd (RatFunc k) x
    (Subtype.ext ?_))
  change g (aeval x (minpoly (RatFunc k) y)) = 0; rw [← Polynomial.aeval_algHom_apply g x]
  change aeval (f y) (minpoly (RatFunc k) y) = 0
  rw [Polynomial.aeval_algHom_apply f y, minpoly.aeval, map_zero]

/-- The generator `a_i` viewed as an element of `example14_35Field k p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35SeqInField (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (i : ℕ) : example14_35Field k p :=
  ⟨example14_35Seq k p i,
    le_iSup (example14_35Level k p) (i + 1) (example14_35Seq_mem_level k p i)⟩

private theorem example14_35_val_iff (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (a b : example14_35Field k p) (n : ℕ) :
    letI := ratFuncValuativeRel k; letI := absoluteValuativeRel (Henselization (RatFunc k))
    letI := example14_35FieldValuativeRel k p
    (valuation (example14_35Field k p) a ^ n = valuation (example14_35Field k p) b ↔
      valuation (AlgebraicClosure (Henselization (RatFunc k))) a.1 ^ n =
        valuation (AlgebraicClosure (Henselization (RatFunc k))) b.1) ∧
    (1 < valuation (example14_35Field k p) a ↔
      1 < valuation (AlgebraicClosure (Henselization (RatFunc k))) a.1) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k); let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H; let K := example14_35Field k p
  let := example14_35FieldValuativeRel k p
  let : Algebra K Kbar := RingHom.toAlgebra (algebraMap (example14_35FieldSub k p) Kbar)
  have : ValuativeExtension K Kbar := ⟨fun u v ↦
    (@comap_vle_iff K Kbar _ _ _ (algebraMap (example14_35FieldSub k p) Kbar) u v).symm⟩
  exact ⟨by rw [← (mapValueGroupWithZero_strictMono (A := K) (B := Kbar)).injective.eq_iff,
      map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]; rfl,
    by rw [← (mapValueGroupWithZero_strictMono (A := K) (B := Kbar)).lt_iff_lt,
      map_one, mapValueGroupWithZero_valuation]; rfl⟩

private theorem example14_35_one_lt_inv_X (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    letI := ratFuncValuativeRel k; letI := absoluteValuativeRel (Henselization (RatFunc k))
    1 < valuation (AlgebraicClosure (Henselization (RatFunc k)))
      (algebraMap (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k); let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H; have hH := absoluteValuativeExtension H
  have : ValuativeExtension (RatFunc k) Kbar := ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) H Kbar,
      IsScalarTower.algebraMap_apply (RatFunc k) H Kbar,
      hH.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩
  rw [← mapValueGroupWithZero_valuation (A := RatFunc k) (B := Kbar),
    ← map_one (mapValueGroupWithZero (RatFunc k) Kbar)]
  exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1

private theorem example14_35_not_pow_p_in_ramField (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (y : example14_35RamField k) :
    letI := ratFuncValuativeRel k; letI := absoluteValuativeRel (Henselization (RatFunc k))
    valuation (AlgebraicClosure (Henselization (RatFunc k))) y.1 ^ p ≠
      valuation (AlgebraicClosure (Henselization (RatFunc k)))
        (algebraMap (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k); let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H; let R := example14_35RamField k
  let : Algebra (RatFunc k) R := R.algebra' (R' := RatFunc k)
  let := example14_35RamFieldValuativeRel k
  have : ValuativeExtension R Kbar := ValuativeExtension.of_comap R Kbar
  intro hpow; refine (example14_35RamField_inv_X_val_props k p).2 y
    ((mapValueGroupWithZero_strictMono (A := R) (B := Kbar)).injective ?_)
  rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]; exact hpow

private theorem example14_35_valuation_seq_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (i : ℕ) :
    letI := ratFuncValuativeRel k; letI := absoluteValuativeRel (Henselization (RatFunc k))
    1 < valuation (AlgebraicClosure (Henselization (RatFunc k))) (example14_35Seq k p i) ∧
      valuation (AlgebraicClosure (Henselization (RatFunc k))) (example14_35Seq k p i) ^
          (p ^ (i + 1)) =
        valuation (AlgebraicClosure (Henselization (RatFunc k)))
          (algebraMap (RatFunc k) (AlgebraicClosure (Henselization (RatFunc k))) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let := absoluteValuativeRel (Henselization (RatFunc k))
  induction i with
  | zero =>
    simpa [example14_35Seq_zero k p] using one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_35Seq k p 0) (p := p)
      (by rw [example14_35Seq_zero k p]; exact example14_35_one_lt_inv_X k p)
  | succ i ih =>
    have h := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_35Seq k p (i + 1)) (p := p)
      (by rw [example14_35Seq_succ k p i, Valuation.map_neg]; exact ih.1)
    rw [example14_35Seq_succ k p i, Valuation.map_neg] at h
    exact ⟨h.1, by rw [pow_succ', pow_mul, h.2, ih.2]⟩

/-- `1 < v(a_i)` and `v(a_i) ^ (p ^ (i + 1)) = v(1 / t)` in `example14_35Field k p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuation_example14_35SeqInField_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (i : ℕ) :
    letI := example14_35FieldValuativeRel k p
    1 < valuation (example14_35Field k p) (example14_35SeqInField k p i) ∧
      valuation (example14_35Field k p) (example14_35SeqInField k p i) ^ (p ^ (i + 1)) =
        valuation (example14_35Field k p)
          (algebraMap (RatFunc k) (example14_35Field k p) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let := absoluteValuativeRel (Henselization (RatFunc k))
  let := example14_35FieldValuativeRel k p; have h := example14_35_valuation_seq_pow k p i
  exact ⟨(example14_35_val_iff k p _ 0 1).2.mpr h.1, (example14_35_val_iff k p _ _ _).1.mpr h.2⟩

private theorem example14_35_valuation_pow_mem_ramField (k : Type u) [Field k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] (n : ℕ)
    {x : letI := ratFuncValuativeRel k; AlgebraicClosure (Henselization (RatFunc k))}
    (hx : x ∈ example14_35Level k p n) :
    letI := ratFuncValuativeRel k; letI := absoluteValuativeRel (Henselization (RatFunc k))
    ∃ y : example14_35RamField k,
      valuation (AlgebraicClosure (Henselization (RatFunc k))) x ^ (p ^ n) =
        valuation (AlgebraicClosure (Henselization (RatFunc k))) y.1 := by
  let := ratFuncValuativeRel k; let H := Henselization (RatFunc k); let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H
  induction n generalizing x with
  | zero => exact ⟨⟨x, hx⟩, by simp⟩
  | succ n ih =>
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0, zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
    let L := example14_35Level k p n; let := L.algebra' (R' := RatFunc k)
    let M := L⟮example14_35Seq k p n⟯; have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
    let := ValuativeRel.comap (algebraMap L Kbar); let wM := ValuativeRel.comap (algebraMap M Kbar)
    have : ValuativeExtension L Kbar :=
      ⟨fun a b ↦ (@comap_vle_iff L Kbar _ _ _ (algebraMap L Kbar) a b).symm⟩
    have hLM : letI := wM; ValuativeExtension L M := ⟨fun a b ↦ by
      rw [@comap_vle_iff M Kbar _ _ _ (algebraMap M Kbar),
        @comap_vle_iff L Kbar _ _ _ (algebraMap L Kbar)]; rfl⟩
    have hrhs_pow : valuation Kbar (algebraMap L Kbar (example14_35_rhs k p n)) ^ (p ^ n) =
        valuation Kbar (algebraMap (RatFunc k) Kbar RatFunc.X⁻¹) := by
      cases n with
      | zero => exact pow_one _
      | succ i =>
        change valuation Kbar (-(example14_35Seq k p i)) ^ (p ^ (i + 1)) = _
        rw [Valuation.map_neg]; exact (example14_35_valuation_seq_pow k p i).2
    have h1 : 1 < valuation L (example14_35_rhs k p n) := by
      refine (mapValueGroupWithZero_strictMono (A := L) (B := Kbar)).lt_iff_lt.mp ?_
      rw [map_one, mapValueGroupWithZero_valuation]
      cases n with
      | zero => exact example14_35_one_lt_inv_X k p
      | succ i =>
        change 1 < valuation Kbar (-(example14_35Seq k p i))
        rw [Valuation.map_neg]; exact (example14_35_valuation_seq_pow k p i).1
    have hnp : ∀ z : L, valuation L z ^ p ≠ valuation L (example14_35_rhs k p n) := fun z hz ↦ by
      have hzK := congrArg (mapValueGroupWithZero L Kbar) hz
      rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hzK
      obtain ⟨y, hy⟩ := ih z.2
      exact example14_35_not_pow_p_in_ramField k p y (by
        rw [← hy, ← pow_mul, mul_comm, pow_mul]; exact (congrArg (· ^ (p ^ n)) hzK).trans hrhs_pow)
    have hstep := artinSchreier_step_props (example14_35_seq_eq_rhs k p n) h1 hnp ⟨wM, hLM⟩
    let := wM; have : ValuativeExtension L M := hLM
    have : ValuativeExtension M Kbar :=
      ⟨fun a b ↦ (@comap_vle_iff M Kbar _ _ _ (algebraMap M Kbar) a b).symm⟩
    let xM : M := ⟨x, by
      change x ∈ M.restrictScalars H; rw [example14_35_level_succ_eq_restrictScalars]; exact hx⟩
    obtain ⟨δ, hδ⟩ := hstep.2.2.2.2.1
      (Units.mk0 (valuation M xM) ((valuation M).ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hx0)))
    obtain ⟨z, hz⟩ := valuation_surjective (K := L) δ.1
    have hxz : valuation Kbar x ^ p = valuation Kbar z.1 := by
      have hK := congrArg (mapValueGroupWithZero M Kbar) (show mapValueGroupWithZero L M
        (valuation L z) = valuation M xM ^ p by rw [hz]; exact congrArg Units.val hδ)
      rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation] at hK; exact hK.symm
    obtain ⟨y, hy⟩ := ih z.2; exact ⟨y, by rw [pow_succ', pow_mul, hxz, hy]⟩

/-- For every `x ∈ K_n`, `v(x) ^ (p ^ n)` lies in `v(k(t)^r)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuation_pow_mem_ramField_of_mem_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) {x : example14_35Field k p} (hx : x.1 ∈ example14_35Level k p n) :
    letI := example14_35FieldValuativeRel k p
    ∃ y : example14_35RamField k,
      valuation (example14_35Field k p) x ^ (p ^ n) =
        valuation (example14_35Field k p)
          ⟨y.1, le_iSup (example14_35Level k p) 0 y.2⟩ := by
  let := ratFuncValuativeRel k; let := absoluteValuativeRel (Henselization (RatFunc k))
  let := example14_35FieldValuativeRel k p
  obtain ⟨y, hy⟩ := example14_35_valuation_pow_mem_ramField k p n hx
  exact ⟨y, (example14_35_val_iff k p _ _ _).1.mpr hy⟩

/-- `v(a_n) ∉ v(K_n)`: no element of `K_n` has the same valuation as `a_n`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valuation_seq_not_mem_level_example14_35 (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) {x : example14_35Field k p} (hx : x.1 ∈ example14_35Level k p n) :
    letI := example14_35FieldValuativeRel k p
    valuation (example14_35Field k p) x ≠
      valuation (example14_35Field k p) (example14_35SeqInField k p n) := by
  let := ratFuncValuativeRel k; let := absoluteValuativeRel (Henselization (RatFunc k))
  let := example14_35FieldValuativeRel k p
  intro hxeq
  have hxK := (example14_35_val_iff k p x (example14_35SeqInField k p n) 1).1.mp
    (by rw [pow_one]; exact hxeq)
  rw [pow_one] at hxK
  obtain ⟨y, hy⟩ := example14_35_valuation_pow_mem_ramField k p n hx
  exact example14_35_not_pow_p_in_ramField k p y (by
    rw [← hy, ← pow_mul, ← pow_succ, hxK]; exact (example14_35_valuation_seq_pow k p n).2)

end Example14_35Tower

end ValuativeRel
