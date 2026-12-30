/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_30Setup
public import ValuationTheory.Tame.ArtinSchreier

/-!
# Example 14.33: iterated Artin–Schreier tower `K = k(a_i | i ∈ ℕ)` (Kuhlmann, §14.9)

Formalizes the iterated Artin–Schreier tower construction of **Kuhlmann, *Valuation Theory*,
§14.9, Example 14.33** (p. 378): the sequence `(a_i)` with `a_0^p - a_0 = 1/t` and
`a_{i+1}^p - a_{i+1} = -a_i`, the tower `K_n = k(t)(a_0, ..., a_{n-1})`, its union
`K = ⋃_n K_n`, uniqueness of the `t`-adic valuation extension to `K`, `p`-divisibility of
`vK = p^{-∞} ℤ`, and algebraic closedness of the residue field `𝓀[K] = k`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.33 (p. 378).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### Sequence `(a_i)` in `AlgebraicClosure (RatFunc k)` -/

/-- Every Artin–Schreier equation `x ^ p - x = c` has a root in `AlgebraicClosure F`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem exists_artinSchreier_root_algClosure (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (c : AlgebraicClosure F) : ∃ x : AlgebraicClosure F, x ^ p - x = c := by
  have hdeg : (artinSchreierPoly p c).degree ≠ 0 := by
    rw [degree_eq_natDegree (artinSchreierPoly_monic c).ne_zero, artinSchreierPoly_natDegree]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (artinSchreierPoly p c) hdeg
  exact ⟨x, sub_eq_zero.mp (by simpa [IsRoot, artinSchreierPoly] using hx)⟩

/-- The sequence `(a_i)` in `AlgebraicClosure (RatFunc k)` with `a_0 ^ p - a_0 = 1 / t` and
`a_{i+1} ^ p - a_{i+1} = -a_i` (0-indexed; Kuhlmann, §14.9, Example 14.33, p. 378). -/
noncomputable def example14_33Seq (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ℕ → AlgebraicClosure (RatFunc k)
  | 0 =>
    have := charP_ratFunc k p
    Classical.choose (exists_artinSchreier_root_algClosure (RatFunc k) p
      (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X⁻¹))
  | i + 1 =>
    have := charP_ratFunc k p
    Classical.choose (exists_artinSchreier_root_algClosure (RatFunc k) p
      (-(example14_33Seq k p i)))

/-- Defining equation for `a_0`: `a_0 ^ p - a_0 = 1 / t`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33Seq_zero (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    example14_33Seq k p 0 ^ p - example14_33Seq k p 0 =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X⁻¹ :=
  have := charP_ratFunc k p
  Classical.choose_spec (exists_artinSchreier_root_algClosure (RatFunc k) p
    (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X⁻¹))

/-- Defining equation for `a_{i+1}`: `a_{i+1} ^ p - a_{i+1} = -a_i`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33Seq_succ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (i : ℕ) :
    example14_33Seq k p (i + 1) ^ p - example14_33Seq k p (i + 1) = -(example14_33Seq k p i) :=
  have := charP_ratFunc k p
  Classical.choose_spec (exists_artinSchreier_root_algClosure (RatFunc k) p
    (-(example14_33Seq k p i)))

/-! ### Tower `K_n` and union field `K = example14_33Field k p` -/

/-- The `n`-th level `K_n = k(t)(a_0, ..., a_{n-1})` of the Artin–Schreier tower
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
noncomputable def example14_33Level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ℕ → IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))
  | 0 => ⊥
  | n + 1 => example14_33Level k p n ⊔ (RatFunc k)⟮example14_33Seq k p n⟯

/-- The tower `example14_33Level` is monotone (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33Level_mono (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Monotone (example14_33Level k p) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- `a_i` lies in `K_{i+1}` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33Seq_mem_level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : ℕ) : example14_33Seq k p i ∈ example14_33Level k p (i + 1) :=
  (le_sup_right : (RatFunc k)⟮example14_33Seq k p i⟯ ≤ example14_33Level k p (i + 1))
    (mem_adjoin_simple_self (RatFunc k) (example14_33Seq k p i))

/-- The union field `K = ⋃_n K_n` of the iterated Artin–Schreier tower
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
noncomputable def example14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Type u :=
  ↥(⨆ n : ℕ, example14_33Level k p n)

noncomputable instance instFieldExample14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : Field (example14_33Field k p) :=
  IntermediateField.toField _

noncomputable instance instAlgebraExample14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : Algebra (RatFunc k) (example14_33Field k p) :=
  (⨆ n : ℕ, example14_33Level k p n).algebra' (R' := RatFunc k)

/-- `example14_33Field k p` has characteristic `p` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem charP_example14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    CharP (example14_33Field k p) p :=
  have := charP_ratFunc k p
  charP_of_injective_algebraMap (algebraMap (RatFunc k) (example14_33Field k p)).injective p

/-- Every element of `example14_33Field k p` lies in some level `K_n`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem exists_mem_example14_33Level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : example14_33Field k p) : ∃ n : ℕ, x.1 ∈ example14_33Level k p n := by
  have hmono := example14_33Level_mono k p
  let S : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)) :=
    { carrier := { z | ∃ n : ℕ, z ∈ example14_33Level k p n }
      one_mem' := ⟨0, one_mem _⟩
      zero_mem' := ⟨0, zero_mem _⟩
      mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦
        ⟨max n m, mul_mem (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩
      add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦
        ⟨max n m, add_mem (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩
      algebraMap_mem' := fun c ↦ ⟨0, (example14_33Level k p 0).algebraMap_mem c⟩
      inv_mem' := fun _ ⟨n, hn⟩ ↦ ⟨n, inv_mem hn⟩ }
  exact (iSup_le fun n _ hz ↦ ⟨n, hz⟩ : (⨆ n : ℕ, example14_33Level k p n) ≤ S) x.2

/-- The generator `a_i` viewed as an element of `example14_33Field k p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
noncomputable def example14_33SeqInField (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : ℕ) : example14_33Field k p :=
  ⟨example14_33Seq k p i,
    le_iSup (example14_33Level k p) (i + 1) (example14_33Seq_mem_level k p i)⟩

/-- Helper for Kuhlmann Example 14.33. -/
noncomputable def example14_33Rhs (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : (n : ℕ) → example14_33Level k p n
  | 0 =>
    let := (example14_33Level k p 0).algebra' (R' := RatFunc k)
    algebraMap (RatFunc k) (example14_33Level k p 0) RatFunc.X⁻¹
  | i + 1 => -⟨example14_33Seq k p i, example14_33Seq_mem_level k p i⟩

/-- Helper for Kuhlmann Example 14.33. -/
theorem example14_33Seq_eq_rhs (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) :
    example14_33Seq k p n ^ p - example14_33Seq k p n =
      algebraMap (example14_33Level k p n) (AlgebraicClosure (RatFunc k))
        (example14_33Rhs k p n) := by
  cases n with
  | zero =>
    let := (example14_33Level k p 0).algebra' (R' := RatFunc k)
    simpa [example14_33Rhs] using example14_33Seq_zero k p
  | succ i =>
    simpa [example14_33Rhs] using example14_33Seq_succ k p i

/-- Helper for Kuhlmann Example 14.33. -/
theorem level_succ_eq_restrictScalars (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    letI := (example14_33Level k p n).algebra' (R' := RatFunc k)
    ((example14_33Level k p n)⟮example14_33Seq k p n⟯).restrictScalars (RatFunc k) =
      example14_33Level k p (n + 1) := by
  let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
  let a := example14_33Seq k p n
  refine le_antisymm ?_ (sup_le (fun x hx ↦ (L⟮a⟯).algebraMap_mem ⟨x, hx⟩)
    (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L a)))
  let S : IntermediateField L (AlgebraicClosure (RatFunc k)) :=
    { (example14_33Level k p (n + 1)).toSubfield with
      algebraMap_mem' := fun x ↦ (le_sup_left : L ≤ example14_33Level k p (n + 1)) x.2 }
  intro x hx
  exact (adjoin_simple_le_iff.mpr (example14_33Seq_mem_level k p n : a ∈ S) : L⟮a⟯ ≤ S) hx

private theorem isSeparable_example14_33Level (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    letI := (example14_33Level k p n).algebra' (R' := RatFunc k)
    Algebra.IsSeparable (RatFunc k) (example14_33Level k p n) := by
  induction n with
  | zero =>
    let := (example14_33Level k p 0).algebra' (R' := RatFunc k)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
    have hx : x = algebraMap (RatFunc k) (example14_33Level k p 0) c := Subtype.ext hc.symm
    have hsep : (X - C c : (RatFunc k)[X]).Separable := by
      rw [separable_def', derivative_sub, derivative_X, derivative_C, sub_zero]
      exact ⟨0, 1, by simp⟩
    exact hsep.of_dvd (minpoly.dvd (RatFunc k) x (by simp [hx]))
  | succ n ih =>
    let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
    have : Algebra.IsSeparable (RatFunc k) L := ih
    let M := L⟮example14_33Seq k p n⟯
    have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
    have : IsGalois L M := isGalois_adjoin_artinSchreier (example14_33Seq_eq_rhs k p n)
    let : Algebra (RatFunc k) M := ((algebraMap L M).comp (algebraMap (RatFunc k) L)).toAlgebra
    have : IsScalarTower (RatFunc k) L M := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsSeparable (RatFunc k) M := Algebra.IsSeparable.trans (RatFunc k) L M
    let := (example14_33Level k p (n + 1)).algebra' (R' := RatFunc k)
    let f : M →ₐ[RatFunc k] AlgebraicClosure (RatFunc k) :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    refine ⟨fun x ↦ ?_⟩
    have hxM : x.1 ∈ M := by
      change x.1 ∈ M.restrictScalars (RatFunc k)
      rw [level_succ_eq_restrictScalars]; exact x.2
    let y : M := ⟨x.1, hxM⟩
    have haeval : aeval x (minpoly (RatFunc k) y) = 0 := Subtype.ext (by
      change (example14_33Level k p (n + 1)).val (aeval x (minpoly (RatFunc k) y)) = 0
      rw [← Polynomial.aeval_algHom_apply (example14_33Level k p (n + 1)).val x]
      change aeval (f y) (minpoly (RatFunc k) y) = 0
      rw [Polynomial.aeval_algHom_apply f y, minpoly.aeval, map_zero])
    exact (Algebra.IsSeparable.isSeparable (RatFunc k) y).of_dvd
      (minpoly.dvd (RatFunc k) x haeval)

/-- `example14_33Field k p` is separable over `k(t)` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem isSeparable_example14_33Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Algebra.IsSeparable (RatFunc k) (example14_33Field k p) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_example14_33Level k p x
  let := (example14_33Level k p n).algebra' (R' := RatFunc k)
  have := isSeparable_example14_33Level k p n
  let y : example14_33Level k p n := ⟨x.1, hn⟩
  let g : example14_33Field k p →ₐ[RatFunc k] AlgebraicClosure (RatFunc k) :=
    (⨆ m, example14_33Level k p m).val
  have haeval : aeval x (minpoly (RatFunc k) y) = 0 := Subtype.ext (by
    change g (aeval x (minpoly (RatFunc k) y)) = 0
    rw [← Polynomial.aeval_algHom_apply g x]
    change aeval ((example14_33Level k p n).val y) (minpoly (RatFunc k) y) = 0
    rw [Polynomial.aeval_algHom_apply (example14_33Level k p n).val y, minpoly.aeval, map_zero])
  exact (Algebra.IsSeparable.isSeparable (RatFunc k) y).of_dvd
    (minpoly.dvd (RatFunc k) x haeval)

/-! ### Inductive valuation, ramification, and uniqueness along the tower -/

/-- Helper for Kuhlmann Example 14.33. -/
theorem valued_ratFunc_X_inv (k : Type u) [Field k] :
    (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) RatFunc.X⁻¹ = WithZero.exp (1 : ℤ) := by
  rw [map_inv₀, valued_ratFunc_X k, ← mul_left_inj' (WithZero.exp_ne_zero (a := (-1 : ℤ))),
    inv_mul_cancel₀ WithZero.exp_ne_zero, ← WithZero.exp_add]
  simp

/-- Helper for Kuhlmann Example 14.33. -/
theorem ratFunc_inv_X_val_props (k : Type u) [Field k] {p : ℕ} [hp : Fact p.Prime] :
    letI := ratFuncValuativeRel k
    1 < valuation (RatFunc k) RatFunc.X⁻¹ ∧
      ∀ y : RatFunc k, valuation (RatFunc k) y ^ p ≠ valuation (RatFunc k) RatFunc.X⁻¹ := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hexp (z : ℤ) (n : ℕ) : (WithZero.exp z) ^ n = WithZero.exp ((n : ℤ) * z) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ, ih, ← WithZero.exp_add, Nat.cast_succ, add_mul, one_mul]) n
  have hva : v RatFunc.X⁻¹ = WithZero.exp (1 : ℤ) := valued_ratFunc_X_inv k
  refine ⟨lt_of_le_of_ne ?_ fun h1 ↦ by
    have h1' := (valuation_ratFunc_eq_one_iff k _).mp h1.symm
    rw [hva, WithZero.exp_eq_one] at h1'; exact one_ne_zero h1', fun y hy ↦ ?_⟩
  · rw [← map_one (valuation (RatFunc k)), ← (valuation (RatFunc k)).vle_iff_le, v.vle_iff_le,
      map_one, hva, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
  · have hyp : valuation (RatFunc k) (y ^ p) = valuation (RatFunc k) RatFunc.X⁻¹ := by
      rwa [map_pow]
    have hvyp : v y ^ p = WithZero.exp (1 : ℤ) := by
      rw [← map_pow, le_antisymm (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hyp.le))
        (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hyp.ge)), hva]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, v y = WithZero.exp z := by
      cases h : v y with
      | zero => exact (WithZero.exp_ne_zero (by rw [← hvyp, h, zero_pow hp.out.ne_zero])).elim
      | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
    rw [hz, hexp] at hvyp
    exact hp.out.not_dvd_one (Int.ofNat_dvd.mp ⟨z, (WithZero.exp_inj.mp hvyp).symm⟩)

/-- Kuhlmann, Example 14.33. -/
theorem artinSchreier_step_props
    {F E : Type*} [Field F] [Field E] [Algebra F E] [ValuativeRel F]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] {a : F} {ϑ : E}
    (hϑ : ϑ ^ p - ϑ = algebraMap F E a) (ha1 : 1 < valuation F a)
    (hnp : ∀ x : F, valuation F x ^ p ≠ valuation F a) (w : extensions F F⟮ϑ⟯) :
    letI := w.1; haveI : ValuativeExtension F F⟮ϑ⟯ := w.2
    Module.finrank F F⟮ϑ⟯ = p ∧ ramificationIdx F F⟮ϑ⟯ = p ∧ inertiaDeg F F⟮ϑ⟯ = 1 ∧
      Subsingleton (extensions F F⟮ϑ⟯) ∧
      (∀ γ : (ValueGroupWithZero F⟮ϑ⟯)ˣ,
        γ ^ p ∈ (Units.map (mapValueGroupWithZero F F⟮ϑ⟯).toMonoidHom).range) ∧
      Function.Surjective (algebraMap 𝓀[F] 𝓀[F⟮ϑ⟯]) := by
  let := w.1; have : ValuativeExtension F F⟮ϑ⟯ := w.2
  have hmem : ϑ ∉ (⊥ : IntermediateField F E) := fun h ↦ by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    have hxa : x ^ p - x = a := (algebraMap F E).injective (by rw [map_sub, map_pow, hx, hϑ])
    exact hnp x (by
      rw [← hxa]; exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (hxa.symm ▸ ha1)).2)
  have hdeg : Module.finrank F F⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have := isGalois_adjoin_artinSchreier hϑ
  have : FiniteDimensional F F⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional
    ⟨artinSchreierPoly p a, artinSchreierPoly_monic a, by simp [artinSchreierPoly, hϑ]⟩
  let ϑ' : F⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self F ϑ⟩
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap F F⟮ϑ⟯ a := Subtype.ext hϑ
  obtain ⟨hvϑ1, hvϑp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := ϑ') (by
    rw [hϑ', ← mapValueGroupWithZero_valuation (A := F) (B := F⟮ϑ⟯),
      ← map_one (mapValueGroupWithZero F F⟮ϑ⟯)]; exact mapValueGroupWithZero_strictMono ha1)
  let u := Units.mk0 (valuation F⟮ϑ⟯ ϑ') (lt_trans zero_lt_one hvϑ1).ne'
  let q : valueGroupQuotient F F⟮ϑ⟯ := QuotientGroup.mk u
  have hq_ne : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
    obtain ⟨x, hx⟩ := valuation_surjective (K := F) v.1
    refine hnp x ((mapValueGroupWithZero_strictMono (A := F) (B := F⟮ϑ⟯)).injective ?_)
    rw [map_pow, hx, show mapValueGroupWithZero F F⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
      show u.1 = valuation F⟮ϑ⟯ ϑ' from rfl, hvϑp, hϑ', mapValueGroupWithZero_valuation]
  have hqp : q ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation F a) (lt_trans zero_lt_one ha1).ne', Units.ext ?_⟩
    change mapValueGroupWithZero F F⟮ϑ⟯ (valuation F a) = valuation F⟮ϑ⟯ ϑ' ^ p
    rw [hvϑp, hϑ', mapValueGroupWithZero_valuation]
  have := finite_valueGroup_quotient (K := F) (L := F⟮ϑ⟯)
  let : Fintype (valueGroupQuotient F F⟮ϑ⟯) := Fintype.ofFinite _
  have hdvd : p ∣ ramificationIdx F F⟮ϑ⟯ := by
    have hord : orderOf q = p :=
      (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp)).resolve_left
        fun h1 ↦ hq_ne (orderOf_eq_one_iff.mp h1)
    rw [ramificationIdx, Subgroup.index_eq_card, ← hord]; exact orderOf_dvd_natCard q
  have hf1 : 1 ≤ inertiaDeg F F⟮ϑ⟯ := inertiaDeg_pos (K := F) (L := F⟮ϑ⟯)
  have hef := ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := F⟮ϑ⟯)
  have he : ramificationIdx F F⟮ϑ⟯ = p := le_antisymm ((Nat.le_mul_of_pos_right _ hf1).trans
      (hdeg ▸ hef))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := F) (L := F⟮ϑ⟯))) hdvd)
  have hf : inertiaDeg F F⟮ϑ⟯ = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_left (by simpa [he, hdeg] using hef) hp.out.pos) hf1
  have hsub : Subsingleton (extensions F F⟮ϑ⟯) := by
    let : Fintype (extensions F F⟮ϑ⟯) := Fintype.ofFinite _
    have hbound := ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank F F⟮ϑ⟯
    rw [he, hf, hdeg, mul_one] at hbound
    exact Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; exact Nat.le_of_mul_le_mul_left (by simpa using hbound)
        hp.out.pos)
  refine ⟨hdeg, he, hf, hsub, fun γ ↦ ?_, fun y ↦ ?_⟩
  · have hcard : Fintype.card (valueGroupQuotient F F⟮ϑ⟯) = p := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact he
    have hpow : (QuotientGroup.mk γ : valueGroupQuotient F F⟮ϑ⟯) ^ p = 1 :=
      hcard ▸ pow_card_eq_one
    exact (QuotientGroup.eq_one_iff (γ ^ p)).mp (by rwa [QuotientGroup.mk_pow])
  · have := finite_residueField_extension (K := F) (L := F⟮ϑ⟯)
    have htop : LinearMap.range (Algebra.linearMap 𝓀[F] 𝓀[F⟮ϑ⟯]) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [LinearMap.finrank_range_of_inj (algebraMap 𝓀[F] 𝓀[F⟮ϑ⟯]).injective, Module.finrank_self]
      exact hf.symm
    have hy : y ∈ LinearMap.range (Algebra.linearMap 𝓀[F] 𝓀[F⟮ϑ⟯]) := by rw [htop]; trivial
    exact hy

/-- For any extension of the `t`-adic valuation to `AlgebraicClosure (RatFunc k)`,
`1 < v(a_i)` and `v(a_i) ^ (p ^ (i + 1)) = v(1 / t)` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_example14_33Seq_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (w : letI := ratFuncValuativeRel k; extensions (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (i : ℕ) :
    letI := w.1
    1 < valuation (AlgebraicClosure (RatFunc k)) (example14_33Seq k p i) ∧
      valuation (AlgebraicClosure (RatFunc k)) (example14_33Seq k p i) ^ (p ^ (i + 1)) =
        valuation (AlgebraicClosure (RatFunc k))
          (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let := w.1
  have : ValuativeExtension (RatFunc k) (AlgebraicClosure (RatFunc k)) := w.2
  induction i with
  | zero =>
    have h1 : 1 < valuation (AlgebraicClosure (RatFunc k))
        (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X⁻¹) := by
      rw [← mapValueGroupWithZero_valuation (A := RatFunc k),
        ← map_one (mapValueGroupWithZero (RatFunc k) (AlgebraicClosure (RatFunc k)))]
      exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1
    have h := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_33Seq k p 0) (p := p) (by rw [example14_33Seq_zero k p]; exact h1)
    simpa [example14_33Seq_zero k p] using h
  | succ i ih =>
    have h := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_33Seq k p (i + 1)) (p := p)
      (by rw [example14_33Seq_succ k p i, Valuation.map_neg]; exact ih.1)
    rw [example14_33Seq_succ k p i, Valuation.map_neg] at h
    exact ⟨h.1, by rw [pow_succ', pow_mul, h.2, ih.2]⟩

/-- For any extension of the `t`-adic valuation to `AlgebraicClosure (RatFunc k)` and any
`x ∈ K_n`, `v(x) ^ (p ^ n) ∈ v(k(t))` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_pow_mem_ratFunc_of_mem_level (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p]
    (w : letI := ratFuncValuativeRel k; extensions (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (n : ℕ) {x : AlgebraicClosure (RatFunc k)} (hx : x ∈ example14_33Level k p n) :
    letI := w.1
    ∃ y : RatFunc k, valuation (AlgebraicClosure (RatFunc k)) x ^ (p ^ n) =
      valuation (AlgebraicClosure (RatFunc k))
        (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) y) := by
  let := ratFuncValuativeRel k; let := w.1
  have : ValuativeExtension (RatFunc k) (AlgebraicClosure (RatFunc k)) := w.2
  induction n generalizing x with
  | zero =>
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, by simp [hy]⟩
  | succ n ih =>
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0, zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
    let K₀ := RatFunc k; let Kbar := AlgebraicClosure K₀
    let L := example14_33Level k p n; let := L.algebra' (R' := RatFunc k)
    let M := L⟮example14_33Seq k p n⟯
    have := charP_ratFunc k p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
    let wL : ValuativeRel L := @ValuativeRel.comap L Kbar _ _ w.1 (algebraMap L Kbar)
    let wM : ValuativeRel M := @ValuativeRel.comap M Kbar _ _ w.1 (algebraMap M Kbar)
    let := wL
    have : ValuativeExtension L Kbar :=
      ⟨fun a b ↦ (@comap_vle_iff L Kbar _ _ w.1 (algebraMap L Kbar) a b).symm⟩
    have hLM : letI := wM; ValuativeExtension L M :=
      ⟨fun a b ↦ by
        rw [@comap_vle_iff M Kbar _ _ w.1 (algebraMap M Kbar),
          @comap_vle_iff L Kbar _ _ w.1 (algebraMap L Kbar)]; rfl⟩
    have hrhs_pow : valuation Kbar (algebraMap L Kbar (example14_33Rhs k p n)) ^ (p ^ n) =
        valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) := by
      cases n with
      | zero => change valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) ^ 1 = _; rw [pow_one]
      | succ i =>
        change valuation Kbar (-(example14_33Seq k p i)) ^ (p ^ (i + 1)) = _
        rw [Valuation.map_neg]; exact (valuation_example14_33Seq_pow k p w i).2
    have h1 : 1 < valuation L (example14_33Rhs k p n) := by
      refine (mapValueGroupWithZero_strictMono (A := L) (B := Kbar)).lt_iff_lt.mp ?_
      rw [map_one, mapValueGroupWithZero_valuation]
      cases n with
      | zero =>
        rw [show algebraMap L Kbar (example14_33Rhs k p 0) = algebraMap K₀ Kbar RatFunc.X⁻¹ from
          rfl, ← mapValueGroupWithZero_valuation (A := K₀),
          ← map_one (mapValueGroupWithZero K₀ Kbar)]
        exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1
      | succ i =>
        change 1 < valuation Kbar (-(example14_33Seq k p i))
        rw [Valuation.map_neg]; exact (valuation_example14_33Seq_pow k p w i).1
    have hnp : ∀ z : L, valuation L z ^ p ≠ valuation L (example14_33Rhs k p n) := fun z hz ↦ by
      have hzK := congrArg (mapValueGroupWithZero L Kbar) hz
      rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hzK
      change valuation Kbar z.1 ^ p = _ at hzK
      obtain ⟨y, hy⟩ := ih z.2
      have hpow : valuation Kbar (algebraMap K₀ Kbar y) ^ p =
          valuation Kbar (algebraMap K₀ Kbar RatFunc.X⁻¹) := by
        rw [← hy, ← pow_mul, mul_comm, pow_mul, hzK, hrhs_pow]
      refine (ratFunc_inv_X_val_props k (p := p)).2 y
        ((mapValueGroupWithZero_strictMono (A := K₀) (B := Kbar)).injective ?_)
      rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, hpow]
    have hstep := artinSchreier_step_props (example14_33Seq_eq_rhs k p n) h1 hnp ⟨wM, hLM⟩
    let := wM; have : ValuativeExtension L M := hLM
    have : ValuativeExtension M Kbar :=
      ⟨fun a b ↦ (@comap_vle_iff M Kbar _ _ w.1 (algebraMap M Kbar) a b).symm⟩
    have hxM : x ∈ M := by
      change x ∈ M.restrictScalars (RatFunc k)
      rw [level_succ_eq_restrictScalars]; exact hx
    let xM : M := ⟨x, hxM⟩
    let γ := Units.mk0 (valuation M xM) ((valuation M).ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hx0))
    obtain ⟨δ, hδ⟩ := hstep.2.2.2.2.1 γ
    obtain ⟨z, hz⟩ := valuation_surjective (K := L) δ.1
    have hxz : valuation Kbar x ^ p = valuation Kbar z.1 := by
      have hδ' : mapValueGroupWithZero L M (valuation L z) = valuation M xM ^ p := by
        rw [hz]; exact congrArg Units.val hδ
      have hK := congrArg (mapValueGroupWithZero M Kbar) hδ'
      rw [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation] at hK
      exact hK.symm
    obtain ⟨y, hy⟩ := ih z.2
    exact ⟨y, by rw [pow_succ', pow_mul, hxz, hy]⟩


end ValuativeRel
