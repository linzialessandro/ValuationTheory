/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_31
public import ValuationTheory.Tame.Corollary14_44
public import ValuationTheory.Tame.ArtinSchreier

/-!
# Example 14.32: Separable closure `K₀` of `k(t)` and completion (Kuhlmann, §14.9)

Sets up the base field `K₀ = k(t)^{sep}` for **Kuhlmann, *Valuation Theory*, §14.9,
Example 14.32** (p. 377): `K₀` is separably closed, hence henselian and
separable-algebraically maximal, with divisible value group and algebraically closed residue
field; any `η ∈ K̃₀ \ K₀` with `η^p = 1/t` generates an immediate degree-`p` purely
inseparable extension and lies in the completion of `(K₀, v_t)` by Corollary 14.44.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### Separable closure `K₀ = k(t)^{sep}` -/

/-- The separable closure `K₀ = k(t)^{sep}` inside `AlgebraicClosure (RatFunc k)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
noncomputable def example14_32Base (k : Type u) [Field k] : Type u :=
  ↥(separableClosure (RatFunc k) (AlgebraicClosure (RatFunc k)))

@[instance_reducible]
noncomputable instance instFieldExample14_32Base (k : Type u) [Field k] :
    Field (example14_32Base k) :=
  IntermediateField.toField _

@[instance_reducible]
noncomputable instance instAlgebraExample14_32Base (k : Type u) [Field k] :
    Algebra (RatFunc k) (example14_32Base k) :=
  (separableClosure (RatFunc k) (AlgebraicClosure (RatFunc k))).algebra'

/-- `K₀ = k(t)^{sep}` has characteristic `p` when `k` does. (Kuhlmann, Example 14.32) -/
theorem charP_example14_32Base (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (example14_32Base k) p :=
  have := charP_ratFunc k p
  charP_of_injective_algebraMap (algebraMap (RatFunc k) (example14_32Base k)).injective p

private theorem example14_32_isSeparable_separableClosure {F : Type u} [Field F] :
    Algebra.IsSeparable F (separableClosure F (AlgebraicClosure F)) := by
  let S := separableClosure F (AlgebraicClosure F)
  refine ⟨fun x ↦ ?_⟩
  change Polynomial.Separable (minpoly F x)
  rw [← minpoly.algHom_eq S.val S.val.injective x]
  exact mem_separableClosure_iff.mp x.2

/-- `K₀ = k(t)^{sep}` is separable over `k(t)` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isSeparable_example14_32Base (k : Type u) [Field k] :
    Algebra.IsSeparable (RatFunc k) (example14_32Base k) :=
  example14_32_isSeparable_separableClosure (F := RatFunc k)

private theorem example14_32_isSepClosed_separableClosure {F : Type u} [Field F] :
    IsSepClosed (separableClosure F (AlgebraicClosure F)) := by
  let S := separableClosure F (AlgebraicClosure F)
  refine (IsSepClosed.separableClosure_eq_bot_iff S (AlgebraicClosure F)).mp ?_
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have hx_sep : IsSeparable S x := mem_separableClosure_iff.mp hx
  have : Algebra.IsSeparable S S⟮x⟯ :=
    (isSeparable_adjoin_iff_isSeparable (F := S) (E := AlgebraicClosure F)).mpr fun y hy ↦ by
      rwa [Set.mem_singleton_iff.mp hy]
  have : Algebra.IsSeparable F S := example14_32_isSeparable_separableClosure (F := F)
  let : Algebra F S⟮x⟯ := ((algebraMap S S⟮x⟯).comp (algebraMap F S)).toAlgebra
  have : IsScalarTower F S S⟮x⟯ := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable F S⟮x⟯ := Algebra.IsSeparable.trans F S S⟮x⟯
  let f : S⟮x⟯ →ₐ[F] AlgebraicClosure F :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hxF : IsSeparable F x := by
    have hsep := Algebra.IsSeparable.isSeparable F (⟨x, mem_adjoin_simple_self S x⟩ : S⟮x⟯)
    change Polynomial.Separable (minpoly F (f ⟨x, mem_adjoin_simple_self S x⟩))
    rwa [minpoly.algHom_eq f Subtype.val_injective]
  exact IntermediateField.mem_bot.mpr ⟨⟨x, mem_separableClosure_iff.mpr hxF⟩, rfl⟩

/-- `K₀ = k(t)^{sep}` is separably closed (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isSepClosed_example14_32Base (k : Type u) [Field k] :
    IsSepClosed (example14_32Base k) :=
  example14_32_isSepClosed_separableClosure (F := RatFunc k)

/-! ### Valuation `v_t` on `K₀`, henselianity, and separable-algebraic maximality -/

/-- An extension of the `t`-adic valuative relation from `k(t)` to `K₀ = k(t)^{sep}`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
@[instance_reducible]
noncomputable def example14_32BaseValuativeRel (k : Type u) [Field k] :
    ValuativeRel (example14_32Base k) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (example14_32Base k))).1

/-- `K₀ = k(t)^{sep}` is a valuative extension of `k(t)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuativeExtension_example14_32Base (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k
    letI := example14_32BaseValuativeRel k
    ValuativeExtension (RatFunc k) (example14_32Base k) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (example14_32Base k))).2

/-- `K₀ = k(t)^{sep}` is henselian (being separably closed; Kuhlmann, §14.9, Example 14.32). -/
theorem isHenselian_example14_32Base (k : Type u) [Field k] :
    letI := example14_32BaseValuativeRel k
    IsHenselian (example14_32Base k) := by
  let := example14_32BaseValuativeRel k
  have := isSepClosed_example14_32Base k
  exact IsHenselian.of_isSepClosed (example14_32Base k)

/-- `K₀ = k(t)^{sep}` is separable-algebraically maximal (being separably closed;
Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isSeparableAlgebraicallyMaximal_example14_32Base (k : Type u) [Field k] :
    letI := example14_32BaseValuativeRel k
    haveI := isHenselian_example14_32Base k
    IsSeparableAlgebraicallyMaximal (example14_32Base k) := by
  let := example14_32BaseValuativeRel k
  have := isSepClosed_example14_32Base k
  have := isHenselian_example14_32Base k
  have hbot : separableClosure (example14_32Base k) (AlgebraicClosure (example14_32Base k)) = ⊥ :=
    (IsSepClosed.separableClosure_eq_bot_iff (example14_32Base k)
      (AlgebraicClosure (example14_32Base k))).mpr inferInstance
  exact fun L hsep _ ↦ le_antisymm (hsep.trans_eq hbot) bot_le

/-! ### Divisible value group and algebraically closed residue field -/

private theorem example14_32_exists_root_of_separable {F : Type u} [Field F] [IsSepClosed F]
    {q : F[X]} (hq : q.Separable) (hdeg : q.degree ≠ 0) : ∃ c : F, q.IsRoot c := by
  let Fbar := AlgebraicClosure F
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap F Fbar))
    (by rwa [degree_map_eq_of_injective (algebraMap F Fbar).injective])
  have haeval : aeval z q = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hz_sep : IsSeparable F z := hq.of_dvd (minpoly.dvd F z haeval)
  have hbot : separableClosure F Fbar = ⊥ :=
    (IsSepClosed.separableClosure_eq_bot_iff F Fbar).mpr inferInstance
  have hz_mem : z ∈ (⊥ : IntermediateField F Fbar) := hbot ▸ mem_separableClosure_iff.mpr hz_sep
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hz_mem
  refine ⟨c, (algebraMap F Fbar).injective ?_⟩
  rw [map_zero, ← Polynomial.eval_map_apply, hc]
  exact hz

private theorem example14_32_valueGroup_p_divisible {F : Type u} [Field F] [ValuativeRel F]
    [IsSepClosed F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (γ : (ValueGroupWithZero F)ˣ) :
    ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ p = γ := by
  have hgt_case : ∀ u : (ValueGroupWithZero F)ˣ, 1 < (u : ValueGroupWithZero F) →
      ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ p = u := by
    intro u hu
    obtain ⟨a, ha⟩ := valuation_surjective (K := F) (u : ValueGroupWithZero F)
    have hdeg : (artinSchreierPoly p a).degree ≠ 0 := by
      rw [degree_eq_natDegree (artinSchreierPoly_monic a).ne_zero, artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero
    obtain ⟨z, hz⟩ :=
      example14_32_exists_root_of_separable (artinSchreierPoly_separable a) hdeg
    have hza : z ^ p - z = a := sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hz)
    obtain ⟨hz1, hzp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := z) (p := p)
      (by rw [hza, ha]; exact hu)
    refine ⟨Units.mk0 (valuation F z) (lt_trans zero_lt_one hz1).ne', Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hzp, hza, ha]
  rcases lt_trichotomy (γ : ValueGroupWithZero F) 1 with hlt | heq | hgt
  · have hpos : (0 : ValueGroupWithZero F) < γ.1 := zero_lt_iff.mpr γ.ne_zero
    have hinv : 1 < (γ⁻¹ : (ValueGroupWithZero F)ˣ).1 := by
      rw [Units.val_inv_eq_inv_val]
      simpa [mul_inv_cancel₀ γ.ne_zero] using mul_lt_mul_of_pos_right hlt (inv_pos.mpr hpos)
    obtain ⟨δ, hδ⟩ := hgt_case γ⁻¹ hinv
    exact ⟨δ⁻¹, by rw [inv_pow, hδ, inv_inv]⟩
  · exact ⟨1, by rw [one_pow]; exact Units.ext heq.symm⟩
  · exact hgt_case γ hgt

private theorem example14_32_valueGroup_coprime_divisible {F : Type u} [Field F] [ValuativeRel F]
    [IsSepClosed F] {p : ℕ} [CharP F p] {n : ℕ} (hndvd : ¬ p ∣ n)
    (γ : (ValueGroupWithZero F)ˣ) :
    ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ n = γ := by
  have hn0 : n ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
  obtain ⟨a, ha⟩ := valuation_surjective (K := F) (γ : ValueGroupWithZero F)
  have ha0 : a ≠ 0 := fun h0 ↦ γ.ne_zero (by rw [← ha, h0, map_zero])
  have hnF : (n : F) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff F p n).mp h0)
  let q : F[X] := X ^ n - C a
  have hq_monic : q.Monic := monic_X_pow_sub_C a hn0
  have hq_deg : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hq_monic.ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast hn0
  have hq_sep : q.Separable := by
    rw [separable_def']
    refine ⟨-(C a⁻¹), C (a⁻¹ * (n : F)⁻¹) * X, ?_⟩
    have hX : X * (C (n : F) * X ^ (n - 1)) = C (n : F) * X ^ n := by
      rw [← mul_assoc, mul_comm X (C (n : F)), mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    have hderiv : derivative q = C (n : F) * X ^ (n - 1) := by simp [q, derivative_X_pow]
    rw [hderiv, show q = X ^ n - C a from rfl]
    calc -(C a⁻¹) * (X ^ n - C a) + C (a⁻¹ * (n : F)⁻¹) * X * (C (n : F) * X ^ (n - 1))
        = -(C a⁻¹) * X ^ n + C (a⁻¹ * a) +
            C (a⁻¹ * (n : F)⁻¹) * (X * (C (n : F) * X ^ (n - 1))) := by
          rw [map_mul C a⁻¹ a]; ring
      _ = -(C a⁻¹) * X ^ n + C (a⁻¹ * a) + C (a⁻¹ * (n : F)⁻¹ * (n : F)) * X ^ n := by
          rw [hX, ← mul_assoc, ← map_mul]
      _ = 1 := by
          rw [inv_mul_cancel₀ ha0, mul_assoc, inv_mul_cancel₀ hnF, mul_one, map_one]
          ring
  obtain ⟨z, hz⟩ := example14_32_exists_root_of_separable hq_sep hq_deg
  have hzn : z ^ n = a := sub_eq_zero.mp (by simpa [IsRoot.def, q] using hz)
  have hz0 : z ≠ 0 := fun h0 ↦ ha0 (by rw [← hzn, h0, zero_pow hn0])
  refine ⟨Units.mk0 (valuation F z) ((Valuation.ne_zero_iff _).mpr hz0), Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hzn, ha]

/-- The value group of `K₀ = k(t)^{sep}` is divisible
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valueGroup_example14_32Base_divisible (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (n : ℕ) (hn : n ≠ 0) :
    letI := example14_32BaseValuativeRel k
    ∀ γ : (ValueGroupWithZero (example14_32Base k))ˣ,
      ∃ δ : (ValueGroupWithZero (example14_32Base k))ˣ, δ ^ n = γ := by
  let := example14_32BaseValuativeRel k
  have := charP_example14_32Base k p
  have := isSepClosed_example14_32Base k
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn γ
    by_cases hdiv : p ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have hm0 : m ≠ 0 := fun h0 ↦ hn (by simp [h0])
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.out.one_lt
      obtain ⟨δ₁, hδ₁⟩ := ih m hmlt hm0 γ
      obtain ⟨δ, hδ⟩ := example14_32_valueGroup_p_divisible (p := p) δ₁
      exact ⟨δ, by rw [pow_mul, hδ, hδ₁]⟩
    · exact example14_32_valueGroup_coprime_divisible (p := p) hdiv γ

private theorem example14_32_isAlgClosed_of_ringEquiv {A B : Type*} [Field A] [Field B]
    [IsAlgClosed A] (e : A ≃+* B) : IsAlgClosed B := by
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

/-- The residue field of `K₀ = k(t)^{sep}` is algebraically closed when `k` is
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isAlgClosed_residueField_example14_32Base (k : Type u) [Field k] [IsAlgClosed k] :
    letI := example14_32BaseValuativeRel k
    IsAlgClosed 𝓀[example14_32Base k] := by
  let := ratFuncValuativeRel k
  let := example14_32BaseValuativeRel k
  have := valuativeExtension_example14_32Base k
  have : Algebra.IsAlgebraic (RatFunc k) (example14_32Base k) :=
    (isSeparable_example14_32Base k).isAlgebraic
  have := isAlgClosed_residueField_ratFunc k
  have := example14_31_isAlgebraic_residueField (F := RatFunc k) (L := example14_32Base k)
  exact example14_32_isAlgClosed_of_ringEquiv
    (example14_31_ringEquiv_of_isAlgClosed_algebraic
      (A := 𝓀[RatFunc k]) (B := 𝓀[example14_32Base k]))

/-! ### Purely inseparable `η ^ p = 1 / t` lies in the completion of `(K₀, v_t)` -/

private theorem example14_32_ratFunc_inv_X_not_pow (k : Type u) [Field k] {p : ℕ}
    [hp : Fact p.Prime] (y : RatFunc k) :
    letI := ratFuncValuativeRel k
    valuation (RatFunc k) y ^ p ≠ valuation (RatFunc k) RatFunc.X⁻¹ := by
  let := ratFuncValuativeRel k
  have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  intro hy
  have hyp : valuation (RatFunc k) (y ^ p) = valuation (RatFunc k) RatFunc.X⁻¹ := by rwa [map_pow]
  have hva : v RatFunc.X⁻¹ = WithZero.exp (1 : ℤ) := by
    rw [map_inv₀, valued_ratFunc_X k, ← WithZero.exp_neg, neg_neg]
  have hvyp : v y ^ p = WithZero.exp (1 : ℤ) := by
    rw [← map_pow, le_antisymm (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hyp.le))
      (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hyp.ge)), hva]
  have hexp (z : ℤ) (n : ℕ) : (WithZero.exp z) ^ n = WithZero.exp ((n : ℤ) * z) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ, ih, ← WithZero.exp_add, Nat.cast_succ, add_mul, one_mul]) n
  obtain ⟨z, hz⟩ : ∃ z : ℤ, v y = WithZero.exp z := by
    cases h : v y with
    | zero => exact (WithZero.exp_ne_zero (by rw [← hvyp, h, zero_pow hp.out.ne_zero])).elim
    | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
  rw [hz, hexp] at hvyp
  exact hp.out.not_dvd_one (Int.ofNat_dvd.mp ⟨z, (WithZero.exp_inj.mp hvyp).symm⟩)

section Eta

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_32Base k
local notation "K₀bar" => AlgebraicClosure (example14_32Base k)

/-- Any `p`-th root `η` of `1 / t` in `AlgebraicClosure K₀` does not lie in `K₀ = k(t)^{sep}`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem not_mem_example14_32Base_of_pow_eq_inv_X {η : K₀bar}
    (hη : η ^ p = algebraMap K₀ K₀bar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    η ∉ (⊥ : IntermediateField K₀ K₀bar) := by
  have := charP_ratFunc k p
  have : ExpChar (RatFunc k) p := .prime hp.out
  have := charP_example14_32Base k p
  have := isSeparable_example14_32Base k
  intro hmem
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
  have hxp : x ^ p = algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ :=
    (algebraMap K₀ K₀bar).injective
      ((map_pow (algebraMap K₀ K₀bar) x p).trans ((congrArg (· ^ p) hx).trans hη))
  have : IsPurelyInseparable (RatFunc k) (RatFunc k)⟮x⟯ := by
    let S : IntermediateField (RatFunc k) K₀ :=
      { carrier := { z | z ^ p ∈ (⊥ : IntermediateField (RatFunc k) K₀) }
        mul_mem' := fun hx' hy' ↦ by simp only [Set.mem_ofPred_eq, mul_pow]; exact mul_mem hx' hy'
        one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
        add_mem' := fun hx' hy' ↦ by
          simp only [Set.mem_ofPred_eq, add_pow_char]; exact add_mem hx' hy'
        zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.out.ne_zero]; exact zero_mem _
        algebraMap_mem' := fun r ↦ by
          simp only [Set.mem_ofPred_eq, ← map_pow]; exact IntermediateField.algebraMap_mem _ _
        inv_mem' := fun _ hx' ↦ by simp only [Set.mem_ofPred_eq, inv_pow]; exact inv_mem hx' }
    have hle : (RatFunc k)⟮x⟯ ≤ S :=
      adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨RatFunc.X⁻¹, hxp.symm⟩)
    rw [isPurelyInseparable_iff_pow_mem (RatFunc k) p]
    intro y
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle y.2)
    exact ⟨1, c, Subtype.ext (by rw [pow_one]; exact hc)⟩
  have : Algebra.IsSeparable (RatFunc k) (RatFunc k)⟮x⟯ :=
    (isSeparable_adjoin_iff_isSeparable (F := RatFunc k) (E := K₀)).mpr
      fun y _ ↦ Algebra.IsSeparable.isSeparable (RatFunc k) y
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable (RatFunc k)⟮x⟯ ▸
      mem_adjoin_simple_self (RatFunc k) x)
  have hcp : c ^ p = RatFunc.X⁻¹ :=
    (algebraMap (RatFunc k) K₀).injective (by rw [map_pow, hc, hxp])
  let := ratFuncValuativeRel k
  exact example14_32_ratFunc_inv_X_not_pow k c (by rw [← map_pow, hcp])

/-- When `k` is algebraically closed, `K₀(η) / K₀` is an immediate purely inseparable extension
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isImmediateIntermediate_example14_32Base_eta [IsAlgClosed k] {η : K₀bar}
    (hη : η ^ p = algebraMap K₀ K₀bar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_32BaseValuativeRel k
    haveI := isHenselian_example14_32Base k
    IsImmediateIntermediate (K := K₀) K₀⟮η⟯ := by
  let := example14_32BaseValuativeRel k
  have := isHenselian_example14_32Base k
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  let := ValuativeRel.comap (algebraMap K₀⟮η⟯ K₀bar)
  have := valuativeExtension_of_intermediateField K₀⟮η⟯
  have := charP_example14_32Base k p
  have : FiniteDimensional K₀ K₀⟮η⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K₀) η)
  have := isAlgClosed_residueField_example14_32Base k
  have hle : K₀⟮η⟯ ≤ pthRootField K₀ :=
    adjoin_simple_le_iff.mpr (mem_pthRootField.mpr (IntermediateField.mem_bot.mpr ⟨_, hη.symm⟩))
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := K₀⟮η⟯) γ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp (hle x.2))
    have hxp : x ^ p = algebraMap K₀ K₀⟮η⟯ c := Subtype.ext hc.symm
    have hc0 : valuation K₀ c ≠ 0 := fun h0 ↦
      pow_ne_zero p hγ0 (by
        rw [← map_pow, hxp, ← mapValueGroupWithZero_valuation (A := K₀), h0, map_zero])
    obtain ⟨δ, hδ⟩ := valueGroup_example14_32Base_divisible k p p hp.out.ne_zero
      (Units.mk0 (valuation K₀ c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp ?_⟩
    rw [← map_pow, show δ.1 ^ p = valuation K₀ c from congrArg Units.val hδ,
      mapValueGroupWithZero_valuation, ← hxp, map_pow], fun y ↦ by
    have := finite_residueField_extension (K := K₀) (L := K₀⟮η⟯)
    have hint : IsIntegral 𝓀[K₀] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[K₀] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[K₀] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp (dvd_iff_isRoot.mpr hc)).resolve_left
          (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[K₀] y
    rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

/-- When `k` is algebraically closed, `η` lies in the completion of `(K₀, v_t)` by
Kuhlmann's Corollary 14.44 (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem inCompletion_example14_32Base_eta [IsAlgClosed k] {η : K₀bar}
    (hη : η ^ p = algebraMap K₀ K₀bar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_32BaseValuativeRel k
    haveI := isHenselian_example14_32Base k
    InCompletion K₀ η := by
  let := example14_32BaseValuativeRel k
  have := isHenselian_example14_32Base k
  exact (isSeparableAlgebraicallyMaximal_example14_32Base k).inCompletion_of_isImmediate
    (isImmediateIntermediate_example14_32Base_eta hη) (mem_adjoin_simple_self K₀ η)

end Eta

end ValuativeRel
