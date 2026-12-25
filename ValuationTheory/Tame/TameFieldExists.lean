/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.TameCharacterization
public import ValuationTheory.Henselian.Immediate
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Existence of tame fields with prescribed invariants (Kuhlmann, §13.9, Corollary 13.39)

This file formalizes **Kuhlmann, Corollary 13.39**: for every prime `p`, every `p`-divisible
linearly ordered commutative group `Γ`, and every perfect field `k` of characteristic `p`, there
exists a tame field `(K, v)` of characteristic `p` with value group order-isomorphic to `Γ`,
residue field isomorphic to `k`, and cardinality `max #Γ #k`.

Note on scope: the valuation-transcendence-basis clause of Kuhlmann, Corollary 13.39 awaits
Chapter 6 (Theorem 6.42) and is not yet formalized here.

## Main results

* `ValuativeRel.exists_isTameField_with_valueGroup_residueField_card` : **Kuhlmann, Corollary
  13.39** (multiplicative value group `Γ`).
* `ValuativeRel.exists_isTameField_with_addValueGroup_residueField_card` : additive-group wrapper
  for **Kuhlmann, Corollary 13.39**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Corollary 13.39.
-/
@[expose] public section

open scoped ValuativeRel Cardinal
open HahnSeries

universe u
namespace ValuativeRel

section TrivialCase

/-- Existence of a tame field when `Γ` is trivial (`Subsingleton Γ`): `k` itself with the trivial
valuation works. -/
private theorem exists_isTameField_of_subsingleton
    (p : ℕ) [hp : Fact p.Prime]
    (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] [Subsingleton Γ]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] :
    ∃ (K : Type u) (_ : Field K) (_ : ValuativeRel K) (_ : IsHenselian K) (_ : CharP K p),
      IsTameField K ∧
      Nonempty ((ValueGroupWithZero K)ˣ ≃*o Γ) ∧
      Nonempty (𝓀[K] ≃+* k) ∧
      Cardinal.mk K = max (Cardinal.mk Γ) (Cardinal.mk k) := by
  classical
  let v : Valuation k (WithZero Γ) := 1
  let : ValuativeRel k := ValuativeRel.ofValuation v
  have : v.Compatible := Valuation.Compatible.ofValuation v
  have hvle1 : ∀ x : k, x ≤ᵥ 1 := fun x ↦ by
    rw [v.vle_iff_le, map_one]; exact Valuation.one_apply_le_one x
  have hmem : ∀ x : k, x ∈ 𝒪[k] := fun x ↦ by
    change valuation k x ≤ 1
    rw [← map_one (valuation k), ← (valuation k).vle_iff_le]; exact hvle1 x
  have hunit : ∀ x : 𝒪[k], x ≠ 0 → IsUnit x := fun x hx ↦
    isUnit_iff_exists_inv.mpr ⟨⟨(x : k)⁻¹, hmem _⟩,
      Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hx (Subtype.ext h0))⟩
  have hmax_eq : ∀ x : 𝒪[k], x ∈ IsLocalRing.maximalIdeal 𝒪[k] → x = 0 := fun x hx ↦ by
    by_contra hx0
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hx) (hunit x hx0)
  have : IsHenselian k := ⟨{ is_henselian := fun f _ a ha _ ↦ ⟨a, hmax_eq _ ha, by simp⟩ }⟩
  have hmax : IsAlgebraicallyMaximal k := by
    intro L himm
    let := absoluteValuativeRel k; have := absoluteValuativeExtension k
    let := ValuativeRel.comap (algebraMap L (AlgebraicClosure k))
    have := ValuativeExtension.valuativeExtension_of_intermediateField L
    have hL_le1 : ∀ x : L, valuation L x ≤ 1 := fun x ↦ by
      obtain ⟨γ, hγ⟩ := himm.1 (valuation L x)
      obtain ⟨c, rfl⟩ := valuation_surjective (K := k) γ
      rw [← hγ, ← map_one (ValuativeExtension.mapValueGroupWithZero k L)]
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := k) (B := L)).monotone
        (hmem c)
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    let xL : 𝒪[L] := ⟨⟨x, hx⟩, hL_le1 ⟨x, hx⟩⟩
    obtain ⟨η, hη⟩ := himm.2 (IsLocalRing.residue 𝒪[L] xL)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective η
    have hres : IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[k] 𝒪[L] a - xL) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa [IsLocalRing.ResidueField.map_residue] using hη
    have hzero : (algebraMap 𝒪[k] 𝒪[L] a - xL : 𝒪[L]) = 0 := by
      by_contra hne
      have hu : IsUnit (algebraMap 𝒪[k] 𝒪[L] a - xL) :=
        isUnit_iff_exists_inv.mpr ⟨⟨((algebraMap 𝒪[k] 𝒪[L] a - xL : 𝒪[L]) : L)⁻¹, hL_le1 _⟩,
          Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hne (Subtype.ext h0))⟩
      exact mem_nonunits_iff.mp
        ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hres)) hu
    refine IntermediateField.mem_bot.mpr ⟨a.1, ?_⟩
    exact congrArg Subtype.val (sub_eq_zero.mp (congrArg Subtype.val hzero))
  have htame : IsTameField k := isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmax
  have hsubVG : Subsingleton (ValueGroupWithZero k)ˣ := ⟨fun u₁ u₂ ↦ by
    apply Units.ext
    obtain ⟨x₁, hx₁⟩ := valuation_surjective (K := k) u₁.1
    obtain ⟨x₂, hx₂⟩ := valuation_surjective (K := k) u₂.1
    have h1 : x₁ ≠ 0 := fun h0 ↦ u₁.ne_zero (by rw [← hx₁, h0, map_zero])
    have h2 : x₂ ≠ 0 := fun h0 ↦ u₂.ne_zero (by rw [← hx₂, h0, map_zero])
    rw [← hx₁, ← hx₂]
    exact le_antisymm
      ((valuation k).vle_iff_le.mp (by rw [v.vle_iff_le, Valuation.one_apply_of_ne_zero h1,
        Valuation.one_apply_of_ne_zero h2]))
      ((valuation k).vle_iff_le.mp (by rw [v.vle_iff_le, Valuation.one_apply_of_ne_zero h1,
        Valuation.one_apply_of_ne_zero h2]))⟩
  let eVG : (ValueGroupWithZero k)ˣ ≃*o Γ :=
    { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm
      map_le_map_iff' := fun {a b} ↦ by
        rw [Subsingleton.elim a b]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ }
  let φ : k →+* 𝓀[k] := (IsLocalRing.residue 𝒪[k]).comp
    { toFun := fun x ↦ ⟨x, hmem x⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hφ_surj : Function.Surjective φ := fun ζ ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    exact ⟨x.1, rfl⟩
  let eRes : 𝓀[k] ≃+* k := (RingEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩).symm
  have hcard : Cardinal.mk k = max (Cardinal.mk Γ) (Cardinal.mk k) := by
    rw [Cardinal.mk_eq_one Γ,
      max_eq_right (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero k))]
  exact ⟨k, inferInstance, inferInstance, inferInstance, inferInstance,
    htame, ⟨eVG⟩, ⟨eRes⟩, hcard⟩

end TrivialCase

section HahnConstruction
variable {Γ : Type u} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {k : Type u} [Field k]

/-- Order-reversing monoid homomorphism from `WithTop (Additive Γᵒᵈ)` to `WithZero Γ`, sending
`⊤ ↦ 0` and `(a : Additive Γᵒᵈ) ↦ ofDual (toMul a)`. -/
private def toWithZero : WithTop (Additive Γᵒᵈ) → WithZero Γ
  | ⊤ => 0
  | (a : Additive Γᵒᵈ) => (OrderDual.ofDual (Additive.toMul a) : Γ)

private theorem toWithZero_add (a b : WithTop (Additive Γᵒᵈ)) :
    toWithZero (a + b) = toWithZero a * toWithZero b := by
  cases a with
  | top => simp [toWithZero]
  | coe x =>
    cases b with
    | top => simp [toWithZero]
    | coe y =>
      change toWithZero ((x + y : Additive Γᵒᵈ) : WithTop (Additive Γᵒᵈ)) = _
      simp [toWithZero, ← WithZero.coe_mul]

omit [CommGroup Γ] [IsOrderedMonoid Γ] in
private theorem toWithZero_le_iff (a b : WithTop (Additive Γᵒᵈ)) :
    toWithZero b ≤ toWithZero a ↔ a ≤ b := by
  cases a with
  | top =>
    cases b <;> simp [toWithZero]
  | coe x =>
    cases b with
    | top => simp [toWithZero]
    | coe y =>
      simp only [toWithZero, WithZero.coe_le_coe, WithTop.coe_le_coe]
      exact Iff.rfl

/-- Multiplicative valuation on `HahnSeries (Additive Γᵒᵈ) k` taking values in `WithZero Γ`,
obtained by reversing the order of `HahnSeries.orderTop`. -/
private noncomputable def hahnVal (Γ k : Type u) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] [Field k] : Valuation (HahnSeries (Additive Γᵒᵈ) k) (WithZero Γ) where
  toFun x := toWithZero x.orderTop
  map_zero' := by simp [toWithZero]
  map_one' := by rw [orderTop_one]; rfl
  map_mul' x y := by rw [orderTop_mul, toWithZero_add]
  map_add_le_max' x y := by
    rcases le_total x.orderTop y.orderTop with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [toWithZero_le_iff]
      exact (min_eq_left h).symm.le.trans min_orderTop_le_orderTop_add
    · refine le_trans ?_ (le_max_right _ _)
      rw [toWithZero_le_iff]
      exact (min_eq_right h).symm.le.trans min_orderTop_le_orderTop_add

private theorem hahnVal_single (γ : Γ) :
    hahnVal Γ k (single (Additive.ofMul (OrderDual.toDual γ)) (1 : k)) = (γ : WithZero Γ) := by
  change toWithZero (single _ (1 : k)).orderTop = _
  rw [orderTop_single (one_ne_zero : (1 : k) ≠ 0)]
  rfl

private theorem hahnVal_C_le_one (r : k) : hahnVal Γ k (HahnSeries.C r) ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · change toWithZero (single (0 : Additive Γᵒᵈ) r).orderTop ≤ 1
    rw [orderTop_single hr]
    exact le_rfl

private theorem hahnVal_sub_C_lt_one {x : HahnSeries (Additive Γᵒᵈ) k} (hx : hahnVal Γ k x ≤ 1) :
    hahnVal Γ k (x - HahnSeries.C (x.coeff 0)) < 1 := by
  have hx0 : (0 : WithTop (Additive Γᵒᵈ)) ≤ x.orderTop :=
    (toWithZero_le_iff (0 : WithTop (Additive Γᵒᵈ)) x.orderTop).mp hx
  set y := x - HahnSeries.C (x.coeff 0)
  by_cases hy : y = 0
  · rw [hy, map_zero]; exact zero_lt_one
  · have hy_ord : (0 : WithTop (Additive Γᵒᵈ)) < y.orderTop := by
      rw [← order_eq_orderTop_of_ne_zero hy, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      by_contra hle
      push Not at hle
      have hne : y.coeff y.order ≠ 0 := coeff_order_eq_zero.not.mpr hy
      have hy_coeff :
          y.coeff y.order = x.coeff y.order - (HahnSeries.C (x.coeff 0)).coeff y.order :=
        rfl
      rcases hle.eq_or_lt with heq | hlt
      · rw [hy_coeff, heq, C_apply, coeff_single_same, sub_self] at hne; exact hne rfl
      · have hxc : x.coeff y.order = 0 :=
          coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt).trans_le hx0)
        rw [hy_coeff, hxc, C_apply, coeff_single_of_ne hlt.ne, sub_self] at hne; exact hne rfl
    change toWithZero y.orderTop < toWithZero (0 : WithTop (Additive Γᵒᵈ))
    rw [lt_iff_not_ge, toWithZero_le_iff]
    exact hy_ord.not_ge

/-- The evaluation homomorphism `MvPolynomial Γ k →+* HahnSeries (Additive Γᵒᵈ) k` sending `C r`
to `HahnSeries.C r` and `X γ` to `single (ofMul (toDual γ)) 1`. -/
private noncomputable def hahnEval (Γ k : Type u) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] [Field k] : MvPolynomial Γ k →+* HahnSeries (Additive Γᵒᵈ) k :=
  MvPolynomial.eval₂Hom HahnSeries.C fun γ ↦ single (Additive.ofMul (OrderDual.toDual γ)) (1 : k)

/-- The subfield of `HahnSeries (Additive Γᵒᵈ) k` generated by `k` and `{t^γ | γ ∈ Γ}`. -/
private noncomputable def hahnSubfield (Γ k : Type u) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] [Field k] : Subfield (HahnSeries (Additive Γᵒᵈ) k) where
  carrier := {x | ∃ a b : MvPolynomial Γ k,
    hahnEval Γ k b ≠ 0 ∧ x = hahnEval Γ k a / hahnEval Γ k b}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * d + b * c, b * d, by simp [hb, hd], by simp [div_add_div _ _ hb hd]⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * c, b * d, by simp [hb, hd], by simp [div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    by_cases ha : hahnEval Γ k a = 0
    · rw [ha, zero_div, inv_zero]; exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨b, a, ha, by rw [inv_div]⟩

private theorem C_mem_hahnSubfield (r : k) : HahnSeries.C r ∈ hahnSubfield Γ k :=
  ⟨MvPolynomial.C r, 1, by simp, by simp [hahnEval]⟩

private theorem single_mem_hahnSubfield (γ : Γ) :
    single (Additive.ofMul (OrderDual.toDual γ)) (1 : k) ∈ hahnSubfield Γ k :=
  ⟨MvPolynomial.X γ, 1, by simp, by simp [hahnEval]⟩

/-- A nontrivial linearly ordered commutative group is infinite (`ℵ₀ ≤ #Γ`). -/
private theorem aleph0_le_mk_of_nontrivial [Nontrivial Γ] : ℵ₀ ≤ Cardinal.mk Γ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have ⟨a, ha⟩ : ∃ a : Γ, 1 < a := by
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨g⁻¹, Left.one_lt_inv_iff.mpr h⟩
    · exact ⟨g, h⟩
  have hmono : StrictMono (fun n : ℕ ↦ a ^ n) := strictMono_nat_of_lt_succ fun n ↦ by
    rw [pow_succ]; simpa using mul_lt_mul_right ha (a ^ n)
  exact Cardinal.infinite_iff.mp (Infinite.of_injective _ hmono.injective)

/-- Value-group isomorphism `(ValueGroupWithZero K)ˣ ≃*o (ValueGroupWithZero K₀)ˣ` for an
immediate valuative extension `K / K₀`. -/
private noncomputable def valueGroupIsoOfIsImmediate {A B : Type*} [Field A] [Field B]
    [Algebra A B] [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B]
    (himm : ValuativeExtension.IsImmediate A B) :
    (ValueGroupWithZero B)ˣ ≃*o (ValueGroupWithZero A)ˣ := by
  let f : (ValueGroupWithZero A)ˣ →* (ValueGroupWithZero B)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero A B).toMonoidHom
  have hmono : StrictMono f := fun a b h ↦
    ValuativeExtension.mapValueGroupWithZero_strictMono (A := A) (B := B) h
  have hsurj : Function.Surjective f := fun u ↦ by
    obtain ⟨γ, hγ⟩ := himm.1 u.1
    have hγ0 : γ ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hγ, h0, map_zero])
    exact ⟨Units.mk0 γ hγ0, Units.ext hγ⟩
  exact ({ toEquiv := Equiv.ofBijective f ⟨hmono.injective, hsurj⟩
           map_mul' := map_mul f
           map_le_map_iff' := fun {a b} ↦ hmono.le_iff_le } :
      (ValueGroupWithZero A)ˣ ≃*o (ValueGroupWithZero B)ˣ).symm

/-- Residue-field isomorphism `𝓀[B] ≃+* 𝓀[A]` for an immediate valuative extension `B / A`. -/
private noncomputable def residueFieldEquivOfIsImmediate {A B : Type*} [Field A] [Field B]
    [Algebra A B] [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B]
    (himm : ValuativeExtension.IsImmediate A B) : 𝓀[B] ≃+* 𝓀[A] :=
  (RingEquiv.ofBijective (algebraMap 𝓀[A] 𝓀[B])
    ⟨(algebraMap 𝓀[A] 𝓀[B]).injective, himm.2⟩).symm
end HahnConstruction

private theorem exists_base_valuedField_of_nontrivial (p : ℕ) [Fact p.Prime]
    (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] [Nontrivial Γ]
    (k : Type u) [Field k] [CharP k p] :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : ValuativeRel K₀) (_ : CharP K₀ p),
      Nonempty ((ValueGroupWithZero K₀)ˣ ≃*o Γ) ∧ Nonempty (𝓀[K₀] ≃+* k) ∧
      Cardinal.mk K₀ = max (Cardinal.mk Γ) (Cardinal.mk k) := by
  let K₀ := hahnSubfield Γ k
  let v₀ : Valuation K₀ (WithZero Γ) := (hahnVal Γ k).comap K₀.subtype
  let : ValuativeRel K₀ := ValuativeRel.ofValuation v₀
  have : v₀.Compatible := Valuation.Compatible.ofValuation v₀
  let C₀ : k →+* K₀ :=
    { toFun := fun r ↦ ⟨HahnSeries.C r, C_mem_hahnSubfield r⟩
      map_one' := Subtype.ext (map_one HahnSeries.C)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul HahnSeries.C _ _)
      map_zero' := Subtype.ext (map_zero HahnSeries.C)
      map_add' := fun _ _ ↦ Subtype.ext (map_add HahnSeries.C _ _) }
  have : CharP K₀ p := charP_of_injective_ringHom C₀.injective p
  let gen : Γ → K₀ := fun γ ↦
    ⟨single (Additive.ofMul (OrderDual.toDual γ)) (1 : k), single_mem_hahnSubfield γ⟩
  have hgen_val : ∀ γ : Γ, v₀ (gen γ) = (γ : WithZero Γ) := fun γ ↦ hahnVal_single γ
  have hgen_ne : ∀ γ : Γ, gen γ ≠ 0 := fun γ h0 ↦ by
    have := hgen_val γ; rw [h0, map_zero] at this; exact WithZero.coe_ne_zero this.symm
  let fromΓ : Γ → (ValueGroupWithZero K₀)ˣ := fun γ ↦
    Units.mk0 (valuation K₀ (gen γ)) ((Valuation.ne_zero_iff _).mpr (hgen_ne γ))
  have hfromΓ_le : ∀ {a b : Γ}, fromΓ a ≤ fromΓ b ↔ a ≤ b := fun {a b} ↦ by
    change valuation K₀ (gen a) ≤ valuation K₀ (gen b) ↔ a ≤ b
    rw [← (valuation K₀).vle_iff_le, v₀.vle_iff_le, hgen_val, hgen_val, WithZero.coe_le_coe]
  have hfromΓ_surj : Function.Surjective fromΓ := fun u ↦ by
    obtain ⟨x, hx⟩ := valuation_surjective (K := K₀) u.1
    have hx0 : v₀ x ≠ 0 := fun h0 ↦ u.ne_zero <| by
      rw [← hx, valuation_eq_zero_iff, v₀.vle_iff_le, map_zero]; exact le_of_eq h0
    obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.mp hx0
    refine ⟨γ, Units.ext ?_⟩
    change valuation K₀ (gen γ) = u.1; rw [← hx]
    have hv : v₀ (gen γ) = v₀ x := (hgen_val γ).trans hγ
    exact le_antisymm ((valuation K₀).vle_iff_le.mp (v₀.vle_iff_le.mpr hv.le))
      ((valuation K₀).vle_iff_le.mp (v₀.vle_iff_le.mpr hv.ge))
  have hfromΓ_inj : Function.Injective fromΓ := fun a b h ↦
    le_antisymm (hfromΓ_le.mp h.le) (hfromΓ_le.mp h.ge)
  let eVG₀ : (ValueGroupWithZero K₀)ˣ ≃*o Γ :=
    ({ toEquiv := Equiv.ofBijective fromΓ ⟨hfromΓ_inj, hfromΓ_surj⟩
       map_mul' := fun a b ↦ Units.ext <| by
         change valuation K₀ (gen (a * b)) = valuation K₀ (gen a) * valuation K₀ (gen b)
         rw [← map_mul]; congr 1; apply Subtype.ext
         change single (Additive.ofMul (OrderDual.toDual (a * b))) (1 : k) =
           single (Additive.ofMul (OrderDual.toDual a)) 1 *
             single (Additive.ofMul (OrderDual.toDual b)) 1
         rw [single_mul_single, mul_one]; rfl
       map_le_map_iff' := hfromΓ_le } : Γ ≃*o (ValueGroupWithZero K₀)ˣ).symm
  let C_int : k →+* 𝒪[K₀] :=
    { toFun := fun r ↦ ⟨C₀ r, by
        change valuation K₀ (C₀ r) ≤ 1
        rw [← map_one (valuation K₀), ← (valuation K₀).vle_iff_le, v₀.vle_iff_le, map_one]
        exact hahnVal_C_le_one r⟩
      map_one' := Subtype.ext (map_one C₀), map_mul' := fun _ _ ↦ Subtype.ext (map_mul C₀ _ _)
      map_zero' := Subtype.ext (map_zero C₀), map_add' := fun _ _ ↦ Subtype.ext (map_add C₀ _ _) }
  let toRes : k →+* 𝓀[K₀] := (IsLocalRing.residue 𝒪[K₀]).comp C_int
  have htoRes_surj : Function.Surjective toRes := fun ζ ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    refine ⟨x.1.1.coeff 0, ?_⟩
    change IsLocalRing.residue 𝒪[K₀] (C_int (x.1.1.coeff 0)) = IsLocalRing.residue 𝒪[K₀] x
    rw [← sub_eq_zero, ← (IsLocalRing.residue 𝒪[K₀]).map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr <| (IsLocalRing.mem_maximalIdeal _).mpr ?_
    have hx_le : hahnVal Γ k x.1.1 ≤ 1 := by
      have hx1 : valuation K₀ x.1 ≤ 1 := x.2
      rwa [← map_one (valuation K₀), ← (valuation K₀).vle_iff_le, v₀.vle_iff_le, map_one] at hx1
    have hlt : valuation K₀ (x.1 - C₀ (x.1.1.coeff 0)) < 1 := by
      rw [← map_one (valuation K₀), ← (valuation K₀).vlt_iff_lt, v₀.vlt_iff_lt, map_one]
      exact hahnVal_sub_C_lt_one hx_le
    have hlt' : valuation K₀ (C₀ (x.1.1.coeff 0) - x.1) < 1 := by
      rwa [← neg_sub, Valuation.map_neg]
    intro ⟨u, hu⟩
    have h1 : valuation K₀ (C₀ (x.1.1.coeff 0) - x.1) * valuation K₀ (u.inv : K₀) = 1 := by
      rw [← map_mul, show (C₀ (x.1.1.coeff 0) - x.1) * (u.inv : K₀) = 1 from
        congrArg Subtype.val (hu ▸ u.val_inv), map_one]
    have h2 := mul_le_of_le_one_right (a := valuation K₀ (C₀ (x.1.1.coeff 0) - x.1)) zero_le
      (show valuation K₀ (u.inv : K₀) ≤ 1 from u.inv.2)
    rw [h1] at h2; exact hlt'.not_ge h2
  let eRes₀ : 𝓀[K₀] ≃+* k := (RingEquiv.ofBijective toRes ⟨toRes.injective, htoRes_surj⟩).symm
  have hinfΓ : ℵ₀ ≤ Cardinal.mk Γ := aleph0_le_mk_of_nontrivial
  have hinfM : ℵ₀ ≤ max (Cardinal.mk Γ) (Cardinal.mk k) := hinfΓ.trans (le_max_left _ _)
  have hcard₀ : Cardinal.mk K₀ = max (Cardinal.mk Γ) (Cardinal.mk k) := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · classical
      let f : MvPolynomial Γ k × MvPolynomial Γ k → K₀ := fun p ↦
        if h : hahnEval Γ k p.2 = 0 then 0
        else ⟨hahnEval Γ k p.1 / hahnEval Γ k p.2, p.1, p.2, h, rfl⟩
      have hf_surj : Function.Surjective f := fun ⟨x, a, b, hb, hx⟩ ↦
        ⟨(a, b), by simp [f, hb, hx]⟩
      calc Cardinal.mk K₀ ≤ Cardinal.mk (MvPolynomial Γ k × MvPolynomial Γ k) :=
            Cardinal.mk_le_of_surjective hf_surj
        _ = Cardinal.mk (MvPolynomial Γ k) * Cardinal.mk (MvPolynomial Γ k) := by
            simp [Cardinal.mk_prod]
        _ ≤ max (Cardinal.mk Γ) (Cardinal.mk k) * max (Cardinal.mk Γ) (Cardinal.mk k) := by
            have hmv : Cardinal.mk (MvPolynomial Γ k) ≤ max (Cardinal.mk Γ) (Cardinal.mk k) :=
              (MvPolynomial.cardinalMk_le_max).trans <|
                sup_le (sup_le (le_max_right _ _) (le_max_left _ _)) hinfM
            exact mul_le_mul' hmv hmv
        _ = max (Cardinal.mk Γ) (Cardinal.mk k) := Cardinal.mul_eq_self hinfM
    · exact Cardinal.mk_le_of_injective (f := gen) fun a b h ↦ by
        have := congrArg v₀ h; rw [hgen_val, hgen_val] at this; exact WithZero.coe_injective this
    · exact Cardinal.mk_le_of_injective C₀.injective
  exact ⟨K₀, inferInstance, inferInstance, inferInstance, ⟨eVG₀⟩, ⟨eRes₀⟩, hcard₀⟩

private theorem exists_isTameField_of_base (p : ℕ) [hp : Fact p.Prime]
    (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (hΓ : ∀ γ : Γ, ∃ δ : Γ, δ ^ p = γ) (k : Type u) [Field k] [CharP k p] [PerfectField k]
    (K₀ : Type u) [Field K₀] [ValuativeRel K₀] [CharP K₀ p]
    (eVG₀ : (ValueGroupWithZero K₀)ˣ ≃*o Γ) (eRes₀ : 𝓀[K₀] ≃+* k)
    (hcard₀ : Cardinal.mk K₀ = max (Cardinal.mk Γ) (Cardinal.mk k))
    (hinfM : ℵ₀ ≤ max (Cardinal.mk Γ) (Cardinal.mk k)) :
    ∃ (K : Type u) (_ : Field K) (_ : ValuativeRel K) (_ : IsHenselian K) (_ : CharP K p),
      IsTameField K ∧ Nonempty ((ValueGroupWithZero K)ˣ ≃*o Γ) ∧ Nonempty (𝓀[K] ≃+* k) ∧
      Cardinal.mk K = max (Cardinal.mk Γ) (Cardinal.mk k) := by
  let H := Henselization K₀
  have hK₀H_imm : ValuativeExtension.IsImmediate K₀ H := Henselization.isImmediate K₀
  obtain ⟨W, hW⟩ := exists_maximal_isImmediate (K := H)
  let := absoluteValuativeRel H
  have : ValuativeExtension H (AlgebraicClosure H) := absoluteValuativeExtension H
  let := ValuativeRel.comap (algebraMap W (AlgebraicClosure H))
  have : ValuativeExtension H W := ValuativeExtension.valuativeExtension_of_intermediateField W
  have : IsHenselian W := IsHenselian.of_algebraic (K := H) (L := W)
  have hmaxW : IsAlgebraicallyMaximal W := isAlgebraicallyMaximal_of_maximal_isImmediate hW
  let : Algebra K₀ W := ((algebraMap H W).comp (algebraMap K₀ H)).toAlgebra
  have : IsScalarTower K₀ H W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP W p := charP_of_injective_algebraMap (algebraMap K₀ W).injective p
  let eVG : (ValueGroupWithZero W)ˣ ≃*o Γ :=
    ((valueGroupIsoOfIsImmediate hW.prop).trans (valueGroupIsoOfIsImmediate hK₀H_imm)).trans eVG₀
  let eRes : 𝓀[W] ≃+* k :=
    ((residueFieldEquivOfIsImmediate hW.prop).trans
      (residueFieldEquivOfIsImmediate hK₀H_imm)).trans eRes₀
  have : CharP 𝓀[W] p := charP_of_injective_ringHom eRes.symm.toRingHom.injective p
  have : ExpChar 𝓀[W] p := .prime hp.out
  have hdivW : ∀ γ : (ValueGroupWithZero W)ˣ,
      ∃ δ : (ValueGroupWithZero W)ˣ, δ ^ ringExpChar 𝓀[W] = γ := fun γ ↦ by
    obtain ⟨δ, hδ⟩ := hΓ (eVG γ)
    refine ⟨eVG.symm δ, ?_⟩
    rw [ringExpChar.eq 𝓀[W] p, ← map_pow eVG.symm, hδ, eVG.symm_apply_apply]
  have hperfW : PerfectField 𝓀[W] := PerfectField.of_ringEquiv eRes.symm
  have htameW : IsTameField W :=
    isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField hmaxW hdivW hperfW
  have hcardW : Cardinal.mk W = max (Cardinal.mk Γ) (Cardinal.mk k) := by
    have : Algebra.IsAlgebraic K₀ W := Algebra.IsAlgebraic.trans K₀ H W
    have : Module.IsTorsionFree K₀ W := DivisionSemiring.to_moduleIsTorsionFree
    refine le_antisymm ?_ (hcard₀ ▸ Cardinal.mk_le_of_injective (algebraMap K₀ W).injective)
    exact (Algebra.IsAlgebraic.cardinalMk_le_max K₀ W).trans (by rw [hcard₀, max_eq_left hinfM])
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
    htameW, ⟨eVG⟩, ⟨eRes⟩, hcardW⟩

/-- **Kuhlmann, Corollary 13.39**: for every prime `p`, every `p`-divisible linearly ordered
commutative group `Γ`, and every perfect field `k` of characteristic `p`, there exists a tame
field `(K, v)` of characteristic `p` with value group order-isomorphic to `Γ`, residue field
isomorphic to `k`, and cardinality `max #Γ #k`. -/
theorem exists_isTameField_with_valueGroup_residueField_card
    (p : ℕ) [hp : Fact p.Prime]
    (Γ : Type u) [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (hΓ : ∀ γ : Γ, ∃ δ : Γ, δ ^ p = γ)
    (k : Type u) [Field k] [CharP k p] [PerfectField k] :
    ∃ (K : Type u) (_ : Field K) (_ : ValuativeRel K) (_ : IsHenselian K) (_ : CharP K p),
      IsTameField K ∧
      Nonempty ((ValueGroupWithZero K)ˣ ≃*o Γ) ∧
      Nonempty (𝓀[K] ≃+* k) ∧
      Cardinal.mk K = max (Cardinal.mk Γ) (Cardinal.mk k) := by
  rcases subsingleton_or_nontrivial Γ with hsub | hnt
  · exact exists_isTameField_of_subsingleton p Γ k
  have hinfM : ℵ₀ ≤ max (Cardinal.mk Γ) (Cardinal.mk k) :=
    (aleph0_le_mk_of_nontrivial (Γ := Γ)).trans (le_max_left _ _)
  obtain ⟨K₀, _, _, _, ⟨eVG₀⟩, ⟨eRes₀⟩, hcard₀⟩ := exists_base_valuedField_of_nontrivial p Γ k
  exact exists_isTameField_of_base p Γ hΓ k K₀ eVG₀ eRes₀ hcard₀ hinfM

/-- **Kuhlmann, Corollary 13.39** (additive value group form): for every prime `p`, every
`p`-divisible linearly ordered additive commutative group `Γ`, and every perfect field `k` of
characteristic `p`, there exists a tame field `(K, v)` of characteristic `p` with
`Additive (ValueGroupWithZero K)ˣ ≃+o Γ`, `𝓀[K] ≃+* k`, and `#K = max #Γ #k`. -/
theorem exists_isTameField_with_addValueGroup_residueField_card
    (p : ℕ) [Fact p.Prime]
    (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (hΓ : ∀ γ : Γ, ∃ δ : Γ, p • δ = γ)
    (k : Type u) [Field k] [CharP k p] [PerfectField k] :
    ∃ (K : Type u) (_ : Field K) (_ : ValuativeRel K) (_ : IsHenselian K) (_ : CharP K p),
      IsTameField K ∧
      Nonempty (Additive (ValueGroupWithZero K)ˣ ≃+o Γ) ∧
      Nonempty (𝓀[K] ≃+* k) ∧
      Cardinal.mk K = max (Cardinal.mk Γ) (Cardinal.mk k) := by
  have hΓ' : ∀ γ : Multiplicative Γ, ∃ δ : Multiplicative Γ, δ ^ p = γ := fun γ ↦ by
    obtain ⟨δ, hδ⟩ := hΓ (Multiplicative.toAdd γ)
    exact ⟨Multiplicative.ofAdd δ, by rw [← ofAdd_nsmul, hδ]; rfl⟩
  obtain ⟨K, hF, hV, hH, hC, htame, ⟨eVG⟩, hRes, hcard⟩ :=
    exists_isTameField_with_valueGroup_residueField_card p (Multiplicative Γ) hΓ' k
  let eAdd : Additive (ValueGroupWithZero K)ˣ ≃+o Γ :=
    { toFun := fun x ↦ Multiplicative.toAdd (eVG (Additive.toMul x))
      invFun := fun y ↦ Additive.ofMul (eVG.symm (Multiplicative.ofAdd y))
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by
        change Multiplicative.toAdd (eVG (Additive.toMul x * Additive.toMul y)) = _
        rw [map_mul, toAdd_mul]
      map_le_map_iff' := fun {a b} ↦ eVG.map_le_map_iff' }
  exact ⟨K, hF, hV, hH, hC, htame, ⟨eAdd⟩, hRes, by simpa using hcard⟩
end ValuativeRel
