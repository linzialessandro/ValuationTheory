/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Kaplansky
public import ValuationTheory.Tame.KaplanskyRemarkDisjoint
public import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial

/-!
# A counterexample to the Kaplansky remark (Kuhlmann, §13.11)

Kuhlmann remarks that a valued field with no extension of degree `p` is a
Kaplansky field, where `p` is the residue characteristic exponent. The field
constructed here is perfect of characteristic `2`, carries the trivial
valuation, has no extension of degree `2`, and admits a finite separable
extension of degree `12`. The residue field therefore violates `(KAP3)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField ValuativeRel

noncomputable section

universe u

/-! ### Trivial valuations -/

variable {K : Type u} [Field K] [DecidableEq K]

/-- Equip a field with its trivial valuative relation. -/
@[instance_reducible]
def trivialValuativeRel : ValuativeRel K :=
  ValuativeRel.trivialRel

lemma valuation_eq_one_of_trivial
    [ValuativeRel K]
    [htriv : Fact ((inferInstance : ValuativeRel K) = ValuativeRel.trivialRel)]
    {x : K} (hx : x ≠ 0) : ValuativeRel.valuation K x = 1 := by
  have hrel : (inferInstance : ValuativeRel K) = ValuativeRel.trivialRel :=
    htriv.out
  have hle : ValuativeRel.valuation K x ≤ ValuativeRel.valuation K (1 : K) := by
    rw [← Valuation.vle_iff_le (v := ValuativeRel.valuation K)]
    have hvle : ValuativeRel.trivialRel.vle x (1 : K) := by
      change (if (1 : K) = 0 then x = 0 else True)
      simp
    rwa [← hrel] at hvle
  have hge : ValuativeRel.valuation K (1 : K) ≤ ValuativeRel.valuation K x := by
    rw [← Valuation.vle_iff_le (v := ValuativeRel.valuation K)]
    have hvle : ValuativeRel.trivialRel.vle (1 : K) x := by
      change (if x = 0 then (1 : K) = 0 else True)
      simp [hx]
    rwa [← hrel] at hvle
  simpa using le_antisymm hle hge

lemma integer_eq_univ_of_trivial
    [ValuativeRel K]
    [Fact ((inferInstance : ValuativeRel K) = ValuativeRel.trivialRel)]
    (x : K) : x ∈ 𝒪[K] := by
  change ValuativeRel.valuation K x ≤ 1
  by_cases hx : x = 0
  · simp [hx]
  · simp [valuation_eq_one_of_trivial hx]

lemma maximalIdeal_eq_bot_of_trivial
    [ValuativeRel K]
    [Fact ((inferInstance : ValuativeRel K) = ValuativeRel.trivialRel)] :
    IsLocalRing.maximalIdeal 𝒪[K] = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  have hx0 : (x : K) = 0 := by
    by_contra hne
    have : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hx
    have hunit : IsUnit x := by
      refine ⟨⟨x, ⟨(x : K)⁻¹, ?_⟩, ?_, ?_⟩, rfl⟩
      · change ValuativeRel.valuation K ((x : K)⁻¹) ≤ 1
        simp [valuation_eq_one_of_trivial (inv_ne_zero hne)]
      · ext; simp [hne]
      · ext; simp [hne]
    exact this hunit
  exact Subtype.ext hx0

/-- Residue field of a trivial valuation, identified with the base field.
(Kuhlmann, §13.11) -/
noncomputable def residueFieldEquivOfTrivial
    [ValuativeRel K]
    [Fact ((inferInstance : ValuativeRel K) = ValuativeRel.trivialRel)] :
    𝓀[K] ≃+* K :=
  (Ideal.quotEquivOfEq maximalIdeal_eq_bot_of_trivial).trans
    ((RingEquiv.quotientBot 𝒪[K]).trans
      { toFun := fun x ↦ (x : K)
        invFun := fun x ↦ ⟨x, integer_eq_univ_of_trivial x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })

lemma valueGroup_units_eq_one_of_trivial
    [ValuativeRel K]
    [Fact ((inferInstance : ValuativeRel K) = ValuativeRel.trivialRel)]
    (γ : (ValuativeRel.ValueGroupWithZero K)ˣ) : γ = 1 := by
  obtain ⟨r, s, hr⟩ :=
    ValuativeRel.exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
  have hr0 : (r : K) ≠ 0 := by
    intro h
    exact ValuativeRel.valuation_posSubmonoid_ne_zero r (by simp [h])
  have hs0 : (s : K) ≠ 0 := by
    intro h
    exact ValuativeRel.valuation_posSubmonoid_ne_zero s (by simp [h])
  apply Units.ext
  rw [← hr, valuation_eq_one_of_trivial hr0, valuation_eq_one_of_trivial hs0]
  simp

/-! ### The counterexample field -/

noncomputable instance : DecidableEq twoClosure := Classical.decEq _

noncomputable instance : ValuativeRel twoClosure := trivialValuativeRel

instance : Fact ((inferInstance : ValuativeRel twoClosure) =
    ValuativeRel.trivialRel) :=
  ⟨rfl⟩

noncomputable def residueField_twoClosure_equiv : 𝓀[twoClosure] ≃+* twoClosure :=
  residueFieldEquivOfTrivial

lemma charP_residueField_twoClosure : CharP 𝓀[twoClosure] 2 :=
  charP_of_injective_ringHom
    (f := residueField_twoClosure_equiv.symm.toRingHom)
    (RingEquiv.injective residueField_twoClosure_equiv.symm) 2

lemma ringExpChar_residueField_twoClosure :
    ringExpChar 𝓀[twoClosure] = 2 := by
  have : CharP 𝓀[twoClosure] 2 := charP_residueField_twoClosure
  have : ExpChar 𝓀[twoClosure] 2 := .prime Nat.prime_two
  exact ringExpChar.eq _ 2

lemma perfectField_residueField_twoClosure : PerfectField 𝓀[twoClosure] :=
  PerfectField.of_ringEquiv residueField_twoClosure_equiv.symm

/-- The degree-`12` extension of the `2`-closure obtained by adjoining the
`A₄` field. -/
noncomputable def kaplanskyCounterexampleExtension :
    IntermediateField twoClosure f4tAlgClosure :=
  IntermediateField.adjoin twoClosure (a4Field : Set f4tAlgClosure)

lemma finrank_kaplanskyCounterexampleExtension :
    Module.finrank twoClosure kaplanskyCounterexampleExtension = 12 :=
  finrank_adjoin_a4Field_twoClosure

instance : FiniteDimensional twoClosure kaplanskyCounterexampleExtension :=
  FiniteDimensional.of_finrank_pos (K := twoClosure)
    (V := kaplanskyCounterexampleExtension) (by
      rw [finrank_kaplanskyCounterexampleExtension]
      decide)

instance : Algebra.IsSeparable twoClosure kaplanskyCounterexampleExtension :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Algebra structure on the degree-`12` extension over the residue field,
transported along the trivial-valuation identification. -/
noncomputable instance :
    Algebra 𝓀[twoClosure] kaplanskyCounterexampleExtension :=
  RingHom.toAlgebra
    ((algebraMap twoClosure kaplanskyCounterexampleExtension).comp
      residueField_twoClosure_equiv.toRingHom)

noncomputable instance :
    Module 𝓀[twoClosure] kaplanskyCounterexampleExtension :=
  Algebra.toModule

lemma not_isKaplanskyField_twoClosure :
    ¬ ValuativeRel.IsKaplanskyField twoClosure := by
  intro hK
  have hp : ringExpChar 𝓀[twoClosure] = 2 :=
    ringExpChar_residueField_twoClosure
  have hkap3 := hK.2.2
  rcases hkap3 with h1 | hno
  · rw [hp] at h1
    exact (by decide : (2 : ℕ) ≠ 1) h1
  · -- Build the residue extension from the degree-12 field.
    let e := residueField_twoClosure_equiv
    let L := kaplanskyCounterexampleExtension
    have hL : L = kaplanskyCounterexampleExtension := rfl
    have hfin : Module.finrank 𝓀[twoClosure]
        kaplanskyCounterexampleExtension = 12 := by
      have hb : Module.finrank 𝓀[twoClosure]
          kaplanskyCounterexampleExtension =
          Module.finrank twoClosure kaplanskyCounterexampleExtension :=
        Algebra.finrank_eq_of_equiv_equiv e
          (RingEquiv.refl kaplanskyCounterexampleExtension) (by
            ext c
            rfl)
      rw [hb, finrank_kaplanskyCounterexampleExtension]
    have hsep : Algebra.IsSeparable 𝓀[twoClosure]
        kaplanskyCounterexampleExtension := by
      refine ⟨fun x ↦ ?_⟩
      have hx : IsSeparable twoClosure x :=
        Algebra.IsSeparable.isSeparable twoClosure x
      -- Separability transports across the residue-field isomorphism.
      have hmin : minpoly 𝓀[twoClosure] x =
          (minpoly twoClosure x).map e.symm.toRingHom := by
        refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
        · have hirr := minpoly.irreducible
            (Algebra.IsIntegral.isIntegral (R := twoClosure) x)
          have hmap :
              Polynomial.mapEquiv e.symm (minpoly twoClosure x) =
                (minpoly twoClosure x).map e.symm.toRingHom :=
            rfl
          rw [← hmap]
          exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm)).2 hirr
        · have hcomp' :
              (algebraMap 𝓀[twoClosure]
                  kaplanskyCounterexampleExtension).comp e.symm.toRingHom =
                algebraMap twoClosure kaplanskyCounterexampleExtension :=
            RingHom.ext fun c ↦ by
              change algebraMap twoClosure kaplanskyCounterexampleExtension
                  (e (e.symm c)) =
                algebraMap twoClosure kaplanskyCounterexampleExtension c
              rw [e.apply_symm_apply]
          rw [aeval_def, eval₂_map, hcomp']
          exact minpoly.aeval twoClosure x
        · exact (minpoly.monic
            (Algebra.IsIntegral.isIntegral x)).map _
      rw [IsSeparable, hmin]
      exact Polynomial.Separable.map hx
    have : FiniteDimensional 𝓀[twoClosure]
        kaplanskyCounterexampleExtension :=
      FiniteDimensional.of_finrank_pos
        (K := 𝓀[twoClosure]) (V := kaplanskyCounterexampleExtension) (by
          rw [hfin]
          decide)
    have hdvd : ringExpChar 𝓀[twoClosure] ∣
        Module.finrank 𝓀[twoClosure] kaplanskyCounterexampleExtension := by
      rw [hp, hfin]
      decide
    exact hno kaplanskyCounterexampleExtension hdvd

/-- The trivially valued `2`-closure has no extension of degree `2`.
(Kuhlmann, §13.11) -/
theorem twoClosure_forall_finrank_ne_two
    {L : Type} [Field L] [Algebra twoClosure L]
    [FiniteDimensional twoClosure L] :
    Module.finrank twoClosure L ≠ 2 :=
  fun h ↦ twoClosure_no_finrank_two h

/-- **Counterexample to the Kaplansky remark** (Kuhlmann, §13.11).
The trivially valued compositum of the finite Galois `2`-extensions of the
perfect closure of `𝔽₄(t)` has characteristic `2`, admits no field extension
of degree `2`, and is not a Kaplansky field. -/
theorem kaplanskyRemark_counterexample :
    CharP twoClosure 2 ∧
      (∀ (L : Type) [Field L] [Algebra twoClosure L]
        [FiniteDimensional twoClosure L],
        Module.finrank twoClosure L ≠ 2) ∧
      ¬ ValuativeRel.IsKaplanskyField twoClosure :=
  ⟨inferInstance, fun {_} _ _ _ ↦ twoClosure_forall_finrank_ne_two,
    not_isKaplanskyField_twoClosure⟩

end

end
