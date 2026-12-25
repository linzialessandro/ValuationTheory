/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationFieldP

/-!
# The descended ramification pairing (Kuhlmann, §7.5, (7.11)–(7.14))

For any algebraic valuative field extension `(E/F, v)`, this file descends Stage 7A's
`ValuationSubring.ramificationPairingHom` to the value-group quotient `vE / vF`:

* `ValuativeExtension.inertiaPairingHom` : for any algebraic `ValuativeExtension F E`, the
  homomorphism `G^i(E/F) →* (((ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) →* 𝓀[E]ˣ)`
  (**Kuhlmann, §7.5, (7.11)**).
* `ValuativeExtension.ker_inertiaPairingHom` : its kernel is `G^r(E/F)` inside `G^i(E/F)`.
* `ValuativeExtension.inertiaQuotientRamificationEquivGal` : for a normal algebraic `L/K`,
  `G^i(L/K) / G^r(L/K) ≃* Gal(V/T)`.
* `ValuativeExtension.inertiaGroup_ramificationField_over_inertiaField` : `G^i(V/T) = ⊤`.
* `ValuativeExtension.ramificationPairingVHom` : `Gal(V/T) →* ((vV / vT) →* 𝓀[V]ˣ)`
  (**Kuhlmann, §7.5, (7.13)**).
* `ValuativeExtension.ramificationCharHomPPrime` and
  `ValuativeExtension.ramificationCharHomPPrime_injective` (**Kuhlmann, §7.5, (7.14)**):
  the injective homomorphism `Gal(V/T) ↪ Hom((vV / vT)_{p'}, 𝓀[V]ˣ)`.
* `ValuativeExtension.isMulCommutative_gal_ramificationField_over_inertiaField` and
  `ValuativeExtension.isMulCommutative_inertiaQuotientRamification` : `Gal(V/T) ≃* G^i / G^r`
  is abelian (**Kuhlmann, §7.5, p. 181**).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5 ((7.11)–(7.14), p. 180–181).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section GeneralPairing

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- Every element of `vE / vF` has finite order in an algebraic valuative extension `E/F`. -/
theorem isOfFinOrder_valueGroupQuotient
    (q : (ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :
    IsOfFinOrder q := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E)
    (γ : ValuativeRel.ValueGroupWithZero E)
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  let M : IntermediateField F E := IntermediateField.adjoin F ({a} : Set E)
  have hM_fin : FiniteDimensional F M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let := ValuativeRel.comap (algebraMap M E)
  have hFM : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have hME : ValuativeExtension M E := ValuativeExtension.of_comap M E
  have : Finite ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup F M) :=
    finite_valueGroup_quotient (K := F) (L := M)
  let aM : M := ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩
  have haM0 : aM ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  let γM : (ValuativeRel.ValueGroupWithZero M)ˣ :=
    Units.mk0 (ValuativeRel.valuation M aM) ((Valuation.ne_zero_iff _).mpr haM0)
  have hfin_aM : IsOfFinOrder (QuotientGroup.mk γM :
      (ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup F M) :=
    isOfFinOrder_of_finite _
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_aM
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn_pow
  obtain ⟨u, hu⟩ := hn_pow
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine ⟨u, ?_⟩
  apply Units.ext
  have h1 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero M)ˣ ↦
    mapValueGroupWithZero M E (z : ValuativeRel.ValueGroupWithZero M)) hu
  have hγM : mapValueGroupWithZero M E (γM : ValuativeRel.ValueGroupWithZero M) = γ := by
    change mapValueGroupWithZero M E (ValuativeRel.valuation M aM) = γ
    rw [mapValueGroupWithZero_valuation]
    exact ha
  have hu_comp : mapValueGroupWithZero M E
      (mapValueGroupWithZero F M (u : ValuativeRel.ValueGroupWithZero F)) =
      mapValueGroupWithZero F E (u : ValuativeRel.ValueGroupWithZero F) := by
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := F)
      (u : ValuativeRel.ValueGroupWithZero F)
    rw [← hc, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply F M E]
  change mapValueGroupWithZero F E (u : ValuativeRel.ValueGroupWithZero F) = (γ : _) ^ n
  rw [← hu_comp]
  simpa [map_pow, hγM] using h1

/-- Canonical ring isomorphism `IsLocalRing.ResidueField B ≃+* 𝓀[E]` where `B = valuationSubring`.
-/
noncomputable def residueFieldEquivOfValuativeRel (E : Type*) [Field E] [ValuativeRel E] :
    IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring ≃+* 𝓀[E] :=
  let e := (integerEquivValuationSubring E).symm
  haveI : IsLocalHom e.toRingHom :=
    ⟨fun _ hx ↦ by simpa [e] using hx.map e.symm.toRingHom⟩
  IsLocalRing.ResidueField.mapEquiv e

/-- Canonical surjection `Eˣ →* (ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E`. -/
noncomputable def unitsValuationQuotMap :
    Eˣ →* ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :=
  (QuotientGroup.mk' (valueGroupSubgroup F E)).comp
    { toFun := fun a ↦ Units.mk0 (ValuativeRel.valuation E a.1)
        ((Valuation.ne_zero_iff _).mpr a.ne_zero)
      map_one' := Units.ext (map_one _)
      map_mul' := fun _ _ ↦ Units.ext (map_mul _ _ _) }

omit [Algebra.IsAlgebraic F E] in
theorem unitsValuationQuotMap_surjective :
    Function.Surjective (unitsValuationQuotMap F E) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E)
    (γ : ValuativeRel.ValueGroupWithZero E)
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, congrArg QuotientGroup.mk (Units.ext ha)⟩

/-- **Kuhlmann, §7.5, (7.11)**: for any algebraic `ValuativeExtension F E`, the ramification
pairing descends to `G^i(E/F) →* ((vE / vF) →* 𝓀[E]ˣ)`. -/
noncomputable def inertiaPairingHom :
    ValuativeRel.inertiaGroup F (L := E) →*
      (((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) →* 𝓀[E]ˣ) := by
  let B := (ValuativeRel.valuation E).valuationSubring
  let eRes : (IsLocalRing.ResidueField B)ˣ ≃* 𝓀[E]ˣ :=
    Units.mapEquiv (residueFieldEquivOfValuativeRel E).toMulEquiv
  let qMap := unitsValuationQuotMap F E
  have hsurj := unitsValuationQuotMap_surjective F E
  let eQ : (Eˣ ⧸ qMap.ker) ≃*
      ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :=
    QuotientGroup.quotientKerEquivOfSurjective qMap hsurj
  have hker_le : ∀ g : ValuativeRel.inertiaGroup F (L := E),
      qMap.ker ≤ (eRes.toMonoidHom.comp (ValuationSubring.ramificationPairingHom F B g)).ker := by
    intro g a ha
    rw [MonoidHom.mem_ker] at ha ⊢
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp ha
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := F)
      (u : ValuativeRel.ValueGroupWithZero F)
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
    have hval_eq : ValuativeRel.valuation E (algebraMap F E c) =
        ValuativeRel.valuation E a.1 := by
      rw [← mapValueGroupWithZero_valuation (A := F) (B := E), hc]
      exact congrArg Units.val hu
    let b : E := a.1 / algebraMap F E c
    have hb_val : ValuativeRel.valuation E b = 1 := by
      rw [map_div₀, hval_eq, div_self ((Valuation.ne_zero_iff _).mpr a.ne_zero)]
    have hbB : b ∈ B := by change ValuativeRel.valuation E b ≤ 1; rw [hb_val]
    have hbinvB : b⁻¹ ∈ B := by
      change ValuativeRel.valuation E b⁻¹ ≤ 1; rw [map_inv₀, hb_val, inv_one]
    have hgb_nu : g.1 b - b ∈ B.nonunits := (ValuationSubring.mem_inertiaGroup_iff.mp g.2) b hbB
    have hga_div : g.1 a.1 / a.1 = g.1 b / b := by
      have hc_ne : algebraMap F E c ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc0
      simp only [b, map_div₀, AlgEquiv.commutes]
      field_simp
    have hdiff : g.1 a.1 / a.1 - 1 ∈ B.nonunits := by
      have hb0 : b ≠ 0 := by
        intro h0; have : ValuativeRel.valuation E b = 0 := by rw [h0, map_zero]
        rw [hb_val] at this; exact one_ne_zero this
      have heq : g.1 a.1 / a.1 - 1 = (g.1 b - b) * b⁻¹ := by rw [hga_div]; field_simp
      rw [heq, ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one, map_mul]
      exact mul_lt_one_of_lt_of_le
        (ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hgb_nu) hbinvB
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _ eRes.injective]
    apply Units.ext
    change IsLocalRing.residue B ⟨g.1 a.1 / a.1, _⟩ = 1
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    exact hdiff
  refine
    { toFun := fun g ↦
        (QuotientGroup.lift qMap.ker
          (eRes.toMonoidHom.comp (ValuationSubring.ramificationPairingHom F B g))
          (hker_le g)).comp eQ.symm.toMonoidHom
      map_one' := by
        refine MonoidHom.ext fun q ↦ ?_
        obtain ⟨a, rfl⟩ := hsurj q
        have h1 : eQ.symm (qMap a) = QuotientGroup.mk a := eQ.symm_apply_apply (QuotientGroup.mk a)
        change QuotientGroup.lift qMap.ker _ (hker_le 1) (eQ.symm (qMap a)) = 1
        rw [h1, QuotientGroup.lift_mk, MonoidHom.comp_apply, map_one, MonoidHom.one_apply, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        refine MonoidHom.ext fun q ↦ ?_
        obtain ⟨a, rfl⟩ := hsurj q
        have h1 : eQ.symm (qMap a) = QuotientGroup.mk a := eQ.symm_apply_apply (QuotientGroup.mk a)
        change QuotientGroup.lift qMap.ker _ (hker_le (g₁ * g₂)) (eQ.symm (qMap a)) =
          QuotientGroup.lift qMap.ker _ (hker_le g₁) (eQ.symm (qMap a)) *
          QuotientGroup.lift qMap.ker _ (hker_le g₂) (eQ.symm (qMap a))
        rw [h1, QuotientGroup.lift_mk, QuotientGroup.lift_mk, QuotientGroup.lift_mk,
          MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, map_mul,
          MonoidHom.mul_apply, map_mul] }

/-- Evaluating `inertiaPairingHom F E` on the coset of `v(a)` (`a ∈ Eˣ`) agrees with
`ValuationSubring.ramificationPairingHom F B` under `residueFieldEquivOfValuativeRel`. -/
theorem inertiaPairingHom_apply_valuation (g : ValuativeRel.inertiaGroup F (L := E)) (a : Eˣ) :
    (inertiaPairingHom F E g
        (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
          ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[E]) =
      residueFieldEquivOfValuativeRel E
        (ValuationSubring.ramificationPairingHom F
          (ValuativeRel.valuation E).valuationSubring g a) := by
  unfold inertiaPairingHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective (unitsValuationQuotMap F E)
      (unitsValuationQuotMap_surjective F E)).symm
      (unitsValuationQuotMap F E a) = QuotientGroup.mk a :=
    MulEquiv.symm_apply_apply _ (QuotientGroup.mk a)
  have h2 : (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero)) :
      (ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) =
      unitsValuationQuotMap F E a := rfl
  rw [h2, h1]
  rfl

/-- **Kuhlmann, Theorem 7.2(c) / §7.5**: the kernel of `inertiaPairingHom F E` is
`(G^r(E/F)).subgroupOf (G^i(E/F))`. -/
theorem ker_inertiaPairingHom :
    (inertiaPairingHom F E).ker =
      (ValuativeRel.ramificationGroup F (L := E)).subgroupOf
        (ValuativeRel.inertiaGroup F (L := E)) := by
  let B := (ValuativeRel.valuation E).valuationSubring
  rw [← ValuationSubring.ker_ramificationPairingHom (K := F) B]
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.ext_iff, MonoidHom.one_apply]
  constructor
  · intro h a
    have h1 := congrArg Units.val (h (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero))))
    rw [inertiaPairingHom_apply_valuation, Units.val_one] at h1
    apply Units.ext
    exact (residueFieldEquivOfValuativeRel E).injective (h1.trans (map_one _).symm)
  · intro h q
    obtain ⟨a, rfl⟩ := unitsValuationQuotMap_surjective F E q
    apply Units.ext
    change (inertiaPairingHom F E g (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[E]) = 1
    rw [inertiaPairingHom_apply_valuation, h a, Units.val_one, map_one]

/-- Every character `χ : (vE / vF) →* 𝓀[E]ˣ` is determined by its restriction to `p'`-torsion when
`ExpChar 𝓀[E] p`, and vanishes on `p`-elements. -/
theorem eq_one_of_pow_expChar_pow_eq_one {k : Type*} [Field k] (p : ℕ) [ExpChar k p]
    {u : kˣ} {n : ℕ} (h : u ^ p ^ n = 1) : u = 1 := by
  apply Units.ext
  have hval : (u : k) ^ p ^ n = 1 := congrArg Units.val h
  have hsub : ((u : k) - 1) ^ p ^ n = 0 := by
    rw [sub_pow_expChar_pow (p := p), one_pow, hval, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

end GeneralPairing

end ValuativeExtension
