/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.TameQuotient
public import ValuationTheory.Ramification.ResidueSurjective

/-!
# Restriction of the ramification field to normal subextensions (Kuhlmann, Lemma 7.20)

Let `(L/K, v)` be a normal algebraic extension of valued fields (arbitrary degree, rank, and
characteristic, separable or inseparable), with ramification group `G^r` and ramification field `V`.

This file proves **Kuhlmann, Lemma 7.20**: for any normal intermediate field `E` of `L/K`,

* `ValuationSubring.map_restrictNormalHom_ramificationGroup` :
  `res_E(G^r(L/K)) = G^r(E/K)`;
* `ValuationSubring.ramificationField_inf_eq_lift`,
  `ValuativeRel.ramificationField_inf_eq_lift` :
  `V ⊓ E = IntermediateField.lift ((E/K)^r)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Lemma 7.20.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Helpers

/-- In a purely inseparable field extension `E/F`, any root of unity `ζ ∈ E` of order `m > 0`
coprime to `p = ringExpChar F` lies in the image of `algebraMap F E`. -/
private theorem exists_algebraMap_eq_of_pow_eq_one_of_isPurelyInseparable
    {F E : Type*} [Field F] [Field E] [Algebra F E] [IsPurelyInseparable F E]
    {ζ : E} {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m (ringExpChar F)) (hζ : ζ ^ m = 1) :
    ∃ a : F, algebraMap F E a = ζ := by
  let p := ringExpChar F
  obtain ⟨k, c, hc⟩ := IsPurelyInseparable.pow_mem F p ζ
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hζ
    exact zero_ne_one hζ
  have hcop_pow : Nat.Coprime m (p ^ k) := hcop.pow_right k
  have hbez : (m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℤ) * Nat.gcdB m (p ^ k) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (p ^ k)
    rw [hcop_pow.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact pow_ne_zero (p ^ k) hζ0 hc.symm
  let a : F := c ^ (Nat.gcdB m (p ^ k))
  refine ⟨a, ?_⟩
  rw [map_zpow₀, hc]
  have h1 : ζ ^ ((m : ℤ) * Nat.gcdA m (p ^ k)) = 1 := by
    rw [zpow_mul, zpow_natCast, hζ, one_zpow]
  have h2 : (ζ ^ (p ^ k)) ^ Nat.gcdB m (p ^ k) = ζ ^ ((p ^ k : ℤ) * Nat.gcdB m (p ^ k)) := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  rw [h2]
  calc ζ ^ ((p ^ k : ℤ) * Nat.gcdB m (p ^ k))
      = 1 * ζ ^ ((p ^ k : ℤ) * Nat.gcdB m (p ^ k)) := (one_mul _).symm
    _ = ζ ^ ((m : ℤ) * Nat.gcdA m (p ^ k)) * ζ ^ ((p ^ k : ℤ) * Nat.gcdB m (p ^ k)) := by rw [h1]
    _ = ζ ^ ((m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℤ) * Nat.gcdB m (p ^ k)) :=
          (zpow_add₀ hζ0 _ _).symm
    _ = ζ := by rw [hbez, zpow_one]

/-- Valuation-1 elements of `Lˣ` map to `1` under `ramificationPairingHom`. -/
private theorem ramificationPairingHom_eq_one_of_valuation_eq_one
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel L]
    (σ : (ValuativeRel.valuation L).valuationSubring.inertiaGroup K)
    (u : Lˣ) (hu : ValuativeRel.valuation L u.1 = 1) :
    ValuationSubring.ramificationPairingHom K
      (ValuativeRel.valuation L).valuationSubring σ u = 1 := by
  let B := (ValuativeRel.valuation L).valuationSubring
  apply Units.ext
  change IsLocalRing.residue B ⟨σ.1 u.1 / u.1, _⟩ = 1
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
  have huB : u.1 ∈ B := by change ValuativeRel.valuation L u.1 ≤ 1; rw [hu]
  have hnu : σ.1 u.1 - u.1 ∈ B.nonunits := (ValuationSubring.mem_inertiaGroup_iff.mp σ.2) u.1 huB
  have hsub : σ.1 u.1 / u.1 - 1 = (σ.1 u.1 - u.1) * u.1⁻¹ := by field_simp
  change σ.1 u.1 / u.1 - 1 ∈ B.nonunits
  rw [hsub, ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one, map_mul]
  exact mul_lt_one_of_lt_of_le
    (ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu)
    (by rw [map_inv₀, hu, inv_one])

/-- Helper comparing `ramificationPairingVHom` with the residue of `τ(b) / b` in `𝓀[L]`. -/
private theorem algebraMap_ramificationPairingVHom_apply
    {E L : Type*} [Field E] [Field L] [Algebra E L] [Normal E L]
    [ValuativeRel E] [ValuativeRel L] [ValuativeExtension E L]
    (τV :
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))
        ≃ₐ[ValuativeRel.inertiaField E (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L)))
    (τ : (ValuativeRel.valuation L).valuationSubring.inertiaGroup E)
    (hτ : ∀ x : IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L)),
        τ.1 x.1 = (τV x).1)
    (bVT : (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L)))ˣ) :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField E (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField E (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) :=
      valuativeExtension_extendScalars _
    haveI : ValuativeExtension (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) L :=
      ValuativeExtension.of_comap _ L
    algebraMap 𝓀[IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))] 𝓀[L]
      (ramificationPairingVHom (K := E) (L := L) τV
        (unitsValuationQuotMap _ _ bVT) :
        𝓀[IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))]) =
      (residueFieldEquivOfValuativeRel L)
        (ValuationSubring.ramificationPairingHom E
          (ValuativeRel.valuation L).valuationSubring τ
          (Units.map (algebraMap _ L).toMonoidHom bVT) :
          IsLocalRing.ResidueField (ValuativeRel.valuation L).valuationSubring) := by
  let T_E := ValuativeRel.inertiaField E (L := L)
  let VT_E := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))
  let := ValuativeRel.comap (algebraMap T_E L)
  let := ValuativeRel.comap (algebraMap VT_E L)
  have : ValuativeExtension T_E VT_E := valuativeExtension_extendScalars _
  have : ValuativeExtension VT_E L := ValuativeExtension.of_comap VT_E L
  have hτV_mem : τV ∈ (ValuativeRel.valuation VT_E).valuationSubring.inertiaGroup T_E :=
    mem_inertiaGroup_of_eq_top
      (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := E) (L := L)) τV
  have h1 : (ramificationPairingVHom (K := E) (L := L) τV
      (unitsValuationQuotMap T_E VT_E bVT) : 𝓀[VT_E]) =
      (inertiaPairingHom T_E VT_E ⟨τV, hτV_mem⟩
        (unitsValuationQuotMap T_E VT_E bVT) : 𝓀[VT_E]) := rfl
  rw [h1]
  have h2 : (inertiaPairingHom T_E VT_E ⟨τV, hτV_mem⟩
        (unitsValuationQuotMap T_E VT_E bVT) : 𝓀[VT_E]) =
      (residueFieldEquivOfValuativeRel VT_E)
        (ValuationSubring.ramificationPairingHom T_E
          (ValuativeRel.valuation VT_E).valuationSubring ⟨τV, hτV_mem⟩ bVT :
          IsLocalRing.ResidueField (ValuativeRel.valuation VT_E).valuationSubring) :=
    inertiaPairingHom_apply_valuation T_E VT_E ⟨τV, hτV_mem⟩ bVT
  rw [h2]
  have hτ_b : τ.1 (bVT.1 : L) = (τV bVT.1).1 := hτ bVT.1
  change IsLocalRing.residue (ValuativeRel.valuation L).integer
      ⟨((τV bVT.1 / bVT.1 : VT_E) : L), _⟩ =
    IsLocalRing.residue (ValuativeRel.valuation L).integer
      ⟨τ.1 (bVT.1 : L) / (bVT.1 : L), _⟩
  congr 1
  apply Subtype.ext
  change (τV bVT.1).1 / (bVT.1 : L) = τ.1 (bVT.1 : L) / (bVT.1 : L)
  rw [hτ_b]

/-- Any character `χ : Q →* Eˣ` from a `p'`-group into a purely inseparable extension `E/F`
(with `p = ringExpChar F`) factors through `Fˣ`. -/
private theorem exists_lift_char_of_isPurelyInseparable
    {Q F E : Type*} [Group Q] [Field F] [Field E] [Algebra F E] [IsPurelyInseparable F E]
    (hQ : ValuativeRel.IsPPrimeGroup (ringExpChar F) Q) (χ : Q →* Eˣ) :
    ∃ χF : Q →* Fˣ, ∀ q, algebraMap F E (χF q : F) = (χ q : E) := by
  have hmem : ∀ q : Q, ∃ z : Fˣ, algebraMap F E (z : F) = (χ q : E) := by
    intro q
    obtain ⟨m, hm_pos, hm_cop, hm_pow⟩ := hQ q
    have hζm : (χ q : E) ^ m = 1 := by
      have h1 : (χ q) ^ m = 1 := by rw [← map_pow, hm_pow, map_one]
      exact congrArg Units.val h1
    obtain ⟨a, ha⟩ :=
      exists_algebraMap_eq_of_pow_eq_one_of_isPurelyInseparable hm_pos hm_cop hζm
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero] at ha; exact (χ q).ne_zero ha.symm
    exact ⟨Units.mk0 a ha0, ha⟩
  have hex : ∃ f : Q → Fˣ, ∀ q, algebraMap F E (f q : F) = (χ q : E) :=
    ⟨fun q ↦ (hmem q).choose, fun q ↦ (hmem q).choose_spec⟩
  obtain ⟨f, hf⟩ := hex
  refine ⟨{
    toFun := f
    map_one' := Units.ext <| (algebraMap F E).injective <| by
      rw [hf 1, map_one, Units.val_one, Units.val_one, map_one]
    map_mul' := fun q₁ q₂ ↦ Units.ext <| (algebraMap F E).injective <| by
      rw [hf (q₁ * q₂), map_mul, Units.val_mul, Units.val_mul, map_mul, hf q₁, hf q₂] },
    hf⟩

/-- Explicit ring isomorphism `𝓀[V_E] ≃+* 𝓀[VT_E]` commuting with the inclusions into `𝓀[L]`. -/
private noncomputable def residueFieldEquivRamificationExtendScalars
    {E L : Type*} [Field E] [Field L] [Algebra E L] [Normal E L] [ValuativeRel L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField E (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) L)
    𝓀[ValuativeRel.ramificationField E (L := L)] ≃+*
      𝓀[IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))] :=
  let V_E := ValuativeRel.ramificationField E (L := L)
  let VT_E := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))
  let := ValuativeRel.comap (algebraMap V_E L)
  let := ValuativeRel.comap (algebraMap VT_E L)
  let eInt : (ValuativeRel.valuation V_E).integer ≃+* (ValuativeRel.valuation VT_E).integer :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.1.2⟩, by
        change ValuativeRel.valuation VT_E ⟨x.1.1, x.1.2⟩ ≤ 1
        rw [← map_one (ValuativeRel.valuation VT_E), ← (ValuativeRel.valuation VT_E).vle_iff_le,
          ValuativeRel.comap_vle_iff]
        have hx : ValuativeRel.valuation V_E x.1 ≤ 1 := x.2
        rw [← map_one (ValuativeRel.valuation V_E), ← (ValuativeRel.valuation V_E).vle_iff_le,
          ValuativeRel.comap_vle_iff] at hx
        exact hx⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.1.2⟩, by
        change ValuativeRel.valuation V_E ⟨x.1.1, x.1.2⟩ ≤ 1
        rw [← map_one (ValuativeRel.valuation V_E), ← (ValuativeRel.valuation V_E).vle_iff_le,
          ValuativeRel.comap_vle_iff]
        have hx : ValuativeRel.valuation VT_E x.1 ≤ 1 := x.2
        rw [← map_one (ValuativeRel.valuation VT_E), ← (ValuativeRel.valuation VT_E).vle_iff_le,
          ValuativeRel.comap_vle_iff] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  haveI : IsLocalHom eInt.toRingHom :=
    ⟨fun _ hx ↦ by simpa [eInt] using hx.map eInt.symm.toRingHom⟩
  IsLocalRing.ResidueField.mapEquiv eInt

private theorem algebraMap_residueFieldEquivRamificationExtendScalars
    {E L : Type*} [Field E] [Field L] [Algebra E L] [Normal E L] [ValuativeRel L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField E (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField E (L := L)) L :=
      ValuativeExtension.of_comap _ L
    haveI : ValuativeExtension (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))) L :=
      ValuativeExtension.of_comap _ L
    ∀ x : 𝓀[ValuativeRel.ramificationField E (L := L)],
      algebraMap _ 𝓀[L] (residueFieldEquivRamificationExtendScalars (E := E) (L := L) x) =
        algebraMap _ 𝓀[L] x := by
  let V_E := ValuativeRel.ramificationField E (L := L)
  let VT_E := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))
  let := ValuativeRel.comap (algebraMap V_E L)
  let := ValuativeRel.comap (algebraMap VT_E L)
  have : ValuativeExtension V_E L := ValuativeExtension.of_comap _ L
  have : ValuativeExtension VT_E L := ValuativeExtension.of_comap _ L
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rfl

/-- Part 1 of Lemma 7.20: given `σ ∈ G^i(L/K)` whose restriction to `E` lies in `G^r(E/K)`,
produce `τE ∈ G^i(L/E)` whose ramification pairing agrees with `σ` on units of `V_E`. -/
private theorem exists_inertiaGroup_matching_on_ramificationField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]
    (E : IntermediateField K L) [Normal K E]
    (σ : (ValuativeRel.valuation L).valuationSubring.inertiaGroup K)
    (hρ : AlgEquiv.restrictNormalHom E σ.1 ∈
      ((ValuativeRel.valuation L).valuationSubring.comap (algebraMap E L)).ramificationGroup K) :
    ∃ τE : (ValuativeRel.valuation L).valuationSubring.inertiaGroup E,
      ∀ b : (ValuativeRel.ramificationField E (L := L))ˣ,
        ValuationSubring.ramificationPairingHom K (ValuativeRel.valuation L).valuationSubring σ
            (Units.map (algebraMap _ L).toMonoidHom b) =
          ValuationSubring.ramificationPairingHom E (ValuativeRel.valuation L).valuationSubring τE
            (Units.map (algebraMap _ L).toMonoidHom b) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let := ValuativeRel.comap (algebraMap E L)
  have hEL : ValuativeExtension E L := ValuativeExtension.of_comap E L
  let T_E := ValuativeRel.inertiaField E (L := L)
  let V_E := ValuativeRel.ramificationField E (L := L)
  let VT_E := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := E) (L := L))
  let := ValuativeRel.comap (algebraMap T_E L)
  let := ValuativeRel.comap (algebraMap V_E L)
  let := ValuativeRel.comap (algebraMap VT_E L)
  have hTE_L : ValuativeExtension T_E L := ValuativeExtension.of_comap T_E L
  have hVE_L : ValuativeExtension V_E L := ValuativeExtension.of_comap V_E L
  have hVTE_L : ValuativeExtension VT_E L := ValuativeExtension.of_comap VT_E L
  have hE_TE : ValuativeExtension E T_E := valuativeExtension_of_intermediateField _
  have hTE_VTE : ValuativeExtension T_E VT_E := valuativeExtension_extendScalars _
  let eResL : (IsLocalRing.ResidueField B)ˣ ≃* 𝓀[L]ˣ :=
    Units.mapEquiv (residueFieldEquivOfValuativeRel L).toMulEquiv
  let ψσ : Lˣ →* 𝓀[L]ˣ :=
    eResL.toMonoidHom.comp (ValuationSubring.ramificationPairingHom K B σ)
  have hψσ_val1 : ∀ u : Lˣ, ValuativeRel.valuation L u.1 = 1 → ψσ u = 1 := fun u hu ↦ by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _ eResL.injective]
    exact ramificationPairingHom_eq_one_of_valuation_eq_one σ u hu
  have hψσ_E : ∀ c : Eˣ, ψσ (Units.map (algebraMap E L).toMonoidHom c) = 1 := by
    intro c
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _ eResL.injective]
    apply Units.ext
    change IsLocalRing.residue B ⟨σ.1 (c.1 : L) / (c.1 : L), _⟩ = 1
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    have hρc : (AlgEquiv.restrictNormalHom E σ.1) c.1 / c.1 - 1 ∈
        (B.comap (algebraMap E L)).nonunits :=
      (ValuationSubring.mem_ramificationGroup_iff.mp hρ) c.1 c.ne_zero
    have hcomm : ((AlgEquiv.restrictNormalHom E σ.1) c.1 : L) = σ.1 (c.1 : L) :=
      AlgEquiv.restrictNormal_commutes σ.1 E c.1
    change σ.1 (c.1 : L) / (c.1 : L) - 1 ∈ B.nonunits
    rw [← hcomm, ValuationSubring.mem_nonunits_iff_or]
    rw [ValuationSubring.mem_nonunits_iff_or] at hρc
    rcases hρc with h0 | hinv
    · exact Or.inl (by
        have h := congrArg (algebraMap E L) h0
        simpa [map_sub, map_div₀] using h)
    · refine Or.inr fun hmem ↦ hinv ?_
      change (algebraMap E L) (((AlgEquiv.restrictNormalHom E σ.1) c.1 / c.1 - 1)⁻¹) ∈ B
      simpa [map_inv₀, map_sub, map_div₀] using hmem
  have hψσ_TE : ∀ t : T_Eˣ, ψσ (Units.map (algebraMap T_E L).toMonoidHom t) = 1 := by
    intro t
    obtain ⟨γE, hγE⟩ := mapValueGroupWithZero_inertiaField_surjective
      (K := E) (L := L) (ValuativeRel.valuation T_E t.1)
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := E) γE
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; rw [← hc, map_zero] at hγE
      exact (Valuation.ne_zero_iff _).mpr t.ne_zero hγE.symm
    let cE : Eˣ := Units.mk0 c hc0
    let cL : Lˣ := Units.map (algebraMap E L).toMonoidHom cE
    let tL : Lˣ := Units.map (algebraMap T_E L).toMonoidHom t
    have hval_eq : ValuativeRel.valuation L tL.1 = ValuativeRel.valuation L cL.1 := by
      change ValuativeRel.valuation L (algebraMap T_E L t.1) =
        ValuativeRel.valuation L (algebraMap E L c)
      rw [← mapValueGroupWithZero_valuation (A := T_E) (B := L),
        ← mapValueGroupWithZero_valuation (A := E) (B := L), hc, ← hγE]
      exact congrArg (fun f : _ →*₀ _ ↦ f γE)
        (mapValueGroupWithZero_comp (K := E) (F := T_E) (L := L))
    have hrat_val : ValuativeRel.valuation L ((tL * cL⁻¹ : Lˣ) : L) = 1 := by
      change ValuativeRel.valuation L (tL.1 * cL.1⁻¹) = 1
      rw [map_mul, map_inv₀, hval_eq,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr cL.ne_zero)]
    have hmul : tL = (tL * cL⁻¹) * cL := by simp
    rw [show Units.map (algebraMap T_E L).toMonoidHom t = tL from rfl, hmul, map_mul,
      hψσ_val1 _ hrat_val, hψσ_E cE, mul_one]
  let qMap := unitsValuationQuotMap T_E VT_E
  have hqSurj := unitsValuationQuotMap_surjective T_E VT_E
  let eQ : (VT_Eˣ ⧸ qMap.ker) ≃* valueGroupQuotient T_E VT_E :=
    QuotientGroup.quotientKerEquivOfSurjective qMap hqSurj
  let ψV : VT_Eˣ →* 𝓀[L]ˣ := ψσ.comp (Units.map (algebraMap VT_E L).toMonoidHom)
  have hker_le : qMap.ker ≤ ψV.ker := by
    intro a ha
    have ha' : (QuotientGroup.mk
        (Units.mk0 (ValuativeRel.valuation VT_E a.1) ((Valuation.ne_zero_iff _).mpr a.ne_zero)) :
        valueGroupQuotient T_E VT_E) = 1 := ha
    rw [QuotientGroup.eq_one_iff] at ha'
    obtain ⟨uT, huT⟩ := ha'
    obtain ⟨t, ht⟩ := ValuativeRel.valuation_surjective (K := T_E) uT.1
    have ht0 : t ≠ 0 := by rintro rfl; rw [map_zero] at ht; exact uT.ne_zero ht.symm
    let tU : T_Eˣ := Units.mk0 t ht0
    let aL : Lˣ := Units.map (algebraMap VT_E L).toMonoidHom a
    let tL : Lˣ := Units.map (algebraMap T_E L).toMonoidHom tU
    have hval_eq : ValuativeRel.valuation L aL.1 = ValuativeRel.valuation L tL.1 := by
      have h1 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero VT_E)ˣ ↦
        mapValueGroupWithZero VT_E L z.1) huT
      change mapValueGroupWithZero VT_E L (mapValueGroupWithZero T_E VT_E uT.1) =
        mapValueGroupWithZero VT_E L (ValuativeRel.valuation VT_E a.1) at h1
      have hcomp : mapValueGroupWithZero VT_E L (mapValueGroupWithZero T_E VT_E uT.1) =
          mapValueGroupWithZero T_E L uT.1 :=
        congrArg (fun f : _ →*₀ _ ↦ f uT.1)
          (mapValueGroupWithZero_comp (K := T_E) (F := VT_E) (L := L))
      rw [hcomp, ← ht, mapValueGroupWithZero_valuation (A := T_E) (B := L),
        mapValueGroupWithZero_valuation (A := VT_E) (B := L)] at h1
      exact h1.symm
    have hrat_val : ValuativeRel.valuation L ((aL * tL⁻¹ : Lˣ) : L) = 1 := by
      change ValuativeRel.valuation L (aL.1 * tL.1⁻¹) = 1
      rw [map_mul, map_inv₀, hval_eq,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr tL.ne_zero)]
    rw [MonoidHom.mem_ker]
    change ψσ aL = 1
    rw [show aL = (aL * tL⁻¹) * tL by simp, map_mul, hψσ_val1 _ hrat_val, hψσ_TE tU, mul_one]
  let χL : valueGroupQuotient T_E VT_E →* 𝓀[L]ˣ :=
    (QuotientGroup.lift qMap.ker ψV hker_le).comp eQ.symm.toMonoidHom
  have hχL_apply : ∀ x : VT_Eˣ, χL (qMap x) = ψV x := fun x ↦
    congrArg (QuotientGroup.lift qMap.ker ψV hker_le) (eQ.symm_apply_apply (QuotientGroup.mk x))
  have hpi_res : IsPurelyInseparable 𝓀[V_E] 𝓀[L] :=
    isPurelyInseparable_residueField_ramificationField (K := E) (L := L)
  have hvp' : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[V_E]) (valueGroupQuotient T_E VT_E) := by
    have hE_VE : ValuativeExtension E V_E := valuativeExtension_of_intermediateField _
    have hcharVE : ringExpChar 𝓀[V_E] = ringExpChar 𝓀[E] := by
      have : ExpChar 𝓀[V_E] (ringExpChar 𝓀[E]) :=
        expChar_of_injective_ringHom (algebraMap 𝓀[E] 𝓀[V_E]).injective (ringExpChar 𝓀[E])
      exact ringExpChar.eq 𝓀[V_E] (ringExpChar 𝓀[E])
    rw [hcharVE]
    exact isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField (K := E) (L := L)
  obtain ⟨χV₀, hχV₀⟩ :=
    @exists_lift_char_of_isPurelyInseparable _ 𝓀[V_E] 𝓀[L] _ _ _ _ hpi_res hvp' χL
  let eResV := residueFieldEquivRamificationExtendScalars (E := E) (L := L)
  let χV : valueGroupQuotient T_E VT_E →* 𝓀[VT_E]ˣ :=
    (Units.map eResV.toRingHom.toMonoidHom).comp χV₀
  have hχV_spec : ∀ q, algebraMap 𝓀[VT_E] 𝓀[L] (χV q : 𝓀[VT_E]) = (χL q : 𝓀[L]) := fun q ↦ by
    change algebraMap 𝓀[VT_E] 𝓀[L] (eResV (χV₀ q : 𝓀[V_E])) = (χL q : 𝓀[L])
    rw [algebraMap_residueFieldEquivRamificationExtendScalars (E := E) (L := L), hχV₀ q]
  obtain ⟨τV, hτV⟩ := ramificationPairingVHom_surjective (K := E) (L := L) χV
  obtain ⟨τE, hτE⟩ := exists_mem_inertiaGroup_restrictNormal_eq (K := E) (L := L) τV
  refine ⟨τE, fun b ↦ ?_⟩
  apply eResL.injective
  apply Units.ext
  let bVT : VT_Eˣ := Units.mk0 ⟨b.1.1, b.1.2⟩
    (fun h0 ↦ b.ne_zero (Subtype.ext (congrArg Subtype.val h0)))
  have hb_eq : Units.map (algebraMap V_E L).toMonoidHom b =
      Units.map (algebraMap VT_E L).toMonoidHom bVT := Units.ext rfl
  have hq_b : eResL (ValuationSubring.ramificationPairingHom K B σ
      (Units.map (algebraMap VT_E L).toMonoidHom bVT)) = χL (qMap bVT) := (hχL_apply bVT).symm
  have hσ_val : (eResL (ValuationSubring.ramificationPairingHom K B σ
      (Units.map (algebraMap VT_E L).toMonoidHom bVT)) : 𝓀[L]) =
      algebraMap 𝓀[VT_E] 𝓀[L] (χV (qMap bVT) : 𝓀[VT_E]) :=
    (congrArg Units.val hq_b).trans (hχV_spec (qMap bVT)).symm
  have hτV_q : (ramificationPairingVHom (K := E) (L := L) τV (qMap bVT) : 𝓀[VT_E]) =
      (χV (qMap bVT) : 𝓀[VT_E]) :=
    congrArg (fun f ↦ (f (qMap bVT) : 𝓀[VT_E])) hτV
  have hstep1 : algebraMap 𝓀[VT_E] 𝓀[L] (χV (qMap bVT) : 𝓀[VT_E]) =
      (eResL (ValuationSubring.ramificationPairingHom E B τE
        (Units.map (algebraMap VT_E L).toMonoidHom bVT)) : 𝓀[L]) :=
    (congrArg (algebraMap 𝓀[VT_E] 𝓀[L]) hτV_q.symm).trans
      (algebraMap_ramificationPairingVHom_apply (E := E) (L := L) τV τE hτE bVT)
  rw [hb_eq]
  exact hσ_val.trans hstep1

/-- Part 2 of Lemma 7.20: if `σ ∈ G^i(L/K)` and `τE ∈ G^i(L/E)` have equal ramification pairing
on `V_Eˣ`, then `σ * τ⁻¹ ∈ G^r(L/K)`. -/
private theorem mul_inv_mem_ramificationGroup_of_eq_on_ramificationField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]
    (E : IntermediateField K L)
    (σ : (ValuativeRel.valuation L).valuationSubring.inertiaGroup K)
    (τE : (ValuativeRel.valuation L).valuationSubring.inertiaGroup E)
    (heq : ∀ b : (ValuativeRel.ramificationField E (L := L))ˣ,
      ValuationSubring.ramificationPairingHom K (ValuativeRel.valuation L).valuationSubring σ
          (Units.map (algebraMap _ L).toMonoidHom b) =
        ValuationSubring.ramificationPairingHom E (ValuativeRel.valuation L).valuationSubring τE
          (Units.map (algebraMap _ L).toMonoidHom b)) :
    σ.1 * (τE.1.restrictScalars K)⁻¹ ∈
      (ValuativeRel.valuation L).valuationSubring.ramificationGroup K := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let := ValuativeRel.comap (algebraMap E L)
  have hEL : ValuativeExtension E L := ValuativeExtension.of_comap E L
  let V_E := ValuativeRel.ramificationField E (L := L)
  let := ValuativeRel.comap (algebraMap V_E L)
  have hVE_L : ValuativeExtension V_E L := ValuativeExtension.of_comap V_E L
  let τ : L ≃ₐ[K] L := τE.1.restrictScalars K
  have hτ_i : τ ∈ B.inertiaGroup K := by
    rw [ValuationSubring.mem_inertiaGroup_iff]
    intro x hx
    exact (ValuationSubring.mem_inertiaGroup_iff.mp τE.2) x hx
  have hst_i : σ.1 * τ⁻¹ ∈ B.inertiaGroup K := mul_mem σ.2 (inv_mem hτ_i)
  change (⟨σ.1 * τ⁻¹, hst_i⟩ : B.inertiaGroup K).1 ∈ B.ramificationGroup K
  rw [← Subgroup.mem_subgroupOf (K := B.inertiaGroup K),
    ← ValuationSubring.ker_ramificationPairingHom B, MonoidHom.mem_ker]
  refine MonoidHom.ext fun a ↦ ?_
  have h1 : ValuationSubring.ramificationPairingHom K B ⟨σ.1 * τ⁻¹, hst_i⟩ a =
      ValuationSubring.ramificationPairingHom K B σ a *
      (ValuationSubring.ramificationPairingHom K B ⟨τ, hτ_i⟩ a)⁻¹ := by
    have hmul : (⟨σ.1 * τ⁻¹, hst_i⟩ : B.inertiaGroup K) =
        σ * (⟨τ, hτ_i⟩ : B.inertiaGroup K)⁻¹ := rfl
    rw [hmul, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply]
  rw [h1, MonoidHom.one_apply, mul_inv_eq_one]
  let eResL : (IsLocalRing.ResidueField B)ˣ ≃* 𝓀[L]ˣ :=
    Units.mapEquiv (residueFieldEquivOfValuativeRel L).toMulEquiv
  apply eResL.injective
  let p := ringExpChar 𝓀[E]
  have hExpL : ExpChar 𝓀[L] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[E] 𝓀[L]).injective p
  have hvLp : IsPGroup p ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V_E L) :=
    isPGroup_valueGroupQuotient_ramificationField (K := E) (L := L)
  let γa : (ValuativeRel.ValueGroupWithZero L)ˣ :=
    Units.mk0 (ValuativeRel.valuation L a.1) ((Valuation.ne_zero_iff _).mpr a.ne_zero)
  obtain ⟨k, hk⟩ := hvLp (QuotientGroup.mk γa)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  obtain ⟨uV, huV⟩ := hk
  obtain ⟨b, hb⟩ := ValuativeRel.valuation_surjective (K := V_E) uV.1
  have hb0 : b ≠ 0 := by rintro rfl; rw [map_zero] at hb; exact uV.ne_zero hb.symm
  let bU : V_Eˣ := Units.mk0 b hb0
  let bL : Lˣ := Units.map (algebraMap V_E L).toMonoidHom bU
  have hval_b : ValuativeRel.valuation L bL.1 = ValuativeRel.valuation L (a.1 ^ p ^ k) := by
    have h2 := congrArg Units.val huV
    change mapValueGroupWithZero V_E L uV.1 = (ValuativeRel.valuation L a.1) ^ p ^ k at h2
    rw [← hb, mapValueGroupWithZero_valuation, ← map_pow] at h2
    exact h2
  rw [← mul_inv_eq_one]
  apply eq_one_of_pow_expChar_pow_eq_one p (n := k)
  rw [mul_pow, inv_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, mul_inv_eq_one]
  let r : Lˣ := a ^ p ^ k * bL⁻¹
  have hr_val : ValuativeRel.valuation L r.1 = 1 := by
    change ValuativeRel.valuation L (a.1 ^ p ^ k * bL.1⁻¹) = 1
    rw [map_mul, map_inv₀, hval_b,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ a.ne_zero))]
  have hσ_r : ValuationSubring.ramificationPairingHom K B σ r = 1 :=
    ramificationPairingHom_eq_one_of_valuation_eq_one σ r hr_val
  have hτ_r : ValuationSubring.ramificationPairingHom K B ⟨τ, hτ_i⟩ r = 1 :=
    ramificationPairingHom_eq_one_of_valuation_eq_one ⟨τ, hτ_i⟩ r hr_val
  have hmul_ab : a ^ p ^ k = r * bL := by simp [r]
  have hσ_split : ValuationSubring.ramificationPairingHom K B σ (a ^ p ^ k) =
      ValuationSubring.ramificationPairingHom K B σ bL := by
    rw [hmul_ab, map_mul, hσ_r, one_mul]
  have hτ_split : ValuationSubring.ramificationPairingHom K B ⟨τ, hτ_i⟩ (a ^ p ^ k) =
      ValuationSubring.ramificationPairingHom K B ⟨τ, hτ_i⟩ bL := by
    rw [hmul_ab, map_mul, hτ_r, one_mul]
  rw [hσ_split, hτ_split]
  congr 1
  exact heq bU

/-- Core of **Kuhlmann, Lemma 7.20** for a given `ValuativeRel L`. -/
private theorem map_restrictNormalHom_ramificationGroup_of_valuativeRel
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E)
        ((ValuativeRel.valuation L).valuationSubring.ramificationGroup K) =
      ((ValuativeRel.valuation L).valuationSubring.comap (algebraMap E L)).ramificationGroup K := by
  let B := (ValuativeRel.valuation L).valuationSubring
  apply le_antisymm (ValuationSubring.map_restrictNormalHom_ramificationGroup_le B E)
  intro ρ hρ
  have hρ_i : ρ ∈ (B.comap (algebraMap E L)).inertiaGroup K :=
    ValuationSubring.ramificationGroup_le_inertiaGroup _ hρ
  obtain ⟨σ, hσ_i, hσ_res⟩ :=
    (ValuationSubring.map_restrictNormalHom_inertiaGroup B E).ge hρ_i
  obtain ⟨τE, hτE⟩ :=
    exists_inertiaGroup_matching_on_ramificationField E ⟨σ, hσ_i⟩ (hσ_res.symm ▸ hρ)
  have hτ_res : AlgEquiv.restrictNormalHom E (τE.1.restrictScalars K) = 1 := by
    ext x
    have hrc := AlgEquiv.restrictNormal_commutes (τE.1.restrictScalars K) E x
    change ((AlgEquiv.restrictNormalHom E (τE.1.restrictScalars K)) x : L) = τE.1 x.1 at hrc
    exact hrc.trans (τE.1.commutes x)
  exact ⟨σ * (τE.1.restrictScalars K)⁻¹,
    mul_inv_mem_ramificationGroup_of_eq_on_ramificationField E ⟨σ, hσ_i⟩ τE hτE,
    by rw [map_mul, map_inv, hσ_res, hτ_res, inv_one, mul_one]⟩

end Helpers

end ValuativeExtension

namespace ValuationSubring

section Lemma720

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Lemma 7.20** (group form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, restriction `Gal(L/K) → Gal(E/K)` maps `B.ramificationGroup K` onto
`(B.comap (algebraMap E L)).ramificationGroup K`. -/
theorem map_restrictNormalHom_ramificationGroup (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E) (B.ramificationGroup K) =
      (B.comap (algebraMap E L)).ramificationGroup K := by
  let := ValuativeRel.ofValuation B.valuation
  have hBL : (ValuativeRel.valuation L).valuationSubring = B :=
    ValuativeRel.valuationSubring_ofValuation B
  have h := ValuativeExtension.map_restrictNormalHom_ramificationGroup_of_valuativeRel
    (K := K) (L := L) E
  rwa [hBL] at h

/-- **Kuhlmann, Lemma 7.20** (field form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, `B.ramificationField K ⊓ E` equals the lift of
`(B.comap (algebraMap E L)).ramificationField K`. -/
theorem ramificationField_inf_eq_lift (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    B.ramificationField K ⊓ E =
      IntermediateField.lift ((B.comap (algebraMap E L)).ramificationField K) := by
  apply le_antisymm _ (lift_ramificationField_le_inf B E)
  intro x ⟨hxV, hxE⟩
  change x ∈ B.ramificationField K at hxV
  rw [IntermediateField.mem_lift (⟨x, hxE⟩ : E), mem_ramificationField_iff]
  rw [mem_ramificationField_iff] at hxV
  refine ⟨fun ρ hρ ↦ ?_, (map_mem_separableClosure_iff E.val).mp hxV.2⟩
  obtain ⟨σ, hσ, rfl⟩ := (map_restrictNormalHom_ramificationGroup B E).ge hρ
  apply Subtype.ext
  have hcomm := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
  change ((AlgEquiv.restrictNormalHom E σ) ⟨x, hxE⟩ : L) = σ x at hcomm
  exact hcomm.trans (hxV.1 σ hσ)

end Lemma720

end ValuationSubring

namespace ValuativeRel

/-- **Kuhlmann, Lemma 7.20** (`ValuativeRel` form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, intersecting the ramification field of `L/K` with `E` yields the
ramification field of `E/K` for the restricted valuative relation. -/
theorem ramificationField_inf_eq_lift {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel L] (E : IntermediateField K L) [Normal K E] :
    ramificationField K (L := L) ⊓ E =
      IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); ramificationField K (L := E)) := by
  let := ValuativeRel.comap (algebraMap E L)
  change (valuation L).valuationSubring.ramificationField K ⊓ E =
    IntermediateField.lift ((valuation E).valuationSubring.ramificationField K)
  rw [valuationSubring_comap]
  exact ValuationSubring.ramificationField_inf_eq_lift (valuation L).valuationSubring E

end ValuativeRel
