/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Maximal
public import ValuationTheory.Tame.PurelyWildConverse

/-!
# Tame fields (Kuhlmann, §13.9)

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable (K) in
/-- A henselian valued field `(K, v)` is a **tame field** if `K̃ / K` is a tame extension
(Kuhlmann, §13.9). -/
def IsTameField : Prop :=
  IsTame K (⊤ : IntermediateField K K̃)

variable (K) in
/-- A henselian valued field `(K, v)` is **separably tame** if `K^sep / K` is a tame extension
(Kuhlmann, §13.9). -/
def IsSeparablyTameField : Prop :=
  IsTame K (separableClosure K K̃)

variable (K) in
/-- A henselian valued field `(K, v)` is **purely wild** if `K̃ / K` is a purely wild extension
(Kuhlmann, §13.9). -/
def IsPurelyWildField : Prop :=
  IsPurelyWild K (⊤ : IntermediateField K K̃)

/-- **Kuhlmann, Lemma 13.33**: a henselian valued field `K` is a tame field if and only if
`K^r = K̃`. -/
theorem isTameField_iff_absoluteRamificationField_eq_top :
    IsTameField K ↔ absoluteRamificationField K = ⊤ := by
  rw [IsTameField, isTame_iff_le_absoluteRamificationField, top_le_iff]

/-- Every algebraic extension `L / K` of a tame field `K` is a tame extension
(Kuhlmann, Lemma 13.33). -/
theorem IsTameField.isTame (hK : IsTameField K) (L : IntermediateField K K̃) :
    IsTame K L :=
  hK.of_le le_top

/-- **Kuhlmann, Lemma 13.33**: every algebraic extension `L` of a tame field `K` (equipped with
the unique extension of the valuation) is a tame field. -/
theorem IsTameField.intermediateField (hK : IsTameField K) (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    IsTameField L := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  rw [isTameField_iff_absoluteRamificationField_eq_top]
  have hKr : absoluteRamificationField K = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hK
  have hram_top : ∀ y : K̃, y ∈ ramificationField L (L := K̃) := by
    have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
    rw [hKr, sup_top_eq] at hram
    intro y
    change y ∈ (ramificationField L (L := K̃)).restrictScalars K
    rw [hram]
    trivial
  have : Algebra.IsAlgebraic L K̃ := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L K̃ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[L] K̃ := IsAlgClosure.equiv L (AlgebraicClosure L) K̃
  have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel L := by
    let w : extensions L (AlgebraicClosure L) :=
      ⟨ValuativeRel.comap e.toRingHom, by
        let := ValuativeRel.comap e.toRingHom
        exact ⟨fun a b ↦ by
          rw [ValuativeRel.comap_vle_iff]
          change e (algebraMap L (AlgebraicClosure L) a) ≤ᵥ
              e (algebraMap L (AlgebraicClosure L) b) ↔ _
          rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian L w).symm
  rw [eq_top_iff]
  intro x _
  let := absoluteValuativeRel L
  change x ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff]
  have hy : e x ∈ (valuation K̃).valuationSubring.ramificationField L := hram_top (e x)
  rw [ValuationSubring.mem_ramificationField_iff] at hy
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · let τ : K̃ ≃ₐ[L] K̃ := (e.symm.trans σ).trans e
    have hτ : τ ∈ (valuation K̃).valuationSubring.ramificationGroup L := by
      rw [ValuationSubring.mem_ramificationGroup_iff]
      intro z hz
      set a : AlgebraicClosure L := e.symm z
      have ha : a ≠ 0 := by
        intro h0
        exact hz (by simpa [a] using congrArg e h0)
      have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hσ) a ha
      have hlt : valuation (AlgebraicClosure L) (σ a / a - 1) < 1 :=
        mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu
      rw [mem_nonunits_valuationSubring_iff_valuation_lt_one,
        ← map_one (valuation K̃), ← not_le, ← (valuation K̃).vle_iff_le]
      have hdiv : τ z / z - 1 = e (σ a / a - 1) := by
        simp [τ, a, map_sub, map_div₀, map_one]
      rw [hdiv]
      rw [← map_one (valuation (AlgebraicClosure L)), ← not_le,
        ← (valuation (AlgebraicClosure L)).vle_iff_le] at hlt
      change ¬ (absoluteValuativeRel L).vle 1 (σ a / a - 1) at hlt
      rw [← hcomap, ValuativeRel.comap_vle_iff, map_one] at hlt
      exact hlt
    have hfix : τ (e x) = e x := hy.1 τ hτ
    exact e.injective (by simpa [τ] using hfix)
  · rw [IsSeparable, ← minpoly.algEquiv_eq e x]
    exact hy.2

/-- **Kuhlmann, Lemma 13.35** (defectless part): every tame field is defectless.
(Henselianity is the standing `[IsHenselian K]` hypothesis on `IsTameField`.) -/
theorem IsTameField.isDefectless (hK : IsTameField K) : IsDefectless K :=
  ⟨fun L _ ↦ (hK L le_top inferInstance).2.2⟩

/-- **Kuhlmann, Lemma 13.35** (perfect part): every tame field is perfect.
(Henselianity is the standing `[IsHenselian K]` hypothesis on `IsTameField`.) -/
theorem IsTameField.perfectField (hK : IsTameField K) : PerfectField K := by
  have hKr : absoluteRamificationField K = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hK
  refine ⟨fun {f} hf ↦ ?_⟩
  have hdeg : (f.map (algebraMap K K̃)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K K̃).injective]
    exact fun h0 ↦ hf.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap K K̃)) hdeg
  have hsep : IsSeparable K α := by
    let := absoluteValuativeRel K
    have hmem : α ∈ (valuation K̃).valuationSubring.ramificationField K := by
      change α ∈ absoluteRamificationField K
      rw [hKr]
      trivial
    exact (ValuationSubring.mem_ramificationField_iff.mp hmem).2
  have hα' : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hα
  have hdvd : minpoly K α ∣ f := minpoly.dvd K α hα'
  have hmin_irred : Irreducible (minpoly K α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  rcases hdvd with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hu | ⟨u, rfl⟩
  · exact (hmin_irred.not_isUnit hu).elim
  · exact hsep.of_dvd ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

/-- **Kuhlmann, Lemma 13.34**: every henselian valued field of residue characteristic `0` is a
tame field. (The extension half of Lemma 13.34 is `isTame_of_charZero_residueField`.) -/
theorem isTameField_of_charZero_residueField [CharZero 𝓀[K]] : IsTameField K :=
  isTame_of_charZero_residueField (⊤ : IntermediateField K K̃)

/-- **Kuhlmann, Lemma 13.33**: a henselian valued field `K` is separably tame if and only if
`K^r = K^sep`. -/
theorem isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure :
    IsSeparablyTameField K ↔ absoluteRamificationField K = separableClosure K K̃ := by
  rw [IsSeparablyTameField, isTame_iff_le_absoluteRamificationField]
  exact ⟨fun h ↦ le_antisymm (absoluteRamificationField_le_separableClosure K) h,
    fun h ↦ h.ge⟩

/-- **Kuhlmann, Lemma 13.33**: a henselian valued field `K` is purely wild if and only if
`K^r = K`. -/
theorem isPurelyWildField_iff_absoluteRamificationField_eq_bot :
    IsPurelyWildField K ↔ absoluteRamificationField K = ⊥ := by
  rw [IsPurelyWildField, isPurelyWild_iff_inf_absoluteRamificationField_eq_bot, top_inf_eq]

/-- **Kuhlmann, Corollary 13.36**: every algebraic extension of a tame field is a defectless
field. -/
theorem IsTameField.isDefectless_intermediateField (hK : IsTameField K)
    (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    IsDefectless L := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  exact (hK.intermediateField L).isDefectless

private theorem mem_absoluteRamificationField_iff_apply_mem
    (L : IntermediateField K K̃) (e : AlgebraicClosure L ≃ₐ[L] K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    ∀ x : AlgebraicClosure L,
      x ∈ absoluteRamificationField L ↔ e x ∈ ramificationField L (L := K̃) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel L := by
    let w : extensions L (AlgebraicClosure L) :=
      ⟨ValuativeRel.comap e.toRingHom, by
        let := ValuativeRel.comap e.toRingHom
        exact ⟨fun a b ↦ by
          rw [ValuativeRel.comap_vle_iff]
          change e (algebraMap L (AlgebraicClosure L) a) ≤ᵥ
              e (algebraMap L (AlgebraicClosure L) b) ↔ _
          rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian L w).symm
  let := absoluteValuativeRel L
  have hlt_iff : ∀ u : AlgebraicClosure L,
      valuation (AlgebraicClosure L) u < 1 ↔ valuation K̃ (e u) < 1 := by
    intro u
    rw [← map_one (valuation (AlgebraicClosure L)), ← not_le,
      ← (valuation (AlgebraicClosure L)).vle_iff_le,
      ← map_one (valuation K̃), ← not_le, ← (valuation K̃).vle_iff_le]
    change ¬ (absoluteValuativeRel L).vle 1 u ↔ _
    rw [← hcomap, ValuativeRel.comap_vle_iff, map_one]
    rfl
  intro x
  change x ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L ↔
    e x ∈ (valuation K̃).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff, ValuationSubring.mem_ramificationField_iff]
  constructor
  · intro hx
    refine ⟨fun τ hτ ↦ ?_, ?_⟩
    · let σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := (e.trans τ).trans e.symm
      have hσ : σ ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationGroup L := by
        rw [ValuationSubring.mem_ramificationGroup_iff]
        intro a ha
        have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (by simpa using h0))
        have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hτ) (e a) hea
        rw [mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnu ⊢
        rw [hlt_iff]
        have hdiv : e (σ a / a - 1) = τ (e a) / e a - 1 := by
          simp [σ, map_sub, map_div₀, map_one]
        rwa [hdiv]
      have hfix : σ x = x := hx.1 σ hσ
      simpa [σ] using congrArg e hfix
    · rw [IsSeparable, minpoly.algEquiv_eq e x]
      exact hx.2
  · intro hy
    refine ⟨fun σ hσ ↦ ?_, ?_⟩
    · let τ : K̃ ≃ₐ[L] K̃ := (e.symm.trans σ).trans e
      have hτ : τ ∈ (valuation K̃).valuationSubring.ramificationGroup L := by
        rw [ValuationSubring.mem_ramificationGroup_iff]
        intro z hz
        set a : AlgebraicClosure L := e.symm z
        have ha : a ≠ 0 := fun h0 ↦ hz (by simpa [a] using congrArg e h0)
        have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hσ) a ha
        rw [mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnu ⊢
        have hdiv : τ z / z - 1 = e (σ a / a - 1) := by
          simp [τ, a, map_sub, map_div₀, map_one]
        rw [hdiv]
        exact (hlt_iff _).mp hnu
      have hfix : τ (e x) = e x := hy.1 τ hτ
      exact e.injective (by simpa [τ] using hfix)
    · rw [IsSeparable, ← minpoly.algEquiv_eq e x]
      exact hy.2

/-- **Kuhlmann, Lemma 13.33**: every algebraic extension `L` of a purely wild field `K` (equipped
with the unique extension of the valuation) is a purely wild field. -/
theorem IsPurelyWildField.intermediateField (hK : IsPurelyWildField K)
    (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    IsPurelyWildField L := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  rw [isPurelyWildField_iff_absoluteRamificationField_eq_bot, eq_bot_iff]
  have hKr : absoluteRamificationField K = ⊥ :=
    isPurelyWildField_iff_absoluteRamificationField_eq_bot.mp hK
  have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
  rw [hKr, sup_bot_eq] at hram
  have : Algebra.IsAlgebraic L K̃ := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L K̃ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[L] K̃ := IsAlgClosure.equiv L (AlgebraicClosure L) K̃
  intro x hx
  have hex : e x ∈ ramificationField L (L := K̃) :=
    (mem_absoluteRamificationField_iff_apply_mem L e x).mp hx
  have hexL : e x ∈ L := by
    have hex' : e x ∈ (ramificationField L (L := K̃)).restrictScalars K := hex
    rwa [hram] at hex'
  refine IntermediateField.mem_bot.mpr ⟨⟨e x, hexL⟩, e.injective ?_⟩
  rw [e.commutes]
  rfl

/-- **Kuhlmann, Lemma 13.33**: every algebraic extension `L` of a separably tame field `K`
(equipped with the unique extension of the valuation) is a separably tame field. -/
theorem IsSeparablyTameField.intermediateField (hK : IsSeparablyTameField K)
    (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    haveI : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
    IsSeparablyTameField L := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have : ValuativeExtension K L := ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  rw [isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure]
  refine le_antisymm (absoluteRamificationField_le_separableClosure L) ?_
  have hKr : absoluteRamificationField K = separableClosure K K̃ :=
    isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure.mp hK
  have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
  rw [hKr] at hram
  have : Algebra.IsAlgebraic L K̃ := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L K̃ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[L] K̃ := IsAlgClosure.equiv L (AlgebraicClosure L) K̃
  let M : IntermediateField K K̃ := L ⊔ separableClosure K K̃
  let : Algebra L M := (IntermediateField.inclusion (le_sup_left : L ≤ M)).toRingHom.toAlgebra
  have : IsScalarTower L M K̃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hpi : IsPurelyInseparable M K̃ := by
    let p := ringExpChar K
    have : ExpChar (separableClosure K K̃) p :=
      expChar_of_injective_algebraMap (algebraMap K (separableClosure K K̃)).injective p
    have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
    rw [isPurelyInseparable_iff_pow_mem M p]
    intro z
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem (separableClosure K K̃) p z
    exact ⟨n, ⟨a.1, (le_sup_right : separableClosure K K̃ ≤ M) a.2⟩, ha⟩
  intro x hx
  rw [mem_absoluteRamificationField_iff_apply_mem L e x]
  have hsepL : IsSeparable L (e x) := by
    rw [IsSeparable, minpoly.algEquiv_eq e x]
    exact mem_separableClosure_iff.mp hx
  have hsepM : IsSeparable M (e x) := IsSeparable.tower_top M hsepL
  obtain ⟨a, ha⟩ := IsPurelyInseparable.inseparable M (e x) hsepM
  have hexM : e x ∈ M := ha ▸ a.2
  change e x ∈ (ramificationField L (L := K̃)).restrictScalars K
  rwa [hram]

end ValuativeRel
