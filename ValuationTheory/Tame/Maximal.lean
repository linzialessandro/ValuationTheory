/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.RamificationDefectless
public import ValuationTheory.Ramification.AbsoluteIntersectionInertia
public import ValuationTheory.Ramification.AbsoluteIntersectionRamification
public import ValuationTheory.Ramification.AbsoluteProps
public import ValuationTheory.Tame.Defs

/-!
# The ramification field is the maximal tame extension (Kuhlmann, Theorem 13.2)

For a henselian valued field `(K, v)`, the absolute ramification field `K^r` is tame, every tame
algebraic extension of `K` is contained in `K^r`, and the compositum of two tame extensions is
tame.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Theorem 13.2.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

private theorem pPrimeDivisibleClosure_eq_top_of_isPPrimeGroup {p : ℕ} {G : Type*} [CommGroup G]
    {H : Subgroup G} (h : IsPPrimeGroup p (G ⧸ H)) : pPrimeDivisibleClosure p H = ⊤ := by
  ext g
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨n, hn, hcop, hpow⟩ := h (QuotientGroup.mk g)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
  exact ⟨n, hn, hcop, hpow⟩

/-- Finite subextensions of `K^r` satisfy (TE1) (Kuhlmann, Theorem 13.2, via Lemma 7.29). -/
theorem ramificationIdxCoprime_of_le_absoluteRamificationField
    (E : IntermediateField K K̃) [FiniteDimensional K E]
    (hE : E ≤ absoluteRamificationField K) : RamificationIdxCoprime K E := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have hEL : ValuativeExtension E K̃ := ValuativeExtension.of_comap E _
  have hVp : IsPPrimeGroup (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupQuotient K E) := by
    let := absoluteRamificationFieldValuativeRel K
    have : ValuativeExtension (absoluteRamificationField K) K̃ :=
      ValuativeExtension.of_comap _ _
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let γ : (ValueGroupWithZero K̃)ˣ :=
      Units.map (ValuativeExtension.mapValueGroupWithZero E K̃).toMonoidHom u
    have hγ_mem : γ ∈
        ValuativeExtension.valueGroupSubgroup (absoluteRamificationField K) K̃ := by
      obtain ⟨y, hy⟩ := valuation_surjective (K := E) (u : ValueGroupWithZero E)
      have hy0 : (y : E) ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact u.ne_zero hy.symm
      let yV : absoluteRamificationField K := ⟨y.1, hE y.2⟩
      have hyV0 : yV ≠ 0 := fun h0 ↦
        hy0 (Subtype.ext (congrArg (fun z : absoluteRamificationField K ↦ (z : K̃)) h0))
      refine ⟨Units.mk0 (valuation _ yV) ((Valuation.ne_zero_iff _).mpr hyV0), Units.ext ?_⟩
      change ValuativeExtension.mapValueGroupWithZero (absoluteRamificationField K) K̃
          (valuation _ yV) =
        ValuativeExtension.mapValueGroupWithZero E K̃ u.1
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, ← hy,
        ValuativeExtension.mapValueGroupWithZero_valuation]
      rfl
    rw [ValuativeExtension.valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K]
      at hγ_mem
    obtain ⟨m, hm_pos, hm_cop, hm_mem⟩ := hγ_mem
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    obtain ⟨uK, huK⟩ := hm_mem
    refine ⟨uK, ?_⟩
    apply Units.map_injective
      (f := (ValuativeExtension.mapValueGroupWithZero E K̃).toMonoidHom)
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := K̃)).injective
    apply Units.ext
    change ValuativeExtension.mapValueGroupWithZero E K̃
        (ValuativeExtension.mapValueGroupWithZero K E uK.1) =
      ValuativeExtension.mapValueGroupWithZero E K̃ (u ^ m).1
    have hcomp : ValuativeExtension.mapValueGroupWithZero E K̃
        (ValuativeExtension.mapValueGroupWithZero K E uK.1) =
        ValuativeExtension.mapValueGroupWithZero K K̃ uK.1 :=
      congrArg (fun f : _ →*₀ _ ↦ f uK.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := E) (L := K̃))
    rw [hcomp]
    simpa [γ, map_pow] using congrArg Units.val huK
  have : Finite (ValuativeExtension.valueGroupQuotient K E) :=
    ValuativeExtension.finite_valueGroup_quotient (K := K) (L := E)
  have hcard := isPPrimeGroup_iff_coprime_card.mp hVp
  simpa [RamificationIdxCoprime, ValuativeExtension.ramificationIdx, Subgroup.index_eq_card] using
    hcard

/-- Finite subextensions of `K^r` have separable residue field extension
(Kuhlmann, Theorem 13.2, (TE2)). -/
theorem residueFieldSeparable_of_le_absoluteRamificationField
    (E : IntermediateField K K̃) (hE : E ≤ absoluteRamificationField K) :
    ResidueFieldSeparable K E := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have hsep : Algebra.IsSeparable 𝓀[K] 𝓀[E] := by
    let Ki := absoluteInertiaField K
    let Kr := IntermediateField.extendScalars
      (absoluteInertiaField_le_absoluteRamificationField K)
    let := absoluteInertiaFieldValuativeRel K
    let := ValuativeRel.comap (algebraMap Kr K̃)
    have hKiKr : ValuativeExtension Ki Kr :=
      ValuativeExtension.valuativeExtension_extendScalars _
    have hKKi : ValuativeExtension K Ki :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    have hKKr : ValuativeExtension K Kr :=
      ValuativeExtension.comp (K := K) (F := Ki) (L := Kr)
    let : Algebra E Kr := RingHom.toAlgebra
      { toFun := fun x ↦ ⟨x.1, hE x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have : IsScalarTower K E Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hEKr : ValuativeExtension E Kr :=
      ⟨fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        have hcoe (x : E) :
            (algebraMap Kr K̃) (algebraMap E Kr x) = (x : K̃) := by
          rfl
        rw [hcoe a, hcoe b]
        simp [IntermediateField.algebraMap_apply]⟩
    have hsepKi : Algebra.IsSeparable 𝓀[K] 𝓀[Ki] :=
      ValuativeExtension.isSeparable_residueField_inertiaField (K := K) (L := K̃)
    refine ⟨fun α ↦ ?_⟩
    have hα : IsSeparable 𝓀[K] (algebraMap 𝓀[E] 𝓀[Kr] α) := by
      obtain ⟨γ, hγ⟩ :=
        ValuativeExtension.residueField_absoluteRamificationField_surjective K
        (algebraMap 𝓀[E] 𝓀[Kr] α)
      rw [← hγ]
      have h1 := hsepKi.isSeparable 𝓀[K] γ
      rwa [IsSeparable, ← minpoly.algHom_eq
        (IsScalarTower.toAlgHom 𝓀[K] 𝓀[Ki] 𝓀[Kr])
        (algebraMap 𝓀[Ki] 𝓀[Kr]).injective] at h1
    rw [IsSeparable, minpoly.algebraMap_eq (algebraMap 𝓀[E] 𝓀[Kr]).injective] at hα
    exact hα
  simpa [ResidueFieldSeparable] using hsep


/-- Finite subextensions of `K^r` are defectless (Kuhlmann, Theorem 13.2, (TE3),
from Lemmas 7.29 and 11.22). -/
theorem isDefectlessIn_of_le_absoluteRamificationField_over_bot
    (E : IntermediateField K K̃) [FiniteDimensional K E]
    (hE : E ≤ absoluteRamificationField K) : IsDefectlessIn K E := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let u : extensions K K̃ := ⟨absoluteValuativeRel K, absoluteValuativeExtension K⟩
  let := ValuativeRel.comap (algebraMap E K̃)
  have : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  let v : extensions K E := ⟨‹ValuativeRel E›, by
    simpa [mem_extensions] using (‹ValuativeExtension K E›)⟩
  have hu : @ValuativeRel.comap E K̃ _ _ u.1 (algebraMap E K̃) = v.1 := rfl
  have hLV : letI := u.1; E ≤ ramificationField K (L := K̃) := by
    simpa [absoluteRamificationField] using hE
  have hd := defect_eq_one_of_le_ramificationField u E hLV v hu
  exact (isDefectlessIn_iff_defect_eq_one_of_isHenselian E v).mpr hd

/-- **Kuhlmann, Theorem 13.2**: `K^r` is a tame extension of `K`. -/
theorem isTame_absoluteRamificationField : IsTame K (absoluteRamificationField K) := by
  intro E hE hfin
  exact ⟨ramificationIdxCoprime_of_le_absoluteRamificationField E hE,
    residueFieldSeparable_of_le_absoluteRamificationField E hE,
    isDefectlessIn_of_le_absoluteRamificationField_over_bot E hE⟩

/-- A finite extension satisfying (TE1)–(TE3) is contained in `K^r`
(Kuhlmann, Theorem 13.2). -/
theorem le_absoluteRamificationField_of_satisfiesTameExtensionConditions
    (E : IntermediateField K K̃) [FiniteDimensional K E]
    (hE : SatisfiesTameExtensionConditions K E) : E ≤ absoluteRamificationField K := by
  obtain ⟨hcop, hsep, hdef⟩ := hE
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E K̃)
  have : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have hcop' : Nat.Coprime (ValuativeExtension.ramificationIdx K E) (ringExpChar 𝓀[K]) := by
    simpa [RamificationIdxCoprime] using hcop
  have hsep' : Algebra.IsSeparable 𝓀[K] 𝓀[E] := by
    simpa [ResidueFieldSeparable] using hsep
  let V₀ : IntermediateField K K̃ := E ⊓ absoluteRamificationField K
  let T₀ : IntermediateField K K̃ := E ⊓ absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap V₀ K̃)
  let := ValuativeRel.comap (algebraMap T₀ K̃)
  have : ValuativeExtension K V₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField V₀
  have : ValuativeExtension K T₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField T₀
  let : Algebra V₀ E :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ E)).toRingHom
  let : Algebra T₀ E :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ E)).toRingHom
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion
    (inf_le_inf_left E (absoluteInertiaField_le_absoluteRamificationField K) :
      T₀ ≤ V₀)).toRingHom
  have : IsScalarTower K V₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K T₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K T₀ V₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ V₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension V₀ E :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : ValuativeExtension T₀ E :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hprime : IsPPrimeGroup (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupQuotient K E) := by
    have : Finite (ValuativeExtension.valueGroupQuotient K E) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := E)
    rw [isPPrimeGroup_iff_coprime_card]
    simpa [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card] using hcop'
  have hdiv : pPrimeDivisibleClosure (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupSubgroup K E) = ⊤ :=
    pPrimeDivisibleClosure_eq_top_of_isPPrimeGroup hprime
  have hv : ValuativeExtension.valueGroupSubgroup V₀ E = ⊤ := by
    have hv' :=
      ValuativeExtension.valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure
        E
    rw [hdiv] at hv'
    exact hv'
  have heV : ValuativeExtension.ramificationIdx V₀ E = 1 := by
    unfold ValuativeExtension.ramificationIdx
    simp only [ValuativeExtension.valueGroupSubgroup] at hv
    rw [hv, Subgroup.index_top]
  have hres : Function.Surjective (algebraMap 𝓀[V₀] 𝓀[E]) := by
    have hT : Function.Surjective (algebraMap 𝓀[T₀] 𝓀[E]) := by
      have hrange :=
        ValuativeExtension.fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure E
      have htop : separableClosure 𝓀[K] 𝓀[E] = ⊤ :=
        (separableClosure.eq_top_iff 𝓀[K] 𝓀[E]).mpr hsep'
      have : (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[E]).fieldRange = ⊤ := by
        rw [hrange, htop]
      exact AlgHom.fieldRange_eq_top.mp this
    have hcomp : algebraMap 𝓀[V₀] 𝓀[E] ∘ algebraMap 𝓀[T₀] 𝓀[V₀] =
        algebraMap 𝓀[T₀] 𝓀[E] := by
      ext x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      rfl
    exact Function.Surjective.of_comp (hcomp ▸ hT)
  have hfV : ValuativeExtension.inertiaDeg V₀ E = 1 :=
    (ValuativeExtension.inertiaDeg_eq_one_iff).mpr hres
  have hemul := ValuativeExtension.ramificationIdx_mul_ramificationIdx (K := K) (F := V₀) (L := E)
  have hfmul := ValuativeExtension.inertiaDeg_mul_inertiaDeg (K := K) (F := V₀) (L := E)
  have hsub : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions (K := K) (L := E)
  have hnE : Module.finrank K E =
      ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E :=
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E).mp
      hdef).symm
  have hfinV : FiniteDimensional K V₀ := by
    let : Algebra V₀ E :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ E)).toRingHom
    have : IsScalarTower K V₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.left K V₀ E
  let vV : extensions K V₀ := ⟨‹ValuativeRel V₀›, by
    simpa [mem_extensions] using (‹ValuativeExtension K V₀›)⟩
  have hVV : V₀ ≤ absoluteRamificationField K := inf_le_right
  have hLV : letI := (⟨absoluteValuativeRel K, absoluteValuativeExtension K⟩ :
      extensions K K̃).1; V₀ ≤ ramificationField K (L := K̃) := by
    simpa [absoluteRamificationField] using hVV
  have hu : @ValuativeRel.comap V₀ K̃ _ _
      (⟨absoluteValuativeRel K, absoluteValuativeExtension K⟩ : extensions K K̃).1
      (algebraMap V₀ K̃) = vV.1 := rfl
  have hdV := defect_eq_one_of_le_ramificationField
    (⟨absoluteValuativeRel K, absoluteValuativeExtension K⟩ : extensions K K̃) V₀ hLV vV hu
  have hnV : Module.finrank K V₀ =
      ValuativeExtension.ramificationIdx K V₀ * ValuativeExtension.inertiaDeg K V₀ := by
    rw [defect_eq_finrank_div_of_isHenselian] at hdV
    have hpos : ((extensionRamificationIdx vV : ℚ) * extensionInertiaDeg vV) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (extensionRamificationIdx_pos vV).ne')
        (Nat.cast_ne_zero.mpr (extensionInertiaDeg_pos vV).ne')
    rw [div_eq_one_iff_eq hpos] at hdV
    have hnat : (Module.finrank K V₀ : ℚ) =
        (extensionRamificationIdx vV : ℚ) * extensionInertiaDeg vV := hdV
    exact_mod_cast hnat
  have heq_e : ValuativeExtension.ramificationIdx K E =
      ValuativeExtension.ramificationIdx K V₀ := by
    rw [← hemul, heV, mul_one]
  have heq_f : ValuativeExtension.inertiaDeg K E = ValuativeExtension.inertiaDeg K V₀ := by
    rw [← hfmul, hfV, mul_one]
  have hfin_eq : Module.finrank K V₀ = Module.finrank K E := by
    rw [hnV, hnE, heq_e, heq_f]
  have hV₀E : V₀ = E :=
    IntermediateField.eq_of_le_of_finrank_eq (inf_le_left : V₀ ≤ E) hfin_eq
  rw [← hV₀E]
  exact inf_le_right

/-- **Kuhlmann, Theorem 13.2**: every tame extension of `K` is contained in `K^r`. -/
theorem le_absoluteRamificationField_of_isTame {L : IntermediateField K K̃} (hL : IsTame K L) :
    L ≤ absoluteRamificationField K := by
  refine le_of_forall_finiteDimensional_le fun E hE hfin ↦ ?_
  exact le_absoluteRamificationField_of_satisfiesTameExtensionConditions E (hL E hE hfin)

/-- **Kuhlmann, Theorem 13.2**: `K^r` is the unique maximal tame extension of `K`. -/
theorem isTame_iff_le_absoluteRamificationField (L : IntermediateField K K̃) :
    IsTame K L ↔ L ≤ absoluteRamificationField K :=
  ⟨le_absoluteRamificationField_of_isTame,
    fun h ↦ IsTame.of_le (isTame_absoluteRamificationField (K := K)) h⟩

/-- **Kuhlmann, Theorem 13.2**: the compositum of two tame extensions is tame. -/
theorem IsTame.sup {L M : IntermediateField K K̃} (hL : IsTame K L) (hM : IsTame K M) :
    IsTame K (L ⊔ M) := by
  rw [isTame_iff_le_absoluteRamificationField]
  exact sup_le (le_absoluteRamificationField_of_isTame hL)
    (le_absoluteRamificationField_of_isTame hM)

end ValuativeRel
