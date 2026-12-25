/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationGroupP

/-!
# Value group, residue field, and degree over the ramification field (Kuhlmann, Theorem 7.16)

Continues **Kuhlmann, Theorem 7.16** from `RamificationGroupP.lean`:

* `ValuativeExtension.isPGroup_valueGroupQuotient_ramificationField` : `vL / vV` is a `p`-group.
* `ValuativeExtension.isPurelyInseparable_residueField_ramificationField` : `𝓀[L] / 𝓀[V]` is
  purely inseparable.
* `ValuativeExtension.exists_finrank_ramificationField_eq_pow` : `[L : V]` is a power of `p` when
  `L / K` is finite normal.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Theorem 7.16.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Theorem716

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Theorem 7.16** (`vL / vV` is a `p`-group): for any normal algebraic valuative
extension `L/K`, the value-group quotient `vL / vV` is a `p`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isPGroup_valueGroupQuotient_ramificationField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
        valueGroupSubgroup (ValuativeRel.ramificationField K (L := L)) L) := by
  let V := ValuativeRel.ramificationField K (L := L)
  let S := separableClosure V L
  let := ValuativeRel.comap (algebraMap V L)
  let := ValuativeRel.comap (algebraMap S L)
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hSL : ValuativeExtension S L := ValuativeExtension.of_comap S L
  have hVS : ValuativeExtension V S := ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  have hp_VS : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero S)ˣ ⧸ valueGroupSubgroup V S) :=
    isPGroup_valueGroupQuotient_of_isProPGroup
      (isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L))
  have hchar_eq : ringExpChar 𝓀[S] = ringExpChar 𝓀[K] := by
    have : ValuativeExtension K S := ⟨fun x y ↦ by
      rw [IsScalarTower.algebraMap_apply K V S, IsScalarTower.algebraMap_apply K V S,
        ValuativeExtension.vle_iff_vle (A := V) (B := S),
        ValuativeExtension.vle_iff_vle (A := K) (B := V)]⟩
    have : ExpChar 𝓀[S] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[S]).injective _
    exact ringExpChar.eq 𝓀[S] (ringExpChar 𝓀[K])
  have hp_SL : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup S L) :=
    hchar_eq ▸ isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar (K := S) (L := L)
  let ι : (ValuativeRel.ValueGroupWithZero S)ˣ →* (ValuativeRel.ValueGroupWithZero L)ˣ :=
    Units.map (mapValueGroupWithZero S L).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (mapValueGroupWithZero_strictMono (A := S) (B := L)).injective
  let eS : (ValuativeRel.ValueGroupWithZero S)ˣ ≃* valueGroupSubgroup S L :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict ι)
      ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have hcomp_val (w : (ValuativeRel.ValueGroupWithZero V)ˣ) :
      mapValueGroupWithZero S L
          (mapValueGroupWithZero V S (w : ValuativeRel.ValueGroupWithZero V)) =
        mapValueGroupWithZero V L (w : ValuativeRel.ValueGroupWithZero V) := by
    obtain ⟨v, hv⟩ := ValuativeRel.valuation_surjective (K := V)
      (w : ValuativeRel.ValueGroupWithZero V)
    rw [← hv, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply V S L]
  have hι_img : (valueGroupSubgroup V L).subgroupOf (valueGroupSubgroup S L) =
      (valueGroupSubgroup V S).map eS.toMonoidHom := by
    ext ⟨γ, u, hu⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, MonoidHom.mem_range, eS,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Units.map (mapValueGroupWithZero V S).toMonoidHom w, ⟨w, rfl⟩, Subtype.ext ?_⟩
      apply Units.ext
      change mapValueGroupWithZero S L (mapValueGroupWithZero V S (w : _)) = (γ : _)
      rw [hcomp_val]
      exact congrArg Units.val hw
    · rintro ⟨_, ⟨w, rfl⟩, hv⟩
      refine ⟨w, ?_⟩
      apply Units.ext
      have h1 := congrArg
        (fun z : valueGroupSubgroup S L ↦ (z.1 : ValuativeRel.ValueGroupWithZero L)) hv
      change mapValueGroupWithZero S L (mapValueGroupWithZero V S (w : _)) = _ at h1
      rwa [hcomp_val] at h1
  have hp_sub : IsPGroup (ringExpChar 𝓀[K])
      (valueGroupSubgroup S L ⧸ (valueGroupSubgroup V L).subgroupOf (valueGroupSubgroup S L)) :=
    (hp_VS.of_equiv (QuotientGroup.congr (valueGroupSubgroup V S)
      ((valueGroupSubgroup V S).map eS.toMonoidHom) eS rfl)).of_equiv
      (QuotientGroup.quotientMulEquivOfEq hι_img.symm)
  exact ValuativeRel.isPGroup_quotient_of_tower hp_sub hp_SL

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.16** (`𝓀[L] / 𝓀[V]` is purely inseparable): the residue field of `L` is
purely inseparable over the residue field of the ramification field `V`. -/
theorem isPurelyInseparable_residueField_ramificationField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    IsPurelyInseparable 𝓀[ValuativeRel.ramificationField K (L := L)] 𝓀[L] := by
  let T := ValuativeRel.inertiaField K (L := L)
  let V := ValuativeRel.ramificationField K (L := L)
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap V L)
  have hTL : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hTV_le : T ≤ V := ValuativeRel.inertiaField_le_ramificationField
  have hpiTL : IsPurelyInseparable 𝓀[T] 𝓀[L] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := L)
  let ιTV : T →+* V :=
    { toFun := fun x ↦ ⟨x.1, hTV_le x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ιO : 𝒪[T] →+* 𝒪[V] :=
    { toFun := fun x ↦ ⟨ιTV x.1, by
        change ValuativeRel.valuation V (ιTV x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation V), ← (ValuativeRel.valuation V).vle_iff_le,
          ValuativeRel.comap_vle_iff]
        have hx := x.2
        change ValuativeRel.valuation T x.1 ≤ 1 at hx
        rw [← map_one (ValuativeRel.valuation T), ← (ValuativeRel.valuation T).vle_iff_le,
          ValuativeRel.comap_vle_iff] at hx
        exact hx⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsLocalHom ιO := ⟨fun y hy ↦ by
    by_contra hnu
    have hlt : ValuativeRel.valuation T y.1 < 1 := by
      let e := integerEquivValuationSubring T
      have hu : IsUnit y ↔ IsUnit (e y) :=
        ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
      have h1 : y.1 ∈ (ValuativeRel.valuation T).valuationSubring.nonunits := by
        rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff]
        exact fun hu' ↦ hnu (hu.mpr hu')
      exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp h1
    have hltV : ValuativeRel.valuation V (ιO y).1 < 1 := by
      rw [← map_one (ValuativeRel.valuation V), ← (ValuativeRel.valuation V).vlt_iff_lt,
        ← ValuativeRel.not_vle, ValuativeRel.comap_vle_iff]
      intro hge
      have hge' : (1 : T) ≤ᵥ y.1 := by
        rw [ValuativeRel.comap_vle_iff]
        exact hge
      rw [(ValuativeRel.valuation T).vle_iff_le, map_one] at hge'
      exact hlt.not_ge hge'
    have hnuV : ιO y ∈ IsLocalRing.maximalIdeal 𝒪[V] := by
      let e := integerEquivValuationSubring V
      have hu : IsUnit (ιO y) ↔ IsUnit (e (ιO y)) :=
        ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu, ← mem_nonunits_iff,
        ← IsLocalRing.mem_maximalIdeal, ← ValuationSubring.coe_mem_nonunits_iff]
      exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr hltV
    exact hnuV hy⟩
  let fRes : 𝓀[T] →+* 𝓀[V] := IsLocalRing.ResidueField.map ιO
  have hfRes_comp : ∀ ζ : 𝓀[T], algebraMap 𝓀[V] 𝓀[L] (fRes ζ) = algebraMap 𝓀[T] 𝓀[L] ζ :=
    fun ζ ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
        IsLocalRing.ResidueField.algebraMap_residue]
      rfl
  let q := ringExpChar 𝓀[T]
  have : ExpChar 𝓀[V] q := expChar_of_injective_ringHom fRes.injective q
  rw [isPurelyInseparable_iff_pow_mem 𝓀[V] q]
  intro ζ
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem 𝓀[T] q ζ
  exact ⟨n, fRes a, (hfRes_comp a).trans ha⟩

private theorem exists_finrank_eq_pow_of_isPurelyInseparable {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsPurelyInseparable F E] (p : ℕ) [ExpChar F p] :
    ∃ n : ℕ, Module.finrank F E = p ^ n := by
  suffices h : ∀ d : ℕ, ∀ M : IntermediateField F E,
      Module.finrank M E = d → ∃ n : ℕ, d = p ^ n by
    have hbot : Module.finrank (⊥ : IntermediateField F E) E = Module.finrank F E :=
      Algebra.finrank_eq_of_equiv_equiv (IntermediateField.botEquiv F E).toRingEquiv
        (RingEquiv.refl E) (by
          ext ⟨y, hy⟩
          obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
          change algebraMap F E ((IntermediateField.botEquiv F E) (algebraMap F _ c)) =
            algebraMap F E c
          rw [(IntermediateField.botEquiv F E).commutes c]
          rfl)
    exact h (Module.finrank F E) ⊥ hbot
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd
    by_cases hd1 : d ≤ 1
    · have hpos : 0 < d := hd ▸ Module.finrank_pos
      exact ⟨0, by rw [pow_zero]; omega⟩
    · have hne_top : M ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank M E = 1 := by
          subst htop
          have := Algebra.finrank_eq_of_equiv_equiv
            (IntermediateField.topEquiv (F := F) (E := E)).toRingEquiv (RingEquiv.refl E)
            (by ext; rfl)
          exact this.trans (Module.finrank_self E)
        omega
      obtain ⟨x, hx⟩ : ∃ x : E, x ∉ M := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have : ExpChar M p := expChar_of_injective_ringHom (algebraMap F M).injective p
      have : IsPurelyInseparable M E := by
        rw [isPurelyInseparable_iff_pow_mem M p]
        intro y
        obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem F p y
        exact ⟨m, algebraMap F M a, ha⟩
      let M' : IntermediateField M E := IntermediateField.adjoin M ({x} : Set E)
      obtain ⟨k, c, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C M p x
      have hdegM' : Module.finrank M M' = p ^ k := by
        rw [IntermediateField.adjoin.finrank
          (Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral, hmin,
          Polynomial.natDegree_X_pow_sub_C]
      have hM'_gt : 1 < Module.finrank M M' := by
        by_contra hle
        have h1 : Module.finrank M M' = 1 := le_antisymm (not_lt.mp hle) Module.finrank_pos
        have hbot : M' = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
        have hxbot : x ∈ (⊥ : IntermediateField M E) :=
          hbot ▸ IntermediateField.mem_adjoin_simple_self M x
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hxbot
        exact hx (hy ▸ y.2)
      have hmul : Module.finrank M M' * Module.finrank M' E = d :=
        (Module.finrank_mul_finrank M M' E).trans hd
      have hlt : Module.finrank M' E < d := by nlinarith [Module.finrank_pos (R := M') (M := E)]
      have hfin_eq : Module.finrank (M'.restrictScalars F) E = Module.finrank M' E :=
        Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl E) rfl
      obtain ⟨m, hm⟩ := ih (Module.finrank M' E) hlt (M'.restrictScalars F) hfin_eq
      exact ⟨k + m, by rw [← hmul, hdegM', hm, pow_add]⟩

/-- **Kuhlmann, Theorem 7.16** (`[L : V]` is a power of `p`): for a finite normal valuative
extension `L/K`, `[L : V]` is a power of `p = ringExpChar 𝓀[K]`. -/
theorem exists_finrank_ramificationField_eq_pow [FiniteDimensional K L] :
    ∃ n : ℕ, Module.finrank (ValuativeRel.ramificationField K (L := L)) L =
      (ringExpChar 𝓀[K]) ^ n := by
  let V := ValuativeRel.ramificationField K (L := L)
  let S := separableClosure V L
  have hp_VS : IsPGroup (ringExpChar 𝓀[K]) (S ≃ₐ[V] S) := by
    have : DiscreteTopology (S ≃ₐ[V] S) := Finite.instDiscreteTopology
    exact ValuativeRel.isProPGroup_iff_isPGroup.mp
      (isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L))
  have hVS_pow : ∃ a : ℕ, Module.finrank V S = (ringExpChar 𝓀[K]) ^ a := by
    rw [← IsGalois.card_aut_eq_finrank V S]
    have hExp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
    generalize hpdef : ringExpChar 𝓀[K] = p at hExp hp_VS
    cases hExp with
    | zero =>
      have : Subsingleton (S ≃ₐ[V] S) := isPGroup_one_iff_subsingleton.mp hp_VS
      exact ⟨0, by rw [pow_zero, Nat.card_unique]⟩
    | prime hp_prime =>
      have : Fact p.Prime := ⟨hp_prime⟩
      exact IsPGroup.iff_card.mp hp_VS
  have hSL_pow : ∃ b : ℕ, Module.finrank S L = (ringExpChar 𝓀[K]) ^ b := by
    have hExpK : ExpChar K (ringExpChar K) := inferInstance
    generalize hqdef : ringExpChar K = q at hExpK
    cases hExpK with
    | zero =>
      have : ExpChar S 1 := expChar_of_injective_ringHom (algebraMap K S).injective 1
      obtain ⟨b, hb⟩ := exists_finrank_eq_pow_of_isPurelyInseparable (F := S) (E := L) 1
      exact ⟨0, by simpa using hb⟩
    | prime hq_prime =>
      have : ExpChar K q := .prime hq_prime
      have : ExpChar S q := expChar_of_injective_ringHom (algebraMap K S).injective q
      have hchar_res : CharP 𝓀[K] q := by
        refine (CharP.charP_iff_prime_eq_zero hq_prime).mpr ?_
        have hq0 : (q : 𝒪[K]) = 0 := Subtype.ext (by simp)
        rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hq0, map_zero]
      have : ExpChar 𝓀[K] q := .prime hq_prime
      rw [ringExpChar.eq 𝓀[K] q]
      exact exists_finrank_eq_pow_of_isPurelyInseparable (F := S) (E := L) q
  obtain ⟨a, ha⟩ := hVS_pow
  obtain ⟨b, hb⟩ := hSL_pow
  refine ⟨a + b, ?_⟩
  rw [← Module.finrank_mul_finrank V S L, ha, hb, pow_add]

end Theorem716

end ValuativeExtension
