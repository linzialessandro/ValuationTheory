/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Tower
public import ValuationTheory.Ramification.AbsoluteIntersectionHelpers
public import ValuationTheory.Ramification.RamificationSynopsis

/-!
# The Lemma of Ostrowski for henselian valued fields (Kuhlmann, Lemma 11.17)

This file proves the Type-level henselian core of **Kuhlmann, Lemma 11.17** (the Lemma of
Ostrowski): for a finite valuative extension `L / K` of a henselian valued field `K` (of arbitrary
rank, in arbitrary characteristic, and in full universe generality), there exists `n : ℕ` with

`[L : K] = p ^ n * e(L/K) * f(L/K)`

where `p = ringExpChar 𝓀[K]` is the characteristic exponent of the residue field.

## Main results

* `ValuativeExtension.ringExpChar_residueField_eq` : for a valuative field extension `L / K`,
  `ringExpChar 𝓀[L] = ringExpChar 𝓀[K]`.
* `ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian_of_normal` : the normal case of
  **Kuhlmann, Lemma 11.17** over a henselian base, via the ramification field `V` (Theorems 7.16
  and Corollary 7.22).
* `ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian` : **Kuhlmann, Lemma 11.17** (Lemma
  of Ostrowski), henselian Type-level form for an arbitrary finite valuative extension `L / K`,
  proved by passing to the normal closure inside `AlgebraicClosure K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.3 (“The Lemma of
  Ostrowski”), Lemma 11.17.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeExtension

section ArithmeticHelpers

/-- If `p = 1` or `p` is prime and `p ^ a * p ^ b ≤ p ^ c`, then
`p ^ c = p ^ n * p ^ a * p ^ b` for some `n : ℕ`. -/
private theorem exists_eq_pow_mul_of_pow_mul_le {p a b c : ℕ} (hp : p = 1 ∨ p.Prime)
    (hle : p ^ a * p ^ b ≤ p ^ c) :
    ∃ n : ℕ, p ^ c = p ^ n * p ^ a * p ^ b := by
  rcases hp with rfl | hp
  · exact ⟨0, by simp⟩
  · have hab : a + b ≤ c := by
      rw [← pow_add] at hle
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    refine ⟨c - (a + b), ?_⟩
    rw [← pow_add, ← pow_add]
    congr 1
    omega

/-- If `p = 1` or `p` is prime, `0 < m`, `m ≤ d`, and `p ^ a * m = p ^ b * d`, then
`d = p ^ n * m` for some `n : ℕ`. -/
private theorem exists_eq_pow_mul_of_pow_mul_eq {p a b m d : ℕ} (hp : p = 1 ∨ p.Prime)
    (hm : 0 < m) (hle : m ≤ d) (heq : p ^ a * m = p ^ b * d) :
    ∃ n : ℕ, d = p ^ n * m := by
  rcases hp with rfl | hp
  · refine ⟨0, ?_⟩
    simpa using heq.symm
  · have hba : b ≤ a := by
      have h1 : p ^ b * m ≤ p ^ a * m := by
        rw [heq]
        exact Nat.mul_le_mul_left _ hle
      have h2 : p ^ b ≤ p ^ a := Nat.le_of_mul_le_mul_right h1 hm
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h2
    refine ⟨a - b, ?_⟩
    have hpow : p ^ a = p ^ b * p ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le hba]
    have hmul : p ^ b * (p ^ (a - b) * m) = p ^ b * d := by
      rw [← mul_assoc, ← hpow, heq]
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos b) hmul).symm

/-- For any field `F`, `ringExpChar F` is either `1` or prime. -/
private theorem ringExpChar_eq_one_or_prime (F : Type*) [Field F] :
    ringExpChar F = 1 ∨ (ringExpChar F).Prime := by
  have hExp : ExpChar F (ringExpChar F) := inferInstance
  generalize hpdef : ringExpChar F = p at hExp
  cases hExp with
  | zero => exact Or.inl rfl
  | prime hp => exact Or.inr hp

/-- The degree of a finite purely inseparable field extension `E / F` is a power of `p` whenever
`ExpChar F p`. -/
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

end ArithmeticHelpers

section ResidueExpChar

/-- A valuative field extension `L / K` has the same residue characteristic exponent as `K`. -/
theorem ringExpChar_residueField_eq (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ringExpChar 𝓀[L] = ringExpChar 𝓀[K] := by
  have : ExpChar 𝓀[L] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective (ringExpChar 𝓀[K])
  exact ringExpChar.eq 𝓀[L] (ringExpChar 𝓀[K])

end ResidueExpChar

section HenselianNormal

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Over a henselian base `K`, the ramification field `V` of a normal algebraic extension `L / K`
is normal over `K`. -/
private theorem normal_ramificationField_of_isHenselian [Normal K L] [ValuativeRel.IsHenselian K] :
    Normal K (ValuativeRel.ramificationField K (L := L)) := by
  let Z := ValuativeRel.decompositionField K (L := L)
  let V := ValuativeRel.ramificationField K (L := L)
  have hZbot : Z = ⊥ := ValuativeRel.decompositionField_eq_bot_of_isHenselian
  have hZV : Z ≤ V := ValuativeRel.decompositionField_le_ramificationField
  let VZ := IntermediateField.extendScalars hZV
  have hgal : IsGalois Z VZ :=
    ValuationSubring.isGalois_ramificationField_over_decompositionField
      (ValuativeRel.valuation L).valuationSubring
  have hnorm_ZV : Normal Z VZ := hgal.to_normal
  let eZ : Z ≃ₐ[K] K :=
    (IntermediateField.equivOfEq hZbot).trans (IntermediateField.botEquiv K L)
  let eV : VZ ≃+* V :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hcomm : (algebraMap K V).comp (eZ.toRingEquiv : Z →+* K) =
      (eV : VZ →+* V).comp (algebraMap Z VZ) := by
    ext ⟨x, hx⟩
    rw [hZbot] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    change algebraMap K L (eZ ⟨algebraMap K L c, _⟩) = algebraMap K L c
    congr 1
    exact eZ.commutes c
  exact Normal.of_equiv_equiv (f := eZ.toRingEquiv) (g := eV) hcomm

/-- Over a henselian base `K`, the ramification field `V` of a finite normal valuative extension
`L / K` satisfies `[V : K] = e(V/K) * f(V/K)`. -/
private theorem finrank_ramificationField_eq_mul_of_isHenselian [FiniteDimensional K L] [Normal K L]
    [ValuativeRel.IsHenselian K] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension K (ValuativeRel.ramificationField K (L := L)) :=
      valuativeExtension_of_intermediateField _
    Module.finrank K (ValuativeRel.ramificationField K (L := L)) =
      ramificationIdx K (ValuativeRel.ramificationField K (L := L)) *
        inertiaDeg K (ValuativeRel.ramificationField K (L := L)) := by
  let V := ValuativeRel.ramificationField K (L := L)
  let := ValuativeRel.comap (algebraMap V L)
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hnormV : Normal K V := normal_ramificationField_of_isHenselian
  have hVV : ValuativeRel.ramificationField K (L := V) = ⊤ := by
    have hinf := ValuativeRel.ramificationField_inf_eq_lift (K := K) (L := L) V
    rw [inf_idem] at hinf
    rw [eq_top_iff]
    intro x _
    have hx : (x : L) ∈ IntermediateField.lift (ValuativeRel.ramificationField K (L := V)) := by
      rw [← hinf]
      exact x.2
    exact (IntermediateField.mem_lift x).mp hx
  have hcard : Nat.card (ValuativeRel.extensions K V) = 1 := by
    have : Subsingleton (ValuativeRel.extensions K V) :=
      ValuativeRel.IsHenselian.subsingleton_extensions
    exact Nat.card_unique
  have heq :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top
      (F := K) (E := V) hVV
  rwa [hcard, mul_one] at heq

/-- **Kuhlmann, Lemma 11.17** (Lemma of Ostrowski, normal henselian case): for a finite normal
valuative extension `L / K` of a henselian valued field `K`, there exists `n : ℕ` such that
`[L : K] = ringExpChar 𝓀[K] ^ n * e(L/K) * f(L/K)`. -/
theorem exists_finrank_eq_pow_mul_of_isHenselian_of_normal [FiniteDimensional K L] [Normal K L]
    [ValuativeRel.IsHenselian K] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K L * inertiaDeg K L := by
  let V := ValuativeRel.ramificationField K (L := L)
  let := ValuativeRel.comap (algebraMap V L)
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hfin_VL : FiniteDimensional V L := FiniteDimensional.right K V L
  obtain ⟨c, hc⟩ := exists_finrank_ramificationField_eq_pow (K := K) (L := L)
  have ha_ex : ∃ a : ℕ, ramificationIdx V L = ringExpChar 𝓀[K] ^ a := by
    have hP : IsPGroup (ringExpChar 𝓀[K])
        ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V L) :=
      isPGroup_valueGroupQuotient_ramificationField (K := K) (L := L)
    have hidx : ramificationIdx V L =
        Nat.card ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V L) := rfl
    have hfinQ : Finite ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V L) := by
      have hpos : 0 < Nat.card ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V L) :=
        Nat.pos_of_ne_zero (hidx ▸ ramificationIdx_ne_zero (K := V) (L := L))
      exact Nat.finite_of_card_ne_zero hpos.ne'
    rw [hidx]
    rcases ringExpChar_eq_one_or_prime 𝓀[K] with hp1 | hp
    · rw [hp1] at hP ⊢
      have : Subsingleton ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V L) :=
        isPGroup_one_iff_subsingleton.mp hP
      exact ⟨0, by rw [pow_zero, Nat.card_unique]⟩
    · have : Fact (ringExpChar 𝓀[K]).Prime := ⟨hp⟩
      exact IsPGroup.iff_card.mp hP
  have hb_ex : ∃ b : ℕ, inertiaDeg V L = ringExpChar 𝓀[K] ^ b := by
    have hpi : IsPurelyInseparable 𝓀[V] 𝓀[L] :=
      isPurelyInseparable_residueField_ramificationField (K := K) (L := L)
    have hfin_res : FiniteDimensional 𝓀[V] 𝓀[L] :=
      Module.finite_of_finrank_pos (inertiaDeg_pos (K := V) (L := L))
    have hchar : ringExpChar 𝓀[V] = ringExpChar 𝓀[K] := ringExpChar_residueField_eq K V
    rw [← hchar]
    exact exists_finrank_eq_pow_of_isPurelyInseparable (F := 𝓀[V]) (E := 𝓀[L])
      (ringExpChar 𝓀[V])
  obtain ⟨a, ha⟩ := ha_ex
  obtain ⟨b, hb⟩ := hb_ex
  have hle : ringExpChar 𝓀[K] ^ a * ringExpChar 𝓀[K] ^ b ≤ ringExpChar 𝓀[K] ^ c := by
    rw [← ha, ← hb, ← hc]
    exact ramificationIdx_mul_inertiaDeg_le_finrank (K := V) (L := L)
  obtain ⟨n, hn⟩ := exists_eq_pow_mul_of_pow_mul_le (ringExpChar_eq_one_or_prime 𝓀[K]) hle
  have hVL_eq : Module.finrank V L =
      ringExpChar 𝓀[K] ^ n * ramificationIdx V L * inertiaDeg V L := by
    rw [hc, ha, hb, hn]
  have hKV_eq : Module.finrank K V = ramificationIdx K V * inertiaDeg K V :=
    finrank_ramificationField_eq_mul_of_isHenselian (K := K) (L := L)
  refine ⟨n, ?_⟩
  calc Module.finrank K L
      = Module.finrank K V * Module.finrank V L := (Module.finrank_mul_finrank K V L).symm
    _ = (ramificationIdx K V * inertiaDeg K V) *
          (ringExpChar 𝓀[K] ^ n * ramificationIdx V L * inertiaDeg V L) := by
        rw [hKV_eq, hVL_eq]
    _ = ringExpChar 𝓀[K] ^ n * (ramificationIdx K V * ramificationIdx V L) *
          (inertiaDeg K V * inertiaDeg V L) := by ring
    _ = ringExpChar 𝓀[K] ^ n * ramificationIdx K L * inertiaDeg K L := by
        rw [ramificationIdx_mul_ramificationIdx (K := K) (F := V) (L := L),
          inertiaDeg_mul_inertiaDeg (K := K) (F := V) (L := L)]

end HenselianNormal

section HenselianGeneral

/-- Canonical `K`-algebra equivalence between `IntermediateField.extendScalars hEN` and `N`. -/
private def extendScalarsEquiv {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    {E N : IntermediateField K F} (hEN : E ≤ N) :
    IntermediateField.extendScalars hEN ≃ₐ[K] N where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **Kuhlmann, Lemma 11.17** (Lemma of Ostrowski, henselian Type-level core): for any finite
valuative extension `L / K` of a henselian valued field `K` (of arbitrary rank, in arbitrary
characteristic, and in full universe generality), there exists `n : ℕ` such that
`[L : K] = ringExpChar 𝓀[K] ^ n * e(L/K) * f(L/K)`. -/
theorem exists_finrank_eq_pow_mul_of_isHenselian {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [ValuativeRel K] [wL : ValuativeRel L]
    [ValuativeExtension K L] [ValuativeRel.IsHenselian K] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K L * inertiaDeg K L := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let eLE : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have hfinE : FiniteDimensional K E := eLE.toLinearEquiv.finiteDimensional
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K E (AlgebraicClosure K)
  have hEN : E ≤ N := IntermediateField.le_normalClosure E
  have hfinN : FiniteDimensional K N := normalClosure.is_finiteDimensional K E (AlgebraicClosure K)
  have hnormN : Normal K N := normalClosure.normal K E (AlgebraicClosure K)
  let N_E := IntermediateField.extendScalars hEN
  let eqN : N_E ≃ₐ[K] N := extendScalarsEquiv hEN
  have hfinNE : FiniteDimensional K N_E := eqN.symm.toLinearEquiv.finiteDimensional
  have hfinENE : FiniteDimensional E N_E := FiniteDimensional.right K E N_E
  have hnormNE : Normal K N_E :=
    Normal.of_equiv_equiv (f := RingEquiv.refl K) (g := eqN.symm.toRingEquiv) (by
      ext k
      change (algebraMap K N_E k : AlgebraicClosure K) = (eqN.symm (algebraMap K N k) : _)
      rw [eqN.symm.commutes k])
  have hnormENE : Normal E N_E := Normal.tower_top_of_normal K E N_E
  obtain ⟨wNE⟩ := ValuativeRel.instNonemptyExtensions K N_E
  let := wNE.1
  have hKNE : ValuativeExtension K N_E := wNE.2
  let wE : ValuativeRel E := ValuativeRel.comap (algebraMap E N_E)
  have hENE : ValuativeExtension E N_E := ValuativeExtension.of_comap E N_E
  have hKE : ValuativeExtension K E := ⟨fun x y ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E N_E,
      ← IsScalarTower.algebraMap_apply K E N_E, ValuativeExtension.vle_iff_vle]⟩
  have hhensE : ValuativeRel.IsHenselian E :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := E)
  have hcomap_eLE : ValuativeRel.comap eLE.toRingHom = wL := by
    have : Subsingleton (ValuativeRel.extensions K L) :=
      ValuativeRel.IsHenselian.subsingleton_extensions
    let wL' : ValuativeRel.extensions K L := ⟨@ValuativeRel.comap L E _ _ wE eLE.toRingHom, by
      let := @ValuativeRel.comap L E _ _ wE eLE.toRingHom
      refine ⟨fun x y ↦ ?_⟩
      rw [@ValuativeRel.comap_vle_iff L E _ _ wE eLE.toRingHom]
      change eLE (algebraMap K L x) ≤ᵥ eLE (algebraMap K L y) ↔ x ≤ᵥ y
      rw [eLE.commutes, eLE.commutes, ValuativeExtension.vle_iff_vle]⟩
    exact congrArg Subtype.val (Subsingleton.elim wL' ⟨wL, ‹ValuativeExtension K L›⟩)
  have hdeg_eq : Module.finrank K L = Module.finrank K E := eLE.toLinearEquiv.finrank_eq
  have he_eq : ramificationIdx K L = ramificationIdx K E :=
    ramificationIdx_eq_of_algEquiv eLE hcomap_eLE
  have hf_eq : inertiaDeg K L = inertiaDeg K E :=
    inertiaDeg_eq_of_algEquiv eLE hcomap_eLE
  obtain ⟨a, ha⟩ := exists_finrank_eq_pow_mul_of_isHenselian_of_normal (K := K) (L := N_E)
  obtain ⟨b, hb⟩ := exists_finrank_eq_pow_mul_of_isHenselian_of_normal (K := E) (L := N_E)
  have hcharE : ringExpChar 𝓀[E] = ringExpChar 𝓀[K] := ringExpChar_residueField_eq K E
  rw [hcharE] at hb
  have hmul_eq :
      ringExpChar 𝓀[K] ^ a * (ramificationIdx K E * inertiaDeg K E) *
          (ramificationIdx E N_E * inertiaDeg E N_E) =
        ringExpChar 𝓀[K] ^ b * Module.finrank K E *
          (ramificationIdx E N_E * inertiaDeg E N_E) := by
    calc ringExpChar 𝓀[K] ^ a * (ramificationIdx K E * inertiaDeg K E) *
            (ramificationIdx E N_E * inertiaDeg E N_E)
        = ringExpChar 𝓀[K] ^ a * (ramificationIdx K E * ramificationIdx E N_E) *
            (inertiaDeg K E * inertiaDeg E N_E) := by ring
      _ = ringExpChar 𝓀[K] ^ a * ramificationIdx K N_E * inertiaDeg K N_E := by
          rw [ramificationIdx_mul_ramificationIdx (K := K) (F := E) (L := N_E),
            inertiaDeg_mul_inertiaDeg (K := K) (F := E) (L := N_E)]
      _ = Module.finrank K N_E := ha.symm
      _ = Module.finrank K E * Module.finrank E N_E := (Module.finrank_mul_finrank K E N_E).symm
      _ = Module.finrank K E *
            (ringExpChar 𝓀[K] ^ b * ramificationIdx E N_E * inertiaDeg E N_E) := by rw [hb]
      _ = ringExpChar 𝓀[K] ^ b * Module.finrank K E *
            (ramificationIdx E N_E * inertiaDeg E N_E) := by ring
  have hpos_ENE : 0 < ramificationIdx E N_E * inertiaDeg E N_E :=
    Nat.mul_pos (Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := E) (L := N_E)))
      (inertiaDeg_pos (K := E) (L := N_E))
  have hcancel :
      ringExpChar 𝓀[K] ^ a * (ramificationIdx K E * inertiaDeg K E) =
        ringExpChar 𝓀[K] ^ b * Module.finrank K E :=
    Nat.eq_of_mul_eq_mul_right hpos_ENE hmul_eq
  have hpos_KE : 0 < ramificationIdx K E * inertiaDeg K E :=
    Nat.mul_pos (Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := K) (L := E)))
      (inertiaDeg_pos (K := K) (L := E))
  have hle_KE : ramificationIdx K E * inertiaDeg K E ≤ Module.finrank K E :=
    ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := E)
  obtain ⟨n, hn⟩ :=
    exists_eq_pow_mul_of_pow_mul_eq (ringExpChar_eq_one_or_prime 𝓀[K]) hpos_KE hle_KE hcancel
  refine ⟨n, ?_⟩
  rw [hdeg_eq, he_eq, hf_eq, hn, mul_assoc]

end HenselianGeneral

end ValuativeExtension
