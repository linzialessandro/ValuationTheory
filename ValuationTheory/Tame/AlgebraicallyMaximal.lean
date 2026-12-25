/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.TameFields

/-!
# Algebraically maximal fields and Kuhlmann, Lemma 13.37 and Corollary 13.38 (§13.9)

Let `(K, v)` be a henselian valued field and let `p = ringExpChar 𝓀[K]`. Algebraic extensions
of `K` are read inside `K̃ = AlgebraicClosure K`, with the unique extension of `v`.

* `ValuativeRel.IsAlgebraicallyMaximal` : `K` admits no proper immediate algebraic extension
  (Kuhlmann, §11, the sentence before Lemma 11.30).
* `ValuativeRel.IsClosedUnderPurelyWildPthRoots` : every purely wild extension `K(b)/K` with
  `b ^ p ∈ K` is trivial (Kuhlmann, Lemma 13.37 (3)).
* `ValuativeRel.IsTameField.isAlgebraicallyMaximal_and_perfectField` : in characteristic `p > 0`,
  every tame field is algebraically maximal and perfect (Kuhlmann, Corollary 13.38, forward
  direction).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11 and §13.9.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable (K) in
/-- A henselian valued field `(K, v)` is **algebraically maximal** if it admits no proper
immediate algebraic extension (Kuhlmann, §11, the sentence before Lemma 11.30). Algebraic
extensions are read inside `K̃`, with the unique extension of `v`. -/
def IsAlgebraicallyMaximal : Prop :=
  ∀ L : IntermediateField K K̃,
    (letI := absoluteValuativeRel K
     haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
     letI := ValuativeRel.comap (algebraMap L K̃)
     haveI : ValuativeExtension K L :=
       ValuativeExtension.valuativeExtension_of_intermediateField L
     ValuativeExtension.IsImmediate K L) → L = ⊥

variable (K) in
/-- A henselian valued field `(K, v)` is **closed under purely wild extensions by `p`-th roots**,
for `p = ringExpChar 𝓀[K]`: every purely wild extension `K(b)/K` with `b ^ p ∈ K` is trivial
(Kuhlmann, Lemma 13.37 (3)). -/
def IsClosedUnderPurelyWildPthRoots : Prop :=
  ∀ b : K̃, b ^ ringExpChar 𝓀[K] ∈ (⊥ : IntermediateField K K̃) →
    IsPurelyWild K K⟮b⟯ → b ∈ (⊥ : IntermediateField K K̃)

/-- **Kuhlmann, Lemma 13.37** (`1 ⇒ 2`): every purely wild algebraic extension of a tame field is
trivial. -/
theorem IsTameField.eq_bot_of_isPurelyWild (hK : IsTameField K) {L : IntermediateField K K̃}
    (hL : IsPurelyWild K L) : L = ⊥ := by
  have hKr : absoluteRamificationField K = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hK
  have hinf : L ⊓ absoluteRamificationField K = ⊥ :=
    inf_absoluteRamificationField_eq_bot_of_isPurelyWild hL
  rwa [hKr, inf_top_eq] at hinf

/-- **Kuhlmann, Lemma 13.37** (remark in `2 ⇒ 3`): every immediate algebraic extension of a
henselian valued field is purely wild. -/
theorem isPurelyWild_of_isImmediate (L : IntermediateField K K̃)
    (h : letI := absoluteValuativeRel K
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap L K̃)
      haveI : ValuativeExtension K L :=
        ValuativeExtension.valuativeExtension_of_intermediateField L
      ValuativeExtension.IsImmediate K L) : IsPurelyWild K L := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, hγ⟩ := h.1 u.1
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hγ
      exact u.ne_zero hγ.symm
    have hmem : u ∈ ValuativeExtension.valueGroupSubgroup K L :=
      ⟨Units.mk0 γ hγ0, Units.ext hγ⟩
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one, QuotientGroup.eq_one_iff]
    exact hmem
  · refine ⟨⟨fun y ↦ ?_⟩, fun y _ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := h.2 y
      exact isIntegral_algebraMap
    · obtain ⟨r, rfl⟩ := h.2 y
      exact ⟨r, rfl⟩

/-- **Kuhlmann, Lemma 13.37** (`2 ⇒ 3`, algebraically maximal part): if every purely wild
algebraic extension of `K` is trivial, then `K` is algebraically maximal. -/
theorem isAlgebraicallyMaximal_of_forall_isPurelyWild
    (h : ∀ L : IntermediateField K K̃, IsPurelyWild K L → L = ⊥) :
    IsAlgebraicallyMaximal K :=
  fun L hL ↦ h L (isPurelyWild_of_isImmediate L hL)

/-- **Kuhlmann, Lemma 13.37** (`2 ⇒ 3`, `p`-th root closure part): if every purely wild
algebraic extension of `K` is trivial, then `K` is closed under purely wild extensions by `p`-th
roots. -/
theorem isClosedUnderPurelyWildPthRoots_of_forall_isPurelyWild
    (h : ∀ L : IntermediateField K K̃, IsPurelyWild K L → L = ⊥) :
    IsClosedUnderPurelyWildPthRoots K :=
  fun b _ hpw ↦ (h K⟮b⟯ hpw) ▸ mem_adjoin_simple_self K b

/-- **Kuhlmann, Lemma 13.37** (`3 ⇒ 4`, perfectness part): a henselian valued field closed under
purely wild extensions by `p`-th roots is perfect. -/
theorem IsClosedUnderPurelyWildPthRoots.perfectField
    (h : IsClosedUnderPurelyWildPthRoots K) : PerfectField K := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize hpdef : ringExpChar K = q at hExpK
  cases hExpK with
  | zero => exact inferInstance
  | prime hq_prime =>
    have : Fact q.Prime := ⟨hq_prime⟩
    have : ExpChar K q := .prime hq_prime
    have : CharP K̃ q := charP_of_injective_algebraMap (algebraMap K K̃).injective q
    have hchar_res : CharP 𝓀[K] q := by
      refine (CharP.charP_iff_prime_eq_zero hq_prime).mpr ?_
      have hq0 : (q : 𝒪[K]) = 0 := Subtype.ext (by simp)
      rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hq0, map_zero]
    have : ExpChar 𝓀[K] q := .prime hq_prime
    have heq : ringExpChar 𝓀[K] = q := ringExpChar.eq 𝓀[K] q
    have : PerfectRing K q := PerfectRing.ofSurjective K q fun a ↦ by
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ a) hq_prime.pos
      let M : IntermediateField K K̃ :=
        { carrier := {x : K̃ | x ^ q ∈ (⊥ : IntermediateField K K̃)}
          add_mem' := fun {x y} hx hy ↦ by
            change (x + y) ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [add_pow_char]
            exact add_mem hx hy
          mul_mem' := fun {x y} hx hy ↦ by
            change (x * y) ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [mul_pow]
            exact mul_mem hx hy
          zero_mem' := by
            change (0 : K̃) ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [zero_pow hq_prime.ne_zero]
            exact zero_mem _
          one_mem' := by
            change (1 : K̃) ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [one_pow]
            exact one_mem _
          inv_mem' := fun {x} hx ↦ by
            change x⁻¹ ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [inv_pow]
            exact inv_mem hx
          algebraMap_mem' := fun r ↦ by
            change (algebraMap K K̃ r) ^ q ∈ (⊥ : IntermediateField K K̃)
            rw [← map_pow]
            exact ⟨r ^ q, rfl⟩ }
      have hle : K⟮b⟯ ≤ M := adjoin_simple_le_iff.mpr <| by
        change b ^ q ∈ (⊥ : IntermediateField K K̃)
        rw [hb]
        exact ⟨a, rfl⟩
      have hpi : IsPurelyInseparable K K⟮b⟯ := by
        rw [isPurelyInseparable_iff_pow_mem K q]
        intro x
        obtain ⟨c, hc⟩ := hle x.2
        refine ⟨1, c, Subtype.ext ?_⟩
        simpa [pow_one] using hc
      have hinf : K⟮b⟯ ⊓ absoluteRamificationField K = ⊥ := by
        refine le_antisymm ?_ bot_le
        intro x hx
        have hsep : IsSeparable K x :=
          mem_separableClosure_iff.mp (absoluteRamificationField_le_separableClosure K hx.2)
        have hsep' : IsSeparable K (⟨x, hx.1⟩ : K⟮b⟯) := by
          rw [IsSeparable, ← minpoly.algHom_eq (K⟮b⟯.val) (K⟮b⟯.val.injective)]
          exact hsep
        obtain ⟨c, hc⟩ := IsPurelyInseparable.inseparable K (⟨x, hx.1⟩ : K⟮b⟯) hsep'
        exact ⟨c, congrArg Subtype.val hc⟩
      have hpw : IsPurelyWild K K⟮b⟯ := isPurelyWild_of_inf_absoluteRamificationField_eq_bot hinf
      have hb_pow : b ^ ringExpChar 𝓀[K] ∈ (⊥ : IntermediateField K K̃) := by
        rw [heq, hb]
        exact ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := h b hb_pow hpw
      change algebraMap K K̃ c = b at hc
      refine ⟨c, ?_⟩
      apply (algebraMap K K̃).injective
      rw [frobenius_def, map_pow, hc, hb]
    exact PerfectRing.toPerfectField K q

/-- **Kuhlmann, Lemma 13.37** (`3 ⇒ 4`, `p`-divisibility of the value group): the value group of a
henselian valued field closed under purely wild extensions by `p`-th roots is `p`-divisible, for
`p = ringExpChar 𝓀[K]`. -/
theorem IsClosedUnderPurelyWildPthRoots.exists_pow_eq
    (h : IsClosedUnderPurelyWildPthRoots K) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ := by
  set p := ringExpChar 𝓀[K]
  have hp_cases : p = 1 ∨ p.Prime := ringExpChar_eq_one_or_prime 𝓀[K]
  rcases hp_cases with hp1 | hp
  · exact ⟨γ, by rw [hp1, pow_one]⟩
  · by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := valuation_surjective (K := K) γ.1
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact γ.ne_zero hx.symm
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ x) hp.pos
    let L : IntermediateField K K̃ := K⟮b⟯
    let := absoluteValuativeRel K
    have : ValuativeExtension K K̃ := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap L K̃)
    have : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    have hint : IsIntegral K b := (Algebra.IsAlgebraic.isAlgebraic (R := K) b).isIntegral
    have : FiniteDimensional K L := adjoin.finiteDimensional hint
    have hrank : Module.finrank K L ≤ p := by
      rw [adjoin.finrank hint]
      have hdvd : minpoly K b ∣ Polynomial.X ^ p - Polynomial.C x :=
        minpoly.dvd K b (by simp [hb])
      have hne : Polynomial.X ^ p - Polynomial.C x ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero hp.pos x
      calc (minpoly K b).natDegree
          ≤ (Polynomial.X ^ p - Polynomial.C x).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hne
        _ = p := Polynomial.natDegree_X_pow_sub_C x
    let bL : L := ⟨b, mem_adjoin_simple_self K b⟩
    have hbL0 : bL ≠ 0 := by
      intro h0
      have hb0 : b = 0 := congrArg Subtype.val h0
      rw [hb0, zero_pow hp.ne_zero] at hb
      exact hx0 ((algebraMap K K̃).injective (by simpa using hb.symm))
    let u : (ValueGroupWithZero L)ˣ :=
      Units.mk0 (valuation L bL) ((Valuation.ne_zero_iff _).mpr hbL0)
    have hup : u ^ p = Units.map (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom γ := by
      apply Units.ext
      change (valuation L bL) ^ p = ValuativeExtension.mapValueGroupWithZero K L γ.1
      rw [← map_pow, ← hx, ValuativeExtension.mapValueGroupWithZero_valuation]
      congr 1
      exact Subtype.ext hb
    let q : ValuativeExtension.valueGroupQuotient K L := QuotientGroup.mk u
    have hqp : q ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨γ, hup.symm⟩
    have hq1 : q ≠ 1 := by
      intro h1
      rw [QuotientGroup.eq_one_iff] at h1
      obtain ⟨δ, hδ⟩ := h1
      apply hno δ
      apply Units.ext
      apply (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L)).injective
      have h1' : (Units.map (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom
          (δ ^ p)).1 =
          (Units.map (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom γ).1 := by
        rw [map_pow, hδ, hup]
      exact h1'
    have hord : orderOf q = p := by
      have hdvd : orderOf q ∣ p := orderOf_dvd_of_pow_eq_one hqp
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | heq
      · exact (hq1 (orderOf_eq_one_iff.mp h1)).elim
      · exact heq
    have : Finite (ValuativeExtension.valueGroupQuotient K L) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := L)
    have hcard_eq : Nat.card (ValuativeExtension.valueGroupQuotient K L) =
        ValuativeExtension.ramificationIdx K L := by
      rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card]
    have hp_dvd_e : p ∣ ValuativeExtension.ramificationIdx K L := by
      rw [← hord, ← hcard_eq]
      exact orderOf_dvd_natCard q
    have he_ne : ValuativeExtension.ramificationIdx K L ≠ 0 :=
      ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := L)
    have hp_le_e : p ≤ ValuativeExtension.ramificationIdx K L :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero he_ne) hp_dvd_e
    have hf_pos : 0 < ValuativeExtension.inertiaDeg K L :=
      ValuativeExtension.inertiaDeg_pos (K := K) (L := L)
    have hineq : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L ≤
        Module.finrank K L :=
      ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)
    have he_eq : ValuativeExtension.ramificationIdx K L = p := by nlinarith
    have hf_eq : ValuativeExtension.inertiaDeg K L = 1 := by nlinarith [hp.pos]
    have hpw : IsPurelyWild K L := by
      refine ⟨?_, ?_⟩
      · exact IsPGroup.of_card (n := 1) (by rw [pow_one, hcard_eq, he_eq])
      · have : Module.Finite 𝓀[K] 𝓀[L] :=
          ValuativeExtension.finite_residueField_extension (K := K) (L := L)
        have hrange : LinearMap.range (Algebra.linearMap 𝓀[K] 𝓀[L]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [LinearMap.finrank_range_of_inj (algebraMap 𝓀[K] 𝓀[L]).injective,
            Module.finrank_self]
          exact hf_eq.symm
        have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) := by
          intro y
          have hy : y ∈ LinearMap.range (Algebra.linearMap 𝓀[K] 𝓀[L]) := by
            rw [hrange]
            trivial
          exact hy
        refine ⟨⟨fun y ↦ ?_⟩, fun y _ ↦ ?_⟩
        · obtain ⟨r, rfl⟩ := hsurj y
          exact isIntegral_algebraMap
        · obtain ⟨r, rfl⟩ := hsurj y
          exact ⟨r, rfl⟩
    have hb_pow : b ^ p ∈ (⊥ : IntermediateField K K̃) := ⟨x, hb.symm⟩
    obtain ⟨c, hc⟩ := h b hb_pow hpw
    change algebraMap K K̃ c = b at hc
    have hcL : algebraMap K L c = bL := Subtype.ext hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcL
      exact hbL0 hcL.symm
    apply hq1
    rw [QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation K c) ((Valuation.ne_zero_iff _).mpr hc0), Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero K L (valuation K c) = valuation L bL
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, hcL]

/-- **Kuhlmann, Lemma 13.37** (`1 ⇒ 3`, algebraically maximal part): every tame field is
algebraically maximal. -/
theorem IsTameField.isAlgebraicallyMaximal (hK : IsTameField K) : IsAlgebraicallyMaximal K :=
  isAlgebraicallyMaximal_of_forall_isPurelyWild fun _ hL ↦ hK.eq_bot_of_isPurelyWild hL

/-- **Kuhlmann, Lemma 13.37** (`1 ⇒ 3`, `p`-th root closure part): every tame field is closed
under purely wild extensions by `p`-th roots. -/
theorem IsTameField.isClosedUnderPurelyWildPthRoots (hK : IsTameField K) :
    IsClosedUnderPurelyWildPthRoots K :=
  isClosedUnderPurelyWildPthRoots_of_forall_isPurelyWild fun _ hL ↦ hK.eq_bot_of_isPurelyWild hL

/-- **Kuhlmann, Lemma 13.37** (`1 ⇒ 4`, `p`-divisibility of the value group): the value group of a
tame field is `p`-divisible, for `p = ringExpChar 𝓀[K]`. -/
theorem IsTameField.exists_pow_eq (hK : IsTameField K) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ :=
  hK.isClosedUnderPurelyWildPthRoots.exists_pow_eq γ

/-! ### Corollary 13.38 -/

/-- **Kuhlmann, Corollary 13.38** (forward direction): a tame valued field of characteristic
`p > 0` is algebraically maximal and perfect.

The characteristic hypothesis (`p`, `Fact p.Prime`, `CharP K p`) is not needed for this direction;
the converse, which needs it, is not formalized here because it relies on Theorem 13.31. -/
theorem IsTameField.isAlgebraicallyMaximal_and_perfectField (p : ℕ) [Fact p.Prime] [CharP K p]
    (hK : IsTameField K) : IsAlgebraicallyMaximal K ∧ PerfectField K :=
  ⟨hK.isAlgebraicallyMaximal, hK.perfectField⟩

end ValuativeRel
