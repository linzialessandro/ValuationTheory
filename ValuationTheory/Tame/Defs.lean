/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Defectless
public import ValuationTheory.Defect.ResidueCharZero
public import ValuationTheory.Ostrowski.Invariants
public import ValuationTheory.Ramification.Absolute

/-!
# Tame and purely wild extensions (Kuhlmann, §13.1)

Let `(K, v)` be a henselian valued field and let `p = ringExpChar 𝓀[K]` be the characteristic
exponent of its residue field. An algebraic extension `L/K` inside `AlgebraicClosure K` is
**tame** when every finite subextension `E/K` satisfies

* (TE1) `e(E/K)` is coprime to `p`,
* (TE2) `𝓀[E]/𝓀[K]` is separable,
* (TE3) `E/K` is defectless.

It is **purely wild** when

* (PW1) `vL/vK` is a `p`-group,
* (PW2) `𝓀[L]/𝓀[K]` is purely inseparable.

An algebraic extension is **unramified** when `vL = vK`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable (K) in
/-- (TE1) for the unique extension of `v` to `E` (Kuhlmann, §13.1). -/
def RamificationIdxCoprime (E : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K
  haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap E K̃)
  haveI : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  Nat.Coprime (ValuativeExtension.ramificationIdx K E) (ringExpChar 𝓀[K])

variable (K) in
/-- (TE2) for the unique extension of `v` to `E` (Kuhlmann, §13.1). -/
def ResidueFieldSeparable (E : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K
  haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap E K̃)
  haveI : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  Algebra.IsSeparable 𝓀[K] 𝓀[E]

variable (K) in
/-- (TE1)–(TE3) for one extension `E/K`, under the unique extension of `v`
(Kuhlmann, §13.1). -/
def SatisfiesTameExtensionConditions (E : IntermediateField K K̃) : Prop :=
  RamificationIdxCoprime K E ∧ ResidueFieldSeparable K E ∧ IsDefectlessIn K E

variable (K) in
/-- An algebraic extension `L/K` of a henselian valued field is **tame** when every finite
subextension satisfies (TE1), (TE2) and (TE3) (Kuhlmann, §13.1). -/
def IsTame (L : IntermediateField K K̃) : Prop :=
  ∀ E : IntermediateField K K̃, E ≤ L → FiniteDimensional K E →
    SatisfiesTameExtensionConditions K E

variable (K) in
/-- An algebraic extension `L/K` of a henselian valued field is **unramified** when `vL = vK`
(Kuhlmann, §13.1, the sentence preceding Theorem 13.3). -/
def IsUnramified (L : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K
  haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap L K̃)
  haveI : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  Function.Surjective (ValuativeExtension.mapValueGroupWithZero K L)

variable (K) in
/-- An algebraic extension `L/K` of a henselian valued field is **purely wild** when `vL/vK` is a
`p`-group and `𝓀[L]/𝓀[K]` is purely inseparable, for `p = ringExpChar 𝓀[K]`
(Kuhlmann, §13.1, (PW1) and (PW2)). -/
def IsPurelyWild (L : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K
  haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap L K̃)
  haveI : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  IsPGroup (ringExpChar 𝓀[K])
      ((ValueGroupWithZero L)ˣ ⧸ ValuativeExtension.valueGroupSubgroup K L) ∧
    IsPurelyInseparable 𝓀[K] 𝓀[L]

/-- `ringExpChar` of a field is `1` or a prime. (Kuhlmann, §13.1) -/
theorem ringExpChar_eq_one_or_prime (R : Type*) [Field R] :
    ringExpChar R = 1 ∨ (ringExpChar R).Prime := by
  unfold ringExpChar
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | h0
  · right
    have hne : ringChar R ≠ 0 := hp.ne_zero
    rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hne)]
    exact hp
  · left
    simp [h0]

omit [ValuativeRel K] [IsHenselian K] in
/-- An intermediate field contained in an upper bound whenever each of its finite subextensions
is, is itself contained in that bound. (Kuhlmann, §13.1) -/
theorem le_of_forall_finiteDimensional_le {L M : IntermediateField K K̃}
    (h : ∀ E : IntermediateField K K̃, E ≤ L → FiniteDimensional K E → E ≤ M) :
    L ≤ M := by
  intro x hx
  let E : IntermediateField K K̃ := IntermediateField.adjoin K ({x} : Set K̃)
  have hE : E ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have hfin : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  exact h E hE hfin (IntermediateField.mem_adjoin_simple_self K x)

/-- Every subextension of a tame extension is tame (Kuhlmann, §13.1). -/
theorem IsTame.of_le {L M : IntermediateField K K̃} (hM : IsTame K M) (hLM : L ≤ M) :
    IsTame K L :=
  fun E hE hfin ↦ hM E (hE.trans hLM) hfin

section Bot

private theorem comap_botEquiv :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    let B : IntermediateField K K̃ := ⊥
    letI := ValuativeRel.comap (algebraMap B K̃)
    ValuativeRel.comap (IntermediateField.botEquiv K K̃).toRingHom =
      (inferInstance : ValuativeRel B) := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let B : IntermediateField K K̃ := ⊥
  let := ValuativeRel.comap (algebraMap B K̃)
  let e : B ≃ₐ[K] K := IntermediateField.botEquiv K K̃
  ext a b
  rw [ValuativeRel.comap_vle_iff]
  change e a ≤ᵥ e b ↔ a ≤ᵥ b
  rw [show (a ≤ᵥ b) ↔ ((a : K̃) ≤ᵥ (b : K̃)) by
    rw [ValuativeRel.comap_vle_iff]; rfl]
  have hcoe (x : B) : (x : K̃) = algebraMap K K̃ (e x) := by
    conv_lhs => rw [← e.symm_apply_apply x]
    rw [IntermediateField.botEquiv_symm]
    exact (IsScalarTower.algebraMap_apply K B K̃ (e x)).symm
  rw [hcoe a, hcoe b, ValuativeExtension.vle_iff_vle]

/-- The bottom extension has ramification index `1` (Kuhlmann, §13.1). -/
theorem ramificationIdx_bot :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
    haveI : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.ramificationIdx K (⊥ : IntermediateField K K̃) = 1 := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let B : IntermediateField K K̃ := ⊥
  let := ValuativeRel.comap (algebraMap B K̃)
  have : ValuativeExtension K B :=
    ValuativeExtension.valuativeExtension_of_intermediateField B
  let e : B ≃ₐ[K] K := IntermediateField.botEquiv K K̃
  have he := comap_botEquiv (K := K)
  rw [ValuativeExtension.ramificationIdx_eq_of_algEquiv e he,
    ValuativeExtension.ramificationIdx_self]

/-- The bottom extension has inertia degree `1` (Kuhlmann, §13.1). -/
theorem inertiaDeg_bot :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
    haveI : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.inertiaDeg K (⊥ : IntermediateField K K̃) = 1 := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let B : IntermediateField K K̃ := ⊥
  let := ValuativeRel.comap (algebraMap B K̃)
  have : ValuativeExtension K B :=
    ValuativeExtension.valuativeExtension_of_intermediateField B
  let e : B ≃ₐ[K] K := IntermediateField.botEquiv K K̃
  have he := comap_botEquiv (K := K)
  rw [ValuativeExtension.inertiaDeg_eq_of_algEquiv e he, ValuativeExtension.inertiaDeg_self]

/-- The bottom extension satisfies (TE1)–(TE3) (Kuhlmann, §13.1). -/
theorem satisfiesTameExtensionConditions_bot :
    SatisfiesTameExtensionConditions K (⊥ : IntermediateField K K̃) := by
  refine ⟨?_, ?_, isDefectlessIn_bot K K̃⟩
  · simp [RamificationIdxCoprime, ramificationIdx_bot]
  · let := absoluteValuativeRel K
    have : ValuativeExtension K K̃ := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
    have : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    have hdeg := inertiaDeg_bot (K := K)
    rw [ValuativeExtension.inertiaDeg_eq_one_iff] at hdeg
    have hsep : Algebra.IsSeparable 𝓀[K] 𝓀[(⊥ : IntermediateField K K̃)] := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hdeg x
      exact isSeparable_algebraMap a
    simpa [ResidueFieldSeparable] using hsep

/-- The trivial extension is tame (Kuhlmann, §13.1). -/
theorem isTame_bot : IsTame K (⊥ : IntermediateField K K̃) := by
  intro E hE _
  have hbot : E = ⊥ := eq_bot_iff.mpr hE
  simpa [hbot] using satisfiesTameExtensionConditions_bot (K := K)

/-- The trivial extension is unramified (Kuhlmann, §13.1). -/
theorem isUnramified_bot : IsUnramified K (⊥ : IntermediateField K K̃) := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
  have : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  exact (ValuativeExtension.ramificationIdx_eq_one_iff).mp (ramificationIdx_bot (K := K))

/-- The trivial extension is purely wild (Kuhlmann, §13.1). -/
theorem isPurelyWild_bot : IsPurelyWild K (⊥ : IntermediateField K K̃) := by
  unfold IsPurelyWild
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
  have : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  refine ⟨?_, ?_⟩
  · have hidx := ramificationIdx_bot (K := K)
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_one] at hidx
    have hsub : Subsingleton
        ((ValueGroupWithZero (⊥ : IntermediateField K K̃))ˣ ⧸
          ValuativeExtension.valueGroupSubgroup K (⊥ : IntermediateField K K̃)) := by
      simp [ValuativeExtension.valueGroupSubgroup, hidx]
    exact IsPGroup.of_subsingleton _ _
  · have hdeg := inertiaDeg_bot (K := K)
    rw [ValuativeExtension.inertiaDeg_eq_one_iff] at hdeg
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] (ringExpChar 𝓀[K])]
    intro x
    obtain ⟨a, rfl⟩ := hdeg x
    exact ⟨0, a, by simp⟩

end Bot

/-- If the residue field has characteristic zero, every algebraic extension is tame
(Kuhlmann, §13.1, using Theorem 11.23). -/
theorem isTame_of_charZero_residueField [CharZero 𝓀[K]] (L : IntermediateField K K̃) :
    IsTame K L := by
  intro E _ hfin
  refine ⟨?_, ?_, isDefectlessIn_of_charZero_residueField K E⟩
  · have hp : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
    simp [RamificationIdxCoprime]
  · let := absoluteValuativeRel K
    have : ValuativeExtension K K̃ := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap E K̃)
    have : ValuativeExtension K E :=
      ValuativeExtension.valuativeExtension_of_intermediateField E
    have : Module.Finite 𝓀[K] 𝓀[E] :=
      ValuativeExtension.finite_residueField_extension (K := K) (L := E)
    have hsep : Algebra.IsSeparable 𝓀[K] 𝓀[E] := inferInstance
    simpa [ResidueFieldSeparable] using hsep

end ValuativeRel
