/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.TameCharacterization
public import ValuationTheory.Tame.ArtinSchreierPurelyWild
public import ValuationTheory.Tame.DefectShift
public import ValuationTheory.Tame.DefectlessCompositum

/-!
# Separably tame fields (Kuhlmann, §13.10)

Formalizes the core theory of separably tame fields from Kuhlmann, §13.10:
* Definitions of **separably defectless** (`IsSeparablyDefectless`) and
  **separable-algebraically maximal** (`IsSeparableAlgebraicallyMaximal`) valued fields,
  together with the basic implications in the introduction of §13.10.
* **Lemma 13.43**: a henselian field is defectless (resp. separably defectless) if and only if
  every finite (resp. finite separable) purely wild extension is defectless.
* **Lemma 13.44**: 4-way TFAE characterization of separably tame fields in characteristic `p > 0`
  (and 3-way TFAE across all characteristics).
* **Corollary 13.45**: for a separably tame field `(K, v)`, the perfect hull `K^{1/p^∞}` is the
  unique maximal algebraic purely wild extension of `(K, v)`, every immediate algebraic extension
  is contained in `K^{1/p^∞}` (hence purely inseparable), and (for nontrivial `v`) `(K, v)` is
  dense in `(K^{1/p^∞}, v)`.
* **Lemma 13.46**: `(K, v)` is separably tame if and only if `(K^{1/p^∞}, v)` is tame;
  consequently (for nontrivial `v`), if `(K^{1/p^∞}, v)` is tame then `(K, v)` is dense in
  `(K^{1/p^∞}, v)`.

## Deferred items

* The approximation-type remark at the end of Corollary 13.45 awaits approximation-type
  infrastructure.
* Lemma 13.47 awaits place-decomposition / coarsening preservation of algebraic maximality.
* Lemma 13.48 awaits Lemma 13.40 (which in turn awaits Lemma 9.26).
* Corollaries 13.49–13.50 await Corollaries 13.41–13.42 (Chapter 6).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.10, Lemmas 13.43–13.46 and
  Corollary 13.45 (pp. 343–345).
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

section Definitions
/-- A valued field `(K, v)` is **separably defectless** if every finite separable extension of
`K` is defectless (**Kuhlmann, §13.10**). -/
class IsSeparablyDefectless (K : Type u) [Field K] [ValuativeRel K] : Prop where
  /-- `K` is defectless in every finite separable intermediate field of `K̃ / K`. -/
  isDefectlessIn_intermediateField :
    ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
      L ≤ separableClosure K (AlgebraicClosure K) → IsDefectlessIn K L
/-- A henselian valued field `(K, v)` is **separable-algebraically maximal** if it admits no
proper immediate separable algebraic extension inside `K̃` (**Kuhlmann, §13.10**). -/
def IsSeparableAlgebraicallyMaximal (K : Type u) [Field K] [ValuativeRel K]
    [IsHenselian K] : Prop :=
  ∀ L : IntermediateField K (AlgebraicClosure K),
    L ≤ separableClosure K (AlgebraicClosure K) → IsImmediateIntermediate (K := K) L → L = ⊥
variable {K : Type u} [Field K] [ValuativeRel K]
/-- Every defectless valued field is separably defectless (**Kuhlmann, §13.10**). -/
theorem IsDefectless.isSeparablyDefectless [IsDefectless K] : IsSeparablyDefectless K :=
  ⟨fun L _ _ ↦ IsDefectless.isDefectlessIn_intermediateField L⟩
variable [IsHenselian K]
/-- Every algebraically maximal henselian valued field is separable-algebraically maximal
(**Kuhlmann, §13.10**). -/
theorem IsAlgebraicallyMaximal.isSeparableAlgebraicallyMaximal (hK : IsAlgebraicallyMaximal K) :
    IsSeparableAlgebraicallyMaximal K :=
  fun L _ himm ↦ hK L himm
/-- Every henselian separably defectless valued field is separable-algebraically maximal
(**Kuhlmann, §13.10**). -/
theorem IsSeparablyDefectless.isSeparableAlgebraicallyMaximal [IsSeparablyDefectless K] :
    IsSeparableAlgebraicallyMaximal K := by
  intro L hsep himm; let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField L; refine le_antisymm (fun x hx ↦ ?_) bot_le
  let E : IntermediateField K (AlgebraicClosure K) := K⟮x⟯
  let := ValuativeRel.comap (algebraMap E (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField E
  let : Algebra E L := (inclusion (adjoin_simple_le_iff.mpr hx)).toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe (adjoin_simple_le_iff.mpr hx)
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions (K := K) (L := E)
  have ⟨heL, hfL⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  have hfin1 := finrank_eq_one_of_isImmediate_of_isDefectlessIn K E
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨Nat.eq_one_of_mul_eq_one_right <| (ramificationIdx_mul_ramificationIdx (F := E)).trans heL,
       Nat.eq_one_of_mul_eq_one_right <| (inertiaDeg_mul_inertiaDeg (F := E)).trans hfL⟩)
    (IsSeparablyDefectless.isDefectlessIn_intermediateField E
      ((adjoin_simple_le_iff.mpr hx).trans hsep))
  have hrange : LinearMap.range (Algebra.linearMap K E) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj (algebraMap K E).injective, Module.finrank_self, hfin1])
  obtain ⟨k, hk⟩ : (⟨x, mem_adjoin_simple_self K x⟩ : E) ∈
      LinearMap.range (Algebra.linearMap K E) := by rw [hrange]; trivial
  exact ⟨k, congrArg Subtype.val hk⟩
/-- Every separably tame field is separably defectless (**Kuhlmann, §13.10**). -/
theorem IsSeparablyTameField.isSeparablyDefectless (hK : IsSeparablyTameField K) :
    IsSeparablyDefectless K := ⟨fun L _ hL ↦ (hK L hL inferInstance).2.2⟩
/-- Every separably tame field is separable-algebraically maximal (**Kuhlmann, §13.10**). -/
theorem IsSeparablyTameField.isSeparableAlgebraicallyMaximal (hK : IsSeparablyTameField K) :
    IsSeparableAlgebraicallyMaximal K :=
  have : IsSeparablyDefectless K := hK.isSeparablyDefectless
  IsSeparablyDefectless.isSeparableAlgebraicallyMaximal
end Definitions

section MainResults
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
local notation "K̃" => AlgebraicClosure K
local notation "Kˢᵉᵖ" => separableClosure K (AlgebraicClosure K)
section Lemma13_43
omit [ValuativeRel K] [IsHenselian K] in
private def extendScalarsAlgEquiv {E L : IntermediateField K K̃} (hEL : E ≤ L) :
    IntermediateField.extendScalars hEL ≃ₐ[K] L :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
omit [ValuativeRel K] [IsHenselian K] in
private theorem exists_finiteDimensional_le_sup {A B : IntermediateField K K̃}
    (L : IntermediateField K K̃) [FiniteDimensional K L] (hL : L ≤ A ⊔ B) :
    ∃ (A₀ B₀ : IntermediateField K K̃), FiniteDimensional K A₀ ∧ FiniteDimensional K B₀ ∧
      A₀ ≤ A ∧ B₀ ≤ B ∧ L ≤ A₀ ⊔ B₀ := by
  classical
  let P (x : K̃) : Prop := ∃ (sA sB : Finset K̃), (∀ a ∈ sA, a ∈ A) ∧ (∀ b ∈ sB, b ∈ B) ∧
    x ∈ IntermediateField.adjoin K ((sA ∪ sB : Finset K̃) : Set K̃)
  have hbin : ∀ {x y : K̃}, P x → P y → ∃ (sA sB : Finset K̃), (∀ a ∈ sA, a ∈ A) ∧
      (∀ b ∈ sB, b ∈ B) ∧ x ∈ IntermediateField.adjoin K ((sA ∪ sB : Finset K̃) : Set K̃) ∧
      y ∈ IntermediateField.adjoin K ((sA ∪ sB : Finset K̃) : Set K̃) := by
    rintro x y ⟨sA₁, sB₁, hA₁, hB₁, hx⟩ ⟨sA₂, sB₂, hA₂, hB₂, hy⟩
    have hmono : ∀ {s t : Finset K̃}, s ⊆ t → adjoin K (s : Set K̃) ≤ adjoin K (t : Set K̃) :=
      fun hst ↦ adjoin_le_iff.mpr fun z hz ↦ subset_adjoin K _ (Finset.coe_subset.mpr hst hz)
    refine ⟨sA₁ ∪ sA₂, sB₁ ∪ sB₂, fun a ha ↦ (Finset.mem_union.mp ha).elim (hA₁ a) (hA₂ a),
      fun b hb ↦ (Finset.mem_union.mp hb).elim (hB₁ b) (hB₂ b),
      hmono (Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left) hx,
      hmono (Finset.union_subset_union Finset.subset_union_right Finset.subset_union_right) hy⟩
  let S : IntermediateField K K̃ :=
    { carrier := {x : K̃ | P x}
      mul_mem' := fun hx hy ↦ let ⟨sA, sB, hA, hB, hx', hy'⟩ := hbin hx hy
        ⟨sA, sB, hA, hB, mul_mem hx' hy'⟩
      add_mem' := fun hx hy ↦ let ⟨sA, sB, hA, hB, hx', hy'⟩ := hbin hx hy
        ⟨sA, sB, hA, hB, add_mem hx' hy'⟩
      algebraMap_mem' := fun r ↦ ⟨∅, ∅, by simp, by simp, IntermediateField.algebraMap_mem _ r⟩
      inv_mem' := fun _ ⟨sA, sB, hA, hB, hx⟩ ↦ ⟨sA, sB, hA, hB, inv_mem hx⟩ }
  have hAB : A ⊔ B ≤ S := sup_le
    (fun a ha ↦ ⟨{a}, ∅, by simpa using ha, by simp, IntermediateField.subset_adjoin K _ (by simp)⟩)
    (fun b hb ↦ ⟨∅, {b}, by simp, by simpa using hb, IntermediateField.subset_adjoin K _ (by simp)⟩)
  let b := Module.finBasis K L
  choose sA sB hA hB hb using fun i : Fin (Module.finrank K L) ↦ hAB (hL (b i).2)
  let tA : Finset K̃ := Finset.univ.biUnion sA; let tB : Finset K̃ := Finset.univ.biUnion sB
  have hint : ∀ y : K̃, IsIntegral K y := fun y ↦ (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let A₀ := adjoin K (tA : Set K̃); let B₀ := adjoin K (tB : Set K̃)
  refine ⟨A₀, B₀, finiteDimensional_adjoin fun y _ ↦ hint y,
    finiteDimensional_adjoin fun y _ ↦ hint y,
    adjoin_le_iff.mpr fun y hy ↦
      let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy); hA i y hi,
    adjoin_le_iff.mpr fun y hy ↦
      let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy); hB i y hi, fun x hx ↦ ?_⟩
  rw [show x = ∑ i, algebraMap K K̃ (b.repr ⟨x, hx⟩ i) * (b i : K̃) by
    simpa [Algebra.smul_def] using congrArg (fun z : L ↦ (z : K̃)) (b.sum_repr ⟨x, hx⟩).symm]
  refine _root_.sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) <|
    (adjoin_le_iff.mpr fun z hz ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hz)).elim
      (fun h ↦ (le_sup_left : A₀ ≤ A₀ ⊔ B₀) (subset_adjoin K (tA : Set K̃)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))))
      (fun h ↦ (le_sup_right : B₀ ≤ A₀ ⊔ B₀) (subset_adjoin K (tB : Set K̃)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))))) (hb i)
private theorem isDefectlessIn_of_le_sup_absoluteRamificationField
    {W L : IntermediateField K K̃} [FiniteDimensional K L]
    (hL : L ≤ W ⊔ absoluteRamificationField K)
    (hW : ∀ (W₀ : IntermediateField K K̃) [FiniteDimensional K W₀],
      W₀ ≤ W → IsDefectlessIn K W₀) : IsDefectlessIn K L := by
  obtain ⟨W₀, N, _, hfinN, hW₀, hN, hL_le⟩ := exists_finiteDimensional_le_sup L hL
  have hNtame : IsTame K N := (isTame_iff_le_absoluteRamificationField N).mpr hN
  let M : IntermediateField N K̃ := IntermediateField.extendScalars (le_sup_right : N ≤ W₀ ⊔ N)
  have := finiteDimensional_extendScalars_sup N W₀; have := FiniteDimensional.trans K N M
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let w₀ : extensions K N :=
    ⟨ValuativeRel.comap (algebraMap N K̃), valuativeExtension_of_intermediateField N⟩
  have : Subsingleton (extensions K N) := IsHenselian.subsingleton_extensions
  have hdefKM := IsDefectlessIn.trans K N M (hNtame N le_rfl hfinN).2.2 fun w ↦ by
    rw [Subsingleton.elim w w₀]
    exact (isDefectlessIn_sup_iff_of_isTame N W₀ hNtame).mpr (hW W₀ hW₀)
  let eM := extendScalarsAlgEquiv (le_sup_right : N ≤ W₀ ⊔ N)
  let M_L : IntermediateField L K̃ := IntermediateField.extendScalars hL_le
  let eML := extendScalarsAlgEquiv hL_le
  have := eM.toLinearEquiv.finiteDimensional; have := eML.symm.toLinearEquiv.finiteDimensional
  exact IsDefectlessIn.of_tower K L M_L
    ((isDefectlessIn_congr eML).mpr ((isDefectlessIn_congr eM).mp hdefKM))
/-- **Kuhlmann, §13.10, Lemma 13.43** (first part): a henselian valued field `(K, v)` is
defectless if and only if every finite purely wild extension of `(K, v)` is defectless. -/
theorem isDefectless_iff_forall_finiteDimensional_isPurelyWild :
    IsDefectless K ↔
      ∀ (L : IntermediateField K K̃) [FiniteDimensional K L],
        IsPurelyWild K L → IsDefectlessIn K L := by
  refine ⟨fun _ L _ _ ↦ IsDefectless.isDefectlessIn_intermediateField L, fun h ↦ ?_⟩
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize ringExpChar 𝓀[K] = p at hp_exp
  cases hp_exp with
  | zero => exact IsDefectless.of_charZero_residueField K
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨W, hWinf, hWsup, _⟩ :=
      exists_fieldComplement_absoluteRamificationField_of_charP (K := K) (p := p)
    exact ⟨fun L _ ↦ isDefectlessIn_of_le_sup_absoluteRamificationField (hWsup.symm ▸ le_top)
      fun W₀ _ hW₀ ↦ h W₀ (isPurelyWild_of_le hW₀
        (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hWinf))⟩
/-- **Kuhlmann, §13.10, Lemma 13.43** (second part): a henselian valued field `(K, v)` is
separably defectless if and only if every finite separable purely wild extension of `(K, v)` is
defectless. -/
theorem isSeparablyDefectless_iff_forall_finiteDimensional_isPurelyWild :
    IsSeparablyDefectless K ↔
      ∀ (L : IntermediateField K K̃) [FiniteDimensional K L],
        L ≤ Kˢᵉᵖ → IsPurelyWild K L → IsDefectlessIn K L := by
  refine ⟨fun _ L _ hsep _ ↦ IsSeparablyDefectless.isDefectlessIn_intermediateField L hsep,
    fun h ↦ ?_⟩
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize ringExpChar 𝓀[K] = p at hp_exp
  cases hp_exp with
  | zero =>
    have := IsDefectless.of_charZero_residueField K; exact IsDefectless.isSeparablyDefectless
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Ws, hWs_sep, hWsinf, hWssup, _⟩ :=
      exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP (K := K) (p := p)
    exact ⟨fun L _ hLsep ↦ isDefectlessIn_of_le_sup_absoluteRamificationField (hWssup.symm ▸ hLsep)
      fun W₀ _ hW₀ ↦ h W₀ (hW₀.trans hWs_sep) (isPurelyWild_of_le hW₀
        (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hWsinf))⟩
end Lemma13_43

section Lemma13_44
/-- **Kuhlmann, §13.10, Lemma 13.44** (`1 ⇒ 2`): every separable algebraic purely wild extension
of a separably tame field is trivial. -/
theorem IsSeparablyTameField.eq_bot_of_isPurelyWild (hK : IsSeparablyTameField K)
    {L : IntermediateField K K̃} (hsep : L ≤ Kˢᵉᵖ) (hpw : IsPurelyWild K L) : L = ⊥ := by
  have hKr := isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure.mp hK
  have hinf := inf_absoluteRamificationField_eq_bot_of_isPurelyWild hpw
  rwa [hKr, inf_eq_left.mpr hsep] at hinf
/-- **Kuhlmann, §13.10, Lemma 13.44** (`2 ⇒ 3`, separable-algebraically maximal part). -/
theorem isSeparableAlgebraicallyMaximal_of_forall_isPurelyWild
    (h : ∀ L : IntermediateField K K̃, L ≤ Kˢᵉᵖ → IsPurelyWild K L → L = ⊥) :
    IsSeparableAlgebraicallyMaximal K :=
  fun L hsep himm ↦ h L hsep (isPurelyWild_of_isImmediate L himm)
/-- **Kuhlmann, §13.10, Lemma 13.44** (`2 ⇒ 3`, Artin–Schreier closure part). -/
theorem isClosedUnderPurelyWildArtinSchreier_of_forall_isPurelyWild
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : ∀ L : IntermediateField K K̃, L ≤ Kˢᵉᵖ → IsPurelyWild K L → L = ⊥) :
    IsClosedUnderPurelyWildArtinSchreier K p := fun a ϑ hϑ hpw ↦
  (h K⟮ϑ⟯ (adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr
    ((artinSchreierPoly_separable a).of_dvd
      (minpoly.dvd K ϑ (by simp [artinSchreierPoly, hϑ]))))) hpw) ▸ mem_adjoin_simple_self K ϑ
/-- **Kuhlmann, §13.10, Lemma 13.44** (`4 ⇒ 1`): a separable-algebraically maximal henselian
valued field with `p`-divisible value group and perfect residue field is separably tame. -/
theorem isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField
    (hmax : IsSeparableAlgebraicallyMaximal K)
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ)
    (hperf : PerfectField 𝓀[K]) : IsSeparablyTameField K := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp hdiv
  cases hp_exp with
  | zero => exact (isTameField_of_charZero_residueField (K := K)).isTame Kˢᵉᵖ
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Ws, hWs_sep, hWsinf, hWssup, _⟩ :=
      exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP (K := K) (p := p)
    have hWspw := isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hWsinf
    have hWsbot : Ws = ⊥ := hmax Ws hWs_sep <| by
      let := absoluteValuativeRel K; have := absoluteValuativeExtension K
      let := ValuativeRel.comap (algebraMap Ws K̃)
      have := valuativeExtension_of_intermediateField Ws
      refine ⟨fun α ↦ ?_, ?_⟩
      · by_cases hα : α = 0
        · exact ⟨0, by rw [hα, map_zero]⟩
        · let u : (ValueGroupWithZero Ws)ˣ := Units.mk0 α hα
          obtain ⟨n, hn⟩ := hWspw.1 (QuotientGroup.mk u)
          rw [hpdef, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn
          obtain ⟨γ, hγ⟩ := hn
          have hpow : ∀ m (g : (ValueGroupWithZero K)ˣ),
              ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p ^ m = g := fun m ↦ by
            induction m with
            | zero => exact fun g ↦ ⟨g, by simp⟩
            | succ m ih => exact fun g ↦ let ⟨δ₁, h₁⟩ := ih g; let ⟨δ, h₂⟩ := hdiv δ₁
                ⟨δ, by rw [pow_succ', pow_mul, h₂, h₁]⟩
          obtain ⟨δ, hδ⟩ := hpow n γ
          have hpeq : (mapValueGroupWithZero K Ws δ.1) ^ p ^ n = α ^ p ^ n := by
            rw [← map_pow]; simpa [u] using show (Units.map (mapValueGroupWithZero K Ws).toMonoidHom
              (δ ^ p ^ n)).1 = (u ^ p ^ n).1 by rw [hδ, hγ]
          refine ⟨δ.1, ?_⟩
          rcases lt_trichotomy (mapValueGroupWithZero K Ws δ.1) α with hlt | heq | hgt
          · exact ((pow_lt_pow_left₀ hlt zero_le (pow_ne_zero n hp.ne_zero)).ne hpeq).elim
          · exact heq
          · exact ((pow_lt_pow_left₀ hgt zero_le (pow_ne_zero n hp.ne_zero)).ne' hpeq).elim
      · have : IsPurelyInseparable 𝓀[K] 𝓀[Ws] := hWspw.2
        have := IsPurelyInseparable.isAlgebraic 𝓀[K] 𝓀[Ws]
        exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable 𝓀[K] 𝓀[Ws]
    rw [isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure,
      ← bot_sup_eq (a := absoluteRamificationField K), ← hWsbot, hWssup]

/-- **Kuhlmann, §13.10, Lemma 13.44** (full 4-way TFAE in characteristic `p > 0` for a
nontrivially valued henselian field). -/
theorem isSeparablyTameField_tfae_of_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    [Nontrivial (ValueGroupWithZero K)ˣ] :
    [IsSeparablyTameField K,
     ∀ L : IntermediateField K K̃, L ≤ Kˢᵉᵖ → IsPurelyWild K L → L = ⊥,
     IsSeparableAlgebraicallyMaximal K ∧ IsClosedUnderPurelyWildArtinSchreier K p,
     IsSeparableAlgebraicallyMaximal K ∧
       (∀ γ : (ValueGroupWithZero K)ˣ,
         ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ) ∧
       PerfectField 𝓀[K]].TFAE := by
  tfae_have 1 → 2 := fun h _ hsep hpw ↦ h.eq_bot_of_isPurelyWild hsep hpw
  tfae_have 2 → 3 := fun h ↦ ⟨isSeparableAlgebraicallyMaximal_of_forall_isPurelyWild h,
    isClosedUnderPurelyWildArtinSchreier_of_forall_isPurelyWild h⟩
  tfae_have 3 → 4 := fun ⟨h1, h2⟩ ↦ ⟨h1, fun γ ↦ by
    rw [ringExpChar_residueField (K := K) (p := p)]; exact h2.exists_pow_eq γ,
    h2.perfectField_residueField⟩
  tfae_have 4 → 1 := fun ⟨h1, h2, h3⟩ ↦
    isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField h1 h2 h3
  tfae_finish

/-- **Kuhlmann, §13.10, Lemma 13.44** (3-way TFAE across all characteristics for a nontrivially
valued henselian field). -/
theorem isSeparablyTameField_tfae [Nontrivial (ValueGroupWithZero K)ˣ] :
    [IsSeparablyTameField K,
     ∀ L : IntermediateField K K̃, L ≤ Kˢᵉᵖ → IsPurelyWild K L → L = ⊥,
     IsSeparableAlgebraicallyMaximal K ∧
       (∀ γ : (ValueGroupWithZero K)ˣ,
         ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ) ∧
       PerfectField 𝓀[K]].TFAE := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize ringExpChar K = p at hExpK
  cases hExpK with
  | zero =>
    have hsep : Kˢᵉᵖ = ⊤ := (separableClosure.eq_top_iff K K̃).mpr inferInstance
    have hst : IsSeparablyTameField K ↔ IsTameField K := by
      rw [IsSeparablyTameField, IsTameField, hsep]
    have hpw : (∀ L : IntermediateField K K̃, L ≤ Kˢᵉᵖ → IsPurelyWild K L → L = ⊥) ↔
        (∀ L : IntermediateField K K̃, IsPurelyWild K L → L = ⊥) := by simp [hsep]
    have hmax : IsSeparableAlgebraicallyMaximal K ↔ IsAlgebraicallyMaximal K :=
      ⟨fun h L himm ↦ h L (hsep.symm ▸ le_top) himm, fun h L _ himm ↦ h L himm⟩
    have ht := isTameField_tfae (K := K)
    tfae_have 1 ↔ 2 := hst.trans ((ht.out 1 2).trans hpw.symm)
    tfae_have 2 ↔ 3 := hpw.trans ((ht.out 2 4).trans (and_congr hmax Iff.rfl).symm)
    tfae_finish
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩; have ht := isSeparablyTameField_tfae_of_charP (K := K) p
    tfae_have 1 ↔ 2 := ht.out 1 2; tfae_have 2 ↔ 3 := ht.out 2 4; tfae_finish
end Lemma13_44

section Corollary13_45
/-- **Kuhlmann, §13.10, Corollary 13.45**: for a separably tame field `(K, v)`, the perfect hull
`K^{1/p^∞}` is a maximal algebraic purely wild extension of `(K, v)`. -/
theorem IsSeparablyTameField.maximal_isPurelyWild_perfectHull_bot (hK : IsSeparablyTameField K) :
    Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M)
      (perfectHull (⊥ : IntermediateField K K̃)) :=
  maximal_isPurelyWild_perfectHull
    ⟨⟨bot_le, isPurelyWild_bot⟩, fun _ hM _ ↦ (hK.eq_bot_of_isPurelyWild hM.1 hM.2).le⟩
/-- **Kuhlmann, §13.10, Corollary 13.45** (uniqueness): for a separably tame field `(K, v)`,
every maximal algebraic purely wild extension of `(K, v)` coincides with `K^{1/p^∞}`. -/
theorem IsSeparablyTameField.eq_perfectHull_bot_of_maximal_isPurelyWild
    (hK : IsSeparablyTameField K) {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W) :
    W = perfectHull (⊥ : IntermediateField K K̃) := by
  rw [← perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild hW,
    hK.eq_bot_of_isPurelyWild inf_le_right (isPurelyWild_of_le inf_le_left hW.prop)]
/-- **Kuhlmann, §13.10, Corollary 13.45**: every algebraic purely wild extension of a separably
tame field `(K, v)` is contained in `K^{1/p^∞}`. -/
theorem IsSeparablyTameField.le_perfectHull_bot_of_isPurelyWild
    (hK : IsSeparablyTameField K) {L : IntermediateField K K̃} (hL : IsPurelyWild K L) :
    L ≤ perfectHull (⊥ : IntermediateField K K̃) := by
  obtain ⟨W, hLW, hW⟩ := exists_maximal_isPurelyWild hL
  rwa [hK.eq_perfectHull_bot_of_maximal_isPurelyWild hW] at hLW
/-- **Kuhlmann, §13.10, Corollary 13.45**: every immediate algebraic extension of a separably
tame field `(K, v)` is contained in `K^{1/p^∞}` (and in particular is purely inseparable
over `K`). -/
theorem IsSeparablyTameField.le_perfectHull_bot_of_isImmediate
    (hK : IsSeparablyTameField K) {L : IntermediateField K K̃}
    (hL : IsImmediateIntermediate (K := K) L) :
    L ≤ perfectHull (⊥ : IntermediateField K K̃) :=
  hK.le_perfectHull_bot_of_isPurelyWild (isPurelyWild_of_isImmediate L hL)
/-- **Kuhlmann, §13.10, Corollary 13.45** (density): a nontrivially valued separably tame field
`(K, v)` is dense in its perfect hull `(K^{1/p^∞}, v)`. -/
theorem IsSeparablyTameField.dense_in_perfectHull [Nontrivial (ValueGroupWithZero K)ˣ]
    (hK : IsSeparablyTameField K) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∀ x ∈ perfectHull (⊥ : IntermediateField K K̃), ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ c : K, valuation K̃ (x - algebraMap K K̃ c) <
        mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize hpdef : ringExpChar K = p at hExpK
  cases hExpK with
  | zero =>
    intro x hx γ; obtain ⟨n, hn⟩ := mem_perfectHull_iff.mp hx
    rw [hpdef, one_pow, pow_one] at hn; obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hn
    refine ⟨c, ?_⟩
    simpa [hc] using mapValueGroupWithZero_strictMono (A := K) (B := K̃)
      (zero_lt_iff.mpr γ.ne_zero)
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact (isClosedUnderPurelyWildArtinSchreier_of_forall_isPurelyWild
      fun _ hsep hpw ↦ hK.eq_bot_of_isPurelyWild hsep hpw).dense_in_perfectHull
end Corollary13_45

section Lemma13_46
/-- **Kuhlmann, §13.10, Lemma 13.46**: a henselian valued field `(K, v)` is separably tame if
and only if its perfect hull `(K^{1/p^∞}, v)` (equipped with the unique extension of `v`) is
a tame field. -/
theorem isSeparablyTameField_iff_isTameField_perfectHull_bot :
    IsSeparablyTameField K ↔
      letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap (perfectHull (⊥ : IntermediateField K K̃)) K̃)
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      haveI : ValuativeExtension K (perfectHull (⊥ : IntermediateField K K̃)) :=
        ValuativeExtension.valuativeExtension_of_intermediateField _
      haveI : IsHenselian (perfectHull (⊥ : IntermediateField K K̃)) :=
        IsHenselian.of_algebraic (K := K) (L := perfectHull (⊥ : IntermediateField K K̃))
      IsTameField (perfectHull (⊥ : IntermediateField K K̃)) := by
  let P : IntermediateField K K̃ := perfectHull (⊥ : IntermediateField K K̃)
  let := absoluteValuativeRel K; let := ValuativeRel.comap (algebraMap P K̃)
  have := absoluteValuativeExtension K; have := valuativeExtension_of_intermediateField P
  have : IsHenselian P := IsHenselian.of_algebraic (K := K) (L := P)
  constructor
  · intro hK; have hP_sep : IsSeparablyTameField P := hK.intermediateField P
    have : PerfectField P := instPerfectField_perfectHull ⊥
    have htop : separableClosure P (AlgebraicClosure P) = ⊤ :=
      (separableClosure.eq_top_iff P (AlgebraicClosure P)).mpr inferInstance
    rwa [IsSeparablyTameField, htop] at hP_sep
  · intro hP; have hKrP := isTameField_iff_absoluteRamificationField_eq_top.mp hP
    have : Algebra.IsAlgebraic P K̃ := Algebra.IsAlgebraic.tower_top (K := K) P
    have : IsAlgClosure P K̃ := ⟨inferInstance, inferInstance⟩
    let e : AlgebraicClosure P ≃ₐ[P] K̃ := IsAlgClosure.equiv P (AlgebraicClosure P) K̃
    have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel P :=
      congrArg Subtype.val (defaultExtension_eq_of_isHenselian P ⟨ValuativeRel.comap e.toRingHom, by
        let := ValuativeRel.comap e.toRingHom; exact ⟨fun a b ↦ by
          rw [ValuativeRel.comap_vle_iff]; change e (algebraMap P _ a) ≤ᵥ e (algebraMap P _ b) ↔ _
          rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩).symm
    have hsup : P ⊔ absoluteRamificationField K = ⊤ := by
      rw [← ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField P,
        eq_top_iff]
      intro y _; set x : AlgebraicClosure P := e.symm y; have hxy : e x = y := e.apply_symm_apply y
      have hx : x ∈ absoluteRamificationField P := by rw [hKrP]; trivial
      let := absoluteValuativeRel P
      change x ∈ (valuation (AlgebraicClosure P)).valuationSubring.ramificationField P at hx
      rw [ValuationSubring.mem_ramificationField_iff] at hx
      change y ∈ (valuation K̃).valuationSubring.ramificationField P
      rw [← hxy, ValuationSubring.mem_ramificationField_iff]
      refine ⟨fun τ hτ ↦ ?_, by rw [IsSeparable, minpoly.algEquiv_eq e x]; exact hx.2⟩
      let σ : AlgebraicClosure P ≃ₐ[P] AlgebraicClosure P := (e.trans τ).trans e.symm
      have hσ : σ ∈ (valuation (AlgebraicClosure P)).valuationSubring.ramificationGroup P := by
        rw [ValuationSubring.mem_ramificationGroup_iff]; intro a ha
        have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hτ) (e a)
          fun h0 ↦ ha (e.injective (by simpa using h0))
        rw [mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnu ⊢
        rw [← map_one (valuation (AlgebraicClosure P)), ← not_le,
          ← (valuation (AlgebraicClosure P)).vle_iff_le]
        change ¬ (absoluteValuativeRel P).vle 1 (σ a / a - 1)
        rw [← hcomap, ValuativeRel.comap_vle_iff, map_one,
          show e.toRingEquiv.toRingHom (σ a / a - 1) = τ (e a) / e a - 1 by
            simp [σ, map_sub, map_div₀, map_one]]
        rwa [← map_one (valuation K̃), ← not_le, ← (valuation K̃).vle_iff_le] at hnu
      simpa [σ] using congrArg e (hx.1 σ hσ)
    rw [isSeparablyTameField_iff_absoluteRamificationField_eq_separableClosure,
      ← bot_sup_eq (a := absoluteRamificationField K)]
    exact sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top
      (Ws := (⊥ : IntermediateField K K̃)) bot_le hsup

/-- **Kuhlmann, §13.10, Lemma 13.46** (consequence): if the perfect hull `(K^{1/p^∞}, v)` of a
nontrivially valued henselian field `(K, v)` is a tame field, then `(K, v)` is dense in
`(K^{1/p^∞}, v)`. -/
theorem dense_in_perfectHull_of_isTameField_perfectHull_bot [Nontrivial (ValueGroupWithZero K)ˣ]
    (hP :
      letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap (perfectHull (⊥ : IntermediateField K K̃)) K̃)
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      haveI : ValuativeExtension K (perfectHull (⊥ : IntermediateField K K̃)) :=
        ValuativeExtension.valuativeExtension_of_intermediateField _
      haveI : IsHenselian (perfectHull (⊥ : IntermediateField K K̃)) :=
        IsHenselian.of_algebraic (K := K) (L := perfectHull (⊥ : IntermediateField K K̃))
      IsTameField (perfectHull (⊥ : IntermediateField K K̃))) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∀ x ∈ perfectHull (⊥ : IntermediateField K K̃), ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ c : K, valuation K̃ (x - algebraMap K K̃ c) <
        mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) :=
  (isSeparablyTameField_iff_isTameField_perfectHull_bot.mpr hP).dense_in_perfectHull
end Lemma13_46
end MainResults
end ValuativeRel
