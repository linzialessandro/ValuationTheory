/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AlgebraicallyMaximal
public import ValuationTheory.Tame.RamificationFieldComplementExists
public import ValuationTheory.Defect.HenselizationDefectless
public import Mathlib.Data.List.TFAE

/-!
# Characterizations of tame fields (Kuhlmann, §13.9, Lemma 13.37 & Corollary 13.38)

Completes the 4-way characterization of tame fields (Kuhlmann, Lemma 13.37) using Theorem 13.31,
and proves Kuhlmann's Corollary 13.38: equivalence with perfect algebraically maximal fields and
with defectlessness in characteristic `p > 0`, Zorn's lemma for maximal immediate algebraic
extensions, and tameness of maximal immediate algebraic extensions of `K^{1/p^∞}`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Lemma 13.37 and Corollary 13.38.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u
namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- An intermediate field `L` of `K̃ / K` is immediate over `K` under the unique valuation.
(Kuhlmann, Lemma 13.37) -/
abbrev IsImmediateIntermediate (L : IntermediateField K K̃) : Prop :=
  letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap L K̃); haveI := valuativeExtension_of_intermediateField L
  IsImmediate K L

section Helpers

/-- Helper for Kuhlmann Lemma 13.37. -/
theorem valExtOfLe {A B : IntermediateField K K̃} (h : A ≤ B) :
    letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap A K̃)
    letI := ValuativeRel.comap (algebraMap B K̃)
    letI : Algebra A B := (inclusion h).toRingHom.toAlgebra; ValuativeExtension A B := by
  let := absoluteValuativeRel K; let := ValuativeRel.comap (algebraMap A K̃)
  let := ValuativeRel.comap (algebraMap B K̃)
  let : Algebra A B := (inclusion h).toRingHom.toAlgebra
  exact ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩

/-- `B` is immediate over `A` (for `A ≤ B` in `K̃ / K`) under the unique valuation.
(Kuhlmann, Lemma 13.37) -/
abbrev IsImmediateLe {A B : IntermediateField K K̃} (h : A ≤ B) : Prop :=
  letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap A K̃)
  letI := ValuativeRel.comap (algebraMap B K̃)
  letI : Algebra A B := (inclusion h).toRingHom.toAlgebra
  haveI : ValuativeExtension A B := valExtOfLe h; IsImmediate A B

private theorem pow_strictMono_of_ne_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {k : ℕ} (hk : k ≠ 0) : StrictMono (fun x : Γ ↦ x ^ k) :=
  fun _ _ hxy ↦ pow_lt_pow_left₀ hxy zero_le hk

private theorem exists_pow_prime_pow_eq {M : Type*} [Monoid M] {p : ℕ}
    (hdiv : ∀ γ : M, ∃ δ : M, δ ^ p = γ) (n : ℕ) (γ : M) : ∃ δ : M, δ ^ (p ^ n) = γ := by
  induction n generalizing γ with
  | zero => exact ⟨γ, by simp⟩
  | succ n ih =>
    obtain ⟨δ₁, h₁⟩ := ih γ; obtain ⟨δ, h₂⟩ := hdiv δ₁
    exact ⟨δ, by rw [pow_succ', pow_mul, h₂, h₁]⟩

private theorem charP_residueField_of_charP {F : Type*} [Field F] [ValuativeRel F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] : CharP 𝓀[F] p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]), show (p : 𝒪[F]) = 0 from Subtype.ext (by simp),
      map_zero]

private theorem residue_algebraMap_comp {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [ValuativeExtension A B] [ValuativeExtension B C] [ValuativeExtension A C] :
    algebraMap 𝓀[A] 𝓀[C] = (algebraMap 𝓀[B] 𝓀[C]).comp (algebraMap 𝓀[A] 𝓀[B]) := by
  ext x; obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[C]) (IsLocalRing.residue 𝒪[A] a) =
    IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C])
      (IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B]) (IsLocalRing.residue 𝒪[A] a))
  simp [IsLocalRing.ResidueField.map_residue, ← IsScalarTower.algebraMap_apply 𝒪[A] 𝒪[B] 𝒪[C]]

private theorem isImmediate_comp {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [ValuativeExtension A B] [ValuativeExtension B C] [ValuativeExtension A C]
    (hAB : IsImmediate A B) (hBC : IsImmediate B C) : IsImmediate A C :=
  ⟨by rw [← mapValueGroupWithZero_comp (K := A) (F := B) (L := C)]; exact hBC.1.comp hAB.1,
   by rw [residue_algebraMap_comp (A := A) (B := B) (C := C)]; exact hBC.2.comp hAB.2⟩

private noncomputable def chainUnionImm (c : Set (IntermediateField K K̃))
    (hc : IsChain (· ≤ ·) c) {M₀ : IntermediateField K K̃} (hM₀ : M₀ ∈ c) :
    IntermediateField K K̃ where
  carrier := ⋃ M ∈ c, (M : Set K̃)
  mul_mem' hx hy := by
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, h₁, hx₁⟩; rcases Set.mem_iUnion₂.mp hy with ⟨M₂, h₂, hy₂⟩
    exact (hc.total h₁ h₂).elim (fun h ↦ Set.mem_iUnion₂.mpr ⟨M₂, h₂, M₂.mul_mem (h hx₁) hy₂⟩)
      (fun h ↦ Set.mem_iUnion₂.mpr ⟨M₁, h₁, M₁.mul_mem hx₁ (h hy₂)⟩)
  add_mem' hx hy := by
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, h₁, hx₁⟩; rcases Set.mem_iUnion₂.mp hy with ⟨M₂, h₂, hy₂⟩
    exact (hc.total h₁ h₂).elim (fun h ↦ Set.mem_iUnion₂.mpr ⟨M₂, h₂, M₂.add_mem (h hx₁) hy₂⟩)
      (fun h ↦ Set.mem_iUnion₂.mpr ⟨M₁, h₁, M₁.add_mem hx₁ (h hy₂)⟩)
  algebraMap_mem' a := Set.mem_iUnion₂.mpr ⟨M₀, hM₀, M₀.algebraMap_mem a⟩
  inv_mem' _ hx :=
    let ⟨M, hM, hxM⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion₂.mpr ⟨M, hM, M.inv_mem hxM⟩

private theorem isImmediate_chainUnionImm {c : Set (IntermediateField K K̃)}
    {hc : IsChain (· ≤ ·) c} {M₀ : IntermediateField K K̃} {hM₀ : M₀ ∈ c}
    (himm : ∀ M ∈ c, IsImmediateIntermediate (K := K) M) :
    IsImmediateIntermediate (K := K) (chainUnionImm c hc hM₀) := by
  let U := chainUnionImm c hc hM₀; let := absoluteValuativeRel K
  have := absoluteValuativeExtension K; let := ValuativeRel.comap (algebraMap U K̃)
  have := valuativeExtension_of_intermediateField U; have : ValuativeExtension U K̃ := of_comap U K̃
  refine ⟨fun α ↦ ?_, fun ζ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := valuation_surjective (K := U) α
    rcases Set.mem_iUnion₂.mp (show (x : K̃) ∈ ⋃ M ∈ c, (M : Set K̃) from x.2) with ⟨M, hM, hxM⟩
    let := ValuativeRel.comap (algebraMap M K̃); have := valuativeExtension_of_intermediateField M
    have : ValuativeExtension M K̃ := of_comap M K̃
    obtain ⟨γ, hγ⟩ := (himm M hM).1 (valuation M ⟨x.1, hxM⟩)
    obtain ⟨k, rfl⟩ := valuation_surjective (K := K) γ
    refine ⟨valuation K k, (mapValueGroupWithZero_strictMono (A := U) (B := K̃)).injective ?_⟩
    have h1 := congrArg (mapValueGroupWithZero M K̃) hγ
    simp only [mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply K M K̃] at h1
    change mapValueGroupWithZero U K̃ (mapValueGroupWithZero K U (valuation K k)) =
      mapValueGroupWithZero U K̃ (valuation U x)
    simp only [mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply K U K̃]; exact h1
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    rcases Set.mem_iUnion₂.mp (show (x.1 : K̃) ∈ ⋃ M ∈ c, (M : Set K̃) from x.1.2) with ⟨M, hM, hxM⟩
    let := ValuativeRel.comap (algebraMap M K̃); have := valuativeExtension_of_intermediateField M
    have hMU : M ≤ U := fun _ hy ↦ Set.mem_iUnion₂.mpr ⟨M, hM, hy⟩
    let : Algebra M U := (inclusion hMU).toRingHom.toAlgebra
    have : IsScalarTower K M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have := valExtOfLe hMU
    have hxM_int : (⟨x.1.1, hxM⟩ : M) ∈ 𝒪[M] := by
      change valuation M ⟨x.1.1, hxM⟩ ≤ 1
      rw [← map_one (valuation M), ← (valuation M).vle_iff_le, ValuativeRel.comap_vle_iff]
      have hx_le : valuation U x.1 ≤ 1 := x.2
      rwa [← map_one (valuation U), ← (valuation U).vle_iff_le, ValuativeRel.comap_vle_iff] at hx_le
    obtain ⟨η, hη⟩ := (himm M hM).2 (IsLocalRing.residue 𝒪[M] ⟨⟨x.1.1, hxM⟩, hxM_int⟩)
    refine ⟨η, ?_⟩
    rw [residue_algebraMap_comp (A := K) (B := M) (C := U), RingHom.comp_apply, hη]
    change IsLocalRing.ResidueField.map _ _ = _; rw [IsLocalRing.ResidueField.map_residue]; congr 1

private theorem isAlgebraicallyMaximal_of_forall_immediate_le {W : IntermediateField K K̃}
    (hmax : ∀ M' : IntermediateField K K̃, (hWM' : W ≤ M') → IsImmediateLe hWM' → M' ≤ W) :
    letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap W K̃); haveI := valuativeExtension_of_intermediateField W
    haveI : IsHenselian W := IsHenselian.of_algebraic (K := K) (L := W)
    IsAlgebraicallyMaximal W := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap W K̃); have := valuativeExtension_of_intermediateField W
  have : IsHenselian W := IsHenselian.of_algebraic (K := K) (L := W)
  intro M hMimm
  have : Algebra.IsAlgebraic W K̃ := Algebra.IsAlgebraic.tower_top (K := K) W
  have : IsAlgClosure W K̃ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure W ≃ₐ[W] K̃ := IsAlgClosure.equiv W (AlgebraicClosure W) K̃
  have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel W :=
    congrArg Subtype.val (defaultExtension_eq_of_isHenselian W ⟨ValuativeRel.comap e.toRingHom, by
      let := ValuativeRel.comap e.toRingHom; exact ⟨fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff]; change e (algebraMap W _ a) ≤ᵥ e (algebraMap W _ b) ↔ _
        rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩).symm
  let M' : IntermediateField K K̃ := (M.map e.toAlgHom).restrictScalars K
  have hWM' : W ≤ M' := fun x hx ↦
    ⟨algebraMap W (AlgebraicClosure W) ⟨x, hx⟩, M.algebraMap_mem _, e.commutes ⟨x, hx⟩⟩
  let := ValuativeRel.comap (algebraMap M' K̃)
  let : Algebra W M' := (inclusion hWM').toRingHom.toAlgebra
  have : ValuativeExtension W M' := valExtOfLe hWM'
  let := absoluteValuativeRel W; have := absoluteValuativeExtension W
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure W))
  have := valuativeExtension_of_intermediateField M
  let eM : M ≃ₐ[W] M' :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, let ⟨z, hz, hzy⟩ := y.2; by
        change e z = y.1 at hzy; rw [← hzy, e.symm_apply_apply]; exact hz⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      commutes' := fun w ↦ Subtype.ext (e.commutes w) }
  have heM_comap : ValuativeRel.comap eM.toRingHom =
      ValuativeRel.comap (algebraMap M (AlgebraicClosure W)) := by
    ext x y; rw [@comap_vle_iff M M' _ _ (ValuativeRel.comap (algebraMap M' K̃)) eM.toRingHom,
      @comap_vle_iff M' K̃ _ _ (absoluteValuativeRel K),
      @comap_vle_iff M (AlgebraicClosure W) _ _ (absoluteValuativeRel W), ← hcomap,
      @comap_vle_iff (AlgebraicClosure W) K̃ _ _ (absoluteValuativeRel K) e.toRingHom]; rfl
  have hWM'_imm : IsImmediateLe hWM' := by
    change IsImmediate W M'
    rw [isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
      ← ramificationIdx_eq_of_algEquiv eM heM_comap, ← inertiaDeg_eq_of_algEquiv eM heM_comap,
      ← isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one]; exact hMimm
  exact le_antisymm (fun x hx ↦ mem_bot.mpr
    ⟨⟨e x, hmax M' hWM' hWM'_imm ⟨x, hx, rfl⟩⟩, e.injective (by rw [e.commutes]; rfl)⟩) bot_le
end Helpers

/-! ### Kuhlmann, Lemma 13.37 -/
/-- **Kuhlmann, Lemma 13.37** (`3 ⇒ 4`, residue-field perfectness): the residue field of a
henselian valued field closed under purely wild extensions by `p`-th roots is perfect. -/
theorem IsClosedUnderPurelyWildPthRoots.perfectField_residueField
    (h : IsClosedUnderPurelyWildPthRoots K) : PerfectField 𝓀[K] := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp
  cases hp_exp with
  | zero => exact inferInstance
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩; have : ExpChar 𝓀[K] p := .prime hp
    have : PerfectRing 𝓀[K] p := PerfectRing.ofSurjective 𝓀[K] p fun a' ↦ by
      by_contra hno; push Not at hno
      have hno' : ∀ r : 𝓀[K], r ^ p ≠ a' := fun r ↦ by simpa [frobenius_def] using hno r
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective a'
      have ha_val : valuation K (a : K) = 1 := le_antisymm a.2 <| not_lt.mp fun hlt ↦
        hno' 0 <| by
          rw [zero_pow hp.ne_zero, ← ha]; symm
          refine Ideal.Quotient.eq_zero_iff_mem.mpr <| (IsLocalRing.mem_maximalIdeal _).mpr ?_
          intro ⟨u, hu⟩; have h1 : valuation K (a : K) * valuation K (u.inv : K) = 1 := by
            rw [← map_mul, show (a : K) * u.inv = 1 from congrArg Subtype.val (hu ▸ u.val_inv),
              map_one]
          have h2 := mul_le_of_le_one_right (a := valuation K (a : K)) zero_le
            (show valuation K (u.inv : K) ≤ 1 from u.inv.2)
          rw [h1] at h2; exact hlt.not_ge h2
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ (a : K)) hp.pos
      let L : IntermediateField K K̃ := K⟮b⟯; let := absoluteValuativeRel K
      have := absoluteValuativeExtension K; let := ValuativeRel.comap (algebraMap L K̃)
      have := valuativeExtension_of_intermediateField L
      have hint : IsIntegral K b := (Algebra.IsAlgebraic.isAlgebraic (R := K) b).isIntegral
      have : FiniteDimensional K L := adjoin.finiteDimensional hint
      have hrank : Module.finrank K L ≤ p := by
        rw [adjoin.finrank hint]; exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K b
          (by simp [hb])) (Polynomial.X_pow_sub_C_ne_zero hp.pos (a : K))).trans_eq
          (Polynomial.natDegree_X_pow_sub_C (a : K))
      let bL : L := ⟨b, mem_adjoin_simple_self K b⟩
      have hbL_pow : bL ^ p = algebraMap K L (a : K) := Subtype.ext hb
      have hbL_val : valuation L bL = 1 := (pow_strictMono_of_ne_zero hp.ne_zero).injective <| by
        rw [← map_pow, hbL_pow, ← mapValueGroupWithZero_valuation, ha_val, map_one, one_pow]
      let b_int : 𝒪[L] := ⟨bL, by change valuation L bL ≤ 1; rw [hbL_val]⟩
      let b' : 𝓀[L] := IsLocalRing.residue 𝒪[L] b_int
      have hb'_pow : b' ^ p = algebraMap 𝓀[K] 𝓀[L] a' := by
        rw [← ha]; change IsLocalRing.residue 𝒪[L] b_int ^ p =
          IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[L]) (IsLocalRing.residue 𝒪[K] a)
        rw [← map_pow, IsLocalRing.ResidueField.map_residue]; congr 1; exact Subtype.ext hbL_pow
      let f : Polynomial 𝓀[K] := Polynomial.X ^ p - Polynomial.C a'
      have hf_aeval : Polynomial.aeval b' f = 0 := by simp [f, hb'_pow]
      let M : IntermediateField 𝓀[K] 𝓀[L] := adjoin 𝓀[K] {b'}
      have hM_rank : Module.finrank 𝓀[K] M = p := by
        rw [adjoin.finrank ⟨f, Polynomial.monic_X_pow_sub_C a' hp.ne_zero, hf_aeval⟩,
          ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hno') hf_aeval
          (Polynomial.monic_X_pow_sub_C a' hp.ne_zero), Polynomial.natDegree_X_pow_sub_C]
      have : Module.Finite 𝓀[K] 𝓀[L] := finite_residueField_extension
      have hp_le_f : p ≤ inertiaDeg K L := hM_rank ▸ Submodule.finrank_le M.toSubmodule
      have := one_le_ramificationIdx (K := K) (L := L)
      have := ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)
      have he_eq : ramificationIdx K L = 1 := by nlinarith [hp.pos]
      have hf_eq : inertiaDeg K L = p := by nlinarith
      have hM_top : M = ⊤ := eq_top_iff.mpr fun y _ ↦ show y ∈ M.toSubmodule by
        rw [Submodule.eq_top_of_finrank_eq (S := M.toSubmodule)
          (show Module.finrank 𝓀[K] M = inertiaDeg K L by rw [hM_rank, hf_eq])]; trivial
      have hpw : IsPurelyWild K L := ⟨by
        have := finite_valueGroup_quotient (K := K) (L := L)
        exact IsPGroup.of_card (n := 0) (by rw [pow_zero, ← Subgroup.index_eq_card]; exact he_eq),
        by have hpc : M ≤ perfectClosure 𝓀[K] 𝓀[L] := adjoin_simple_le_iff.mpr <|
             (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, a', by simpa [pow_one] using hb'_pow.symm⟩
           rw [isPurelyInseparable_iff_pow_mem 𝓀[K] p]
           exact fun y ↦ (mem_perfectClosure_iff_pow_mem p).mp (hpc (hM_top ▸ mem_top))⟩
      obtain ⟨c, hc⟩ := h b (by rw [hpdef, hb]; exact ⟨(a : K), rfl⟩) hpw
      change algebraMap K K̃ c = b at hc
      have hc_val : valuation K c = 1 :=
        (mapValueGroupWithZero_strictMono (A := K) (B := L)).injective (by
          rw [mapValueGroupWithZero_valuation, show algebraMap K L c = bL from Subtype.ext hc,
            hbL_val, map_one])
      let c_int : 𝒪[K] := ⟨c, by change valuation K c ≤ 1; rw [hc_val]⟩
      exact hno' (IsLocalRing.residue 𝒪[K] c_int) (by rw [← map_pow, show c_int ^ p = a from
        Subtype.ext ((algebraMap K K̃).injective (by simp [c_int, hc, hb])), ha])
    exact PerfectRing.toPerfectField 𝓀[K] p

/-- **Kuhlmann, Lemma 13.37** (`4 ⇒ 1`): an algebraically maximal henselian valued field with
`p`-divisible value group (`p = ringExpChar 𝓀[K]`) and perfect residue field is tame. -/
theorem isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField
    (hmax : IsAlgebraicallyMaximal K)
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ,
      δ ^ ringExpChar 𝓀[K] = γ)
    (hperf : PerfectField 𝓀[K]) : IsTameField K := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp hdiv
  cases hp_exp with
  | zero => exact isTameField_of_charZero_residueField
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨W, hWinf, hWsup, _⟩ :=
      exists_fieldComplement_absoluteRamificationField_of_charP (K := K) (p := p)
    have hWpw : IsPurelyWild K W := isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hWinf
    have hWbot : W = ⊥ := hmax W <| by
      let := absoluteValuativeRel K; have := absoluteValuativeExtension K
      let := ValuativeRel.comap (algebraMap W K̃); have := valuativeExtension_of_intermediateField W
      refine ⟨fun α ↦ ?_, ?_⟩
      · by_cases hα : α = 0
        · exact ⟨0, by rw [hα, map_zero]⟩
        · let u : (ValueGroupWithZero W)ˣ := Units.mk0 α hα
          obtain ⟨n, hn⟩ := hWpw.1 (QuotientGroup.mk u)
          rw [hpdef, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn
          obtain ⟨γ, hγ⟩ := hn; obtain ⟨δ, hδ⟩ := exists_pow_prime_pow_eq hdiv n γ
          refine ⟨δ.1, (pow_strictMono_of_ne_zero (pow_ne_zero n hp.ne_zero)).injective ?_⟩
          rw [← map_pow]
          have h1 : (Units.map (mapValueGroupWithZero K W).toMonoidHom (δ ^ p ^ n)).1 =
              (u ^ p ^ n).1 := by rw [hδ, hγ]
          simpa [u] using h1
      · have : IsPurelyInseparable 𝓀[K] 𝓀[W] := hWpw.2
        have : Algebra.IsAlgebraic 𝓀[K] 𝓀[W] := IsPurelyInseparable.isAlgebraic 𝓀[K] 𝓀[W]
        exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable 𝓀[K] 𝓀[W]
    rw [isTameField_iff_absoluteRamificationField_eq_top,
      ← bot_sup_eq (a := absoluteRamificationField K), ← hWbot, hWsup]

/-- **Kuhlmann, Lemma 13.37** (full 4-way TFAE). -/
theorem isTameField_tfae :
    [IsTameField K, ∀ L : IntermediateField K K̃, IsPurelyWild K L → L = ⊥,
     IsAlgebraicallyMaximal K ∧ IsClosedUnderPurelyWildPthRoots K,
     IsAlgebraicallyMaximal K ∧ (∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ,
       δ ^ ringExpChar 𝓀[K] = γ) ∧ PerfectField 𝓀[K]].TFAE := by
  tfae_have 1 → 2 := fun h _ hL ↦ h.eq_bot_of_isPurelyWild hL
  tfae_have 2 → 3 := fun h ↦ ⟨isAlgebraicallyMaximal_of_forall_isPurelyWild h,
    isClosedUnderPurelyWildPthRoots_of_forall_isPurelyWild h⟩
  tfae_have 3 → 4 := fun ⟨h1, h2⟩ ↦ ⟨h1, h2.exists_pow_eq, h2.perfectField_residueField⟩
  tfae_have 4 → 1 := fun ⟨h1, h2, h3⟩ ↦
    isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField h1 h2 h3
  tfae_finish

/-! ### Kuhlmann, Corollary 13.38 -/
/-- **Kuhlmann, Corollary 13.38** (converse): a perfect algebraically maximal henselian valued
field of characteristic `p > 0` is tame. -/
theorem isTameField_of_isAlgebraicallyMaximal_of_perfectField
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hmax : IsAlgebraicallyMaximal K) [PerfectField K] :
    IsTameField K := by
  have : ExpChar K p := .prime hp.out; have : PerfectRing K p := PerfectField.toPerfectRing p
  have : CharP 𝓀[K] p := charP_residueField_of_charP p; have : ExpChar 𝓀[K] p := .prime hp.out
  refine isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField hmax (fun γ ↦ ?_) ?_
  · obtain ⟨x, hx⟩ := valuation_surjective (K := K) γ.1
    obtain ⟨y, hy⟩ := surjective_frobenius K p x; rw [frobenius_def] at hy
    have hy0 : y ≠ 0 := fun h0 ↦
      γ.ne_zero (by rw [← hx, ← hy, h0, zero_pow hp.out.ne_zero, map_zero])
    refine ⟨Units.mk0 (valuation K y) ((Valuation.ne_zero_iff _).mpr hy0), Units.ext ?_⟩
    change (valuation K y) ^ ringExpChar 𝓀[K] = γ.1
    rw [ringExpChar.eq 𝓀[K] p, ← map_pow, hy, hx]
  · have : PerfectRing 𝓀[K] p := PerfectRing.ofSurjective 𝓀[K] p fun a' ↦ by
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective a'
      obtain ⟨y, hy⟩ := surjective_frobenius K p (a : K); rw [frobenius_def] at hy
      have hy_int : y ∈ 𝒪[K] := by
        change valuation K y ≤ 1; by_contra hgt
        have hlt := pow_lt_pow_left₀ (not_le.mp hgt) zero_le_one hp.out.ne_zero
        rw [one_pow, ← map_pow, hy] at hlt; exact hlt.not_ge a.2
      exact ⟨IsLocalRing.residue 𝒪[K] ⟨y, hy_int⟩, by
        rw [frobenius_def, ← map_pow, show (⟨y, hy_int⟩ : 𝒪[K]) ^ p = a from Subtype.ext hy, ha]⟩
    exact PerfectRing.toPerfectField 𝓀[K] p

/-- **Kuhlmann, Corollary 13.38**: a henselian valued field of characteristic `p > 0` is tame if
and only if it is algebraically maximal and perfect. -/
theorem isTameField_iff_isAlgebraicallyMaximal_and_perfectField
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsTameField K ↔ IsAlgebraicallyMaximal K ∧ PerfectField K :=
  ⟨fun h ↦ h.isAlgebraicallyMaximal_and_perfectField p,
   fun ⟨hmax, _⟩ ↦ isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmax⟩

/-- Every defectless henselian valued field is algebraically maximal. (Kuhlmann, Lemma 13.37) -/
theorem isAlgebraicallyMaximal_of_isDefectless [IsDefectless K] : IsAlgebraicallyMaximal K := by
  intro L himm; let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃); have := valuativeExtension_of_intermediateField L
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  let E : IntermediateField K K̃ := K⟮x⟯; let := ValuativeRel.comap (algebraMap E K̃)
  have := valuativeExtension_of_intermediateField E
  let : Algebra E L := (inclusion (adjoin_simple_le_iff.mpr hx)).toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension E L := valExtOfLe (adjoin_simple_le_iff.mpr hx)
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions (K := K) (L := E)
  have ⟨heL, hfL⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  have hfin1 : Module.finrank K E = 1 := finrank_eq_one_of_isImmediate_of_isDefectlessIn K E
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨Nat.eq_one_of_mul_eq_one_right <| (ramificationIdx_mul_ramificationIdx (K := K) (F := E)
          (L := L)).trans heL,
       Nat.eq_one_of_mul_eq_one_right <| (inertiaDeg_mul_inertiaDeg (K := K) (F := E)
          (L := L)).trans hfL⟩) (IsDefectless.isDefectlessIn_intermediateField E)
  have hrange : LinearMap.range (Algebra.linearMap K E) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj (algebraMap K E).injective, Module.finrank_self, hfin1])
  obtain ⟨k, hk⟩ : (⟨x, mem_adjoin_simple_self K x⟩ : E) ∈
      LinearMap.range (Algebra.linearMap K E) := by rw [hrange]; trivial
  exact ⟨k, congrArg Subtype.val hk⟩

/-- **Kuhlmann, Corollary 13.38** (final sentence): a perfect henselian valued field of
characteristic `p > 0` is algebraically maximal if and only if it is defectless. -/
theorem isAlgebraicallyMaximal_iff_isDefectless_of_perfectField
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K] :
    IsAlgebraicallyMaximal K ↔ IsDefectless K :=
  ⟨fun hmax ↦ (isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmax).isDefectless,
   fun _ ↦ isAlgebraicallyMaximal_of_isDefectless⟩

/-- Every henselian valued field admits a maximal immediate algebraic extension inside `K̃`.
(Kuhlmann, Lemma 13.37) -/
theorem exists_maximal_isImmediate :
    ∃ W : IntermediateField K K̃, Maximal (IsImmediateIntermediate (K := K)) W := by
  have hbot : IsImmediateIntermediate (K := K) (⊥ : IntermediateField K K̃) := by
    let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
    have := valuativeExtension_of_intermediateField (⊥ : IntermediateField K K̃)
    let e : K ≃ₐ[K] (⊥ : IntermediateField K K̃) := AlgEquiv.ofBijective (Algebra.ofId K _)
      ⟨(algebraMap K _).injective, fun x ↦ let ⟨k, hk⟩ := mem_bot.mp x.2; ⟨k, Subtype.ext hk⟩⟩
    have hcomap : ValuativeRel.comap e.toRingHom = (inferInstance : ValuativeRel K) := by
      ext x y; rw [@comap_vle_iff K (⊥ : IntermediateField K K̃) _ _ _]
      exact vle_iff_vle (A := K) (B := (⊥ : IntermediateField K K̃)) x y
    change IsImmediate K (⊥ : IntermediateField K K̃)
    rw [isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
      ← ramificationIdx_eq_of_algEquiv e hcomap, ← inertiaDeg_eq_of_algEquiv e hcomap]
    exact ⟨ramificationIdx_self K, inertiaDeg_self K⟩
  obtain ⟨W, -, hW⟩ := zorn_le_nonempty₀ {M | IsImmediateIntermediate (K := K) M}
    (fun c hcsub hc M₀ hM₀ ↦ ⟨chainUnionImm c hc hM₀,
      isImmediate_chainUnionImm fun M hM ↦ hcsub hM,
      fun M hM _ hx ↦ Set.mem_iUnion₂.mpr ⟨M, hM, hx⟩⟩) ⊥ hbot
  exact ⟨W, hW⟩

/-- Any maximal immediate algebraic extension `W` of a henselian valued field `K` is algebraically
maximal. (Kuhlmann, Lemma 13.37) -/
theorem isAlgebraicallyMaximal_of_maximal_isImmediate {W : IntermediateField K K̃}
    (hW : Maximal (IsImmediateIntermediate (K := K)) W) :
    letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap W K̃); haveI := valuativeExtension_of_intermediateField W
    haveI : IsHenselian W := IsHenselian.of_algebraic (K := K) (L := W)
    IsAlgebraicallyMaximal W :=
  isAlgebraicallyMaximal_of_forall_immediate_le fun M' hWM' hWM'_imm ↦ by
    let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap W K̃); let := ValuativeRel.comap (algebraMap M' K̃)
    have := valuativeExtension_of_intermediateField W
    have := valuativeExtension_of_intermediateField M'
    let : Algebra W M' := (inclusion hWM').toRingHom.toAlgebra
    have : IsScalarTower K W M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have := valExtOfLe hWM'; exact hW.le_of_ge (isImmediate_comp hW.prop hWM'_imm) hWM'

/-- **Kuhlmann, Corollary 13.38** (middle sentence): for a henselian valued field `(K, v)` of
characteristic `p > 0`, any maximal immediate algebraic extension `W` of `P = perfectHull ⊥` is
tame, with `p`-divisible value group having `p`-group quotient over `vK`, and perfect residue
field purely inseparable over `𝓀[K]`. -/
theorem isTameField_of_maximal_isImmediate_perfectHull
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦
      ∃ hPM : perfectHull (⊥ : IntermediateField K K̃) ≤ M, IsImmediateLe hPM) W) :
    letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap W K̃); haveI := valuativeExtension_of_intermediateField W
    haveI : IsHenselian W := IsHenselian.of_algebraic (K := K) (L := W)
    IsTameField W ∧
      (∀ γ : (ValueGroupWithZero W)ˣ, ∃ δ : (ValueGroupWithZero W)ˣ, δ ^ p = γ) ∧
      (∀ γ : (ValueGroupWithZero W)ˣ, ∃ n : ℕ, ∃ α : (ValueGroupWithZero K)ˣ,
        Units.map (mapValueGroupWithZero K W).toMonoidHom α = γ ^ (p ^ n)) ∧
      PerfectField 𝓀[W] ∧ IsPurelyInseparable 𝓀[K] 𝓀[W] := by
  let P : IntermediateField K K̃ := perfectHull (⊥ : IntermediateField K K̃)
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap P K̃); let := ValuativeRel.comap (algebraMap W K̃)
  have := valuativeExtension_of_intermediateField P;
    have := valuativeExtension_of_intermediateField W
  have : IsHenselian W := IsHenselian.of_algebraic (K := K) (L := W)
  obtain ⟨hPW, hPW_imm⟩ := hW.prop; let : Algebra P W := (inclusion hPW).toRingHom.toAlgebra
  have : IsScalarTower K P W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension P W := valExtOfLe hPW
  have hmaxW : IsAlgebraicallyMaximal W :=
    isAlgebraicallyMaximal_of_forall_immediate_le fun M' hWM' hWM'_imm ↦ by
      let := ValuativeRel.comap (algebraMap M' K̃)
      let : Algebra W M' := (inclusion hWM').toRingHom.toAlgebra
      let : Algebra P M' := (inclusion (hPW.trans hWM')).toRingHom.toAlgebra
      have : IsScalarTower P W M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have := valExtOfLe hWM'; have := valExtOfLe (hPW.trans hWM')
      exact hW.le_of_ge ⟨hPW.trans hWM', isImmediate_comp hPW_imm hWM'_imm⟩ hWM'
  have : Algebra.IsAlgebraic P W := Algebra.IsAlgebraic.tower_top (K := K) P
  have : PerfectField W := Algebra.IsAlgebraic.perfectField P
  have : CharP W p := charP_of_injective_algebraMap (algebraMap K W).injective p
  have hWtame : IsTameField W := isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmaxW
  have : CharP 𝓀[W] p := charP_residueField_of_charP p; have : ExpChar 𝓀[W] p := .prime hp.out
  have : CharP 𝓀[K] p := charP_residueField_of_charP p; have : ExpChar 𝓀[K] p := .prime hp.out
  have hP_pw : IsPurelyWild K P := isPurelyWild_perfectHull
    (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr (bot_inf_eq _))
  refine ⟨hWtame, fun γ ↦ by simpa [ringExpChar.eq 𝓀[W] p] using hWtame.exists_pow_eq γ, ?_,
    hWtame.isClosedUnderPurelyWildPthRoots.perfectField_residueField, ?_⟩
  · intro γ; obtain ⟨αP, hαP⟩ := hPW_imm.1 γ.1
    let uP : (ValueGroupWithZero P)ˣ :=
      Units.mk0 αP fun h0 ↦ γ.ne_zero (by rw [← hαP, h0, map_zero])
    obtain ⟨n, hn⟩ := hP_pw.1 (QuotientGroup.mk uP)
    rw [ringExpChar.eq 𝓀[K] p, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn
    obtain ⟨α, hα⟩ := hn; refine ⟨n, α, Units.ext ?_⟩
    change mapValueGroupWithZero K W α.1 = γ.1 ^ p ^ n
    rw [← mapValueGroupWithZero_comp (K := K) (F := P) (L := W), MonoidWithZeroHom.comp_apply,
      show mapValueGroupWithZero K P α.1 = (uP ^ p ^ n).1 from congrArg Units.val hα]
    rw [Units.val_pow_eq_pow_val, map_pow]; exact congrArg (· ^ p ^ n) hαP
  · have : IsPurelyInseparable 𝓀[K] 𝓀[P] := hP_pw.2
    have : IsPurelyInseparable 𝓀[P] 𝓀[W] := isPurelyInseparable_iff.mpr fun ζ ↦
      ⟨by obtain ⟨η, rfl⟩ := hPW_imm.2 ζ; exact isIntegral_algebraMap, fun _ ↦ hPW_imm.2 ζ⟩
    have : IsScalarTower 𝓀[K] 𝓀[P] 𝓀[W] :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by rw [residue_algebraMap_comp (B := P)]; rfl
    exact IsPurelyInseparable.trans 𝓀[K] 𝓀[P] 𝓀[W]
end ValuativeRel
