/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import ValuationTheory.Henselian.HenselianPart
public import ValuationTheory.Henselian.CoreValuation
public import ValuationTheory.Defect.ResidueCharZero
public import ValuationTheory.Tame.CoarseningHenselian
public import ValuationTheory.FieldTheory.ArtinSchreierRealClosed

/-!
# Helpers for Kuhlmann's Theorem 14.47

This file provides four groups of results used in the proof of Kuhlmann's Theorem 14.47 (§14.13):
1. `IsHenselianByFinite` and finiteness of the henselization for henselian-by-finite valued fields.
2. Compatibility of a valuation with a field ordering (`IsCompatibleWithOrder`) and formal reality
   transfer between a valued field and its residue field.
3. Algebraic closedness of the residue field of an algebraically closed valued field.
4. Defectlessness of a henselian valued field admitting a coarsening with algebraically closed
   residue field of characteristic zero.
-/

@[expose] public section

noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### 1. Henselian-by-finite valued fields -/

/-- A valued field `(K, v)` is *henselian-by-finite* (Kuhlmann, §14.13) if it is not henselian,
yet admits a finite algebraic extension `(L|K, v)` that is henselian. -/
def IsHenselianByFinite (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ¬ IsHenselian K ∧ ∃ (L : IntermediateField K (AlgebraicClosure K)),
    FiniteDimensional K L ∧ ∃ vL : extensions K L, @IsHenselian L _ vL.1

/-- If `(K, v)` is henselian-by-finite, then its henselization `Henselization K` is a finite
extension of `K`. (Kuhlmann, Theorem 14.47) -/
theorem finiteDimensional_henselization_of_isHenselianByFinite {K : Type u} [Field K]
    [ValuativeRel K] (h : IsHenselianByFinite K) :
    FiniteDimensional K (Henselization K) := by
  obtain ⟨-, L, hfin, vL, hL⟩ := h
  let w : extensions K (AlgebraicClosure K) := chooseExtensionToAlgClosure L vL
  have hwL : @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
      (algebraMap L (AlgebraicClosure K)) = vL.1 :=
    comap_chooseExtensionToAlgClosure L vL
  obtain ⟨φ, -, -⟩ :=
    existsUnique_algHom_of_isHenselian_intermediateField (defaultExtension K) w L (hwL.symm ▸ hL)
  have : FiniteDimensional K L := hfin
  let ψ : Henselization K →ₐ[K] L := φ.comp (Henselization.equivDefault K).toAlgHom
  exact Module.Finite.of_injective ψ.toLinearMap ψ.toRingHom.injective

/-! ### 2. Ordering compatibility and formal reality -/

/-- A valuation `v` on an ordered field `K` is *compatible with the ordering* if the valuation
ring `𝒪[K]` is convex with respect to the ordering. (Kuhlmann, Theorem 14.47) -/
def IsCompatibleWithOrder {K : Type u} [Field K] (v : ValuativeRel K) [LinearOrder K] : Prop :=
  ∀ x y : K, 0 ≤ x → x ≤ y → y ∈ (letI := v; 𝒪[K]) → x ∈ (letI := v; 𝒪[K])

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [Semiring R] {x : R} (hx : IsSumSq x) :
    ∃ (n : ℕ) (f : Fin n → R), x = ∑ i, f i ^ 2 := by
  induction hx using IsSumSq.rec' with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add hsq _ ih =>
    obtain ⟨u, rfl⟩ := hsq
    obtain ⟨n, f, hf⟩ := ih
    refine ⟨n + 1, Fin.cons u f, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, sq, hf]
    simp only [Fin.cons_succ]

/-- If the residue field `𝓀[K]` is semireal (formally real), then `K` is semireal.
(Kuhlmann, Theorem 14.47) -/
theorem isSemireal_of_isSemireal_residueField {K : Type u} [Field K] [ValuativeRel K]
    (h : IsSemireal 𝓀[K]) : IsSemireal K := by
  have : IsSemireal 𝓀[K] := h
  refine IsSemireal.of_not_isSumSq_neg_one fun hsum ↦ ?_
  obtain ⟨n, f, hf⟩ := exists_fin_sum_sq_of_isSumSq hsum
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hf
    exact neg_ne_zero.mpr one_ne_zero hf
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ valuation K (f i)) hne
  by_cases hle : valuation K (f i₀) ≤ 1
  · have hmem (i : Fin n) : f i ∈ 𝒪[K] :=
      mem_integer_iff_valuation_le_one.mpr ((hi₀_max i (Finset.mem_univ i)).trans hle)
    have hO : (-1 : 𝒪[K]) = ∑ i : Fin n, (⟨f i, hmem i⟩ : 𝒪[K]) ^ 2 := by
      apply Subtype.ext
      push_cast
      exact hf
    have hres : (-1 : 𝓀[K]) = ∑ i : Fin n, (IsLocalRing.residue 𝒪[K] ⟨f i, hmem i⟩) ^ 2 := by
      have h1 := congrArg (IsLocalRing.residue 𝒪[K]) hO
      simpa only [map_neg, map_one, map_sum, map_pow] using h1
    exact IsSemireal.not_isSumSq_neg_one 𝓀[K] (hres ▸ IsSumSq.sum fun i _ ↦ by
      rw [sq]; exact IsSumSq.mul_self _)
  · have hf0 : f i₀ ≠ 0 := fun h0 ↦ hle (by rw [h0, map_zero]; exact zero_le)
    have hv_pos : 0 < valuation K (f i₀) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf0)
    let a : K := (f i₀)⁻¹
    have ha_lt : valuation K a < 1 := by
      refine lt_of_not_ge fun hge ↦ hle ?_
      have h1a : (1 : K) ≤ᵥ a := ((valuation K).vle_iff_le).mpr (by rwa [map_one])
      have hmul : f i₀ ≤ᵥ 1 := by
        simpa [a, inv_mul_cancel₀ hf0] using ValuativeRel.mul_vle_mul_left h1a (f i₀)
      simpa using ((valuation K).vle_iff_le).mp hmul
    have ha_mem : a ∈ 𝒪[K] := mem_integer_iff_valuation_le_one.mpr ha_lt.le
    have ha_res : IsLocalRing.residue 𝒪[K] ⟨a, ha_mem⟩ = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one ⟨a, ha_mem⟩).mpr ha_lt)
    have hg_mem (i : Fin n) : f i * a ∈ 𝒪[K] := by
      dsimp only [a]
      rw [mem_integer_iff_valuation_le_one, map_mul, map_inv₀]
      exact (mul_inv_le_iff₀ hv_pos).mpr (by rw [one_mul]; exact hi₀_max i (Finset.mem_univ i))
    have hsplit : -(a ^ 2) = 1 + ∑ i ∈ Finset.univ.erase i₀, (f i * a) ^ 2 := by
      have h1 : (-1 : K) * a ^ 2 = (∑ i : Fin n, f i ^ 2) * a ^ 2 := congrArg (· * a ^ 2) hf
      rw [neg_one_mul, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h1
      have hterm (i : Fin n) : f i ^ 2 * a ^ 2 = (f i * a) ^ 2 := (mul_pow (f i) a 2).symm
      simp_rw [hterm] at h1
      have hdiag : (f i₀ * a) ^ 2 = 1 := by dsimp only [a]; rw [mul_inv_cancel₀ hf0, one_pow]
      rwa [hdiag] at h1
    have hO : -((⟨a, ha_mem⟩ : 𝒪[K]) ^ 2) =
        1 + ∑ i ∈ Finset.univ.erase i₀, (⟨f i * a, hg_mem i⟩ : 𝒪[K]) ^ 2 := by
      apply Subtype.ext
      push_cast
      exact hsplit
    have hres0 : (0 : 𝓀[K]) =
        1 + ∑ i ∈ Finset.univ.erase i₀,
          (IsLocalRing.residue 𝒪[K] ⟨f i * a, hg_mem i⟩) ^ 2 := by
      have h1 := congrArg (IsLocalRing.residue 𝒪[K]) hO
      simp only [map_neg, map_pow, map_add, map_one, map_sum, ha_res,
        zero_pow two_ne_zero, neg_zero] at h1
      exact h1
    have hneg1 : (-1 : 𝓀[K]) =
        ∑ i ∈ Finset.univ.erase i₀, (IsLocalRing.residue 𝒪[K] ⟨f i * a, hg_mem i⟩) ^ 2 :=
      add_eq_zero_iff_neg_eq.mp hres0.symm
    exact IsSemireal.not_isSumSq_neg_one 𝓀[K] (hneg1 ▸ IsSumSq.sum fun i _ ↦ by
      rw [sq]; exact IsSumSq.mul_self _)

/-- If a valuation `v` on an ordered field `K` is compatible with the ordering, then its residue
field is semireal. (Kuhlmann, Theorem 14.47) -/
theorem isSemireal_residueField_of_isCompatibleWithOrder {K : Type u} [Field K]
    (v : ValuativeRel K) [LinearOrder K] [IsStrictOrderedRing K]
    (h : IsCompatibleWithOrder v) : IsSemireal (letI := v; 𝓀[K]) := by
  let := v
  refine IsSemireal.of_not_isSumSq_neg_one fun hsum ↦ ?_
  obtain ⟨n, f, hf⟩ := exists_fin_sum_sq_of_isSumSq hsum
  choose g hg using fun i : Fin n ↦ IsLocalRing.residue_surjective (f i)
  let sO : 𝒪[K] := 1 + ∑ i : Fin n, g i ^ 2
  have hsO_res : IsLocalRing.residue 𝒪[K] sO = 0 := by
    simp only [sO, map_add, map_one, map_sum, map_pow, hg, ← hf, add_neg_cancel]
  have hs_eq : (sO : K) = 1 + ∑ i : Fin n, (g i : K) ^ 2 := by
    dsimp only [sO]; push_cast; rfl
  have hs_ge : (1 : K) ≤ sO.1 := by
    rw [hs_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i : K))
  have hs_pos : (0 : K) < sO.1 := lt_of_lt_of_le zero_lt_one hs_ge
  have hinv_le : (sO.1)⁻¹ ≤ 1 := by
    have hmul : (sO.1)⁻¹ * sO.1 ≤ 1 * sO.1 := by
      rw [inv_mul_cancel₀ hs_pos.ne', one_mul]; exact hs_ge
    exact le_of_mul_le_mul_right hmul hs_pos
  have hinv_mem : (sO.1)⁻¹ ∈ 𝒪[K] := h (sO.1)⁻¹ 1 (inv_nonneg.mpr hs_pos.le) hinv_le 𝒪[K].one_mem
  have hunit : IsUnit sO := isUnit_iff_exists_inv.mpr
    ⟨⟨(sO.1)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hs_pos.ne')⟩
  exact (IsLocalRing.residue_ne_zero_iff_isUnit sO).mpr hunit hsO_res

/-- A valuation with algebraically closed residue field is not compatible with any ordering on `K`.
(Kuhlmann, Theorem 14.47) -/
theorem not_isCompatibleWithOrder_of_isAlgClosed_residueField {K : Type u} [Field K]
    (v : ValuativeRel K) (h : IsAlgClosed (letI := v; 𝓀[K])) :
    ¬ ∃ (_ : LinearOrder K), IsStrictOrderedRing K ∧ IsCompatibleWithOrder v := by
  rintro ⟨_, _, hcompat⟩
  have hsemi : IsSemireal (letI := v; 𝓀[K]) :=
    isSemireal_residueField_of_isCompatibleWithOrder v hcompat
  let := v
  have : IsAlgClosed 𝓀[K] := h
  have : IsSemireal 𝓀[K] := hsemi
  exact IsSemireal.not_isSumSq_neg_one 𝓀[K] (IsAlgClosed.isSquare (-1 : 𝓀[K])).isSumSq

/-! ### 3. Algebraically closed residue field -/

/-- The residue field of an algebraically closed valued field is algebraically closed.
(Kuhlmann, Theorem 14.47) -/
theorem isAlgClosed_residueField_of_isAlgClosed {F : Type u} [Field F] [IsAlgClosed F]
    [ValuativeRel F] : IsAlgClosed 𝓀[F] := by
  classical
  refine IsAlgClosed.of_exists_root 𝓀[F] fun fbar hfbar_monic hfbar_irr ↦ ?_
  obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue 𝒪[F]) IsLocalRing.residue_surjective fbar)
    hfbar_monic
  let f : F[X] := fO.map (algebraMap 𝒪[F] F)
  have hf_monic : f.Monic := hfO_monic.map _
  have hf_deg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[F] F),
      ← hfO_monic.natDegree_map (IsLocalRing.residue 𝒪[F]), hfO_map,
      ← Polynomial.degree_eq_natDegree hfbar_monic.ne_zero]
    exact (Polynomial.degree_pos_of_irreducible hfbar_irr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hf_deg
  have ha_int : IsIntegral 𝒪[F] a := ⟨fO, hfO_monic, by
    rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨aO, haO⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha_int
  have haO_root : fO.eval aO = 0 := IsFractionRing.injective 𝒪[F] F <| by
    rw [map_zero, ← Polynomial.eval_map_apply, haO]
    exact ha
  exact ⟨IsLocalRing.residue 𝒪[F] aO, by
    rw [← hfO_map, Polynomial.eval_map_apply, haO_root, map_zero]⟩

/-! ### 4. Defectlessness from an algebraically closed char-0 coarsening -/

private lemma valuation_eq_of_isCoarsening {E : Type u} [Field E] {v w : ValuativeRel E}
    (h : v.IsCoarsening w) {x y : E}
    (hv : letI := v; valuation E x = valuation E y) :
    letI := w; valuation E x = valuation E y := by
  have hxy : v.vle x y := by let := v; exact ((valuation E).vle_iff_le).mpr hv.le
  have hyx : v.vle y x := by let := v; exact ((valuation E).vle_iff_le).mpr hv.symm.le
  let := w
  exact le_antisymm (((valuation E).vle_iff_le).mp (h x y hxy))
    (((valuation E).vle_iff_le).mp (h y x hyx))

private def coarseningUnitsHom {E : Type u} [Field E] {v w : ValuativeRel E}
    (h : v.IsCoarsening w) :
    (letI := v; (ValueGroupWithZero E)ˣ) →* (letI := w; (ValueGroupWithZero E)ˣ) :=
  letI := v
  let choose_x (g : (ValueGroupWithZero E)ˣ) : E :=
    Classical.choose (valuation_surjective (K := E) (g : ValueGroupWithZero E))
  have hchoose (g : (ValueGroupWithZero E)ˣ) :
      valuation E (choose_x g) = (g : ValueGroupWithZero E) :=
    Classical.choose_spec (valuation_surjective (K := E) (g : ValueGroupWithZero E))
  have hne (g : (ValueGroupWithZero E)ˣ) : choose_x g ≠ 0 :=
    (Valuation.ne_zero_iff (valuation E)).mp (by rw [hchoose g]; exact g.ne_zero)
  { toFun := fun g ↦
      letI := w
      Units.mk0 (valuation E (choose_x g)) ((Valuation.ne_zero_iff _).mpr (hne g))
    map_one' := by
      let := w
      apply Units.ext
      change valuation E (choose_x 1) = 1
      rw [← map_one (valuation E)]
      exact valuation_eq_of_isCoarsening h (by
        let := v; rw [hchoose 1, Units.val_one, map_one])
    map_mul' := fun g₁ g₂ ↦ by
      let := w
      apply Units.ext
      change valuation E (choose_x (g₁ * g₂)) =
        valuation E (choose_x g₁) * valuation E (choose_x g₂)
      rw [← map_mul (valuation E)]
      exact valuation_eq_of_isCoarsening h (by
        let := v; rw [hchoose (g₁ * g₂), map_mul, hchoose g₁, hchoose g₂, Units.val_mul]) }

private lemma coarseningUnitsHom_apply {E : Type u} [Field E] {v w : ValuativeRel E}
    (h : v.IsCoarsening w) {x : E} (hx : x ≠ 0) :
    ((coarseningUnitsHom h (letI := v; Units.mk0 (valuation E x)
        ((Valuation.ne_zero_iff _).mpr hx)) : (letI := w; (ValueGroupWithZero E)ˣ)) :
      (letI := w; ValueGroupWithZero E)) = (letI := w; valuation E x) :=
  valuation_eq_of_isCoarsening h
    (letI := v
     Classical.choose_spec (valuation_surjective (K := E)
       ((Units.mk0 (valuation E x) ((Valuation.ne_zero_iff _).mpr hx) :
         (ValueGroupWithZero E)ˣ) : ValueGroupWithZero E)))

private lemma coarseningUnitsHom_surjective {E : Type u} [Field E] {v w : ValuativeRel E}
    (h : v.IsCoarsening w) : Function.Surjective (coarseningUnitsHom h) := by
  intro u
  let := w
  obtain ⟨x, hx⟩ := valuation_surjective (K := E) (u : ValueGroupWithZero E)
  have hx0 : x ≠ 0 :=
    (Valuation.ne_zero_iff (valuation E)).mp fun h0 ↦ u.ne_zero (hx.symm.trans h0)
  refine ⟨?_, ?_⟩
  · let := v
    exact Units.mk0 (valuation E x) ((Valuation.ne_zero_iff _).mpr hx0)
  · apply Units.ext
    exact (coarseningUnitsHom_apply h hx0).trans hx

private lemma range_mapValueGroupWithZero_le_comap {F E : Type u} [Field F] [Field E]
    [Algebra F E] {vF wF : ValuativeRel F} {vE wE : ValuativeRel E}
    (hvwE : vE.IsCoarsening wE)
    (hvExt : letI := vF; letI := vE; ValuativeExtension F E)
    (hwExt : letI := wF; letI := wE; ValuativeExtension F E) :
    (letI := vF; letI := vE; haveI := hvExt
     (Units.map (ValuativeExtension.mapValueGroupWithZero F E).toMonoidHom).range) ≤
    (letI := wF; letI := wE; haveI := hwExt
     (Units.map (ValuativeExtension.mapValueGroupWithZero F E).toMonoidHom).range).comap
      (coarseningUnitsHom hvwE) := by
  rintro _ ⟨gF, rfl⟩
  let := vF
  obtain ⟨c, hc⟩ := valuation_surjective (K := F) (gF : ValueGroupWithZero F)
  have hc0 : c ≠ 0 :=
    (Valuation.ne_zero_iff (valuation F)).mp fun h0 ↦ gF.ne_zero (hc.symm.trans h0)
  have hca0 : algebraMap F E c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc0
  let := vE; have : ValuativeExtension F E := hvExt
  have hg_eq : Units.map (ValuativeExtension.mapValueGroupWithZero F E).toMonoidHom gF =
      Units.mk0 (valuation E (algebraMap F E c)) ((Valuation.ne_zero_iff _).mpr hca0) := by
    apply Units.ext
    change ValuativeExtension.mapValueGroupWithZero F E (gF : ValueGroupWithZero F) =
      valuation E (algebraMap F E c)
    rw [← hc, ValuativeExtension.mapValueGroupWithZero_valuation]
  rw [Subgroup.mem_comap, hg_eq]
  let := wF; let := wE; have : ValuativeExtension F E := hwExt
  refine ⟨Units.mk0 (valuation F c) ((Valuation.ne_zero_iff _).mpr hc0), ?_⟩
  apply Units.ext
  change ValuativeExtension.mapValueGroupWithZero F E (valuation F c) = _
  rw [ValuativeExtension.mapValueGroupWithZero_valuation]
  exact (coarseningUnitsHom_apply hvwE hca0).symm

private lemma ramificationIdx_le_of_isCoarsening {F E : Type u} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {vF wF : ValuativeRel F} {vE wE : ValuativeRel E}
    (hvwE : vE.IsCoarsening wE)
    (hvExt : letI := vF; letI := vE; ValuativeExtension F E)
    (hwExt : letI := wF; letI := wE; ValuativeExtension F E) :
    (letI := wF; letI := wE; haveI := hwExt; ValuativeExtension.ramificationIdx F E) ≤
      (letI := vF; letI := vE; haveI := hvExt; ValuativeExtension.ramificationIdx F E) := by
  have hdvd := Subgroup.index_dvd_of_le (range_mapValueGroupWithZero_le_comap hvwE hvExt hwExt)
  rw [Subgroup.index_comap_of_surjective _ (coarseningUnitsHom_surjective hvwE)] at hdvd
  let := vF; let := vE; have : ValuativeExtension F E := hvExt
  exact Nat.le_of_dvd
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := F) (L := E))) hdvd

private lemma ramificationIdx_eq_finrank_of_isHenselian_of_isAlgClosed_of_charZero
    {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E] [IsHenselian F]
    [IsAlgClosed 𝓀[F]] [CharZero 𝓀[F]] :
    ValuativeExtension.ramificationIdx F E = Module.finrank F E := by
  have hef : ValuativeExtension.ramificationIdx F E * ValuativeExtension.inertiaDeg F E =
      Module.finrank F E :=
    ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian
  have : FiniteDimensional 𝓀[F] 𝓀[E] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := F) (L := E))
  have : Algebra.IsAlgebraic 𝓀[F] 𝓀[E] := Algebra.IsAlgebraic.of_finite 𝓀[F] 𝓀[E]
  have htop : (⊤ : IntermediateField 𝓀[F] 𝓀[E]) = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ⊤
  have hf1 : ValuativeExtension.inertiaDeg F E = 1 := by
    change Module.finrank 𝓀[F] 𝓀[E] = 1
    rw [← IntermediateField.finrank_top' (F := 𝓀[F]) (E := 𝓀[E]), htop,
      IntermediateField.finrank_bot]
  rwa [hf1, mul_one] at hef

/-- A henselian valued field `(F, v)` admitting a coarsening `w` whose residue field is
algebraically closed of characteristic zero is defectless. (Kuhlmann, Theorem 14.47) -/
theorem isDefectless_of_isCoarsening_of_isAlgClosed_residueField {F : Type u} [Field F]
    [v : ValuativeRel F] [hv : IsHenselian F] (w : ValuativeRel F) (hvw : v.IsCoarsening w)
    (halg : IsAlgClosed (letI := w; 𝓀[F])) (hchar : CharZero (letI := w; 𝓀[F])) :
    @IsDefectless F _ v := by
  let := v
  constructor
  intro E _
  have hsub_v : Subsingleton (@extensions F E _ _ _ v) :=
    @IsHenselian.subsingleton_extensions F E _ _ _ _ v hv
  obtain ⟨vE⟩ : Nonempty (@extensions F E _ _ _ v) := inferInstance
  obtain ⟨wE, hvwE, hwE_mem⟩ := exists_isCoarsening_mem_extensions hvw vE.2
  have hw_hens : @IsHenselian F _ w := @isHenselian_of_isCoarsening F _ v hv w hvw
  have hw_eq :=
    @ramificationIdx_eq_finrank_of_isHenselian_of_isAlgClosed_of_charZero F E _ _ _ _
      w wE hwE_mem hw_hens halg hchar
  have hle := ramificationIdx_le_of_isCoarsening (vF := v) (wF := w) hvwE vE.2 hwE_mem
  let := vE.1
  have : ValuativeExtension F E := vE.2
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton F E]
  have hfund : ValuativeExtension.ramificationIdx F E * ValuativeExtension.inertiaDeg F E ≤
      Module.finrank F E :=
    ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank
  have hf_pos : 1 ≤ ValuativeExtension.inertiaDeg F E :=
    ValuativeExtension.inertiaDeg_pos
  have he_le : ValuativeExtension.ramificationIdx F E ≤
      ValuativeExtension.ramificationIdx F E * ValuativeExtension.inertiaDeg F E :=
    Nat.le_mul_of_pos_right _ hf_pos
  exact le_antisymm hfund (le_trans hw_eq.ge (le_trans hle he_le))

end ValuativeRel

end
