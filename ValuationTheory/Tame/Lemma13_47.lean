/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma13_47Residue

/-!
# Kuhlmann Lemma 13.47: place decompositions of separably tame fields

Formalizes `lemma13_47` (**Kuhlmann, §13.10, Lemma 13.47**): for a place decomposition
`P = P₁P₂` of a separably tame valued field `(K, v)`, the induced valuation on `KP₁` is
separably tame (and tame when `P₁` is non-trivial).
-/

@[expose] public section

open scoped Polynomial ValuativeRel
open Polynomial IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

private lemma isHenselian_and_isSeparablyTameField_of_ringEquiv {K L : Type u} [Field K] [Field L]
    [vK : ValuativeRel K] [vL : ValuativeRel L] [IsHenselian K] (hK : IsSeparablyTameField K)
    [Nontrivial (ValueGroupWithZero K)ˣ] (e : K ≃+* L)
    (he : ∀ x y : K, vL.vle (e x) (e y) ↔ vK.vle x y) :
    IsHenselian L ∧ (∀ [IsHenselian L], IsSeparablyTameField L) := by
  have hmem (x : K) : e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K] := by
    rw [mem_integer_iff_valuation_le_one, mem_integer_iff_valuation_le_one, ← map_one (valuation L),
      ← (valuation L).vle_iff_le, ← map_one (valuation K), ← (valuation K).vle_iff_le, ← map_one e]
    exact he x 1
  let eO : 𝒪[K] ≃+* 𝒪[L] :=
    { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem _).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  have hmax_iff (x : 𝒪[K]) :
      eO x ∈ IsLocalRing.maximalIdeal 𝒪[L] ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one, ← not_le,
      ← not_le, ← map_one (valuation L), ← (valuation L).vle_iff_le, ← map_one (valuation K),
      ← (valuation K).vle_iff_le, ← map_one e]
    exact not_congr (he 1 x.1)
  obtain ⟨hL_hens, ⟨eRes⟩⟩ :=
    isHenselian_and_residueEquiv_of_surj eO.toRingHom eO.surjective hmax_iff
  refine ⟨hL_hens, ?_⟩
  intro _
  have htfae := ((isSeparablyTameField_tfae (K := K)).out 1 3).mp hK
  have hL_perf : PerfectField 𝓀[L] := @PerfectField.of_ringEquiv 𝓀[K] 𝓀[L] _ _ eRes htfae.2.2
  have hL_div : ∀ γ : (ValueGroupWithZero L)ˣ,
      ∃ δ : (ValueGroupWithZero L)ˣ, δ ^ ringExpChar 𝓀[L] = γ := by
    rw [ringExpChar_eq_of_ringEquiv eRes]; intro γ
    obtain ⟨y, hy⟩ := valuation_surjective (K := L) γ.1
    have hx0 : e.symm y ≠ 0 := fun h0 ↦ γ.ne_zero
      (by rw [← hy, show y = 0 by simpa using congrArg e h0, map_zero])
    obtain ⟨δK, hδK⟩ := htfae.2.1
      (Units.mk0 (valuation K (e.symm y)) ((Valuation.ne_zero_iff _).mpr hx0))
    obtain ⟨z, hz⟩ := valuation_surjective (K := K) δK.1
    have hz0 : z ≠ 0 := fun h0 ↦ δK.ne_zero (by rw [← hz, h0, map_zero])
    have hvK : valuation K (z ^ ringExpChar 𝓀[K]) = valuation K (e.symm y) := by
      rw [map_pow, hz, ← Units.val_pow_eq_pow_val, hδK, Units.val_mk0]
    have hvL : valuation L (e z ^ ringExpChar 𝓀[K]) = valuation L y := by
      rw [← map_pow]
      have h1 := (he (z ^ ringExpChar 𝓀[K]) (e.symm y)).mpr (((valuation K).vle_iff_le).mpr hvK.le)
      have h2 := (he (e.symm y) (z ^ ringExpChar 𝓀[K])).mpr (((valuation K).vle_iff_le).mpr hvK.ge)
      rw [e.apply_symm_apply] at h1 h2
      exact le_antisymm (((valuation L).vle_iff_le).mp h1) (((valuation L).vle_iff_le).mp h2)
    refine ⟨Units.mk0 (valuation L (e z))
      ((Valuation.ne_zero_iff _).mpr fun h0 ↦ hz0 (e.injective (by simpa using h0))), Units.ext ?_⟩
    change valuation L (e z) ^ ringExpChar 𝓀[K] = γ.1; rw [← map_pow, hvL, hy]
  have hL_sam : IsSeparableAlgebraicallyMaximal L :=
    isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly.mpr fun f hf ↦ by
      have hg_sep : (f.map e.symm.toRingHom).Separable := by
        obtain ⟨u, q, huq⟩ := hf; refine ⟨u.map e.symm.toRingHom, q.map e.symm.toRingHom, ?_⟩
        simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using
          congrArg (Polynomial.map e.symm.toRingHom) huq
      obtain ⟨a, ha⟩ := isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly.mp
        htfae.1 _ hg_sep
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id L :=
        RingHom.ext e.apply_symm_apply
      have heval (x : K) : e ((f.map e.symm.toRingHom).eval x) = f.eval (e x) := by
        change e.toRingHom ((f.map e.symm.toRingHom).eval x) = f.eval (e.toRingHom x)
        rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp, Polynomial.map_id]
      refine ⟨eO a, fun b ↦ ((valuation L).vle_iff_le).mp ?_⟩
      have h1 := (he _ _).mpr (((valuation K).vle_iff_le).mpr (ha (eO.symm b)))
      rw [heval, heval, show e (eO.symm b).1 = b.1 from e.apply_symm_apply b.1] at h1
      exact h1
  exact isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField
    hL_sam hL_div hL_perf

/-- **Kuhlmann, §13.10, Lemma 13.47** (full place-decomposition statement): let `(K, v)` be a
separably tame field, let `w₁₂` be a coarsening of `v` (corresponding to `P₁ P₂`), and let `H`
be a non-trivial convex subgroup of the value group of `w₁₂` (corresponding to `P₂`). Then the
residue field of the coarsening `w₁` of `w₁₂` by `H` (corresponding to `K_{P₁}`), equipped with
the induced valuation `v₂` (corresponding to `P₂`), is henselian and separably tame; if moreover
`H ≠ ⊤` (i.e. `P₁` is non-trivial), then it is a tame field. -/
theorem lemma13_47 {K : Type u} [Field K] [v : ValuativeRel K]
    [IsHenselian K] (hK : IsSeparablyTameField K)
    {w₁₂ : ValuativeRel K} (hvw₁₂ : IsCoarsening v w₁₂)
    {H : letI := w₁₂; Subgroup (ValueGroupWithZero K)ˣ}
    (hH : letI := w₁₂; IsConvexSubgroup H) (hH_ne_bot : H ≠ ⊥) :
    letI := @coarseningByConvexSubgroup K _ w₁₂ H
    letI : ValuativeRel 𝓀[K] := @residueValuativeRelOfCoarsening K _ w₁₂ H hH
    IsHenselian 𝓀[K] ∧ (∀ [IsHenselian 𝓀[K]], IsSeparablyTameField 𝓀[K]) ∧
      (H ≠ ⊤ → ∀ [IsHenselian 𝓀[K]], IsTameField 𝓀[K]) := by
  have hw₁₂_nt : letI := w₁₂; Nontrivial (ValueGroupWithZero K)ˣ := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hH_ne_bot (eq_bot_iff.mpr fun g _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim g 1))
  have hv : @IsHenselian K _ v := inferInstance
  have hw₁₂_hens : @IsHenselian K _ w₁₂ := @isHenselian_of_isCoarsening K _ v hv w₁₂ hvw₁₂
  have hw₁₂_st : @IsSeparablyTameField K _ w₁₂ hw₁₂_hens :=
    @isSeparablyTameField_of_coarsening K _ v hv hK w₁₂ hvw₁₂ hw₁₂_nt
  by_cases hH_top : H = ⊤
  · subst hH_top
    let w₁ := @coarseningByConvexSubgroup K _ w₁₂ ⊤
    let Ow₁ := (letI := w₁; 𝒪[K]); let Kw₁ := (letI := w₁; 𝓀[K])
    let res₁ : Ow₁ →+* Kw₁ := (letI := w₁; IsLocalRing.residue 𝒪[K])
    let v₂ : ValuativeRel Kw₁ := @residueValuativeRelOfCoarsening K _ w₁₂ ⊤ hH
    have hmem (x : K) : letI := w₁; x ∈ 𝒪[K] := by
      have hw1 : w₁.vle x 1 := by
        by_cases hx : x = 0; · exact Or.inl hx
        let := w₁₂
        exact Or.inr ⟨one_ne_zero, Units.mk0 (valuation K x) ((Valuation.ne_zero_iff _).mpr hx),
          Subgroup.mem_top _, by simp⟩
      let := w₁; exact mem_integer_iff_valuation_le_one.mpr
        (by simpa using ((valuation K).vle_iff_le).mp hw1)
    let f : K →+* Kw₁ :=
      { toFun := fun x ↦ res₁ ⟨x, hmem x⟩
        map_one' := map_one res₁
        map_mul' := fun x y ↦ map_mul res₁ ⟨x, hmem x⟩ ⟨y, hmem y⟩
        map_zero' := map_zero res₁
        map_add' := fun x y ↦ map_add res₁ ⟨x, hmem x⟩ ⟨y, hmem y⟩ }
    let e : K ≃+* Kw₁ := RingEquiv.ofBijective f ⟨f.injective, fun y ↦ by
      obtain ⟨a, rfl⟩ := @IsLocalRing.residue_surjective Ow₁ _ _ y; exact ⟨a.1, rfl⟩⟩
    have he : ∀ x y : K, v₂.vle (e x) (e y) ↔ w₁₂.vle x y := fun x y ↦ by
      by_cases hy : y = 0
      · subst hy
        rw [map_zero, @vle_zero_iff Kw₁ _ v₂, @vle_zero_iff K _ w₁₂, map_eq_zero_iff e e.injective]
      · exact @residueValuativeRelOfCoarsening_vle_iff K _ w₁₂ ⊤ hH ⟨x, hmem x⟩ ⟨y, hmem y⟩
          (fun h0 ↦ hy (e.injective (h0.trans (map_zero e).symm)))
    obtain ⟨h1, h2⟩ := @isHenselian_and_isSeparablyTameField_of_ringEquiv K Kw₁ _ _ w₁₂ v₂
      hw₁₂_hens hw₁₂_st hw₁₂_nt e he
    exact ⟨h1, h2, fun h ↦ (h rfl).elim⟩
  · obtain ⟨h1, h2⟩ := @isTameField_residueValuativeRelOfCoarsening K _ w₁₂ hw₁₂_hens hw₁₂_st
      H hH hH_ne_bot hH_top
    let := @coarseningByConvexSubgroup K _ w₁₂ H
    let : ValuativeRel 𝓀[K] := @residueValuativeRelOfCoarsening K _ w₁₂ H hH
    refine ⟨h1, ?_, fun _ ↦ h2⟩
    intro _
    exact fun E _ hfd ↦ h2 E le_top hfd

end ValuativeRel
