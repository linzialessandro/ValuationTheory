/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Proposition14_41KHelpers
public import ValuationTheory.Tame.CoarseningHenselian
public import ValuationTheory.Tame.Section14_11
public import ValuationTheory.Tame.Section14_12

/-!
# Kuhlmann Proposition 14.41 (`K`-extremal half)

Formalization of the `K`-extremal direction of **Kuhlmann, §14.11, Proposition 14.41**:
a valued field that is `K`-extremal with respect to every separable univariate polynomial is
henselian, together with the unassumed-henselianity `K`-extremal sufficiency corollaries for
Proposition 14.40 (§14.11) and §14.12.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial
universe u

namespace ValuativeRel

private lemma p41_exists_archimedean_residue_nonHenselian {L : Type u} [Field L]
    [v : ValuativeRel L]
    (hfin : { H : Subgroup (ValueGroupWithZero L)ˣ | IsConvexSubgroup H }.Finite)
    (hnh : ¬ IsHenselian L) :
    ∃ (H₁ : Subgroup (ValueGroupWithZero L)ˣ) (_ : IsConvexSubgroup H₁) (w₀ : ValuativeRel L)
      (Hb₁ : Subgroup (letI := w₀; (ValueGroupWithZero L)ˣ))
      (hHb₁ : letI := w₀; IsConvexSubgroup Hb₁),
      w₀.IsCoarsening (letI := w₀; coarseningByConvexSubgroup Hb₁) ∧
      (letI := w₀; coarseningByConvexSubgroup Hb₁) = @coarseningByConvexSubgroup L _ v H₁ ∧
      (letI := (letI := w₀; coarseningByConvexSubgroup Hb₁);
        let vb := @residueValuativeRelOfCoarsening L _ w₀ Hb₁ hHb₁;
        ¬ @IsHenselian 𝓀[L] _ vb ∧
          ∀ γ δ : (letI := vb; ValueGroupWithZero 𝓀[L]),
            γ ≠ 0 → γ < 1 → δ ≠ 0 → ∃ n : ℕ, γ ^ n < δ) ∧
      v.IsCoarsening w₀ := by
  obtain ⟨H₀, H₁, hH₀, hH₁, hlt, hconsec, hw₁_hens, hw₀_nh⟩ :=
    exists_nonHenselian_archimedean_coarsening hfin hnh
  have hmem_btw : ∀ {H : Subgroup (ValueGroupWithZero L)ˣ}, IsConvexSubgroup H →
      ∀ {a b u : (ValueGroupWithZero L)ˣ}, a ∈ H → b ∈ H → a ≤ u → u ≤ b → u ∈ H := by
    intro H hH a b u ha hb hau hub
    simpa [mul_inv_cancel_left] using H.mul_mem ha (hH (a⁻¹ * b) (H.mul_mem (H.inv_mem ha) hb)
      (a⁻¹ * u) ((mul_le_mul_iff_left a).mp (by simpa using hau))
      ((mul_le_mul_iff_left a⁻¹).mpr hub))
  let w₀ : ValuativeRel L := coarseningByConvexSubgroup H₀
  have hvw₀ : v.IsCoarsening w₀ := @isCoarsening_coarseningByConvexSubgroup L _ v H₀
  let Hb₁ : Subgroup (letI := w₀; (ValueGroupWithZero L)ˣ) :=
    letI := w₀
    { carrier := { u | ∃ (x : L) (_ : x ≠ 0), valuation L x = (u : ValueGroupWithZero L) ∧
        ∃ h ∈ H₁, (@valuation L _ v) x = (h : @ValueGroupWithZero L _ v) }
      one_mem' := ⟨1, one_ne_zero, by simp, 1, H₁.one_mem, by rw [map_one, Units.val_one]⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨x, hx, hxu, h₁, hh₁, hxv⟩ ⟨y, hy, hyv, h₂, hh₂, hyv'⟩
        exact ⟨x * y, mul_ne_zero hx hy, by simp [hxu, hyv],
          h₁ * h₂, H₁.mul_mem hh₁ hh₂, by rw [map_mul, hxv, hyv', Units.val_mul]⟩
      inv_mem' := by
        rintro u ⟨x, hx, hxu, h₁, hh₁, hxv⟩
        exact ⟨x⁻¹, inv_ne_zero hx, by simp [hxu], h₁⁻¹, H₁.inv_mem hh₁,
          by rw [map_inv₀, hxv, Units.val_inv_eq_inv_val]⟩ }
  have hHb₁ : letI := w₀; IsConvexSubgroup Hb₁ := by
    let := w₀
    rintro g ⟨a, ha0, hga, h₁, hh₁, hav⟩ u hu1 hug
    obtain ⟨b, hbu⟩ := valuation_surjective (K := L) (u : ValueGroupWithZero L)
    have hb0 : b ≠ 0 := (Valuation.ne_zero_iff _).mp (hbu.symm ▸ u.ne_zero)
    have hw1b : w₀.vle 1 b := ((valuation L).vle_iff_le).mpr (by rw [map_one, hbu]; exact hu1)
    have hwba : w₀.vle b a := ((valuation L).vle_iff_le).mpr (by rw [hbu, hga]; exact hug)
    rcases hw1b with h10 | ⟨_, h₀, hh₀, hle₁⟩; · exact (one_ne_zero h10).elim
    rcases hwba with hb0' | ⟨_, h₀', hh₀', hle₂⟩; · exact (hb0 hb0').elim
    let ub : (letI := v; (ValueGroupWithZero L)ˣ) :=
      Units.mk0 ((@valuation L _ v) b) ((Valuation.ne_zero_iff (@valuation L _ v)).mpr hb0)
    have hlo : h₀⁻¹ ≤ ub := (mul_le_mul_iff_right h₀).mp <| by
      rw [inv_mul_cancel, ← Units.val_le_val]; simpa [ub] using hle₁
    have hhi : ub ≤ h₁ * h₀' := by rw [← Units.val_le_val]; simpa [ub, hav] using hle₂
    exact ⟨b, hb0, hbu, ub,
      hmem_btw hH₁ (H₁.inv_mem (hlt.le hh₀)) (H₁.mul_mem hh₁ (hlt.le hh₀')) hlo hhi, rfl⟩
  let w₁' : ValuativeRel L := @coarseningByConvexSubgroup L _ w₀ Hb₁
  have hw₁_eq : w₁' = @coarseningByConvexSubgroup L _ v H₁ := by
    ext x y; constructor
    · rintro (rfl | ⟨hy, u, ⟨z, hz0, hzu, h₁, hh₁, hzv⟩, hle⟩); · exact Or.inl rfl
      by_cases hx : x = 0; · exact Or.inl hx
      have hw0 : w₀.vle x (y * z) := by
        let := w₀; exact ((valuation L).vle_iff_le).mpr (by rwa [map_mul, hzu])
      rcases hw0 with hx0 | ⟨_, h₀, hh₀, hle₀⟩; · exact (hx hx0).elim
      exact Or.inr ⟨hy, h₁ * h₀, H₁.mul_mem hh₁ (hlt.le hh₀), by
        simpa [map_mul, hzv, mul_assoc] using hle₀⟩
    · rintro (rfl | ⟨hy, h₁, hh₁, hle⟩); · exact Or.inl rfl
      let := v
      obtain ⟨z, hzv⟩ := valuation_surjective (K := L) h₁.val
      have hz0 : z ≠ 0 := (Valuation.ne_zero_iff _).mp (hzv.symm ▸ h₁.ne_zero)
      have hw0 : w₀.vle x (y * z) := hvw₀ x (y * z)
        (((valuation L).vle_iff_le).mpr (by rw [map_mul, hzv]; exact hle))
      let := w₀
      let u : (ValueGroupWithZero L)ˣ :=
        Units.mk0 (valuation L z) ((Valuation.ne_zero_iff _).mpr hz0)
      exact Or.inr ⟨hy, u, ⟨z, hz0, rfl, h₁, hh₁, hzv⟩, by
        simpa [u, map_mul] using ((valuation L).vle_iff_le).mp hw0⟩
  refine ⟨H₁, hH₁, w₀, Hb₁, hHb₁, @isCoarsening_coarseningByConvexSubgroup L _ w₀ Hb₁, hw₁_eq,
    ⟨fun hr ↦ hw₀_nh (@isHenselian_of_coarsening_and_residue L _ w₀ Hb₁ hHb₁
      (by change @IsHenselian L _ w₁'; rw [hw₁_eq]; exact hw₁_hens) hr), ?_⟩, hvw₀⟩
  let := w₁'; let vb : ValuativeRel 𝓀[L] := @residueValuativeRelOfCoarsening L _ w₀ Hb₁ hHb₁
  let res : 𝒪[L] →+* 𝓀[L] := IsLocalRing.residue 𝒪[L]
  intro γ δ hγ0 hγ1 hδ0; by_contra hno; push Not at hno
  obtain ⟨ab, hab⟩ := @valuation_surjective 𝓀[L] _ vb γ
  obtain ⟨bb, hbb⟩ := @valuation_surjective 𝓀[L] _ vb δ
  obtain ⟨a, ha_res⟩ := IsLocalRing.residue_surjective ab
  obtain ⟨b, hb_res⟩ := IsLocalRing.residue_surjective bb
  have ha_res0 : res a ≠ 0 := ha_res.symm ▸ (Valuation.ne_zero_iff _).mp (hab.symm ▸ hγ0)
  have hb_res0 : res b ≠ 0 := hb_res.symm ▸ (Valuation.ne_zero_iff _).mp (hbb.symm ▸ hδ0)
  have ha0 : a.1 ≠ 0 := fun h0 ↦ ha_res0 (by rw [show a = 0 from Subtype.ext h0, map_zero])
  have hb0 : b.1 ≠ 0 := fun h0 ↦ hb_res0 (by rw [show b = 0 from Subtype.ext h0, map_zero])
  have hmem_H₁ : ∀ (x : 𝒪[L]) (hx0 : x.1 ≠ 0), res x ≠ 0 →
      Units.mk0 ((@valuation L _ v) x.1)
        ((Valuation.ne_zero_iff (@valuation L _ v)).mpr hx0) ∈ H₁ := by
    intro x hx0 hx_res
    have hval1 : valuation L x.1 = 1 := le_antisymm (mem_integer_iff_valuation_le_one.mp x.2)
      (le_of_not_gt fun hlt' ↦ hx_res ((IsLocalRing.residue_eq_zero_iff x).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt')))
    have hle1 : (@coarseningByConvexSubgroup L _ v H₁).vle x.1 1 :=
      hw₁_eq ▸ ((valuation L).vle_iff_le).mpr (by rw [hval1, map_one])
    have hge1 : (@coarseningByConvexSubgroup L _ v H₁).vle 1 x.1 :=
      hw₁_eq ▸ ((valuation L).vle_iff_le).mpr (by rw [hval1, map_one])
    rcases hle1 with hx0' | ⟨_, h₁, hh₁, hle⟩; · exact (hx0 hx0').elim
    rcases hge1 with h10 | ⟨_, h₁', hh₁', hge⟩; · exact (one_ne_zero h10).elim
    let ux : (letI := v; (ValueGroupWithZero L)ˣ) :=
      Units.mk0 ((@valuation L _ v) x.1) ((Valuation.ne_zero_iff (@valuation L _ v)).mpr hx0)
    have hlo : h₁'⁻¹ ≤ ux := (mul_le_mul_iff_right h₁').mp <| by
      rw [inv_mul_cancel, ← Units.val_le_val]; simpa [ux] using hge
    exact hmem_btw hH₁ (H₁.inv_mem hh₁') hh₁ hlo (by rw [← Units.val_le_val]; simpa [ux] using hle)
  let ua : (letI := v; (ValueGroupWithZero L)ˣ) :=
    Units.mk0 ((@valuation L _ v) a.1) ((Valuation.ne_zero_iff (@valuation L _ v)).mpr ha0)
  let ub : (letI := v; (ValueGroupWithZero L)ˣ) :=
    Units.mk0 ((@valuation L _ v) b.1) ((Valuation.ne_zero_iff (@valuation L _ v)).mpr hb0)
  have hua_H₁ : ua ∈ H₁ := hmem_H₁ a ha0 ha_res0
  have hub_H₁ : ub ∈ H₁ := hmem_H₁ b hb0 hb_res0
  have hnw₀ : ¬ w₀.vle 1 a.1 := fun hw ↦ by
    have hvb1 : vb.vle 1 ab := by
      rw [← ha_res, ← map_one res]
      exact (@residueValuativeRelOfCoarsening_vle_iff L _ w₀ Hb₁ hHb₁ 1 a ha_res0).mpr hw
    let := vb; exact not_le_of_gt hγ1 (by simpa [hab] using ((valuation 𝓀[L]).vle_iff_le).mp hvb1)
  have hua_nH₀ : ua ∉ H₀ := fun hmem ↦ hnw₀ <| Or.inr ⟨ha0, ua⁻¹, H₀.inv_mem hmem, by
    rw [map_one, Units.val_inv_eq_inv_val, Units.val_mk0,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr ha0)]⟩
  have hua_lt : ua < 1 := lt_of_not_ge fun hge ↦ hnw₀ <| Or.inr ⟨ha0, 1, H₀.one_mem, by
    simpa [ua] using Units.val_le_val.mpr hge⟩
  have hua_pow_le : ∀ n : ℕ, ua ^ n ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hua_lt.le).trans_eq (one_mul 1)
  let H : Subgroup (letI := v; (ValueGroupWithZero L)ˣ) :=
    { carrier := { u | ∃ (n : ℕ) (h₀ h₀' : (letI := v; (ValueGroupWithZero L)ˣ)),
        h₀ ∈ H₀ ∧ h₀' ∈ H₀ ∧ h₀ * ua ^ n ≤ u ∧ u ≤ h₀' * (ua⁻¹) ^ n }
      one_mem' := ⟨0, 1, 1, H₀.one_mem, H₀.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨n, h₀, h₀', hh₀, hh₀', hlo₁, hhi₁⟩ ⟨m, k₀, k₀', hk₀, hk₀', hlo₂, hhi₂⟩
        refine ⟨n + m, h₀ * k₀, h₀' * k₀', H₀.mul_mem hh₀ hk₀, H₀.mul_mem hh₀' hk₀', ?_, ?_⟩
        · rw [pow_add, mul_mul_mul_comm]; exact mul_le_mul' hlo₁ hlo₂
        · rw [pow_add, mul_mul_mul_comm]; exact mul_le_mul' hhi₁ hhi₂
      inv_mem' := by
        rintro u ⟨n, h₀, h₀', hh₀, hh₀', hlo, hhi⟩
        refine ⟨n, h₀'⁻¹, h₀⁻¹, H₀.inv_mem hh₀', H₀.inv_mem hh₀, ?_, ?_⟩
        · have h := inv_le_inv_iff.mpr hhi; rwa [mul_inv, inv_pow, inv_inv] at h
        · have h := inv_le_inv_iff.mpr hlo; rwa [mul_inv, ← inv_pow] at h }
  have hH_conv : letI := v; IsConvexSubgroup H := fun g ⟨n, _, h₀', _, hh₀', _, hhi⟩ x hx1 hxg ↦
    ⟨n, 1, h₀', H₀.one_mem, hh₀', by simpa using (hua_pow_le n).trans hx1, hxg.trans hhi⟩
  have hHH₁ : H ≤ H₁ := fun u ⟨n, h₀, h₀', hh₀, hh₀', hlo, hhi⟩ ↦
    hmem_btw hH₁ (H₁.mul_mem (hlt.le hh₀) (H₁.pow_mem hua_H₁ n))
      (H₁.mul_mem (hlt.le hh₀') (H₁.pow_mem (H₁.inv_mem hua_H₁) n)) hlo hhi
  rcases hconsec H hH_conv (fun h₀ hh₀ ↦ ⟨0, h₀, h₀, hh₀, hh₀, by simp, by simp⟩) hHH₁ with
    hEq₀ | hEq₁
  · exact hua_nH₀ (hEq₀ ▸ ⟨1, 1, 1, H₀.one_mem, H₀.one_mem, by simp, by
      simpa using hua_lt.le.trans (Left.one_le_inv_iff.mpr hua_lt.le)⟩)
  · obtain ⟨n, h₀, _, hh₀, _, hlo, _⟩ := hEq₁ ▸ hub_H₁
    have hle' : ua ^ n ≤ ub * h₀⁻¹ := (mul_le_mul_iff_left h₀).mp <| by
      simpa [mul_left_comm, mul_inv_cancel] using hlo
    have hw0_an : w₀.vle (a ^ n).1 b.1 := Or.inr ⟨hb0, h₀⁻¹, H₀.inv_mem hh₀, by
      simpa [ua, ub] using Units.val_le_val.mpr hle'⟩
    have hγn_le : γ ^ n ≤ δ := by
      have hvb_le := (@residueValuativeRelOfCoarsening_vle_iff L _ w₀ Hb₁ hHb₁
        (a ^ n) b hb_res0).mpr hw0_an
      let := vb; simpa [map_pow, ha_res, hb_res, hab, hbb] using
        ((valuation 𝓀[L]).vle_iff_le).mp hvb_le
    have hγ_succ : γ ^ (n + 1) < γ ^ n := by
      rw [pow_succ]; simpa using mul_lt_mul_of_pos_left hγ1 (zero_lt_iff.mpr (pow_ne_zero n hγ0))
    exact not_lt_of_ge (hno (n + 1)) (hγ_succ.trans_le hγn_le)

private lemma p41_extend_coarsening {K : Type u} [Field K] [v : ValuativeRel K]
    (K₁ : Subfield K) (H₁ : Subgroup (letI := comap K₁.subtype; (ValueGroupWithZero K₁)ˣ)) :
    ∃ (wt : ValuativeRel K), v.IsCoarsening wt ∧
      (∀ x y : K₁, wt.vle (x : K) (y : K) ↔
        (@coarseningByConvexSubgroup K₁ _ (@comap K₁ K _ _ v K₁.subtype) H₁).vle x y) ∧
      (∀ z : K, wt.vle 1 z → ∃ y : K₁, (@valuation K _ v) (y : K) ≤ (@valuation K _ v) z ∧
        (@coarseningByConvexSubgroup K₁ _ (@comap K₁ K _ _ v K₁.subtype) H₁).vle y 1 ∧
        (@coarseningByConvexSubgroup K₁ _ (@comap K₁ K _ _ v K₁.subtype) H₁).vle 1 y) := by
  let v₁ : ValuativeRel K₁ := ValuativeRel.comap K₁.subtype
  let Ht : Subgroup (ValueGroupWithZero K)ˣ :=
    { carrier := { u | ∃ (h₁ h₂ : (letI := v₁; (ValueGroupWithZero K₁)ˣ)),
        h₁ ∈ H₁ ∧ h₂ ∈ H₁ ∧ ∃ (x₁ x₂ : K₁), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
          (letI := v₁; valuation K₁ x₁ = (h₁ : ValueGroupWithZero K₁) ∧
            valuation K₁ x₂ = (h₂ : ValueGroupWithZero K₁)) ∧
          valuation K (x₁ : K) ≤ (u : ValueGroupWithZero K) ∧
          (u : ValueGroupWithZero K) ≤ valuation K (x₂ : K) }
      one_mem' := ⟨1, 1, H₁.one_mem, H₁.one_mem, 1, 1, one_ne_zero, one_ne_zero,
        ⟨by simp, by simp⟩, by simp, by simp⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨h₁, h₂, hh₁, hh₂, x₁, x₂, hx₁, hx₂, ⟨hv₁, hv₂⟩, hlo₁, hhi₁⟩
          ⟨k₁, k₂, hk₁, hk₂, y₁, y₂, hy₁, hy₂, ⟨hw₁', hw₂'⟩, hlo₂, hhi₂⟩
        exact ⟨h₁ * k₁, h₂ * k₂, H₁.mul_mem hh₁ hk₁, H₁.mul_mem hh₂ hk₂,
          x₁ * y₁, x₂ * y₂, mul_ne_zero hx₁ hy₁, mul_ne_zero hx₂ hy₂,
          ⟨by simp [hv₁, hw₁'], by simp [hv₂, hw₂']⟩,
          by simpa [map_mul] using mul_le_mul' hlo₁ hlo₂,
          by simpa [map_mul] using mul_le_mul' hhi₁ hhi₂⟩
      inv_mem' := by
        rintro u ⟨h₁, h₂, hh₁, hh₂, x₁, x₂, hx₁, hx₂, ⟨hv₁, hv₂⟩, hlo, hhi⟩
        let ux₁ := Units.mk0 (valuation K (x₁ : K))
          ((Valuation.ne_zero_iff _).mpr (by simpa using hx₁))
        let ux₂ := Units.mk0 (valuation K (x₂ : K))
          ((Valuation.ne_zero_iff _).mpr (by simpa using hx₂))
        have h1 := Units.val_le_val.mpr (inv_le_inv_iff.mpr (Units.val_le_val.mp hhi : u ≤ ux₂))
        have h2 := Units.val_le_val.mpr (inv_le_inv_iff.mpr (Units.val_le_val.mp hlo : ux₁ ≤ u))
        exact ⟨h₂⁻¹, h₁⁻¹, H₁.inv_mem hh₂, H₁.inv_mem hh₁,
          x₂⁻¹, x₁⁻¹, inv_ne_zero hx₂, inv_ne_zero hx₁, ⟨by simp [hv₂], by simp [hv₁]⟩,
          by simpa [ux₂, Units.val_inv_eq_inv_val, map_inv₀] using h1,
          by simpa [ux₁, Units.val_inv_eq_inv_val, map_inv₀] using h2⟩ }
  refine ⟨coarseningByConvexSubgroup Ht, @isCoarsening_coarseningByConvexSubgroup K _ v Ht, ?_, ?_⟩
  · intro x y; constructor
    · rintro (hx0 | ⟨hy0, u, ⟨_, h₂, _, hh₂, _, x₂, _, _, ⟨_, hv₂⟩, _, hhi⟩, hle⟩)
      · exact Or.inl (Subtype.ext hx0)
      · refine Or.inr ⟨fun h0 ↦ hy0 (by simp [h0]), h₂, hh₂, ?_⟩
        have hv1 : v₁.vle x (y * x₂) := (ValuativeRel.comap_vle_iff K₁.subtype).mpr
          (((valuation K).vle_iff_le).mpr
            (by simpa [map_mul] using hle.trans (mul_le_mul' le_rfl hhi)))
        let := v₁; simpa [map_mul, hv₂] using ((valuation K₁).vle_iff_le).mp hv1
    · rintro (rfl | ⟨hy, h₁, hh₁, hle⟩); · exact Or.inl rfl
      let := v₁
      obtain ⟨z, hzv⟩ := valuation_surjective (K := K₁) (h₁ : ValueGroupWithZero K₁)
      have hz0 : z ≠ 0 := (Valuation.ne_zero_iff _).mp (hzv.symm ▸ h₁.ne_zero)
      have hv1 : v₁.vle x (y * z) := by
        let := v₁; exact ((valuation K₁).vle_iff_le).mpr (by rw [map_mul, hzv]; exact hle)
      have hvK : v.vle (x : K) ((y * z : K₁) : K) := (comap_vle_iff K₁.subtype).mp hv1
      let u : (ValueGroupWithZero K)ˣ := Units.mk0 (valuation K (z : K))
        ((Valuation.ne_zero_iff _).mpr (by simpa using hz0))
      exact Or.inr ⟨by simpa using hy, u,
        ⟨h₁, h₁, hh₁, hh₁, z, z, hz0, hz0, ⟨hzv, hzv⟩, le_rfl, le_rfl⟩,
        by simpa [u, map_mul] using ((valuation K).vle_iff_le).mp hvK⟩
  · rintro z (h10 | ⟨_, u, ⟨_, h₂, _, hh₂, _, x₂, _, hx₂, ⟨_, hv₂⟩, _, hhi⟩, hle⟩)
    · exact (one_ne_zero h10).elim
    have hy_v₁ : (letI := v₁; valuation K₁ x₂⁻¹ = (h₂⁻¹ : ValueGroupWithZero K₁)) := by
      let := v₁; simp [hv₂]
    refine ⟨x₂⁻¹, ?_, Or.inr ⟨one_ne_zero, h₂⁻¹, H₁.inv_mem hh₂, by
      let := v₁; simp [hy_v₁, Units.val_inv_eq_inv_val]⟩,
      Or.inr ⟨inv_ne_zero hx₂, h₂, hh₂, by
        let := v₁; rw [map_one, hy_v₁, inv_mul_cancel₀ h₂.ne_zero]⟩⟩
    have h1 : (1 : ValueGroupWithZero K) ≤ valuation K z * valuation K (x₂ : K) :=
      (show (1 : ValueGroupWithZero K) ≤ valuation K z * u from by
        simpa using hle).trans (mul_le_mul' le_rfl hhi)
    have h2 := mul_le_mul' h1 (le_refl (valuation K (x₂ : K))⁻¹)
    rw [one_mul, mul_assoc,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (by simpa using hx₂)), mul_one] at h2
    simpa [map_inv₀] using h2

/-- **Kuhlmann, §14.11, Proposition 14.41** (`K`-extremal half): a valued field that is
`K`-extremal with respect to every separable univariate polynomial is henselian. -/
theorem isHenselian_of_forall_separable_isKExtremalPoly {K : Type u} [Field K]
    [v : ValuativeRel K] (h : ∀ f : Polynomial K, f.Separable → IsKExtremalPoly f) :
    IsHenselian K := by
  by_contra hnh
  obtain ⟨K₁, hrel, hfin₁, hnh₁⟩ := p41_relAlgClosure_finite_convex_nonHenselian hnh
  let v₁ : ValuativeRel K₁ := ValuativeRel.comap K₁.subtype
  obtain ⟨H₁, _, w₀, Hb₁, hHb₁, _, hw₁_eq, ⟨hnh_vb, harch⟩, hvw₀⟩ :=
    @p41_exists_archimedean_residue_nonHenselian K₁ _ v₁ hfin₁ hnh₁
  let w₁ : ValuativeRel K₁ := @coarseningByConvexSubgroup K₁ _ w₀ Hb₁
  let Kw₁ := (letI := w₁; 𝓀[K₁])
  let res₁ : (letI := w₁; 𝒪[K₁]) →+* Kw₁ := (letI := w₁; IsLocalRing.residue 𝒪[K₁])
  let vb : ValuativeRel Kw₁ := @residueValuativeRelOfCoarsening K₁ _ w₀ Hb₁ hHb₁
  obtain ⟨gb, cb₀, hgb_monic, hgb_irr, hgb_sep, hcb₀_mem, hcb₀_unit, hgb_noroot⟩ :=
    @p41_exists_irreducible_separable_witness Kw₁ _ vb hnh_vb
  let gbK : Polynomial Kw₁ := gb.map (algebraMap (letI := vb; 𝒪[Kw₁]) Kw₁)
  have hgbK_monic : gbK.Monic := hgb_monic.map _
  have hcb₀_lt : letI := vb; valuation Kw₁ (gb.eval cb₀).1 < 1 :=
    letI := vb; (mem_maximalIdeal_iff_valuation_lt_one (gb.eval cb₀)).mp hcb₀_mem
  have hcb₀_ne : letI := vb; valuation Kw₁ (gb.eval cb₀).1 ≠ 0 :=
    letI := vb; (Valuation.ne_zero_iff _).mpr fun h0 ↦ hgb_noroot cb₀.1
      ((Polynomial.eval_map_apply (f := algebraMap 𝒪[Kw₁] Kw₁) (p := gb) (x := cb₀)).trans h0)
  obtain ⟨cb, hcb⟩ := @p41_newton_seq Kw₁ _ vb gb cb₀ hcb₀_lt hcb₀_unit
  let m : ℕ := gbK.natDegree
  have hm_pos : 0 < m := by
    by_contra hm0; have hm' : gbK.natDegree = 0 := by omega
    have h1 : gbK = 1 := by
      rw [eq_C_of_natDegree_eq_zero hm', show gbK.coeff 0 = 1 from by
        have := hgbK_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hm'] at this, map_one]
    exact hgb_irr.not_isUnit (by change IsUnit gbK; rw [h1]; exact isUnit_one)
  choose lift hlift using fun i : ℕ ↦ (letI := w₁; IsLocalRing.residue_surjective (gbK.coeff i))
  let g₁ : Polynomial (letI := w₁; 𝒪[K₁]) := X ^ m + ∑ i ∈ Finset.range m, monomial i (lift i)
  have hg₁_coeff (i : ℕ) : g₁.coeff i = if i = m then 1 else if i < m then lift i else 0 := by
    dsimp only [g₁]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases him : i = m
    · subst him; have h0 : ∑ j ∈ Finset.range m, (if j = m then lift j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [ne_of_lt (Finset.mem_range.mp hj)]
      rw [h0]; simp
    · simp only [him, ↓reduceIte, zero_add]
      by_cases hlt' : i < m
      · simp only [hlt', ↓reduceIte]; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_range.mpr hlt')).elim
      · simp only [hlt', ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj; simp [show j ≠ i by omega]
  have hg₁_deg : g₁.natDegree = m := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      simp [hg₁_coeff i, show i ≠ m by omega, show ¬ i < m by omega])
    (Polynomial.le_natDegree_of_ne_zero (by simp [hg₁_coeff m]))
  have hg₁_monic : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg₁_deg]; simp [hg₁_coeff m]
  have hg₁_map : g₁.map res₁ = gbK := by
    ext i; rw [Polynomial.coeff_map, hg₁_coeff i]; split_ifs with him hlt'
    · subst him; rw [map_one, ← Polynomial.leadingCoeff, hgbK_monic.leadingCoeff]
    · exact hlift i
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let ι₁ : (letI := w₁; 𝒪[K₁]) →+* K₁ := (letI := w₁; algebraMap 𝒪[K₁] K₁)
  let g₁K₁ : Polynomial K₁ := g₁.map ι₁
  let gK : Polynomial K := g₁K₁.map K₁.subtype
  have hgK_sep : gK.Separable :=
    (@p41_separable_of_residue_separable K₁ _ w₁ g₁ hg₁_monic (hg₁_map.symm ▸ hgb_sep)).map
  have hgK_monic : gK.Monic := (hg₁_monic.map ι₁).map K₁.subtype
  have hgK_deg : gK.natDegree = m := by
    rw [(hg₁_monic.map ι₁).natDegree_map, hg₁_monic.natDegree_map, hg₁_deg]
  obtain ⟨d, hd_min⟩ := h gK hgK_sep
  obtain ⟨wt, hvwt, hwt_vle_iff', hwt_one_le⟩ := p41_extend_coarsening K₁ H₁
  have hwt_vle_iff (x y : K₁) : wt.vle (x : K) (y : K) ↔ w₁.vle x y := by
    rw [show w₁ = @coarseningByConvexSubgroup K₁ _ v₁ H₁ from hw₁_eq]; exact hwt_vle_iff' x y
  have hmem_O_iff (x : K₁) : (x : K) ∈ (letI := wt; 𝒪[K]) ↔ x ∈ (letI := w₁; 𝒪[K₁]) := by
    let := wt
    rw [mem_integer_iff_valuation_le_one, ← map_one (valuation K), ← (valuation K).vle_iff_le]
    change wt.vle (x : K) ((1 : K₁) : K) ↔ _; rw [hwt_vle_iff x 1]
    let := w₁
    rw [mem_integer_iff_valuation_le_one, ← map_one (valuation K₁), ← (valuation K₁).vle_iff_le]
  let ιO : (letI := w₁; 𝒪[K₁]) →+* (letI := wt; 𝒪[K]) :=
    { toFun := fun x ↦ ⟨(x.1 : K), (hmem_O_iff x.1).mpr x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmem_M_iff (x : (letI := w₁; 𝒪[K₁])) :
      (letI := wt; ιO x ∈ IsLocalRing.maximalIdeal 𝒪[K]) ↔
        (letI := w₁; x ∈ IsLocalRing.maximalIdeal 𝒪[K₁]) := by
    let := wt
    rw [mem_maximalIdeal_iff_valuation_lt_one, ← not_le, ← map_one (valuation K),
      ← (valuation K).vle_iff_le]
    change ¬ wt.vle ((1 : K₁) : K) (x.1 : K) ↔ _; rw [hwt_vle_iff 1 x.1]
    let := w₁
    rw [mem_maximalIdeal_iff_valuation_lt_one, ← not_le, ← map_one (valuation K₁),
      ← (valuation K₁).vle_iff_le]
  let Kwt := (letI := wt; 𝓀[K])
  let rest : (letI := wt; 𝒪[K]) →+* Kwt := (letI := wt; IsLocalRing.residue 𝒪[K])
  let ψ : Kw₁ →+* Kwt := Ideal.Quotient.lift (letI := w₁; IsLocalRing.maximalIdeal 𝒪[K₁])
    (rest.comp ιO) fun x hx ↦
      (letI := wt; (IsLocalRing.residue_eq_zero_iff (ιO x)).mpr ((hmem_M_iff x).mpr hx))
  have hψ_res (x : (letI := w₁; 𝒪[K₁])) : ψ (res₁ x) = rest (ιO x) := Ideal.Quotient.lift_mk _ _ _
  let gt : Polynomial (letI := wt; 𝒪[K]) := g₁.map ιO
  let ιK : (letI := wt; 𝒪[K]) →+* K := (letI := wt; algebraMap 𝒪[K] K)
  have hgt_K : gt.map ιK = gK := by
    dsimp only [gt, gK, g₁K₁]; rw [Polynomial.map_map,
      show ιK.comp ιO = K₁.subtype.comp ι₁ from by ext; rfl, ← Polynomial.map_map]
  have hgt_eval (x : (letI := wt; 𝒪[K])) : (gt.eval x).1 = gK.eval x.1 := by
    rw [← hgt_K]; exact (Polynomial.eval_map_apply (f := ιK) (p := gt) (x := x)).symm
  have hg₁_eval_K (x : (letI := w₁; 𝒪[K₁])) : ((g₁.eval x).1 : K) = gK.eval (x.1 : K) := by
    change (ιO (g₁.eval x)).1 = gK.eval (ιO x).1; rw [← Polynomial.eval_map_apply]; exact hgt_eval _
  have hwt_d_lt : letI := wt; valuation K (gK.eval d) < 1 := by
    by_contra hge; push Not at hge
    have hwt1 : wt.vle 1 (gK.eval d) := by
      let := wt; exact ((valuation K).vle_iff_le).mpr (by simpa using hge)
    obtain ⟨y, hy_le, hy_w₁_le', hy_w₁_ge'⟩ := hwt_one_le (gK.eval d) hwt1
    have hy_w₁_le : w₁.vle y 1 := by rw [show w₁ = _ from hw₁_eq]; exact hy_w₁_le'
    have hy_w₁_ge : w₁.vle 1 y := by rw [show w₁ = _ from hw₁_eq]; exact hy_w₁_ge'
    let yO : (letI := w₁; 𝒪[K₁]) := ⟨y, by
      let := w₁; exact mem_integer_iff_valuation_le_one.mpr
        (by simpa using ((valuation K₁).vle_iff_le).mp hy_w₁_le)⟩
    have hy_res0 : res₁ yO ≠ 0 := fun h0 ↦ by
      let := w₁; exact not_le_of_gt ((mem_maximalIdeal_iff_valuation_lt_one yO).mp
        ((IsLocalRing.residue_eq_zero_iff yO).mp h0))
        (by simpa using ((valuation K₁).vle_iff_le).mp hy_w₁_ge)
    obtain ⟨n, hn⟩ := harch _ _ hcb₀_ne hcb₀_lt
      (by let := vb; exact (Valuation.ne_zero_iff (valuation Kw₁)).mpr hy_res0)
    obtain ⟨cn, hcn⟩ := (letI := w₁; IsLocalRing.residue_surjective (cb n).1)
    have hres_eval : res₁ (g₁.eval cn) = (gb.eval (cb n)).1 := by
      rw [← Polynomial.eval_map_apply, hg₁_map, hcn]
      exact eval_map_apply (f := algebraMap (letI := vb; 𝒪[Kw₁]) Kw₁) (p := gb) (x := cb n)
    have hres_ne : res₁ (g₁.eval cn) ≠ 0 := fun h0 ↦ hgb_noroot (cb n).1 (by
      change gbK.eval (cb n).1 = 0
      rw [← hcn, ← hg₁_map, Polynomial.eval_map_apply]; exact h0)
    have hvb_lt : letI := vb; valuation Kw₁ (res₁ (g₁.eval cn)) < valuation Kw₁ (res₁ yO) := by
      let := vb; rw [hres_eval]
      exact (hcb n).trans_lt ((pow_le_pow_of_le_one zero_le hcb₀_lt.le
        (Nat.lt_two_pow_self (n := n)).le).trans_lt hn)
    have hnw₀ : ¬ w₀.vle y (g₁.eval cn).1 := fun hw ↦ by
      have hvb_le := (@residueValuativeRelOfCoarsening_vle_iff K₁ _ w₀ Hb₁ hHb₁
        yO (g₁.eval cn) hres_ne).mpr hw
      let := vb; exact not_le_of_gt hvb_lt (((valuation Kw₁).vle_iff_le).mp hvb_le)
    let := v
    have hnv : ¬ v.vle (y : K) ((g₁.eval cn).1 : K) := fun hv ↦
      hnw₀ (hvw₀ _ _ (by convert (comap_vle_iff K₁.subtype).mpr hv))
    have hv_lt : valuation K (gK.eval (cn.1 : K)) < valuation K (y : K) := by
      rw [← hg₁_eval_K cn]; exact lt_of_not_ge fun hle ↦ hnv (((valuation K).vle_iff_le).mpr hle)
    exact not_lt_of_ge (hd_min (cn.1 : K)) (hv_lt.trans_le hy_le)
  have hd_O : d ∈ (letI := wt; 𝒪[K]) := by
    let := wt
    refine mem_integer_iff_valuation_le_one.mpr (le_of_not_gt fun hd_gt ↦ ?_)
    have hpow_lt : ∀ {a b : ℕ}, a < b → valuation K d ^ a < valuation K d ^ b := by
      intro a b hab; induction b with
      | zero => omega
      | succ b ih =>
        have hstep : valuation K d ^ b < valuation K d ^ (b + 1) := by
          rw [pow_succ]; simpa using mul_lt_mul_of_pos_left hd_gt
            (pow_pos (zero_lt_one.trans hd_gt) b)
        exact (Nat.lt_succ_iff_lt_or_eq.mp hab).elim (fun h ↦ (ih h).trans hstep)
          (fun h ↦ h.symm ▸ hstep)
    have hdm_gt1 : 1 < valuation K d ^ m := by simpa using hpow_lt hm_pos
    have hsum_lt : ∀ s : Finset ℕ,
        (∀ i ∈ s, valuation K (gK.coeff i * d ^ i) < valuation K d ^ m) →
        valuation K (∑ i ∈ s, gK.coeff i * d ^ i) < valuation K d ^ m := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using zero_lt_one.trans hdm_gt1
      | insert a s has ih =>
        intro hs; rw [Finset.sum_insert has]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt (hs a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)))
    have hsum_m := hsum_lt (Finset.range m) fun i hi ↦ by
      have hci : valuation K (gK.coeff i) ≤ 1 := by
        rw [← hgt_K, Polynomial.coeff_map]; exact mem_integer_iff_valuation_le_one.mp (gt.coeff i).2
      rw [map_mul, map_pow]
      exact ((mul_le_mul' hci le_rfl).trans_eq (one_mul _)).trans_lt
        (hpow_lt (Finset.mem_range.mp hi))
    have heq : d ^ m = gK.eval d + -(∑ i ∈ Finset.range m, gK.coeff i * d ^ i) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hgK_monic.coeff_natDegree,
        hgK_deg, one_mul]; ring
    have h1 : valuation K (d ^ m) < valuation K d ^ m := by
      rw [heq]; exact (Valuation.map_add _ _ _).trans_lt
        (max_lt (hwt_d_lt.trans hdm_gt1) (by rw [Valuation.map_neg]; exact hsum_m))
    exact lt_irrefl _ (map_pow (valuation K) d m ▸ h1)
  let d_O : (letI := wt; 𝒪[K]) := ⟨d, hd_O⟩
  have hgt_res : gt.map rest = gbK.map ψ := by
    dsimp only [gt]
    rw [Polynomial.map_map, show rest.comp ιO = ψ.comp res₁ from by ext x; exact (hψ_res x).symm,
      ← Polynomial.map_map, hg₁_map]
  have hd_res_root : (gbK.map ψ).eval (rest d_O) = 0 := by
    rw [← hgt_res, Polynomial.eval_map_apply]; let := wt
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_iff_valuation_lt_one _).mpr (by rwa [hgt_eval d_O]))
  have hd'_unit : IsUnit (gt.derivative.eval d_O) := by
    let := wt; refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp fun h0 ↦ ?_
    have hd'_res : (gbK.map ψ).derivative.eval (rest d_O) = 0 := by
      rw [← hgt_res, Polynomial.derivative_map, Polynomial.eval_map_apply]; exact h0
    obtain ⟨u, w, huw⟩ := (show gbK.Separable from hgb_sep).map (f := ψ)
    have h1 := congrArg (Polynomial.eval (rest d_O)) huw
    rw [eval_add, eval_mul, eval_mul, eval_one, hd_res_root, hd'_res, mul_zero, mul_zero,
      add_zero] at h1; exact zero_ne_one h1
  by_cases hgKd0 : gK.eval d = 0
  · have hd_K₁ : d ∈ K₁ := hrel d ⟨g₁K₁, (hg₁_monic.map ι₁).ne_zero, by
      rw [aeval_def, eval₂_eq_eval_map]; exact hgKd0⟩
    let d₁ : K₁ := ⟨d, hd_K₁⟩
    let d₁_O : (letI := w₁; 𝒪[K₁]) := ⟨d₁, (hmem_O_iff d₁).mp hd_O⟩
    have hg₁_d₁ : g₁.eval d₁_O = 0 := Subtype.ext (Subtype.ext ((hg₁_eval_K d₁_O).trans hgKd0))
    exact hgb_noroot (res₁ d₁_O) (by
      change gbK.eval (res₁ d₁_O) = 0; rw [← hg₁_map, Polynomial.eval_map_apply, hg₁_d₁, map_zero])
  · obtain ⟨d', hd'_le, _, _⟩ := @p41_newton_step K _ wt gt d_O (by rwa [hgt_eval d_O]) hd'_unit
    have hwt_lt : letI := wt; valuation K (gK.eval d'.1) < valuation K (gK.eval d) := by
      let := wt; rw [hgt_eval d', hgt_eval d_O] at hd'_le
      exact hd'_le.trans_lt (by
        rw [sq]; simpa using mul_lt_mul_of_pos_left hwt_d_lt
          (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hgKd0)))
    exact not_lt_of_ge (hd_min d'.1) (valuation_lt_of_coarsening_lt hvwt hwt_lt)

/-- **Kuhlmann, §14.11, Proposition 14.40 + Proposition 14.41** (`K`-extremal sufficiency without
assuming henselianity). -/
theorem isAlgebraicallyMaximal_of_forall_isKExtremalPoly {K : Type u} [Field K] [ValuativeRel K]
    (h : ∀ f : Polynomial K, IsKExtremalPoly f) :
    ∃ _ : IsHenselian K, IsAlgebraicallyMaximal K := by
  have : IsHenselian K := isHenselian_of_forall_separable_isKExtremalPoly fun f _ ↦ h f
  exact ⟨inferInstance, isAlgebraicallyMaximal_iff_forall_isKExtremalPoly.mpr h⟩

/-- **Kuhlmann, §14.12 + Proposition 14.41** (`K`-extremal sufficiency without assuming
henselianity). -/
theorem isSeparableAlgebraicallyMaximal_of_forall_separable_isKExtremalPoly {K : Type u} [Field K]
    [ValuativeRel K] (h : ∀ f : Polynomial K, f.Separable → IsKExtremalPoly f) :
    ∃ _ : IsHenselian K, IsSeparableAlgebraicallyMaximal K := by
  have : IsHenselian K := isHenselian_of_forall_separable_isKExtremalPoly h
  exact ⟨inferInstance, isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly.mpr h⟩

end ValuativeRel
