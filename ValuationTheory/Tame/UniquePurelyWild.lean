/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.RamificationFieldComplements

/-!
# Uniqueness of maximal purely wild extensions (Kuhlmann, §13.8, Theorem 13.32)

Formalizes the uniqueness part of Kuhlmann, §13.8, Theorem 13.32: for a henselian valued field
`(K, v)` whose residue field `𝓀[K]` has prime characteristic `p` and admits no finite separable
extension of degree divisible by `p`, any two maximal separable (resp. maximal algebraic) purely
wild extensions of `K` are conjugate by a `K`-automorphism of `K̃` (automatically
valuation-preserving since `K` is henselian).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Theorem 13.32 (p. 339).
-/

@[expose] public section

open scoped ValuativeRel Pointwise

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K
local notation "Kˢᵉᵖ" => separableClosure K (AlgebraicClosure K)

section Theorem1332

variable [ValuativeRel K] [IsHenselian K]

private theorem fixingSubgroup_isComplement_of_maximal_isPurelyWild_le_separableClosure
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E)
    {Ws : IntermediateField K K̃}
    (hWs : Maximal (fun M : IntermediateField K K̃ ↦ M ≤ Kˢᵉᵖ ∧ IsPurelyWild K M) Ws) :
    Subgroup.IsComplement' (ramFieldInSep (K := K)).fixingSubgroup
      (subInSep Ws).fixingSubgroup := by
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  let H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(subInSep Ws).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have hNnorm : N.toSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
  have hNp : IsProPGroup p N := isProPGroup_fixingSubgroup_ramFieldInSep
  have hQp' : IsProPPrimeGroup p ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    isProPPrimeGroup_gal_quotient_ramFieldInSep
      (isProPPrimeGroup_gal_absoluteRamificationField hres)
  have hNH_mul : ∀ g : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ, ∃ n ∈ N.toSubgroup, ∃ h ∈ H.toSubgroup, n * h = g := by
    let NH : Subgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := N.toSubgroup ⊔ H.toSubgroup
    have hNH_closed : IsClosed (NH : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) := by
      have hset : (NH : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) =
          (fun p : N × H ↦ (p.1 : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) * p.2) '' Set.univ := by
        ext g; simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists, Subtype.exists]
        constructor
        · intro hg
          rcases (@Subgroup.mem_sup_of_normal_left _ _ N.toSubgroup H.toSubgroup hNnorm g).mp hg
            with ⟨n, hn, h, hh, rfl⟩
          exact ⟨n, hn, h, hh, rfl⟩
        · rintro ⟨n, hn, h, hh, rfl⟩
          exact (@Subgroup.mem_sup_of_normal_left _ _ N.toSubgroup H.toSubgroup hNnorm _).mpr
            ⟨n, hn, h, hh, rfl⟩
      rw [hset]
      exact (isCompact_univ.image ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))).isClosed
    have hNH_top : NH = ⊤ := by
      have hfix : IntermediateField.fixedField NH = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        have hxW : x.1 ∈ Ws := by
          have : x ∈ IntermediateField.fixedField H.toSubgroup :=
            fun h ↦ hx ⟨h.1, Subgroup.mem_sup_right h.2⟩
          rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
        have hxR : x.1 ∈ absoluteRamificationField K := by
          have : x ∈ IntermediateField.fixedField N.toSubgroup :=
            fun n ↦ hx ⟨n.1, Subgroup.mem_sup_left n.2⟩
          rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
        have hbot := isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hWs.prop.2
        have hxbot : x.1 ∈ (⊥ : IntermediateField K K̃) := by rw [← hbot]; exact ⟨hxW, hxR⟩
        obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hxbot
        exact IntermediateField.mem_bot.mpr ⟨k, Subtype.ext hk⟩
      let NHc : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := ⟨NH, hNH_closed⟩
      change NHc.toSubgroup = ⊤
      rw [← InfiniteGalois.fixingSubgroup_fixedField NHc, hfix]
      ext σ; simp
    intro g
    have hg : g ∈ NH := by rw [hNH_top]; trivial
    exact @Subgroup.mem_sup_of_normal_left _ _ N.toSubgroup H.toSubgroup hNnorm g |>.mp hg
  let N₁ : ClosedSubgroup H :=
    ⟨N.toSubgroup.subgroupOf H.toSubgroup, N.isClosed'.preimage continuous_subtype_val⟩
  have : N₁.toSubgroup.Normal := hNnorm.subgroupOf H.toSubgroup
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have hN₁p : IsProPGroup p N₁ := by
    let e : N₁ ≃ₜ* (N ⊓ H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact (isProPGroup_of_closedSubgroup_le (M := N ⊓ H) inf_le_left hNp).of_continuousMulEquiv
      e.symm
  have hH_Qp' : IsProPPrimeGroup p (H ⧸ N₁.toSubgroup) :=
    isProPPrimeGroup_quotient_of_mul_eq_top hNH_mul hQp'
  obtain ⟨⟨H₁, hH₁⟩, _⟩ := exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient
    (p := p) hN₁p hH_Qp'
  let H' : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨H₁.toSubgroup.map H.toSubgroup.subtype,
      (H₁.isClosed'.isCompact.image continuous_subtype_val).isClosed⟩
  have hH'_le_H : H' ≤ H := fun _ ⟨h, _, hx⟩ ↦ hx ▸ h.2
  have hH'_comp : Subgroup.IsComplement' N.toSubgroup H'.toSubgroup := by
    rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
    refine ⟨?_, fun g ↦ ?_⟩
    · rintro ⟨⟨n₁, hn₁⟩, ⟨_, h₁, hh₁, rfl⟩⟩ ⟨⟨n₂, hn₂⟩, ⟨_, h₂, hh₂, rfl⟩⟩ heq
      dsimp only at heq
      change n₁ * h₁.1 = n₂ * h₂.1 at heq
      have hdiff : h₂ * h₁⁻¹ ∈ N₁.toSubgroup ⊓ H₁.toSubgroup := by
        refine ⟨?_, H₁.toSubgroup.mul_mem hh₂ (H₁.toSubgroup.inv_mem hh₁)⟩
        change (h₂ * h₁⁻¹ : H).1 ∈ N.toSubgroup
        have : (h₂ : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) * h₁.1⁻¹ = n₂⁻¹ * n₁ := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← heq, mul_inv_cancel_right]
        rw [show (h₂ * h₁⁻¹ : H).1 = h₂.1 * h₁.1⁻¹ from rfl, this]
        exact N.toSubgroup.mul_mem (N.toSubgroup.inv_mem hn₂) hn₁
      have h1 : (⟨⟨h₂ * h₁⁻¹, hdiff.1⟩, ⟨1, H₁.one_mem⟩⟩ : N₁.toSubgroup × H₁.toSubgroup) =
          ⟨⟨1, N₁.one_mem⟩, ⟨h₂ * h₁⁻¹, hdiff.2⟩⟩ := hH₁.1 (by simp)
      have hh_eq : h₂ = h₁ := mul_inv_eq_one.mp
        (congrArg (fun p : N₁.toSubgroup × H₁.toSubgroup ↦ (p.1 : H)) h1)
      subst hh_eq
      exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl
    · obtain ⟨n, hn, h, hh, rfl⟩ := hNH_mul g
      obtain ⟨⟨⟨n₁, hn₁⟩, ⟨h₁, hh₁⟩⟩, hmul⟩ := hH₁.2 ⟨h, hh⟩
      dsimp only at hmul
      exact ⟨(⟨n * n₁.1, N.toSubgroup.mul_mem hn hn₁⟩, ⟨h₁.1, ⟨h₁, hh₁, rfl⟩⟩), by
        change n * n₁.1 * h₁.1 = n * h
        rw [mul_assoc]; exact congrArg (n * ·) (congrArg Subtype.val hmul)⟩
  let Ws' : IntermediateField K K̃ :=
    (IntermediateField.fixedField H'.toSubgroup).map (separableClosure K K̃).val
  have hWs_le : Ws ≤ Ws' := fun x hx ↦
    ⟨⟨x, hWs.prop.1 hx⟩, fun g ↦ hH'_le_H g.2 ⟨⟨x, hWs.prop.1 hx⟩, hx⟩, rfl⟩
  have hWs'_pw : IsPurelyWild K Ws' :=
    isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr
      (fixedField_inf_ramFieldInSep_eq_bot hH'_comp)
  have hWs_eq : Ws' = Ws := le_antisymm
    (hWs.le_of_ge ⟨by rintro _ ⟨x, _, rfl⟩; exact x.2, hWs'_pw⟩ hWs_le) hWs_le
  have hH_eq : H' = H := by
    apply ClosedSubgroup.toSubgroup_injective
    rw [← InfiniteGalois.fixingSubgroup_fixedField H', ← InfiniteGalois.fixingSubgroup_fixedField H]
    congr 1; ext x
    have : x ∈ IntermediateField.fixedField H'.toSubgroup ↔ x.1 ∈ Ws' :=
      ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy⟩
    rw [this, hWs_eq, InfiniteGalois.fixedField_fixingSubgroup]; rfl
  change Subgroup.IsComplement' N.toSubgroup H.toSubgroup
  rwa [← hH_eq]

/-- **Kuhlmann, §13.8, Theorem 13.32 (Uniqueness of maximal separable purely wild extensions)**:
If `𝓀[K]` has prime characteristic `p` and admits no finite separable extension of degree
divisible by `p`, then any two maximal separable purely wild extensions `W₁, W₂` of `K` are
conjugate by a `K`-automorphism of `K̃` (automatically valuation-preserving since `K` is
henselian). -/
theorem exists_algEquiv_of_maximal_isPurelyWild_le_separableClosure
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E)
    {W₁ W₂ : IntermediateField K K̃}
    (hW₁ : Maximal (fun M : IntermediateField K K̃ ↦ M ≤ Kˢᵉᵖ ∧ IsPurelyWild K M) W₁)
    (hW₂ : Maximal (fun M : IntermediateField K K̃ ↦ M ≤ Kˢᵉᵖ ∧ IsPurelyWild K M) W₂) :
    ∃ σ : K̃ ≃ₐ[K] K̃, W₁.map σ.toAlgHom = W₂ ∧
      (letI := absoluteValuativeRel K;
        σ • (valuation K̃).valuationSubring = (valuation K̃).valuationSubring) := by
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have : N.toSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
  have hNp : IsProPGroup p N := isProPGroup_fixingSubgroup_ramFieldInSep
  have hQp' : IsProPPrimeGroup p ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    isProPPrimeGroup_gal_quotient_ramFieldInSep
      (isProPPrimeGroup_gal_absoluteRamificationField hres)
  let H₁ : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(subInSep W₁).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  let H₂ : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(subInSep W₂).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  obtain ⟨_, hconj⟩ := exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient
    (p := p) hNp hQp'
  obtain ⟨τ, _, hτ⟩ := hconj H₁ H₂
    (fixingSubgroup_isComplement_of_maximal_isPurelyWild_le_separableClosure hres hW₁)
    (fixingSubgroup_isComplement_of_maximal_isPurelyWild_le_separableClosure hres hW₂)
  let σ : K̃ ≃ₐ[K] K̃ := τ.liftNormal K̃
  have hσ_sep : ∀ x : Kˢᵉᵖ, σ x.1 = (τ x).1 := fun x ↦
    AlgEquiv.liftNormal_commutes τ K̃ x
  refine ⟨σ, ?_, smul_valuationSubring_eq_of_isHenselian K σ⟩
  ext y; rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨x, hxW₁, rfl⟩
    have hxsep : x ∈ Kˢᵉᵖ := hW₁.prop.1 hxW₁
    change σ x ∈ W₂
    rw [hσ_sep ⟨x, hxsep⟩]
    change τ ⟨x, hxsep⟩ ∈ subInSep W₂
    rw [← InfiniteGalois.fixedField_fixingSubgroup (subInSep W₂)]
    intro ⟨g, hg⟩
    have h1 := congrArg τ (((hτ g).mp hg) ⟨⟨x, hxsep⟩, hxW₁⟩)
    simpa [AlgEquiv.mul_apply] using h1
  · intro hyW₂
    have hysep : y ∈ Kˢᵉᵖ := hW₂.prop.1 hyW₂
    refine ⟨(τ.symm ⟨y, hysep⟩).1, ?_, by change σ _ = y; rw [hσ_sep, τ.apply_symm_apply]⟩
    change τ.symm ⟨y, hysep⟩ ∈ subInSep W₁
    rw [← InfiniteGalois.fixedField_fixingSubgroup (subInSep W₁)]
    intro ⟨h, hh⟩
    have hh1 : h ∈ H₁ := hh
    have hg2 : τ * h * τ⁻¹ ∈ H₂.toSubgroup :=
      (hτ (τ * h * τ⁻¹)).mpr (by simpa [mul_assoc] using hh1)
    have h1 := congrArg τ.symm (hg2 ⟨⟨y, hysep⟩, hyW₂⟩)
    simpa [AlgEquiv.mul_apply] using h1

/-- **Kuhlmann, §13.8, Theorem 13.32 (Uniqueness of maximal purely wild extensions)**:
If `𝓀[K]` has prime characteristic `p` and admits no finite separable extension of degree
divisible by `p`, then any two maximal algebraic purely wild extensions `W₁, W₂` of `K` are
conjugate by a valuation-preserving `K`-automorphism of `K̃`. -/
theorem exists_algEquiv_of_maximal_isPurelyWild
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E)
    {W₁ W₂ : IntermediateField K K̃}
    (hW₁ : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W₁)
    (hW₂ : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W₂) :
    ∃ σ : K̃ ≃ₐ[K] K̃, W₁.map σ.toAlgHom = W₂ ∧
      (letI := absoluteValuativeRel K;
        σ • (valuation K̃).valuationSubring = (valuation K̃).valuationSubring) := by
  obtain ⟨σ, hσ_map, hσ_val⟩ :=
    exists_algEquiv_of_maximal_isPurelyWild_le_separableClosure hres
      (maximal_isPurelyWild_inf_separableClosure hW₁)
      (maximal_isPurelyWild_inf_separableClosure hW₂)
  refine ⟨σ, ?_, hσ_val⟩
  rw [← perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild hW₁,
    ← perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild hW₂]
  ext y; rw [IntermediateField.mem_map, mem_perfectHull_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hxn⟩ := mem_perfectHull_iff.mp hx
    refine ⟨n, ?_⟩
    rw [← map_pow, ← hσ_map, IntermediateField.mem_map]
    exact ⟨x ^ ringExpChar K ^ n, hxn, rfl⟩
  · rintro ⟨n, hyn⟩
    refine ⟨σ.symm y, mem_perfectHull_iff.mpr ⟨n, ?_⟩, σ.apply_symm_apply y⟩
    rw [← hσ_map, IntermediateField.mem_map] at hyn
    obtain ⟨z, hz, hzy⟩ := hyn
    have heq : (σ.symm y) ^ ringExpChar K ^ n = z := by
      apply σ.injective; rw [map_pow, σ.apply_symm_apply]; exact hzy.symm
    rwa [heq]

end Theorem1332

end ValuativeRel
