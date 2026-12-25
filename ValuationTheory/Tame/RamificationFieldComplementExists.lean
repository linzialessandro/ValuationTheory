/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteProjectiveComplement
public import ValuationTheory.Tame.RamificationSylowProjective
public import ValuationTheory.Tame.FieldComplements
public import ValuationTheory.Tame.PerfectHullMaximal

/-!
# Field complements of the absolute ramification field (Kuhlmann, §13.8, Theorem 13.31)

Combines Kuhlmann Theorem 13.28 and Lemma 13.29 to prove the existence of closed complements of
`G^r` in `Gal(K^sep / K)` (assertion (G)), field complements of `K^r` in `K^sep` and `K̃`
(assertion (F)), and the characterization of maximal (separable) purely wild extensions of a
henselian valued field of residue characteristic `p > 0` (Theorem 13.31).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Theorem 13.31 (pp. 338–339).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K
local notation "Kˢᵉᵖ" => separableClosure K (AlgebraicClosure K)

section AssertionG

/-- **Kuhlmann, §13.8, assertion (G), Part 1**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, the ramification group
`G^r = (ramFieldInSep K).fixingSubgroup` admits a closed complement in `Gal(K^sep / K)`. -/
theorem exists_closedComplement_fixingSubgroup_ramFieldInSep
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] :
    ∃ H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ),
      Subgroup.IsComplement' (ramFieldInSep (K := K)).fixingSubgroup H.toSubgroup := by
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have : N.toSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
  exact exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP N
    isProPGroup_fixingSubgroup_ramFieldInSep
    isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep

/-- **Kuhlmann, §13.8, assertion (G), Part 2**:
If `G'` is a closed subgroup of `Gal(K^sep / K)` satisfying `G' · G^r = Gal(K^sep / K)`, then
`G'` contains a closed complement `H` of `G^r = (ramFieldInSep K).fixingSubgroup` in
`Gal(K^sep / K)`. -/
theorem exists_closedComplement_le_of_mul_eq_top
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (G' : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ))
    (hmul : ∀ g : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ, ∃ g' ∈ G'.toSubgroup,
      ∃ n ∈ (ramFieldInSep (K := K)).fixingSubgroup, g' * n = g) :
    ∃ H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ), H ≤ G' ∧
      Subgroup.IsComplement' (ramFieldInSep (K := K)).fixingSubgroup H.toSubgroup := by
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have hN_norm : N.toSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
  have : T2Space ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) := t2Space_quotient_closed N
  have : TotallyDisconnectedSpace ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closed N
  have : IsTopologicalGroup G' := inferInstanceAs (IsTopologicalGroup G'.toSubgroup)
  have : CompactSpace G' := isCompact_iff_compactSpace.mp G'.isClosed'.isCompact
  let N' : ClosedSubgroup G' :=
    ⟨N.toSubgroup.subgroupOf G'.toSubgroup, N.isClosed'.preimage continuous_subtype_val⟩
  have : N'.toSubgroup.Normal := hN_norm.subgroupOf G'.toSubgroup
  have : T2Space (G' ⧸ N'.toSubgroup) := t2Space_quotient_closed N'
  have : TotallyDisconnectedSpace (G' ⧸ N'.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closed N'
  let GN : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨G'.toSubgroup ⊓ N.toSubgroup, G'.isClosed'.inter N.isClosed'⟩
  have hGN_proP : IsProPGroup p GN :=
    isProPGroup_of_closedSubgroup_le (M := GN) (N := N) inf_le_right
      isProPGroup_fixingSubgroup_ramFieldInSep
  let eGN : GN ≃ₜ* N' :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  have hN'_proP : IsProPGroup p N' := hGN_proP.of_continuousMulEquiv eGN
  let φ : (G' ⧸ N'.toSubgroup) →* ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    QuotientGroup.lift N'.toSubgroup
      ((QuotientGroup.mk' N.toSubgroup).comp G'.toSubgroup.subtype)
      fun x hx ↦ (QuotientGroup.eq_one_iff x.1).mpr hx
  have hφ_cont : Continuous φ :=
    continuous_coinduced_dom.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun q ↦ ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      exact (QuotientGroup.eq_one_iff x.1).mp hq
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g', hg', n, hn, rfl⟩ := hmul g
      refine ⟨QuotientGroup.mk ⟨g', hg'⟩, ?_⟩
      change QuotientGroup.mk g' = QuotientGroup.mk (g' * n)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hn
  let eQ : (G' ⧸ N'.toSubgroup) ≃ₜ* ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    continuousMulEquiv_of_bijective φ hφ_cont hφ_bij
  have hfree : ∀ P : ClosedSubgroup (G' ⧸ N'.toSubgroup),
      IsProfiniteSylow p P → IsProjectiveProP p P := fun P hP ↦ by
    let Q : ClosedSubgroup ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
      ⟨P.toSubgroup.map eQ.toMonoidHom, (P.isClosed'.isCompact.image eQ.continuous).isClosed⟩
    have hQ_proj : IsProjectiveProP p Q :=
      isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep Q
        (hP.of_continuousMulEquiv eQ)
    have hmem : ∀ y : Q, eQ.symm y.1 ∈ P := fun y ↦ by
      rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; change eQ.symm (eQ x) ∈ P; rwa [eQ.symm_apply_apply]
    let ePQ : P ≃ₜ* Q :=
      { toFun := fun x ↦ ⟨eQ x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eQ.symm y.1, hmem y⟩
        left_inv := fun x ↦ Subtype.ext (eQ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eQ.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eQ x.1 y.1)
        continuous_toFun :=
          (eQ.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
        continuous_invFun := (eQ.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
    exact hQ_proj.of_continuousMulEquiv ePQ.symm
  obtain ⟨H', hH'⟩ :=
    exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP N' hN'_proP hfree
  let H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨H'.toSubgroup.map G'.toSubgroup.subtype,
      (H'.isClosed'.isCompact.image continuous_subtype_val).isClosed⟩
  refine ⟨H, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, isComplement'_of_inf_mul ?_ ?_⟩
  · rw [eq_bot_iff]
    rintro g ⟨hgN, x, hxH', rfl⟩
    have hx1 : x = 1 := eq_one_of_isComplement' hH' hgN hxH'
    exact congrArg Subtype.val hx1
  · intro g
    obtain ⟨g', hg', n₁, hn₁, hgn⟩ := hmul g
    obtain ⟨⟨⟨n', hn'⟩, ⟨h', hh'⟩⟩, hnh⟩ := hH'.2 ⟨g', hg'⟩
    dsimp only at hnh
    have hnh_val : n'.1 * h'.1 = g' := congrArg Subtype.val hnh
    refine ⟨n'.1 * (h'.1 * n₁ * h'.1⁻¹),
      N.toSubgroup.mul_mem hn' (hN_norm.conj_mem n₁ hn₁ h'.1),
      h'.1, ⟨h', hh', rfl⟩, ?_⟩
    rw [mul_assoc, inv_mul_cancel_right, ← mul_assoc, hnh_val, hgn]

end AssertionG

section AssertionFAndTheorem1331

/-- **Kuhlmann, §13.8, assertion (F), Part 2**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, every separable algebraic
purely wild extension `L ≤ K^sep` is contained in a field complement `Ws` of `K^r` in `K^sep`
(which is linearly disjoint from `K^r` over `K`). -/
theorem exists_fieldComplement_separableClosure_ge_of_isPurelyWild
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    {L : IntermediateField K K̃} (hLsep : L ≤ Kˢᵉᵖ) (hL : IsPurelyWild K L) :
    ∃ Ws : IntermediateField K K̃,
      L ≤ Ws ∧ Ws ≤ Kˢᵉᵖ ∧
        Ws ⊓ absoluteRamificationField K = ⊥ ∧
        Ws ⊔ absoluteRamificationField K = Kˢᵉᵖ ∧
        Ws.LinearDisjoint (absoluteRamificationField K) := by
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  let L_sep : IntermediateField K Kˢᵉᵖ := subInSep L
  let G' : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨L_sep.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed L_sep⟩
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have hN_norm : N.toSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
  have hmul : ∀ g : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ, ∃ g' ∈ G'.toSubgroup,
      ∃ n ∈ N.toSubgroup, g' * n = g := by
    let Msub : Subgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := G'.toSubgroup ⊔ N.toSubgroup
    have hM_cl : IsClosed (Msub : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) := by
      have himg : (fun p : (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) × (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ↦ p.1 * p.2) ''
          ((G'.toSubgroup : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) ×ˢ (N.toSubgroup : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ))) =
          (Msub : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) := by
        ext g
        simp only [Set.mem_image, Set.mem_prod, SetLike.mem_coe, Prod.exists]
        exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ hab ▸ Msub.mul_mem (Subgroup.mem_sup_left ha)
            (Subgroup.mem_sup_right hb),
          fun hg ↦ let ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hg
            ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
      rw [← himg]
      exact ((G'.isClosed'.isCompact.prod N.isClosed'.isCompact).image continuous_mul).isClosed
    let M : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := ⟨Msub, hM_cl⟩
    have hfix_bot : IntermediateField.fixedField M.toSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxL : x ∈ L_sep := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup L_sep]
        exact IntermediateField.fixedField_antitone (le_sup_left : G'.toSubgroup ≤ Msub) hx
      have hxR : x ∈ ramFieldInSep (K := K) := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup (ramFieldInSep (K := K))]
        exact IntermediateField.fixedField_antitone (le_sup_right : N.toSubgroup ≤ Msub) hx
      have hx_bot : x.1 ∈ (⊥ : IntermediateField K K̃) := by
        rw [← isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hL]
        exact ⟨hxL, hxR⟩
      obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx_bot
      exact IntermediateField.mem_bot.mpr ⟨k, Subtype.ext hk⟩
    have hM_top : M.toSubgroup = ⊤ := by
      rw [← InfiniteGalois.fixingSubgroup_fixedField M, hfix_bot]
      ext σ
      simp
    intro g
    have hg : g ∈ G'.toSubgroup ⊔ N.toSubgroup := by
      change g ∈ M.toSubgroup; rw [hM_top]; trivial
    exact Subgroup.mem_sup_of_normal_right.mp hg
  obtain ⟨H, hHG', hH⟩ := exists_closedComplement_le_of_mul_eq_top G' hmul
  let Ws_sep : IntermediateField K Kˢᵉᵖ := IntermediateField.fixedField H.toSubgroup
  let Ws : IntermediateField K K̃ := Ws_sep.map (separableClosure K K̃).val
  have hL_le : L ≤ Ws := fun x hx ↦ by
    have hx_sep : (⟨x, hLsep hx⟩ : Kˢᵉᵖ) ∈ Ws_sep := by
      have hxG' : (⟨x, hLsep hx⟩ : Kˢᵉᵖ) ∈ IntermediateField.fixedField G'.toSubgroup := by
        rw [show IntermediateField.fixedField G'.toSubgroup = L_sep from
          InfiniteGalois.fixedField_fixingSubgroup L_sep]
        exact hx
      exact IntermediateField.fixedField_antitone hHG' hxG'
    exact ⟨⟨x, hLsep hx⟩, hx_sep, rfl⟩
  have hinf : Ws ⊓ absoluteRamificationField K = ⊥ := fixedField_inf_ramFieldInSep_eq_bot hH
  have hsup : Ws ⊔ absoluteRamificationField K = Kˢᵉᵖ := by
    refine le_antisymm (sup_le (by rintro _ ⟨x, _, rfl⟩; exact x.2)
      (absoluteRamificationField_le_separableClosure K)) ?_
    intro x hx
    have hbot : (Ws_sep ⊔ ramFieldInSep (K := K)).fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]; intro g hg
      have hgN : g ∈ N.toSubgroup := fun z ↦ hg ⟨z.1, le_sup_right (a := Ws_sep) z.2⟩
      have hgH : g ∈ H.toSubgroup := by
        rw [← InfiniteGalois.fixingSubgroup_fixedField H]
        exact fun z ↦ hg ⟨z.1, le_sup_left (b := ramFieldInSep (K := K)) z.2⟩
      exact eq_one_of_isComplement' hH hgN hgH
    have htop : Ws_sep ⊔ ramFieldInSep (K := K) = ⊤ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (Ws_sep ⊔ ramFieldInSep (K := K)), hbot]
      exact eq_top_iff.mpr fun z _ g ↦ by change g.1 z = z; rw [Subgroup.mem_bot.mp g.2]; rfl
    have hmap : (Ws_sep ⊔ ramFieldInSep (K := K)).map (separableClosure K K̃).val ≤
        Ws ⊔ absoluteRamificationField K := by
      rw [IntermediateField.map_sup]
      exact sup_le le_sup_left (by rintro _ ⟨y, hy, rfl⟩; exact le_sup_right (a := Ws) hy)
    exact hmap ⟨⟨x, hx⟩, htop ▸ trivial, rfl⟩
  have hld : Ws.LinearDisjoint (absoluteRamificationField K) :=
    isPurelyWild_iff_linearDisjoint'.mp
      (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hinf)
  exact ⟨Ws, hL_le, by rintro _ ⟨x, _, rfl⟩; exact x.2, hinf, hsup, hld⟩

/-- **Kuhlmann, §13.8, Theorem 13.31 (Existence of separable field complements)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, the absolute ramification
field `K^r` admits a field complement `Ws` in `K^sep`, which is linearly disjoint from `K^r`
over `K`. -/
theorem exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] :
    ∃ Ws : IntermediateField K K̃,
      Ws ≤ Kˢᵉᵖ ∧
        Ws ⊓ absoluteRamificationField K = ⊥ ∧
        Ws ⊔ absoluteRamificationField K = Kˢᵉᵖ ∧
        Ws.LinearDisjoint (absoluteRamificationField K) := by
  have hbot : IsPurelyWild K (⊥ : IntermediateField K K̃) :=
    isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr (bot_inf_eq _)
  obtain ⟨Ws, _, hsep, hinf, hsup, hld⟩ :=
    exists_fieldComplement_separableClosure_ge_of_isPurelyWild (p := p) bot_le hbot
  exact ⟨Ws, hsep, hinf, hsup, hld⟩

/-- **Kuhlmann, §13.8, Theorem 13.31 (Existence of field complements in `K̃`)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, the absolute ramification
field `K^r` admits a field complement `W` in `K̃`, which is linearly disjoint from `K^r`
over `K`. -/
theorem exists_fieldComplement_absoluteRamificationField_of_charP
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] :
    ∃ W : IntermediateField K K̃,
      W ⊓ absoluteRamificationField K = ⊥ ∧
        W ⊔ absoluteRamificationField K = ⊤ ∧
        W.LinearDisjoint (absoluteRamificationField K) := by
  obtain ⟨Ws, _, hinf, hsup, _⟩ :=
    exists_fieldComplement_absoluteRamificationField_separableClosure_of_charP (K := K) (p := p)
  obtain ⟨hWinf, hWsup, hWld, _⟩ := perfectHull_isComplement_of_separableComplement hinf hsup
  exact ⟨perfectHull Ws, hWinf, hWsup, hWld⟩

/-- **Kuhlmann, §13.8, Theorem 13.31 (Characterization of maximal separable purely wild
extensions)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, an intermediate field
`Ws` of `K̃ / K` is a maximal separable algebraic purely wild extension of `K` if and only if
`Ws` is a field complement of `K^r` in `K^sep`. -/
theorem maximal_isPurelyWild_le_separableClosure_iff_isComplement
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    {Ws : IntermediateField K K̃} :
    Maximal (fun M : IntermediateField K K̃ ↦ M ≤ Kˢᵉᵖ ∧ IsPurelyWild K M) Ws ↔
      Ws ≤ Kˢᵉᵖ ∧
        Ws ⊓ absoluteRamificationField K = ⊥ ∧
        Ws ⊔ absoluteRamificationField K = Kˢᵉᵖ := by
  constructor
  · intro hWs
    obtain ⟨Ws', hle, hWs'sep, hWs'inf, hWs'sup, _⟩ :=
      exists_fieldComplement_separableClosure_ge_of_isPurelyWild (p := p) hWs.prop.1 hWs.prop.2
    have hWs'pw : IsPurelyWild K Ws' :=
      isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hWs'inf
    have heq : Ws' = Ws := le_antisymm (hWs.le_of_ge ⟨hWs'sep, hWs'pw⟩ hle) hle
    exact ⟨hWs.prop.1, heq ▸ hWs'inf, heq ▸ hWs'sup⟩
  · rintro ⟨hsep, hinf, hsup⟩
    exact maximal_isPurelyWild_le_separableClosure_of_isComplement hsep hinf hsup

/-- **Kuhlmann, §13.8, Theorem 13.31 (Characterization of maximal purely wild extensions)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, an intermediate field `W`
of `K̃ / K` is a maximal algebraic purely wild extension of `K` if and only if `W` is a field
complement of `K^r` in `K̃`. -/
theorem maximal_isPurelyWild_iff_isComplement
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    {W : IntermediateField K K̃} :
    Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W ↔
      W ⊓ absoluteRamificationField K = ⊥ ∧
        W ⊔ absoluteRamificationField K = ⊤ := by
  constructor
  · intro hW
    obtain ⟨Ws, hWs, rfl⟩ := maximal_isPurelyWild_iff_exists_perfectHull.mp hW
    obtain ⟨hsep, hinf, hsup⟩ :=
      (maximal_isPurelyWild_le_separableClosure_iff_isComplement (p := p)).mp hWs
    exact (isComplement_separableClosure_iff_perfectHull_isComplement hsep).mp ⟨hinf, hsup⟩
  · rintro ⟨hinf, hsup⟩
    exact maximal_isPurelyWild_of_isComplement hinf hsup

end AssertionFAndTheorem1331

end ValuativeRel
