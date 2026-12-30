/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteComplements
public import ValuationTheory.Tame.RamificationGalProPPrime

/-!
# Field complements of `K^r` (Kuhlmann, §13.8, Theorem 13.32)

Formalizes the pro-`p` fixing-subgroup structure of `K^r` inside `K^sep` and the existence of
field complements of `K^r` in `K^sep` and in `K̃` when `𝓀[K]` has prime characteristic `p`
and admits no finite separable extension of degree divisible by `p`.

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

section Helpers

/-- Helper for Kuhlmann Theorem 13.32. -/
theorem isProPGroup_of_closedSubgroup_le {p : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {M N : ClosedSubgroup G} (hMN : M ≤ N) (hN : IsProPGroup p N) :
    IsProPGroup p M := by
  intro U hU hUopen
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, hVeq⟩ := hUopen
  have h1V : (1 : G) ∈ V := by
    have : (1 : M) ∈ Subtype.val ⁻¹' V := by rw [hVeq]; exact U.one_mem
    exact this
  obtain ⟨W, hWV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVopen h1V
  let WM : Subgroup M := W.toSubgroup.subgroupOf M.toSubgroup
  let WN : Subgroup N := W.toSubgroup.subgroupOf N.toSubgroup
  have : WM.Normal := W.isNormal'.subgroupOf M.toSubgroup
  have : WN.Normal := W.isNormal'.subgroupOf N.toSubgroup
  have hWM_le_U : WM ≤ U := fun x hx ↦ by
    have : x ∈ Subtype.val ⁻¹' V := hWV hx; rwa [hVeq] at this
  have hWN_p : IsPGroup p (N ⧸ WN) := hN WN (W.isOpen'.preimage continuous_subtype_val)
  let incl : M →* N :=
    { toFun := fun x ↦ ⟨x.1, hMN x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let ι : M ⧸ WM →* N ⧸ WN := QuotientGroup.map WM WN incl (fun _ hx ↦ hx)
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (incl x) = (1 : N ⧸ WN) at hq
    rw [QuotientGroup.eq_one_iff] at hq
    exact (QuotientGroup.eq_one_iff x).mpr hq
  let π : M ⧸ WM →* M ⧸ U := QuotientGroup.map WM U (MonoidHom.id M) hWM_le_U
  exact (hWN_p.of_injective ι hι_inj).of_surjective π fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk x, rfl⟩

/-- Helper for Kuhlmann Theorem 13.32. -/
theorem isProPPrimeGroup_quotient_of_mul_eq_top {p : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    {N H : ClosedSubgroup G} [hN : N.toSubgroup.Normal]
    (hmul : ∀ g : G, ∃ n ∈ N.toSubgroup, ∃ h ∈ H.toSubgroup, n * h = g)
    (hQ : IsProPPrimeGroup p (G ⧸ N.toSubgroup)) :
    letI : (N.toSubgroup.subgroupOf H.toSubgroup).Normal := hN.subgroupOf H.toSubgroup
    IsProPPrimeGroup p (H ⧸ (N.toSubgroup.subgroupOf H.toSubgroup)) := by
  let NH : Subgroup H := N.toSubgroup.subgroupOf H.toSubgroup
  have : NH.Normal := hN.subgroupOf H.toSubgroup
  let φ : H ⧸ NH →* G ⧸ N.toSubgroup :=
    QuotientGroup.lift NH ((QuotientGroup.mk' N.toSubgroup).comp H.toSubgroup.subtype)
      (fun h hh ↦ (QuotientGroup.eq_one_iff h.1).mpr hh)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun q ↦ ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk h.1 = (1 : G ⧸ N.toSubgroup) at hq
      rw [QuotientGroup.eq_one_iff] at hq
      exact (QuotientGroup.eq_one_iff h).mpr hq
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n, hn, h, hh, rfl⟩ := hmul g
      refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
      change QuotientGroup.mk h = QuotientGroup.mk (n * h)
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hN.conj_mem n hn h⁻¹
  have hφ_cont : Continuous φ :=
    continuous_coinduced_dom.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have : T1Space (G ⧸ N.toSubgroup) :=
    (QuotientGroup.t1Space_iff (N := N.toSubgroup)).mpr N.isClosed'
  let eHomeo : (H ⧸ NH) ≃ₜ (G ⧸ N.toSubgroup) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) hφ_cont
  exact hQ.of_continuousMulEquiv
    { (MulEquiv.ofBijective φ hφ_bij).symm with
      continuous_toFun := eHomeo.symm.continuous
      continuous_invFun := eHomeo.continuous }

/-- Helper for Kuhlmann Theorem 13.32. -/
noncomputable def subInSep (L : IntermediateField K K̃) :
    IntermediateField K Kˢᵉᵖ where
  carrier := {x : Kˢᵉᵖ | x.1 ∈ L}
  mul_mem' hx hy := L.mul_mem hx hy
  one_mem' := L.one_mem
  add_mem' hx hy := L.add_mem hx hy
  zero_mem' := L.zero_mem
  inv_mem' _ hx := L.inv_mem hx
  algebraMap_mem' k := L.algebraMap_mem k

/-- Helper for Kuhlmann Theorem 13.32. -/
noncomputable def ramFieldInSep [ValuativeRel K] [IsHenselian K] :
    IntermediateField K Kˢᵉᵖ :=
  subInSep (absoluteRamificationField K)

/-- Helper for Kuhlmann Theorem 13.32. -/
noncomputable def ramFieldInSepEquiv [ValuativeRel K] [IsHenselian K] :
    ramFieldInSep (K := K) ≃ₐ[K] absoluteRamificationField K where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, absoluteRamificationField_le_separableClosure K x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Helper for Kuhlmann Theorem 13.32. -/
theorem isGalois_ramFieldInSep [ValuativeRel K] [IsHenselian K] :
    IsGalois K (ramFieldInSep (K := K)) :=
  { to_isSeparable :=
      { isSeparable' := fun x ↦ by
          have h := Algebra.IsSeparable.isSeparable K (ramFieldInSepEquiv (K := K) x)
          simpa [IsSeparable,
            minpoly.algHom_eq (ramFieldInSepEquiv (K := K)).toAlgHom
              (ramFieldInSepEquiv (K := K)).injective] using h }
    to_normal := Normal.of_algEquiv (ramFieldInSepEquiv (K := K)).symm }

/-- Helper for Kuhlmann Theorem 13.32. -/
theorem fixedField_inf_ramFieldInSep_eq_bot [ValuativeRel K] [IsHenselian K]
    {H : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)}
    (hH : Subgroup.IsComplement' (ramFieldInSep (K := K)).fixingSubgroup H.toSubgroup) :
    (IntermediateField.fixedField H.toSubgroup).map (separableClosure K K̃).val ⊓
      absoluteRamificationField K = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨y, hyW, rfl⟩, hyR⟩
  have htop : (IntermediateField.fixedField H.toSubgroup ⊓ ramFieldInSep (K := K)).fixingSubgroup =
      ⊤ := by
    rw [eq_top_iff]; intro g _
    obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hnh⟩ := hH.2 g
    dsimp only at hnh
    intro z
    change g z.1 = z.1
    rw [← hnh, AlgEquiv.mul_apply]
    have hh1 : h z.1 = z.1 := z.2.1 ⟨h, hh⟩
    have hn1 : n z.1 = z.1 := hn ⟨z.1, z.2.2⟩
    rw [hh1, hn1]
  have hbot : IntermediateField.fixedField (⊤ : Subgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) = ⊥ :=
    (InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Kˢᵉᵖ)) ▸ by
      congr 1; ext σ; simp
  have hy_bot : y ∈ (⊥ : IntermediateField K Kˢᵉᵖ) := by
    rw [← hbot, ← htop, InfiniteGalois.fixedField_fixingSubgroup]; exact ⟨hyW, hyR⟩
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hy_bot
  exact IntermediateField.mem_bot.mpr ⟨k, congrArg Subtype.val hk⟩

end Helpers

section FieldComplements

variable [ValuativeRel K] [IsHenselian K]

/-- `Gal(K^sep / K) ⧸ fixingSubgroup K^r` is a pro-`p'`-group when `Gal(K^r / K)` is.
(Kuhlmann, Theorem 13.32) -/
theorem isProPPrimeGroup_gal_quotient_ramFieldInSep {p : ℕ}
    (hp' : IsProPPrimeGroup p (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K)) :
    letI : (ramFieldInSep (K := K)).fixingSubgroup.Normal :=
      (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
    IsProPPrimeGroup p ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ (ramFieldInSep (K := K)).fixingSubgroup) := by
  have : IsGalois K (ramFieldInSep (K := K)) := isGalois_ramFieldInSep
  have hnorm : (ramFieldInSep (K := K)).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr this
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  intro U hU hUopen
  let q := QuotientGroup.mk' N.toSubgroup
  let V : Subgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := U.comap q
  have : V.Normal := hU.comap q
  have hVopen : IsOpen (V : Set (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) := hUopen.preimage QuotientGroup.continuous_mk
  let Vc : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨V, (⟨V, hVopen⟩ : OpenSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)).isClosed⟩
  let E := IntermediateField.fixedField V
  have hfix : E.fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField Vc
  have hEfin : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (hfix.symm ▸ hVopen)
  have hEgal : IsGalois K E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (hfix.symm ▸ ‹V.Normal›)
  have hE_le : E ≤ ramFieldInSep (K := K) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (ramFieldInSep (K := K))]
    exact IntermediateField.fixedField_antitone fun n hn ↦ by
      change q n ∈ U; have h1 : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [h1]; exact U.one_mem
  let E' : IntermediateField K (absoluteRamificationField K) :=
    { carrier := {x | ⟨x.1, absoluteRamificationField_le_separableClosure K x.2⟩ ∈ E}
      mul_mem' := fun hx hy ↦ E.mul_mem hx hy, one_mem' := E.one_mem
      add_mem' := fun hx hy ↦ E.add_mem hx hy, zero_mem' := E.zero_mem
      inv_mem' := fun _ hx ↦ E.inv_mem hx, algebraMap_mem' := fun k ↦ E.algebraMap_mem k }
  let eE : E ≃ₐ[K] E' :=
    { toFun := fun x ↦ ⟨⟨x.1.1, hE_le x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, absoluteRamificationField_le_separableClosure K y.1.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hE'gal : IsGalois K E' :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable K (eE.symm x)
            simpa [IsSeparable, minpoly.algHom_eq eE.symm.toAlgHom eE.symm.injective] using h }
      to_normal := Normal.of_algEquiv eE }
  have hp'GV : IsPPrimeGroup p ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ V) :=
    ((isProPPrimeGroup_gal_iff_forall_finiteGalois.mp hp' E'
      eE.toLinearEquiv.finiteDimensional hE'gal).of_equiv (AlgEquiv.autCongr eE.symm)).of_equiv
      (InfiniteGalois.normalAutEquivQuotient Vc).symm
  let ψ : (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ V →* ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) ⧸ U :=
    QuotientGroup.lift V ((QuotientGroup.mk' U).comp q)
      (fun g hg ↦ (QuotientGroup.eq_one_iff (q g)).mpr hg)
  exact hp'GV.of_surjective (φ := ψ) fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk g, rfl⟩

/-- `(ramFieldInSep K).fixingSubgroup` is a pro-`p`-group. (Kuhlmann, Theorem 13.32) -/
theorem isProPGroup_fixingSubgroup_ramFieldInSep {p : ℕ} [hp : Fact p.Prime]
    [CharP 𝓀[K] p] :
    IsProPGroup p (ramFieldInSep (K := K)).fixingSubgroup := by
  have hexp : ringExpChar 𝓀[K] = p := by
    have : ExpChar 𝓀[K] p := ExpChar.prime hp.out
    exact ringExpChar.eq 𝓀[K] p
  have hpKr := ValuativeExtension.isProPGroup_gal_separableClosure_over_absoluteRamificationField K
  rw [hexp] at hpKr
  have hsep_mem : ∀ x : K̃,
      x ∈ separableClosure (absoluteRamificationField K) K̃ ↔ x ∈ Kˢᵉᵖ := fun x ↦ by
    have h := separableClosure_absoluteRamificationField_eq K
    exact ⟨fun hx ↦ by rw [← h]; exact hx, fun hx ↦ by rw [← h] at hx; exact hx⟩
  intro U hU hUopen
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, hVeq⟩ := hUopen
  have h1V : (1 : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ∈ V := by
    have : (1 : (ramFieldInSep (K := K)).fixingSubgroup) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]; exact U.one_mem
    exact this
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  obtain ⟨W, hWV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVopen h1V
  let Wc : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) := ⟨W.toSubgroup, W.isClosed⟩
  let E := IntermediateField.fixedField W.toSubgroup
  have hEfix : E.fixingSubgroup = W.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Wc
  have hEfin : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (hEfix.symm ▸ W.isOpen')
  let eGal : (ramFieldInSep (K := K)).fixingSubgroup ≃*
      (separableClosure (absoluteRamificationField K) K̃ ≃ₐ[absoluteRamificationField K]
        separableClosure (absoluteRamificationField K) K̃) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ.1 ⟨x.1, (hsep_mem x.1).mp x.2⟩).1,
            (hsep_mem _).mpr (σ.1 ⟨x.1, (hsep_mem x.1).mp x.2⟩).2⟩
          invFun := fun x ↦ ⟨(σ.1.symm ⟨x.1, (hsep_mem x.1).mp x.2⟩).1,
            (hsep_mem _).mpr (σ.1.symm ⟨x.1, (hsep_mem x.1).mp x.2⟩).2⟩
          left_inv := fun x ↦ by
            ext; dsimp only
            exact congrArg Subtype.val (σ.1.symm_apply_apply ⟨x.1, (hsep_mem x.1).mp x.2⟩)
          right_inv := fun x ↦ by
            ext; dsimp only
            exact congrArg Subtype.val (σ.1.apply_symm_apply ⟨x.1, (hsep_mem x.1).mp x.2⟩)
          map_mul' := fun x y ↦ by
            ext; dsimp only
            exact congrArg Subtype.val
              (map_mul σ.1 ⟨x.1, (hsep_mem x.1).mp x.2⟩ ⟨y.1, (hsep_mem y.1).mp y.2⟩)
          map_add' := fun x y ↦ by
            ext; dsimp only
            exact congrArg Subtype.val
              (map_add σ.1 ⟨x.1, (hsep_mem x.1).mp x.2⟩ ⟨y.1, (hsep_mem y.1).mp y.2⟩)
          commutes' := fun r ↦ by
            ext; dsimp only
            exact congrArg Subtype.val
              (σ.2 ⟨⟨r.1, absoluteRamificationField_le_separableClosure K r.2⟩, r.2⟩) }
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦ ⟨(τ ⟨x.1, (hsep_mem x.1).mpr x.2⟩).1,
             (hsep_mem _).mp (τ ⟨x.1, (hsep_mem x.1).mpr x.2⟩).2⟩
           invFun := fun x ↦ ⟨(τ.symm ⟨x.1, (hsep_mem x.1).mpr x.2⟩).1,
             (hsep_mem _).mp (τ.symm ⟨x.1, (hsep_mem x.1).mpr x.2⟩).2⟩
           left_inv := fun x ↦ by
             ext; dsimp only
             exact congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, (hsep_mem x.1).mpr x.2⟩)
           right_inv := fun x ↦ by
             ext; dsimp only
             exact congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, (hsep_mem x.1).mpr x.2⟩)
           map_mul' := fun x y ↦ by
             ext; dsimp only
             exact congrArg Subtype.val
               (map_mul τ ⟨x.1, (hsep_mem x.1).mpr x.2⟩ ⟨y.1, (hsep_mem y.1).mpr y.2⟩)
           map_add' := fun x y ↦ by
             ext; dsimp only
             exact congrArg Subtype.val
               (map_add τ ⟨x.1, (hsep_mem x.1).mpr x.2⟩ ⟨y.1, (hsep_mem y.1).mpr y.2⟩)
           commutes' := fun k ↦ by
             ext; dsimp only
             exact congrArg Subtype.val
               (τ.commutes (algebraMap K (absoluteRamificationField K) k)) },
         fun x ↦ by
           apply Subtype.ext
           change (τ ⟨x.1.1, (hsep_mem x.1.1).mpr x.1.2⟩).1 = x.1.1
           exact congrArg Subtype.val (τ.commutes ⟨x.1.1, x.2⟩)⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  let EK : IntermediateField (absoluteRamificationField K)
      (separableClosure (absoluteRamificationField K) K̃) :=
    IntermediateField.adjoin (absoluteRamificationField K)
      (Set.range fun x : E ↦ (⟨x.1.1, (hsep_mem x.1.1).mpr x.1.2⟩ :
        separableClosure (absoluteRamificationField K) K̃))
  have hEK_fin : FiniteDimensional (absoluteRamificationField K) EK := by
    let b := Module.finBasis K E
    have hspan : EK = IntermediateField.adjoin (absoluteRamificationField K)
        (Set.range fun i ↦ (⟨(b i).1.1, (hsep_mem (b i).1.1).mpr (b i).1.2⟩ :
          separableClosure (absoluteRamificationField K) K̃)) := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
        (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
          IntermediateField.subset_adjoin _ _ (hi ▸ ⟨b i, rfl⟩))
      rintro _ ⟨x, rfl⟩
      have hx : (⟨x.1.1, (hsep_mem x.1.1).mpr x.1.2⟩ :
          separableClosure (absoluteRamificationField K) K̃) =
          ∑ i, algebraMap (absoluteRamificationField K) _
            (algebraMap K (absoluteRamificationField K) (b.repr x i)) *
            ⟨(b i).1.1, (hsep_mem (b i).1.1).mpr (b i).1.2⟩ := by
        ext; simpa [Algebra.smul_def] using congrArg (fun z : E ↦ z.1.1) (b.sum_repr x).symm
      dsimp only; rw [hx]
      exact sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [hspan]
    exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let U' := U.map eGal.toMonoidHom
  have : U'.Normal := hU.map eGal.toMonoidHom eGal.surjective
  have hU'_open : IsOpen (U' : Set
      (separableClosure (absoluteRamificationField K) K̃ ≃ₐ[absoluteRamificationField K]
        separableClosure (absoluteRamificationField K) K̃)) :=
    Subgroup.isOpen_mono (H₂ := U') (fun τ hτ ↦ by
      change ∃ x ∈ U, eGal x = τ
      refine ⟨eGal.symm τ, ?_, eGal.apply_symm_apply τ⟩
      have hWmem : (eGal.symm τ).1 ∈ W.toSubgroup := by
        rw [← hEfix]; intro x; apply Subtype.ext
        change (τ ⟨x.1.1, (hsep_mem x.1.1).mpr x.1.2⟩).1 = x.1.1
        exact congrArg Subtype.val (hτ ⟨⟨x.1.1, (hsep_mem x.1.1).mpr x.1.2⟩,
          IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩⟩)
      have : eGal.symm τ ∈ Subtype.val ⁻¹' V := hWV hWmem
      rwa [hVeq] at this) ((InfiniteGalois.isOpen_iff_finite EK).mpr hEK_fin)
  let eQ : ((ramFieldInSep (K := K)).fixingSubgroup ⧸ U) ≃* (_ ⧸ U') :=
    (QuotientGroup.quotientMulEquivOfEq (by
      ext x
      change x ∈ U ↔ QuotientGroup.mk (eGal x) = (1 : _ ⧸ U')
      rw [QuotientGroup.eq_one_iff]
      simp [U', Subgroup.mem_map])).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        ((QuotientGroup.mk' U').comp eGal.toMonoidHom)
        ((QuotientGroup.mk'_surjective U').comp eGal.surjective))
  exact (hpKr U' hU'_open).of_equiv eQ.symm

/-- **Kuhlmann, §13.8, Theorem 13.32 (Existence of separable field complements)**:
If `𝓀[K]` has prime characteristic `p` and admits no finite separable extension of degree
divisible by `p`, then `K^r` admits a field complement `Ws` in `K^sep`. -/
theorem exists_fieldComplement_absoluteRamificationField_separableClosure
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E) :
    ∃ Ws : IntermediateField K K̃,
      Ws ≤ Kˢᵉᵖ ∧ Ws ⊓ absoluteRamificationField K = ⊥ ∧
        Ws ⊔ absoluteRamificationField K = Kˢᵉᵖ := by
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
  obtain ⟨⟨H, hH⟩, _⟩ := exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient
    (p := p) hNp hQp'
  let Ws_sep : IntermediateField K Kˢᵉᵖ := IntermediateField.fixedField H.toSubgroup
  let Ws : IntermediateField K K̃ := Ws_sep.map (separableClosure K K̃).val
  refine ⟨Ws, by rintro _ ⟨x, _, rfl⟩; exact x.2, fixedField_inf_ramFieldInSep_eq_bot hH, ?_⟩
  refine le_antisymm (sup_le (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    (absoluteRamificationField_le_separableClosure K)) ?_
  intro x hx
  have hbot : (Ws_sep ⊔ ramFieldInSep (K := K)).fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    have hgN : g ∈ N.toSubgroup := fun z ↦ hg ⟨z.1, le_sup_right (a := Ws_sep) z.2⟩
    have hgH : g ∈ H.toSubgroup := by
      rw [← InfiniteGalois.fixingSubgroup_fixedField H]
      exact fun z ↦ hg ⟨z.1, le_sup_left (b := ramFieldInSep (K := K)) z.2⟩
    have h1 : (⟨⟨g, hgN⟩, ⟨1, H.one_mem⟩⟩ : N.toSubgroup × H.toSubgroup) =
        ⟨⟨1, N.one_mem⟩, ⟨g, hgH⟩⟩ := hH.1 (by simp)
    exact congrArg (fun p : N.toSubgroup × H.toSubgroup ↦ (p.1 : Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ)) h1
  have htop : Ws_sep ⊔ ramFieldInSep (K := K) = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (Ws_sep ⊔ ramFieldInSep (K := K)), hbot]
    exact eq_top_iff.mpr fun z _ g ↦ by change g.1 z = z; rw [Subgroup.mem_bot.mp g.2]; rfl
  have hmap : (Ws_sep ⊔ ramFieldInSep (K := K)).map (separableClosure K K̃).val ≤
      Ws ⊔ absoluteRamificationField K := by
    rw [IntermediateField.map_sup]
    exact sup_le le_sup_left (by rintro _ ⟨y, hy, rfl⟩; exact le_sup_right (a := Ws) hy)
  exact hmap ⟨⟨x, hx⟩, htop ▸ trivial, rfl⟩

/-- **Kuhlmann, §13.8, Theorem 13.32 (Existence of field complements in `K̃`)**:
If `𝓀[K]` has prime characteristic `p` and admits no finite separable extension of degree
divisible by `p`, then `K^r` admits a field complement `W` in `K̃`. -/
theorem exists_fieldComplement_absoluteRamificationField
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E) :
    ∃ W : IntermediateField K K̃,
      W ⊓ absoluteRamificationField K = ⊥ ∧ W ⊔ absoluteRamificationField K = ⊤ := by
  obtain ⟨Ws, hsep, hinf, hsup⟩ :=
    exists_fieldComplement_absoluteRamificationField_separableClosure hres
  exact ⟨perfectHull Ws,
    (isComplement_separableClosure_iff_perfectHull_isComplement hsep).mp ⟨hinf, hsup⟩⟩


end FieldComplements

end ValuativeRel
