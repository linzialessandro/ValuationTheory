/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary13_49Extend
public import ValuationTheory.Tame.Lemma13_48

/-!
# Finite-rank reduction for valued function fields over separably tame fields (Corollary 13.49)

This file formalizes **Kuhlmann, §13.10, Corollary 13.49**: Corollary 13.41 holds for separably
tame fields in place of tame fields, preserving separability of `F / K(T)` and cofinality of
`vK` in `vF`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.10, Corollary 13.49.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial IntermediateField.algebraAdjoinAdjoin
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

private lemma nontrivial_valueGroup_of_mem {K : Type u} [Field K] [ValuativeRel K]
    (K₀ : Subfield K) {c₀ : K} (hc₀0 : c₀ ≠ 0) (hc₀1 : valuation K c₀ ≠ 1) (hc₀K₀ : c₀ ∈ K₀) :
    letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
    Nontrivial (ValueGroupWithZero K₀)ˣ := by
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  refine ⟨⟨Units.mk0 (valuation K₀ ⟨c₀, hc₀K₀⟩)
    ((valuation K₀).ne_zero_iff.mpr fun h0 ↦ hc₀0 (congrArg Subtype.val h0)), 1, fun h ↦ hc₀1 ?_⟩⟩
  change valuation K (algebraMap K₀ K ⟨c₀, hc₀K₀⟩) = 1
  have hv1 : valuation K₀ ⟨c₀, hc₀K₀⟩ = 1 := congrArg Units.val h
  rw [← mapValueGroupWithZero_valuation (A := K₀) (B := K), hv1, map_one]

private lemma convexHull_range_ne_top_of_no_max_convex
    {F₀ F : Type u} [Field F₀] [Field F] [Algebra F₀ F]
    [ValuativeRel F₀] [ValuativeRel F] [ValuativeExtension F₀ F]
    [Nontrivial (ValueGroupWithZero F₀)ˣ]
    (hfinF₀ : { H : Subgroup (ValueGroupWithZero F₀)ˣ | IsConvexSubgroup H }.Finite)
    (hbig : ¬ ∃ Hmax : Subgroup (ValueGroupWithZero F)ˣ,
      IsConvexSubgroup Hmax ∧ Hmax ≠ ⊤ ∧ ∀ H, IsConvexSubgroup H → H ≠ ⊤ → H ≤ Hmax) :
    convexHull (Units.map (mapValueGroupWithZero F₀ F).toMonoidHom).range ≠ ⊤ := by
  classical
  let ψ : (ValueGroupWithZero F₀)ˣ →* (ValueGroupWithZero F)ˣ :=
    Units.map (mapValueGroupWithZero F₀ F).toMonoidHom
  have hψ_mono : StrictMono ψ := fun _ _ h ↦ mapValueGroupWithZero_strictMono h
  intro hHtop
  apply hbig
  let P := hfinF₀.toFinset.filter (· ≠ ⊤)
  have hbot_mem : (⊥ : Subgroup (ValueGroupWithZero F₀)ˣ) ∈ P := by
    refine Finset.mem_filter.mpr ⟨hfinF₀.mem_toFinset.mpr fun a ha x hx1 hxa ↦
      le_antisymm (hxa.trans (le_of_eq ha)) hx1, fun htop ↦ ?_⟩
    obtain ⟨u, hu⟩ := exists_ne (1 : (ValueGroupWithZero F₀)ˣ)
    exact hu (show u ∈ (⊥ : Subgroup _) from htop.symm ▸ trivial)
  obtain ⟨Cmax, hCmaxP, hCmax_max⟩ := finset_exists_max_of_total P ⟨⊥, hbot_mem⟩
    fun C₁ h₁ C₂ h₂ ↦ isConvexSubgroup_total
      (hfinF₀.mem_toFinset.mp (Finset.mem_filter.mp h₁).1)
      (hfinF₀.mem_toFinset.mp (Finset.mem_filter.mp h₂).1)
  obtain ⟨γ₀, hγ₀1, hγ₀⟩ := exists_gt_one_not_mem (Finset.mem_filter.mp hCmaxP).2
  have hu₀_nmem : ∀ C : Subgroup (ValueGroupWithZero F)ˣ,
      IsConvexSubgroup C → C ≠ ⊤ → ψ γ₀ ∉ C := fun C hC hCne hmem ↦ by
    have hcomap_conv : IsConvexSubgroup (C.comap ψ) := fun a ha x hx1 hxa ↦
      hC (ψ a) ha (ψ x) (map_one ψ ▸ hψ_mono.monotone hx1) (hψ_mono.monotone hxa)
    have hcomap_top : C.comap ψ = ⊤ := by
      by_contra hne
      exact hγ₀ (hCmax_max (C.comap ψ)
        (Finset.mem_filter.mpr ⟨hfinF₀.mem_toFinset.mpr hcomap_conv, hne⟩) hmem)
    have hrange : ψ.range ≤ C := by
      rintro _ ⟨g, rfl⟩; exact show g ∈ C.comap ψ from hcomap_top.symm ▸ trivial
    exact hCne (eq_top_iff.mpr (hHtop ▸ convexHull_le_of_isConvex hC hrange))
  let Hmax : Subgroup (ValueGroupWithZero F)ˣ :=
    { carrier := { g | ∃ C : Subgroup (ValueGroupWithZero F)ˣ,
        IsConvexSubgroup C ∧ C ≠ ⊤ ∧ g ∈ C }
      one_mem' := ⟨⊥, fun a ha x hx1 hxa ↦ le_antisymm (hxa.trans (le_of_eq ha)) hx1,
        fun htop ↦ (map_one ψ ▸ hψ_mono hγ₀1).ne'
          (Subgroup.mem_bot.mp (show ψ γ₀ ∈ (⊥ : Subgroup _) from htop.symm ▸ trivial)),
        Subgroup.one_mem _⟩
      mul_mem' := by
        rintro x y ⟨C₁, hC₁, hC₁ne, hx⟩ ⟨C₂, hC₂, hC₂ne, hy⟩
        rcases isConvexSubgroup_total hC₁ hC₂ with hle | hle
        · exact ⟨C₂, hC₂, hC₂ne, C₂.mul_mem (hle hx) hy⟩
        · exact ⟨C₁, hC₁, hC₁ne, C₁.mul_mem hx (hle hy)⟩
      inv_mem' := by rintro x ⟨C, hC, hCne, hx⟩; exact ⟨C, hC, hCne, C.inv_mem hx⟩ }
  refine ⟨Hmax, ?_, fun htop ↦ ?_, fun C hC hCne g hg ↦ ⟨C, hC, hCne, hg⟩⟩
  · rintro a ⟨C, hC, hCne, ha⟩ x hx1 hxa; exact ⟨C, hC, hCne, hC a ha x hx1 hxa⟩
  · obtain ⟨C, hC, hCne, hmem⟩ : ψ γ₀ ∈ Hmax := htop.symm ▸ trivial
    exact hu₀_nmem C hC hCne hmem

private lemma relAlgClosure_adjoin_finiteRank
    {K : Type u} [Field K] [ValuativeRel K]
    (K₀ : Subfield K) (c₁ : K)
    (hresAlg : letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
               letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
               Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K])
    (hfinK₀ : letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
              { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite) :
    let K₀' : Subfield K := subfieldRelAlgClosure (Subfield.closure ((K₀ : Set K) ∪ {c₁}))
    letI : ValuativeRel K₀' := ValuativeRel.comap (algebraMap K₀' K)
    letI : ValuativeExtension K₀' K := ValuativeExtension.of_comap K₀' K
    K₀ ≤ K₀' ∧ c₁ ∈ K₀' ∧
    (∀ a : K, IsAlgebraic K₀' a → a ∈ Set.range (algebraMap K₀' K)) ∧
    Algebra.IsAlgebraic 𝓀[K₀'] 𝓀[K] ∧
    { C : Subgroup (ValueGroupWithZero K₀')ˣ | IsConvexSubgroup C }.Finite := by
  let K₁' : Subfield K := Subfield.closure ((K₀ : Set K) ∪ {c₁})
  let K₀' : Subfield K := subfieldRelAlgClosure K₁'
  have hK₁'K₀' : K₁' ≤ K₀' := fun a ha ↦ isAlgebraic_algebraMap (⟨a, ha⟩ : K₁')
  have hK₀K₀' : K₀ ≤ K₀' := fun a ha ↦ hK₁'K₀' (Subfield.subset_closure (Or.inl ha))
  have hc₁K₀' : c₁ ∈ K₀' := hK₁'K₀' (Subfield.subset_closure (Or.inr rfl))
  let : Algebra K₁' K₀' := RingHom.toAlgebra
    { toFun := fun a ↦ ⟨a.1, hK₁'K₀' a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower K₁' K₀' K := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral K₁' K₀' := ⟨fun a ↦
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K₁' K₀' K)
      (algebraMap K₀' K).injective).mp a.2.isIntegral⟩
  have hrel' : ∀ a : K, IsAlgebraic K₀' a → a ∈ Set.range (algebraMap K₀' K) := fun a ha ↦
    ⟨⟨a, (isIntegral_trans (R := K₁') (A := K₀') a ha.isIntegral).isAlgebraic⟩, rfl⟩
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  let : ValuativeRel K₀' := ValuativeRel.comap (algebraMap K₀' K)
  let : ValuativeExtension K₀' K := ValuativeExtension.of_comap K₀' K
  let : Algebra K₀ K₀' := RingHom.toAlgebra
    { toFun := fun a ↦ ⟨a.1, hK₀K₀' a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower K₀ K₀' K := .of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension K₀ K₀' :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : IsScalarTower 𝓀[K₀] 𝓀[K₀'] 𝓀[K] := IsScalarTower.of_algebraMap_eq fun y ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    simp only [IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext rfl)
  have : Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K] := hresAlg
  have hresAlg' : Algebra.IsAlgebraic 𝓀[K₀'] 𝓀[K] :=
    Algebra.IsAlgebraic.tower_top (K := 𝓀[K₀]) 𝓀[K₀']
  have hfinK₀' : { C : Subgroup (ValueGroupWithZero K₀')ˣ | IsConvexSubgroup C }.Finite := by
    let S₁ : Finset K₀' := {⟨c₁, hc₁K₀'⟩}
    let E₁ : IntermediateField K₀ K₀' := IntermediateField.adjoin K₀ (S₁ : Set K₀')
    have hK₁'E₁ : ∀ z (hz : z ∈ K₁'), (⟨z, hK₁'K₀' hz⟩ : K₀') ∈ E₁ := by
      let M : Subfield K :=
        { carrier := { z : K | ∃ hz : z ∈ K₀', (⟨z, hz⟩ : K₀') ∈ E₁ }
          zero_mem' := ⟨zero_mem K₀', zero_mem E₁⟩, one_mem' := ⟨one_mem K₀', one_mem E₁⟩
          add_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨add_mem hx hy, add_mem hx' hy'⟩
          neg_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨neg_mem hx, neg_mem hx'⟩
          mul_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨mul_mem hx hy, mul_mem hx' hy'⟩
          inv_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨inv_mem hx, inv_mem hx'⟩ }
      exact fun _ hz ↦ (Subfield.closure_le.mpr <| Set.union_subset
        (fun z hz ↦ ⟨hK₀K₀' hz, IntermediateField.algebraMap_mem E₁ ⟨z, hz⟩⟩)
        (by rintro _ rfl; exact ⟨hc₁K₀', IntermediateField.subset_adjoin K₀ (S₁ : Set K₀')
          (by simp [S₁])⟩) : K₁' ≤ M) hz |>.2
    refine isFinite_convexSubgroups_of_finite_trdeg hfinK₀ S₁ fun a ↦ ?_
    obtain ⟨p, hp0, hpa⟩ := a.2
    let f : K₁' →+* E₁ :=
      { toFun := fun z ↦ ⟨⟨z.1, hK₁'K₀' z.2⟩, hK₁'E₁ z.1 z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp0, Subtype.ext ?_⟩
    change K₀'.subtype (Polynomial.aeval a (p.map f)) = 0
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have hcomp : (K₀'.subtype.comp (algebraMap E₁ K₀')).comp f = algebraMap K₁' K :=
      RingHom.ext fun _ ↦ rfl
    rw [hcomp]; exact hpa
  exact ⟨hK₀K₀', hc₁K₀', hrel', hresAlg', hfinK₀'⟩

private abbrev Corollary13_49Result (K : Type u) {F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] {ι : Type*} (t : ι → F) : Prop :=
  ∃ (K₀ : Subfield K) (F₀ : Subfield F)
    (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀),
    (letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
     letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
     IsHenselian K₀ ∧
     (∀ [IsHenselian K₀], IsSeparablyTameField K₀) ∧
     { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite ∧
     Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) ∧
     (∀ {a : K}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : K₀}, b ≠ 0 →
       valuation K (a ^ n) = valuation K (algebraMap K₀ K b) →
         ∃ x : K₀, x ≠ 0 ∧ valuation K (algebraMap K₀ K x) = valuation K a)) ∧
    (letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
     let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
     IsTranscendenceBasis K₀ t₀ ∧
     IntermediateField.adjoin K (F₀ : Set F) = ⊤ ∧
     FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ ∧
     Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
       Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
     (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
       Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀) ∧
     ((∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a)) →
       (∀ x : F₀, x ≠ 0 →
         ∃ a : K₀, a ≠ 0 ∧ valuation F (x : F) ≤ valuation F (algebraMap K F (a : K)))))

private lemma corollary13_49_trivial
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    [Subsingleton (ValueGroupWithZero K)ˣ]
    (hK : IsSeparablyTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F) :
    Corollary13_49Result K t := by
  classical
  let K₀ : Subfield K := ⊤; let F₀ : Subfield F := ⊤
  have hKF : K₀.map (algebraMap K F) ≤ F₀ := le_top
  have htF : Set.range t ⊆ F₀ := fun _ _ ↦ trivial
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  have hrel : ∀ x : K, IsAlgebraic K₀ x → x ∈ Set.range (algebraMap K₀ K) :=
    fun x _ ↦ ⟨⟨x, trivial⟩, rfl⟩
  have hresSurj : Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) := fun y ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    have ha₀ : valuation K₀ (⟨a.1, trivial⟩ : K₀) ≤ 1 :=
      (mapValueGroupWithZero_strictMono (A := K₀) (B := K)).le_iff_le.mp <| by
        rw [mapValueGroupWithZero_valuation, map_one]; exact a.2
    exact ⟨IsLocalRing.residue 𝒪[K₀] ⟨⟨a.1, trivial⟩, ha₀⟩, by
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext rfl)⟩
  have hresAlg : Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K] := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hresSurj y; exact isAlgebraic_algebraMap x⟩
  have : Subsingleton (ValueGroupWithZero K₀)ˣ := ⟨fun u v ↦ Units.ext <|
    (mapValueGroupWithZero_strictMono (A := K₀) (B := K)).injective <| congrArg Units.val
      (Subsingleton.elim (Units.map (mapValueGroupWithZero K₀ K).toMonoidHom u)
        (Units.map (mapValueGroupWithZero K₀ K).toMonoidHom v))⟩
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
  let KT := IntermediateField.adjoin K (Set.range t)
  let K₀T₀ := IntermediateField.adjoin K₀ (Set.range t₀)
  have hK₀T₀_le : ∀ z ∈ K₀T₀, (z : F) ∈ KT := by
    let M : IntermediateField K₀ F₀ :=
      { carrier := { z : F₀ | (z : F) ∈ KT }, mul_mem' := fun hx hy ↦ KT.mul_mem hx hy
        add_mem' := fun hx hy ↦ KT.add_mem hx hy, algebraMap_mem' := fun c ↦ KT.algebraMap_mem c.1
        inv_mem' := fun _ hx ↦ KT.inv_mem hx }
    exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K (Set.range t) ⟨i, rfl⟩ : K₀T₀ ≤ M) hz
  have hKT_le : ∀ x ∈ KT, (⟨x, trivial⟩ : F₀) ∈ K₀T₀ := by
    let M : IntermediateField K F :=
      { carrier := { x : F | (⟨x, trivial⟩ : F₀) ∈ K₀T₀ }
        mul_mem' := fun hx hy ↦ K₀T₀.mul_mem hx hy, add_mem' := fun hx hy ↦ K₀T₀.add_mem hx hy
        algebraMap_mem' := fun a ↦ IntermediateField.algebraMap_mem K₀T₀ ⟨a, trivial⟩
        inv_mem' := fun _ hx ↦ K₀T₀.inv_mem hx }
    exact fun _ hx ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K₀ (Set.range t₀) ⟨i, rfl⟩ : KT ≤ M) hx
  let eKT : K₀T₀ ≃+* KT :=
    { toFun := fun z ↦ ⟨z.1.1, hK₀T₀_le z.1 z.2⟩
      invFun := fun x ↦ ⟨⟨x.1, trivial⟩, hKT_le x.1 x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have := hfd; let d := Module.finrank KT F; let b := Module.finBasis KT F
  let φ : (Fin d → K₀T₀) →ₗ[K₀T₀] F₀ :=
    { toFun := fun c ↦ ∑ i, c i • (⟨b i, trivial⟩ : F₀)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
    have h0 : ∑ i, eKT (c₁ i - c₂ i) • b i = 0 := by
      have hsub := congrArg F₀.subtype (sub_eq_zero.mpr h)
      rw [← map_sub φ, map_zero] at hsub
      change F₀.subtype (∑ i, (c₁ i - c₂ i) • (⟨b i, trivial⟩ : F₀)) = 0 at hsub
      rw [map_sum] at hsub; exact hsub
    funext i; exact sub_eq_zero.mp (eKT.injective (by
      rw [map_zero]; exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i))
  have hφ_surj : Function.Surjective φ := fun z ↦
    ⟨fun i ↦ eKT.symm (b.repr z.1 i), Subtype.ext <| by
      change F₀.subtype (∑ i, eKT.symm (b.repr z.1 i) • (⟨b i, trivial⟩ : F₀)) = z.1
      rw [map_sum]; exact b.sum_repr z.1⟩
  let e : (Fin d → K₀T₀) ≃ₗ[K₀T₀] F₀ := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hfd₀ : FiniteDimensional K₀T₀ F₀ := e.finiteDimensional
  have htb₀ : IsTranscendenceBasis K₀ t₀ := by
    have hind : AlgebraicIndependent K₀ t₀ :=
      hT.1.of_ringHom_of_comp_eq K₀.subtype F₀.subtype Subtype.val_injective
        (RingHom.ext fun _ ↦ rfl)
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    have : Algebra.IsAlgebraic K₀T₀ F₀ := ⟨fun x ↦ (IsIntegral.of_finite K₀T₀ x).isAlgebraic⟩
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin K₀ (Set.range t₀)) K₀T₀ F₀
  refine ⟨K₀, F₀, hKF, htF,
    ⟨isHenselian_of_separableClosure_eq_bot (separableClosure_eq_bot_of_relativelyAlgClosed hrel),
      fun {_} ↦ isSeparablyTameField_of_relativelyAlgClosed hK hrel hresAlg,
      (Set.finite_singleton ⊤).subset fun H _ ↦
        eq_top_iff.mpr fun g _ ↦ Subsingleton.elim g 1 ▸ H.one_mem,
      hresSurj, fun {a} ha _ _ _ _ _ ↦ ⟨⟨a, trivial⟩, fun h0 ↦ ha (congrArg Subtype.val h0), rfl⟩⟩,
    htb₀, eq_top_iff.mpr fun _ _ ↦ subset_adjoin K (F₀ : Set F) trivial, hfd₀,
    by rw [← e.finrank_eq, Module.finrank_fin_fun],
    fun hsepKT ↦ ⟨fun z ↦ isSeparable_of_separable_aeval
      ((Polynomial.separable_map eKT.symm.toRingHom).mpr (hsepKT.isSeparable KT z.1))
      (Subtype.ext <| by
        change F₀.subtype (Polynomial.aeval z ((minpoly KT z.1).map eKT.symm.toRingHom)) = 0
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
        have hcomp : (F₀.subtype.comp (algebraMap K₀T₀ F₀)).comp eKT.symm.toRingHom =
            algebraMap KT F := RingHom.ext fun _ ↦ rfl
        rw [hcomp]; exact minpoly.aeval KT z.1)⟩,
    fun hcof x hx ↦ let ⟨a, ha, hle⟩ := hcof x.1 (fun h0 ↦ hx (Subtype.ext h0))
      ⟨⟨a, trivial⟩, fun h0 ↦ ha (congrArg Subtype.val h0), hle⟩⟩

private lemma corollary13_49_cofinal_max
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    (hK : IsSeparablyTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F)
    {c₀ : K} (hc₀0 : c₀ ≠ 0) (hc₀1 : valuation K c₀ ≠ 1)
    (hcof : ∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a))
    (hbig : ∃ Hmax : Subgroup (ValueGroupWithZero F)ˣ,
      IsConvexSubgroup Hmax ∧ Hmax ≠ ⊤ ∧ ∀ H, IsConvexSubgroup H → H ≠ ⊤ → H ≤ Hmax) :
    Corollary13_49Result K t := by
  classical
  obtain ⟨Hmax, hHmax_conv, hHmax_ne, hHmax_max⟩ := hbig
  obtain ⟨γ', hγ'1, hγ'⟩ := exists_gt_one_not_mem hHmax_ne
  obtain ⟨x, hx⟩ := valuation_surjective (K := F) (γ' : ValueGroupWithZero F)
  obtain ⟨c₁, hc₁0, hc₁_le⟩ := hcof x (fun h0 ↦ γ'.ne_zero (by rw [← hx, h0, map_zero]))
  let u₁ := Units.mk0 (valuation F (algebraMap K F c₁))
    ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0))
  have hu₁_nmem : u₁ ∉ Hmax := fun hm ↦ hγ' (hHmax_conv u₁ hm γ' hγ'1.le (by
    change (γ' : ValueGroupWithZero F) ≤ u₁; rw [← hx]; exact hc₁_le))
  obtain ⟨K₀, F₀, hKF, htF, hS, hrel, ⟨hresAlg, hfin⟩, htb, htop, hfd₀, hrank, hsep⟩ :=
    exists_finiteRank_subfield_functionField hT hfd {c₀, c₁}
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  have : Nontrivial (ValueGroupWithZero K₀)ˣ :=
    nontrivial_valueGroup_of_mem K₀ hc₀0 hc₀1 (hS (by simp))
  obtain ⟨hHens, hST, hresSurj, hpure⟩ := lemma13_48 (k := K₀) (K := K) hK hrel hresAlg
  have hcof₀ : ∀ y : F₀, y ≠ 0 →
      ∃ a : K₀, a ≠ 0 ∧ valuation F (y : F) ≤ valuation F (algebraMap K F (a : K)) := by
    let G : Subgroup (ValueGroupWithZero F)ˣ :=
      { carrier := { g | ∃ a : K₀, a ≠ 0 ∧ valuation F (algebraMap K F a.1) = g.1 }
        one_mem' := ⟨1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, ha_v⟩ ⟨b, hb, hb_v⟩
          exact ⟨a * b, mul_ne_zero ha hb, by simp [ha_v, hb_v]⟩
        inv_mem' := by
          rintro _ ⟨a, ha, ha_v⟩; exact ⟨a⁻¹, inv_ne_zero ha, by simp [ha_v]⟩ }
    have hHtop : convexHull G = ⊤ := by
      by_contra hne
      exact hu₁_nmem (hHmax_max (convexHull G) (isConvexSubgroup_convexHull G) hne
        (le_convexHull G ⟨⟨c₁, hS (by simp)⟩, fun h0 ↦ hc₁0 (congrArg Subtype.val h0), rfl⟩))
    intro y hy0
    let gy := Units.mk0 (valuation F y.1)
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hy0 (Subtype.ext h0))
    obtain ⟨_, ⟨a, ha0, ha_v⟩, -, -, hle⟩ : gy ∈ convexHull G := by rw [hHtop]; trivial
    exact ⟨a, ha0, by rw [ha_v]; exact hle⟩
  exact ⟨K₀, F₀, hKF, htF, ⟨hHens, hST, hfin, hresSurj, hpure⟩,
    htb, htop, hfd₀, hrank, hsep, fun _ ↦ hcof₀⟩

private lemma corollary13_49_cofinal_no_max
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    (hK : IsSeparablyTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F)
    {c₀ : K} (hc₀0 : c₀ ≠ 0) (hc₀1 : valuation K c₀ ≠ 1)
    (hcof : ∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a))
    (hbig : ¬ ∃ Hmax : Subgroup (ValueGroupWithZero F)ˣ,
      IsConvexSubgroup Hmax ∧ Hmax ≠ ⊤ ∧ ∀ H, IsConvexSubgroup H → H ≠ ⊤ → H ≤ Hmax) :
    Corollary13_49Result K t := by
  classical
  obtain ⟨K₀, F₀, hKF, htF, hS, -, ⟨hresAlg, hfinK₀⟩, -, htop, hfd₀, hrank, hsep⟩ :=
    exists_finiteRank_subfield_functionField hT hfd {c₀}
  have hc₀K₀ : c₀ ∈ K₀ := hS (by simp)
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  let : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
  let : ValuativeExtension F₀ F := ValuativeExtension.of_comap F₀ F
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  have : ValuativeExtension K₀ F₀ := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    change algebraMap K F (a : K) ≤ᵥ algebraMap K F (b : K) ↔ (a : K) ≤ᵥ (b : K)
    rw [ValuativeExtension.vle_iff_vle]⟩
  let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
  have hfinF₀ : { H : Subgroup (ValueGroupWithZero F₀)ˣ | IsConvexSubgroup H }.Finite := by
    have := Fintype.ofFinite ι; have := hfd₀
    let S_t : Finset F₀ := Finset.univ.image t₀
    have hSt : (S_t : Set F₀) = Set.range t₀ := by ext x; simp [S_t]
    exact isFinite_convexSubgroups_of_finite_trdeg (k := K₀) (L := F₀) hfinK₀ S_t fun x ↦ by
      rw [hSt]; exact Algebra.IsAlgebraic.isAlgebraic x
  have : Nontrivial (ValueGroupWithZero F₀)ˣ := by
    let c₀F₀ : F₀ := ⟨algebraMap K F c₀, hKF ⟨c₀, hc₀K₀, rfl⟩⟩
    have hc₀F₀0 : c₀F₀ ≠ 0 := fun h0 ↦ hc₀0 <| (algebraMap K F).injective <| by
      simpa [c₀F₀] using congrArg Subtype.val h0
    refine ⟨⟨Units.mk0 (valuation F₀ c₀F₀) ((valuation F₀).ne_zero_iff.mpr hc₀F₀0), 1,
      fun h ↦ hc₀1 <| (mapValueGroupWithZero_strictMono (A := K) (B := F)).injective ?_⟩⟩
    have hv1 : valuation F₀ c₀F₀ = 1 := congrArg Units.val h
    rw [mapValueGroupWithZero_valuation, map_one,
      show valuation F (algebraMap K F c₀) = valuation F (algebraMap F₀ F c₀F₀) from rfl,
      ← mapValueGroupWithZero_valuation (A := F₀) (B := F), hv1, map_one]
  let ψ : (ValueGroupWithZero F₀)ˣ →* (ValueGroupWithZero F)ˣ :=
    Units.map (mapValueGroupWithZero F₀ F).toMonoidHom
  let H : Subgroup (ValueGroupWithZero F)ˣ := convexHull ψ.range
  have hHne : H ≠ ⊤ := convexHull_range_ne_top_of_no_max_convex hfinF₀ hbig
  obtain ⟨γ', hγ'1, hγ'⟩ := exists_gt_one_not_mem hHne
  obtain ⟨x, hx⟩ := valuation_surjective (K := F) (γ' : ValueGroupWithZero F)
  obtain ⟨c₁, hc₁0, hc₁_le⟩ := hcof x (fun h0 ↦ γ'.ne_zero (by rw [← hx, h0, map_zero]))
  let u₁ := Units.mk0 (valuation F (algebraMap K F c₁))
    ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0))
  have hγ'u₁ : γ' ≤ u₁ := by change (γ' : ValueGroupWithZero F) ≤ u₁; rw [← hx]; exact hc₁_le
  have hu₁1 : 1 < u₁ := lt_of_lt_of_le hγ'1 hγ'u₁
  have hu₁H : u₁ ∉ H := fun hm ↦ hγ' (isConvexSubgroup_convexHull _ u₁ hm γ' hγ'1.le hγ'u₁)
  let K₀' : Subfield K := subfieldRelAlgClosure (Subfield.closure ((K₀ : Set K) ∪ {c₁}))
  let : ValuativeRel K₀' := ValuativeRel.comap (algebraMap K₀' K)
  let : ValuativeExtension K₀' K := ValuativeExtension.of_comap K₀' K
  obtain ⟨hK₀K₀', hc₁K₀', hrel', hresAlg', hfinK₀'⟩ :=
    relAlgClosure_adjoin_finiteRank K₀ c₁ hresAlg hfinK₀
  have : Nontrivial (ValueGroupWithZero K₀')ˣ :=
    nontrivial_valueGroup_of_mem K₀' hc₀0 hc₀1 (hK₀K₀' hc₀K₀)
  obtain ⟨hHens', hST', hresSurj', hpure'⟩ := lemma13_48 (k := K₀') (K := K) hK hrel' hresAlg'
  obtain ⟨htb', htop', hfd₀', hrank', hsep'⟩ :=
    extend_functionField_of_le hT hfd hK₀K₀' hKF htF htop hfd₀ hrank hsep
  have hF₀H : ∀ (y : F₀) (hy : y ≠ 0), Units.mk0 (valuation F y.1)
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hy (Subtype.ext h0)) ∈ H := fun y hy ↦
    le_convexHull ψ.range ⟨Units.mk0 (valuation F₀ y) ((valuation F₀).ne_zero_iff.mpr hy),
      Units.ext <| mapValueGroupWithZero_valuation y⟩
  have hcof' := cofinal_of_out_convexHull hc₁0 hc₁K₀' hKF (fun _ ha ↦ ha)
    (isConvexSubgroup_convexHull _) hF₀H hu₁1 hu₁H
  let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
  have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
    rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  have htF' : Set.range t ⊆ F₀' := htF.trans fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
  exact ⟨K₀', F₀', hKF', htF', ⟨hHens', hST', hfinK₀', hresSurj', hpure'⟩,
    htb', htop', hfd₀', hrank', hsep', fun _ ↦ hcof'⟩

/-- **Kuhlmann, §13.10, Corollary 13.49**: Corollary 13.41 holds for separably tame fields in
place of tame fields; moreover, separability of `F / K(T)` and cofinality of `vK` in `vF` are
preserved by `F₀ / K₀(T)` and `vK₀` in `vF₀`. -/
theorem corollary13_49
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    (hK : IsSeparablyTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F) :
    ∃ (K₀ : Subfield K) (F₀ : Subfield F)
      (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀),
      (letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
       letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
       IsHenselian K₀ ∧
       (∀ [IsHenselian K₀], IsSeparablyTameField K₀) ∧
       { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite ∧
       Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) ∧
       (∀ {a : K}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : K₀}, b ≠ 0 →
         valuation K (a ^ n) = valuation K (algebraMap K₀ K b) →
           ∃ x : K₀, x ≠ 0 ∧ valuation K (algebraMap K₀ K x) = valuation K a)) ∧
      (letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
       let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
       IsTranscendenceBasis K₀ t₀ ∧
       IntermediateField.adjoin K (F₀ : Set F) = ⊤ ∧
       FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ ∧
       Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
         Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
       (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
         Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀) ∧
       ((∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a)) →
         (∀ x : F₀, x ≠ 0 →
           ∃ a : K₀, a ≠ 0 ∧ valuation F (x : F) ≤ valuation F (algebraMap K F (a : K))))) := by
  classical
  rcases subsingleton_or_nontrivial (ValueGroupWithZero K)ˣ with hsub | hnt
  · exact corollary13_49_trivial hK hT hfd
  · obtain ⟨u₀, hu₀⟩ := exists_ne (1 : (ValueGroupWithZero K)ˣ)
    obtain ⟨c₀, hc₀⟩ := valuation_surjective (K := K) (u₀ : ValueGroupWithZero K)
    have hc₀0 : c₀ ≠ 0 := fun h0 ↦ u₀.ne_zero (by rw [← hc₀, h0, map_zero])
    have hc₀1 : valuation K c₀ ≠ 1 := fun h1 ↦ hu₀ (Units.ext (hc₀.symm.trans h1))
    by_cases hcof :
        ∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a)
    · by_cases hbig : ∃ Hmax : Subgroup (ValueGroupWithZero F)ˣ,
          IsConvexSubgroup Hmax ∧ Hmax ≠ ⊤ ∧ ∀ H, IsConvexSubgroup H → H ≠ ⊤ → H ≤ Hmax
      · exact corollary13_49_cofinal_max hK hT hfd hc₀0 hc₀1 hcof hbig
      · exact corollary13_49_cofinal_no_max hK hT hfd hc₀0 hc₀1 hcof hbig
    · obtain ⟨K₀, F₀, hKF, htF, hS, hrel, ⟨hresAlg, hfin⟩, htb, htop, hfd₀, hrank, hsep⟩ :=
        exists_finiteRank_subfield_functionField hT hfd {c₀}
      let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
      let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
      have : Nontrivial (ValueGroupWithZero K₀)ˣ :=
        nontrivial_valueGroup_of_mem K₀ hc₀0 hc₀1 (hS (by simp))
      obtain ⟨hHens, hST, hresSurj, hpure⟩ := lemma13_48 (k := K₀) (K := K) hK hrel hresAlg
      exact ⟨K₀, F₀, hKF, htF, ⟨hHens, hST, hfin, hresSurj, hpure⟩,
        htb, htop, hfd₀, hrank, hsep, fun h ↦ (hcof h).elim⟩

end ValuativeRel

end
