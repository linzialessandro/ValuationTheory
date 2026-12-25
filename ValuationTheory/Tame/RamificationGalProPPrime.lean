/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.Absolute
public import ValuationTheory.Ramification.RamificationProPPrime
public import ValuationTheory.Tame.PerfectHullMaximal

/-!
# Pro-`p'` Galois group of the absolute ramification field (Kuhlmann, §13.8, Theorem 13.32)

Shows that for a henselian valued field `(K, v)` whose residue field `𝓀[K]` has prime
characteristic `p` and admits no finite separable extension of degree divisible by `p`, the
Galois group `Gal(K^r / K)` of the absolute ramification field is a pro-`p'`-group.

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

private theorem not_dvd_finrank_of_ringEquiv {p : ℕ} {F₁ F₂ E : Type u}
    [Field F₁] [Field F₂] [Field E] [Algebra F₂ E] [FiniteDimensional F₂ E]
    [Algebra.IsSeparable F₂ E] (e : F₁ ≃+* F₂)
    (hres : ∀ (L : Type u) [Field L] [Algebra F₁ L] [FiniteDimensional F₁ L]
      [Algebra.IsSeparable F₁ L], ¬ p ∣ Module.finrank F₁ L) :
    ¬ p ∣ Module.finrank F₂ E := by
  let : Algebra F₁ E := ((algebraMap F₂ E).comp e.toRingHom).toAlgebra
  have hsmul : ∀ (r : F₁) (x : E), r • x = e r • x := fun r x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩
  let eLin : E ≃ₛₗ[e.toRingHom] E :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := hsmul }
  have hfin : FiniteDimensional F₁ E := by
    obtain ⟨s, hs⟩ := ‹FiniteDimensional F₂ E›.fg_top
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x ∈ Submodule.span F₂ (s : Set E) := hs.symm ▸ trivial
    exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun r _ _ ha ↦ by rw [← e.apply_symm_apply r, ← hsmul]; exact Submodule.smul_mem _ _ ha) hx
  have hsep : Algebra.IsSeparable F₁ E :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl E) (by
      ext r; change algebraMap F₂ E (e (e.symm r)) = _; rw [e.apply_symm_apply]; rfl)
  have hfin_eq : Module.finrank F₂ E = Module.finrank F₁ E := by
    let b := Module.finBasis F₁ E
    have hli : LinearIndependent F₂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : ∑ j, e.symm (g j) • b j = 0 := by
        simpa [hsmul, e.apply_symm_apply] using hg
      exact e.symm.injective (by
        rw [map_zero]; exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i)
    have hsp : ⊤ ≤ Submodule.span F₂ (Set.range b) := fun x _ ↦ by
      rw [← b.sum_repr x]
      exact sum_mem fun i _ ↦ by
        rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  rw [hfin_eq]
  exact hres E

private theorem coprime_finrank_of_finite_normal_le_absoluteInertiaField
    {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E)
    {F : IntermediateField K (absoluteRamificationField K)}
    [FiniteDimensional K F] [Normal K F]
    (hFle : ∀ x ∈ F, x.1 ∈ absoluteInertiaField K) :
    Nat.Coprime (Module.finrank K F) p := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have hZbot : decompositionField K (L := K̃) = ⊥ :=
    decompositionField_algebraicClosure_eq_bot K
  let F' : IntermediateField K K̃ := F.map (absoluteRamificationField K).val
  have hF'le : F' ≤ absoluteInertiaField K := by rintro _ ⟨x, hx, rfl⟩; exact hFle x hx
  have hZF' : decompositionField K (L := K̃) ≤ F' := by rw [hZbot]; exact bot_le
  let F'Z := IntermediateField.extendScalars hZF'
  let := ValuativeRel.comap (algebraMap (decompositionField K (L := K̃)) K̃)
  let := ValuativeRel.comap (algebraMap F'Z K̃)
  have : ValuativeExtension K (decompositionField K (L := K̃)) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have : ValuativeExtension (decompositionField K (L := K̃)) F'Z :=
    ValuativeExtension.valuativeExtension_extendScalars hZF'
  have : ValuativeExtension F'Z K̃ := ValuativeExtension.of_comap F'Z K̃
  have : ValuativeExtension (decompositionField K (L := K̃)) K̃ :=
    ValuativeExtension.of_comap _ K̃
  have : IsScalarTower K F'Z K̃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (decompositionField K (L := K̃)) F'Z K̃ :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eF : F ≃ₐ[K] F'Z :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, absoluteInertiaField_le_absoluteRamificationField K (hF'le y.2)⟩,
        by
          rcases y.2 with ⟨x, hx, hxy⟩
          have hEq : x = ⟨y.1, absoluteInertiaField_le_absoluteRamificationField K (hF'le y.2)⟩ :=
            Subtype.ext hxy
          rwa [← hEq]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K F'Z := eF.toLinearEquiv.finiteDimensional
  have : FiniteDimensional (decompositionField K (L := K̃)) F'Z :=
    Module.Finite.of_restrictScalars_finite K _ _
  have : Normal K F'Z := Normal.of_algEquiv eF
  have : Normal (decompositionField K (L := K̃)) F'Z := Normal.tower_top_of_normal K _ _
  have hdegZ : Module.finrank (decompositionField K (L := K̃)) F'Z =
      ValuativeExtension.inertiaDeg (decompositionField K (L := K̃)) F'Z :=
    ValuativeExtension.finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField
      (K := K) (L := K̃) le_rfl hZF' hF'le
  have hgal_res : IsGalois 𝓀[decompositionField K (L := K̃)] 𝓀[F'Z] :=
    ValuativeExtension.isGalois_residueField_of_finite_normal_le_inertiaField
      (K := K) (L := K̃) le_rfl hZF' hF'le
  have hfin_res : FiniteDimensional 𝓀[decompositionField K (L := K̃)] 𝓀[F'Z] :=
    Module.finite_of_finrank_pos ValuativeExtension.inertiaDeg_pos
  have hres_bij : Function.Bijective (algebraMap 𝓀[K] 𝓀[decompositionField K (L := K̃)]) :=
    ⟨(algebraMap 𝓀[K] 𝓀[decompositionField K (L := K̃)]).injective,
      (isImmediate_decompositionField (K := K) (L := K̃)).2⟩
  have hKZ1 : Module.finrank K (decompositionField K (L := K̃)) = 1 := by
    rw [hZbot]; exact IntermediateField.finrank_bot
  let eRes : 𝓀[K] ≃+* 𝓀[decompositionField K (L := K̃)] := RingEquiv.ofBijective _ hres_bij
  have hfin_eq :
      Module.finrank K F = Module.finrank 𝓀[decompositionField K (L := K̃)] 𝓀[F'Z] := by
    rw [eF.toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank K (decompositionField K (L := K̃)) F'Z, hKZ1, one_mul, hdegZ,
      ValuativeExtension.inertiaDeg]
  exact (hp.out.coprime_iff_not_dvd.mpr
    (hfin_eq ▸ not_dvd_finrank_of_ringEquiv eRes hres)).symm

private noncomputable def galKrKiToKr :
    (IntermediateField.extendScalars (absoluteInertiaField_le_absoluteRamificationField K) ≃ₐ[
        absoluteInertiaField K]
      IntermediateField.extendScalars (absoluteInertiaField_le_absoluteRamificationField K)) →*
      (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) where
  toFun σ :=
    { toFun := fun x ↦ ⟨(σ ⟨x.1, x.2⟩).1, (σ ⟨x.1, x.2⟩).2⟩
      invFun := fun x ↦ ⟨(σ.symm ⟨x.1, x.2⟩).1, (σ.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.symm_apply_apply _))
      right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.apply_symm_apply _))
      map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_mul σ _ _))
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add σ _ _))
      commutes' := fun k ↦ Subtype.ext (congrArg Subtype.val
        (σ.commutes (algebraMap K (absoluteInertiaField K) k))) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private theorem card_fixingSubgroup_coprime_of_gal_ramification_over_inertia
    {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    {E : IntermediateField K (absoluteRamificationField K)}
    [FiniteDimensional K E] [IsGalois K E]
    (F_in_E : IntermediateField K E)
    (hF_iff : ∀ x : E, x ∈ F_in_E ↔ x.1.1 ∈ absoluteInertiaField K) :
    Nat.Coprime (Nat.card F_in_E.fixingSubgroup) p := by
  have hexp : ringExpChar 𝓀[K] = p := by
    have : ExpChar 𝓀[K] p := ExpChar.prime hp.out
    exact ringExpChar.eq 𝓀[K] p
  let KrKi := IntermediateField.extendScalars (absoluteInertiaField_le_absoluteRamificationField K)
  have : IsGalois (absoluteInertiaField K) KrKi := by
    let := absoluteValuativeRel K
    exact ValuationSubring.isGalois_ramificationField_over_inertiaField _
  have hp'KrKi : IsProPPrimeGroup p (KrKi ≃ₐ[absoluteInertiaField K] KrKi) := by
    have h0 :=
      ValuativeExtension.isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField K
    rwa [hexp] at h0
  let toE : (KrKi ≃ₐ[absoluteInertiaField K] KrKi) →* (E ≃ₐ[K] E) :=
    (AlgEquiv.restrictNormalHom E).comp (galKrKiToKr (K := K))
  let EKi : IntermediateField (absoluteInertiaField K) KrKi :=
    IntermediateField.adjoin (absoluteInertiaField K)
      (Set.range fun x : E ↦ (⟨x.1.1, x.1.2⟩ : KrKi))
  have hEKi_fin : FiniteDimensional (absoluteInertiaField K) EKi := by
    let b := Module.finBasis K E
    have hspan : EKi = IntermediateField.adjoin (absoluteInertiaField K)
        (Set.range fun i ↦ (⟨(b i).1.1, (b i).1.2⟩ : KrKi)) := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
        (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
          IntermediateField.subset_adjoin _ _ (hi ▸ ⟨b i, rfl⟩))
      rintro _ ⟨x, rfl⟩
      have hx : (⟨x.1.1, x.1.2⟩ : KrKi) = ∑ i, algebraMap (absoluteInertiaField K) KrKi
          (algebraMap K (absoluteInertiaField K) (b.repr x i)) * ⟨(b i).1.1, (b i).1.2⟩ := by
        ext; simpa [Algebra.smul_def] using congrArg (fun z : E ↦ z.1.1) (b.sum_repr x).symm
      dsimp only; rw [hx]
      exact sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [hspan]
    exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hker_open : IsOpen (toE.ker : Set (KrKi ≃ₐ[absoluteInertiaField K] KrKi)) :=
    Subgroup.isOpen_mono (H₂ := toE.ker) (fun σ hσ ↦ by
      ext x
      have h1 : (toE σ x : absoluteRamificationField K) = galKrKiToKr (K := K) σ x.1 :=
        AlgEquiv.restrictNormal_commutes (galKrKiToKr (K := K) σ) E x
      change (toE σ x).1.1 = x.1.1
      rw [h1]
      exact congrArg Subtype.val (hσ ⟨⟨x.1.1, x.1.2⟩,
        IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩⟩))
      ((InfiniteGalois.isOpen_iff_finite EKi).mpr hEKi_fin)
  have hfix : IntermediateField.fixedField toE.range = F_in_E := by
    ext x; constructor
    · intro hx
      rw [hF_iff]
      have hx_in : (⟨x.1.1, x.1.2⟩ : KrKi) ∈
          IntermediateField.fixedField
            (⊤ : Subgroup (KrKi ≃ₐ[absoluteInertiaField K] KrKi)) := by
        intro ⟨σ, _⟩
        apply Subtype.ext
        have h1 : (toE σ x : absoluteRamificationField K) = galKrKiToKr (K := K) σ x.1 :=
          AlgEquiv.restrictNormal_commutes (galKrKiToKr (K := K) σ) E x
        have h2 : (toE σ x).1.1 = x.1.1 := congrArg (fun z : E ↦ z.1.1) (hx ⟨toE σ, σ, rfl⟩)
        rwa [h1] at h2
      have hbot : IntermediateField.fixedField
          (⊤ : Subgroup (KrKi ≃ₐ[absoluteInertiaField K] KrKi)) = ⊥ :=
        (InfiniteGalois.fixedField_fixingSubgroup
          (⊥ : IntermediateField (absoluteInertiaField K) KrKi)) ▸ by
          congr 1; symm; rw [eq_top_iff]; intro σ _ y
          obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp y.2
          change σ y.1 = y.1; rw [← hz, σ.commutes]
      rw [hbot] at hx_in
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx_in
      exact (congrArg Subtype.val hy).symm ▸ y.2
    · intro hx ⟨_, σ, rfl⟩
      apply Subtype.ext; apply Subtype.ext
      have h1 : (toE σ x : absoluteRamificationField K) = galKrKiToKr (K := K) σ x.1 :=
        AlgEquiv.restrictNormal_commutes (galKrKiToKr (K := K) σ) E x
      change (toE σ x).1.1 = x.1.1
      rw [h1]
      exact congrArg Subtype.val (σ.commutes ⟨x.1.1, (hF_iff x).mp hx⟩)
  have hrange : toE.range = F_in_E.fixingSubgroup := by
    rw [← hfix]
    exact ((IsGalois.intermediateFieldEquivSubgroup (F := K) (E := E)).right_inv toE.range).symm
  rw [← hrange, ← isPPrimeGroup_iff_coprime_card]
  let ψ : ((KrKi ≃ₐ[absoluteInertiaField K] KrKi) ⧸ toE.ker) →* toE.range :=
    QuotientGroup.lift toE.ker toE.rangeRestrict fun σ hσ ↦ Subtype.ext hσ
  exact (hp'KrKi toE.ker hker_open).of_surjective (φ := ψ) fun ⟨_, σ, rfl⟩ ↦
    ⟨QuotientGroup.mk σ, rfl⟩

/-- **Kuhlmann, §13.8, Theorem 13.32 (Galois group of `K^r / K`)**:
If `𝓀[K]` has prime characteristic `p` and admits no finite separable extension of degree
divisible by `p`, then `Gal(K^r / K)` is a pro-`p'`-group. -/
theorem isProPPrimeGroup_gal_absoluteRamificationField
    {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (hres : ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
      [Algebra.IsSeparable 𝓀[K] E], ¬ p ∣ Module.finrank 𝓀[K] E) :
    IsProPPrimeGroup p (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) := by
  rw [isProPPrimeGroup_gal_iff_forall_finiteGalois]
  intro E hEfin hEgal
  rw [isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank]
  let Ti : IntermediateField K (absoluteRamificationField K) :=
    { carrier := {x | x.1 ∈ absoluteInertiaField K}
      mul_mem' := fun hx hy ↦ (absoluteInertiaField K).mul_mem hx hy
      one_mem' := (absoluteInertiaField K).one_mem
      add_mem' := fun hx hy ↦ (absoluteInertiaField K).add_mem hx hy
      zero_mem' := (absoluteInertiaField K).zero_mem
      inv_mem' := fun _ hx ↦ (absoluteInertiaField K).inv_mem hx
      algebraMap_mem' := fun k ↦ (absoluteInertiaField K).algebraMap_mem k }
  let F : IntermediateField K (absoluteRamificationField K) := E ⊓ Ti
  have hFE : F ≤ E := inf_le_left
  have hFfin : FiniteDimensional K F :=
    Module.Finite.of_injective (IntermediateField.inclusion hFE).toLinearMap
      (IntermediateField.inclusion hFE).injective
  have hFnorm : Normal K F := by
    have hTi_norm : Normal K Ti := by
      let eTi : Ti ≃ₐ[K] absoluteInertiaField K :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, absoluteInertiaField_le_absoluteRamificationField K x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      exact Normal.of_algEquiv eTi.symm
    refine ⟨fun x ↦ ?_⟩
    have hmin : minpoly K x = minpoly K (x.1 : absoluteRamificationField K) :=
      (minpoly.algHom_eq F.val Subtype.val_injective x).symm
    have hsp := Normal.splits (F := K) (K := absoluteRamificationField K) inferInstance x.1
    rw [Polynomial.splits_iff_exists_multiset] at hsp ⊢
    obtain ⟨s, hs⟩ := hsp
    have hs_mem : ∀ y ∈ s, y ∈ F := by
      intro y hy
      have hroot : Polynomial.aeval y (minpoly K x.1) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hs, Polynomial.eval_mul,
          Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : absoluteRamificationField K) ∈
            s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x.1) hroot
      have hyE : y ∈ E := by
        have := (σ.restrictNormal E ⟨x.1, x.2.1⟩).2
        have h1 : (σ.restrictNormal E ⟨x.1, x.2.1⟩ : absoluteRamificationField K) = σ x.1 :=
          AlgEquiv.restrictNormal_commutes σ E ⟨x.1, x.2.1⟩
        rwa [h1, hσ] at this
      have hyTi : y ∈ Ti := by
        have := (σ.restrictNormal Ti ⟨x.1, x.2.2⟩).2
        have h1 : (σ.restrictNormal Ti ⟨x.1, x.2.2⟩ : absoluteRamificationField K) = σ x.1 :=
          AlgEquiv.restrictNormal_commutes σ Ti ⟨x.1, x.2.2⟩
        rwa [h1, hσ] at this
      exact ⟨hyE, hyTi⟩
    refine ⟨s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h), ?_⟩
    apply Polynomial.map_injective (algebraMap F (absoluteRamificationField K))
      Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F (absoluteRamificationField K),
      hmin, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_pmap]
    simp [Polynomial.leadingCoeff_map_of_injective (algebraMap K F).injective, Multiset.pmap_eq_map]
  have hcop_F : Nat.Coprime (Module.finrank K F) p :=
    coprime_finrank_of_finite_normal_le_absoluteInertiaField hres fun _ hx ↦ hx.2
  let F_in_E : IntermediateField K E :=
    { carrier := {x : E | x.1.1 ∈ absoluteInertiaField K}
      mul_mem' := fun hx hy ↦ (absoluteInertiaField K).mul_mem hx hy
      one_mem' := (absoluteInertiaField K).one_mem
      add_mem' := fun hx hy ↦ (absoluteInertiaField K).add_mem hx hy
      zero_mem' := (absoluteInertiaField K).zero_mem
      inv_mem' := fun _ hx ↦ (absoluteInertiaField K).inv_mem hx
      algebraMap_mem' := fun k ↦ (absoluteInertiaField K).algebraMap_mem k }
  have hcop_fix : Nat.Coprime (Nat.card F_in_E.fixingSubgroup) p :=
    card_fixingSubgroup_coprime_of_gal_ramification_over_inertia F_in_E fun _ ↦ Iff.rfl
  let eF : F ≃ₐ[K] F_in_E :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfix_card : Nat.card F_in_E.fixingSubgroup = Module.finrank F_in_E E := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (IntermediateField.fixingSubgroupEquiv F_in_E).toEquiv
  have : Module.Free F_in_E E := Module.Free.of_divisionRing F_in_E E
  rw [← Module.finrank_mul_finrank K F_in_E E, ← eF.toLinearEquiv.finrank_eq, ← hfix_card]
  exact hcop_F.mul_left hcop_fix

end Theorem1332

end ValuativeRel
