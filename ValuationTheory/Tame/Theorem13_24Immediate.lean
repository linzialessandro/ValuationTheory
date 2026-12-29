/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem13_24ImmediateAux

/-!
# Kuhlmann Theorem 13.24 (Part 2b): immediate subfields

If `k` is a henselian subfield of `K` with `(K | k, v)` immediate, then the additive polynomial
`A(X)` in Kuhlmann Theorem 13.24 may be chosen in `𝒪_k[X]`.
-/

@[expose] public section

open scoped Polynomial ValuativeRel
open Polynomial IntermediateField

universe u

namespace ValuativeRel

/-- **Kuhlmann, §13.6, Theorem 13.24 (Part 2b)**: if `(K | k, v)` is an immediate extension of
henselian valued fields of prime characteristic `p` and `L / K` is a minimal separable purely wild
extension, then the monic additive `p`-polynomial `A(X)` may already be chosen in `𝒪_k[X]`. -/
theorem theorem13_24_exists_additivePoly_of_isImmediate
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [ValuativeRel k] [ValuativeRel K] [ValuativeExtension k K]
    [IsHenselian k] [IsHenselian K] (himm : ValuativeExtension.IsImmediate k K)
    {p : ℕ} [Fact p.Prime] [CharP K p] {L : IntermediateField K (AlgebraicClosure K)}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ separableClosure K (AlgebraicClosure K)) :
    ∃ (A : k[X]) (ϑ : L) (c : K),
      FieldTheory.IsMonicAdditivePoly p A ∧ (∀ i, A.coeff i ∈ 𝒪[k]) ∧
      IntermediateField.adjoin K {(ϑ : AlgebraicClosure K)} = L ∧
      Polynomial.aeval (ϑ : AlgebraicClosure K) (A.map (algebraMap k K)) =
        algebraMap K (AlgebraicClosure K) c ∧
      minpoly K (ϑ : AlgebraicClosure K) = A.map (algebraMap k K) - Polynomial.C c := by
  classical
  have : CharP k p := ⟨fun n ↦ by
    rw [← (algebraMap k K).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff K p]⟩
  have : CharP 𝓀[K] p := theorem13_24_charP_residueField K p
  obtain ⟨φ, hφ⟩ : ∃ φ : AlgebraicClosure k →+* AlgebraicClosure K,
      φ.comp (algebraMap k (AlgebraicClosure k)) =
        (algebraMap K (AlgebraicClosure K)).comp (algebraMap k K) := by
    let : Algebra k (AlgebraicClosure K) :=
      RingHom.toAlgebra ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))
    let f := IsAlgClosed.lift (R := k) (S := AlgebraicClosure k) (M := AlgebraicClosure K)
    exact ⟨f.toRingHom, f.comp_algebraMap⟩
  have hKr := ValuativeExtension.absoluteRamificationField_eq_adjoin_of_isImmediate himm φ hφ
  obtain ⟨K₀, hK₀_Kr, hK₀_fin, h0⟩ :=
    FieldTheory.lemma12_25 (minimalPurelyWild_condition12_9 (p := p) hL hsep)
  have : FiniteDimensional K K₀ := hK₀_fin
  obtain ⟨S, hS_sub, hK₀_S⟩ := exists_finset_adjoin_le φ (hKr ▸ hK₀_Kr)
  let E : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k (S : Set _)
  have hE_Kr : E ≤ absoluteRamificationField k := IntermediateField.adjoin_le_iff.mpr hS_sub
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have : Algebra.IsSeparable k E := ⟨fun x ↦ by
    have hx := mem_separableClosure_iff.mp
      (absoluteRamificationField_le_separableClosure k (hE_Kr x.2))
    rwa [IsSeparable, ← minpoly.algHom_eq E.val Subtype.val_injective]⟩
  let k₀ := IntermediateField.normalClosure k E (AlgebraicClosure k)
  have hk₀_Kr : k₀ ≤ absoluteRamificationField k := by
    rw [normalClosure_le_iff]; rintro f _ ⟨z, rfl⟩
    let fL := f.liftNormal (AlgebraicClosure k)
    let g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k :=
      AlgEquiv.ofBijective fL (fL.normal_bijective k (AlgebraicClosure k) (AlgebraicClosure k))
    have hgz : g z.1 = f z := by
      simpa [g, fL] using AlgHom.liftNormal_commutes f (AlgebraicClosure k) z
    have : Normal k (absoluteRamificationField k) :=
      (isGalois_absoluteRamificationField k).to_normal
    change f z ∈ absoluteRamificationField k
    have h := AlgEquiv.restrictNormal_commutes g (absoluteRamificationField k) ⟨z.1, hE_Kr z.2⟩
    rw [← hgz]
    exact (show g z.1 = (g.restrictNormal (absoluteRamificationField k) ⟨z.1, hE_Kr z.2⟩).1 from
      h.symm) ▸ (g.restrictNormal (absoluteRamificationField k) ⟨z.1, hE_Kr z.2⟩).2
  let K₀' := IntermediateField.adjoin K (φ '' (k₀ : Set (AlgebraicClosure k)))
  have hK₀_le : K₀ ≤ K₀' := hK₀_S.trans <| IntermediateField.adjoin_le_iff.mpr <|
    (Set.image_mono fun a ha ↦ IntermediateField.le_normalClosure E
      (IntermediateField.subset_adjoin k _ ha)).trans (IntermediateField.subset_adjoin K _)
  have hK₀'_Kr : K₀' ≤ absoluteRamificationField K := by
    rw [hKr]; exact IntermediateField.adjoin_le_iff.mpr
      ((Set.image_mono hk₀_Kr).trans (IntermediateField.subset_adjoin K _))
  have hK₀'_gal : IsGalois K K₀' := by
    have : Algebra.IsSeparable K K₀' := ⟨fun x ↦ by
      have hx := mem_separableClosure_iff.mp
        (absoluteRamificationField_le_separableClosure K (hK₀'_Kr x.2))
      rwa [IsSeparable, ← minpoly.algHom_eq K₀'.val Subtype.val_injective]⟩
    have : Normal K K₀' := IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ by
      let F : IntermediateField K (AlgebraicClosure K) :=
        { carrier := {x | σ x ∈ K₀'}
          algebraMap_mem' := fun c ↦ by
            change σ _ ∈ K₀'; rw [σ.commutes]; exact K₀'.algebraMap_mem c
          add_mem' := fun ha hb ↦ by
            change σ _ ∈ K₀'; rw [map_add]; exact K₀'.add_mem ha hb
          mul_mem' := fun ha hb ↦ by
            change σ _ ∈ K₀'; rw [map_mul]; exact K₀'.mul_mem ha hb
          inv_mem' := fun _ ha ↦ by
            change σ _ ∈ K₀'; rw [map_inv₀]; exact K₀'.inv_mem ha }
      have hle : K₀' ≤ F := IntermediateField.adjoin_le_iff.mpr <| by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨r, hr⟩ := exists_eq_apply_of_normal φ hφ σ ⟨a, ha⟩
        change σ (φ a) ∈ K₀'; rw [← hr]; exact IntermediateField.subset_adjoin K _ ⟨r.1, r.2, rfl⟩
      rintro _ ⟨x, hx, rfl⟩; exact hle hx
    exact ⟨⟩
  have hK₀'_fin : FiniteDimensional K K₀' := by
    let B₀ := Module.finBasis k k₀
    let s : Finset (AlgebraicClosure K) := Finset.univ.image fun i ↦ φ (B₀ i).1
    have hle : K₀' ≤ IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) :=
      IntermediateField.adjoin_le_iff.mpr <| by
        rintro _ ⟨x, hx, rfl⟩
        have h := congrArg k₀.val (B₀.sum_repr ⟨x, hx⟩).symm; rw [map_sum] at h
        have hφx : φ x = ∑ i,
            algebraMap K _ (algebraMap k K (B₀.repr ⟨x, hx⟩ i)) * φ (B₀ i).1 := by
          refine ((congrArg φ h).trans (map_sum φ _ _)).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [AlgHom.map_smul_of_tower, Algebra.smul_def, map_mul φ,
            ← RingHom.comp_apply, hφ, RingHom.comp_apply]; rfl
        rw [hφx]
        exact sum_mem fun i _ ↦ (IntermediateField.adjoin K _).mul_mem
          ((IntermediateField.adjoin K _).algebraMap_mem _)
          (IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have : FiniteDimensional K (IntermediateField.adjoin K (s : Set (AlgebraicClosure K))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
    exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have h0' : FieldTheory.Condition12_9 p L K₀' := condition12_9_of_le h0 hK₀_le hK₀'_Kr hsep
    ((isPurelyWild_iff_inf_absoluteRamificationField_eq_bot (K := K)).mp hL.1)
  have hex : ∀ (σ : K₀' ≃ₐ[K] K₀') (a : k₀),
      ∃ r : k₀, φ r.1 = (σ ⟨φ a.1, IntermediateField.subset_adjoin K _ ⟨a.1, a.2, rfl⟩⟩).1 := by
    intro σ a
    let fL := (K₀'.val.comp σ.toAlgHom).liftNormal (AlgebraicClosure K)
    let σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
      AlgEquiv.ofBijective fL (fL.normal_bijective K (AlgebraicClosure K) (AlgebraicClosure K))
    obtain ⟨r, hr⟩ := exists_eq_apply_of_normal φ hφ σ' a
    refine ⟨r, hr.trans ?_⟩
    simpa [σ', fL] using AlgHom.liftNormal_commutes (K₀'.val.comp σ.toAlgHom) (AlgebraicClosure K)
      ⟨φ a.1, IntermediateField.subset_adjoin K _ ⟨a.1, a.2, rfl⟩⟩
  let res : (K₀' ≃ₐ[K] K₀') →* (k₀ ≃ₐ[k] k₀) :=
    { toFun := fun σ ↦
        let f : k₀ →ₐ[k] k₀ :=
          { toFun := fun a ↦ (hex σ a).choose
            map_one' := Subtype.ext <| φ.injective <| by
              rw [(hex σ 1).choose_spec]
              have h1 : (⟨φ (1 : k₀).1,
                  IntermediateField.subset_adjoin K _ ⟨1, k₀.one_mem, rfl⟩⟩ : K₀') = 1 :=
                Subtype.ext (map_one φ)
              rw [h1, map_one]; exact (map_one φ).symm
            map_mul' := fun a b ↦ Subtype.ext <| φ.injective <| by
              rw [(hex σ (a * b)).choose_spec]
              have hm : (⟨φ (a * b).1,
                  IntermediateField.subset_adjoin K _ ⟨(a * b).1, (a * b).2, rfl⟩⟩ : K₀') =
                  ⟨φ a.1, IntermediateField.subset_adjoin K _ ⟨a.1, a.2, rfl⟩⟩ *
                  ⟨φ b.1, IntermediateField.subset_adjoin K _ ⟨b.1, b.2, rfl⟩⟩ :=
                Subtype.ext (map_mul φ a.1 b.1)
              rw [hm, map_mul]
              exact (congrArg₂ (· * ·) (hex σ a).choose_spec (hex σ b).choose_spec).symm.trans
                (map_mul φ (hex σ a).choose.1 (hex σ b).choose.1).symm
            map_zero' := Subtype.ext <| φ.injective <| by
              rw [(hex σ 0).choose_spec]
              have hz : (⟨φ (0 : k₀).1,
                  IntermediateField.subset_adjoin K _ ⟨0, k₀.zero_mem, rfl⟩⟩ : K₀') = 0 :=
                Subtype.ext (map_zero φ)
              rw [hz, map_zero]; exact (map_zero φ).symm
            map_add' := fun a b ↦ Subtype.ext <| φ.injective <| by
              rw [(hex σ (a + b)).choose_spec]
              have ha : (⟨φ (a + b).1,
                  IntermediateField.subset_adjoin K _ ⟨(a + b).1, (a + b).2, rfl⟩⟩ : K₀') =
                  ⟨φ a.1, IntermediateField.subset_adjoin K _ ⟨a.1, a.2, rfl⟩⟩ +
                  ⟨φ b.1, IntermediateField.subset_adjoin K _ ⟨b.1, b.2, rfl⟩⟩ :=
                Subtype.ext (map_add φ a.1 b.1)
              rw [ha, map_add]
              exact (congrArg₂ (· + ·) (hex σ a).choose_spec (hex σ b).choose_spec).symm.trans
                (map_add φ (hex σ a).choose.1 (hex σ b).choose.1).symm
            commutes' := fun c ↦ Subtype.ext <| φ.injective <| by
              rw [(hex σ (algebraMap k k₀ c)).choose_spec]
              have hc : (⟨φ (algebraMap k _ c),
                  IntermediateField.subset_adjoin K _ ⟨_, (algebraMap k k₀ c).2, rfl⟩⟩ : K₀') =
                  algebraMap K K₀' (algebraMap k K c) := Subtype.ext (RingHom.congr_fun hφ c)
              change (σ ⟨φ (algebraMap k _ c), _⟩).1 = φ (algebraMap k _ c)
              rw [hc, σ.commutes]; exact (RingHom.congr_fun hφ c).symm }
        AlgEquiv.ofBijective f (f.normal_bijective k k₀ k₀)
      map_one' := AlgEquiv.ext fun a ↦ Subtype.ext <| φ.injective (hex 1 a).choose_spec
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun a ↦ Subtype.ext <| φ.injective <| by
        change φ (hex (σ₁ * σ₂) a).choose.1 = φ (hex σ₁ (hex σ₂ a).choose).choose.1
        rw [(hex (σ₁ * σ₂) a).choose_spec, (hex σ₁ _).choose_spec]
        exact congrArg (fun z : K₀' ↦ (σ₁ z).1) (Subtype.ext (hex σ₂ a).choose_spec.symm) }
  have hres_app : ∀ (σ : K₀' ≃ₐ[K] K₀') (a : k₀),
      φ (res σ a).1 = (σ ⟨φ a.1, IntermediateField.subset_adjoin K _ ⟨a.1, a.2, rfl⟩⟩).1 :=
    fun σ a ↦ (hex σ a).choose_spec
  have hres_inj : Function.Injective res := fun σ₁ σ₂ h12 ↦ by
    suffices h1 : ∀ σ : K₀' ≃ₐ[K] K₀', res σ = 1 → σ = 1 from
      inv_mul_eq_one.mp (h1 (σ₁⁻¹ * σ₂) (by rw [map_mul, map_inv, h12, inv_mul_cancel]))
    intro σ hσ
    let F : IntermediateField K (AlgebraicClosure K) :=
      { carrier := {x | ∃ hx : x ∈ K₀', (σ ⟨x, hx⟩).1 = x}
        algebraMap_mem' := fun a ↦ ⟨K₀'.algebraMap_mem a, congrArg Subtype.val (σ.commutes a)⟩
        add_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨K₀'.add_mem hx hy, by
          change (σ (⟨_, hx⟩ + ⟨_, hy⟩)).1 = _; rw [map_add]; exact congrArg₂ (· + ·) hfx hfy⟩
        mul_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨K₀'.mul_mem hx hy, by
          change (σ (⟨_, hx⟩ * ⟨_, hy⟩)).1 = _; rw [map_mul]; exact congrArg₂ (· * ·) hfx hfy⟩
        inv_mem' := fun _ ⟨hx, hfx⟩ ↦ ⟨K₀'.inv_mem hx, by
          change (σ ⟨_, hx⟩⁻¹).1 = _; rw [map_inv₀]; exact congrArg Inv.inv hfx⟩ }
    have hK₀'F : K₀' ≤ F := IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨IntermediateField.subset_adjoin K _ ⟨a, ha, rfl⟩,
        (hres_app σ ⟨a, ha⟩).symm.trans (congrArg (fun ρ : k₀ ≃ₐ[k] k₀ ↦ φ (ρ ⟨a, ha⟩).1) hσ)⟩
    exact AlgEquiv.ext fun x ↦ Subtype.ext (hK₀'F x.2).2
  have hres_surj : Function.Surjective res := by
    have hfix : IntermediateField.fixedField res.range = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have htop : (⟨φ x.1, IntermediateField.subset_adjoin K _ ⟨x.1, x.2, rfl⟩⟩ : K₀') ∈
          IntermediateField.fixedField (⊤ : Subgroup (K₀' ≃ₐ[K] K₀')) := fun ⟨σ, _⟩ ↦
        Subtype.ext <| (hres_app σ x).symm.trans (congrArg (fun z : k₀ ↦ φ z.1)
          (hx ⟨res σ, ⟨σ, rfl⟩⟩))
      rw [IsGalois.fixedField_top] at htop
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp htop
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
        (mem_bot_of_φ_mem_K himm φ hφ (hk₀_Kr x.2) (congrArg Subtype.val hy).symm)
      exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩
    have htop : res.range = ⊤ := by
      have h := IntermediateField.fixingSubgroup_fixedField res.range
      rw [hfix, IntermediateField.fixingSubgroup_bot] at h; exact h.symm
    intro ρ
    have hmem : ρ ∈ res.range := htop.symm ▸ Subgroup.mem_top ρ
    exact hmem
  let eRes : (K₀' ≃ₐ[K] K₀') ≃ (k₀ ≃ₐ[k] k₀) := Equiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let b₀_raw : k₀ := IsGalois.normalBasis k k₀ 1
  obtain ⟨d, hd0, hdb₀⟩ := exists_nonzero_mul_mem_integer (K := k) (b₀_raw : AlgebraicClosure k)
  let b₀ : k₀ := d • b₀_raw
  have hb₀_int : ∀ ρ : k₀ ≃ₐ[k] k₀,
      letI := absoluteValuativeRel k; (ρ b₀ : AlgebraicClosure k) ∈ 𝒪[AlgebraicClosure k] := by
    intro ρ; refine mem_integer_algEquiv_of_isHenselian ρ ?_
    let := absoluteValuativeRel k
    rw [show (b₀ : AlgebraicClosure k) = d • (b₀_raw : AlgebraicClosure k) from rfl,
      Algebra.smul_def]
    exact hdb₀
  let b : K₀' := ⟨φ b₀.1, IntermediateField.subset_adjoin K _ ⟨b₀.1, b₀.2, rfl⟩⟩
  let : Fintype (K₀' ≃ₐ[K] K₀') := AlgEquiv.fintype K K₀'
  let : Fintype (k₀ ≃ₐ[k] k₀) := AlgEquiv.fintype k k₀
  have hspan_K₀' : ∀ y : K₀', ∃ f : (K₀' ≃ₐ[K] K₀') → K, y = ∑ σ, f σ • σ b := fun y ↦ by
    have hmem : y.1 ∈ Submodule.span K
        (Set.range fun σ : K₀' ≃ₐ[K] K₀' ↦ (σ b : AlgebraicClosure K)) := by
      refine (Submodule.span_le.mpr ?_) (adjoin_image_le_span φ k₀ y.2)
      rintro _ ⟨a, ha, rfl⟩
      let B := IsGalois.normalBasis k k₀
      have ha' : (⟨a, ha⟩ : k₀) = ∑ ρ : k₀ ≃ₐ[k] k₀, (d⁻¹ * B.repr ⟨a, ha⟩ ρ) • ρ b₀ := by
        refine (B.sum_repr ⟨a, ha⟩).symm.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
        rw [show B ρ = ρ b₀_raw from IsGalois.normalBasis_apply ρ,
          show ρ b₀ = d • ρ b₀_raw from map_smul ρ d b₀_raw, smul_smul,
          mul_assoc, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
      have hφa : φ a = ∑ σ : K₀' ≃ₐ[K] K₀',
          algebraMap k K (d⁻¹ * B.repr ⟨a, ha⟩ (eRes σ)) • (σ b : AlgebraicClosure K) := by
        have h1 := congrArg k₀.val ha'
        rw [map_sum] at h1
        simp only [IntermediateField.coe_val, Algebra.smul_def, IntermediateField.coe_mul] at h1
        have hφa' : φ a = ∑ ρ : k₀ ≃ₐ[k] k₀,
            φ (algebraMap k (AlgebraicClosure k) (d⁻¹ * B.repr ⟨a, ha⟩ ρ) * (ρ b₀).1) := by
          exact (congrArg φ h1).trans (map_sum φ _ _)
        rw [hφa']; refine (Fintype.sum_equiv eRes _ _ fun σ ↦ ?_).symm
        rw [Algebra.smul_def, map_mul φ, ← RingHom.comp_apply, ← hφ, RingHom.comp_apply]
        exact congrArg (_ * ·) (hres_app σ b₀).symm
      rw [hφa]; exact sum_mem fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    have hex_f : ∀ z ∈ Submodule.span K
        (Set.range fun σ : K₀' ≃ₐ[K] K₀' ↦ (σ b : AlgebraicClosure K)),
        ∃ f : (K₀' ≃ₐ[K] K₀') → K, ∑ σ, f σ • (σ b : AlgebraicClosure K) = z := by
      intro z hz; induction hz using Submodule.span_induction with
      | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨fun τ ↦ if τ = σ then 1 else 0, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨f₁, h₁⟩ := ih₁; obtain ⟨f₂, h₂⟩ := ih₂
        exact ⟨f₁ + f₂, by simp [add_smul, Finset.sum_add_distrib, h₁, h₂]⟩
      | smul c _ _ ih =>
        obtain ⟨f, hf⟩ := ih
        exact ⟨fun σ ↦ c * f σ, by simp [mul_smul, ← Finset.smul_sum, hf]⟩
    obtain ⟨f, hf⟩ := hex_f y.1 hmem
    refine ⟨f, Subtype.ext ?_⟩
    rw [← hf]
    have h := map_sum K₀'.val (fun σ ↦ f σ • σ b) Finset.univ
    simp only [map_smul, IntermediateField.coe_val] at h
    exact h.symm
  have hb : LinearIndependent K (fun σ : K₀' ≃ₐ[K] K₀' ↦ σ b) := by
    have hcard : Fintype.card (K₀' ≃ₐ[K] K₀') = Module.finrank K K₀' :=
      Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank K K₀')
    let e : (K₀' ≃ₐ[K] K₀') ≃ Fin (Module.finrank K K₀') :=
      (Fintype.equivFin _).trans (finCongr hcard)
    let B := Module.finBasis K K₀'; let T : K₀' →ₗ[K] K₀' := B.constr K fun i ↦ e.symm i b
    have hT_surj : Function.Surjective T := fun y ↦ by
      obtain ⟨f, hf⟩ := hspan_K₀' y; refine ⟨∑ σ, f σ • B (e σ), ?_⟩
      rw [map_sum, hf]; exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [map_smul, Module.Basis.constr_basis, Equiv.symm_apply_apply]
    have hT_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hT_surj
    refine Fintype.linearIndependent_iff.mpr fun g hg σ ↦ ?_
    have h0 : ∑ τ, g τ • B (e τ) = 0 := hT_inj <| by
      rw [map_sum, map_zero, ← hg]; exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [map_smul, Module.Basis.constr_basis, Equiv.symm_apply_apply]
    exact Fintype.linearIndependent_iff.mp (B.linearIndependent.comp e e.injective) g h0 σ
  obtain ⟨A_K, ϑ, c, hA_K, hadj, haeval, hmin, hcoeff⟩ := FieldTheory.lemma12_30_31 h0' hL.2 b hb
  let := absoluteValuativeRel k
  let R : Subring (AlgebraicClosure K) :=
    (k₀.toSubfield.toSubring ⊓ 𝒪[AlgebraicClosure k]).map φ
  have hsubR : Subring.closure
      (Set.range (fun σ : K₀' ≃ₐ[K] K₀' ↦ (σ b : AlgebraicClosure K))) ≤ R :=
    Subring.closure_le.mpr fun _ ⟨σ, h⟩ ↦ h ▸ ⟨(res σ b₀).1, ⟨(res σ b₀).2, hb₀_int (res σ)⟩,
      hres_app σ b₀⟩
  have hdesc : ∀ i : ℕ, ∃ a : k, a ∈ 𝒪[k] ∧ algebraMap k K a = A_K.coeff i := fun i ↦ by
    obtain ⟨x, ⟨hx_k₀, hx_int⟩, hx_eq⟩ := hsubR (hcoeff i)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
      (mem_bot_of_φ_mem_K himm φ hφ (hk₀_Kr hx_k₀) hx_eq)
    refine ⟨a, mem_integer_of_algebraMap_mem (ha.symm ▸ hx_int),
      (algebraMap K (AlgebraicClosure K)).injective ?_⟩
    rw [← RingHom.comp_apply, ← hφ, RingHom.comp_apply, ha, hx_eq]
  let A : k[X] := ∑ i ∈ A_K.support, Polynomial.monomial i (hdesc i).choose
  have hA_coeff : ∀ i, A.coeff i = if i ∈ A_K.support then (hdesc i).choose else 0 := fun i ↦ by
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hA_map : A.map (algebraMap k K) = A_K := Polynomial.ext fun i ↦ by
    rw [Polynomial.coeff_map, hA_coeff i]; split_ifs with hi
    · exact (hdesc i).choose_spec.2
    · rw [map_zero]; exact (not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hi)).symm
  have hA_int : ∀ i, A.coeff i ∈ 𝒪[k] := fun i ↦ by
    rw [hA_coeff i]; split_ifs
    · exact (hdesc i).choose_spec.1
    · exact zero_mem 𝒪[k]
  have hA_add : FieldTheory.IsMonicAdditivePoly p A := by
    refine ⟨?_, fun n hn ↦ hA_K.2.1 n ?_, (algebraMap k K).injective <| by
      rw [← Polynomial.coeff_map, hA_map, hA_K.2.2, map_zero]⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hnd : A.natDegree = A_K.natDegree := by
        rw [← hA_map, Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
      exact (algebraMap k K).injective <| by
        rw [← Polynomial.coeff_map, hA_map, hnd, map_one]; exact hA_K.1
    · rw [Polynomial.mem_support_iff] at hn ⊢; rw [← hA_map, Polynomial.coeff_map]
      exact fun h0 ↦ hn ((algebraMap k K).injective (h0.trans (map_zero _).symm))
  exact ⟨A, ϑ, c, hA_add, hA_int, hadj, hA_map.symm ▸ haeval, hA_map.symm ▸ hmin⟩


end ValuativeRel
