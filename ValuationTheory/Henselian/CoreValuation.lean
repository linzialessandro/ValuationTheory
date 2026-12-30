/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.CoreValuationHelpers

/-!
# Core valuation: Kuhlmann Lemmas 9.47–9.48

Formalizes **Kuhlmann, §9.14, Lemmas 9.47 and 9.48**: comparability of core valuations of two
henselian valuations on a field (`lemma9_47`), and henselianity of the restriction of the core
valuation to a subfield of a normal algebraic extension (`lemma9_48`).

Note that `coreValuativeRel` matches Kuhlmann's `v_c` literally on henselian fields (where
`K^h = K`); for a general valued field `K`, the core valuation is obtained by restricting from
`K^h`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemmas 9.47–9.48.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

/-! ### Kuhlmann, §9.14, Lemma 9.47 -/

/-- **Kuhlmann, §9.14, Lemma 9.47**: the core valuations of any two henselian valuations on a
field `K` are comparable. -/
theorem lemma9_47 {K : Type u} [Field K] {v₁ v₂ : ValuativeRel K}
    (h₁ : @IsHenselian K _ v₁) (h₂ : @IsHenselian K _ v₂) :
    IsComparable (coreValuativeRel v₁) (coreValuativeRel v₂) := by
  by_contra hinc
  let w₁ := coreValuativeRel v₁; let w₂ := coreValuativeRel v₂
  have hsep : letI := finestCommonCoarsening w₁ w₂; IsSepClosed 𝓀[K] :=
    corollary9_45 hinc
      (@isHenselian_of_isCoarsening K _ v₁ h₁ w₁ (isCoarsening_coreValuativeRel v₁))
      (@isHenselian_of_isCoarsening K _ v₂ h₂ w₂ (isCoarsening_coreValuativeRel v₂))
  have heq : finestCommonCoarsening w₁ w₂ = w₁ := isCoarsening_antisymm
    (coreValuativeRel_isCoarsening_of_isSepClosed (isCoarsening_trans
      (isCoarsening_coreValuativeRel v₁) (isCoarsening_finestCommonCoarsening_left w₁ w₂)) hsep)
    (isCoarsening_finestCommonCoarsening_left w₁ w₂)
  exact hinc (Or.inr (by
    change IsCoarsening w₂ w₁
    rw [← heq]
    exact isCoarsening_finestCommonCoarsening_right w₁ w₂))

/-! ### Helper lemmas for Lemma 9.48 -/

private def integerEquivOfComap {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; 𝒪[L]) ≃+* (letI := w; 𝒪[L]) where
  toFun x := ⟨e x.1, (mem_integer_iff_vle_one w (e x.1)).mpr <| by
    have h := (@comap_vle_iff L L _ _ w e.toRingHom x.1 1).mp
      ((mem_integer_iff_vle_one (@ValuativeRel.comap L L _ _ w e.toRingHom) x.1).mp x.2)
    rwa [map_one] at h⟩
  invFun y := ⟨e.symm y.1,
    (mem_integer_iff_vle_one (@ValuativeRel.comap L L _ _ w e.toRingHom) (e.symm y.1)).mpr <|
      (@comap_vle_iff L L _ _ w e.toRingHom (e.symm y.1) 1).mpr (by
        change w.vle (e (e.symm y.1)) (e 1)
        rw [e.apply_symm_apply, map_one]
        exact (mem_integer_iff_vle_one w y.1).mp y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

private lemma ringEquiv_mem_maximalIdeal_iff {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (x : R) :
    e x ∈ IsLocalRing.maximalIdeal S ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    _root_.mem_nonunits_iff, _root_.mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ e.symm_apply_apply x ▸ hu.map e.symm.toRingHom,
    fun hu ↦ hu.map e.toRingHom⟩

private def residueEquivOfComap {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; 𝓀[L]) ≃+* (letI := w; 𝓀[L]) :=
  let we := @ValuativeRel.comap L L _ _ w e.toRingHom
  let Ow := (letI := w; 𝒪[L])
  let Owe := (letI := we; 𝒪[L])
  let φ : Owe ≃+* Ow := integerEquivOfComap w e
  let resW : Ow →+* (letI := w; 𝓀[L]) := (letI := w; IsLocalRing.residue 𝒪[L])
  let π : Owe →+* (letI := w; 𝓀[L]) := resW.comp φ.toRingHom
  have hker : RingHom.ker π = IsLocalRing.maximalIdeal Owe := by
    ext x
    change resW (φ x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal Owe
    rw [IsLocalRing.residue_eq_zero_iff (φ x)]
    exact ringEquiv_mem_maximalIdeal_iff φ x
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((@IsLocalRing.residue_surjective Ow _ _).comp φ.surjective))

private lemma isCoarsening_comap_iff {L : Type u} [Field L] (v w : ValuativeRel L) (e : L ≃+* L) :
    IsCoarsening (@ValuativeRel.comap L L _ _ v e.toRingHom)
      (@ValuativeRel.comap L L _ _ w e.toRingHom) ↔ IsCoarsening v w := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ (@comap_vle_iff L L _ _ w e.toRingHom _ _).mpr
    (h _ _ ((@comap_vle_iff L L _ _ v e.toRingHom _ _).mp hxy))⟩
  have h1 : (@ValuativeRel.comap L L _ _ v e.toRingHom).vle (e.symm x) (e.symm y) :=
    (@comap_vle_iff L L _ _ v e.toRingHom _ _).mpr (by simpa using hxy)
  simpa using (@comap_vle_iff L L _ _ w e.toRingHom _ _).mp (h _ _ h1)

private lemma comap_ringEquiv_symm {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    @ValuativeRel.comap L L _ _ (@ValuativeRel.comap L L _ _ w e.symm.toRingHom) e.toRingHom =
      w := by
  rw [@comap_comap L L L _ _ _ w e.symm.toRingHom e.toRingHom,
    show e.symm.toRingHom.comp e.toRingHom = RingHom.id L from RingHom.ext e.symm_apply_apply,
    @comap_id L _ w]

private lemma coreValuativeRel_comap {L : Type u} [Field L] (v : ValuativeRel L) (e : L ≃+* L) :
    coreValuativeRel (@ValuativeRel.comap L L _ _ v e.toRingHom) =
      @ValuativeRel.comap L L _ _ (coreValuativeRel v) e.toRingHom := by
  let ve := @ValuativeRel.comap L L _ _ v e.toRingHom
  refine isCoarsening_antisymm ?_ ?_
  · refine coarseningInf_isCoarsening ve (coreFamily ve) (fun _ hw ↦ hw.1)
      ⟨ve, isCoarsening_refl ve, Or.inl rfl⟩ fun w hw ↦ ?_
    let w' := @ValuativeRel.comap L L _ _ w e.symm.toRingHom
    have hw'_eq : @ValuativeRel.comap L L _ _ w' e.toRingHom = w := comap_ringEquiv_symm w e
    have hw'_mem : w' ∈ coreFamily v := by
      refine ⟨(isCoarsening_comap_iff v w' e).mp (hw'_eq.symm ▸ hw.1), ?_⟩
      rcases hw.2 with rfl | hsep
      · exact Or.inl (by
          change @ValuativeRel.comap L L _ _
            (@ValuativeRel.comap L L _ _ v e.toRingHom) e.symm.toRingHom = v
          rw [@comap_comap L L L _ _ _ v e.toRingHom e.symm.toRingHom,
            show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
              RingHom.ext e.apply_symm_apply,
            @comap_id L _ v])
      · exact Or.inr (@isSepClosed_of_ringEquiv _ _ _ _ (residueEquivOfComap w e.symm).symm hsep)
    rw [← hw'_eq, isCoarsening_comap_iff]
    exact isCoarsening_coarseningInf v (coreFamily v) (fun _ h ↦ h.1)
      ⟨v, isCoarsening_refl v, Or.inl rfl⟩ w' hw'_mem
  · have hstep : IsCoarsening (coreValuativeRel v)
        (@ValuativeRel.comap L L _ _ (coreValuativeRel ve) e.symm.toRingHom) := by
      refine coarseningInf_isCoarsening v (coreFamily v) (fun _ hw ↦ hw.1)
        ⟨v, isCoarsening_refl v, Or.inl rfl⟩ fun w hw ↦ ?_
      rw [← isCoarsening_comap_iff w _ e, comap_ringEquiv_symm]
      refine isCoarsening_coarseningInf ve (coreFamily ve) (fun _ h ↦ h.1)
        ⟨ve, isCoarsening_refl ve, Or.inl rfl⟩ _ ⟨(isCoarsening_comap_iff v w e).mpr hw.1, ?_⟩
      rcases hw.2 with rfl | hsep
      · exact Or.inl rfl
      · exact Or.inr (@isSepClosed_of_ringEquiv _ _ _ _ (residueEquivOfComap w e).symm hsep)
    have h2 := (isCoarsening_comap_iff _ _ e).mpr hstep
    rwa [comap_ringEquiv_symm] at h2

/-! ### Kuhlmann, §9.14, Lemma 9.48 -/

/-- **Kuhlmann, §9.14, Lemma 9.48**: if `(L|K, v)` is a normal algebraic extension with `(L, v)`
henselian, then the restriction of the core valuation `coreValuativeRel v` to `K` is henselian. -/
theorem lemma9_48 {K L : Type u} [Field K] [Field L] [Algebra K L] [Normal K L]
    {v : ValuativeRel L} (hv : @IsHenselian L _ v) :
    @IsHenselian K _ (@ValuativeRel.comap K L _ _ (coreValuativeRel v) (algebraMap K L)) := by
  let vc := coreValuativeRel v; let wK := @ValuativeRel.comap K L _ _ vc (algebraMap K L)
  have hvc_mem : vc ∈ @extensions K L _ _ _ wK := by
    let := vc; exact ValuativeExtension.of_comap K L
  have hvc_fixed (σ : L ≃ₐ[K] L) : @ValuativeRel.comap L L _ _ vc (σ : L →+* L) = vc := by
    have hσ_eq : (σ : L →+* L) = σ.toRingEquiv.toRingHom := by ext; rfl
    rw [hσ_eq]
    have hvσ : @IsHenselian L _ (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) :=
      (@isHenselian_and_residueEquiv_of_surj L L _ _ v
        (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) hv
        (integerEquivOfComap v σ.toRingEquiv).symm.toRingHom
        (integerEquivOfComap v σ.toRingEquiv).symm.surjective
        (fun x ↦ ringEquiv_mem_maximalIdeal_iff (integerEquivOfComap v σ.toRingEquiv).symm x)).1
    let vcσ := @ValuativeRel.comap L L _ _ vc σ.toRingEquiv.toRingHom
    have hcomp : IsComparable vc vcσ := by
      rw [show vcσ = coreValuativeRel (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) from
        (coreValuativeRel_comap v σ.toRingEquiv).symm]
      exact lemma9_47 hv hvσ
    have hvcσ_mem : vcσ ∈ @extensions K L _ _ _ wK := by
      rw [mem_extensions]; let := wK; let := vcσ; refine ⟨fun x y ↦ ?_⟩
      rw [@comap_vle_iff L L _ _ vc σ.toRingEquiv.toRingHom,
        @comap_vle_iff K L _ _ vc (algebraMap K L)]
      change vc.vle (σ (algebraMap K L x)) (σ (algebraMap K L y)) ↔
        vc.vle (algebraMap K L x) (algebraMap K L y)
      rw [σ.commutes x, σ.commutes y]
    have hB₁ := (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK vc).mp hvc_mem
    have hB₂ := (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK vcσ).mp hvcσ_mem
    have hle {u₁ u₂ : ValuativeRel L} (h : IsCoarsening u₁ u₂) :
        valuationSubringEquiv L u₁ ≤ valuationSubringEquiv L u₂ := fun x hx ↦
      (mem_valuationSubringEquiv_iff u₂).mpr (h x 1 ((mem_valuationSubringEquiv_iff u₁).mp hx))
    refine (valuationSubringEquiv L).injective ?_
    rcases hcomp with h12 | h21
    · exact (ValuationSubring.eq_of_le_of_mem_lyingOver hB₁ hB₂ (hle h12)).symm
    · exact ValuationSubring.eq_of_le_of_mem_lyingOver hB₂ hB₁ (hle h21)
  have hsub_L : Subsingleton (@extensions K L _ _ _ wK) := by
    let := wK; refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
    obtain ⟨σ₁, hσ₁⟩ := exists_comap_eq_of_mem_extensions hvc_mem w₁.2
    obtain ⟨σ₂, hσ₂⟩ := exists_comap_eq_of_mem_extensions hvc_mem w₂.2
    rw [← hσ₁, ← hσ₂, hvc_fixed σ₁, hvc_fixed σ₂]
  let := wK
  change IsHenselian K
  rw [isHenselian_iff_subsingleton_extensions_algebraicClosure K]
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : Algebra.IsAlgebraic L (AlgebraicClosure K) :=
    ⟨fun x ↦ isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)).tower_top
        (A := L))⟩
  have hmem_L (w : extensions K (AlgebraicClosure K)) :
      w.1 ∈ @extensions L (AlgebraicClosure K) _ _ _ vc := by
    have hmem_ext :
        @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K) ∈
          extensions K L := by
      rw [mem_extensions]
      let := @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K)
      refine ⟨fun x y ↦ ?_⟩
      rw [@comap_vle_iff L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K)]
      change w.1.vle (φ (algebraMap K L x)) (φ (algebraMap K L y)) ↔ wK.vle x y
      rw [φ.commutes x, φ.commutes y]
      exact w.2.vle_iff_vle x y
    have hu_eq : @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
        (φ : L →+* AlgebraicClosure K) = vc :=
      congrArg Subtype.val (hsub_L.elim (⟨_, hmem_ext⟩ : extensions K L) ⟨vc, hvc_mem⟩)
    rw [mem_extensions]; let := vc; let := w.1; refine ⟨fun x y ↦ ?_⟩
    change w.1.vle (φ x) (φ y) ↔ vc.vle x y; rw [← hu_eq]
    exact (@comap_vle_iff L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K) x y).symm
  have hvc_hens : @IsHenselian L _ vc :=
    @isHenselian_of_isCoarsening L _ v hv vc (isCoarsening_coreValuativeRel v)
  have hsub_alg : Subsingleton (@extensions L (AlgebraicClosure K) _ _ _ vc) :=
    @IsHenselian.subsingleton_extensions L (AlgebraicClosure K) _ _ _ _ vc hvc_hens
  have h := hsub_alg.elim (⟨w₁.1, hmem_L w₁⟩ : @extensions L (AlgebraicClosure K) _ _ _ vc)
    ⟨w₂.1, hmem_L w₂⟩
  exact congrArg (fun u : @extensions L (AlgebraicClosure K) _ _ _ vc ↦ u.1) h

end ValuativeRel

end
