/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_47Residue

/-!
# Henselian-by-finite fields (Kuhlmann, §14.13, Theorem 14.47 & Corollary 14.48)

Formalizes **Kuhlmann, §14.13, Theorem 14.47** (`isDefectless_henselization_of_mem_extensions`,
`isAlgClosed_residueField_of_between_henselianPart`,
`isRealClosed_residueField_iff_isCoarsening_core`, `theorem14_47`) and **Corollary 14.48**
(`corollary14_48`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47 & Corollary 14.48.
-/

@[expose] public section
noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Main theorems (Kuhlmann, §14.13, Theorem 14.47 & Corollary 14.48) -/

/-- For a henselian-by-finite valued field `(K, v)`, every extension `u` of `v` to
`Henselization K` makes `(Henselization K, u)` defectless
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem isDefectless_henselization_of_mem_extensions {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) (u : extensions K (Henselization K)) :
    @IsDefectless (Henselization K) _ u.1 := by
  let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
  have : FiniteDimensional K Kh := finiteDimensional_henselization_of_isHenselianByFinite h
  have : Algebra.IsAlgebraic K Kh := Algebra.IsAlgebraic.of_finite K Kh
  have hfin2 : Module.finrank K Kh = 2 := (henselization_eq_adjoin_sqrt_neg_one h).1
  have : Normal K Kh := {
    splits' := fun x ↦ by
      obtain hlt | heq := le_iff_lt_or_eq.mp (hfin2 ▸ minpoly.natDegree_le x)
      · exact Polynomial.Splits.of_natDegree_le_one <|
          Polynomial.natDegree_map_le.trans (by rwa [Nat.le_iff_lt_add_one])
      · exact Polynomial.Splits.of_natDegree_eq_two ((Polynomial.natDegree_map _).trans heq)
          ((Polynomial.eval_map_algebraMap _ _).trans (minpoly.aeval K x)) }
  obtain ⟨-, -, vhKh, hvKh_vhKh, halgKh, hczKh, -⟩ := isRealClosed_and_isAlgClosed_henselianPart h
  obtain ⟨σ, hσ⟩ := exists_comap_eq_of_mem_extensions
    ((@mem_extensions K Kh _ _ _ v vKh).mpr inferInstance) u.2
  have hu_hens : @IsHenselian Kh _ u.1 :=
    hσ ▸ t1447_isHenselian_comap_ringEquiv (inferInstance : @IsHenselian Kh _ vKh) σ.toRingEquiv
  have hvh_fix : @ValuativeRel.comap Kh Kh _ _ vhKh.1 σ.toRingHom = vhKh.1 := by
    have hmem : @ValuativeRel.comap Kh Kh _ _ vhKh.1 σ.toRingHom ∈
        @extensions K Kh _ _ _ (henselianPart v) := by
      let := henselianPart v; let := @ValuativeRel.comap Kh Kh _ _ vhKh.1 σ.toRingHom
      refine ⟨fun x y ↦ ?_⟩; rw [@comap_vle_iff Kh Kh _ _ vhKh.1 σ.toRingHom]
      change vhKh.1.vle (σ (algebraMap K Kh x)) (σ (algebraMap K Kh y)) ↔ _
      rw [σ.commutes x, σ.commutes y]; let := vhKh.1; exact vhKh.2.vle_iff_vle x y
    exact congrArg Subtype.val (@Subsingleton.elim _ (@IsHenselian.subsingleton_extensions K Kh
      _ _ _ _ (henselianPart v) (isHenselian_henselianPart v)) ⟨_, hmem⟩ vhKh)
  have hu_vh : u.1.IsCoarsening vhKh.1 := fun x y hxy ↦ by
    have hσ' : @ValuativeRel.comap Kh Kh _ _ vKh σ.toRingHom = u.1 := hσ
    have h1 : (@ValuativeRel.comap Kh Kh _ _ vKh σ.toRingHom).vle x y := hσ'.symm ▸ hxy
    have h2 : vKh.vle (σ x) (σ y) := (@comap_vle_iff Kh Kh _ _ vKh σ.toRingHom x y).mp h1
    have h3 : (@ValuativeRel.comap Kh Kh _ _ vhKh.1 σ.toRingHom).vle x y :=
      (@comap_vle_iff Kh Kh _ _ vhKh.1 σ.toRingHom x y).mpr (hvKh_vhKh _ _ h2)
    exact hvh_fix ▸ h3
  exact @isDefectless_of_isCoarsening_of_isAlgClosed_residueField Kh _ u.1 hu_hens vhKh.1 hu_vh
    halgKh hczKh

/-- For a henselian-by-finite valued field `(K, v)`, every coarsening `w` of `v` that strictly
refines `henselianPart v` has algebraically closed residue field
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem isAlgClosed_residueField_of_between_henselianPart {K : Type u} [Field K]
    [v : ValuativeRel K] (h : IsHenselianByFinite K) {w : ValuativeRel K}
    (hvw : v.IsCoarsening w) (hwvh : w.IsCoarsening (henselianPart v))
    (hne : w ≠ henselianPart v) : IsAlgClosed (letI := w; 𝓀[K]) := by
  let := v
  let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
  have : FiniteDimensional K Kh := finiteDimensional_henselization_of_isHenselianByFinite h
  have hfin2 : Module.finrank K Kh = 2 := (henselization_eq_adjoin_sqrt_neg_one h).1
  obtain ⟨-, -, vhKh, -, halgKh, -, -⟩ := isRealClosed_and_isAlgClosed_henselianPart h
  obtain ⟨wKh, hvKh_wKh, hwKh_ext⟩ := exists_isCoarsening_mem_extensions hvw
    ((@mem_extensions K Kh _ _ _ v vKh).mpr inferInstance)
  have hwKh_hens : @IsHenselian Kh _ wKh :=
    @isHenselian_of_isCoarsening Kh _ vKh inferInstance wKh hvKh_wKh
  have hnot_sub : ¬ Subsingleton (@extensions K Kh _ _ _ w) := fun hsub ↦ hne <|
    isCoarsening_antisymm hwvh (coarseningSup_isCoarsening v (uniqExtFamily K Kh v) (fun _ h ↦ h.1)
      ⟨_, trivialValuativeRel_mem_uniqExtFamily K Kh v⟩ w ⟨hvw, hsub⟩)
  have hf1 : @ValuativeExtension.inertiaDeg K Kh _ _ w wKh _ hwKh_ext = 1 := by
    let := w; have : Nontrivial (extensions K Kh) := not_subsingleton_iff_nontrivial.mp hnot_sub
    let : Fintype (extensions K Kh) := Fintype.ofFinite (extensions K Kh)
    let u₁ : extensions K Kh := ⟨wKh, hwKh_ext⟩; obtain ⟨u₂, hu₂⟩ := exists_ne u₁
    have hpair : extensionRamificationIdx u₁ * extensionInertiaDeg u₁ +
        extensionRamificationIdx u₂ * extensionInertiaDeg u₂ ≤ 2 := by
      classical
      have hsum : ∑ u : extensions K Kh, extensionRamificationIdx u * extensionInertiaDeg u ≤ 2 :=
        hfin2 ▸ sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K Kh
      have hsub : ({u₁, u₂} : Finset (extensions K Kh)) ⊆ Finset.univ := Finset.subset_univ _
      calc extensionRamificationIdx u₁ * extensionInertiaDeg u₁ +
            extensionRamificationIdx u₂ * extensionInertiaDeg u₂
          = ∑ u ∈ ({u₁, u₂} : Finset _), extensionRamificationIdx u * extensionInertiaDeg u := by
            rw [Finset.sum_pair hu₂.symm]
        _ ≤ ∑ u : extensions K Kh, extensionRamificationIdx u * extensionInertiaDeg u :=
            Finset.sum_le_sum_of_subset hsub
        _ ≤ 2 := hsum
    have h2_pos := one_le_extensionRamificationIdx_mul_extensionInertiaDeg u₂
    let := wKh; have : ValuativeExtension K Kh := hwKh_ext
    have he_pos :=
      Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := Kh))
    have hf_pos := ValuativeExtension.inertiaDeg_pos (K := K) (L := Kh)
    have hf_le : ValuativeExtension.inertiaDeg K Kh ≤ 1 := (Nat.le_mul_of_pos_left _ he_pos).trans
      (by change extensionRamificationIdx u₁ * extensionInertiaDeg u₁ ≤ 1; omega)
    omega
  obtain ⟨u', hwKh_u', hu'_ext⟩ := exists_isCoarsening_mem_extensions hwvh hwKh_ext
  have hu'_eq : u' = vhKh.1 := congrArg Subtype.val (@Subsingleton.elim _
    (@IsHenselian.subsingleton_extensions K Kh _ _ _ _ (henselianPart v)
      (isHenselian_henselianPart v)) ⟨u', hu'_ext⟩ vhKh)
  obtain ⟨r, ⟨eRes2⟩⟩ := t1447_exists_residueEquiv_coarsening (hu'_eq ▸ hwKh_u') hwKh_hens
  have halg_wKh : IsAlgClosed (letI := wKh; 𝓀[Kh]) :=
    @t1447_isAlgClosed_of_ringEquiv _ _ _ _ eRes2.symm
      (@isAlgClosed_residueField_of_isAlgClosed (letI := vhKh.1; 𝓀[Kh]) _ halgKh r)
  let := w; let := wKh; have : ValuativeExtension K Kh := hwKh_ext
  have : IsAlgClosed 𝓀[Kh] := halg_wKh
  exact t1447_isAlgClosed_of_ringEquiv (RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[Kh])
    ⟨(algebraMap 𝓀[K] 𝓀[Kh]).injective, ValuativeExtension.inertiaDeg_eq_one_iff.mp hf1⟩).symm

/-- For a henselian-by-finite valued field `(K, v)`, the restriction `v_c^K` of the core
valuation of `Henselization K` to `K` is a coarsening of `henselianPart v`, and a coarsening `w`
of `henselianPart v` has real closed residue field if and only if `w` refines `v_c^K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem isRealClosed_residueField_iff_isCoarsening_core {K : Type u} [Field K]
    [v : ValuativeRel K] (h : IsHenselianByFinite K) :
    let vcK := @ValuativeRel.comap K (Henselization K) _ _
      (coreValuativeRel (inferInstance : ValuativeRel (Henselization K)))
      (algebraMap K (Henselization K))
    (henselianPart v).IsCoarsening vcK ∧
      ∀ w : ValuativeRel K, (henselianPart v).IsCoarsening w →
        (IsRealClosed (letI := w; 𝓀[K]) ↔ w.IsCoarsening vcK) := by
  let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
  have : FiniteDimensional K Kh := finiteDimensional_henselization_of_isHenselianByFinite h
  obtain ⟨hfin2, iKh, hiKh2, -⟩ := henselization_eq_adjoin_sqrt_neg_one h
  obtain ⟨hrcK, -, vhKh, hvKh_vhKh, halgKh, -, -⟩ := isRealClosed_and_isAlgClosed_henselianPart h
  let vc := coreValuativeRel vKh; let vcK := @ValuativeRel.comap K Kh _ _ vc (algebraMap K Kh)
  have hvhKh_vc : vhKh.1.IsCoarsening vc := coreValuativeRel_isCoarsening_of_isSepClosed hvKh_vhKh
    (by let := vhKh.1; have : IsAlgClosed 𝓀[Kh] := halgKh; infer_instance)
  have hvh_vcK : (henselianPart v).IsCoarsening vcK := fun x y hxy ↦
    (@comap_vle_iff K Kh _ _ vc (algebraMap K Kh) x y).mpr (hvhKh_vc _ _
      ((vhKh.2 : letI := henselianPart v; letI := vhKh.1; ValuativeExtension K Kh).vle_iff_vle x y
        |>.mpr hxy))
  refine ⟨hvh_vcK, fun w hvh_w ↦ ?_⟩
  obtain ⟨wKh, hvhKh_wKh, hwKh_ext⟩ := exists_isCoarsening_mem_extensions hvh_w vhKh.2
  have hvKh_wKh : vKh.IsCoarsening wKh := isCoarsening_trans hvKh_vhKh hvhKh_wKh
  have hwKh_hens : @IsHenselian Kh _ wKh :=
    @isHenselian_of_isCoarsening Kh _ vKh inferInstance wKh hvKh_wKh
  obtain ⟨rW, ⟨eW⟩⟩ := t1447_exists_residueEquiv_coarsening hvh_w (isHenselian_henselianPart v)
  have hsemi_w : IsSemireal (letI := w; 𝓀[K]) := by
    let := w; let := rW; have : IsSemireal (letI := henselianPart v; 𝓀[K]) := hrcK.toIsSemireal
    exact isSemireal_of_isSemireal_residueField (t1447_isSemireal_of_ringEquiv eW)
  have hi_mem : letI := wKh; iKh ∈ 𝒪[Kh] := by
    let := wKh; exact t1447_mem_integer_of_sq_eq_neg_one hiKh2
  let ibar : (letI := wKh; 𝓀[Kh]) := (letI := wKh; IsLocalRing.residue 𝒪[Kh] ⟨iKh, hi_mem⟩)
  have hibar2 : ibar ^ 2 = -1 := by
    let := wKh; dsimp only [ibar]
    rw [← map_pow, show (⟨iKh, hi_mem⟩ : 𝒪[Kh]) ^ 2 = -1 from Subtype.ext hiKh2, map_neg, map_one]
  have hf_w : @ValuativeExtension.inertiaDeg K Kh _ _ w wKh _ hwKh_ext = 2 := by
    let := w; let := wKh; have : ValuativeExtension K Kh := hwKh_ext
    have hne1 : ValuativeExtension.inertiaDeg K Kh ≠ 1 := fun hf1 ↦ by
      obtain ⟨c, hc⟩ := ValuativeExtension.inertiaDeg_eq_one_iff.mp hf1 ibar
      have : IsSemireal 𝓀[K] := hsemi_w
      exact IsSemireal.not_isSumSq_neg_one 𝓀[K] <| IsSquare.isSumSq
        ⟨c, ((algebraMap 𝓀[K] 𝓀[Kh]).injective
          (by rw [map_mul, hc, ← sq, hibar2, map_neg, map_one])).symm⟩
    have he_pos :=
      Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := Kh))
    have hf_le : ValuativeExtension.inertiaDeg K Kh ≤ 2 := (Nat.le_mul_of_pos_left _ he_pos).trans
      (hfin2 ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := Kh))
    have hf_pos := ValuativeExtension.inertiaDeg_pos (K := K) (L := Kh); omega
  constructor
  · intro hrc_w
    have halg_wKh : IsAlgClosed (letI := wKh; 𝓀[Kh]) := by
      let := w; let := wKh; have : ValuativeExtension K Kh := hwKh_ext
      have : IsRealClosed 𝓀[K] := hrc_w
      exact t1447_isAlgClosed_of_isRealClosed_finrank_two hf_w hibar2
    have hwKh_vc : wKh.IsCoarsening vc := coreValuativeRel_isCoarsening_of_isSepClosed hvKh_wKh
      (by let := wKh; have : IsAlgClosed 𝓀[Kh] := halg_wKh; infer_instance)
    exact fun x y hxy ↦ (@comap_vle_iff K Kh _ _ vc (algebraMap K Kh) x y).mpr (hwKh_vc _ _
      ((hwKh_ext : letI := w; letI := wKh; ValuativeExtension K Kh).vle_iff_vle x y |>.mpr hxy))
  · intro hw_vcK
    have hvcK_hens : @IsHenselian K _ vcK :=
      @isHenselian_of_isCoarsening K _ (henselianPart v) (isHenselian_henselianPart v) vcK hvh_vcK
    obtain ⟨u', hwKh_u', hu'_ext⟩ := exists_isCoarsening_mem_extensions hw_vcK hwKh_ext
    have hu'_eq : u' = vc := congrArg Subtype.val
      (@Subsingleton.elim _ (@IsHenselian.subsingleton_extensions K Kh _ _ _ _ vcK hvcK_hens)
        ⟨u', hu'_ext⟩ ⟨vc, @ValuativeExtension.of_comap K Kh _ _ _ vc⟩)
    have hvKh_ne_vc : vKh ≠ vc := fun heq ↦ h.1 <| by
      have hvv : vKh = vhKh.1 := isCoarsening_antisymm hvKh_vhKh (heq ▸ hvhKh_vc)
      exact (by ext x y
                have h1 := (letI := v; letI := vKh;
                  (inferInstance : ValuativeExtension K Kh).vle_iff_vle x y)
                have h2 := (vhKh.2 : letI := henselianPart v; letI := vhKh.1;
                  ValuativeExtension K Kh).vle_iff_vle x y; rw [← h1, ← h2, hvv] :
        v = henselianPart v) ▸ isHenselian_henselianPart v
    have hvc_sep : letI := vc; IsSepClosed 𝓀[Kh] :=
      ((lemma9_46 (inferInstance : @IsHenselian Kh _ vKh)).1 hvKh_ne_vc).1
    obtain ⟨rC, ⟨eC⟩⟩ := t1447_exists_residueEquiv_coarsening (hu'_eq ▸ hwKh_u') hwKh_hens
    have hwKh_sep : letI := wKh; IsSepClosed 𝓀[Kh] := @isSepClosed_of_ringEquiv _ _ _ _ eC.symm
      (@isSepClosed_residueField_of_isSepClosed (letI := vc; 𝓀[Kh]) _ hvc_sep rC)
    let := w; let := wKh; have : ValuativeExtension K Kh := hwKh_ext
    have : FiniteDimensional 𝓀[K] 𝓀[Kh] := Module.finite_of_finrank_pos (by
      change 0 < ValuativeExtension.inertiaDeg K Kh; omega)
    have : IsSepClosed 𝓀[Kh] := hwKh_sep
    have : IsSemireal 𝓀[K] := hsemi_w
    exact ArtinSchreierRealClosed.isRealClosed_of_isSepClosed (L := 𝓀[Kh]) fun hsep ↦
      IsSemireal.not_isSumSq_neg_one 𝓀[K] (IsSepClosed.isSquare (-1 : 𝓀[K])).isSumSq

/-- **Kuhlmann, §14.13, Theorem 14.47**: full characterization of a henselian-by-finite valued
field `(K, v)` with henselization `Kh = Henselization K`, henselian part `vh = henselianPart v`,
and restricted core valuation `v_c^K`.

Note: the printed text says 'finest'; with `≤` meaning coarser-than, the proof gives that `v_c^K` is
the coarsest such coarsening; we state the equivalence. -/
theorem theorem14_47 {K : Type u} [Field K] [v : ValuativeRel K] (h : IsHenselianByFinite K) :
    let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
    let vh := henselianPart v
    let vcK := @ValuativeRel.comap K Kh _ _ (coreValuativeRel vKh) (algebraMap K Kh)
    (Module.finrank K Kh = 2 ∧
      ∃ i : Kh, i ^ 2 = -1 ∧ IntermediateField.adjoin K ({i} : Set Kh) = ⊤) ∧
    Nat.card (@extensions K Kh _ _ _ v) = 2 ∧
    (∀ u : @extensions K Kh _ _ _ v, @IsDefectless Kh _ u.1) ∧
    (IsRealClosed (letI := vh; 𝓀[K]) ∧ CharZero (letI := vh; 𝓀[K])) ∧
    (∃ vhKh : @extensions K Kh _ _ _ vh, vKh.IsCoarsening vhKh.1 ∧
      IsAlgClosed (letI := vhKh.1; 𝓀[Kh]) ∧ CharZero (letI := vhKh.1; 𝓀[Kh]) ∧
      @ValuativeExtension.inertiaDeg K Kh _ _ vh vhKh.1 _ vhKh.2 = 2) ∧
    (∀ w : ValuativeRel K, v.IsCoarsening w → w.IsCoarsening vh → w ≠ vh →
      IsAlgClosed (letI := w; 𝓀[K])) ∧
    (IsSemireal K ∧ ¬ ∃ (_ : LinearOrder K), IsStrictOrderedRing K ∧ IsCompatibleWithOrder v) ∧
    (vh.IsCoarsening vcK ∧ ∀ w : ValuativeRel K, vh.IsCoarsening w →
      (IsRealClosed (letI := w; 𝓀[K]) ↔ w.IsCoarsening vcK)) := by
  obtain ⟨hrcK, hczK, hvhKh⟩ := isRealClosed_and_isAlgClosed_henselianPart h
  have halg_v : IsAlgClosed (letI := v; 𝓀[K]) := isAlgClosed_residueField_of_between_henselianPart
    h (isCoarsening_refl v) (isCoarsening_henselianPart v) fun heq ↦
      h.1 (heq ▸ isHenselian_henselianPart v)
  refine ⟨henselization_eq_adjoin_sqrt_neg_one h, natCard_extensions_henselization_eq_two h,
    isDefectless_henselization_of_mem_extensions h, ⟨hrcK, hczK⟩, hvhKh,
    fun w hvw hwvh hne ↦ @isAlgClosed_residueField_of_between_henselianPart K _ v h w hvw hwvh hne,
    ⟨@isSemireal_of_isSemireal_residueField K _ (henselianPart v) hrcK.toIsSemireal,
      not_isCompatibleWithOrder_of_isAlgClosed_residueField v halg_v⟩,
    isRealClosed_residueField_iff_isCoarsening_core h⟩

/-- **Kuhlmann, §14.13, Corollary 14.48**: if `(L|K, v)` is a finite valuative extension with
`(L, vL)` henselian and `(K, v)` not henselian, then the restrictions of the core valuations of
both `Henselization K` and `L` to `K` are henselian on `K`. -/
theorem corollary14_48 {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [v : ValuativeRel K] [vL : ValuativeRel L] [hvExt : ValuativeExtension K L]
    (hnh : ¬ IsHenselian K) (hL : IsHenselian L) :
    @IsHenselian K _ (@ValuativeRel.comap K (Henselization K) _ _
      (coreValuativeRel (inferInstance : ValuativeRel (Henselization K)))
      (algebraMap K (Henselization K))) ∧
    @IsHenselian K _ (@ValuativeRel.comap K L _ _ (coreValuativeRel vL) (algebraMap K L)) := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let eLE : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := eLE.toLinearEquiv.finiteDimensional
  let vE : ValuativeRel E := @ValuativeRel.comap E L _ _ vL eLE.symm.toRingHom
  have hvE_ext : vE ∈ extensions K E := (extensionsEquivOfAlgEquiv eLE ⟨vL, hvExt⟩).2
  have hvE_hens : @IsHenselian E _ vE := t1447_isHenselian_comap_ringEquiv hL eLE.symm.toRingEquiv
  have hHBF : IsHenselianByFinite K := ⟨hnh, E, inferInstance, ⟨vE, hvE_ext⟩, hvE_hens⟩
  refine ⟨@isHenselian_of_isCoarsening K _ (henselianPart v) (isHenselian_henselianPart v) _
    (isRealClosed_residueField_iff_isCoarsening_core hHBF).1, ?_⟩
  obtain ⟨-, -, vhKh, -, halgKh, -, -⟩ := isRealClosed_and_isAlgClosed_henselianPart hHBF
  let w : extensions K (AlgebraicClosure K) := chooseExtensionToAlgClosure E ⟨vE, hvE_ext⟩
  have hwE := comap_chooseExtensionToAlgClosure E ⟨vE, hvE_ext⟩
  obtain ⟨φ', -, -⟩ := existsUnique_algHom_of_isHenselian_intermediateField
    (defaultExtension K) w E (hwE.symm ▸ hvE_hens)
  let Kh := Henselization K
  let ψ : Kh →ₐ[K] L := eLE.symm.toAlgHom.comp (φ'.comp (Henselization.equivDefault K).toAlgHom)
  let : Algebra Kh L := ψ.toRingHom.toAlgebra
  have : IsScalarTower K Kh L := .of_algebraMap_eq fun k ↦ (ψ.commutes k).symm
  have : FiniteDimensional Kh L := FiniteDimensional.right K Kh L
  obtain ⟨vhL, hvL_vhL, hvhL_ext⟩ := exists_isCoarsening_mem_extensions
    (isCoarsening_henselianPart v) ((@mem_extensions K L _ _ _ v vL).mpr hvExt)
  have hvhL_extKh : letI := vhKh.1; letI := vhL; ValuativeExtension Kh L := by
    let r : ValuativeRel Kh := @ValuativeRel.comap Kh L _ _ vhL (algebraMap Kh L)
    have hr_ext : r ∈ @extensions K Kh _ _ _ (henselianPart v) := by
      let := henselianPart v; let := r; refine ⟨fun x y ↦ ?_⟩
      rw [@comap_vle_iff Kh L _ _ vhL, ← IsScalarTower.algebraMap_apply K Kh L,
        ← IsScalarTower.algebraMap_apply K Kh L]
      let := vhL; exact (hvhL_ext : ValuativeExtension K L).vle_iff_vle x y
    rw [← (congrArg Subtype.val (@Subsingleton.elim _ (@IsHenselian.subsingleton_extensions K Kh
      _ _ _ _ (henselianPart v) (isHenselian_henselianPart v)) ⟨r, hr_ext⟩ vhKh) : r = vhKh.1)]
    let := vhL; exact ValuativeExtension.of_comap Kh L
  have hsepL : letI := vhL; IsSepClosed 𝓀[L] := by
    let := vhKh.1; let := vhL; have : ValuativeExtension Kh L := hvhL_extKh
    have : FiniteDimensional 𝓀[Kh] 𝓀[L] :=
      Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := Kh) (L := L))
    have : Algebra.IsAlgebraic 𝓀[Kh] 𝓀[L] := Algebra.IsAlgebraic.of_finite 𝓀[Kh] 𝓀[L]
    have : IsAlgClosed 𝓀[Kh] := halgKh
    have hf1 : ValuativeExtension.inertiaDeg Kh L = 1 := by
      change Module.finrank 𝓀[Kh] 𝓀[L] = 1
      rw [← IntermediateField.finrank_top' (F := 𝓀[Kh]) (E := 𝓀[L]),
        IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ⊤, IntermediateField.finrank_bot]
    have : IsAlgClosed 𝓀[L] := t1447_isAlgClosed_of_ringEquiv
      (RingEquiv.ofBijective (algebraMap 𝓀[Kh] 𝓀[L])
        ⟨(algebraMap 𝓀[Kh] 𝓀[L]).injective, ValuativeExtension.inertiaDeg_eq_one_iff.mp hf1⟩)
    infer_instance
  have hvh_vcL : (henselianPart v).IsCoarsening
      (@ValuativeRel.comap K L _ _ (coreValuativeRel vL) (algebraMap K L)) := fun x y hxy ↦
    (@comap_vle_iff K L _ _ (coreValuativeRel vL) (algebraMap K L) x y).mpr
      (coreValuativeRel_isCoarsening_of_isSepClosed hvL_vhL hsepL _ _
        ((hvhL_ext : letI := henselianPart v; letI := vhL;
          ValuativeExtension K L).vle_iff_vle x y |>.mpr hxy))
  exact @isHenselian_of_isCoarsening K _ (henselianPart v) (isHenselian_henselianPart v) _ hvh_vcL

end ValuativeRel

end
