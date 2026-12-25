/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Decomposition
public import Mathlib.FieldTheory.IsSepClosed

/-!
# The decomposition field of a valuation in a normal extension

Let `L/K` be a normal algebraic field extension (of arbitrary degree) and `B` a valuation subring
of `L` (or equivalently a `ValuativeRel L`). Following Kuhlmann (§7.1, (7.10)), the
*decomposition field* `B.decompositionField K` (and `ValuativeRel.decompositionField K`) is defined
as the fixed field of the decomposition subgroup `B.decompositionSubgroup K` inside the maximal
separable subextension `separableClosure K L` of `L/K`. When `L/K` is separable (in particular
Galois), this coincides with `IntermediateField.fixedField (B.decompositionSubgroup K)`.

This file proves closedness of the decomposition subgroup in the Krull topology (Theorem 7.2(a)),
conjugacy of decomposition groups and fields (Corollary 7.4), the Galois-correspondence identity
`Gal(L / Z) = G^d` (§7.1), and parts (a)–(d) of Lemma 7.9 in both valuation-subring and
`ValuativeRel` form. Further properties (Lemma 7.9(e)–(f) and Lemma 7.10) are in
`ValuationTheory.Henselian.DecompositionFieldProps`.

## Main definitions

* `ValuationSubring.decompositionField` : the decomposition field `(L|K, B)^d` inside
  `separableClosure K L` (Kuhlmann, §7.1, (7.10)).
* `ValuativeRel.decompositionField` : the decomposition field of `(valuation L).valuationSubring`.

## Main results

* `ValuationSubring.isClosed_decompositionSubgroup` : the decomposition subgroup is closed in the
  Krull topology (Kuhlmann, Theorem 7.2(a)).
* `ValuationSubring.decompositionSubgroup_smul`, `ValuationSubring.decompositionField_smul` :
  conjugacy of decomposition groups and fields (Kuhlmann, Corollary 7.4).
* `ValuationSubring.fixingSubgroup_decompositionField` : `Gal(L / Z) = G^d` (Kuhlmann, §7.1).
* `ValuationSubring.subsingleton_lyingOver_decompositionField`,
  `ValuativeRel.subsingleton_extensions_decompositionField` : unique extension from the
  decomposition field `Z` to `L` (Kuhlmann, Lemma 7.9(a)).
* `ValuationSubring.comap_smul_decompositionField_eq_iff`,
  `ValuationSubring.comap_smul_decompositionField_ne_of_notMem` : separation of conjugates on `Z`
  (Kuhlmann, Lemma 7.9(b), (c)).
* `ValuationSubring.subsingleton_lyingOver_iff_decompositionField_le`,
  `ValuationSubring.subsingleton_lyingOver_iff_decompositionField_eq_bot`,
  `ValuativeRel.subsingleton_extensions_iff_decompositionField_le`,
  `ValuativeRel.subsingleton_extensions_iff_decompositionField_eq_bot` :
  unique extension from `E` to `L` iff `Z ≤ E` (Kuhlmann, Lemma 7.9(d)).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1 (Theorem 7.2, (7.10)),
  §7.2 (Corollary 7.4), and §7.3 (Lemma 7.9(a)–(d)).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuationSubring

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Membership in the decomposition subgroup in terms of elementwise preservation of `B`. -/
theorem mem_decompositionSubgroup_iff_forall_mem {B : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ B.decompositionSubgroup K ↔ ∀ x : L, σ x ∈ B ↔ x ∈ B := by
  rw [decompositionSubgroup, MulAction.mem_stabilizer_iff]
  constructor
  · intro h x
    simpa [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def] using
      (SetLike.ext_iff.mp h (σ x)).symm
  · intro h
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    simpa using (h (σ.symm x)).symm

/-- The decomposition subgroup of a valuation subring in an algebraic extension is closed in the
Krull topology ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.2(a)). -/
theorem isClosed_decompositionSubgroup [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    IsClosed (B.decompositionSubgroup K : Set (L ≃ₐ[K] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro σ hσ
  have hnot : ¬ ∀ x : L, σ x ∈ B ↔ x ∈ B := by
    rwa [Set.mem_compl_iff, SetLike.mem_coe, mem_decompositionSubgroup_iff_forall_mem] at hσ
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hopen : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) :=
    stabilizer_isOpen_of_isIntegral (K := K) x
  refine mem_nhds_iff.mpr ⟨σ • (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)),
    fun τ hτ ↦ ?_, hopen.smul σ, ⟨1, Subgroup.one_mem _, by simp⟩⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hτ
  have hτx : τ x = σ x := by
    have h1 : (σ⁻¹ * τ) x = x := MulAction.mem_stabilizer_iff.mp hτ
    calc τ x = σ ((σ⁻¹ * τ) x) := by simp
      _ = σ x := by rw [h1]
  rw [Set.mem_compl_iff, SetLike.mem_coe, mem_decompositionSubgroup_iff_forall_mem]
  intro hall
  have := hall x
  rw [hτx] at this
  exact hx.elim (fun h ↦ h.2 (this.mp h.1)) (fun h ↦ h.1 (this.mpr h.2))

/-- The decomposition field `(L|K, B)^d` of a valuation subring `B` of `L` over `K`, defined as
the fixed field of `B.decompositionSubgroup K` inside `separableClosure K L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
def decompositionField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (B.decompositionSubgroup K) ⊓ separableClosure K L

theorem mem_decompositionField_iff {B : ValuationSubring L} {x : L} :
    x ∈ B.decompositionField K ↔
      (∀ σ ∈ B.decompositionSubgroup K, σ x = x) ∧ IsSeparable K x := by
  simp only [decompositionField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff,
    mem_separableClosure_iff]

theorem decompositionField_le_fixedField (B : ValuationSubring L) :
    B.decompositionField K ≤ IntermediateField.fixedField (B.decompositionSubgroup K) :=
  inf_le_left

theorem decompositionField_le_separableClosure (B : ValuationSubring L) :
    B.decompositionField K ≤ separableClosure K L :=
  inf_le_right

/-- The decomposition field is separable over `K` by construction. -/
instance instIsSeparableDecompositionField (B : ValuationSubring L) :
    Algebra.IsSeparable K (B.decompositionField K) :=
  (le_separableClosure_iff K L _).mp (decompositionField_le_separableClosure B)

/-- When `L/K` is separable (in particular Galois), the decomposition field coincides with
`IntermediateField.fixedField (B.decompositionSubgroup K)`. -/
theorem decompositionField_eq_fixedField [Algebra.IsSeparable K L] (B : ValuationSubring L) :
    B.decompositionField K = IntermediateField.fixedField (B.decompositionSubgroup K) := by
  rw [decompositionField, (separableClosure.eq_top_iff K L).mpr inferInstance, inf_top_eq]

/-- Conjugacy of decomposition subgroups
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 7.4). -/
theorem mem_decompositionSubgroup_smul_iff (ι σ : L ≃ₐ[K] L) (B : ValuationSubring L) :
    σ ∈ (ι • B).decompositionSubgroup K ↔ ι⁻¹ * σ * ι ∈ B.decompositionSubgroup K := by
  simp only [decompositionSubgroup, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    calc (ι⁻¹ * σ * ι) • B = ι⁻¹ • (σ • (ι • B)) := by simp [mul_smul]
      _ = ι⁻¹ • (ι • B) := by rw [h]
      _ = B := inv_smul_smul ι B
  · intro h
    calc σ • (ι • B) = ι • ((ι⁻¹ * σ * ι) • B) := by simp [mul_smul]
      _ = ι • B := by rw [h]

/-- Conjugacy of decomposition subgroups as a subgroup equality
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 7.4). -/
theorem decompositionSubgroup_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).decompositionSubgroup K =
      Subgroup.map (MulAut.conj ι).toMonoidHom (B.decompositionSubgroup K) := by
  ext σ
  rw [mem_decompositionSubgroup_smul_iff, Subgroup.mem_map]
  constructor
  · exact fun h ↦ ⟨ι⁻¹ * σ * ι, h, by simp [MulAut.conj_apply, mul_assoc]⟩
  · rintro ⟨τ, hτ, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hτ

/-- Conjugacy of decomposition fields
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 7.4). -/
theorem decompositionField_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).decompositionField K = (B.decompositionField K).map ι.toAlgHom := by
  ext x
  rw [mem_decompositionField_iff, IntermediateField.mem_map]
  constructor
  · rintro ⟨hfix, hsep⟩
    refine ⟨ι.symm x, mem_decompositionField_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩, by simp⟩
    · have hconj : ι * τ * ι⁻¹ ∈ (ι • B).decompositionSubgroup K := by
        rw [mem_decompositionSubgroup_smul_iff]
        have : ι⁻¹ * (ι * τ * ι⁻¹) * ι = τ := by simp [mul_assoc]
        rwa [this]
      have := hfix (ι * τ * ι⁻¹) hconj
      simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
      exact ι.injective (by simpa using this)
    · exact (map_mem_separableClosure_iff ι.symm.toAlgHom).mpr hsep
  · rintro ⟨y, hy, rfl⟩
    rw [mem_decompositionField_iff] at hy
    refine ⟨fun σ hσ ↦ ?_, (map_mem_separableClosure_iff ι.toAlgHom).mpr hy.2⟩
    have := hy.1 (ι⁻¹ * σ * ι) ((mem_decompositionSubgroup_smul_iff ι σ B).mp hσ)
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
    exact ι.symm_apply_eq.mp this

/-- Restriction of a Galois-translated valuation subring to a normal intermediate field equals the
translate by the restricted automorphism. -/
theorem comap_smul_restrictNormalHom (E : IntermediateField K L) [Normal K E]
    (σ : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (σ • B).comap (algebraMap E L) =
      (AlgEquiv.restrictNormalHom E σ) • (B.comap (algebraMap E L)) := by
  ext x
  simp only [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]
  suffices σ.symm (algebraMap E L x) =
      algebraMap E L ((AlgEquiv.restrictNormalHom E σ).symm x) by rw [this]
  rw [AlgEquiv.symm_apply_eq]
  have h := AlgEquiv.restrictNormal_commutes σ E ((AlgEquiv.restrictNormalHom E σ).symm x)
  change ((AlgEquiv.restrictNormalHom E σ) ((AlgEquiv.restrictNormalHom E σ).symm x) : L) =
    σ (algebraMap E L ((AlgEquiv.restrictNormalHom E σ).symm x)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

end Basic

section Normal

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

private theorem mem_decompositionSubgroup_iff_restrictNormal_separableClosure
    (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ B.decompositionSubgroup K ↔
      AlgEquiv.restrictNormalHom (separableClosure K L) σ ∈
        (B.comap (algebraMap (separableClosure K L) L)).decompositionSubgroup K := by
  let S := separableClosure K L
  let BS := B.comap (algebraMap S L)
  simp only [decompositionSubgroup, MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ by rw [← comap_smul_restrictNormalHom S σ B, h], fun h ↦ ?_⟩
  have hmem : σ • B ∈ BS.lyingOver L := by rw [mem_lyingOver, comap_smul_restrictNormalHom S σ B, h]
  exact congrArg Subtype.val (Subsingleton.elim (⟨σ • B, hmem⟩ : BS.lyingOver L) ⟨B, rfl⟩)

private theorem decompositionField_eq_lift_separableClosure (B : ValuationSubring L) :
    B.decompositionField K =
      IntermediateField.lift
        (IntermediateField.fixedField
          ((B.comap (algebraMap (separableClosure K L) L)).decompositionSubgroup K)) := by
  let S := separableClosure K L
  let BS := B.comap (algebraMap S L)
  ext x
  constructor
  · intro hx
    rw [mem_decompositionField_iff] at hx
    refine (IntermediateField.mem_lift (⟨x, hx.2⟩ : S)).mpr ?_
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := S) (E := L) τ
    have hσB : σ ∈ B.decompositionSubgroup K :=
      (mem_decompositionSubgroup_iff_restrictNormal_separableClosure B σ).mpr (hσ.symm ▸ hτ)
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hx.2⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hx.2⟩ : L) = σ x at h1
    rw [hσ, hx.1 σ hσB] at h1
    exact h1
  · intro hx
    have hxS : x ∈ S := IntermediateField.lift_le _ hx
    have hxfix := (IntermediateField.mem_lift (⟨x, hxS⟩ : S)).mp hx
    rw [IntermediateField.mem_fixedField_iff] at hxfix
    refine mem_decompositionField_iff.mpr ⟨fun σ hσ ↦ ?_, hxS⟩
    have hres : AlgEquiv.restrictNormalHom S σ ∈ BS.decompositionSubgroup K :=
      (mem_decompositionSubgroup_iff_restrictNormal_separableClosure B σ).mp hσ
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hxS⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hxS⟩ : L) = σ x at h1
    rw [hxfix _ hres] at h1
    exact h1.symm

/-- The fixing subgroup of the decomposition field equals the decomposition subgroup, for any
normal algebraic extension `L/K` of arbitrary degree
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, p. 174). -/
theorem fixingSubgroup_decompositionField (B : ValuationSubring L) :
    (B.decompositionField K).fixingSubgroup = B.decompositionSubgroup K := by
  let S := separableClosure K L
  let BS := B.comap (algebraMap S L)
  let H : ClosedSubgroup Gal(S/K) := ⟨BS.decompositionSubgroup K, isClosed_decompositionSubgroup BS⟩
  have hgal : (IntermediateField.fixedField (BS.decompositionSubgroup K)).fixingSubgroup =
      BS.decompositionSubgroup K := InfiniteGalois.fixingSubgroup_fixedField H
  ext σ
  rw [mem_decompositionSubgroup_iff_restrictNormal_separableClosure B σ, ← hgal,
    IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
    decompositionField_eq_lift_separableClosure B]
  constructor
  · intro h y hy
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ S y
    change ((AlgEquiv.restrictNormalHom S σ) y : L) = σ y.1 at h1
    exact h1.trans (h y.1 ((IntermediateField.mem_lift y).mpr hy))
  · intro h x hx
    have hxS : x ∈ S := IntermediateField.lift_le _ hx
    have h1 := AlgEquiv.restrictNormal_commutes σ S ⟨x, hxS⟩
    change ((AlgEquiv.restrictNormalHom S σ) ⟨x, hxS⟩ : L) = σ x at h1
    rw [← h1]
    exact congrArg Subtype.val (h ⟨x, hxS⟩ ((IntermediateField.mem_lift ⟨x, hxS⟩).mp hx))

/-- Over the decomposition field `Z`, the decomposition subgroup of `B` is the entire Galois
group `L ≃ₐ[Z] L`. -/
theorem decompositionSubgroup_decompositionField_eq_top (B : ValuationSubring L) :
    B.decompositionSubgroup (B.decompositionField K) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro τ
  let Z := B.decompositionField K
  let σ : Z.fixingSubgroup := Z.fixingSubgroupEquiv.symm τ
  have hσB : σ.1 ∈ B.decompositionSubgroup K := by
    rw [← fixingSubgroup_decompositionField B]; exact σ.2
  rw [mem_decompositionSubgroup_iff_forall_mem] at hσB ⊢
  intro x
  rw [(congrFun (Z.coe_fixingSubgroupEquiv_symm_apply τ) x).symm]
  exact hσB x

/-- **Kuhlmann, Lemma 7.9(a)**: the restriction of `B` to its decomposition field `Z` has `B` as
its unique valuation subring lying over it in `L`. -/
theorem subsingleton_lyingOver_decompositionField (B : ValuationSubring L) :
    Subsingleton ((B.comap (algebraMap (B.decompositionField K) L)).lyingOver L) :=
  (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top (B := B) rfl).mpr
    (decompositionSubgroup_decompositionField_eq_top B)

/-- **Kuhlmann, Lemma 7.9(b)/(c)**: a `K`-automorphism `σ` of `L` preserves the restriction of `B`
to its decomposition field if and only if `σ` lies in the decomposition subgroup of `B`. -/
theorem comap_smul_decompositionField_eq_iff (B : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    (σ • B).comap (algebraMap (B.decompositionField K) L) =
        B.comap (algebraMap (B.decompositionField K) L) ↔
      σ ∈ B.decompositionSubgroup K := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [MulAction.mem_stabilizer_iff.mp h]⟩
  have := subsingleton_lyingOver_decompositionField (K := K) B
  have heq : (⟨σ • B, h⟩ : (B.comap (algebraMap (B.decompositionField K) L)).lyingOver L) =
      ⟨B, rfl⟩ := Subsingleton.elim _ _
  exact MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val heq)

/-- **Kuhlmann, Lemma 7.9(c)**: if `σ ∈ L ≃ₐ[K] L` does not fix the decomposition field `Z`
pointwise, then `σ • B` and `B` have distinct restrictions to `Z`. -/
theorem comap_smul_decompositionField_ne_of_notMem (B : ValuationSubring L) {σ : L ≃ₐ[K] L}
    (hσ : σ ∉ (B.decompositionField K).fixingSubgroup) :
    (σ • B).comap (algebraMap (B.decompositionField K) L) ≠
      B.comap (algebraMap (B.decompositionField K) L) := by
  rw [fixingSubgroup_decompositionField] at hσ
  rwa [ne_eq, comap_smul_decompositionField_eq_iff]

/-- **Kuhlmann, Lemma 7.9(d)**: for an intermediate field `E` of a normal extension `L/K`, the
restriction of `B` to `E` extends uniquely to `L` if and only if `E` contains the decomposition
field `B.decompositionField K`. -/
theorem subsingleton_lyingOver_iff_decompositionField_le (B : ValuationSubring L)
    (E : IntermediateField K L) :
    Subsingleton ((B.comap (algebraMap E L)).lyingOver L) ↔ B.decompositionField K ≤ E := by
  constructor
  · intro hsub x hx
    rw [mem_decompositionField_iff] at hx
    have htop : B.decompositionSubgroup E = ⊤ :=
      (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top (B := B) rfl).mp hsub
    have hfixE : ∀ τ : L ≃ₐ[E] L, τ x = x := by
      intro τ
      let σ : L ≃ₐ[K] L := (E.fixingSubgroupEquiv.symm τ).1
      have hcoe : ∀ y : L, σ y = τ y := congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ)
      have hτB : τ ∈ B.decompositionSubgroup E := htop ▸ Subgroup.mem_top τ
      have hσB : σ ∈ B.decompositionSubgroup K := by
        rw [mem_decompositionSubgroup_iff_forall_mem] at hτB ⊢
        intro y; rw [hcoe y]; exact hτB y
      rw [← hcoe x]; exact hx.1 σ hσB
    let SE := separableClosure E L
    have hxSE : x ∈ SE := IsSeparable.tower_top E hx.2
    have hfixSE : ∀ ρ : Gal(SE/E), ρ ⟨x, hxSE⟩ = ⟨x, hxSE⟩ := fun ρ ↦ Subtype.ext <|
      (AlgEquiv.liftNormal_commutes ρ L ⟨x, hxSE⟩).symm.trans (hfixE (ρ.liftNormal L))
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (⟨x, hxSE⟩ : SE)).mpr hfixSE)
    have hval : (e : L) = x := congrArg Subtype.val he
    exact hval ▸ e.2
  · intro hle
    have := subsingleton_lyingOver_decompositionField (K := K) B
    refine ⟨fun C₁ C₂ ↦ Subtype.ext ?_⟩
    have hZ (C : (B.comap (algebraMap E L)).lyingOver L) :
        C.1 ∈ (B.comap (algebraMap (B.decompositionField K) L)).lyingOver L := by
      rw [mem_lyingOver]
      ext y
      exact SetLike.ext_iff.mp C.2 ⟨y.1, hle y.2⟩
    have heq : (⟨C₁.1, hZ C₁⟩ : (B.comap (algebraMap (B.decompositionField K) L)).lyingOver L) =
        ⟨C₂.1, hZ C₂⟩ := Subsingleton.elim _ _
    exact Subtype.mk.inj heq

/-- **Kuhlmann, Lemma 7.9(d)** (special case `E = K`): `A` has a unique valuation subring lying
over it in `L` if and only if the decomposition field of `B` is `⊥`. -/
theorem subsingleton_lyingOver_iff_decompositionField_eq_bot {A : ValuationSubring K}
    {B : ValuationSubring L} (hB : B ∈ A.lyingOver L) :
    Subsingleton (A.lyingOver L) ↔ B.decompositionField K = ⊥ := by
  rw [← le_bot_iff, ← subsingleton_lyingOver_iff_decompositionField_le B ⊥]
  let e := IntermediateField.botEquiv K L
  have he_val (x : (⊥ : IntermediateField K L)) : algebraMap K L (e x) = x.1 := by
    obtain ⟨k, rfl⟩ := e.symm.surjective x
    simp [e]
  have hmem_iff (C : ValuationSubring L) :
      C.comap (algebraMap (⊥ : IntermediateField K L) L) =
        B.comap (algebraMap (⊥ : IntermediateField K L) L) ↔ C.comap (algebraMap K L) = A := by
    rw [← mem_lyingOver.mp hB]
    constructor
    · intro h
      ext k
      have hk := SetLike.ext_iff.mp h (e.symm k)
      simpa [mem_comap, e] using hk
    · intro h
      ext x
      rw [mem_comap, mem_comap]
      change x.1 ∈ C ↔ x.1 ∈ B
      rw [← he_val x]
      exact SetLike.ext_iff.mp h (e x)
  exact (Equiv.subtypeEquivRight hmem_iff).symm.subsingleton_congr

end Normal

end ValuationSubring

namespace ValuativeRel

/-- The valuation subring of `ValuativeRel.comap f` is the comap of the valuation subring. -/
theorem valuationSubring_comap {E L : Type*} [Field E] [Field L] [ValuativeRel L] (f : E →+* L) :
    (letI := ValuativeRel.comap f; (valuation E).valuationSubring) =
      (valuation L).valuationSubring.comap f := by
  let := ValuativeRel.comap f
  ext x
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
    Valuation.mem_valuationSubring_iff, ← map_one (valuation E), ← map_one (valuation L),
    ← (valuation E).vle_iff_le, ← (valuation L).vle_iff_le, comap_vle_iff, map_one]

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The decomposition field of a valued field extension `(L/K, w)` as an intermediate field of
`L/K` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.10)). -/
noncomputable abbrev decompositionField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : IntermediateField K L :=
  (valuation L).valuationSubring.decompositionField K

theorem decompositionField_eq_fixedField [ValuativeRel L] [Algebra.IsSeparable K L] :
    decompositionField K (L := L) =
      IntermediateField.fixedField ((valuation L).valuationSubring.decompositionSubgroup K) :=
  ValuationSubring.decompositionField_eq_fixedField _

end Basic

section Normal

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Lemma 7.9(a)** (`ValuativeRel` form): with the pulled-back valuative relation on
the decomposition field `Z`, the extension from `Z` to `L` is unique. -/
theorem subsingleton_extensions_decompositionField [ValuativeRel L] :
    letI := ValuativeRel.comap (algebraMap (decompositionField K (L := L)) L)
    Subsingleton (extensions (decompositionField K (L := L)) L) := by
  let Z := decompositionField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  rw [(extensionsEquivLyingOver Z L).subsingleton_congr, valuationSubring_comap]
  exact ValuationSubring.subsingleton_lyingOver_decompositionField (valuation L).valuationSubring

/-- **Kuhlmann, Lemma 7.9(d)** (`ValuativeRel` form): for an intermediate field `E` of `L/K`
equipped with the pulled-back valuative relation, the extension from `E` to `L` is unique if and
only if `E` contains the decomposition field. -/
theorem subsingleton_extensions_iff_decompositionField_le [ValuativeRel L]
    (E : IntermediateField K L) :
    (letI := ValuativeRel.comap (algebraMap E L); Subsingleton (extensions E L)) ↔
      decompositionField K (L := L) ≤ E := by
  let := ValuativeRel.comap (algebraMap E L)
  rw [(extensionsEquivLyingOver E L).subsingleton_congr, valuationSubring_comap]
  exact ValuationSubring.subsingleton_lyingOver_iff_decompositionField_le
    (valuation L).valuationSubring E

/-- **Kuhlmann, Lemma 7.9(d)** (`ValuativeRel` form, special case `E = K`): for a normal
valuative extension `L/K`, the extension of the valuative relation from `K` to `L` is unique if
and only if the decomposition field equals `⊥`. -/
theorem subsingleton_extensions_iff_decompositionField_eq_bot [ValuativeRel K] [ValuativeRel L]
    [ValuativeExtension K L] :
    Subsingleton (extensions K L) ↔ decompositionField K (L := L) = ⊥ := by
  rw [(extensionsEquivLyingOver K L).subsingleton_congr]
  have hmem : (valuation L).valuationSubring ∈ (valuation K).valuationSubring.lyingOver L :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K L).mp inferInstance
  exact ValuationSubring.subsingleton_lyingOver_iff_decompositionField_eq_bot hmem

end Normal

end ValuativeRel
