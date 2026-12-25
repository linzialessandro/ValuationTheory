/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Ostrowski.Invariants
public import ValuationTheory.Ostrowski.LocalDegree
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Ostrowski's fundamental inequality over all extensions (Kuhlmann, §7.9)

For any finite field extension `L/K` and any valuative relation on `K` (of arbitrary rank and in
arbitrary characteristic), this file proves:

* **Corollary 7.48** (`ValuativeRel.sum_localDegree_eq_finrank`, equation (7.24)): for a finite
  intermediate field `L` of `AlgebraicClosure K / K`, the sum of the local degrees
  `[L^{h(v)} : K^{h(v)}]` over all extensions `v` of the valuation from `K` to `L` equals
  `[L : K]`.
* **Local fundamental inequality**
  (`ValuativeRel.extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree`,
  equation (7.25)): for each extension `v`, `e(L/K, v) * f(L/K, v) ≤ [L^{h(v)} : K^{h(v)}]`,
  proved by combining Stage 1's `ramificationIdx_mul_inertiaDeg_le_finrank` on
  `L^{h(v)} / K^{h(v)}` with the immediacy of henselizations (Stage 4D, Theorem 7.42) and tower
  multiplicativity (Stage 1, Lemma 6.16).
* **Theorem 7.49** (`ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`,
  `ValuativeRel.finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`,
  equation (7.26)): in full universe generality (`K : Type u`, `L : Type v`),
  `∑ w : extensions K L, e(w) * f(w) ≤ [L : K]`.
* **Cardinality bounds** (`ValuativeRel.natCard_extensions_le_finrank`,
  `ValuationSubring.natCard_lyingOver_le_finrank`, Corollary 6.56 / consequence of Theorem 7.49):
  `Nat.card (extensions K L) ≤ [L : K]` and `Nat.card (A.lyingOver L) ≤ [L : K]`.
* **Corollary 7.50** (`ValuativeRel.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank`,
  equation (7.27)): for a finite normal extension `L/K`, `e(L/K) * f(L/K) * g ≤ [L : K]`, and
  specialization to unique extensions (`Subsingleton (extensions K L)`, in particular henselian
  base; equation (7.28)).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6 (Corollary 6.56) and §7.9 (“The
  fundamental inequality”), Corollary 7.48, Theorem 7.49, Corollary 7.50, equations (7.24)–(7.28).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

universe u v

namespace ValuativeRel

section Corollary748

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Given an extension `v : extensions K L` on an intermediate field `L` of `K̃/K`, choose an
extension `u : extensions K K̃` whose restriction to `L` equals `v`. -/
noncomputable def chooseExtensionToAlgClosure (L : IntermediateField K K̃) (v : extensions K L) :
    extensions K K̃ :=
  let w₀ := defaultExtension K
  (((doubleCosetEquivExtensions w₀ L).symm v).out)⁻¹ • w₀

/-- The chosen extension `chooseExtensionToAlgClosure L v` restricts to `v` on `L`. -/
theorem comap_chooseExtensionToAlgClosure (L : IntermediateField K K̃) (v : extensions K L) :
    @ValuativeRel.comap L K̃ _ _ (chooseExtensionToAlgClosure L v).1 (algebraMap L K̃) = v.1 := by
  let w₀ := defaultExtension K
  let q := (doubleCosetEquivExtensions w₀ L).symm v
  have h1 : comapExtension w₀ L q.out = v := by
    have hq : doubleCosetEquivExtensions w₀ L q = v :=
      (doubleCosetEquivExtensions w₀ L).apply_symm_apply v
    rwa [← DoubleCoset.out_eq' q, doubleCosetEquivExtensions_mk] at hq
  have h2 : (chooseExtensionToAlgClosure L v).1 =
      @ValuativeRel.comap K̃ K̃ _ _ w₀.1 q.out.toRingHom := by
    change ((q.out⁻¹ • w₀ : extensions K K̃) : ValuativeRel K̃) = _
    rw [coe_smul_extensions, smul_eq_comap]
    rfl
  rw [h2, @comap_comap L K̃ K̃ _ _ _ w₀.1 q.out.toRingHom (algebraMap L K̃)]
  exact congrArg Subtype.val h1

/-- The local degree `[L^{h(v)} : K^{h(v)}]` of a valuation extension `v : extensions K L` for an
intermediate field `L` of `K̃/K` (Kuhlmann, §7.9, Corollary 7.48). -/
noncomputable def localDegree (L : IntermediateField K K̃) (v : extensions K L) : ℕ :=
  let u := chooseExtensionToAlgClosure L v
  Module.finrank (henselization u)
    (IntermediateField.extendScalars (le_sup_right : henselization u ≤ L ⊔ henselization u))

/-- The local degree `[L^{h(v)} : K^{h(v)}]` is independent of the chosen extension `u` of `v` to
`AlgebraicClosure K`. -/
theorem localDegree_eq_of_comap_eq (L : IntermediateField K K̃) (v : extensions K L)
    (u : extensions K K̃)
    (hu : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1) :
    localDegree L v =
      Module.finrank (henselization u)
        (IntermediateField.extendScalars
          (le_sup_right : henselization u ≤ L ⊔ henselization u)) := by
  let w₀ := defaultExtension K
  let q := (doubleCosetEquivExtensions w₀ L).symm v
  obtain ⟨ι, hι⟩ := exists_comap_eq_of_mem_extensions w₀.2 u.2
  have hu_eq : u = ι⁻¹ • w₀ := by
    apply Subtype.ext
    rw [coe_smul_extensions, smul_eq_comap]
    exact hι.symm
  have hcomap : comapExtension w₀ L ι = v := by
    apply Subtype.ext
    change @ValuativeRel.comap L K̃ _ _ w₀.1 (ι.toRingHom.comp (algebraMap L K̃)) = v.1
    rw [← @comap_comap L K̃ K̃ _ _ _ w₀.1 ι.toRingHom (algebraMap L K̃)]
    have hι' : @ValuativeRel.comap K̃ K̃ _ _ w₀.1 ι.toRingHom = u.1 := hι
    rw [hι', hu]
  have hq_eq : comapExtension w₀ L q.out = comapExtension w₀ L ι := by
    rw [hcomap]
    have hq : doubleCosetEquivExtensions w₀ L q = v :=
      (doubleCosetEquivExtensions w₀ L).apply_symm_apply v
    rwa [← DoubleCoset.out_eq' q, doubleCosetEquivExtensions_mk] at hq
  have hmk : DoubleCoset.mk (henselization w₀).fixingSubgroup L.fixingSubgroup q.out =
      DoubleCoset.mk (henselization w₀).fixingSubgroup L.fixingSubgroup ι :=
    (comapExtension_eq_iff_doubleCoset_mk_eq w₀ L q.out ι).mp hq_eq
  calc localDegree L v
      = Module.finrank (henselization (q.out⁻¹ • w₀))
          (IntermediateField.extendScalars
            (le_sup_right : henselization (q.out⁻¹ • w₀) ≤ L ⊔ henselization (q.out⁻¹ • w₀))) := rfl
    _ = Module.finrank (henselization w₀)
          (IntermediateField.extendScalars
            (le_sup_right : henselization w₀ ≤ L.map q.out.toAlgHom ⊔ henselization w₀)) :=
        finrank_henselization_sup_eq w₀ L q.out
    _ = Module.finrank (henselization w₀)
          (IntermediateField.extendScalars
            (le_sup_right : henselization w₀ ≤ L.map ι.toAlgHom ⊔ henselization w₀)) :=
        finrank_compositum_eq_of_doubleCoset_mk_eq (henselization w₀) L hmk
    _ = Module.finrank (henselization (ι⁻¹ • w₀))
          (IntermediateField.extendScalars
            (le_sup_right : henselization (ι⁻¹ • w₀) ≤ L ⊔ henselization (ι⁻¹ • w₀))) :=
        (finrank_henselization_sup_eq w₀ L ι).symm
    _ = Module.finrank (henselization u)
          (IntermediateField.extendScalars
            (le_sup_right : henselization u ≤ L ⊔ henselization u)) := by
        rw [← hu_eq]

/-- **Kuhlmann, Corollary 7.48** (equation (7.24)): for a finite intermediate field `L` of `K̃/K`,
the sum of the local degrees `[L^{h(v)} : K^{h(v)}]` over all extensions `v` of the valuation from
`K` to `L` equals `[L : K]`. -/
theorem sum_localDegree_eq_finrank (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Fintype (extensions K L)] :
    ∑ v : extensions K L, localDegree L v = Module.finrank K L := by
  let w₀ := defaultExtension K
  let e := doubleCosetEquivExtensions w₀ L
  let : Fintype (DoubleCoset.Quotient
      ((henselization w₀).fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))
      (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))) := Fintype.ofEquiv (extensions K L) e.symm
  rw [← sum_finrank_compositum_eq_of_isSeparable_right (henselization w₀) L]
  refine (Fintype.sum_equiv e _ _ fun q ↦ ?_).symm
  have h1 : e q = comapExtension w₀ L q.out := by
    conv_lhs => rw [← DoubleCoset.out_eq' q]
    rfl
  have hcomap :
      @ValuativeRel.comap L K̃ _ _ (q.out⁻¹ • w₀).1 (algebraMap L K̃) = (e q).1 := by
    rw [h1, coe_comapExtension]
    have hsmul : (q.out⁻¹ • w₀).1 = @ValuativeRel.comap K̃ K̃ _ _ w₀.1 q.out.toRingHom := by
      rw [coe_smul_extensions, smul_eq_comap]
      rfl
    rw [hsmul]
    exact @comap_comap L K̃ K̃ _ _ _ w₀.1 q.out.toRingHom (algebraMap L K̃)
  rw [localDegree_eq_of_comap_eq L (e q) (q.out⁻¹ • w₀) hcomap,
    finrank_henselization_sup_eq w₀ L q.out]

omit [ValuativeRel K] in
/-- The compositum `L ⊔ K'` of a finite intermediate field `L` with an arbitrary intermediate field
`K'` is finite-dimensional over `K'`. -/
private theorem finiteDimensional_extendScalars_sup (K' L : IntermediateField K K̃)
    [FiniteDimensional K L] :
    FiniteDimensional K'
      (IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K')) := by
  let b := Module.finBasis K L
  let S : Set K̃ := Set.range fun i ↦ (b i : K̃)
  have hS_fin : Finite S := Set.finite_range _
  have hS_int : ∀ x ∈ S, IsIntegral K' x := fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K') x).isIntegral
  have hadj_fin : FiniteDimensional K' (IntermediateField.adjoin K' S) :=
    IntermediateField.finiteDimensional_adjoin hS_int
  have hle : IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K') ≤
      IntermediateField.adjoin K' S := by
    intro x hx
    change x ∈ (IntermediateField.adjoin K' S).restrictScalars K
    have hsup : L ⊔ K' ≤ (IntermediateField.adjoin K' S).restrictScalars K := by
      refine sup_le ?_ (fun c hc ↦ (IntermediateField.adjoin K' S).algebraMap_mem ⟨c, hc⟩)
      intro y hy
      have hrepr := b.sum_repr ⟨y, hy⟩
      have hval : y = ∑ i, algebraMap K K̃ (b.repr ⟨y, hy⟩ i) * (b i : K̃) := by
        have := congrArg (fun z : L ↦ (z : K̃)) hrepr.symm
        simpa [Algebra.smul_def] using this
      rw [hval]
      refine _root_.sum_mem fun i _ ↦ MulMemClass.mul_mem ?_ ?_
      · exact ((IntermediateField.adjoin K' S).restrictScalars K).algebraMap_mem _
      · exact IntermediateField.subset_adjoin K' S ⟨i, rfl⟩
    exact hsup hx
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- **Kuhlmann, §7.9, equation (7.25)**: for a finite intermediate field `L` of `K̃/K` and an
extension `v : extensions K L`, the product `e(L/K, v) * f(L/K, v)` is bounded above by the local
degree `[L^{h(v)} : K^{h(v)}]`. -/
theorem extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree
    (L : IntermediateField K K̃) [FiniteDimensional K L] (v : extensions K L) :
    extensionRamificationIdx v * extensionInertiaDeg v ≤ localDegree L v := by
  let u := chooseExtensionToAlgClosure L v
  let Kh := henselization u
  let Lh : IntermediateField Kh K̃ :=
    IntermediateField.extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
  have hfin : FiniteDimensional Kh Lh := finiteDimensional_extendScalars_sup Kh L
  let wKh : ValuativeRel Kh := henselizationValuativeRel u
  have hKKh : ValuativeExtension K Kh := henselization_valuativeExtension u
  have himmKKh : ValuativeExtension.IsImmediate K Kh := henselization_isImmediate u
  let wL : ValuativeRel L := v.1
  have hKL : ValuativeExtension K L := v.2
  let wLh : ValuativeRel Lh := @ValuativeRel.comap Lh K̃ _ _ u.1 (algebraMap Lh K̃)
  have hKhLh : ValuativeExtension Kh Lh := ⟨fun x y ↦ by
    rw [@comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff Kh K̃ _ _ u.1]; rfl⟩
  have hKLh : ValuativeExtension K Lh :=
    ValuativeExtension.comp (K := K) (F := Kh) (L := Lh)
  let : Algebra L Lh :=
    (RingHom.codRestrict (algebraMap L K̃) Lh.toSubring fun x ↦
      (le_sup_left : L ≤ L ⊔ Kh) x.2).toAlgebra
  have : IsScalarTower K L Lh := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L Lh K̃ := .of_algebraMap_eq fun _ ↦ rfl
  have huL : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1 :=
    comap_chooseExtensionToAlgClosure L v
  have hLLh : ValuativeExtension L Lh := ⟨fun x y ↦ by
    change wLh.vle (algebraMap L Lh x) (algebraMap L Lh y) ↔ v.1.vle x y
    rw [← huL, @comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff L K̃ _ _ u.1]; rfl⟩
  let ZL : IntermediateField L K̃ := letI := u.1; decompositionField L (L := K̃)
  have hZL_eq : ZL.restrictScalars K = L ⊔ Kh :=
    decompositionField_intermediateField_eq_sup_henselization u L
  have himmLLh : ValuativeExtension.IsImmediate L Lh := by
    let : ValuativeRel K̃ := u.1
    have : ValuativeExtension L K̃ := ⟨fun x y ↦ by
      change u.1.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ v.1.vle x y
      rw [← huL, @comap_vle_iff L K̃ _ _ u.1]⟩
    have himmZL :
        letI := @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃)
        haveI : ValuativeExtension L ZL :=
          ⟨fun _ _ ↦ by
            rw [@comap_vle_iff ZL K̃ _ _ u.1, ← IsScalarTower.algebraMap_apply L ZL K̃,
              ← IsScalarTower.algebraMap_apply L ZL K̃, ValuativeExtension.vle_iff_vle]⟩
        ValuativeExtension.IsImmediate L ZL :=
      isImmediate_decompositionField (K := L) (L := K̃)
    let : ValuativeRel ZL := @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃)
    have : ValuativeExtension L ZL :=
      ⟨fun _ _ ↦ by
        rw [@comap_vle_iff ZL K̃ _ _ u.1, ← IsScalarTower.algebraMap_apply L ZL K̃,
          ← IsScalarTower.algebraMap_apply L ZL K̃, ValuativeExtension.vle_iff_vle]⟩
    let eZL : ZL ≃ₐ[L] Lh :=
      { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ L ⊔ Kh; rw [← hZL_eq]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by change y.1 ∈ ZL.restrictScalars K; rw [hZL_eq]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have heZL_comap : @ValuativeRel.comap ZL Lh _ _ wLh eZL.toRingHom =
        @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃) := by
      ext x y
      rw [@comap_vle_iff ZL Lh _ _ wLh, @comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff ZL K̃ _ _ u.1]
      rfl
    have he1 : ValuativeExtension.ramificationIdx L Lh = 1 := by
      rw [← ValuativeExtension.ramificationIdx_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).1
    have hf1 : ValuativeExtension.inertiaDeg L Lh = 1 := by
      rw [← ValuativeExtension.inertiaDeg_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).2
    exact ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨he1, hf1⟩
  have he_eq : ValuativeExtension.ramificationIdx Kh Lh = extensionRamificationIdx v :=
    ValuativeExtension.ramificationIdx_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  have hf_eq : ValuativeExtension.inertiaDeg Kh Lh = extensionInertiaDeg v :=
    ValuativeExtension.inertiaDeg_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  rw [← he_eq, ← hf_eq]
  exact ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := Kh) (L := Lh)

end Corollary748

section Theorem749

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [ValuativeRel K]

/-- **Kuhlmann, Theorem 7.49** (Ostrowski's fundamental inequality, equation (7.26)): for any
finite field extension `L/K` and any valuative relation on `K` (arbitrary rank, arbitrary
characteristic, full universe generality),
`∑ w : extensions K L, e(L/K, w) * f(L/K, w) ≤ [L : K]`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank
    [FiniteDimensional K L] [Fintype (extensions K L)] :
    ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w ≤
      Module.finrank K L := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  let : Fintype (extensions K E) := Fintype.ofEquiv (extensions K L) (extensionsEquivOfAlgEquiv e)
  have hsum_eq :
      ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
        ∑ w' : extensions K E, extensionRamificationIdx w' * extensionInertiaDeg w' := by
    refine Fintype.sum_equiv (extensionsEquivOfAlgEquiv e) _ _ fun w ↦ ?_
    rw [extensionRamificationIdx_extensionsEquivOfAlgEquiv,
      extensionInertiaDeg_extensionsEquivOfAlgEquiv]
  rw [hsum_eq, e.toLinearEquiv.finrank_eq, ← sum_localDegree_eq_finrank E]
  exact Finset.sum_le_sum fun w' _ ↦
    extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree E w'

/-- **Kuhlmann, Theorem 7.49** (`Fintype`-free `finsum` form): for any finite field extension `L/K`
and any valuative relation on `K`,
`∑ᶠ w : extensions K L, e(L/K, w) * f(L/K, w) ≤ [L : K]`. -/
theorem finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank
    [FiniteDimensional K L] :
    ∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w ≤
      Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [finsum_eq_sum_of_fintype]
  exact sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L

/-- For a finite field extension `L/K`, the number of extensions of a valuative relation from `K`
to `L` is at most `[L : K]` (Kuhlmann, Corollary 6.56 / consequence of Theorem 7.49). -/
theorem natCard_extensions_le_finrank [FiniteDimensional K L] :
    Nat.card (extensions K L) ≤ Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum fun w _ ↦
    one_le_extensionRamificationIdx_mul_extensionInertiaDeg w).trans
    (sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L)

/-- **Kuhlmann, Corollary 7.50** (equation (7.27)): for a finite normal valuative extension `L/K`,
`e(L/K) * f(L/K) * g ≤ [L : K]`, where `g = Nat.card (extensions K L)`. -/
theorem ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank
    [FiniteDimensional K L] [Normal K L] [w₀ : ValuativeRel L] [h₀ : ValuativeExtension K L] :
    ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L *
        Nat.card (extensions K L) ≤
      Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  let ext₀ : extensions K L := ⟨w₀, h₀⟩
  have hconst : ∀ w : extensions K L,
      extensionRamificationIdx w * extensionInertiaDeg w =
        ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L := fun w ↦ by
    rw [extensionRamificationIdx_eq_of_normal w ext₀, extensionInertiaDeg_eq_of_normal w ext₀]
    rfl
  have hsum := sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L
  simpa [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card] using hsum

/-- When the extension of the valuative relation from `K` to `L` is unique (in particular, when
`K` is henselian or `L/K` is purely inseparable; Kuhlmann, equation (7.28)), Ostrowski's sum
collapses to the single term `e(L/K) * f(L/K)`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton
    [w₀ : ValuativeRel L] [h₀ : ValuativeExtension K L]
    [Subsingleton (extensions K L)] [Fintype (extensions K L)] :
    ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
      ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L := by
  let ext₀ : extensions K L := ⟨w₀, h₀⟩
  have huniv : (Finset.univ : Finset (extensions K L)) = {ext₀} := by
    ext w
    simp [Subsingleton.elim w ext₀]
  rw [huniv, Finset.sum_singleton]
  rfl

end Theorem749

end ValuativeRel

namespace ValuationSubring

/-- For a finite field extension `L/K`, the number of valuation subrings of `L` lying over a
valuation subring `A` of `K` is at most `[L : K]`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.56 / Theorem 7.49). -/
theorem natCard_lyingOver_le_finrank {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) :
    Nat.card (A.lyingOver L) ≤ Module.finrank K L := by
  let : ValuativeRel K := ValuativeRel.ofValuation A.valuation
  have hA : (ValuativeRel.valuation K).valuationSubring = A :=
    ValuativeRel.valuationSubring_ofValuation A
  rw [← hA, ← Nat.card_congr (ValuativeRel.extensionsEquivLyingOver K L)]
  exact ValuativeRel.natCard_extensions_le_finrank K L

end ValuationSubring
