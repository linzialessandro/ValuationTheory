/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Defectless

/-!
# Transitivity in towers, multiplicativity of defect, and defectless fields (Kuhlmann, §11.1–11.2)

For a tower of finite field extensions `K → E → L` (`[IsScalarTower K E L]`), this file fibers
`ValuativeRel.extensions K L` over `ValuativeRel.extensions K E`, combines Stage 1 tower
multiplicativity of `e` and `f` (Lemma 6.16) with Ostrowski's fundamental inequality (Theorem 7.49)
to prove transitivity of `IsDefectlessIn` (Kuhlmann, Lemma 11.6), deduces multiplicativity of the
defect in towers in the unique-extension / henselian case (Kuhlmann, Lemma 11.4), and defines
defectless fields `ValuativeRel.IsDefectless` together with Corollary 11.8 and Lemma 11.9(a).

## Main definitions

* `ValuativeRel.restrictExtension` : restriction of a valuation extension from `L` to an
  intermediate field `E`.
* `ValuativeRel.extensionsEquivSigma` : equivalence fibering `extensions K L` over
  `extensions K E` with fibers `(letI := w.1; extensions E L)`.
* `ValuativeRel.IsDefectless` : a valued field `(K, v)` is *defectless* if it is defectless in
  every finite extension (Kuhlmann, §11.2).

## Main results

* `ValuativeRel.restrictExtension_surjective` : surjectivity of restriction on `extensions`.
* `ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_tower`,
  `ValuativeRel.finsum_extensionRamificationIdx_mul_extensionInertiaDeg_tower` :
  tower factorization of Ostrowski's sum `∑ u, e(u) * f(u) = ∑ w, (e(w) * f(w)) * ∑ u_w, e * f`.
* `ValuativeRel.isDefectlessIn_tower_iff`, `ValuativeRel.IsDefectlessIn.of_tower`,
  `ValuativeRel.IsDefectlessIn.tower_top`, `ValuativeRel.IsDefectlessIn.trans` :
  **Kuhlmann, Lemma 11.6** (transitivity of `IsDefectlessIn` in towers).
* `ValuativeRel.defect_tower_of_subsingleton`, `ValuativeRel.defect_tower_of_isHenselian` :
  **Kuhlmann, Lemma 11.4** (multiplicativity of the defect in towers, unique-extension and
  henselian cases).
* `ValuativeRel.IsDefectless.isDefectlessIn` : universe-polymorphic elimination of `IsDefectless`.
* `ValuativeRel.isDefectless_iff_forall_normal`,
  `ValuativeRel.isDefectless_iff_forall_normal_defect_eq_one` :
  **Kuhlmann, Corollary 11.8** (a valued field is defectless iff it is defectless in every finite
  normal extension, iff `d(L/K, v) = 1` for every finite normal extension).
* `ValuativeRel.IsDefectless.of_finiteDimensional` : **Kuhlmann, Lemma 11.9(a)** (every finite
  valued field extension of a defectless field is defectless).
* `ValuativeRel.IsDefectless.of_completeSpace_of_isDiscrete` : complete discretely valued fields
  of rank at most one are defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.1 (Lemma 11.4) and
  §11.2 (Lemma 11.6, Corollary 11.8, Lemma 11.9).
-/

@[expose] public section

open scoped ValuativeRel

universe u v w

namespace ValuativeRel

section TowerFibers

variable (K : Type u) (E : Type v) (L : Type w) [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [ValuativeRel K]

/-- Restrict a valuation extension from `L` to an intermediate field `E`. -/
noncomputable def restrictExtension (u : extensions K L) : extensions K E :=
  ⟨@ValuativeRel.comap E L _ _ u.1 (algebraMap E L), by
    let := u.1
    have : ValuativeExtension K L := u.2
    let := @ValuativeRel.comap E L _ _ u.1 (algebraMap E L)
    refine ⟨fun a b ↦ ?_⟩
    rw [@comap_vle_iff E L _ _ u.1, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L]
    exact ValuativeExtension.vle_iff_vle a b⟩

@[simp]
theorem coe_restrictExtension (u : extensions K L) :
    (restrictExtension K E L u : ValuativeRel E) =
      @ValuativeRel.comap E L _ _ u.1 (algebraMap E L) :=
  rfl

/-- Fiber `extensions K L` over `extensions K E` via restriction: every extension from `K` to `L`
corresponds uniquely to a pair `(w, u)` with `w : extensions K E` and `u : extensions E L`
(for the valuative relation `w.1` on `E`). -/
noncomputable def extensionsEquivSigma :
    extensions K L ≃ Σ w : extensions K E, (letI := w.1; extensions E L) where
  toFun u :=
    let w := restrictExtension K E L u
    ⟨w, ⟨u.1, by
      let := w.1
      let := u.1
      exact ⟨fun x y ↦ (@comap_vle_iff E L _ _ u.1 (algebraMap E L) x y).symm⟩⟩⟩
  invFun p :=
    ⟨p.2.1, by
      let := p.1.1
      have : ValuativeExtension K E := p.1.2
      let := p.2.1
      have : ValuativeExtension E L := p.2.2
      exact ValuativeExtension.comp (K := K) (F := E) (L := L)⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨w, u⟩
    have hw : restrictExtension K E L ⟨u.1, by
        let := w.1
        have : ValuativeExtension K E := w.2
        let := u.1
        have : ValuativeExtension E L := u.2
        exact ValuativeExtension.comp (K := K) (F := E) (L := L)⟩ = w := by
      apply Subtype.ext
      ext x y
      rw [coe_restrictExtension, @comap_vle_iff E L _ _ u.1]
      let := w.1
      let := u.1
      have : ValuativeExtension E L := u.2
      exact ValuativeExtension.vle_iff_vle x y
    have hheq : ∀ {w₁ w₂ : extensions K E} (h : w₁ = w₂)
        (u₁ : letI := w₁.1; extensions E L) (u₂ : letI := w₂.1; extensions E L),
        u₁.1 = u₂.1 → HEq u₁ u₂ := by
      rintro w₁ _ rfl u₁ u₂ hu
      exact heq_of_eq (Subtype.ext hu)
    exact Sigma.ext hw (hheq hw _ _ rfl)

/-- Restriction of valuation extensions in a tower `K → E → L` is surjective. -/
theorem restrictExtension_surjective :
    Function.Surjective (restrictExtension K E L) := by
  intro w
  let := w.1
  obtain ⟨u⟩ := instNonemptyExtensions E L
  refine ⟨(extensionsEquivSigma K E L).symm ⟨w, u⟩, ?_⟩
  have h := congrArg Sigma.fst ((extensionsEquivSigma K E L).apply_symm_apply ⟨w, u⟩)
  exact h

/-- Tower multiplicativity of `extensionRamificationIdx` (Kuhlmann, Lemma 6.16). -/
theorem extensionRamificationIdx_extensionsEquivSigma_symm
    (p : Σ w : extensions K E, (letI := w.1; extensions E L)) :
    extensionRamificationIdx ((extensionsEquivSigma K E L).symm p) =
      extensionRamificationIdx p.1 * (letI := p.1.1; extensionRamificationIdx p.2) := by
  rcases p with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
  let := w
  have : ValuativeExtension K E := hw
  let := u
  have : ValuativeExtension E L := hu
  have : ValuativeExtension K L := ValuativeExtension.comp (K := K) (F := E) (L := L)
  change ValuativeExtension.ramificationIdx K L =
    ValuativeExtension.ramificationIdx K E * ValuativeExtension.ramificationIdx E L
  exact (ValuativeExtension.ramificationIdx_mul_ramificationIdx (K := K) (F := E) (L := L)).symm

/-- Tower multiplicativity of `extensionInertiaDeg` (Kuhlmann, Lemma 6.16). -/
theorem extensionInertiaDeg_extensionsEquivSigma_symm
    (p : Σ w : extensions K E, (letI := w.1; extensions E L)) :
    extensionInertiaDeg ((extensionsEquivSigma K E L).symm p) =
      extensionInertiaDeg p.1 * (letI := p.1.1; extensionInertiaDeg p.2) := by
  rcases p with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
  let := w
  have : ValuativeExtension K E := hw
  let := u
  have : ValuativeExtension E L := hu
  have : ValuativeExtension K L := ValuativeExtension.comp (K := K) (F := E) (L := L)
  change ValuativeExtension.inertiaDeg K L =
    ValuativeExtension.inertiaDeg K E * ValuativeExtension.inertiaDeg E L
  exact (ValuativeExtension.inertiaDeg_mul_inertiaDeg (K := K) (F := E) (L := L)).symm

/-- Tower factorization of Ostrowski's sum (`Fintype` form; Kuhlmann, proof of Lemma 11.6):
`∑ u, e(L/K, u) * f(L/K, u) = ∑ w, (e(E/K, w) * f(E/K, w)) * ∑ u_w, e(L/E, u_w) * f(L/E, u_w)`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_tower
    [FiniteDimensional K L] [Fintype (extensions K L)] [Fintype (extensions K E)]
    [∀ w : extensions K E, Fintype (letI := w.1; extensions E L)] :
    (∑ u : extensions K L, extensionRamificationIdx u * extensionInertiaDeg u) =
      ∑ w : extensions K E,
        (extensionRamificationIdx w * extensionInertiaDeg w) *
          (letI := w.1; ∑ u : extensions E L,
            extensionRamificationIdx u * extensionInertiaDeg u) := by
  rw [Fintype.sum_equiv (extensionsEquivSigma K E L) _
    (fun p : Σ w : extensions K E, (letI := w.1; extensions E L) ↦
      (extensionRamificationIdx p.1 * extensionInertiaDeg p.1) *
        (letI := p.1.1; extensionRamificationIdx p.2 * extensionInertiaDeg p.2))
    (fun u ↦ by
      have hu : u = (extensionsEquivSigma K E L).symm (extensionsEquivSigma K E L u) :=
        ((extensionsEquivSigma K E L).symm_apply_apply u).symm
      conv_lhs => rw [hu]
      rw [extensionRamificationIdx_extensionsEquivSigma_symm,
        extensionInertiaDeg_extensionsEquivSigma_symm]
      ring)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]

/-- Tower factorization of Ostrowski's sum (`Fintype`-free `finsum` form; Kuhlmann, proof of
Lemma 11.6). -/
theorem finsum_extensionRamificationIdx_mul_extensionInertiaDeg_tower
    [FiniteDimensional K L] :
    (∑ᶠ u : extensions K L, extensionRamificationIdx u * extensionInertiaDeg u) =
      ∑ᶠ w : extensions K E,
        (extensionRamificationIdx w * extensionInertiaDeg w) *
          (letI := w.1; ∑ᶠ u : extensions E L,
            extensionRamificationIdx u * extensionInertiaDeg u) := by
  have : FiniteDimensional K E := FiniteDimensional.left K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  let : Fintype (extensions K L) := Fintype.ofFinite _
  let : Fintype (extensions K E) := Fintype.ofFinite _
  let : ∀ w : extensions K E, Fintype (letI := w.1; extensions E L) :=
    fun w ↦ letI := w.1; Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  exact sum_extensionRamificationIdx_mul_extensionInertiaDeg_tower K E L

/-- **Kuhlmann, Lemma 11.6** (transitivity of defectless extensions in towers): for a finite
extension `L/K` and an intermediate field `E` (`[IsScalarTower K E L]`), `(K, v)` is defectless in
`L` if and only if `(K, v)` is defectless in `E` and `(E, w)` is defectless in `L` for every
extension `w : extensions K E`. -/
theorem isDefectlessIn_tower_iff [FiniteDimensional K L] :
    IsDefectlessIn K L ↔
      IsDefectlessIn K E ∧ ∀ w : extensions K E, letI := w.1; IsDefectlessIn E L := by
  have : FiniteDimensional K E := FiniteDimensional.left K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  let : Fintype (extensions K L) := Fintype.ofFinite _
  let : Fintype (extensions K E) := Fintype.ofFinite _
  let : ∀ w : extensions K E, Fintype (letI := w.1; extensions E L) :=
    fun w ↦ letI := w.1; Fintype.ofFinite _
  rw [isDefectlessIn_iff_sum_eq_finrank, isDefectlessIn_iff_sum_eq_finrank]
  simp_rw [isDefectlessIn_iff_sum_eq_finrank]
  rw [sum_extensionRamificationIdx_mul_extensionInertiaDeg_tower K E L,
    ← Module.finrank_mul_finrank K E L]
  set S : extensions K E → ℕ :=
    fun w ↦ letI := w.1; ∑ u : extensions E L, extensionRamificationIdx u * extensionInertiaDeg u
  have hS_le : ∀ w : extensions K E, S w ≤ Module.finrank E L := fun w ↦ by
    let := w.1
    exact sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank E L
  have hE_le : (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) ≤
      Module.finrank K E :=
    sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K E
  have hEL_pos : 0 < Module.finrank E L := Module.finrank_pos
  have hstep1 :
      (∑ w : extensions K E, (extensionRamificationIdx w * extensionInertiaDeg w) * S w) ≤
        (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) *
          Module.finrank E L := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ Nat.mul_le_mul_left _ (hS_le w)
  have hstep2 :
      (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) *
          Module.finrank E L ≤
        Module.finrank K E * Module.finrank E L :=
    Nat.mul_le_mul_right _ hE_le
  constructor
  · intro h
    have heq1 :
        (∑ w : extensions K E, (extensionRamificationIdx w * extensionInertiaDeg w) * S w) =
          (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) *
            Module.finrank E L :=
      le_antisymm hstep1 (h ▸ hstep2)
    have heq2 :
        (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) *
            Module.finrank E L =
          Module.finrank K E * Module.finrank E L :=
      le_antisymm hstep2 (heq1 ▸ h.ge)
    refine ⟨Nat.eq_of_mul_eq_mul_right hEL_pos heq2, fun w ↦ ?_⟩
    rw [Finset.sum_mul] at heq1
    have hterm := (Finset.sum_eq_sum_iff_of_le
      (fun w' _ ↦ Nat.mul_le_mul_left _ (hS_le w'))).mp heq1 w (Finset.mem_univ w)
    exact Nat.eq_of_mul_eq_mul_left
      (one_le_extensionRamificationIdx_mul_extensionInertiaDeg w) hterm
  · rintro ⟨hKE, hEL⟩
    calc
      (∑ w : extensions K E, (extensionRamificationIdx w * extensionInertiaDeg w) * S w)
        = ∑ w : extensions K E,
            (extensionRamificationIdx w * extensionInertiaDeg w) * Module.finrank E L := by
          refine Finset.sum_congr rfl fun w _ ↦ congrArg _ (hEL w)
      _ = (∑ w : extensions K E, extensionRamificationIdx w * extensionInertiaDeg w) *
            Module.finrank E L := (Finset.sum_mul _ _ _).symm
      _ = Module.finrank K E * Module.finrank E L := by rw [hKE]

/-- If `(K, v)` is defectless in a finite extension `L`, then it is defectless in every
subextension `E` (Kuhlmann, Lemma 11.6). -/
theorem IsDefectlessIn.of_tower [FiniteDimensional K L] (h : IsDefectlessIn K L) :
    IsDefectlessIn K E :=
  ((isDefectlessIn_tower_iff K E L).mp h).1

/-- If `(K, v)` is defectless in a finite extension `L`, then `(E, w)` is defectless in `L` for
every extension `w : extensions K E` (Kuhlmann, Lemma 11.6). -/
theorem IsDefectlessIn.tower_top [FiniteDimensional K L] (h : IsDefectlessIn K L)
    (w : extensions K E) :
    letI := w.1; IsDefectlessIn E L :=
  ((isDefectlessIn_tower_iff K E L).mp h).2 w

/-- Transitivity of `IsDefectlessIn` in a finite tower `K → E → L` (Kuhlmann, Lemma 11.6). -/
theorem IsDefectlessIn.trans [FiniteDimensional K L]
    (hKE : IsDefectlessIn K E)
    (hEL : ∀ w : extensions K E, letI := w.1; IsDefectlessIn E L) :
    IsDefectlessIn K L :=
  (isDefectlessIn_tower_iff K E L).mpr ⟨hKE, hEL⟩

end TowerFibers

/-- Canonical `K`-algebra equivalence between `IntermediateField.extendScalars hEL` and `L`. -/
private def extendScalarsEquiv {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    {E L : IntermediateField K F} (hEL : E ≤ L) :
    IntermediateField.extendScalars hEL ≃ₐ[K] L where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section Lemma114

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 11.4** (unique-extension case): in a finite tower `K ⊆ E ⊆ L` inside `K̃`
admitting a unique valuation extension to `L`, the defect is multiplicative:
`d(L/K, v) = d(L/E, v') * d(E/K, w)`, where `L'` is an isomorphic copy of `L` inside
`AlgebraicClosure E`. -/
theorem defect_tower_of_subsingleton {E L : IntermediateField K K̃} (hEL : E ≤ L)
    [FiniteDimensional K L] [Subsingleton (extensions K L)]
    (v : extensions K L) (w : extensions K E)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L') :
    defect L v = (letI := w.1; defect L' v') * defect E w := by
  let L_E := IntermediateField.extendScalars hEL
  let eqL : L_E ≃ₐ[K] L := extendScalarsEquiv hEL
  have hfin_LE : FiniteDimensional K L_E := eqL.symm.toLinearEquiv.finiteDimensional
  have hfin_KE : FiniteDimensional K E := FiniteDimensional.left K E L_E
  have hfin_EL : FiniteDimensional E L_E := FiniteDimensional.right K E L_E
  have hfin_EL' : FiniteDimensional E L' := e.toLinearEquiv.finiteDimensional
  have hsub_LE : Subsingleton (extensions K L_E) :=
    (extensionsEquivOfAlgEquiv eqL).subsingleton_congr.mpr inferInstance
  have hsub_KE : Subsingleton (extensions K E) :=
    ⟨fun w₁ w₂ ↦ by
      obtain ⟨u₁, rfl⟩ := restrictExtension_surjective K E L_E w₁
      obtain ⟨u₂, rfl⟩ := restrictExtension_surjective K E L_E w₂
      exact congrArg _ (Subsingleton.elim u₁ u₂)⟩
  have hsub_EL : letI := w.1; Subsingleton (extensions E L_E) := by
    let := w.1
    refine ⟨fun u₁ u₂ ↦ ?_⟩
    have heq := Subsingleton.elim
      ((extensionsEquivSigma K E L_E).symm ⟨w, u₁⟩)
      ((extensionsEquivSigma K E L_E).symm ⟨w, u₂⟩)
    have hp := (extensionsEquivSigma K E L_E).symm.injective heq
    exact eq_of_heq (Sigma.mk.inj hp).2
  have hsub_EL' : letI := w.1; Subsingleton (extensions E L') := by
    let := w.1
    exact (extensionsEquivOfAlgEquiv e).subsingleton_congr.mp hsub_EL
  let := w.1
  have hd_L := defect_eq_finrank_div_of_subsingleton L v
  have hd_E := defect_eq_finrank_div_of_subsingleton E w
  have hd_L' := @defect_eq_finrank_div_of_subsingleton E _ w.1 L' hfin_EL' hsub_EL' v'
  let v_LE : extensions K L_E := (extensionsEquivOfAlgEquiv eqL).symm v
  let v_E : extensions E L_E := (extensionsEquivOfAlgEquiv e).symm v'
  have hv_eq : v_LE = (extensionsEquivSigma K E L_E).symm ⟨w, v_E⟩ :=
    Subsingleton.elim _ _
  have he_L : extensionRamificationIdx v =
      extensionRamificationIdx w * @extensionRamificationIdx E L' _ _ _ w.1 v' := by
    have h1 : extensionRamificationIdx v = extensionRamificationIdx v_LE := by
      have := extensionRamificationIdx_extensionsEquivOfAlgEquiv eqL v_LE
      simpa [v_LE] using this
    have h2 : @extensionRamificationIdx E L' _ _ _ w.1 v' =
        @extensionRamificationIdx E L_E _ _ _ w.1 v_E := by
      have := @extensionRamificationIdx_extensionsEquivOfAlgEquiv E L_E L' _ _ _ _ _ w.1 e v_E
      simpa [v_E] using this
    rw [h1, h2, hv_eq, extensionRamificationIdx_extensionsEquivSigma_symm K E L_E ⟨w, v_E⟩]
  have hf_L : extensionInertiaDeg v =
      extensionInertiaDeg w * @extensionInertiaDeg E L' _ _ _ w.1 v' := by
    have h1 : extensionInertiaDeg v = extensionInertiaDeg v_LE := by
      have := extensionInertiaDeg_extensionsEquivOfAlgEquiv eqL v_LE
      simpa [v_LE] using this
    have h2 : @extensionInertiaDeg E L' _ _ _ w.1 v' =
        @extensionInertiaDeg E L_E _ _ _ w.1 v_E := by
      have := @extensionInertiaDeg_extensionsEquivOfAlgEquiv E L_E L' _ _ _ _ _ w.1 e v_E
      simpa [v_E] using this
    rw [h1, h2, hv_eq, extensionInertiaDeg_extensionsEquivSigma_symm K E L_E ⟨w, v_E⟩]
  have hdeg_L : Module.finrank K L = Module.finrank K E * Module.finrank E L' := by
    rw [← eqL.toLinearEquiv.finrank_eq, ← e.toLinearEquiv.finrank_eq,
      Module.finrank_mul_finrank K E L_E]
  have heE_ne : (extensionRamificationIdx w : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (extensionRamificationIdx_pos w).ne'
  have hfE_ne : (extensionInertiaDeg w : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (extensionInertiaDeg_pos w).ne'
  have heL'_ne : (@extensionRamificationIdx E L' _ _ _ w.1 v' : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@extensionRamificationIdx_pos E L' _ _ _ w.1 hfin_EL' v').ne'
  have hfL'_ne : (@extensionInertiaDeg E L' _ _ _ w.1 v' : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@extensionInertiaDeg_pos E L' _ _ _ w.1 hfin_EL' v').ne'
  rw [hd_L, hd_E, hd_L', hdeg_L, he_L, hf_L]
  push_cast
  field_simp [heE_ne, hfE_ne, heL'_ne, hfL'_ne]

/-- **Kuhlmann, Lemma 11.4** (henselian base): over a henselian valued field `K`, the defect is
multiplicative in every finite tower `K ⊆ E ⊆ L` inside `K̃`. -/
theorem defect_tower_of_isHenselian [IsHenselian K] {E L : IntermediateField K K̃} (hEL : E ≤ L)
    [FiniteDimensional K L] (v : extensions K L) (w : extensions K E)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L') :
    defect L v = (letI := w.1; defect L' v') * defect E w := by
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  exact defect_tower_of_subsingleton hEL v w L' e v'

end Lemma114

section IsDefectless

/-- A valued field `(K, v)` is *defectless* if it is defectless in every finite intermediate field
of `AlgebraicClosure K / K` (equivalently, in every finite field extension of `K` in any universe;
[F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.2). -/
class IsDefectless (K : Type u) [Field K] [ValuativeRel K] : Prop where
  /-- `K` is defectless in every finite intermediate field of `AlgebraicClosure K / K`. -/
  isDefectlessIn_intermediateField :
    ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L], IsDefectlessIn K L

/-- A defectless valued field `(K, v)` is defectless in every finite extension `L/K` (in any
universe; Kuhlmann, §11.2). -/
theorem IsDefectless.isDefectlessIn {K : Type u} (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel K] [IsDefectless K] :
    IsDefectlessIn K L := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  exact (isDefectlessIn_congr e).mpr (IsDefectless.isDefectlessIn_intermediateField E)

/-- **Kuhlmann, Corollary 11.8**: a valued field `(K, v)` is defectless if and only if it is
defectless in every finite normal extension. -/
theorem isDefectless_iff_forall_normal (K : Type u) [Field K] [ValuativeRel K] :
    IsDefectless K ↔
      ∀ (N : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K N] [Normal K N],
        IsDefectlessIn K N := by
  constructor
  · intro _ N _ _
    exact IsDefectless.isDefectlessIn_intermediateField N
  · intro h
    refine ⟨fun L _ ↦ ?_⟩
    let N : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.normalClosure K L (AlgebraicClosure K)
    have hLN : L ≤ N := IntermediateField.le_normalClosure L
    have : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
    have : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
    let N_L := IntermediateField.extendScalars hLN
    have hN_eq : N_L ≃ₐ[K] N := extendScalarsEquiv hLN
    have : FiniteDimensional K N_L := hN_eq.symm.toLinearEquiv.finiteDimensional
    have hdef_NL : IsDefectlessIn K N_L := (isDefectlessIn_congr hN_eq).mpr (h N)
    exact IsDefectlessIn.of_tower K L N_L hdef_NL

/-- **Kuhlmann, Corollary 11.8** (defect form): a valued field `(K, v)` is defectless if and only
if `d(N/K, v) = 1` for every finite normal intermediate field `N` of `AlgebraicClosure K / K` and
every (equivalently any) extension `v : extensions K N`. -/
theorem isDefectless_iff_forall_normal_defect_eq_one (K : Type u) [Field K] [ValuativeRel K] :
    IsDefectless K ↔
      ∀ (N : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K N] [Normal K N]
        (v : extensions K N), defect N v = 1 := by
  rw [isDefectless_iff_forall_normal]
  constructor
  · intro h N _ _ v
    exact (isDefectlessIn_iff_defect_eq_one_of_normal N v).mp (h N)
  · intro h N _ _
    obtain ⟨v⟩ := instNonemptyExtensions K N
    exact (isDefectlessIn_iff_defect_eq_one_of_normal N v).mpr (h N v)

/-- **Kuhlmann, Lemma 11.9(a)** (forward direction): every finite valued field extension of a
defectless field is again a defectless field. -/
theorem IsDefectless.of_finiteDimensional {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [ValuativeRel K] [wL : ValuativeRel L]
    [hKL : ValuativeExtension K L] [IsDefectless K] :
    IsDefectless L := by
  refine ⟨fun M _ ↦ ?_⟩
  have : FiniteDimensional K M := FiniteDimensional.trans K L M
  exact IsDefectlessIn.tower_top K L M (IsDefectless.isDefectlessIn M) ⟨wL, hKL⟩

/-- A complete discretely valued field of rank at most one is defectless (combining Stages 3 and
4). -/
theorem IsDefectless.of_completeSpace_of_isDiscrete (K : Type u) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscrete K] [IsRankLeOne K] :
    IsDefectless K :=
  ⟨fun L _ ↦ isDefectlessIn_of_completeSpace_of_isDiscrete K L⟩

end IsDefectless

end ValuativeRel
