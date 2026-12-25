/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory
public import ValuationTheory.Ostrowski.Finite

/-!
# Per-extension ramification index and inertia degree

This file provides thin wrappers `ValuativeRel.extensionRamificationIdx` and
`ValuativeRel.extensionInertiaDeg` evaluating Stage 1's `ValuativeExtension.ramificationIdx` and
`ValuativeExtension.inertiaDeg` at an individual extension `w : ValuativeRel.extensions K L`,
without redefining either invariant.

It also establishes:
* invariance of `ramificationIdx` and `inertiaDeg` under valuation-preserving `K`-algebra
  equivalences (`ValuativeExtension.ramificationIdx_eq_of_algEquiv`,
  `ValuativeExtension.inertiaDeg_eq_of_algEquiv`),
* invariance across a diamond of immediate extensions
  (`ValuativeExtension.ramificationIdx_eq_of_isImmediate`,
  `ValuativeExtension.inertiaDeg_eq_of_isImmediate`), used in Stage 5 to pass between `(L/K, w)`
  and the henselization extension `(L^{h(w)} / K^{h(w)})`,
* equality of `e` and `f` across all extensions in a normal extension
  (`ValuativeRel.extensionRamificationIdx_eq_of_normal`,
  `ValuativeRel.extensionInertiaDeg_eq_of_normal`; Kuhlmann, Corollary 6.55).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.3 (Lemmas 6.13 and 6.16), §6.6
  (Theorem 6.52, Corollary 6.55), and §7.9.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section AlgEquiv

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
  [ValuativeRel K] [wL : ValuativeRel L] [wL' : ValuativeRel L']
  [ValuativeExtension K L] [ValuativeExtension K L']

omit [ValuativeRel K] [ValuativeExtension K L] [ValuativeExtension K L'] in
/-- A valuation-preserving ring equivalence `e : L ≃+* L'` makes `L'` an immediate valuative
extension of `L` when `L'` is given the `L`-algebra structure induced by `e`. -/
private theorem isImmediate_of_algEquiv (e : L ≃ₐ[K] L')
    (he : ValuativeRel.comap e.toRingHom = wL) :
    letI : Algebra L L' := e.toRingHom.toAlgebra
    haveI : ValuativeExtension L L' := ⟨fun x y ↦ by
      rw [← he, ValuativeRel.comap_vle_iff]; rfl⟩
    IsImmediate L L' := by
  let : Algebra L L' := e.toRingHom.toAlgebra
  have hExt : ValuativeExtension L L' := ⟨fun x y ↦ by
    rw [← he, ValuativeRel.comap_vle_iff]; rfl⟩
  have hvle (x y : L) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by
    rw [← he, ValuativeRel.comap_vle_iff]; rfl
  constructor
  · intro γ
    obtain ⟨y, rfl⟩ := ValuativeRel.valuation_surjective (K := L') γ
    refine ⟨ValuativeRel.valuation L (e.symm y), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change ValuativeRel.valuation L' (e (e.symm y)) = ValuativeRel.valuation L' y
    rw [e.apply_symm_apply]
  · intro ζ
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ζ
    have hy_mem : e.symm y.1 ∈ 𝒪[L] := by
      change ValuativeRel.valuation L (e.symm y.1) ≤ 1
      rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vle_iff_le,
        ← hvle, map_one, e.apply_symm_apply, (ValuativeRel.valuation L').vle_iff_le, map_one]
      exact y.2
    refine ⟨IsLocalRing.residue 𝒪[L] ⟨e.symm y.1, hy_mem⟩, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[L] 𝒪[L'])
        (IsLocalRing.residue 𝒪[L] ⟨e.symm y.1, hy_mem⟩) = IsLocalRing.residue 𝒪[L'] y
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    change e (e.symm y.1) = y.1
    exact e.apply_symm_apply y.1

/-- Valuation-preserving `K`-algebra isomorphisms preserve `ramificationIdx`. -/
theorem ramificationIdx_eq_of_algEquiv (e : L ≃ₐ[K] L')
    (he : ValuativeRel.comap e.toRingHom = wL) :
    ramificationIdx K L = ramificationIdx K L' := by
  let : Algebra L L' := e.toRingHom.toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun k ↦ (e.commutes k).symm
  have : ValuativeExtension L L' := ⟨fun x y ↦ by
    rw [← he, ValuativeRel.comap_vle_iff]; rfl⟩
  have himm : IsImmediate L L' := isImmediate_of_algEquiv e he
  have h1 : ramificationIdx L L' = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm).1
  rw [← ramificationIdx_mul_ramificationIdx (K := K) (F := L) (L := L'), h1, mul_one]

/-- Valuation-preserving `K`-algebra isomorphisms preserve `inertiaDeg`. -/
theorem inertiaDeg_eq_of_algEquiv (e : L ≃ₐ[K] L')
    (he : ValuativeRel.comap e.toRingHom = wL) :
    inertiaDeg K L = inertiaDeg K L' := by
  let : Algebra L L' := e.toRingHom.toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun k ↦ (e.commutes k).symm
  have : ValuativeExtension L L' := ⟨fun x y ↦ by
    rw [← he, ValuativeRel.comap_vle_iff]; rfl⟩
  have himm : IsImmediate L L' := isImmediate_of_algEquiv e he
  have h1 : inertiaDeg L L' = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm).2
  rw [← inertiaDeg_mul_inertiaDeg (K := K) (F := L) (L := L'), h1, mul_one]

end AlgEquiv

section ImmediateDiamond

variable {K K' L M : Type*} [Field K] [Field K'] [Field L] [Field M]
  [Algebra K K'] [Algebra K' M] [Algebra K M] [IsScalarTower K K' M]
  [Algebra K L] [Algebra L M] [IsScalarTower K L M]
  [ValuativeRel K] [ValuativeRel K'] [ValuativeRel L] [ValuativeRel M]
  [ValuativeExtension K K'] [ValuativeExtension K' M] [ValuativeExtension K M]
  [ValuativeExtension K L] [ValuativeExtension L M]

/-- In a diamond of valuative extensions `K → K' → M` and `K → L → M` where `K'/K` and `M/L` are
both immediate, `e(M/K') = e(L/K)`. -/
theorem ramificationIdx_eq_of_isImmediate
    (hK' : IsImmediate K K') (hLM : IsImmediate L M) :
    ramificationIdx K' M = ramificationIdx K L := by
  have heK' : ramificationIdx K K' = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hK').1
  have heLM : ramificationIdx L M = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hLM).1
  calc ramificationIdx K' M
      = ramificationIdx K K' * ramificationIdx K' M := by rw [heK', one_mul]
    _ = ramificationIdx K M := ramificationIdx_mul_ramificationIdx
    _ = ramificationIdx K L * ramificationIdx L M := (ramificationIdx_mul_ramificationIdx).symm
    _ = ramificationIdx K L := by rw [heLM, mul_one]

/-- In a diamond of valuative extensions `K → K' → M` and `K → L → M` where `K'/K` and `M/L` are
both immediate, `f(M/K') = f(L/K)`. -/
theorem inertiaDeg_eq_of_isImmediate
    (hK' : IsImmediate K K') (hLM : IsImmediate L M) :
    inertiaDeg K' M = inertiaDeg K L := by
  have hfK' : inertiaDeg K K' = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hK').2
  have hfLM : inertiaDeg L M = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hLM).2
  calc inertiaDeg K' M
      = inertiaDeg K K' * inertiaDeg K' M := by rw [hfK', one_mul]
    _ = inertiaDeg K M := inertiaDeg_mul_inertiaDeg
    _ = inertiaDeg K L * inertiaDeg L M := (inertiaDeg_mul_inertiaDeg).symm
    _ = inertiaDeg K L := by rw [hfLM, mul_one]

end ImmediateDiamond

end ValuativeExtension

namespace ValuativeRel

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
  [ValuativeRel K]

/-- The ramification index `e(L/K, w)` of an individual extension `w : ValuativeRel.extensions K L`,
defined by instantiating `ValuativeExtension.ramificationIdx K L` at `w`. -/
noncomputable def extensionRamificationIdx (w : extensions K L) : ℕ :=
  letI := w.1
  haveI : ValuativeExtension K L := w.2
  ValuativeExtension.ramificationIdx K L

/-- The inertia degree `f(L/K, w)` of an individual extension `w : ValuativeRel.extensions K L`,
defined by instantiating `ValuativeExtension.inertiaDeg K L` at `w`. -/
noncomputable def extensionInertiaDeg (w : extensions K L) : ℕ :=
  letI := w.1
  haveI : ValuativeExtension K L := w.2
  ValuativeExtension.inertiaDeg K L

@[simp]
theorem extensionRamificationIdx_mk (w : ValuativeRel L)
    (hw : letI := w; ValuativeExtension K L) :
    extensionRamificationIdx (K := K) (L := L) ⟨w, hw⟩ =
      (letI := w; haveI : ValuativeExtension K L := hw; ValuativeExtension.ramificationIdx K L) :=
  rfl

@[simp]
theorem extensionInertiaDeg_mk (w : ValuativeRel L)
    (hw : letI := w; ValuativeExtension K L) :
    extensionInertiaDeg (K := K) (L := L) ⟨w, hw⟩ =
      (letI := w; haveI : ValuativeExtension K L := hw; ValuativeExtension.inertiaDeg K L) :=
  rfl

theorem extensionRamificationIdx_pos [FiniteDimensional K L] (w : extensions K L) :
    0 < extensionRamificationIdx w := by
  let := w.1
  have : ValuativeExtension K L := w.2
  exact Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := L))

theorem extensionInertiaDeg_pos [FiniteDimensional K L] (w : extensions K L) :
    0 < extensionInertiaDeg w := by
  let := w.1
  have : ValuativeExtension K L := w.2
  exact ValuativeExtension.inertiaDeg_pos (K := K) (L := L)

theorem one_le_extensionRamificationIdx_mul_extensionInertiaDeg [FiniteDimensional K L]
    (w : extensions K L) :
    1 ≤ extensionRamificationIdx w * extensionInertiaDeg w :=
  Nat.mul_pos (extensionRamificationIdx_pos w) (extensionInertiaDeg_pos w)

theorem extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank [FiniteDimensional K L]
    (w : extensions K L) :
    extensionRamificationIdx w * extensionInertiaDeg w ≤ Module.finrank K L := by
  let := w.1
  have : ValuativeExtension K L := w.2
  exact ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)

/-- Transporting an extension along a `K`-algebra equivalence preserves its ramification index. -/
@[simp]
theorem extensionRamificationIdx_extensionsEquivOfAlgEquiv (e : L ≃ₐ[K] L')
    (w : extensions K L) :
    extensionRamificationIdx (extensionsEquivOfAlgEquiv e w) = extensionRamificationIdx w := by
  let := w.1
  have : ValuativeExtension K L := w.2
  let := (extensionsEquivOfAlgEquiv e w).1
  have : ValuativeExtension K L' := (extensionsEquivOfAlgEquiv e w).2
  refine (ValuativeExtension.ramificationIdx_eq_of_algEquiv e ?_).symm
  change @ValuativeRel.comap L L' _ _ (@ValuativeRel.comap L' L _ _ w.1 e.symm.toRingHom)
      e.toRingHom = w.1
  rw [@comap_comap L L' L _ _ _ w.1 e.symm.toRingHom e.toRingHom]
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by ext x; simp
  rw [hid]
  exact @comap_id L _ w.1

/-- Transporting an extension along a `K`-algebra equivalence preserves its inertia degree. -/
@[simp]
theorem extensionInertiaDeg_extensionsEquivOfAlgEquiv (e : L ≃ₐ[K] L')
    (w : extensions K L) :
    extensionInertiaDeg (extensionsEquivOfAlgEquiv e w) = extensionInertiaDeg w := by
  let := w.1
  have : ValuativeExtension K L := w.2
  let := (extensionsEquivOfAlgEquiv e w).1
  have : ValuativeExtension K L' := (extensionsEquivOfAlgEquiv e w).2
  refine (ValuativeExtension.inertiaDeg_eq_of_algEquiv e ?_).symm
  change @ValuativeRel.comap L L' _ _ (@ValuativeRel.comap L' L _ _ w.1 e.symm.toRingHom)
      e.toRingHom = w.1
  rw [@comap_comap L L' L _ _ _ w.1 e.symm.toRingHom e.toRingHom]
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by ext x; simp
  rw [hid]
  exact @comap_id L _ w.1

/-- Conjugate extensions under `L ≃ₐ[K] L` have the same ramification index. -/
@[simp]
theorem extensionRamificationIdx_smul (σ : L ≃ₐ[K] L) (w : extensions K L) :
    extensionRamificationIdx (σ • w) = extensionRamificationIdx w :=
  extensionRamificationIdx_extensionsEquivOfAlgEquiv σ w

/-- Conjugate extensions under `L ≃ₐ[K] L` have the same inertia degree. -/
@[simp]
theorem extensionInertiaDeg_smul (σ : L ≃ₐ[K] L) (w : extensions K L) :
    extensionInertiaDeg (σ • w) = extensionInertiaDeg w :=
  extensionInertiaDeg_extensionsEquivOfAlgEquiv σ w

/-- **Kuhlmann, Corollary 6.55** (ramification index): in a normal extension `L/K`, all extensions
of the valuation from `K` to `L` have the same ramification index. -/
theorem extensionRamificationIdx_eq_of_normal [Normal K L] (w₁ w₂ : extensions K L) :
    extensionRamificationIdx w₁ = extensionRamificationIdx w₂ := by
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) w₁ w₂
  exact (extensionRamificationIdx_smul σ w₁).symm

/-- **Kuhlmann, Corollary 6.55** (inertia degree): in a normal extension `L/K`, all extensions of
the valuation from `K` to `L` have the same inertia degree. -/
theorem extensionInertiaDeg_eq_of_normal [Normal K L] (w₁ w₂ : extensions K L) :
    extensionInertiaDeg w₁ = extensionInertiaDeg w₂ := by
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) w₁ w₂
  exact (extensionInertiaDeg_smul σ w₁).symm

end ValuativeRel
