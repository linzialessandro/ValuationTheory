/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Comap
public import ValuationTheory.ExtensionExistence
public import ValuationTheory.ValuationSubring
public import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Dictionary between valuative extensions and valuation subrings

On a field `L`, a valuative relation (`ValuativeRel L`) is equivalent to a valuation subring
(`ValuationSubring L`). For a field extension `L/K` with a given valuative relation on `K`,
this equivalence restricts to a bijection between the valuative relations on `L` extending that
of `K` and the valuation subrings of `L` lying over `(valuation K).valuationSubring`.

We also record the nonemptiness of both sets, the actions of the Galois group `L ≃ₐ[K] L` on
both sides (pointwise on valuation subrings, by transport of structure on valuative relations)
and the equivariance of the bijection, and the identification of the stabilizer with Mathlib's
`ValuationSubring.decompositionSubgroup` and with Kuhlmann's valuative characterization
`G^d = {σ | v ∘ σ = v}`.

## Main definitions

* `ValuativeRel.valuationSubringEquiv` : bijection `ValuativeRel L ≃ ValuationSubring L`.
* `ValuativeRel.extensions` : the set of valuative relations on `L` extending a given relation
  on `K`.
* `ValuationSubring.lyingOver` : the set of valuation subrings of `L` pulling back to a given
  valuation subring `A` of `K`.
* `ValuativeRel.extensionsEquivLyingOver` : bijection
  `ValuativeRel.extensions K L ≃ (valuation K).valuationSubring.lyingOver L`.
* `ValuationSubring.lyingOverMulAction` : scoped `Pointwise` action of `L ≃ₐ[K] L` on
  `A.lyingOver L`.
* `ValuativeRel.algEquivMulAction`, `ValuativeRel.extensionsMulAction` : scoped `Pointwise`
  actions of `L ≃ₐ[K] L` on `ValuativeRel L` and on `ValuativeRel.extensions K L`, with
  `σ • w = ValuativeRel.comap σ⁻¹` (`w` transported along `σ`).

## Main results

* `ValuationSubring.instNonemptyLyingOver`, `ValuativeRel.instNonemptyExtensions` : both sets
  are nonempty for any field extension `L/K`.
* `ValuationSubring.comap_smul`, `ValuationSubring.smul_mem_lyingOver` : the pointwise action
  of `L ≃ₐ[K] L` preserves pullbacks along `algebraMap K L` and hence preserves `A.lyingOver L`.
* `ValuationSubring.stabilizer_lyingOver` : the stabilizer of `B : A.lyingOver L` equals
  `(B : ValuationSubring L).decompositionSubgroup K`.
* `ValuativeRel.valuationSubringEquiv_smul`, `ValuativeRel.extensionsEquivLyingOver_smul` :
  both bijections are equivariant for the Galois actions.
* `ValuativeRel.mem_decompositionSubgroup_iff`,
  `ValuativeRel.mem_decompositionSubgroup_iff_vle` : Kuhlmann's characterization of the
  decomposition subgroup in terms of `ValuativeRel.comap` and `(· ≤ᵥ ·)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.4 (“Valuation — valuation ring —
  place”, pp. 103–104), §4.1.5 (“Embeddings and extensions”,
  pp. 104–105), Corollary 4.11 (existence of extensions), §6.6 (“Extensions of a valuation to an
  algebraic field extension”), and §7.1, (7.1) and Remark 7.1 (decomposition group).
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeRel

/-- On a field, a valuative relation is the same data as a valuation subring: the correspondence
between equivalence classes of valuations and valuation rings.

See [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.4 (“Valuation — valuation ring —
place”, pp. 103–104). -/
noncomputable def valuationSubringEquiv (L : Type*) [Field L] :
    ValuativeRel L ≃ ValuationSubring L where
  toFun w := letI := w; (valuation L).valuationSubring
  invFun A := ValuativeRel.ofValuation A.valuation
  left_inv w := by
    let := w
    ext x y
    change (valuation L).valuationSubring.valuation x ≤
        (valuation L).valuationSubring.valuation y ↔ x ≤ᵥ y
    rw [← Valuation.isEquiv_valuation_valuationSubring (valuation L), ← (valuation L).vle_iff_le]
  right_inv A := valuationSubring_ofValuation A

@[simp]
theorem valuationSubringEquiv_apply {L : Type*} [Field L] (w : ValuativeRel L) :
    valuationSubringEquiv L w = (letI := w; (valuation L).valuationSubring) :=
  rfl

@[simp]
theorem valuationSubringEquiv_symm_apply {L : Type*} [Field L] (A : ValuationSubring L) :
    (valuationSubringEquiv L).symm A = ValuativeRel.ofValuation A.valuation :=
  rfl

/-- The valuation subring attached to `w` consists of the elements `x` with `x ≤ᵥ 1`. -/
theorem mem_valuationSubringEquiv_iff {L : Type*} [Field L] (w : ValuativeRel L) {x : L} :
    x ∈ valuationSubringEquiv L w ↔ w.vle x 1 := by
  let := w
  rw [valuationSubringEquiv_apply, Valuation.mem_valuationSubring_iff, ← map_one (valuation L)]
  exact (valuation L).vle_iff_le.symm

/-- The set of valuative relations on `L` extending the given valuative relation on `K`. -/
def extensions (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K] :
    Set (ValuativeRel L) :=
  {w | letI := w; ValuativeExtension K L}

@[simp]
theorem mem_extensions {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    {w : ValuativeRel L} :
    w ∈ extensions K L ↔ letI := w; ValuativeExtension K L :=
  Iff.rfl

end ValuativeRel

namespace ValuationSubring

/-- The set of valuation subrings of `L` lying over a valuation subring `A` of `K`,
i.e. pulling back to `A` along `algebraMap K L`. -/
def lyingOver {K : Type*} [Field K] (A : ValuationSubring K) (L : Type*)
    [Field L] [Algebra K L] : Set (ValuationSubring L) :=
  {B | B.comap (algebraMap K L) = A}

@[simp]
theorem mem_lyingOver {K : Type*} [Field K] {A : ValuationSubring K} {L : Type*}
    [Field L] [Algebra K L] {B : ValuationSubring L} :
    B ∈ A.lyingOver L ↔ B.comap (algebraMap K L) = A :=
  Iff.rfl

/-- Every valuation subring of `K` has at least one valuation subring of `L` lying over it
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 4.11). -/
instance instNonemptyLyingOver {K : Type*} [Field K] (A : ValuationSubring K) (L : Type*)
    [Field L] [Algebra K L] : Nonempty (A.lyingOver L) :=
  let ⟨B, hB⟩ := exists_comap_eq (algebraMap K L) A
  ⟨⟨B, hB⟩⟩

end ValuationSubring

namespace ValuativeRel

/-- Valuative relations on `L` extending the relation on `K` correspond bijectively to
valuation subrings of `L` lying over `(valuation K).valuationSubring`.

See [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.5 and §6.6. -/
noncomputable def extensionsEquivLyingOver (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] :
    extensions K L ≃ (valuation K).valuationSubring.lyingOver L :=
  (valuationSubringEquiv L).subtypeEquiv fun w ↦ by
    let := w
    exact ValuativeExtension.iff_comap_valuationSubring_eq K L

@[simp]
theorem coe_extensionsEquivLyingOver_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] (w : extensions K L) :
    (extensionsEquivLyingOver K L w : ValuationSubring L) =
      (letI := w.1; (valuation L).valuationSubring) :=
  rfl

@[simp]
theorem coe_extensionsEquivLyingOver_symm_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] (B : (valuation K).valuationSubring.lyingOver L) :
    ((extensionsEquivLyingOver K L).symm B : ValuativeRel L) =
      ValuativeRel.ofValuation (B : ValuationSubring L).valuation :=
  rfl

/-- Every valuative relation on `K` has at least one extension to `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 4.11). -/
instance instNonemptyExtensions (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] : Nonempty (extensions K L) :=
  (extensionsEquivLyingOver K L).nonempty_congr.mpr inferInstance

end ValuativeRel

namespace ValuationSubring

section GaloisAction

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The pointwise action of a `K`-automorphism of `L` preserves pullbacks of valuation
subrings along `algebraMap K L`. -/
@[simp]
theorem comap_smul (σ : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (σ • B).comap (algebraMap K L) = B.comap (algebraMap K L) := by
  ext x
  simp only [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]

/-- A `K`-automorphism of `L` sends any valuation subring lying over `A` to another valuation
subring lying over `A`. -/
theorem smul_mem_lyingOver {A : ValuationSubring K} {B : ValuationSubring L} (σ : L ≃ₐ[K] L)
    (hB : B ∈ A.lyingOver L) : σ • B ∈ A.lyingOver L := by
  simpa [mem_lyingOver] using hB

/-- The Galois group `L ≃ₐ[K] L` acts on the valuation subrings of `L` lying over `A` by
pointwise scalar multiplication.

This is available as an instance in the `Pointwise` locale. -/
@[instance_reducible]
def lyingOverMulAction (A : ValuationSubring K) : MulAction (L ≃ₐ[K] L) (A.lyingOver L) where
  smul σ B := ⟨σ • (B : ValuationSubring L), smul_mem_lyingOver σ B.2⟩
  one_smul B := Subtype.ext (one_smul (L ≃ₐ[K] L) (B : ValuationSubring L))
  mul_smul σ τ B := Subtype.ext (mul_smul σ τ (B : ValuationSubring L))

scoped[Pointwise] attribute [instance] ValuationSubring.lyingOverMulAction

@[simp]
theorem coe_smul_lyingOver {A : ValuationSubring K} (σ : L ≃ₐ[K] L) (B : A.lyingOver L) :
    ((σ • B : A.lyingOver L) : ValuationSubring L) = σ • (B : ValuationSubring L) :=
  rfl

/-- The stabilizer of `B : A.lyingOver L` under the Galois action coincides with the
decomposition subgroup of `B` over `K`. -/
theorem stabilizer_lyingOver {A : ValuationSubring K} (B : A.lyingOver L) :
    MulAction.stabilizer (L ≃ₐ[K] L) B = (B : ValuationSubring L).decompositionSubgroup K := by
  ext σ
  simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff]

end GaloisAction

end ValuationSubring

namespace ValuativeRel

section GaloisAction

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A valuative relation on `L` extends the relation on `K` exactly when its valuation subring
lies over `(valuation K).valuationSubring`. -/
theorem mem_extensions_iff_mem_lyingOver [ValuativeRel K] {w : ValuativeRel L} :
    w ∈ extensions K L ↔
      valuationSubringEquiv L w ∈ (valuation K).valuationSubring.lyingOver L := by
  let := w
  exact ValuativeExtension.iff_comap_valuationSubring_eq K L

/-- The Galois group `L ≃ₐ[K] L` acts on the valuative relations on `L` by transport of
structure: `σ • w` is the pullback of `w` along `σ⁻¹`, so `x ≤ᵥ y` holds for `σ • w` exactly
when `σ⁻¹ x ≤ᵥ σ⁻¹ y` holds for `w`. With this convention the valuation subring of `σ • w` is the
pointwise image under `σ` of the valuation subring of `w` (`valuationSubringEquiv_smul`).

This is available as an instance in the `Pointwise` locale. -/
@[instance_reducible]
noncomputable def algEquivMulAction : MulAction (L ≃ₐ[K] L) (ValuativeRel L) where
  smul σ w := @ValuativeRel.comap L L _ _ w (σ.symm : L →+* L)
  one_smul w := @comap_id L _ w
  mul_smul σ τ w := (@comap_comap L L L _ _ _ w (τ.symm : L →+* L) (σ.symm : L →+* L)).symm

scoped[Pointwise] attribute [instance] ValuativeRel.algEquivMulAction

/-- `σ • w` is the pullback of `w` along `σ⁻¹`. -/
theorem smul_eq_comap (σ : L ≃ₐ[K] L) (w : ValuativeRel L) :
    σ • w = @ValuativeRel.comap L L _ _ w (σ.symm : L →+* L) :=
  rfl

/-- The bijection `valuationSubringEquiv` is equivariant for the Galois actions. -/
theorem valuationSubringEquiv_smul (σ : L ≃ₐ[K] L) (w : ValuativeRel L) :
    valuationSubringEquiv L (σ • w) = σ • valuationSubringEquiv L w := by
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, mem_valuationSubringEquiv_iff,
    mem_valuationSubringEquiv_iff, smul_eq_comap, @comap_vle_iff L L _ _ w, map_one]
  rfl

/-- A `K`-automorphism of `L` sends extensions of the relation on `K` to extensions. -/
theorem smul_mem_extensions [ValuativeRel K] (σ : L ≃ₐ[K] L) {w : ValuativeRel L}
    (hw : w ∈ extensions K L) : σ • w ∈ extensions K L := by
  rw [mem_extensions_iff_mem_lyingOver, valuationSubringEquiv_smul] at *
  exact ValuationSubring.smul_mem_lyingOver σ hw

/-- The Galois group `L ≃ₐ[K] L` acts on the extensions to `L` of the valuative relation on
`K`, by restriction of `ValuativeRel.algEquivMulAction`.

This is available as an instance in the `Pointwise` locale. -/
@[instance_reducible]
noncomputable def extensionsMulAction [ValuativeRel K] :
    MulAction (L ≃ₐ[K] L) (extensions K L) where
  smul σ w := ⟨σ • (w : ValuativeRel L), smul_mem_extensions σ w.2⟩
  one_smul w := Subtype.ext (one_smul (L ≃ₐ[K] L) (w : ValuativeRel L))
  mul_smul σ τ w := Subtype.ext (mul_smul σ τ (w : ValuativeRel L))

scoped[Pointwise] attribute [instance] ValuativeRel.extensionsMulAction

@[simp]
theorem coe_smul_extensions [ValuativeRel K] (σ : L ≃ₐ[K] L) (w : extensions K L) :
    ((σ • w : extensions K L) : ValuativeRel L) = σ • (w : ValuativeRel L) :=
  rfl

/-- The bijection `extensionsEquivLyingOver` is equivariant for the Galois actions on
`ValuativeRel.extensions K L` and on `(valuation K).valuationSubring.lyingOver L`. -/
theorem extensionsEquivLyingOver_smul [ValuativeRel K] (σ : L ≃ₐ[K] L) (w : extensions K L) :
    extensionsEquivLyingOver K L (σ • w) = σ • extensionsEquivLyingOver K L w :=
  Subtype.ext (valuationSubringEquiv_smul σ w.1)

end GaloisAction

end ValuativeRel

namespace ValuativeRel

section DecompositionSubgroup

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [w : ValuativeRel L]

/-- A `K`-automorphism `σ` of `L` lies in the decomposition subgroup of
`(valuation L).valuationSubring` if and only if `σ` preserves the valuative comparison
`x ≤ᵥ y` on `L`.

See [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.1) and Remark 7.1. -/
theorem mem_decompositionSubgroup_iff_vle (σ : L ≃ₐ[K] L) :
    σ ∈ (valuation L).valuationSubring.decompositionSubgroup K ↔
      ∀ x y : L, σ x ≤ᵥ σ y ↔ x ≤ᵥ y := by
  rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
  have hsub : σ • (valuation L).valuationSubring = (valuation L).valuationSubring ↔
      ((valuation L).comap (σ : L →+* L)).valuationSubring = (valuation L).valuationSubring := by
    constructor
    · intro h
      ext x
      change valuation L (σ x) ≤ 1 ↔ valuation L x ≤ 1
      rw [← Valuation.mem_valuationSubring_iff, ← Valuation.mem_valuationSubring_iff]
      simpa [AlgEquiv.smul_def, h] using
        (ValuationSubring.smul_mem_pointwise_smul_iff (g := σ)
          (S := (valuation L).valuationSubring) (x := x))
    · intro h
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      have hx : σ (σ⁻¹ • x) ∈ (valuation L).valuationSubring ↔
          σ⁻¹ • x ∈ (valuation L).valuationSubring := by
        simpa [Valuation.mem_valuationSubring_iff] using
          congr(σ⁻¹ • x ∈ $h)
      simpa [AlgEquiv.smul_def] using hx.symm
  rw [hsub, ← Valuation.isEquiv_iff_valuationSubring]
  constructor
  · intro h x y
    exact ((valuation L).vle_iff_le.trans (h x y)).trans (valuation L).vle_iff_le.symm
  · intro h x y
    exact ((valuation L).vle_iff_le.symm.trans (h x y)).trans (valuation L).vle_iff_le

/-- Kuhlmann's characterization of the decomposition subgroup: `σ ∈ G^d` if and only if the
pullback of the valuative relation along `σ` equals the original valuative relation
(`v ∘ σ = v` up to equivalence).

See [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.1) and Remark 7.1. -/
theorem mem_decompositionSubgroup_iff (σ : L ≃ₐ[K] L) :
    σ ∈ (valuation L).valuationSubring.decompositionSubgroup K ↔
      ValuativeRel.comap (σ : L →+* L) = w := by
  rw [mem_decompositionSubgroup_iff_vle]
  constructor
  · intro h
    ext x y
    exact (valuation L).vle_iff_le.symm.trans (h x y)
  · intro h x y
    have hv : (ValuativeRel.comap (σ : L →+* L)).vle x y ↔ w.vle x y := by rw [h]
    exact (valuation L).vle_iff_le.trans hv

end DecompositionSubgroup

end ValuativeRel
