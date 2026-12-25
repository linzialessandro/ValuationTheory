/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.DecompositionFieldProps
public import ValuationTheory.Henselian.UniqueExtension

/-!
# Henselization of a valued field

Given a valued field `(K, v)` (`[Field K] [ValuativeRel K]`) and an extension
`w : ValuativeRel.extensions K (AlgebraicClosure K)` of its valuative relation to
`AlgebraicClosure K`, the *henselization* of `(K, v)` in `(AlgebraicClosure K, w)` is defined as
the decomposition field

`ValuativeRel.henselization w := (letI := w.1; decompositionField K (L := AlgebraicClosure K))`

following Kuhlmann (§7.8, `(K, v)^h := (K̃|K, v)^d`). We also provide a canonical bundled type
`ValuativeRel.Henselization K` carrying `Field`, `Algebra K`, `Algebra.IsSeparable K`,
`ValuativeRel`, `ValuativeExtension K`, and `ValuativeRel.IsHenselian` instances.

## Main definitions

* `ValuativeRel.henselization` : the henselization `(K̃|K, w)^d` as an intermediate field of
  `AlgebraicClosure K / K` (Kuhlmann, §7.8).
* `ValuativeRel.henselizationValuativeRel` : the pulled-back valuative relation on
  `ValuativeRel.henselization w`.
* `ValuativeRel.henselizationEquivOfSmul` : the canonical valuation-preserving `K`-isomorphism
  `henselization w ≃ₐ[K] henselization (ι • w)` induced by `ι : AlgebraicClosure K ≃ₐ[K] _`.
* `ValuativeRel.Henselization` : a canonical henselization of `(K, v)` with typeclass instances.

## Main results

* `ValuativeRel.henselization_valuativeExtension`, `ValuativeRel.henselization_isHenselian` :
  `henselization w` is a henselian separable algebraic valuative extension of `K` (Kuhlmann, §7.8).
* `ValuativeRel.henselization_smul`, `ValuativeRel.henselizationEquivOfSmul_comap`,
  `ValuativeRel.algHom_henselization_eq_of_comap_eq` : conjugacy and unique isomorphism between
  henselizations for conjugate extensions (Kuhlmann, Lemma 7.35).
* `ValuativeRel.henselization_le_of_isHenselian`,
  `ValuativeRel.existsUnique_algHom_of_isHenselian_intermediateField` : every henselian
  intermediate field `E` of `(AlgebraicClosure K, w)` contains `henselization w` and admits a
  unique valuation-preserving `K`-embedding of any `henselization w₀` (Kuhlmann, Lemma 7.36).
* `ValuativeRel.isHenselian_iff_henselization_eq_bot` : `K` is henselian if and only if
  `henselization w = ⊥` (Kuhlmann, Corollary 7.37).
* `ValuativeRel.decompositionField_intermediateField_eq_sup_henselization` :
  for `E : IntermediateField K (AlgebraicClosure K)`, `(E, w)^h = E ⊔ K^h` (Kuhlmann,
  Corollary 7.40).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8 (“Henselian fields and
  henselizations”), Lemmas 7.35 and 7.36, Corollaries 7.37 and 7.40.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

universe u

namespace ValuativeRel

section IntermediateField

variable {K : Type u} [Field K] [ValuativeRel K]

/-- The henselization `(K, v)^h := (K̃|K, w)^d` of `K` with respect to a chosen extension `w` of
its valuative relation to `AlgebraicClosure K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8). -/
noncomputable def henselization (w : extensions K (AlgebraicClosure K)) :
    IntermediateField K (AlgebraicClosure K) :=
  letI := w.1
  decompositionField K (L := AlgebraicClosure K)

/-- The valuative relation on `henselization w`, obtained by restricting `w` along the inclusion
into `AlgebraicClosure K`. -/
@[instance_reducible]
noncomputable def henselizationValuativeRel (w : extensions K (AlgebraicClosure K)) :
    ValuativeRel (henselization w) :=
  @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1
    (algebraMap (henselization w) (AlgebraicClosure K))

/-- `henselization w` is a separable algebraic extension of `K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8). -/
instance instIsSeparableHenselization (w : extensions K (AlgebraicClosure K)) :
    Algebra.IsSeparable K (henselization w) := by
  let := w.1
  exact ValuationSubring.instIsSeparableDecompositionField _

/-- `henselization w` equipped with `henselizationValuativeRel w` is a valuative extension of
`K`. -/
theorem henselization_valuativeExtension (w : extensions K (AlgebraicClosure K)) :
    letI := henselizationValuativeRel w
    ValuativeExtension K (henselization w) := by
  let := w.1
  have : ValuativeExtension K (AlgebraicClosure K) := w.2
  let := henselizationValuativeRel w
  refine ⟨fun x y ↦ ?_⟩
  rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K (henselization w) (AlgebraicClosure K),
    ← IsScalarTower.algebraMap_apply K (henselization w) (AlgebraicClosure K),
    ValuativeExtension.vle_iff_vle]

/-- `henselization w` equipped with `henselizationValuativeRel w` is henselian
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8, “Setting `L = K̃` in
Theorem 7.9”). -/
theorem henselization_isHenselian (w : extensions K (AlgebraicClosure K)) :
    letI := henselizationValuativeRel w
    IsHenselian (henselization w) := by
  let := w.1
  let := henselizationValuativeRel w
  have hsub : Subsingleton (extensions (henselization w) (AlgebraicClosure K)) :=
    subsingleton_extensions_decompositionField (K := K) (L := AlgebraicClosure K)
  have hsub_ring : Subsingleton
      ((valuation (henselization w)).valuationSubring.lyingOver (AlgebraicClosure K)) :=
    (extensionsEquivLyingOver (henselization w) (AlgebraicClosure K)).subsingleton_congr.mp hsub
  let φ : AlgebraicClosure (henselization w) →ₐ[henselization w] AlgebraicClosure K :=
    IsAlgClosed.lift
  have hsub_alg : Subsingleton
      ((valuation (henselization w)).valuationSubring.lyingOver
        (AlgebraicClosure (henselization w))) :=
    ValuationSubring.subsingleton_lyingOver_of_algHom φ
  rw [isHenselian_iff_subsingleton_extensions_algebraicClosure]
  exact (extensionsEquivLyingOver (henselization w)
    (AlgebraicClosure (henselization w))).subsingleton_congr.mpr hsub_alg

/-- **Kuhlmann, Lemma 7.35** (field conjugacy): for
`ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, the henselization for `ι • w` is the image of
`henselization w` under `ι`. -/
theorem henselization_smul (w : extensions K (AlgebraicClosure K))
    (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    henselization (ι • w) = (henselization w).map ι.toAlgHom := by
  have hB : (letI := (ι • w).1; (valuation (AlgebraicClosure K)).valuationSubring) =
      ι • (letI := w.1; (valuation (AlgebraicClosure K)).valuationSubring) := by
    simpa [valuationSubringEquiv_apply] using valuationSubringEquiv_smul ι w.1
  change (letI := (ι • w).1; (valuation (AlgebraicClosure K)).valuationSubring).decompositionField K
    = ((letI := w.1; (valuation (AlgebraicClosure K)).valuationSubring).decompositionField K).map
        ι.toAlgHom
  rw [hB, ValuationSubring.decompositionField_smul]

/-- **Kuhlmann, Lemma 7.35**: the restriction of `ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`
gives a `K`-algebra equivalence `henselization w ≃ₐ[K] henselization (ι • w)`. -/
noncomputable def henselizationEquivOfSmul (w : extensions K (AlgebraicClosure K))
    (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    henselization w ≃ₐ[K] henselization (ι • w) where
  toFun x := ⟨ι x.1, by rw [henselization_smul]; exact ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨ι.symm y.1, by
    have hy : y.1 ∈ (henselization w).map ι.toAlgHom := henselization_smul w ι ▸ y.2
    obtain ⟨x, hx, hxy⟩ := (IntermediateField.mem_map _).mp hy
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (ι.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ι.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_add' _ _ := Subtype.ext (map_add ι _ _)
  commutes' k := Subtype.ext (ι.commutes k)

@[simp]
theorem coe_henselizationEquivOfSmul (w : extensions K (AlgebraicClosure K))
    (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : henselization w) :
    (henselizationEquivOfSmul w ι x : AlgebraicClosure K) = ι x.1 :=
  rfl

/-- The `K`-isomorphism `henselizationEquivOfSmul w ι` preserves the restricted valuative
relations ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.35). -/
theorem henselizationEquivOfSmul_comap (w : extensions K (AlgebraicClosure K))
    (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    @ValuativeRel.comap _ _ _ _ (henselizationValuativeRel (ι • w))
      (henselizationEquivOfSmul w ι).toRingHom = henselizationValuativeRel w := by
  ext x y
  simp only [comap_vle_iff]
  change w.1.vle (ι.symm (ι x.1)) (ι.symm (ι y.1)) ↔ w.1.vle x.1 y.1
  simp

/-- **Kuhlmann, Lemma 7.35** (uniqueness): `henselizationEquivOfSmul w ι` is the unique
valuation-preserving `K`-algebra homomorphism `henselization w →ₐ[K] henselization (ι • w)`. -/
theorem algHom_henselization_eq_of_comap_eq (w : extensions K (AlgebraicClosure K))
    (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (φ : henselization w →ₐ[K] henselization (ι • w))
    (hφ : @ValuativeRel.comap _ _ _ _ (henselizationValuativeRel (ι • w)) φ.toRingHom =
      henselizationValuativeRel w) :
    φ = (henselizationEquivOfSmul w ι).toAlgHom := by
  let ψ : henselization w →ₐ[K] AlgebraicClosure K := (henselization (ι • w)).val.comp φ
  have hψ : @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (ι • w.1) ψ.toRingHom =
      @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1
        (algebraMap (henselization w) (AlgebraicClosure K)) := by
    change @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (ι • w.1) ψ.toRingHom =
      henselizationValuativeRel w
    rw [← hφ]
    exact (@comap_comap _ _ (AlgebraicClosure K) _ _ _ (ι • w.1)
      (algebraMap (henselization (ι • w)) (AlgebraicClosure K)) φ.toRingHom).symm
  have hpt := @algHom_eq_of_comap_eq_smul K (AlgebraicClosure K) _ _ _ _ w.1 ι ψ hψ
  ext x
  exact hpt x

/-- **Kuhlmann, Lemma 7.36** (inclusion): every intermediate field `E` of `AlgebraicClosure K / K`
that is henselian for the restriction of `w` contains `henselization w`. -/
theorem henselization_le_of_isHenselian (w : extensions K (AlgebraicClosure K))
    (E : IntermediateField K (AlgebraicClosure K))
    (hE : letI := @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1
            (algebraMap E (AlgebraicClosure K))
          IsHenselian E) :
    henselization w ≤ E := by
  let := w.1
  refine (subsingleton_extensions_iff_decompositionField_le E).mp ?_
  let := @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K))
  exact IsHenselian.subsingleton_extensions

/-- **Kuhlmann, Lemma 7.36** (unique embedding): if `E : IntermediateField K (AlgebraicClosure K)`
is henselian for the restriction of `w`, then for any `w₀ : extensions K (AlgebraicClosure K)`
there is a unique valuation-preserving `K`-algebra homomorphism `φ : henselization w₀ →ₐ[K] E`,
and its image in `AlgebraicClosure K` is `henselization w`. -/
theorem existsUnique_algHom_of_isHenselian_intermediateField
    (w₀ w : extensions K (AlgebraicClosure K))
    (E : IntermediateField K (AlgebraicClosure K))
    (hE : letI := @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1
            (algebraMap E (AlgebraicClosure K))
          IsHenselian E) :
    ∃! φ : henselization w₀ →ₐ[K] E,
      @ValuativeRel.comap _ E _ _
        (@ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K)))
        φ.toRingHom = henselizationValuativeRel w₀ := by
  obtain ⟨ι, hι⟩ := MulAction.exists_smul_eq (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) w₀ w
  have hle : henselization w ≤ E := henselization_le_of_isHenselian w E hE
  let emb : henselization w₀ →ₐ[K] E :=
    (IntermediateField.inclusion hle).comp
      ((IntermediateField.equivOfEq (congrArg henselization hι)).toAlgHom.comp
        (henselizationEquivOfSmul w₀ ι).toAlgHom)
  have hemb_val (x : henselization w₀) : (emb x : AlgebraicClosure K) = ι x.1 := rfl
  have hemb_comap :
      @ValuativeRel.comap _ E _ _
        (@ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K)))
        emb.toRingHom = henselizationValuativeRel w₀ := by
    ext x y
    rw [@comap_vle_iff _ E _ _
        (@ValuativeRel.comap _ (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K))),
      @comap_vle_iff _ (AlgebraicClosure K) _ _ w.1,
      @comap_vle_iff _ (AlgebraicClosure K) _ _ w₀.1]
    change w.1.vle (emb x : AlgebraicClosure K) (emb y : AlgebraicClosure K) ↔ w₀.1.vle x.1 y.1
    rw [hemb_val, hemb_val, ← hι, coe_smul_extensions, smul_eq_comap, @comap_vle_iff _ _ _ _ w₀.1]
    simp
  refine ⟨emb, hemb_comap, fun φ hφ ↦ ?_⟩
  let ψ : henselization w₀ →ₐ[K] AlgebraicClosure K := E.val.comp φ
  have hψ : @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (ι • w₀.1) ψ.toRingHom =
      @ValuativeRel.comap _ (AlgebraicClosure K) _ _ w₀.1
        (algebraMap (henselization w₀) (AlgebraicClosure K)) := by
    have hw : ι • w₀.1 = w.1 := congrArg Subtype.val hι
    change @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (ι • w₀.1) ψ.toRingHom =
      henselizationValuativeRel w₀
    rw [hw, ← hφ]
    exact (@comap_comap _ E (AlgebraicClosure K) _ _ _ w.1
      (algebraMap E (AlgebraicClosure K)) φ.toRingHom).symm
  have hpt := @algHom_eq_of_comap_eq_smul K (AlgebraicClosure K) _ _ _ _ w₀.1 ι ψ hψ
  ext x
  exact (hpt x).trans (hemb_val x).symm

/-- **Kuhlmann, Corollary 7.37**: `K` is henselian if and only if its henselization in
`(AlgebraicClosure K, w)` is trivial (`⊥`). -/
theorem isHenselian_iff_henselization_eq_bot (w : extensions K (AlgebraicClosure K)) :
    IsHenselian K ↔ henselization w = ⊥ := by
  rw [isHenselian_iff_subsingleton_extensions_algebraicClosure]
  let := w.1
  have : ValuativeExtension K (AlgebraicClosure K) := w.2
  exact subsingleton_extensions_iff_decompositionField_eq_bot

/-- **Kuhlmann, Corollary 7.40**: for any intermediate field `E` of `AlgebraicClosure K / K`, the
henselization (decomposition field) of `(E, w|_E)` inside `AlgebraicClosure K` equals
`E ⊔ henselization w`. -/
theorem decompositionField_intermediateField_eq_sup_henselization
    (w : extensions K (AlgebraicClosure K)) (E : IntermediateField K (AlgebraicClosure K)) :
    (letI := w.1; decompositionField E (L := AlgebraicClosure K)).restrictScalars K =
      E ⊔ henselization w := by
  let := w.1
  let ZE := decompositionField E (L := AlgebraicClosure K)
  apply le_antisymm
  · let S : IntermediateField K (AlgebraicClosure K) := E ⊔ henselization w
    let F : IntermediateField E (AlgebraicClosure K) :=
      { S.toSubfield with algebraMap_mem' := fun e ↦ (le_sup_left : E ≤ S) e.2 }
    have hsub :
        letI := ValuativeRel.comap (algebraMap F (AlgebraicClosure K))
        Subsingleton (extensions F (AlgebraicClosure K)) := by
      have hsubK :
          letI := ValuativeRel.comap (algebraMap S (AlgebraicClosure K))
          Subsingleton (extensions S (AlgebraicClosure K)) :=
        (subsingleton_extensions_iff_decompositionField_le (K := K) S).mpr le_sup_right
      exact hsubK
    have hle : ZE ≤ F := (subsingleton_extensions_iff_decompositionField_le (K := E) F).mp hsub
    exact fun x hx ↦ hle hx
  · refine sup_le (fun x hx ↦ ?_) ?_
    · change x ∈ ZE
      exact ZE.algebraMap_mem ⟨x, hx⟩
    · refine (subsingleton_extensions_iff_decompositionField_le (K := K)
        (ZE.restrictScalars K)).mp ?_
      exact subsingleton_extensions_decompositionField (K := E) (L := AlgebraicClosure K)

end IntermediateField

section Bundled

variable (K : Type u) [Field K] [ValuativeRel K]

/-- A chosen extension of the valuative relation on `K` to `AlgebraicClosure K`, used to define
the canonical henselization `ValuativeRel.Henselization K`. -/
noncomputable def defaultExtension : extensions K (AlgebraicClosure K) :=
  Classical.arbitrary (extensions K (AlgebraicClosure K))

/-- A canonical henselization of a valued field `(K, v)`, constructed as the decomposition field
of a chosen extension of `v` to `AlgebraicClosure K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8). -/
def Henselization : Type u :=
  henselization (defaultExtension K)

namespace Henselization

noncomputable instance : Field (Henselization K) :=
  inferInstanceAs (Field (henselization (defaultExtension K)))

noncomputable instance : Algebra K (Henselization K) :=
  inferInstanceAs (Algebra K (henselization (defaultExtension K)))

instance : Algebra.IsSeparable K (Henselization K) :=
  inferInstanceAs (Algebra.IsSeparable K (henselization (defaultExtension K)))

instance : Algebra.IsAlgebraic K (Henselization K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (henselization (defaultExtension K)))

noncomputable instance : ValuativeRel (Henselization K) :=
  henselizationValuativeRel (defaultExtension K)

instance : ValuativeExtension K (Henselization K) :=
  henselization_valuativeExtension (defaultExtension K)

instance : IsHenselian (Henselization K) :=
  henselization_isHenselian (defaultExtension K)

/-- The definitional `K`-algebra equivalence identifying `Henselization K` with
`henselization (defaultExtension K)`. -/
noncomputable def equivDefault : Henselization K ≃ₐ[K] henselization (defaultExtension K) :=
  AlgEquiv.refl

theorem equivDefault_comap :
    @ValuativeRel.comap _ _ _ _ (henselizationValuativeRel (defaultExtension K))
      (equivDefault K).toRingHom = (inferInstance : ValuativeRel (Henselization K)) :=
  comap_id

end Henselization

end Bundled

end ValuativeRel
