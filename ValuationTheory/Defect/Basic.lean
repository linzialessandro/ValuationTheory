/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ostrowski.Sum
public import Mathlib.Data.Rat.Cast.Order

/-!
# The (henselian) defect of a finite valuative extension (Kuhlmann, §11.1)

For an intermediate field `L` of `AlgebraicClosure K / K` and an extension
`v : ValuativeRel.extensions K L` of the valuative relation on `K`, this file defines the
(henselian) defect

`d(L/K, v) := [L^{h(v)} : K^{h(v)}] / (e(L/K, v) * f(L/K, v))`

as a rational number (`ValuativeRel.defect L v : ℚ`), following Kuhlmann (§11.1, equation (11.1)).
The defect is intentionally `ℚ`-valued here: proving that it is a positive integer and a power of
the characteristic exponent of the residue field is Kuhlmann's Lemma 11.17 (the Lemma of
Ostrowski), which depends on the ramification theory of Stage 7 (decomposition, inertia, and
ramification fields) and is deferred to Stage 6B.

## Main definitions

* `ValuativeRel.defect` : the rational-valued defect
  `(localDegree L v : ℚ) / (extensionRamificationIdx v * extensionInertiaDeg v)`
  (Kuhlmann, §11.1, equation (11.1)).

## Main results

* `ValuativeRel.defect_eq_of_comap_eq` : independence of `defect L v` from the chosen extension
  of `v` to `AlgebraicClosure K`.
* `ValuativeRel.defect_pos`, `ValuativeRel.one_le_defect`, `ValuativeRel.localDegree_eq_defect_mul`,
  `ValuativeRel.defect_eq_one_iff` : positivity, `1 ≤ d` (from (7.25)),
  `[L^{h(v)} : K^{h(v)}] = d * e * f`, and `d = 1 ↔ e * f = [L^{h(v)} : K^{h(v)}]`.
* `ValuativeRel.sum_defect_mul_eq_finrank`, `ValuativeRel.finsum_defect_mul_eq_finrank` :
  **Kuhlmann, §11.1, equation (11.2)**: `[L : K] = ∑ v, d(L/K, v) * e(L/K, v) * f(L/K, v)`.
* `ValuativeRel.localDegree_eq_finrank_of_subsingleton`,
  `ValuativeRel.defect_eq_finrank_div_of_subsingleton`,
  `ValuativeRel.defect_eq_finrank_div_of_isHenselian`,
  `ValuativeRel.defect_mul_eq_finrank_of_subsingleton` :
  **Kuhlmann, Lemma 11.1** (unique extension / henselian base: `d = [L : K] / (e * f)`).
* `ValuativeRel.localDegree_eq_of_normal`, `ValuativeRel.defect_eq_of_normal`,
  `ValuativeRel.finrank_eq_defect_mul_of_normal` :
  **Kuhlmann, Lemma 11.3** (equation (11.4)): for finite normal `L/K`, all local degrees and all
  defects are equal, and `[L : K] = d * e * f * g`.
* `ValuativeRel.localDegree_extensionsEquivOfAlgEquiv`,
  `ValuativeRel.defect_extensionsEquivOfAlgEquiv` : invariance of local degree and defect under
  `K`-algebra equivalences between intermediate fields of `AlgebraicClosure K / K`
  (cf. Kuhlmann, Lemma 11.2).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.1 (“The (henselian)
  defect”), equations (11.1)–(11.4), Lemmas 11.1–11.3.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

universe u

namespace ValuativeRel

section Defect

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- The local degree `[L^{h(v)} : K^{h(v)}]` of a finite intermediate field `L` of `K̃/K` is
positive. -/
theorem localDegree_pos (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    0 < localDegree L v :=
  lt_of_lt_of_le (Nat.mul_pos (extensionRamificationIdx_pos v) (extensionInertiaDeg_pos v))
    (extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree L v)

/-- The (henselian) defect `d(L/K, v) := [L^{h(v)} : K^{h(v)}] / (e(L/K, v) * f(L/K, v))`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.1, equation (11.1), written
`d(L|K, v)`).

This definition is intentionally `ℚ`-valued: proving that `d(L/K, v)` is a positive integer and a
power of the residue characteristic exponent is Kuhlmann's Lemma 11.17 (the Lemma of Ostrowski),
which requires Stage 7 ramification theory (decomposition, inertia, and ramification fields) and is
deferred to Stage 6B. -/
noncomputable def defect (L : IntermediateField K K̃) (v : extensions K L) : ℚ :=
  (localDegree L v : ℚ) / (extensionRamificationIdx v * extensionInertiaDeg v)

/-- The defect `defect L v` is independent of the chosen extension `u : extensions K K̃` restricting
to `v` on `L` (Kuhlmann, §11.1, equation (11.1)). -/
theorem defect_eq_of_comap_eq (L : IntermediateField K K̃) (v : extensions K L)
    (u : extensions K K̃)
    (hu : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1) :
    defect L v =
      (Module.finrank (henselization u)
        (IntermediateField.extendScalars
          (le_sup_right : henselization u ≤ L ⊔ henselization u)) : ℚ) /
        (extensionRamificationIdx v * extensionInertiaDeg v) := by
  rw [defect, localDegree_eq_of_comap_eq L v u hu]

/-- For a finite intermediate field `L` of `K̃/K`, the denominator `e(L/K, v) * f(L/K, v)` is
positive in `ℚ`. -/
private theorem extensionRamificationIdx_mul_extensionInertiaDeg_pos_rat
    (L : IntermediateField K K̃) [FiniteDimensional K L] (v : extensions K L) :
    (0 : ℚ) < (extensionRamificationIdx v : ℚ) * extensionInertiaDeg v :=
  mul_pos (Nat.cast_pos.mpr (extensionRamificationIdx_pos v))
    (Nat.cast_pos.mpr (extensionInertiaDeg_pos v))

/-- For a finite intermediate field `L` of `K̃/K`, the defect `d(L/K, v)` is strictly positive
(Kuhlmann, §11.1). -/
theorem defect_pos (L : IntermediateField K K̃) [FiniteDimensional K L] (v : extensions K L) :
    0 < defect L v :=
  div_pos (Nat.cast_pos.mpr (localDegree_pos L v))
    (extensionRamificationIdx_mul_extensionInertiaDeg_pos_rat L v)

/-- For a finite intermediate field `L` of `K̃/K`, `1 ≤ d(L/K, v)` (from the local fundamental
inequality (7.25); Kuhlmann, §11.1). -/
theorem one_le_defect (L : IntermediateField K K̃) [FiniteDimensional K L] (v : extensions K L) :
    1 ≤ defect L v := by
  rw [defect, one_le_div (extensionRamificationIdx_mul_extensionInertiaDeg_pos_rat L v)]
  exact_mod_cast extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree L v

/-- In `ℚ`, the local degree factors as `[L^{h(v)} : K^{h(v)}] = d(L/K, v) * e(L/K, v) * f(L/K, v)`
(Kuhlmann, §11.1, equation (11.1)). -/
theorem localDegree_eq_defect_mul (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    (localDegree L v : ℚ) =
      defect L v * extensionRamificationIdx v * extensionInertiaDeg v := by
  have hpos := (extensionRamificationIdx_mul_extensionInertiaDeg_pos_rat L v).ne'
  rw [defect, mul_assoc, div_mul_cancel₀ _ hpos]

/-- For a finite intermediate field `L` of `K̃/K`, `d(L/K, v) = 1` if and only if
`e(L/K, v) * f(L/K, v) = [L^{h(v)} : K^{h(v)}]` (Kuhlmann, §11.1). -/
theorem defect_eq_one_iff (L : IntermediateField K K̃) [FiniteDimensional K L]
    (v : extensions K L) :
    defect L v = 1 ↔ extensionRamificationIdx v * extensionInertiaDeg v = localDegree L v := by
  have hpos := (extensionRamificationIdx_mul_extensionInertiaDeg_pos_rat L v).ne'
  rw [defect, div_eq_one_iff_eq hpos, eq_comm]
  exact_mod_cast Iff.rfl

/-- **Kuhlmann, §11.1, equation (11.2)** (`Fintype` form): for a finite intermediate field `L` of
`K̃/K`, `[L : K] = ∑ v : extensions K L, d(L/K, v) * e(L/K, v) * f(L/K, v)`. -/
theorem sum_defect_mul_eq_finrank (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Fintype (extensions K L)] :
    (∑ v : extensions K L,
        defect L v * extensionRamificationIdx v * extensionInertiaDeg v) =
      (Module.finrank K L : ℚ) := by
  have hsum : (∑ v : extensions K L, (localDegree L v : ℚ)) = (Module.finrank K L : ℚ) := by
    exact_mod_cast sum_localDegree_eq_finrank L
  rw [← hsum]
  refine Finset.sum_congr rfl fun v _ ↦ (localDegree_eq_defect_mul L v).symm

/-- **Kuhlmann, §11.1, equation (11.2)** (`Fintype`-free `finsum` form): for a finite intermediate
field `L` of `K̃/K`, `∑ᶠ v, d(L/K, v) * e(L/K, v) * f(L/K, v) = [L : K]`. -/
theorem finsum_defect_mul_eq_finrank (L : IntermediateField K K̃) [FiniteDimensional K L] :
    (∑ᶠ v : extensions K L,
        defect L v * extensionRamificationIdx v * extensionInertiaDeg v) =
      (Module.finrank K L : ℚ) := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [finsum_eq_sum_of_fintype]
  exact sum_defect_mul_eq_finrank L

/-! ### Unique extension and henselian base (Kuhlmann, Lemma 11.1) -/

/-- When the valuative relation on `K` extends uniquely to a finite intermediate field `L` of
`K̃/K`, the local degree equals `[L : K]` (Kuhlmann, Lemma 11.1). -/
theorem localDegree_eq_finrank_of_subsingleton (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Subsingleton (extensions K L)] (v : extensions K L) :
    localDegree L v = Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  have huniv : (Finset.univ : Finset (extensions K L)) = {v} := by
    ext w
    simp [Subsingleton.elim w v]
  have hsum := sum_localDegree_eq_finrank L
  rwa [huniv, Finset.sum_singleton] at hsum

/-- **Kuhlmann, Lemma 11.1** (unique extension): when the valuative relation on `K` extends uniquely
to a finite intermediate field `L` of `K̃/K`, `d(L/K, v) = [L : K] / (e(L/K, v) * f(L/K, v))`. -/
theorem defect_eq_finrank_div_of_subsingleton (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Subsingleton (extensions K L)] (v : extensions K L) :
    defect L v =
      (Module.finrank K L : ℚ) / (extensionRamificationIdx v * extensionInertiaDeg v) := by
  rw [defect, localDegree_eq_finrank_of_subsingleton L v]

/-- **Kuhlmann, Lemma 11.1** (henselian base): when `K` is henselian, for every finite intermediate
field `L` of `K̃/K` and the unique extension `v : extensions K L`,
`d(L/K, v) = [L : K] / (e(L/K, v) * f(L/K, v))`. -/
theorem defect_eq_finrank_div_of_isHenselian [IsHenselian K] (L : IntermediateField K K̃)
    [FiniteDimensional K L] (v : extensions K L) :
    defect L v =
      (Module.finrank K L : ℚ) / (extensionRamificationIdx v * extensionInertiaDeg v) := by
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  exact defect_eq_finrank_div_of_subsingleton L v

/-- Mnemonic form `n = d * e * f` of Kuhlmann's Lemma 11.1 for a finite extension with a unique
valuation extension (in particular over a henselian base). -/
theorem defect_mul_eq_finrank_of_subsingleton (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Subsingleton (extensions K L)] (v : extensions K L) :
    defect L v * extensionRamificationIdx v * extensionInertiaDeg v =
      (Module.finrank K L : ℚ) := by
  rw [← localDegree_eq_defect_mul L v, localDegree_eq_finrank_of_subsingleton L v]

/-! ### Normal extensions (Kuhlmann, Lemma 11.3) -/

omit [ValuativeRel K] in
/-- A `K`-automorphism of `K̃` fixes every normal intermediate field `L` setwise. -/
private theorem intermediateField_map_eq_self_of_normal (L : IntermediateField K K̃) [Normal K L]
    (ι : K̃ ≃ₐ[K] K̃) :
    L.map ι.toAlgHom = L := by
  ext x
  simp only [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hcomm := AlgEquiv.restrictNormal_commutes ι L ⟨y, hy⟩
    change (ι.restrictNormal L ⟨y, hy⟩ : K̃) = ι y at hcomm
    change ι y ∈ L
    rw [← hcomm]
    exact (ι.restrictNormal L ⟨y, hy⟩).2
  · intro hx
    refine ⟨(ι.symm.restrictNormal L ⟨x, hx⟩ : K̃), (ι.symm.restrictNormal L ⟨x, hx⟩).2, ?_⟩
    have hcomm := AlgEquiv.restrictNormal_commutes ι.symm L ⟨x, hx⟩
    change (ι.symm.restrictNormal L ⟨x, hx⟩ : K̃) = ι.symm x at hcomm
    change ι (ι.symm.restrictNormal L ⟨x, hx⟩ : K̃) = x
    rw [hcomm]
    exact ι.apply_symm_apply x

/-- **Kuhlmann, Lemma 11.3** (local degree formula): for a normal intermediate field `L` of `K̃/K`,
every extension `v : extensions K L` has local degree `[L ⊔ K^h : K^h]` for any henselization
`K^h = henselization w₀`. -/
theorem localDegree_eq_finrank_sup_of_normal (L : IntermediateField K K̃) [Normal K L]
    (v : extensions K L) (w₀ : extensions K K̃) :
    localDegree L v =
      Module.finrank (henselization w₀)
        (IntermediateField.extendScalars
          (le_sup_right : henselization w₀ ≤ L ⊔ henselization w₀)) := by
  let u := chooseExtensionToAlgClosure L v
  obtain ⟨ι, hι⟩ := exists_comap_eq_of_mem_extensions w₀.2 u.2
  have hu_eq : u = ι⁻¹ • w₀ := by
    apply Subtype.ext
    rw [coe_smul_extensions, smul_eq_comap]
    exact hι.symm
  have hmap : L.map ι.toAlgHom = L := intermediateField_map_eq_self_of_normal L ι
  calc localDegree L v
      = Module.finrank (henselization u)
          (IntermediateField.extendScalars
            (le_sup_right : henselization u ≤ L ⊔ henselization u)) := rfl
    _ = Module.finrank (henselization (ι⁻¹ • w₀))
          (IntermediateField.extendScalars
            (le_sup_right : henselization (ι⁻¹ • w₀) ≤ L ⊔ henselization (ι⁻¹ • w₀))) := by
        rw [hu_eq]
    _ = Module.finrank (henselization w₀)
          (IntermediateField.extendScalars
            (le_sup_right : henselization w₀ ≤ L.map ι.toAlgHom ⊔ henselization w₀)) :=
        finrank_henselization_sup_eq w₀ L ι
    _ = Module.finrank (henselization w₀)
          (IntermediateField.extendScalars
            (le_sup_right : henselization w₀ ≤ L ⊔ henselization w₀)) := by
        rw [hmap]

/-- **Kuhlmann, Lemma 11.3** (constancy of local degrees): in a normal intermediate field `L` of
`K̃/K`, all extensions of the valuation from `K` to `L` have the same local degree. -/
theorem localDegree_eq_of_normal (L : IntermediateField K K̃) [Normal K L]
    (v₁ v₂ : extensions K L) :
    localDegree L v₁ = localDegree L v₂ := by
  let w₀ := defaultExtension K
  rw [localDegree_eq_finrank_sup_of_normal L v₁ w₀, localDegree_eq_finrank_sup_of_normal L v₂ w₀]

/-- **Kuhlmann, Lemma 11.3** (constancy of defects): in a normal intermediate field `L` of `K̃/K`,
all extensions of the valuation from `K` to `L` have the same defect. -/
theorem defect_eq_of_normal (L : IntermediateField K K̃) [Normal K L]
    (v₁ v₂ : extensions K L) :
    defect L v₁ = defect L v₂ := by
  rw [defect, defect, localDegree_eq_of_normal L v₁ v₂,
    extensionRamificationIdx_eq_of_normal v₁ v₂, extensionInertiaDeg_eq_of_normal v₁ v₂]

/-- **Kuhlmann, Lemma 11.3, equation (11.4)**: for a finite normal intermediate field `L` of `K̃/K`
and any extension `v : extensions K L`,
`[L : K] = d(L/K, v) * e(L/K, v) * f(L/K, v) * g`, where `g = Nat.card (extensions K L)`. -/
theorem finrank_eq_defect_mul_of_normal (L : IntermediateField K K̃) [FiniteDimensional K L]
    [Normal K L] (v : extensions K L) :
    (Module.finrank K L : ℚ) =
      defect L v * extensionRamificationIdx v * extensionInertiaDeg v *
        Nat.card (extensions K L) := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  have hconst : ∀ w : extensions K L,
      defect L w * extensionRamificationIdx w * extensionInertiaDeg w =
        defect L v * extensionRamificationIdx v * extensionInertiaDeg v := fun w ↦ by
    rw [defect_eq_of_normal L w v, extensionRamificationIdx_eq_of_normal w v,
      extensionInertiaDeg_eq_of_normal w v]
  rw [← sum_defect_mul_eq_finrank L]
  simp [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-! ### Invariance under `K`-algebra equivalences (cf. Kuhlmann, Lemma 11.2) -/

/-- A `K`-algebra equivalence `e : L ≃ₐ[K] L'` between intermediate fields of `K̃/K` preserves
`localDegree` along `extensionsEquivOfAlgEquiv e`. -/
theorem localDegree_extensionsEquivOfAlgEquiv {L L' : IntermediateField K K̃} (e : L ≃ₐ[K] L')
    (v : extensions K L) :
    localDegree L' (extensionsEquivOfAlgEquiv e v) = localDegree L v := by
  let φ : K̃ →ₐ[K] K̃ := (L'.val.comp e.toAlgHom).liftNormal K̃
  let ι : K̃ ≃ₐ[K] K̃ := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K K̃ K̃ φ)
  have hι_apply : ∀ x : L, ι x.1 = (e x : K̃) := fun x ↦
    AlgHom.liftNormal_commutes (L'.val.comp e.toAlgHom) K̃ x
  have hL_map : L.map ι.toAlgHom = L' := by
    ext y
    simp only [IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ι x ∈ L'
      rw [hι_apply ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : K̃), (e.symm ⟨y, hy⟩).2, ?_⟩
      change ι (e.symm ⟨y, hy⟩ : K̃) = y
      rw [hι_apply (e.symm ⟨y, hy⟩), e.apply_symm_apply]
  let u := chooseExtensionToAlgClosure L v
  have huL : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1 :=
    comap_chooseExtensionToAlgClosure L v
  let w : extensions K K̃ := ι • u
  have hu_eq : u = ι⁻¹ • w := by simp [w]
  have hwL' : @ValuativeRel.comap L' K̃ _ _ w.1 (algebraMap L' K̃) =
      (extensionsEquivOfAlgEquiv e v).1 := by
    ext x y
    rw [coe_extensionsEquivOfAlgEquiv_apply, @comap_vle_iff L' K̃ _ _ w.1,
      @comap_vle_iff L' L _ _ v.1, ← huL, @comap_vle_iff L K̃ _ _ u.1]
    change (ι • u.1).vle x.1 y.1 ↔ u.1.vle (e.symm x : K̃) (e.symm y : K̃)
    rw [smul_eq_comap, @comap_vle_iff K̃ K̃ _ _ u.1]
    have hinv (z : L') : ι.symm z.1 = (e.symm z : K̃) := by
      apply ι.injective
      rw [ι.apply_symm_apply, hι_apply (e.symm z), e.apply_symm_apply]
    change u.1.vle (ι.symm x.1) (ι.symm y.1) ↔ _
    rw [hinv x, hinv y]
  rw [localDegree_eq_of_comap_eq L' (extensionsEquivOfAlgEquiv e v) w hwL',
    localDegree_eq_of_comap_eq L v u huL, hu_eq, finrank_henselization_sup_eq w L ι, hL_map]

/-- A `K`-algebra equivalence `e : L ≃ₐ[K] L'` between intermediate fields of `K̃/K` preserves
`defect` along `extensionsEquivOfAlgEquiv e` (cf. Kuhlmann, Lemma 11.2). -/
@[simp]
theorem defect_extensionsEquivOfAlgEquiv {L L' : IntermediateField K K̃} (e : L ≃ₐ[K] L')
    (v : extensions K L) :
    defect L' (extensionsEquivOfAlgEquiv e v) = defect L v := by
  rw [defect, defect, localDegree_extensionsEquivOfAlgEquiv e v,
    extensionRamificationIdx_extensionsEquivOfAlgEquiv e v,
    extensionInertiaDeg_extensionsEquivOfAlgEquiv e v]

/-! ### Trivial intermediate field `⊥` -/

/-- The local degree of the trivial intermediate field `⊥ : IntermediateField K K̃` is `1`. -/
@[simp]
theorem localDegree_bot (v : extensions K (⊥ : IntermediateField K K̃)) :
    localDegree (⊥ : IntermediateField K K̃) v = 1 := by
  let u := chooseExtensionToAlgClosure (⊥ : IntermediateField K K̃) v
  change Module.finrank (henselization u)
    (IntermediateField.extendScalars
      (le_sup_right : henselization u ≤ ⊥ ⊔ henselization u)) = 1
  have htop :
      IntermediateField.extendScalars (le_sup_right : henselization u ≤ ⊥ ⊔ henselization u) =
        (⊥ : IntermediateField (henselization u) K̃) := by
    ext x
    rw [IntermediateField.mem_bot]
    change x ∈ (⊥ : IntermediateField K K̃) ⊔ henselization u ↔ x ∈ Set.range Subtype.val
    simp
  rw [htop]
  exact IntermediateField.finrank_bot

/-- The defect of the trivial intermediate field `⊥ : IntermediateField K K̃` is `1`. -/
@[simp]
theorem defect_bot (v : extensions K (⊥ : IntermediateField K K̃)) :
    defect (⊥ : IntermediateField K K̃) v = 1 := by
  have he : extensionRamificationIdx v = 1 := by
    have h1 := extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree
      (⊥ : IntermediateField K K̃) v
    rw [localDegree_bot v] at h1
    have hpos_e := extensionRamificationIdx_pos v
    have hpos_f := extensionInertiaDeg_pos v
    nlinarith
  have hf : extensionInertiaDeg v = 1 := by
    have h1 := extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree
      (⊥ : IntermediateField K K̃) v
    rw [localDegree_bot v, he, one_mul] at h1
    have hpos_f := extensionInertiaDeg_pos v
    omega
  rw [defect, localDegree_bot v, he, hf]
  norm_num

end Defect

end ValuativeRel
