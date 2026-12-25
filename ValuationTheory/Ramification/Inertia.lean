/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.DecompositionField
public import ValuationTheory.Ostrowski.IdealBridge

/-!
# The inertia group and the reduction homomorphism (Kuhlmann, §7.1)

Let `L/K` be a field extension and `B` a valuation subring of `L` (or `ValuativeRel L` /
`ValuativeExtension K L`). Reusing Mathlib's `ValuationSubring.decompositionSubgroup` and
`ValuationSubring.inertiaSubgroup`, this file develops the inertia group `G^i(L/K, B)` as a
subgroup of `L ≃ₐ[K] L` and the reduction homomorphism (7.2) into
`𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]`:

* `ValuationSubring.inertiaGroup` : the image of Mathlib's `B.inertiaSubgroup K` in `L ≃ₐ[K] L`.
* `ValuativeExtension.residueAutHom` : the reduction homomorphism
  `G^d(L/K, v) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`
  (**Kuhlmann, §7.1, (7.2)**), whose kernel equals
  Mathlib's `inertiaSubgroup`.
* `ValuationSubring.mem_inertiaGroup_iff`, `ValuativeRel.mem_inertiaGroup_iff_vlt`,
  `ValuativeRel.mem_inertiaGroup_iff_valuation_lt` : the valuative characterization
  `G^i = {σ ∈ Gal(L/K) | ∀ x ∈ 𝒪_L, v(σ x - x) > 0}` (**Kuhlmann, §7.1, (7.3)**).
* `ValuationSubring.inertiaGroup_le_decompositionSubgroup`,
  `ValuationSubring.instNormalInertiaSubgroup`,
  `ValuationSubring.conj_mem_inertiaGroup_of_mem_decompositionSubgroup` :
  `G^i ≤ G^d` and normality of `G^i` in `G^d` (**Kuhlmann, Theorem 7.2(b), Lemma 7.6**).
* `ValuationSubring.isClosed_inertiaGroup` : closedness of `G^i` in the Krull topology for
  algebraic `L/K` (**Kuhlmann, Theorem 7.2(b)**).
* `ValuationSubring.inertiaGroup_smul`, `ValuativeRel.inertiaGroup_smul` : conjugation
  `(ι • B).inertiaGroup K = conj ι (B.inertiaGroup K)` (**Kuhlmann, Corollary 7.4**).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1 ((7.2), (7.3), Theorem 7.2(b)),
  §7.2 (Corollary 7.4, Lemma 7.6).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuationSubring

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The inertia subgroup `B.inertiaSubgroup K` is a normal subgroup of `B.decompositionSubgroup K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.2(b), Lemma 7.6). -/
instance instNormalInertiaSubgroup (B : ValuationSubring L) :
    (B.inertiaSubgroup K).Normal :=
  MonoidHom.normal_ker _

/-- The inertia group `G^i(L/K, B)` as a subgroup of `L ≃ₐ[K] L`, defined as the image of
Mathlib's `ValuationSubring.inertiaSubgroup` under the inclusion
`B.decompositionSubgroup K →* (L ≃ₐ[K] L)`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.3)). -/
noncomputable def inertiaGroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) :=
  (B.inertiaSubgroup K).map (B.decompositionSubgroup K).subtype

/-- The inertia group is contained in the decomposition group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem inertiaGroup_le_decompositionSubgroup (B : ValuationSubring L) :
    B.inertiaGroup K ≤ B.decompositionSubgroup K := by
  rintro σ ⟨g, -, rfl⟩
  exact g.2

/-- Pulling `B.inertiaGroup K` back to `B.decompositionSubgroup K` recovers Mathlib's
`B.inertiaSubgroup K`. -/
@[simp]
theorem subgroupOf_inertiaGroup_decompositionSubgroup (B : ValuationSubring L) :
    (B.inertiaGroup K).subgroupOf (B.decompositionSubgroup K) = B.inertiaSubgroup K :=
  Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _

/-- Elementwise characterization of Mathlib's `ValuationSubring.inertiaSubgroup` in terms of
`B.nonunits` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.3)). -/
theorem mem_inertiaSubgroup_iff {B : ValuationSubring L} {g : B.decompositionSubgroup K} :
    g ∈ B.inertiaSubgroup K ↔ ∀ x ∈ B, g.1 x - x ∈ B.nonunits := by
  rw [inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff]
  constructor
  · intro h x hx
    have hx' :
        IsLocalRing.residue B (g • (⟨x, hx⟩ : B)) = IsLocalRing.residue B ⟨x, hx⟩ := by
      simpa using h (IsLocalRing.residue B ⟨x, hx⟩)
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← coe_mem_nonunits_iff] at hx'
    exact hx'
  · intro h ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    change IsLocalRing.residue B (g • x) = IsLocalRing.residue B x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    exact h x.1 x.2

/-- Characterization of `B.inertiaGroup K` in `L ≃ₐ[K] L` without an algebraicity hypothesis:
`σ ∈ G^i` iff `σ ∈ G^d` and `σ x - x ∈ B.nonunits` for all `x ∈ B`. -/
theorem mem_inertiaGroup_iff_mem_decompositionSubgroup_and {B : ValuationSubring L}
    {σ : L ≃ₐ[K] L} :
    σ ∈ B.inertiaGroup K ↔
      σ ∈ B.decompositionSubgroup K ∧ ∀ x ∈ B, σ x - x ∈ B.nonunits := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, mem_inertiaSubgroup_iff.mp hg⟩
  · rintro ⟨hσ, h⟩
    exact ⟨⟨σ, hσ⟩, mem_inertiaSubgroup_iff.mpr h, rfl⟩

/-- **Kuhlmann, §7.1, (7.3) and Theorem 7.2(b)**: for an algebraic extension `L/K`,
`σ ∈ L ≃ₐ[K] L` lies in the inertia group `B.inertiaGroup K` if and only if
`σ x - x ∈ B.nonunits` for every `x ∈ B`. -/
theorem mem_inertiaGroup_iff [Algebra.IsAlgebraic K L] {B : ValuationSubring L}
    {σ : L ≃ₐ[K] L} :
    σ ∈ B.inertiaGroup K ↔ ∀ x ∈ B, σ x - x ∈ B.nonunits := by
  rw [mem_inertiaGroup_iff_mem_decompositionSubgroup_and, and_iff_right_iff_imp]
  intro h
  have hle : σ • B ≤ B := by
    intro y hy
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def] at hy
    have hdiff := B.nonunits_subset (h (σ⁻¹ y) hy)
    have heq : y = σ⁻¹ y + (σ (σ⁻¹ y) - σ⁻¹ y) := by simp
    rw [heq]
    exact B.add_mem _ _ hy hdiff
  have hcomap : σ • B ∈ (B.comap (algebraMap K L)).lyingOver L :=
    smul_mem_lyingOver σ rfl
  exact MulAction.mem_stabilizer_iff.mpr (eq_of_le_of_mem_lyingOver hcomap rfl hle)

/-- **Kuhlmann, Corollary 7.4** (membership form for inertia groups): conjugacy of inertia groups
under `L ≃ₐ[K] L`. -/
theorem mem_inertiaGroup_smul_iff (ι σ : L ≃ₐ[K] L) (B : ValuationSubring L) :
    σ ∈ (ι • B).inertiaGroup K ↔ ι⁻¹ * σ * ι ∈ B.inertiaGroup K := by
  rw [mem_inertiaGroup_iff_mem_decompositionSubgroup_and,
    mem_inertiaGroup_iff_mem_decompositionSubgroup_and, mem_decompositionSubgroup_smul_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hιx : ι x ∈ ι • B := by
      rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
      simpa using hx
    have hmem := h (ι x) hιx
    rw [mem_nonunits_smul_iff, map_sub] at hmem
    simpa [AlgEquiv.mul_apply] using hmem
  · rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def] at hy
    rw [mem_nonunits_smul_iff, map_sub]
    simpa [AlgEquiv.mul_apply] using h (ι⁻¹ y) hy

/-- **Kuhlmann, Corollary 7.4** (subgroup form for inertia groups):
`(ι • B).inertiaGroup K = Subgroup.map (MulAut.conj ι).toMonoidHom (B.inertiaGroup K)`. -/
theorem inertiaGroup_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).inertiaGroup K =
      Subgroup.map (MulAut.conj ι).toMonoidHom (B.inertiaGroup K) := by
  ext σ
  rw [mem_inertiaGroup_smul_iff, Subgroup.mem_map]
  constructor
  · exact fun h ↦ ⟨ι⁻¹ * σ * ι, h, by simp [MulAut.conj_apply, mul_assoc]⟩
  · rintro ⟨τ, hτ, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hτ

/-- `B.inertiaGroup K` is invariant under conjugation by elements of `B.decompositionSubgroup K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.2(b), Lemma 7.6). -/
theorem conj_mem_inertiaGroup_of_mem_decompositionSubgroup {B : ValuationSubring L}
    {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ B.inertiaGroup K)
    (hτ : τ ∈ B.decompositionSubgroup K) :
    τ * σ * τ⁻¹ ∈ B.inertiaGroup K := by
  have hB : τ • B = B := MulAction.mem_stabilizer_iff.mp hτ
  rw [← hB, mem_inertiaGroup_smul_iff]
  simpa [mul_assoc] using hσ

/-- **Kuhlmann, Theorem 7.2(b)**: for an algebraic extension `L/K`, the inertia group is closed in
the Krull topology on `L ≃ₐ[K] L`. -/
theorem isClosed_inertiaGroup [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    IsClosed (B.inertiaGroup K : Set (L ≃ₐ[K] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro σ hσ
  have hnot : ¬ ∀ x ∈ B, σ x - x ∈ B.nonunits := by
    rwa [Set.mem_compl_iff, SetLike.mem_coe, mem_inertiaGroup_iff] at hσ
  push Not at hnot
  obtain ⟨x, hxB, hx⟩ := hnot
  have hopen : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) :=
    stabilizer_isOpen_of_isIntegral (K := K) x
  refine mem_nhds_iff.mpr ⟨σ • (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)),
    fun τ hτ ↦ ?_, hopen.smul σ, ⟨1, Subgroup.one_mem _, by simp⟩⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hτ
  have hτx : τ x = σ x := by
    have h1 : (σ⁻¹ * τ) x = x := MulAction.mem_stabilizer_iff.mp hτ
    calc τ x = σ ((σ⁻¹ * τ) x) := by simp
      _ = σ x := by rw [h1]
  rw [Set.mem_compl_iff, SetLike.mem_coe, mem_inertiaGroup_iff]
  intro hall
  exact hx (hτx ▸ hall x hxB)

end Basic

end ValuationSubring

namespace ValuativeRel

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The inertia group `G^i(L/K, v)` of a valued field extension `(L/K, v)` as a subgroup of
`L ≃ₐ[K] L` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.3)). -/
noncomputable abbrev inertiaGroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : Subgroup (L ≃ₐ[K] L) :=
  (valuation L).valuationSubring.inertiaGroup K

/-- The inertia group is contained in the decomposition group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem inertiaGroup_le_decompositionSubgroup [ValuativeRel L] :
    inertiaGroup K (L := L) ≤ (valuation L).valuationSubring.decompositionSubgroup K :=
  ValuationSubring.inertiaGroup_le_decompositionSubgroup _

/-- Membership in `(valuation L).valuationSubring.nonunits` in terms of `valuation L x < 1`. -/
theorem mem_nonunits_valuationSubring_iff_valuation_lt_one [ValuativeRel L] {x : L} :
    x ∈ (valuation L).valuationSubring.nonunits ↔ valuation L x < 1 := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  constructor
  · rintro (rfl | hinv)
    · simp
    · by_contra hge
      rw [not_lt] at hge
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hge
      have hpos : 0 < valuation L x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
      have hle : valuation L x⁻¹ ≤ 1 := by
        rw [map_inv₀, inv_le_one₀ hpos]
        exact hge
      exact hinv hle
  · intro hlt
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · refine Or.inr fun hmem ↦ ?_
      have hpos : 0 < valuation L x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
      have hle : valuation L x⁻¹ ≤ 1 := hmem
      rw [map_inv₀, inv_le_one₀ hpos] at hle
      exact (not_lt.mpr hle) hlt

/-- Membership in `(valuation L).valuationSubring.nonunits` in terms of `x <ᵥ 1`. -/
theorem mem_nonunits_valuationSubring_iff_vlt_one [ValuativeRel L] {x : L} :
    x ∈ (valuation L).valuationSubring.nonunits ↔ x <ᵥ 1 := by
  rw [mem_nonunits_valuationSubring_iff_valuation_lt_one, ← map_one (valuation L),
    ← (valuation L).vlt_iff_lt]

/-- **Kuhlmann, §7.1, (7.3)** (`valuation` form): for an algebraic extension `L/K`, `σ ∈ G^i` if
and only if `valuation L (σ x - x) < 1` for all `x ∈ 𝒪[L]`. -/
theorem mem_inertiaGroup_iff_valuation_lt [Algebra.IsAlgebraic K L] [ValuativeRel L]
    {σ : L ≃ₐ[K] L} :
    σ ∈ inertiaGroup K (L := L) ↔ ∀ x ∈ 𝒪[L], valuation L (σ x - x) < 1 := by
  rw [inertiaGroup, ValuationSubring.mem_inertiaGroup_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_nonunits_valuationSubring_iff_valuation_lt_one]
  rfl

/-- **Kuhlmann, §7.1, (7.3)** (`vlt` form): for an algebraic extension `L/K`, `σ ∈ G^i` if and
only if `σ x - x <ᵥ 1` for all `x : L` with `x ≤ᵥ 1`. -/
theorem mem_inertiaGroup_iff_vlt [Algebra.IsAlgebraic K L] [ValuativeRel L] {σ : L ≃ₐ[K] L} :
    σ ∈ inertiaGroup K (L := L) ↔ ∀ x : L, x ≤ᵥ 1 → σ x - x <ᵥ 1 := by
  rw [inertiaGroup, ValuationSubring.mem_inertiaGroup_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_nonunits_valuationSubring_iff_vlt_one]
  have hx : x ∈ (valuation L).valuationSubring ↔ x ≤ᵥ 1 := by
    rw [Valuation.mem_valuationSubring_iff, ← map_one (valuation L), ← (valuation L).vle_iff_le]
  rw [hx]

/-- **Kuhlmann, Theorem 7.2(b)** (`ValuativeRel` form): for an algebraic extension `L/K`, the
inertia group is closed in the Krull topology. -/
theorem isClosed_inertiaGroup [Algebra.IsAlgebraic K L] [ValuativeRel L] :
    IsClosed (inertiaGroup K (L := L) : Set (L ≃ₐ[K] L)) :=
  ValuationSubring.isClosed_inertiaGroup _

/-- **Kuhlmann, Corollary 7.4** (`ValuativeRel` form): conjugacy of inertia groups under the Galois
action on `ValuativeRel L`. -/
theorem inertiaGroup_smul [w : ValuativeRel L] (ι : L ≃ₐ[K] L) :
    (letI := ι • w; inertiaGroup K (L := L)) =
      Subgroup.map (MulAut.conj ι).toMonoidHom (inertiaGroup K (L := L)) := by
  have hB : (letI := ι • w; (valuation L).valuationSubring) =
      ι • (valuation L).valuationSubring := by
    simpa [valuationSubringEquiv_apply] using valuationSubringEquiv_smul ι w
  change (letI := ι • w; (valuation L).valuationSubring.inertiaGroup K) = _
  rw [hB]
  exact ValuationSubring.inertiaGroup_smul ι (valuation L).valuationSubring

end Basic

end ValuativeRel

namespace ValuativeExtension

section ReductionHom

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- An element of the decomposition subgroup restricts to an `𝒪[K]`-algebra automorphism of
`𝒪[L]`. -/
noncomputable def integerAlgEquivOfDecomposition
    (g : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) :
    𝒪[L] ≃ₐ[𝒪[K]] 𝒪[L] where
  toFun x := ⟨g.1 x.1, (ValuationSubring.mem_decompositionSubgroup_iff_forall_mem.mp g.2 x.1).mpr
    x.2⟩
  invFun x := ⟨g.1.symm x.1,
    (ValuationSubring.mem_decompositionSubgroup_iff_forall_mem.mp g.2 (g.1.symm x.1)).mp
      (by simp)⟩
  left_inv x := Subtype.ext (g.1.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.1.apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul g.1 _ _)
  map_add' _ _ := Subtype.ext (map_add g.1 _ _)
  commutes' a := Subtype.ext (g.1.commutes a.1)

/-- The underlying action of `integerAlgEquivOfDecomposition K L g` on `L` is `g.1`. -/
@[simp]
theorem coe_integerAlgEquivOfDecomposition
    (g : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) (x : 𝒪[L]) :
    (integerAlgEquivOfDecomposition K L g x : L) = g.1 x.1 :=
  rfl

/-- **Kuhlmann, §7.1, (7.2)**: the reduction homomorphism from the decomposition group
`G^d(L/K, v)` to `𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]`, induced on residue fields by the action of `G^d`
on `𝒪[L]`. -/
noncomputable def residueAutHom :
    (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K →*
      (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) where
  toFun g := IsLocalRing.ResidueField.mapAlgEquiv' (integerAlgEquivOfDecomposition K L g)
  map_one' := by
    ext ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    rw [IsLocalRing.ResidueField.mapAlgEquiv'_residue]
    rfl
  map_mul' g₁ g₂ := by
    ext ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    simp only [AlgEquiv.mul_apply, IsLocalRing.ResidueField.mapAlgEquiv'_residue]
    rfl

/-- Evaluating `residueAutHom K L g` on the residue of `x ∈ 𝒪[L]` applies
`integerAlgEquivOfDecomposition K L g` before taking the residue. -/
@[simp]
theorem residueAutHom_apply_residue
    (g : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) (x : 𝒪[L]) :
    residueAutHom K L g (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue 𝒪[L] (integerAlgEquivOfDecomposition K L g x) :=
  rfl

private theorem mem_maximalIdeal_integer_iff (x : 𝒪[L]) :
    x ∈ IsLocalRing.maximalIdeal 𝒪[L] ↔
      (x : L) ∈ (ValuativeRel.valuation L).valuationSubring.nonunits := by
  let e := integerEquivValuationSubring L
  have hunit : IsUnit x ↔ IsUnit (e x) :=
    ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
  exact ValuationSubring.coe_mem_nonunits_iff.symm

/-- The kernel of the reduction homomorphism `residueAutHom K L` coincides with Mathlib's
`ValuationSubring.inertiaSubgroup` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation],
§7.1, (7.2)–(7.3)). -/
theorem ker_residueAutHom :
    (residueAutHom K L).ker = (ValuativeRel.valuation L).valuationSubring.inertiaSubgroup K := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, ValuationSubring.mem_inertiaSubgroup_iff]
  constructor
  · intro h x hx
    have hres := h (IsLocalRing.residue 𝒪[L] ⟨x, hx⟩)
    rw [residueAutHom_apply_residue, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_integer_iff] at hres
    exact hres
  · intro h ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    rw [residueAutHom_apply_residue, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_integer_iff]
    exact h x.1 x.2

/-- The image in `L ≃ₐ[K] L` of the kernel of `residueAutHom K L` equals
`ValuativeRel.inertiaGroup`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.2)–(7.3)). -/
theorem map_ker_residueAutHom :
    (residueAutHom K L).ker.map
        ((ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K).subtype =
      ValuativeRel.inertiaGroup K (L := L) := by
  rw [ker_residueAutHom]
  rfl

end ReductionHom

end ValuativeExtension
