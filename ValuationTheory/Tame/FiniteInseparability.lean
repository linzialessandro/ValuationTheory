/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Complete
public import ValuationTheory.Tame.ValuationBasis

/-!
# Finite degree of inseparability (Kuhlmann, §14.2)

This file formalizes **Kuhlmann, Theorem 14.5(a)–(b)**, **Lemma 14.7**,
**Corollary 14.8**, and **Lemma 14.9** for valued fields of characteristic
`p > 0` and finite degree of inseparability `[K : K^p]`:
* **Theorem 14.5(a)–(b)**: `K` is inseparably defectless iff `(K | K^p, v)` is
  defectless (equivalently `[K : K^p] = (vK : p vK) [𝓀[K] : 𝓀[K]^p]`), iff
  `(K^{1/p} | K, v)` is defectless.
* **Lemma 14.7** (and **Lemma 14.9**): for a finite extension `(L | K, v)`,
  `K` is inseparably defectless of finite degree of inseparability iff `L` is.
* **Corollary 14.8**: a valued field of finite degree of inseparability is
  inseparably defectless iff it admits a valuation `p`-basis.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.5,
  Lemma 14.7, Corollary 14.8, Lemma 14.9.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u v

namespace ValuativeRel

private theorem residue_eq_zero_iff_val_lt_one
    {A : Type*} [Field A] [ValuativeRel A] (x : 𝒪[A]) :
    IsLocalRing.residue 𝒪[A] x = 0 ↔ valuation A (x : A) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation A)).isUnit_iff_valuation_eq_one]
  exact ⟨fun h ↦ lt_of_le_of_ne x.2 h, fun h ↦ h.ne⟩

/-- Converse of Kuhlmann, Lemma 6.17 for unique extensions: if `L / K` admits a
valuation basis, then `L / K` is defectless. -/
theorem isDefectlessIn_of_isValuationBasis
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L] [Subsingleton (extensions K L)]
    {ι : Type*} [Fintype ι] {b : ι → L}
    (hb : IsValuationBasis (K := K) b) :
    IsDefectlessIn K L := by
  classical
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := K) (L := L)]
  refine le_antisymm (ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)) ?_
  have hcard_eq : Module.finrank K L = Fintype.card ι :=
    Module.finrank_eq_card_basis
      (Module.Basis.mk (linearIndependent_of_isValuationBasis hb) (eq_top_iff.mp hb.2.1))
  rw [hcard_eq]
  let Q := valueGroupQuotient K L
  have : Finite Q := finite_valueGroup_quotient (K := K) (L := L)
  have : Fintype Q := Fintype.ofFinite Q
  have hQcard : Fintype.card Q = ramificationIdx K L := by
    rw [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let qmap : ι → Q := fun i ↦
    QuotientGroup.mk (Units.mk0 (valuation L (b i)) ((valuation L).ne_zero_iff.mpr (hb.1 i)))
  have hfiber : ∀ q : Q, (Finset.univ.filter fun i ↦ qmap i = q).card ≤ inertiaDeg K L := by
    intro q
    set S := Finset.univ.filter fun i ↦ qmap i = q
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hS
      have hq0 : qmap i0 = q := (Finset.mem_filter.mp hi0).2
      have hd_ex : ∀ i : S, ∃ d : K, d ≠ 0 ∧
          valuation L (algebraMap K L d * b i.1) = valuation L (b i0) := by
        intro i
        have hqi : qmap i.1 = qmap i0 := (Finset.mem_filter.mp i.2).2.trans hq0.symm
        obtain ⟨c, hc⟩ :=
          (valueGroupQuotient_eq_iff (F := K) (E := L) (hb.1 i.1) (hb.1 i0)).mp hqi
        have hc0 : c ≠ 0 := fun h0 ↦ ((valuation L).ne_zero_iff.mpr (hb.1 i.1))
          (by rw [h0, map_zero, map_zero, zero_mul] at hc; exact hc)
        refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
        rw [map_mul, ← mapValueGroupWithZero_valuation, map_inv₀, map_inv₀, hc, ← mul_assoc,
          inv_mul_cancel₀ ((map_ne_zero_iff _
            (mapValueGroupWithZero_strictMono (A := K) (B := L)).injective).mpr
            ((valuation K).ne_zero_iff.mpr hc0)), one_mul]
      choose d hd0 hdval using hd_ex
      let u : S → L := fun i ↦ algebraMap K L (d i) * b i.1 / b i0
      have hu : ∀ i : S, valuation L (u i) = 1 := fun i ↦ by
        rw [map_div₀, hdval i, div_self ((valuation L).ne_zero_iff.mpr (hb.1 i0))]
      have hli : LinearIndependent 𝓀[K] (fun i : S ↦ residueOfValOne (hu i)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i1
        by_contra hg1
        choose r hr using fun i : S ↦ IsLocalRing.residue_surjective (R := 𝒪[K]) (g i)
        have hr1 : valuation K (r i1 : K) = 1 := by
          have hnotlt : ¬ valuation K (r i1 : K) < 1 := fun hlt ↦
            hg1 (hr i1 ▸ (residue_eq_zero_iff_val_lt_one (r i1)).mpr hlt)
          exact le_antisymm (r i1).2 (not_lt.mp hnotlt)
        have hres0 : IsLocalRing.residue 𝒪[L]
            (∑ i : S, algebraMap 𝒪[K] 𝒪[L] (r i) * (⟨u i, (hu i).le⟩ : 𝒪[L])) =
            0 := by
          rw [map_sum]
          have : ∀ i : S, IsLocalRing.residue 𝒪[L]
              (algebraMap 𝒪[K] 𝒪[L] (r i) * (⟨u i, (hu i).le⟩ : 𝒪[L])) =
              g i • residueOfValOne (hu i) := fun i ↦ by
            rw [map_mul, Algebra.smul_def, ← hr i, IsLocalRing.ResidueField.algebraMap_residue]
            rfl
          simp_rw [this]; exact hg
        have hval_lt : valuation L (∑ i : S, algebraMap K L (r i : K) * u i) < 1 := by
          simpa using (residue_eq_zero_iff_val_lt_one _).mp hres0
        have hbi0_pos : 0 < valuation L (b i0) :=
          lt_of_le_of_ne zero_le ((valuation L).ne_zero_iff.mpr (hb.1 i0)).symm
        have hmul_lt : valuation L (∑ i : S, algebraMap K L ((r i : K) * d i) * b i.1) <
            valuation L (b i0) := by
          have h := mul_lt_mul_of_pos_right hval_lt hbi0_pos
          rw [one_mul, ← map_mul, Finset.sum_mul] at h
          have heq : (∑ i : S, algebraMap K L (r i : K) * u i * b i0) =
              ∑ i : S, algebraMap K L ((r i : K) * d i) * b i.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [u, map_mul]
            rw [mul_assoc, div_mul_cancel₀ _ (hb.1 i0), mul_assoc]
          rwa [heq] at h
        let coeff : ι → K := fun j ↦
          if hj : j ∈ S then (r ⟨j, hj⟩ : K) * d ⟨j, hj⟩ else 0
        have hsum_eq : ∑ j : ι, algebraMap K L (coeff j) * b j =
            ∑ i : S, algebraMap K L ((r i : K) * d i) * b i.1 := by
          have hfilt : ∑ j : ι, algebraMap K L (coeff j) * b j =
              ∑ j ∈ S, algebraMap K L (coeff j) * b j :=
            (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [coeff, hj]).symm
          rw [hfilt, ← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff, i.2]
        have hle_sum : valuation L (algebraMap K L (coeff i1.1) * b i1.1) ≤
            valuation L (∑ j : ι, algebraMap K L (coeff j) * b j) := by
          rw [hb.2.2 coeff]
          exact Finset.le_sup (f := fun j ↦ valuation L (algebraMap K L (coeff j) * b j))
            (Finset.mem_univ i1.1)
        have hterm : valuation L (algebraMap K L (coeff i1.1) * b i1.1) = valuation L (b i0) := by
          simp only [coeff, i1.2, ↓reduceDIte, map_mul, mul_assoc]
          rw [← mapValueGroupWithZero_valuation, hr1, map_one, one_mul, ← map_mul, hdval i1]
        rw [hterm, hsum_eq] at hle_sum
        exact (not_le_of_gt hmul_lt) hle_sum
      have : Module.Finite 𝓀[K] 𝓀[L] := finite_residueField_extension (K := K) (L := L)
      simpa [inertiaDeg, Fintype.card_coe] using hli.fintype_card_le_finrank
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _
  calc
    Fintype.card ι = ∑ q : Q, (Finset.univ.filter fun i ↦ qmap i = q).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := qmap) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
    _ ≤ ∑ _q : Q, inertiaDeg K L := Finset.sum_le_sum fun q _ ↦ hfiber q
    _ = ramificationIdx K L * inertiaDeg K L := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hQcard]

section FiniteInsep

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The ramification index of `K / K^p` equals the index `(vK : p vK)` of the
`p`-th power subgroup in `(ValueGroupWithZero K)ˣ`. (Kuhlmann, Theorem 14.5) -/
theorem ramificationIdx_pthPowers_eq_pow_index :
    letI := pthPowersValuativeRel K p
    haveI := valuativeExtension_pthPowers (K := K) (p := p)
    ramificationIdx (pthPowers K p) K =
      (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index := by
  let := pthPowersValuativeRel K p; have := valuativeExtension_pthPowers (K := K) (p := p)
  rw [ramificationIdx]; congr 1; ext γ; constructor
  · rintro ⟨δ, rfl⟩
    obtain ⟨x, hx⟩ := valuation_surjective (K := pthPowers K p) (δ : ValueGroupWithZero _)
    have hx0 : x ≠ 0 := fun h0 ↦ δ.ne_zero (by rw [← hx, h0, map_zero])
    obtain ⟨y, hy⟩ := mem_pthPowers.mp x.2
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by
      rw [← hy, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
    refine ⟨Units.mk0 (valuation K y) ((valuation K).ne_zero_iff.mpr hy0), Units.ext ?_⟩
    change (valuation K y) ^ p = mapValueGroupWithZero (pthPowers K p) K (δ : _)
    rw [← map_pow, hy, ← hx, mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K)]
    rfl
  · rintro ⟨ξ, rfl⟩
    obtain ⟨y, hy⟩ := valuation_surjective (K := K) (ξ : ValueGroupWithZero K)
    have hy0 : y ≠ 0 := fun h0 ↦ ξ.ne_zero (by rw [← hy, h0, map_zero])
    let x : pthPowers K p := ⟨y ^ p, ⟨y, rfl⟩⟩
    have hx0 : x ≠ 0 := Subtype.coe_ne_coe.mp (pow_ne_zero p hy0)
    refine ⟨Units.mk0 (valuation (pthPowers K p) x)
      ((valuation (pthPowers K p)).ne_zero_iff.mpr hx0), Units.ext ?_⟩
    change mapValueGroupWithZero (pthPowers K p) K (valuation (pthPowers K p) x) =
      (ξ : ValueGroupWithZero K) ^ p
    rw [mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K), ← hy, ← map_pow]
    rfl

/-- The inertia degree of `K / K^p` equals `[𝓀[K] : 𝓀[K]^p]`. (Kuhlmann, Theorem 14.5) -/
theorem inertiaDeg_pthPowers_eq_finrank_pthPowers :
    letI := pthPowersValuativeRel K p
    haveI := valuativeExtension_pthPowers (K := K) (p := p)
    haveI := charP_residueField_of_charP (K := K) (p := p)
    inertiaDeg (pthPowers K p) K = Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] := by
  let := pthPowersValuativeRel K p; have := valuativeExtension_pthPowers (K := K) (p := p)
  have := charP_residueField_of_charP (K := K) (p := p)
  have hmem : ∀ r : 𝓀[pthPowers K p],
      algebraMap 𝓀[pthPowers K p] 𝓀[K] r ∈ pthPowers 𝓀[K] p := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[pthPowers K p]) r
    obtain ⟨y, hy⟩ := mem_pthPowers.mp (x : pthPowers K p).2
    have hyO : valuation K y ≤ 1 := by
      by_contra hnot
      have hgt : 1 < valuation K (y ^ p) := by
        rw [map_pow]; exact one_lt_pow₀ (lt_of_not_ge hnot) (Fact.out : p.Prime).ne_zero
      have hle : valuation K (y ^ p) ≤ 1 := by
        have h := (mapValueGroupWithZero_strictMono (A := pthPowers K p) (B := K)).le_iff_le.mpr
          ((Valuation.mem_integer_iff _ _).mp x.property)
        rw [map_one, mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K)] at h
        rw [hy]; exact h
      exact (not_le_of_gt hgt) hle
    refine mem_pthPowers.mpr ⟨IsLocalRing.residue 𝒪[K] ⟨y, hyO⟩, ?_⟩
    rw [← map_pow, IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext hy)
  let f : 𝓀[pthPowers K p] →+* pthPowers 𝓀[K] p :=
    (algebraMap 𝓀[pthPowers K p] 𝓀[K]).codRestrict (pthPowers 𝓀[K] p) hmem
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦
        (algebraMap 𝓀[pthPowers K p] 𝓀[K]).injective (congrArg Subtype.val hab),
      fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := mem_pthPowers.mp hs
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) t
    let x : pthPowers K p := ⟨(y : K) ^ p, ⟨(y : K), rfl⟩⟩
    have hxO : valuation (pthPowers K p) x ≤ 1 := by
      apply (mapValueGroupWithZero_strictMono (A := pthPowers K p) (B := K)).le_iff_le.mp
      rw [map_one, mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K)]
      change valuation K ((y : K) ^ p) ≤ 1
      rw [map_pow]; exact pow_le_one₀ zero_le y.2
    refine ⟨IsLocalRing.residue 𝒪[pthPowers K p] ⟨x, hxO⟩, Subtype.ext ?_⟩
    change algebraMap 𝓀[pthPowers K p] 𝓀[K]
      (IsLocalRing.residue 𝒪[pthPowers K p] ⟨x, hxO⟩) = (IsLocalRing.residue 𝒪[K] y) ^ p
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow (IsLocalRing.residue 𝒪[K])]
    exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext rfl)
  let eBase : 𝓀[pthPowers K p] ≃+* pthPowers 𝓀[K] p := RingEquiv.ofBijective f hf_bij
  exact Algebra.finrank_eq_of_equiv_equiv eBase (RingEquiv.refl 𝓀[K]) (RingHom.ext fun _ ↦ rfl)

/-- **Kuhlmann, Theorem 14.5(a)** (defectless form): for `[K : K^p] < ∞`,
`K` is inseparably defectless iff `(K | K^p, v)` is defectless. -/
theorem isInseparablyDefectless_iff_isDefectlessIn_pthPowers
    [FiniteDimensional (pthPowers K p) K] :
    letI := pthPowersValuativeRel K p
    IsInseparablyDefectless K ↔ IsDefectlessIn (pthPowers K p) K := by
  let := pthPowersValuativeRel K p
  rw [isInseparablyDefectless_iff_isDefectlessOverPthPowers (K := K) (p := p)]
  refine ⟨fun h ↦ (isDefectlessIn_congr IntermediateField.topEquiv).mp (h ⊤),
    fun h M _ ↦ IsDefectlessIn.of_tower (pthPowers K p) M K h⟩

/-- **Kuhlmann, Theorem 14.5(a)** (equality form): for `[K : K^p] < ∞`,
`K` is inseparably defectless iff
`[K : K^p] = (vK : p vK) * [𝓀[K] : 𝓀[K]^p]`. -/
theorem isInseparablyDefectless_iff_finrank_pthPowers_eq
    [FiniteDimensional (pthPowers K p) K] :
    haveI := charP_residueField_of_charP (K := K) (p := p)
    IsInseparablyDefectless K ↔
      Module.finrank (pthPowers K p) K =
        (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index *
          Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] := by
  let := pthPowersValuativeRel K p; have := valuativeExtension_pthPowers (K := K) (p := p)
  have := charP_residueField_of_charP (K := K) (p := p)
  rw [isInseparablyDefectless_iff_isDefectlessIn_pthPowers (K := K) (p := p),
    isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := pthPowers K p) (L := K),
    ramificationIdx_pthPowers_eq_pow_index (K := K) (p := p),
    inertiaDeg_pthPowers_eq_finrank_pthPowers (K := K) (p := p), eq_comm]

omit [ValuativeRel K] in
/-- When `[K : K^p] < ∞`, the `p`-th root field `K^{1/p}` is finite over `K`.
(Kuhlmann, Theorem 14.5) -/
theorem finiteDimensional_pthRootField_of_finiteDimensional_pthPowers
    [FiniteDimensional (pthPowers K p) K] :
    FiniteDimensional K (pthRootField (K := K) (p := p)) := by
  let eA : pthPowers K p ≃+* K := (frobeniusEquivPthPowers (K := K) (p := p)).symm
  let eB : K ≃+* pthRootField (K := K) (p := p) := (pthRootFieldEquiv (K := K) (p := p)).symm
  have hcomm : (algebraMap K (pthRootField (K := K) (p := p))).comp eA.toRingHom =
      eB.toRingHom.comp (algebraMap (pthPowers K p) K) := by
    refine RingHom.ext fun c ↦ (pthRootFieldEquiv (K := K) (p := p)).injective ?_
    apply (algebraMap K (AlgebraicClosure K)).injective
    change algebraMap K (AlgebraicClosure K)
      (pthRootToBase (algebraMap K (pthRootField K) (eA c))) =
      algebraMap K (AlgebraicClosure K) (pthRootFieldEquiv (eB (c : K)))
    rw [algebraMap_pthRootToBase, (pthRootFieldEquiv (K := K) (p := p)).apply_symm_apply]
    change (algebraMap K (AlgebraicClosure K) (eA c)) ^ p =
      algebraMap K (AlgebraicClosure K) (c : K)
    rw [← map_pow]
    exact congrArg (algebraMap K (AlgebraicClosure K))
      (congrArg Subtype.val ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply c))
  have hrank : Module.finrank (pthPowers K p) K =
      Module.finrank K (pthRootField (K := K) (p := p)) :=
    Algebra.finrank_eq_of_equiv_equiv eA eB hcomm
  exact Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)

/-- **Kuhlmann, Theorem 14.5(b)**: for `[K : K^p] < ∞`, `K` is inseparably
defectless iff `(K^{1/p} | K, v)` is defectless. -/
theorem isInseparablyDefectless_iff_isDefectlessIn_pthRootField
    [FiniteDimensional (pthPowers K p) K] :
    haveI := finiteDimensional_pthRootField_of_finiteDimensional_pthPowers
      (K := K) (p := p)
    IsInseparablyDefectless K ↔
      IsDefectlessIn K (pthRootField (K := K) (p := p)) := by
  have := finiteDimensional_pthRootField_of_finiteDimensional_pthPowers (K := K) (p := p)
  rw [isInseparablyDefectless_iff_isDefectlessInPthRootField (K := K) (p := p)]
  refine ⟨fun h ↦ h (pthRootField K) le_rfl, fun h L _ hL ↦ ?_⟩
  let M := IntermediateField.extendScalars hL
  let eM : M ≃ₐ[K] pthRootField (K := K) (p := p) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K M := eM.symm.toLinearEquiv.finiteDimensional
  exact IsDefectlessIn.of_tower K L M ((isDefectlessIn_congr eM).mpr h)

/-- A **valuation `p`-basis** of `K` is a valuation basis of `(K | K^p, v)`
(Kuhlmann, §14.2, before Corollary 14.8). -/
def IsValuationPBasis {ι : Type*} [Fintype ι] (b : ι → K) : Prop :=
  letI := pthPowersValuativeRel K p
  haveI := valuativeExtension_pthPowers (K := K) (p := p)
  IsValuationBasis (K := pthPowers K p) b

/-- **Kuhlmann, Corollary 14.8**: a valued field of finite degree of
inseparability is inseparably defectless iff it admits a valuation `p`-basis. -/
theorem isInseparablyDefectless_iff_exists_isValuationPBasis
    [FiniteDimensional (pthPowers K p) K] :
    IsInseparablyDefectless K ↔
      ∃ b : Fin (Module.finrank (pthPowers K p) K) → K,
        IsValuationPBasis (K := K) (p := p) b := by
  let := pthPowersValuativeRel K p; have := valuativeExtension_pthPowers (K := K) (p := p)
  rw [isInseparablyDefectless_iff_isDefectlessIn_pthPowers (K := K) (p := p)]
  exact ⟨fun h ↦ exists_isValuationBasis_of_isDefectlessIn h,
    fun ⟨_, hb⟩ ↦ isDefectlessIn_of_isValuationBasis hb⟩

end FiniteInsep

section FiniteExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]

private def pthPowersMapHom : pthPowers K p →+* pthPowers L p :=
  ((algebraMap K L).comp (algebraMap (pthPowers K p) K)).codRestrict (pthPowers L p) fun x ↦ by
    obtain ⟨y, hy⟩ := mem_pthPowers.mp x.2
    exact mem_pthPowers.mpr ⟨algebraMap K L y, by rw [← map_pow, hy]; rfl⟩

private theorem finrank_pthPowers_map [FiniteDimensional K L] :
    letI : Algebra (pthPowers K p) (pthPowers L p) := (pthPowersMapHom (K := K) (L := L)).toAlgebra
    Module.finrank K L = Module.finrank (pthPowers K p) (pthPowers L p) := by
  let : Algebra (pthPowers K p) (pthPowers L p) := (pthPowersMapHom (K := K) (L := L)).toAlgebra
  have hcomm : (algebraMap (pthPowers K p) (pthPowers L p)).comp
        (frobeniusEquivPthPowers (K := K) (p := p)).toRingHom =
      (frobeniusEquivPthPowers (K := L) (p := p)).toRingHom.comp (algebraMap K L) :=
    RingHom.ext fun c ↦ Subtype.ext (map_pow (algebraMap K L) c p)
  exact Algebra.finrank_eq_of_equiv_equiv
    (frobeniusEquivPthPowers (K := K) (p := p)) (frobeniusEquivPthPowers (K := L) (p := p)) hcomm

/-- **Kuhlmann, Lemma 24.32** (finiteness): a finite extension `L / K` of
characteristic `p` has finite degree of inseparability iff `K` does. -/
theorem finiteDimensional_pthPowers_iff_of_finiteDimensional
    [FiniteDimensional K L] :
    FiniteDimensional (pthPowers K p) K ↔
      FiniteDimensional (pthPowers L p) L := by
  let : Algebra (pthPowers K p) L :=
    ((algebraMap K L).comp (algebraMap (pthPowers K p) K)).toAlgebra
  have : IsScalarTower (pthPowers K p) K L := ⟨fun a b c ↦ mul_smul (a : K) b c⟩
  let : Algebra (pthPowers K p) (pthPowers L p) := (pthPowersMapHom (K := K) (L := L)).toAlgebra
  have : IsScalarTower (pthPowers K p) (pthPowers L p) L := ⟨fun a b c ↦ by
    change (algebraMap K L (a : K) * (b : L)) * c = (a : K) • ((b : L) * c)
    rw [Algebra.smul_def, mul_assoc]⟩
  have : FiniteDimensional (pthPowers K p) (pthPowers L p) :=
    Module.finite_of_finrank_pos (finrank_pthPowers_map (K := K) (L := L) (p := p) ▸
      Module.finrank_pos)
  exact ⟨fun _ ↦ have := FiniteDimensional.trans (pthPowers K p) K L;
      FiniteDimensional.right (pthPowers K p) (pthPowers L p) L,
    fun _ ↦ have := FiniteDimensional.trans (pthPowers K p) (pthPowers L p) L;
      FiniteDimensional.left (pthPowers K p) K L⟩

/-- **Kuhlmann, Lemma 24.32** (equality): a finite extension `L / K` of
characteristic `p` preserves the degree of inseparability `[K : K^p]`. -/
theorem finrank_pthPowers_eq_of_finiteDimensional
    [FiniteDimensional K L] :
    Module.finrank (pthPowers K p) K = Module.finrank (pthPowers L p) L := by
  by_cases hfin : FiniteDimensional (pthPowers K p) K
  · have : FiniteDimensional (pthPowers L p) L :=
      (finiteDimensional_pthPowers_iff_of_finiteDimensional (K := K) (L := L) (p := p)).mp hfin
    let : Algebra (pthPowers K p) L :=
      ((algebraMap K L).comp (algebraMap (pthPowers K p) K)).toAlgebra
    have : IsScalarTower (pthPowers K p) K L := ⟨fun a b c ↦ mul_smul (a : K) b c⟩
    let : Algebra (pthPowers K p) (pthPowers L p) :=
      (pthPowersMapHom (K := K) (L := L)).toAlgebra
    have : IsScalarTower (pthPowers K p) (pthPowers L p) L := ⟨fun a b c ↦ by
      change (algebraMap K L (a : K) * (b : L)) * c = (a : K) • ((b : L) * c)
      rw [Algebra.smul_def, mul_assoc]⟩
    have hrank := finrank_pthPowers_map (K := K) (L := L) (p := p)
    have : FiniteDimensional (pthPowers K p) (pthPowers L p) :=
      Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
    have hmul : Module.finrank (pthPowers K p) K * Module.finrank K L =
        Module.finrank K L * Module.finrank (pthPowers L p) L := by
      rw [Module.finrank_mul_finrank (pthPowers K p) K L, hrank,
        Module.finrank_mul_finrank (pthPowers K p) (pthPowers L p) L]
    rw [mul_comm] at hmul; exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  · have hfinL : ¬ FiniteDimensional (pthPowers L p) L := fun hL ↦
      hfin ((finiteDimensional_pthPowers_iff_of_finiteDimensional
        (K := K) (L := L) (p := p)).mpr hL)
    rw [Nat.eq_zero_of_not_pos fun hpos ↦ hfin (Module.finite_of_finrank_pos hpos),
      Nat.eq_zero_of_not_pos fun hpos ↦ hfinL (Module.finite_of_finrank_pos hpos)]

omit [Fact (Nat.Prime p)] in
/-- For a finite-index subgroup `H` of a torsion-free commutative group `G`,
`[G : G^p] = [H : H^p]`. (Kuhlmann, Theorem 14.5) -/
theorem pow_range_index_eq_of_finite_index
    {G : Type*} [CommGroup G] (htf : ∀ g : G, g ^ p = 1 → g = 1)
    (H : Subgroup G) (hfin : H.index ≠ 0) :
    (powMonoidHom (α := G) p).range.index = (powMonoidHom (α := H) p).range.index := by
  let φ : G →* G := powMonoidHom (α := G) p
  have hφ_inj : Function.Injective φ := fun a b hab ↦ mul_inv_eq_one.mp (htf (a * b⁻¹) (by
    rw [mul_pow, inv_pow, show a ^ p = b ^ p from hab, mul_inv_cancel]))
  let Gp : Subgroup G := φ.range
  let Hp : Subgroup G := H.map φ
  have hHpH : Hp ≤ H := fun _ ⟨h, hh, hEq⟩ ↦ hEq ▸ pow_mem hh p
  have hHpGp : Hp ≤ Gp := fun _ ⟨h, _, hEq⟩ ↦ ⟨h, hEq⟩
  have hrelH : Hp.relIndex H = (powMonoidHom (α := H) p).range.index := by
    rw [Subgroup.relIndex]; congr 1; ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, MonoidHom.mem_range, Hp, φ,
      powMonoidHom_apply]
    exact ⟨fun ⟨h, hh, hEq⟩ ↦ ⟨⟨h, hh⟩, Subtype.ext hEq⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, congrArg Subtype.val hy⟩⟩
  let e : G ≃* Gp := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hφ_inj (Subtype.ext_iff.mp h),
      fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hrelGp : Hp.relIndex Gp = H.index := by
    rw [Subgroup.relIndex, ← Subgroup.index_map_equiv H e]; congr 1; ext ⟨y, hy⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Hp, e]
    exact ⟨fun ⟨h, hh, hEq⟩ ↦ ⟨h, hh, Subtype.ext hEq⟩,
      fun ⟨h, hh, hEq⟩ ↦ ⟨h, hh, congrArg Subtype.val hEq⟩⟩
  have hmul : H.index * Gp.index = (powMonoidHom (α := H) p).range.index * H.index := by
    rw [← hrelH, Subgroup.relIndex_mul_index hHpH, ← Subgroup.relIndex_mul_index hHpGp, hrelGp]
  rw [mul_comm _ H.index] at hmul; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) hmul

/-- **Kuhlmann, Lemma 14.7**: for a finite extension `(L | K, v)` of valued
fields of characteristic `p > 0`, `K` is inseparably defectless and of finite
degree of inseparability iff `L` is. -/
theorem isInseparablyDefectless_and_finiteDimensional_pthPowers_iff
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L] :
    (IsInseparablyDefectless K ∧ FiniteDimensional (pthPowers K p) K) ↔
      (IsInseparablyDefectless L ∧ FiniteDimensional (pthPowers L p) L) := by
  have hfin_iff := finiteDimensional_pthPowers_iff_of_finiteDimensional (K := K) (L := L) (p := p)
  refine ⟨fun ⟨hK, hfinK⟩ ↦ ⟨?_, hfin_iff.mp hfinK⟩,
    fun ⟨hL, hfinL⟩ ↦ ⟨?_, hfin_iff.mpr hfinL⟩⟩
  all_goals
    have : FiniteDimensional (pthPowers K p) K := by
      first | exact hfinK | exact hfin_iff.mpr hfinL
    have : FiniteDimensional (pthPowers L p) L := by
      first | exact hfin_iff.mp hfinK | exact hfinL
    have := charP_residueField_of_charP (K := K) (p := p)
    have := charP_residueField_of_charP (K := L) (p := p)
    have : FiniteDimensional 𝓀[K] 𝓀[L] := finite_residueField_extension (K := K) (L := L)
    have hdeg := finrank_pthPowers_eq_of_finiteDimensional (K := K) (L := L) (p := p)
    have hres := finrank_pthPowers_eq_of_finiteDimensional (K := 𝓀[K]) (L := 𝓀[L]) (p := p)
    have hvg : (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index =
        (powMonoidHom (α := (ValueGroupWithZero L)ˣ) p).range.index := by
      let H : Subgroup (ValueGroupWithZero L)ˣ :=
        (Units.map (mapValueGroupWithZero K L).toMonoidHom).range
      have htf : ∀ g : (ValueGroupWithZero L)ˣ, g ^ p = 1 → g = 1 := fun g hg ↦
        Units.ext ((pow_left_inj₀ zero_le zero_le (Fact.out : p.Prime).ne_zero).mp
          (by simpa using congrArg Units.val hg))
      have hHfin : H.index ≠ 0 :=
        (Nat.zero_lt_one.trans_le (one_le_ramificationIdx (K := K) (L := L))).ne'
      rw [pow_range_index_eq_of_finite_index (p := p) htf H hHfin]
      let f : (ValueGroupWithZero K)ˣ →* (ValueGroupWithZero L)ˣ :=
        Units.map (mapValueGroupWithZero K L).toMonoidHom
      have hf_inj : Function.Injective f := fun a b hab ↦
        Units.ext ((mapValueGroupWithZero_strictMono (A := K) (B := L)).injective
          (congrArg Units.val hab))
      let e : (ValueGroupWithZero K)ˣ ≃* H := MulEquiv.ofBijective f.rangeRestrict
        ⟨fun a b h ↦ hf_inj (Subtype.ext_iff.mp h),
          fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
      rw [← Subgroup.index_map_equiv _ e]; congr 1; ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
      refine ⟨fun ⟨_, ⟨a, ha⟩, hEq⟩ ↦ ⟨e a, by rw [← map_pow, ha]; exact hEq⟩,
        fun ⟨b, hb⟩ ↦ ⟨(e.symm b) ^ p, ⟨e.symm b, rfl⟩, by
          change e _ = _; rw [map_pow, e.apply_symm_apply, hb]⟩⟩
    rw [isInseparablyDefectless_iff_finrank_pthPowers_eq (K := K) (p := p)] at *
    rw [isInseparablyDefectless_iff_finrank_pthPowers_eq (K := L) (p := p)] at *
    first | rwa [← hdeg, ← hvg, ← hres] | rwa [hdeg, hvg, hres]

/-- **Kuhlmann, Lemma 14.9**: for valued fields of finite degree of
inseparability, being inseparably defectless is inherited by every finite
extension. -/
theorem IsInseparablyDefectless.of_finiteDimensional
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L] [FiniteDimensional (pthPowers K p) K]
    (hK : IsInseparablyDefectless K) :
    IsInseparablyDefectless L :=
  ((isInseparablyDefectless_and_finiteDimensional_pthPowers_iff
    (K := K) (L := L) (p := p)).mp ⟨hK, inferInstance⟩).1

end FiniteExtension

end ValuativeRel
