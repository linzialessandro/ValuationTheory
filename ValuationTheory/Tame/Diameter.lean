/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ValuationIndependence
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.UpperLower.Basic

/-!
# The diameter of the conjugates (Kuhlmann, §13.3)

For a valued field `(K, v)` and an arbitrary extension of `v` to `K̃ = AlgebraicClosure K`
(`[ValuativeRel K̃] [ValuativeExtension K K̃]`, without assuming `[IsHenselian K]`), we define the
conjugates, diameter, Krasner constant, and distance to `K` in Mathlib's multiplicative convention
(additive `min`/`max`/`≥`/`∞` become multiplicative `sup`/`inf`/`≤`/`0`) and prove Kuhlmann §13.3:

* `ValuativeRel.diameter`, `ValuativeRel.kras`, `ValuativeRel.distance`.
* `ValuativeRel.isHenselian_tfae` (**Theorem 13.9**): equivalence of henselianity with the
  diameter and Krasner inequalities.
* `ValuativeRel.Iic_diameter_le_distance` (**Corollary 13.10**): `diam ≥ dist` (additively) when
  henselian.
* `ValuativeRel.valuation_sub_inv_finrank_mul_trace_le_diameter` (**Lemma 13.11 (Ax)**):
  `v(a - [K(a) : K]⁻¹ Tr_{K(a)|K}(a)) ≥ diam(a, K)` (additively) when `ringChar 𝓀[K] ∤ [K(a) : K]`.
* `ValuativeRel.distance_le_Iic_diameter`, `ValuativeRel.Iic_diameter_eq_distance`,
  `ValuativeRel.isGLB_diameter_of_charZero` (**Corollary 13.12**): in residue characteristic `0`,
  `diam ≤ dist` (additively), with equality when henselian.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.3 (Theorem 13.9–Corollary 13.12)
  and Theorem 9.1(7) (Krasner's Lemma).
-/

@[expose] public section

open Polynomial
open scoped IntermediateField Pointwise ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

section Definitions

/-- The set of `K`-conjugates `{ σ a | σ : K̃ ≃ₐ[K] K̃ }` of `a : K̃` is finite, as every conjugate
is a root of `minpoly K a`. (Kuhlmann, Theorem 13.9) -/
theorem finite_range_conjugates (a : K̃) :
    (Set.range fun σ : K̃ ≃ₐ[K] K̃ ↦ σ a).Finite := by
  classical
  refine (((minpoly K a).map (algebraMap K K̃)).roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨σ, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots]
  · have h1 := congrArg (fun φ : K[X] →ₐ[K] K̃ ↦ φ (minpoly K a)) (Polynomial.aeval_algEquiv σ a)
    simp only [AlgHom.comp_apply, minpoly.aeval, map_zero] at h1
    rw [Polynomial.IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
    exact h1
  · exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)

variable (K) in
/-- The finite set of `K`-conjugates `{ σ a | σ : K̃ ≃ₐ[K] K̃ }` of `a : K̃` (Kuhlmann, §13.3). -/
noncomputable def conjugates (a : K̃) : Finset K̃ :=
  (finite_range_conjugates a).toFinset

/-- Helper for Kuhlmann Theorem 13.9. -/
@[simp]
theorem mem_conjugates {a c : K̃} : c ∈ conjugates K a ↔ ∃ σ : K̃ ≃ₐ[K] K̃, σ a = c := by
  simp [conjugates]

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem self_mem_conjugates (a : K̃) : a ∈ conjugates K a := mem_conjugates.mpr ⟨AlgEquiv.refl, rfl⟩

variable [ValuativeRel (AlgebraicClosure K)]

/-- The **diameter of the conjugates** of `a : K̃` over `K` relative to an extension of the
valuation to `K̃` (Kuhlmann, §13.3):
in Mathlib's multiplicative convention, `diam(a, K) = sup { v(a - σ a) | σ ∈ Gal(K̃/K) }`,
corresponding to `min { v(a - σ a) | σ ∈ Gal(K̃/K) }` in Kuhlmann's additive notation.
The identity contributes `v(0) = 0`, which is ignored unless every automorphism fixes `a`, in which
case `diameter a = 0` (additive `∞`). -/
noncomputable def diameter (a : K̃) : ValueGroupWithZero K̃ :=
  (conjugates K a).sup fun c ↦ valuation K̃ (a - c)

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem valuation_sub_le_diameter (a : K̃) (σ : K̃ ≃ₐ[K] K̃) :
    valuation K̃ (a - σ a) ≤ diameter a :=
  Finset.le_sup (f := fun c ↦ valuation K̃ (a - c)) (mem_conjugates.mpr ⟨σ, rfl⟩)

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem diameter_le_iff {a : K̃} {γ : ValueGroupWithZero K̃} :
    diameter a ≤ γ ↔ ∀ σ : K̃ ≃ₐ[K] K̃, valuation K̃ (a - σ a) ≤ γ := by
  simp [diameter, Finset.sup_le_iff]

/-- The **Krasner constant** `kras(a, K)` of `a : K̃` over `K` relative to an extension of the
valuation to `K̃` (Kuhlmann, §13.3):
in Mathlib's multiplicative convention, `kras(a, K) = inf { v(a - σ a) | σ ∈ Gal(K̃/K), σ a ≠ a }`,
and `0` if every automorphism fixes `a` (corresponding to `max` and `∞` in Kuhlmann's additive
notation). -/
noncomputable def kras (a : K̃) : ValueGroupWithZero K̃ := by
  classical
  exact if h : ((conjugates K a).erase a).Nonempty then
    ((conjugates K a).erase a).inf' h fun c ↦ valuation K̃ (a - c)
  else
    0

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem kras_le_valuation_sub {a : K̃} {σ : K̃ ≃ₐ[K] K̃} (hσ : σ a ≠ a) :
    kras a ≤ valuation K̃ (a - σ a) := by
  classical
  have hmem : σ a ∈ (conjugates K a).erase a :=
    Finset.mem_erase.mpr ⟨hσ, mem_conjugates.mpr ⟨σ, rfl⟩⟩
  have hne : ((conjugates K a).erase a).Nonempty := ⟨σ a, hmem⟩
  simp only [kras, hne, ↓reduceDIte]
  exact Finset.inf'_le (f := fun c ↦ valuation K̃ (a - c)) hmem

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem le_kras_iff {a : K̃} {γ : ValueGroupWithZero K̃} (h : ∃ σ : K̃ ≃ₐ[K] K̃, σ a ≠ a) :
    γ ≤ kras a ↔ ∀ σ : K̃ ≃ₐ[K] K̃, σ a ≠ a → γ ≤ valuation K̃ (a - σ a) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := h
  have hne : ((conjugates K a).erase a).Nonempty :=
    ⟨σ₀ a, Finset.mem_erase.mpr ⟨hσ₀, mem_conjugates.mpr ⟨σ₀, rfl⟩⟩⟩
  simp only [kras, hne, ↓reduceDIte, Finset.le_inf'_iff]
  constructor
  · intro hle σ hσ
    exact hle (σ a) (Finset.mem_erase.mpr ⟨hσ, mem_conjugates.mpr ⟨σ, rfl⟩⟩)
  · intro hle c hc
    obtain ⟨hca, σ, rfl⟩ := by simpa [Finset.mem_erase] using hc
    exact hle σ hca

/-- In multiplicative notation `kras(a, K) ≤ diam(a, K)`, corresponding to `kras(a, K) ≥ diam(a, K)`
in Kuhlmann's additive notation (§13.3). -/
theorem kras_le_diameter (a : K̃) : kras a ≤ diameter a := by
  classical
  by_cases h : ((conjugates K a).erase a).Nonempty
  · obtain ⟨c, hc⟩ := h
    obtain ⟨hca, σ, rfl⟩ := by simpa [Finset.mem_erase] using hc
    exact (kras_le_valuation_sub hca).trans (valuation_sub_le_diameter a σ)
  · simp [kras, h]

/-- The **distance** `dist(a, K)` of `a : K̃` to `K` (Kuhlmann, §13.3), represented as a Dedekind
cut (`LowerSet`) in `ValueGroupWithZero K̃`: the lower set of all lower bounds of
`{ v(a - b) | b ∈ K }`, i.e., the multiplicative infimum `⨅ b : K, LowerSet.Iic (v(a - b))`
(corresponding to the additive supremum of `{ v(a - b) | b ∈ K }`). -/
def distance (a : K̃) : LowerSet (ValueGroupWithZero K̃) where
  carrier := {γ | ∀ b : K, γ ≤ valuation K̃ (a - algebraMap K K̃ b)}
  lower' _ _ hle h b := hle.trans (h b)

/-- Helper for Kuhlmann Theorem 13.9. -/
@[simp]
theorem mem_distance_iff {a : K̃} {γ : ValueGroupWithZero K̃} :
    γ ∈ distance a ↔ ∀ b : K, γ ≤ valuation K̃ (a - algebraMap K K̃ b) :=
  Iff.rfl

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem Iic_le_distance_iff {a : K̃} {γ : ValueGroupWithZero K̃} :
    LowerSet.Iic γ ≤ distance a ↔ ∀ b : K, γ ≤ valuation K̃ (a - algebraMap K K̃ b) :=
  ⟨fun h b ↦ h (Set.mem_Iic.mpr le_rfl) b, fun h _ hx b ↦ hx.trans (h b)⟩

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem distance_le_Iic_of_exists {a : K̃} {γ : ValueGroupWithZero K̃}
    (h : ∃ b : K, valuation K̃ (a - algebraMap K K̃ b) ≤ γ) : distance a ≤ LowerSet.Iic γ :=
  let ⟨b, hb⟩ := h; fun _ hx ↦ (hx b).trans hb

/-- Helper for Kuhlmann Theorem 13.9. -/
theorem Iic_eq_distance_iff_isGLB {a : K̃} {γ : ValueGroupWithZero K̃} :
    LowerSet.Iic γ = distance a ↔
      IsGLB (Set.range fun b : K ↦ valuation K̃ (a - algebraMap K K̃ b)) γ := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨b, rfl⟩; exact Iic_le_distance_iff.mp h.le b,
      fun x hx ↦ h.ge fun b ↦ hx ⟨b, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Iic_le_distance_iff.mpr fun b ↦ h1 ⟨b, rfl⟩)
      fun x hx ↦ h2 (by rintro _ ⟨b, rfl⟩; exact hx b)

end Definitions

section Theorem13_9

variable [ValuativeRel K] [w : ValuativeRel (AlgebraicClosure K)]
  [ValuativeExtension K (AlgebraicClosure K)]

private theorem valuation_algEquiv_apply_of_isHenselian [IsHenselian K]
    (σ : K̃ ≃ₐ[K] K̃) (x : K̃) : valuation K̃ (σ x) = valuation K̃ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hsub := IsHenselian.subsingleton_extensions (K := K) (L := K̃)
    have hw : w ∈ extensions K K̃ := mem_extensions.mpr inferInstance
    have hσw : σ • w = w := congrArg Subtype.val
      (Subsingleton.elim (⟨σ • w, smul_mem_extensions σ hw⟩ : extensions K K̃) ⟨w, hw⟩)
    have hσ_mem : σ ∈ (valuation K̃).valuationSubring.decompositionSubgroup K := by
      rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
      have h := congrArg (valuationSubringEquiv K̃) hσw
      rwa [valuationSubringEquiv_smul, valuationSubringEquiv_apply] at h
    have hle : valuation K̃ (σ x / x) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp
      (ValuationSubring.div_mem_of_mem_decompositionSubgroup hσ_mem (Units.mk0 x hx))
    have hnotlt : ¬ valuation K̃ (σ x / x) < 1 := fun h ↦
      ValuationSubring.div_notMem_nonunits_of_mem_decompositionSubgroup hσ_mem (Units.mk0 x hx)
        (mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr h)
    have heq : valuation K̃ (σ x / x) = 1 := le_antisymm hle (le_of_not_gt hnotlt)
    rw [map_div₀] at heq
    exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hx)).mp heq

/-- **Kuhlmann, §13.3, Theorem 13.9 (1 ⇒ 2)**: if `(K, v)` is henselian, then for every `a ∈ K̃`
and `b ∈ K`, `diameter a ≤ v(a - b)` (multiplicative; `diam(a, K) ≥ v(a - b)` additively). -/
theorem diameter_le_valuation_sub_of_isHenselian [IsHenselian K] (a : K̃) (b : K) :
    diameter a ≤ valuation K̃ (a - algebraMap K K̃ b) := by
  rw [diameter_le_iff]
  intro σ
  have hsplit : a - σ a = (a - algebraMap K K̃ b) + -(σ a - algebraMap K K̃ b) := by ring
  have hσ : valuation K̃ (σ a - algebraMap K K̃ b) = valuation K̃ (a - algebraMap K K̃ b) := by
    have : σ a - algebraMap K K̃ b = σ (a - algebraMap K K̃ b) := by
      rw [map_sub, AlgEquiv.commutes]
    rw [this, valuation_algEquiv_apply_of_isHenselian]
  rw [hsplit]
  exact (Valuation.map_add (valuation K̃) _ _).trans (by rw [Valuation.map_neg, hσ, max_self])

/-- Helper: transport `HenselianLocalRing` along a ring equivalence. -/
private theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S where
  is_henselian f hf a₀ ha₀ hderiv := by
    let g : R[X] := f.map e.symm.toRingHom
    have hga₀ : g.eval (e.symm a₀) ∈ IsLocalRing.maximalIdeal R := by
      rw [show g.eval (e.symm a₀) = e.symm (f.eval a₀) from eval_map_apply e.symm.toRingHom a₀,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp ha₀ (by simpa using hu.map e.toRingHom)
    have hgderiv : IsUnit (g.derivative.eval (e.symm a₀)) := by
      have : g.derivative.eval (e.symm a₀) = e.symm (f.derivative.eval a₀) := by
        rw [show g.derivative = f.derivative.map e.symm.toRingHom from derivative_map f _]
        exact eval_map_apply e.symm.toRingHom a₀
      exact this ▸ hderiv.map e.symm.toRingHom
    obtain ⟨b, hb_root, hb_sub⟩ := HenselianLocalRing.is_henselian g (hf.map _) _ hga₀ hgderiv
    refine ⟨e b, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, show f.eval (e b) = e (g.eval b) by
        rw [show f = g.map e.toRingHom by simp [g, map_map]]
        exact eval_map_apply e.toRingHom b, hb_root, map_zero]
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hb_sub
        (by simpa [map_sub] using hu.map e.symm.toRingHom)

/-- Helper: if a product of a multiset in a local ring lies in the maximal ideal, then some factor
lies in the maximal ideal. -/
private theorem exists_mem_maximalIdeal_of_multiset_prod_mem {R : Type*} [CommRing R]
    [IsLocalRing R] {s : Multiset R} (hs : s.prod ∈ IsLocalRing.maximalIdeal R) :
    ∃ x ∈ s, x ∈ IsLocalRing.maximalIdeal R := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at hs
    exact absurd ((IsLocalRing.mem_maximalIdeal _).mp hs) (not_not.mpr isUnit_one)
  | cons a s ih =>
    rw [Multiset.prod_cons] at hs
    by_cases ha : a ∈ IsLocalRing.maximalIdeal R
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · have ha_unit : IsUnit a := not_not.mp (mt (IsLocalRing.mem_maximalIdeal _).mpr ha)
      have hs' : s.prod ∈ IsLocalRing.maximalIdeal R := by
        simpa [← mul_assoc] using (IsLocalRing.maximalIdeal R).mul_mem_left (↑ha_unit.unit⁻¹ : R) hs
      obtain ⟨x, hx, hxmax⟩ := ih hs'
      exact ⟨x, Multiset.mem_cons_of_mem hx, hxmax⟩

/-- Helper: an integral element whose minimal polynomial has nonzero derivative is separable. -/
private theorem isSeparable_of_minpoly_derivative_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {r : L} (hint : IsIntegral F r) (hd : (minpoly F r).derivative ≠ 0) :
    IsSeparable F r :=
  (minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hdvd ↦
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hd)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hint).ne')

/-- Helper: a root of a nonzero polynomial at which the derivative is nonzero is separable. -/
private theorem isSeparable_of_aeval_derivative_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {f : F[X]} {r : L} (hf : f ≠ 0) (hr : aeval r f = 0)
    (hderiv : aeval r f.derivative ≠ 0) : IsSeparable F r := by
  have hint : IsIntegral F r := isAlgebraic_iff_isIntegral.mp ⟨f, hf, hr⟩
  obtain ⟨q, hq⟩ := minpoly.dvd F r hr
  refine isSeparable_of_minpoly_derivative_ne_zero hint fun h0 ↦ hderiv ?_
  have := congrArg (aeval r ∘ derivative) hq
  simpa [derivative_mul, h0, minpoly.aeval] using this

/-- **Kuhlmann, §13.3, Theorem 13.9 (4 ⇒ 1)**: if `kras(a, K) ≤ v(a - b)` (multiplicative;
`kras(a, K) ≥ v(a - b)` additively) for every `a ∈ K^sep` and `b ∈ K`, then `(K, v)` is
henselian. -/
theorem isHenselian_of_forall_isSeparable_kras_le
    (h4 : ∀ a : K̃, IsSeparable K a → ∀ b : K,
      kras a ≤ valuation K̃ (a - algebraMap K K̃ b)) :
    IsHenselian K := by
  let A : ValuationSubring K := (valuation K).valuationSubring
  let B : ValuationSubring K̃ := (valuation K̃).valuationSubring
  have hB : B ∈ A.lyingOver K̃ :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K K̃).mp inferInstance
  have hHensA : HenselianLocalRing A := by
    refine ⟨fun f hf a₀ ha₀ hderiv ↦ ?_⟩
    let iAB : A →+* B := ((algebraMap K K̃).comp A.subtype).codRestrict B.toSubring fun x ↦ by
      change algebraMap K K̃ x.1 ∈ B
      rw [← ValuationSubring.mem_comap, ValuationSubring.mem_lyingOver.mp hB]
      exact x.2
    have hiAB_coe (x : A) : ((iAB x : B) : K̃) = algebraMap K K̃ x.1 := rfl
    have hiAB_max (x : A) :
        iAB x ∈ IsLocalRing.maximalIdeal B ↔ x ∈ IsLocalRing.maximalIdeal A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      exact ValuationSubring.algebraMap_mem_nonunits_iff hB
    let fK : K[X] := f.map A.subtype
    let fB : B[X] := f.map iAB
    let fKbar : K̃[X] := fK.map (algebraMap K K̃)
    have hfB_map : fB.map B.subtype = fKbar := by simp only [fB, fKbar, fK, map_map]; rfl
    have hfA_map : f.map (algebraMap A K̃) = fKbar := by simp only [fKbar, fK, map_map]; congr 1
    have hfKbar_monic : fKbar.Monic := (hf.map _).map _
    have hroot_mem (r : K̃) (hr : r ∈ fKbar.roots) : r ∈ B := by
      have hint : IsIntegral A r :=
        ⟨f, hf, by rw [eval₂_eq_eval_map, hfA_map]; exact (mem_roots hfKbar_monic.ne_zero).mp hr⟩
      exact ValuationSubring.mem_of_isIntegral (ValuationSubring.mem_lyingOver.mp hB).ge hint
    have heval_B (x : B) : ((fB.eval x : B) : K̃) = fKbar.eval (x : K̃) := by
      rw [← hfB_map]; exact (eval_map_apply (f := B.subtype) (p := fB) (x := x)).symm
    have hfa₀B : (fKbar.roots.attach.map fun r ↦ iAB a₀ - ⟨r.1, hroot_mem r.1 r.2⟩).prod ∈
        IsLocalRing.maximalIdeal B := by
      have heval_prod : fB.eval (iAB a₀) =
          (fKbar.roots.attach.map fun r ↦ iAB a₀ - ⟨r.1, hroot_mem r.1 r.2⟩).prod := by
        apply Subtype.ext
        rw [heval_B (iAB a₀), hiAB_coe,
          (IsAlgClosed.splits fKbar).eval_eq_prod_roots_of_monic hfKbar_monic]
        change _ = B.subtype _
        rw [map_multiset_prod, Multiset.map_map]; symm
        change (fKbar.roots.attach.map
          ((fun r ↦ algebraMap K K̃ a₀.1 - r) ∘ Subtype.val)).prod = _
        rw [← Multiset.map_map, Multiset.attach_map_val]
      rw [← heval_prod, show fB.eval (iAB a₀) = iAB (f.eval a₀) from eval_map_apply iAB a₀,
        hiAB_max]
      exact ha₀
    obtain ⟨d, hd_mem, hd_max⟩ := exists_mem_maximalIdeal_of_multiset_prod_mem hfa₀B
    obtain ⟨⟨r, hr⟩, -, rfl⟩ := Multiset.mem_map.mp hd_mem
    let rB : B := ⟨r, hroot_mem r hr⟩
    have hr_root_Kbar : fKbar.eval r = 0 := (mem_roots hfKbar_monic.ne_zero).mp hr
    have hr_root_B : fB.eval rB = 0 := Subtype.ext (by rw [heval_B rB, hr_root_Kbar]; rfl)
    have hsub_max : rB - iAB a₀ ∈ IsLocalRing.maximalIdeal B := by
      rw [show rB - iAB a₀ = -(iAB a₀ - rB) by ring]
      exact (IsLocalRing.maximalIdeal B).neg_mem hd_max
    have hr_deriv_unit : IsUnit (fB.derivative.eval rB) := by
      have hres_eq : IsLocalRing.residue B rB = IsLocalRing.residue B (iAB a₀) := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hsub_max
      have hderiv_a₀ : IsUnit (fB.derivative.eval (iAB a₀)) := by
        have : fB.derivative.eval (iAB a₀) = iAB (f.derivative.eval a₀) := by
          rw [show fB.derivative = f.derivative.map iAB from derivative_map f iAB]
          exact eval_map_apply iAB a₀
        exact this ▸ hderiv.map iAB
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hderiv_a₀ ⊢
      have heval_res (x : B) : IsLocalRing.residue B (fB.derivative.eval x) =
          (fB.derivative.map (IsLocalRing.residue B)).eval (IsLocalRing.residue B x) :=
        (eval_map_apply (f := IsLocalRing.residue B) (p := fB.derivative) (x := x)).symm
      rw [heval_res rB, hres_eq, ← heval_res (iAB a₀)]; exact hderiv_a₀
    have hr_sep : IsSeparable K r := by
      refine isSeparable_of_aeval_derivative_ne_zero (f := fK) (hf.map _).ne_zero
        (by rw [aeval_def, eval₂_eq_eval_map]; exact hr_root_Kbar) fun h0 ↦ ?_
      have hcoe0 : ((fB.derivative.eval rB : B) : K̃) = 0 := by
        rw [show ((fB.derivative.eval rB : B) : K̃) = aeval r fK.derivative by
          rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]
          change _ = eval r fKbar.derivative
          rw [← hfB_map, derivative_map fB B.subtype]
          exact (eval_map_apply (f := B.subtype) (p := fB.derivative) (x := rB)).symm, h0]
      exact not_isUnit_zero ((Subtype.ext hcoe0 : fB.derivative.eval rB = 0) ▸ hr_deriv_unit)
    have hr_fixed : ∀ σ : K̃ ≃ₐ[K] K̃, σ r = r := by
      by_contra hnot
      push Not at hnot
      have hkras_ge : (1 : ValueGroupWithZero K̃) ≤ kras r := by
        rw [le_kras_iff hnot]
        intro τ hτ
        have hτ_root : fKbar.eval (τ r) = 0 := by
          have := congrArg (fun φ : K[X] →ₐ[K] K̃ ↦ φ fK) (Polynomial.aeval_algEquiv τ r)
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, aeval_def, eval₂_eq_eval_map] at this
          rw [show fKbar.eval (τ r) = τ (fKbar.eval r) from this, hr_root_Kbar, map_zero]
        let τrB : B := ⟨τ r, hroot_mem (τ r) ((mem_roots hfKbar_monic.ne_zero).mpr hτ_root)⟩
        have hunit : IsUnit (rB - τrB) := by
          by_contra hnu
          exact hτ (congrArg Subtype.val (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
            hr_root_B (Subtype.ext (by rw [heval_B τrB, hτ_root]; rfl)) hnu hr_deriv_unit)).symm
        exact le_of_not_gt fun hlt ↦
          (ValuationSubring.coe_mem_nonunits_iff (a := rB - τrB)).mp
            (mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr hlt) hunit
      have hlt : valuation K̃ (r - algebraMap K K̃ a₀.1) < 1 :=
        mem_nonunits_valuationSubring_iff_valuation_lt_one.mp
          ((ValuationSubring.coe_mem_nonunits_iff (a := rB - iAB a₀)).mpr hsub_max)
      exact not_lt_of_ge (hkras_ge.trans (h4 r hr_sep a₀.1)) hlt
    let S := separableClosure K K̃
    let s : S := ⟨r, hr_sep⟩
    have hs_fixed : ∀ τ : Gal(S/K), τ s = s := fun τ ↦ Subtype.ext <|
      (AlgEquiv.liftNormal_commutes τ K̃ s).symm.trans (hr_fixed (τ.liftNormal K̃))
    obtain ⟨k, hk⟩ :=
      IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed s).mpr hs_fixed)
    have hkr : algebraMap K K̃ k = r := by
      simpa [← IsScalarTower.algebraMap_apply K S K̃, s] using congrArg (algebraMap S K̃) hk
    have hkA : k ∈ A := by
      rw [← ValuationSubring.mem_lyingOver.mp hB, ValuationSubring.mem_comap, hkr]
      exact rB.2
    let kA : A := ⟨k, hkA⟩
    refine ⟨kA, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def]
      apply Subtype.ext; apply (algebraMap K K̃).injective
      have h2 : ((iAB (f.eval kA) : B) : K̃) = ((fB.eval (iAB kA) : B) : K̃) :=
        congrArg Subtype.val (eval_map_apply (f := iAB) (p := f) (x := kA)).symm
      rw [heval_B (iAB kA), hiAB_coe, hiAB_coe, hkr] at h2
      rw [h2, hr_root_Kbar, ZeroMemClass.coe_zero, map_zero]
    · rw [← hiAB_max, show iAB (kA - a₀) = rB - iAB a₀ from
        Subtype.ext (by simp [map_sub, hiAB_coe, hkr, rB, kA])]
      exact hsub_max
  exact ⟨henselianLocalRing_of_ringEquiv ({
    toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl } : A ≃+* 𝒪[K])⟩

/-- **Kuhlmann, §13.3, Theorem 13.9**: for any valued field `(K, v)` with an arbitrary extension
of `v` to `K̃ = AlgebraicClosure K`, the following are equivalent (in Mathlib's multiplicative
convention, where `≤` corresponds to `≥` in Kuhlmann's additive notation):
1. `(K, v)` is henselian;
2. `diameter a ≤ v(a - b)` for all `a ∈ K̃` and `b ∈ K`;
3. `diameter a ≤ v(a - b)` for all `a ∈ K^sep` and `b ∈ K`;
4. `kras a ≤ v(a - b)` for all `a ∈ K^sep` and `b ∈ K`. -/
theorem isHenselian_tfae :
    List.TFAE
      [ IsHenselian K,
        ∀ (a : K̃) (b : K), diameter a ≤ valuation K̃ (a - algebraMap K K̃ b),
        ∀ (a : K̃), IsSeparable K a →
          ∀ (b : K), diameter a ≤ valuation K̃ (a - algebraMap K K̃ b),
        ∀ (a : K̃), IsSeparable K a →
          ∀ (b : K), kras a ≤ valuation K̃ (a - algebraMap K K̃ b) ] := by
  tfae_have 1 → 2 := fun h a b ↦ @diameter_le_valuation_sub_of_isHenselian K _ _ _ _ h a b
  tfae_have 2 → 3 := fun h a _ b ↦ h a b
  tfae_have 3 → 4 := fun h a ha b ↦ (kras_le_diameter a).trans (h a ha b)
  tfae_have 4 → 1 := isHenselian_of_forall_isSeparable_kras_le
  tfae_finish

/-- **Kuhlmann, §13.3, Corollary 13.10**: if `(K, v)` is henselian and `a ∈ K̃`, then
`LowerSet.Iic (diameter a) ≤ distance a` (multiplicative translation of `diam(a, K) ≥ dist(a, K)`
in Kuhlmann's additive notation). -/
theorem Iic_diameter_le_distance [IsHenselian K] (a : K̃) :
    LowerSet.Iic (diameter a) ≤ distance a :=
  Iic_le_distance_iff.mpr (diameter_le_valuation_sub_of_isHenselian a)

end Theorem13_9

section AxLemma

variable [ValuativeRel K] [ValuativeRel (AlgebraicClosure K)]
  [ValuativeExtension K (AlgebraicClosure K)]

omit [ValuativeRel K] [ValuativeExtension K K̃] in
private theorem valuation_sum_le {ι : Type*} (s : Finset ι) (f : ι → K̃)
    {M : ValueGroupWithZero K̃} (hf : ∀ i ∈ s, valuation K̃ (f i) ≤ M) :
    valuation K̃ (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

omit [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)] in
private theorem valuation_natCast_eq_one_of_not_dvd {n : ℕ}
    (hn : ¬ ringChar 𝓀[K] ∣ n) : valuation K (n : K) = 1 := by
  have hunit : IsUnit (n : 𝒪[K]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact fun h0 ↦ hn ((ringChar.spec 𝓀[K] n).mp h0)
  have hle : valuation K (n : K) ≤ 1 := (n : 𝒪[K]).2
  have hnotlt : ¬ valuation K (n : K) < 1 := fun hlt ↦
    (ValuationSubring.coe_mem_nonunits_iff (a := (n : (valuation K).valuationSubring))).mp
      (mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr hlt) (by simpa using hunit)
  exact le_antisymm hle (le_of_not_gt hnotlt)

/-- **Kuhlmann, §13.3, Lemma 13.11 (Ax)**: if the residue characteristic `ringChar 𝓀[K]` does not
divide `[K(a) : K]`, then `v(a - b) ≤ diameter a` (multiplicative; `v(a - b) ≥ diam(a, K)`
additively) for `b = [K(a) : K]⁻¹ * Tr_{K(a)|K}(a)`. -/
theorem valuation_sub_inv_finrank_mul_trace_le_diameter (a : K̃)
    (hdvd : ¬ ringChar 𝓀[K] ∣ Module.finrank K K⟮a⟯) :
    let n : ℕ := Module.finrank K K⟮a⟯
    let b : K := (n : K)⁻¹ * Algebra.trace K K⟮a⟯ ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
    valuation K̃ (a - algebraMap K K̃ b) ≤ diameter a := by
  classical
  intro n b
  let aK : K⟮a⟯ := ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : FiniteDimensional K K⟮a⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hv_nK : valuation K (n : K) = 1 := valuation_natCast_eq_one_of_not_dvd hdvd
  have hnK_ne : (n : K) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hv_nK)
  have hv_nKbar : valuation K̃ (n : K̃) = 1 := by
    rw [show (n : K̃) = algebraMap K K̃ (n : K) by simp,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K̃), hv_nK, map_one]
  have hdeg_eq : (minpoly K a).natDegree = n := (IntermediateField.adjoin.finrank hint).symm
  have hsep_a : IsSeparable K a := by
    have hpos : 0 < n := Module.finrank_pos
    refine isSeparable_of_minpoly_derivative_ne_zero hint fun h0 ↦ hnK_ne ?_
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (n - 1)) h0
    rwa [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, ← hdeg_eq,
      Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff, one_mul, hdeg_eq,
      ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at hcoeff
  have : Algebra.IsSeparable K K⟮a⟯ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := K) (E := K̃)).mpr
      fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hsep_a
  have hscale : (n : K̃) * (a - algebraMap K K̃ b) = ∑ φ : K⟮a⟯ →ₐ[K] K̃, (a - φ aK) := by
    have hnb : (n : K̃) * algebraMap K K̃ b = algebraMap K K̃ (Algebra.trace K K⟮a⟯ aK) := by
      have : (n : K) * b = Algebra.trace K K⟮a⟯ aK := by
        simp [b, aK, ← mul_assoc, mul_inv_cancel₀ hnK_ne]
      simpa [map_mul] using congrArg (algebraMap K K̃) this
    rw [mul_sub, hnb, _root_.trace_eq_sum_embeddings K̃ (x := aK), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, show Fintype.card (K⟮a⟯ →ₐ[K] K̃) = n by simp [n],
      nsmul_eq_mul]
  calc valuation K̃ (a - algebraMap K K̃ b)
      = valuation K̃ (n : K̃) * valuation K̃ (a - algebraMap K K̃ b) := by rw [hv_nKbar, one_mul]
    _ = valuation K̃ ((n : K̃) * (a - algebraMap K K̃ b)) := (map_mul _ _ _).symm
    _ = valuation K̃ (∑ φ : K⟮a⟯ →ₐ[K] K̃, (a - φ aK)) := by rw [hscale]
    _ ≤ diameter a := valuation_sum_le Finset.univ _ fun φ _ ↦ by
        let σ : K̃ ≃ₐ[K] K̃ :=
          AlgEquiv.ofBijective (φ.liftNormal K̃) (Normal.toIsAlgebraic.algHom_bijective _)
        rw [show φ aK = σ a by simpa [σ, aK] using (AlgHom.liftNormal_commutes φ K̃ aK).symm]
        exact valuation_sub_le_diameter a σ

/-- **Kuhlmann, §13.3, Corollary 13.12 (first part)**: if the residue characteristic of `(K, v)` is
`0`, then for every `a ∈ K̃`, `distance a ≤ LowerSet.Iic (diameter a)` (multiplicative translation
of `diam(a, K) ≤ dist(a, K)` in Kuhlmann's additive notation). -/
theorem distance_le_Iic_diameter [CharZero 𝓀[K]] (a : K̃) :
    distance a ≤ LowerSet.Iic (diameter a) := by
  have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : FiniteDimensional K K⟮a⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hdvd : ¬ ringChar 𝓀[K] ∣ Module.finrank K K⟮a⟯ := by
    rw [ringChar.eq_zero, zero_dvd_iff]
    exact Module.finrank_pos.ne'
  exact distance_le_Iic_of_exists ⟨_, valuation_sub_inv_finrank_mul_trace_le_diameter a hdvd⟩

/-- **Kuhlmann, §13.3, Corollary 13.12 (second part)**: if `(K, v)` is henselian of residue
characteristic `0`, then for every `a ∈ K̃`, `LowerSet.Iic (diameter a) = distance a`
(multiplicative translation of `diam(a, K) = dist(a, K)`). Equivalently, `diameter a` is the
greatest lower bound of `{ v(a - b) | b ∈ K }` (see `isGLB_diameter_of_charZero`). -/
theorem Iic_diameter_eq_distance [CharZero 𝓀[K]] [IsHenselian K] (a : K̃) :
    LowerSet.Iic (diameter a) = distance a :=
  le_antisymm (Iic_diameter_le_distance a) (distance_le_Iic_diameter a)

/-- **Kuhlmann, §13.3, Corollary 13.12** (`IsGLB` form): if `(K, v)` is henselian of residue
characteristic `0`, then for every `a ∈ K̃`, `diameter a` is the greatest lower bound of
`{ v(a - b) | b ∈ K }` in `ValueGroupWithZero K̃`. -/
theorem isGLB_diameter_of_charZero [CharZero 𝓀[K]] [IsHenselian K] (a : K̃) :
    IsGLB (Set.range fun b : K ↦ valuation K̃ (a - algebraMap K K̃ b)) (diameter a) :=
  Iic_eq_distance_iff_isGLB.mp (Iic_diameter_eq_distance a)

end AxLemma

end ValuativeRel
