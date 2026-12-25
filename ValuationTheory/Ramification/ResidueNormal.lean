/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Approximation
public import ValuationTheory.Ostrowski.IdealBridge
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Normality of the residue field extension (Kuhlmann, Lemma 6.61)

Let `L/K` be a normal algebraic extension of valued fields (of arbitrary degree, rank, and
characteristic). This file proves **Kuhlmann, Lemma 6.61**:

* Every element `ζ ∈ 𝓀[L]` lifts to an element `a ∈ 𝒪[L]` (integral over `𝒪[K]`)
  whose minimal polynomial over `K` has integral coefficients and splits over `𝒪[L]`, so that
  every conjugate `ξ` of `ζ` over `𝓀[K]` (in any extension `Ω` of `𝓀[L]`, or in `𝓀[L]`)
  is realized as the residue of `σ a` for some `σ : L ≃ₐ[K] L`.
* In particular, `𝓀[L] / 𝓀[K]` is a normal algebraic extension
  (`ValuativeExtension.instNormalResidueField`).

## Main results

* `ValuativeExtension.exists_algEquiv_residue_eq_of_aeval_minpoly` : **Kuhlmann, Lemma 6.61**
  (conjugate lifting in an arbitrary field extension `Ω / 𝓀[L]`).
* `ValuativeExtension.exists_algEquiv_residue_eq` : **Kuhlmann, Lemma 6.61** (conjugate lifting in
  `𝓀[L]`).
* `ValuativeExtension.instNormalResidueField` : **Kuhlmann, Lemma 6.61** (`Normal 𝓀[K] 𝓀[L]`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6, Lemma 6.61.
-/

@[expose] public section

open Polynomial
open scoped ValuativeRel

namespace ValuativeExtension

section ResidueNormal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

private theorem exists_isIntegral_residue_eq [Algebra.IsAlgebraic K L] (ζ : 𝓀[L]) :
    ∃ r : integralClosure (ValuativeRel.valuation K).valuationSubring L,
      ∃ hr : (r : L) ∈ 𝒪[L], IsLocalRing.residue 𝒪[L] ⟨r.1, hr⟩ = ζ := by
  let A := (ValuativeRel.valuation K).valuationSubring
  let B := (ValuativeRel.valuation L).valuationSubring
  have hB : B ∈ A.lyingOver L := (iff_comap_valuationSubring_eq K L).mp inferInstance
  let eL : 𝒪[L] ≃+* B := integerEquivValuationSubring L
  let eResL : 𝓀[L] ≃+* IsLocalRing.ResidueField B := IsLocalRing.ResidueField.mapEquiv eL
  obtain ⟨r, hr⟩ := ValuationSubring.exists_residue_eq_of_lyingOver (A := A) (E := L)
    (fun _ : Unit ↦ ⟨B, hB⟩) (fun _ _ _ ↦ rfl) (fun _ ↦ eResL ζ)
  have hrB : (r : L) ∈ B :=
    ValuationSubring.mem_of_isIntegral (ValuationSubring.mem_lyingOver.mp hB).ge r.2
  refine ⟨r, hrB, eResL.injective ?_⟩
  have : IsLocalHom eL.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eL.symm.toRingHom⟩
  have hmap : eResL (IsLocalRing.residue 𝒪[L] ⟨r.1, hrB⟩) =
      IsLocalRing.residue B ⟨r.1, hrB⟩ :=
    IsLocalRing.ResidueField.map_residue eL.toRingHom ⟨r.1, hrB⟩
  exact hmap.trans (hr ())

private theorem exists_monic_splits_of_normal [Normal K L] (ζ : 𝓀[L]) :
    ∃ r : integralClosure (ValuativeRel.valuation K).valuationSubring L,
      ∃ hr : (r : L) ∈ 𝒪[L],
      ∃ pRes : 𝓀[K][X],
        IsLocalRing.residue 𝒪[L] ⟨r.1, hr⟩ = ζ ∧
        pRes.Monic ∧
        Polynomial.aeval ζ pRes = 0 ∧
        ∃ s : Multiset 𝒪[L],
          (∀ y ∈ s, Polynomial.aeval (y : L) (minpoly K (r : L)) = 0) ∧
          pRes.map (algebraMap 𝓀[K] 𝓀[L]) =
            (s.map fun y ↦ X - C (IsLocalRing.residue 𝒪[L] y)).prod := by
  let A := (ValuativeRel.valuation K).valuationSubring
  let B := (ValuativeRel.valuation L).valuationSubring
  have hB : B ∈ A.lyingOver L := (iff_comap_valuationSubring_eq K L).mp inferInstance
  obtain ⟨r, hr, hres_r⟩ := exists_isIntegral_residue_eq (K := K) (L := L) ζ
  have hr_int : IsIntegral A (r : L) := (mem_integralClosure_iff A L).mp r.2
  let pA : A[X] := minpoly A (r : L)
  have hpA_monic : pA.Monic := minpoly.monic hr_int
  have hpA_mapK : pA.map (algebraMap A K) = minpoly K (r : L) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K hr_int).symm
  have hpA_mapL : pA.map (algebraMap A L) = (minpoly K (r : L)).map (algebraMap K L) := by
    rw [← hpA_mapK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq A K L]
  let pL : L[X] := (minpoly K (r : L)).map (algebraMap K L)
  have hpL_monic : pL.Monic := by
    dsimp only [pL]
    rw [← hpA_mapL]
    exact hpA_monic.map _
  have hpL_splits : pL.Splits := (inferInstance : Normal K L).splits (r : L)
  have hpL_prod : pL = (pL.roots.map fun x ↦ X - C x).prod :=
    hpL_splits.eq_prod_roots_of_monic hpL_monic
  have hroot_mem (y : L) (hy : y ∈ pL.roots) : y ∈ 𝒪[L] := by
    have hroot : pL.IsRoot y := (Polynomial.mem_roots hpL_monic.ne_zero).mp hy
    have haeval : Polynomial.aeval y pA = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hpA_mapL]
      exact hroot
    exact ValuationSubring.mem_of_isIntegral (ValuationSubring.mem_lyingOver.mp hB).ge
      ⟨pA, hpA_monic, haeval⟩
  let s : Multiset 𝒪[L] := pL.roots.pmap (fun y hy ↦ ⟨y, hroot_mem y hy⟩) (fun _ h ↦ h)
  have hs_map : s.map (fun y : 𝒪[L] ↦ (y : L)) = pL.roots := by
    dsimp only [s]
    rw [Multiset.map_pmap]
    exact (Multiset.pmap_eq_map (p := (· ∈ pL.roots)) id pL.roots (fun _ h ↦ h)).trans
      (Multiset.map_id _)
  let eK : A ≃+* 𝒪[K] := (integerEquivValuationSubring K).symm
  let pO : 𝒪[K][X] := pA.map eK.toRingHom
  let pRes : 𝓀[K][X] := pO.map (IsLocalRing.residue 𝒪[K])
  have hcomp : ((algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L])).comp eK.toRingHom =
      algebraMap A L := by
    ext a
    exact (IsScalarTower.algebraMap_apply A K L a).symm
  have hcomm : (algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K]) =
      (IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[K] 𝒪[L]) := by
    ext a
    exact IsLocalRing.ResidueField.algebraMap_residue a
  have hpO_mapOL : pO.map (algebraMap 𝒪[K] 𝒪[L]) = (s.map fun y ↦ X - C y).prod := by
    apply Polynomial.map_injective (algebraMap 𝒪[L] L) Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlhs : (pO.map (algebraMap 𝒪[K] 𝒪[L])).map (algebraMap 𝒪[L] L) = pL := by
      dsimp only [pO, pL]
      rw [← hpA_mapL, Polynomial.map_map, Polynomial.map_map, hcomp]
    rw [← Polynomial.map_map, hlhs, hpL_prod, ← hs_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun y _ ↦ ?_
    simp
    rfl
  have hpRes_map : pRes.map (algebraMap 𝓀[K] 𝓀[L]) =
      (s.map fun y ↦ X - C (IsLocalRing.residue 𝒪[L] y)).prod := by
    calc pRes.map (algebraMap 𝓀[K] 𝓀[L])
        = pO.map ((algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K])) := by
          dsimp only [pRes]
          rw [Polynomial.map_map]
      _ = pO.map ((IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[K] 𝒪[L])) := by
          rw [hcomm]
      _ = (pO.map (algebraMap 𝒪[K] 𝒪[L])).map (IsLocalRing.residue 𝒪[L]) :=
          (Polynomial.map_map _ _ _).symm
      _ = ((s.map fun y ↦ X - C y).prod).map (IsLocalRing.residue 𝒪[L]) := by
          rw [hpO_mapOL]
      _ = (s.map fun y ↦ X - C (IsLocalRing.residue 𝒪[L] y)).prod := by
          rw [Polynomial.map_multiset_prod, Multiset.map_map]
          simp
  have haeval_r : Polynomial.aeval (⟨r.1, hr⟩ : 𝒪[L]) pO = 0 := by
    apply Subtype.val_injective
    change (algebraMap 𝒪[L] L)
        (Polynomial.eval₂ (algebraMap 𝒪[K] 𝒪[L]) ⟨r.1, hr⟩ pO) = 0
    dsimp only [pO]
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp]
    exact minpoly.aeval A (r : L)
  have haeval_ζ : Polynomial.aeval ζ pRes = 0 := by
    rw [← hres_r, Polynomial.aeval_def]
    dsimp only [pRes]
    rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂]
    change IsLocalRing.residue 𝒪[L] (Polynomial.aeval (⟨r.1, hr⟩ : 𝒪[L]) pO) = 0
    rw [haeval_r, map_zero]
  refine ⟨r, hr, pRes, hres_r, (hpA_monic.map _).map _, haeval_ζ, s, ?_, hpRes_map⟩
  intro y hy
  have hy_root : (y : L) ∈ pL.roots := by
    rw [← hs_map]
    exact Multiset.mem_map_of_mem _ hy
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact (Polynomial.mem_roots hpL_monic.ne_zero).mp hy_root

/-- **Kuhlmann, Lemma 6.61** (normality of the residue field extension): for a normal algebraic
valuative field extension `L/K` of arbitrary degree, rank, and characteristic, the residue field
extension `𝓀[L] / 𝓀[K]` is normal (and algebraic). -/
instance instNormalResidueField [Normal K L] : Normal 𝓀[K] 𝓀[L] := by
  have halg : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := ⟨fun ζ ↦ by
    obtain ⟨_, _, pRes, _, hmon, haeval, _⟩ :=
      exists_monic_splits_of_normal (K := K) (L := L) ζ
    exact ⟨pRes, hmon.ne_zero, haeval⟩⟩
  refine ⟨fun ζ ↦ ?_⟩
  obtain ⟨_, _, pRes, _, hmon, haeval, s, _, hprod⟩ :=
    exists_monic_splits_of_normal (K := K) (L := L) ζ
  have hdvd : minpoly 𝓀[K] ζ ∣ pRes := minpoly.dvd 𝓀[K] ζ haeval
  have hsplits : (pRes.map (algebraMap 𝓀[K] 𝓀[L])).Splits := by
    rw [hprod]
    have key : ∀ t : Multiset 𝒪[L],
        (t.map fun y ↦ X - C (IsLocalRing.residue 𝒪[L] y)).prod.Splits := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => simp [Polynomial.Splits.one]
      | cons y t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (Polynomial.Splits.X_sub_C _).mul ih
    exact key s
  exact hsplits.of_dvd (hmon.map _).ne_zero (Polynomial.map_dvd (algebraMap 𝓀[K] 𝓀[L]) hdvd)

/-- **Kuhlmann, Lemma 6.61** (conjugate lifting in an arbitrary extension `Ω` of `𝓀[L]`): for a
normal algebraic valuative extension `L/K`, any `ζ ∈ 𝓀[L]` and any root `ξ ∈ Ω` of
`minpoly 𝓀[K] ζ`, there exist `a ∈ 𝒪[L]` and `σ : L ≃ₐ[K] L` such that `ā = ζ`,
`σ a ∈ 𝒪[L]`, and `(σ a)̄ = ξ` in `Ω`. -/
theorem exists_algEquiv_residue_eq_of_aeval_minpoly [Normal K L]
    {Ω : Type*} [Field Ω] [Algebra 𝓀[K] Ω] [Algebra 𝓀[L] Ω]
    [IsScalarTower 𝓀[K] 𝓀[L] Ω]
    (ζ : 𝓀[L]) {ξ : Ω} (hξ : Polynomial.aeval ξ (minpoly 𝓀[K] ζ) = 0) :
    ∃ (a : 𝒪[L]) (σ : L ≃ₐ[K] L) (hσa : σ a.1 ∈ 𝒪[L]),
      IsLocalRing.residue 𝒪[L] a = ζ ∧
      algebraMap 𝓀[L] Ω (IsLocalRing.residue 𝒪[L] ⟨σ a.1, hσa⟩) = ξ := by
  obtain ⟨r, hr, pRes, hres_r, _, haeval_ζ, s, hs, hprod⟩ :=
    exists_monic_splits_of_normal (K := K) (L := L) ζ
  obtain ⟨q, hq⟩ := minpoly.dvd 𝓀[K] ζ haeval_ζ
  have haeval_ξ : Polynomial.aeval ξ pRes = 0 := by
    rw [hq, map_mul, hξ, zero_mul]
  have heval_prod :
      ((s.map fun y ↦
          X - C (algebraMap 𝓀[L] Ω (IsLocalRing.residue 𝒪[L] y))).prod).eval ξ = 0 := by
    have hmap : pRes.map (algebraMap 𝓀[K] Ω) =
        (s.map fun y ↦ X - C (algebraMap 𝓀[L] Ω (IsLocalRing.residue 𝒪[L] y))).prod := by
      rw [IsScalarTower.algebraMap_eq 𝓀[K] 𝓀[L] Ω, ← Polynomial.map_map, hprod,
        Polynomial.map_multiset_prod, Multiset.map_map]
      simp
    rw [← hmap, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact haeval_ξ
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at heval_prod
  obtain ⟨y, hy_mem, hy_eq⟩ := Multiset.mem_map.mp heval_prod
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hy_eq
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (r : L)) (hs y hy_mem)
  refine ⟨⟨r.1, hr⟩, σ, hσ.symm ▸ y.2, hres_r, ?_⟩
  have hsub : (⟨σ r.1, hσ.symm ▸ y.2⟩ : 𝒪[L]) = y := Subtype.ext hσ
  rw [hsub, hy_eq]

/-- **Kuhlmann, Lemma 6.61** (conjugate lifting in `𝓀[L]`): for a normal algebraic valuative
extension `L/K`, any `ζ ∈ 𝓀[L]` and any conjugate `ξ ∈ 𝓀[L]` of `ζ` over `𝓀[K]`,
there exist `a ∈ 𝒪[L]` and `σ : L ≃ₐ[K] L` such that `ā = ζ`, `σ a ∈ 𝒪[L]`,
and `(σ a)̄ = ξ`. -/
theorem exists_algEquiv_residue_eq [Normal K L] (ζ : 𝓀[L]) {ξ : 𝓀[L]}
    (hξ : Polynomial.aeval ξ (minpoly 𝓀[K] ζ) = 0) :
    ∃ (a : 𝒪[L]) (σ : L ≃ₐ[K] L) (hσa : σ a.1 ∈ 𝒪[L]),
      IsLocalRing.residue 𝒪[L] a = ζ ∧
      IsLocalRing.residue 𝒪[L] ⟨σ a.1, hσa⟩ = ξ := by
  simpa using exists_algEquiv_residue_eq_of_aeval_minpoly (Ω := 𝓀[L]) ζ hξ

end ResidueNormal

end ValuativeExtension
