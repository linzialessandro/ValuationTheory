/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningBasic
public import ValuationTheory.Tame.CoarseningHenselian
public import ValuationTheory.Tame.CoarseningMaximal
public import ValuationTheory.Tame.SeparablyTame
public import ValuationTheory.Tame.Section14_12

/-!
# Coarsenings and residue valuations of separably tame fields (Kuhlmann, §13.10, Lemma 13.47)

Formalizes **Kuhlmann, §13.10, Lemma 13.47**: if `(K, v)` is a separably tame field and `P` is the
associated place with decomposition `P = P₁ P₂ P₃` where `P₁` is a coarsening of `P` and `P₂` is
non-trivial (`P₃` may be trivial), then `(K_{P₁}, P₂)` is a separably tame field, and if `P₁` is
also non-trivial then `(K_{P₁}, P₂)` is a tame field.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.10, Lemma 13.47.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField Polynomial ValuativeExtension

universe u

namespace ValuativeRel

local notation "K̃" => AlgebraicClosure

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma inv_lt_one_of_one_lt {G : Type*} [LinearOrderedCommGroupWithZero G] {g : Gˣ}
    (hg : (1 : G) < g.1) : (g⁻¹ : Gˣ).1 < 1 := by
  have hpos : (0 : G) < g.1 := zero_lt_iff.mpr g.ne_zero
  rw [Units.val_inv_eq_inv_val]
  simpa [mul_inv_cancel₀ g.ne_zero] using mul_lt_mul_of_pos_right hg (inv_pos.mpr hpos)

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma exists_lt_one_of_nontrivial {K : Type u} [Field K] [ValuativeRel K]
    [Nontrivial (ValueGroupWithZero K)ˣ] : ∃ c : K, c ≠ 0 ∧ valuation K c < 1 := by
  obtain ⟨γ, hγ⟩ := exists_ne (1 : (ValueGroupWithZero K)ˣ)
  obtain ⟨δ, hδ⟩ : ∃ δ : (ValueGroupWithZero K)ˣ, (δ : ValueGroupWithZero K) < 1 :=
    (lt_or_gt_of_ne (show γ.1 ≠ 1 from fun h ↦ hγ (Units.ext h))).elim
      (fun h ↦ ⟨γ, h⟩) fun h ↦ ⟨γ⁻¹, inv_lt_one_of_one_lt h⟩
  obtain ⟨c, hc⟩ := valuation_surjective (K := K) δ.1
  exact ⟨c, fun h0 ↦ δ.ne_zero (by rw [← hc, h0, map_zero]), hc.symm ▸ hδ⟩

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma ringExpChar_eq_of_ringEquiv {R S : Type*} [Field R] [Field S] (e : R ≃+* S) :
    ringExpChar S = ringExpChar R := by
  have hp_exp : ExpChar R (ringExpChar R) := inferInstance
  generalize ringExpChar R = p at hp_exp
  cases hp_exp with
  | zero =>
    have : CharZero S := ⟨fun _ _ h ↦ Nat.cast_injective (e.injective (by simpa using h))⟩
    exact ringExpChar.eq S 1
  | prime hp =>
    have : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast e, CharP.cast_eq_zero, map_zero])
    have : ExpChar S p := .prime hp
    exact ringExpChar.eq S p

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma val_eq_one_of_res_ne_zero {K : Type u} [Field K] [ValuativeRel K]
    {x : 𝒪[K]} (hx : IsLocalRing.residue 𝒪[K] x ≠ 0) : valuation K x.1 = 1 :=
  le_antisymm (mem_integer_iff_valuation_le_one.mp x.2) (le_of_not_gt fun hlt ↦
    hx ((IsLocalRing.residue_eq_zero_iff x).mpr
      ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt)))

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma natDegree_eq_zero_of_isUnit_poly {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hu : IsUnit f) : f.natDegree = 0 := by
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have h0 : (f * g).natDegree = 0 := by rw [hg, Polynomial.natDegree_one]
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul (by rw [hg]; exact one_ne_zero))
    (right_ne_zero_of_mul (by rw [hg]; exact one_ne_zero))] at h0
  omega

/-- Helper for Kuhlmann Lemma 13.47. -/
lemma isHenselian_and_residueEquiv_of_surj {K L : Type u} [Field K] [Field L]
    [ValuativeRel K] [ValuativeRel L] [IsHenselian K] (ψ : 𝒪[K] →+* 𝒪[L])
    (hsurj : Function.Surjective ψ)
    (hmax : ∀ x : 𝒪[K],
      ψ x ∈ IsLocalRing.maximalIdeal 𝒪[L] ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K]) :
    IsHenselian L ∧ Nonempty (𝓀[K] ≃+* 𝓀[L]) := by
  have hL : IsHenselian L := by
    refine ⟨{ is_henselian := fun fbar hfbar a₀ ha₀ hu ↦ ?_ }⟩
    obtain ⟨f, hf_map, -, hf_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective ψ hsurj fbar) hfbar
    obtain ⟨x₀, rfl⟩ := hsurj a₀
    have hx₀ : f.eval x₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
      (hmax _).mp (by rwa [← Polynomial.eval_map_apply, hf_map])
    have hu₀ : IsUnit (f.derivative.eval x₀) := IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
      IsLocalRing.notMem_maximalIdeal.mpr hu <| (hmax _).mpr hm |> fun h ↦ by
        rwa [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hf_map] at h
    obtain ⟨x, hx_root, hx_sub⟩ := IsHenselian.henselianLocalRing.is_henselian
      f hf_monic x₀ hx₀ hu₀
    exact ⟨ψ x, by rw [Polynomial.IsRoot.def, ← hf_map, Polynomial.eval_map_apply,
      Polynomial.IsRoot.def.mp hx_root, map_zero], by rw [← map_sub]; exact (hmax _).mpr hx_sub⟩
  let π : 𝒪[K] →+* 𝓀[L] := (IsLocalRing.residue 𝒪[L]).comp ψ
  have hker : RingHom.ker π = IsLocalRing.maximalIdeal 𝒪[K] := by
    ext x; change IsLocalRing.residue 𝒪[L] (ψ x) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff]; exact hmax x
  exact ⟨hL, ⟨(Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (IsLocalRing.residue_surjective.comp hsurj))⟩⟩

private lemma exists_lift_X_pow_sub_C {K : Type u} [Field K] [ValuativeRel K]
    [Nontrivial (ValueGroupWithZero K)ˣ] {p : ℕ} (hp : p.Prime) [hp_char : CharP 𝓀[K] p]
    {α : 𝓀[K]} (hα : α ≠ 0) :
    ∃ fO : Polynomial 𝒪[K], fO.Monic ∧ fO.natDegree = p ∧
      (fO.map (algebraMap 𝒪[K] K)).Separable ∧
      fO.map (IsLocalRing.residue 𝒪[K]) = Polynomial.X ^ p - Polynomial.C α := by
  obtain ⟨aO, haO⟩ := IsLocalRing.residue_surjective α
  have ha0 : aO.1 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp ((val_eq_one_of_res_ne_zero (haO.symm ▸ hα)) ▸ one_ne_zero)
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize ringExpChar K = q at hExpK
  cases hExpK with
  | zero =>
    let fO : Polynomial 𝒪[K] := Polynomial.X ^ p - Polynomial.C aO
    refine ⟨fO, Polynomial.monic_X_pow_sub_C aO hp.ne_zero,
      Polynomial.natDegree_X_pow_sub_C aO, ?_, by simp [fO, haO]⟩
    rw [show fO.map (algebraMap 𝒪[K] K) = Polynomial.X ^ p - Polynomial.C aO.1 by simp [fO]; rfl]
    refine ⟨Polynomial.C (-aO.1⁻¹), Polynomial.C (aO.1⁻¹ * (p : K)⁻¹) * Polynomial.X, ?_⟩
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hxp : Polynomial.X * Polynomial.X ^ (p - 1) = (Polynomial.X : Polynomial K) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow]
    calc Polynomial.C (-aO.1⁻¹) * (Polynomial.X ^ p - Polynomial.C aO.1) +
          Polynomial.C (aO.1⁻¹ * (p : K)⁻¹) * Polynomial.X *
            (Polynomial.C (p : K) * Polynomial.X ^ (p - 1))
        = Polynomial.C (-aO.1⁻¹) * Polynomial.X ^ p - Polynomial.C (-aO.1⁻¹ * aO.1) +
          Polynomial.C (aO.1⁻¹ * (p : K)⁻¹ * (p : K)) *
            (Polynomial.X * Polynomial.X ^ (p - 1)) := by
            simp only [mul_sub, Polynomial.C_mul]; ring
      _ = 1 := by
            rw [hxp, neg_mul, inv_mul_cancel₀ ha0, mul_assoc, inv_mul_cancel₀ hp0, mul_one,
              map_neg, map_neg, map_one]; ring
  | prime hq =>
    have hchar_q : CharP 𝓀[K] q := (CharP.charP_iff_prime_eq_zero hq).mpr <| by
      rw [← map_natCast (IsLocalRing.residue 𝒪[K]),
        show (q : 𝒪[K]) = 0 from Subtype.ext (by simp),
        map_zero]
    have hqp : q = p := CharP.eq 𝓀[K] hchar_q hp_char; subst q
    obtain ⟨c, hc0, hc_lt⟩ := exists_lt_one_of_nontrivial (K := K)
    let cO : 𝒪[K] := ⟨c, mem_integer_iff_valuation_le_one.mpr hc_lt.le⟩
    have hc_res : IsLocalRing.residue 𝒪[K] cO = 0 :=
      (IsLocalRing.residue_eq_zero_iff cO).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one cO).mpr hc_lt)
    let fO : Polynomial 𝒪[K] := Polynomial.X ^ p - Polynomial.C cO * Polynomial.X - Polynomial.C aO
    have hp2 := hp.two_le
    have hdeg : fO.natDegree = p := by
      rw [show fO = Polynomial.X ^ p - (Polynomial.C cO * Polynomial.X + Polynomial.C aO) by ring]
      refine (Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_).trans
        (Polynomial.natDegree_X_pow p)
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.C cO * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 : (Polynomial.C aO).natDegree = 0 := Polynomial.natDegree_C _
      exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)
    have hmonic : fO.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      have hp1 : p - 1 ≠ 0 := by omega
      have h1 : (Polynomial.C cO * Polynomial.X).coeff p = 0 := by
        rw [show p = (p - 1) + 1 by omega, Polynomial.coeff_mul_X, Polynomial.coeff_C]
        simp [hp1]
      have h2 : (Polynomial.C aO).coeff p = 0 := by
        rw [Polynomial.coeff_C]; simp [hp.ne_zero]
      simp [fO, h1, h2]
    refine ⟨fO, hmonic, hdeg, ?_, by simp [fO, hc_res, haO]⟩
    rw [show fO.map (algebraMap 𝒪[K] K) =
      Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C aO.1 by simp [fO]; rfl]
    refine ⟨0, Polynomial.C (-c⁻¹), ?_⟩
    have hderiv :
        (Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C aO.1).derivative =
          -Polynomial.C c := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
        CharP.cast_eq_zero, map_zero, zero_sub, sub_zero]
    rw [zero_mul, zero_add, hderiv, ← map_neg, ← Polynomial.C_mul, neg_mul_neg,
      inv_mul_cancel₀ hc0, map_one]

private lemma valuation_lt_one_of_coarsening_lt_one {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : IsCoarsening v w) {x : K}
    (hx : letI := w; valuation K x < 1) :
    letI := v; valuation K x < 1 := by
  let := v
  rw [← map_one (valuation K)]
  exact valuation_lt_of_coarsening_lt hvw (by rwa [map_one])

private lemma isSeparablyTameField_of_charZero_residue {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] [CharZero 𝓀[K]] : IsSeparablyTameField K :=
  (isTameField_of_charZero_residueField (K := K)).isTame (separableClosure K (K̃ K))

private lemma isSeparablyTameField_of_prime_residue {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] (hsam : IsSeparableAlgebraicallyMaximal K)
    {p : ℕ} (hp : p.Prime) [CharP 𝓀[K] p]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ)
    (hsurj : ∀ α : 𝓀[K], ∃ r : 𝓀[K], r ^ p = α) :
    IsSeparablyTameField K := by
  have : ExpChar 𝓀[K] p := .prime hp
  have hring : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
  have : PerfectRing 𝓀[K] p := PerfectRing.ofSurjective _ p fun α ↦ by
    obtain ⟨r, hr⟩ := hsurj α
    exact ⟨r, by simpa [frobenius_def] using hr⟩
  exact isSeparablyTameField_of_isSeparableAlgebraicallyMaximal_of_divisible_of_perfectField
    hsam (fun γ ↦ by rw [hring]; exact hdiv γ) (PerfectRing.toPerfectField _ p)

private lemma exists_separable_extension_res_pow_mem {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] [Nontrivial (ValueGroupWithZero K)ˣ] {p : ℕ} (hp : p.Prime) [CharP 𝓀[K] p]
    {α : 𝓀[K]} (hno : ∀ r : 𝓀[K], r ^ p ≠ α) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K (K̃ K) := absoluteValuativeExtension K
    ∃ L : IntermediateField K (K̃ K),
      L ≤ separableClosure K (K̃ K) ∧ FiniteDimensional K L ∧ Module.finrank K L = p ∧
        (letI := ValuativeRel.comap (algebraMap L (K̃ K))
         haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
         ∀ u : 𝓀[L], u ^ p ∈ Set.range (algebraMap 𝓀[K] 𝓀[L])) := by
  have hα0 : α ≠ 0 := fun h0 ↦ hno 0 (by rw [zero_pow hp.ne_zero, h0])
  obtain ⟨fO, hfO_monic, hfO_deg, hf_sep, hfO_res⟩ := exists_lift_X_pow_sub_C hp hα0
  let f : Polynomial K := fO.map (algebraMap 𝒪[K] K)
  have hdeg_map : (f.map (algebraMap K (K̃ K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (K̃ K)).injective,
      Polynomial.degree_eq_natDegree (hfO_monic.map _).ne_zero,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K), hfO_deg]
    exact_mod_cast hp.ne_zero
  obtain ⟨ϑ, hϑ_root⟩ := IsAlgClosed.exists_root (f.map (algebraMap K (K̃ K))) hdeg_map
  have hϑ : Polynomial.aeval ϑ f = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  let L : IntermediateField K (K̃ K) := K⟮ϑ⟯
  have hL_sep : L ≤ separableClosure K (K̃ K) :=
    adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr
      (hf_sep.of_dvd (minpoly.dvd K ϑ hϑ)))
  have hint : IsIntegral K ϑ := (Algebra.IsAlgebraic.isAlgebraic (R := K) ϑ).isIntegral
  have : FiniteDimensional K L := adjoin.finiteDimensional hint
  have hL_le : Module.finrank K L ≤ p := by
    rw [adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K ϑ hϑ)
      (hfO_monic.map _).ne_zero).trans_eq <| by
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K), hfO_deg]
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (K̃ K))
  have := valuativeExtension_of_intermediateField L
  have hϑ_le : valuation (K̃ K) ϑ ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).mp
      (mem_absoluteValuationSubring_of_isIntegral ⟨fO, hfO_monic, by
        have hcomp : algebraMap 𝒪[K] (K̃ K) =
            (algebraMap K (K̃ K)).comp (algebraMap 𝒪[K] K) := by ext x; rfl
        rw [hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
        exact hϑ⟩)
  let ϑL : L := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  have hϑL_le : valuation L ϑL ≤ 1 := by
    rw [← map_one (valuation L), ← (valuation L).vle_iff_le, ValuativeRel.comap_vle_iff]
    exact ((valuation (K̃ K)).vle_iff_le).mpr (by simpa using hϑ_le)
  let ϑO : 𝒪[L] := ⟨ϑL, mem_integer_iff_valuation_le_one.mpr hϑL_le⟩
  let ϑbar : 𝓀[L] := IsLocalRing.residue 𝒪[L] ϑO
  have hϑbar_pow : ϑbar ^ p = algebraMap 𝓀[K] 𝓀[L] α := by
    have hϑO_eval : fO.eval₂ (algebraMap 𝒪[K] 𝒪[L]) ϑO = 0 := by
      let j : 𝒪[L] →+* K̃ K := (algebraMap L (K̃ K)).comp (algebraMap 𝒪[L] L)
      apply (algebraMap L (K̃ K)).injective.comp Subtype.val_injective
      change j (fO.eval₂ (algebraMap 𝒪[K] 𝒪[L]) ϑO) = j 0
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : j.comp (algebraMap 𝒪[K] 𝒪[L]) =
          (algebraMap K (K̃ K)).comp (algebraMap 𝒪[K] K) := by ext x; rfl
      rw [hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]; exact hϑ
    have h0 := congrArg (IsLocalRing.residue 𝒪[L]) hϑO_eval
    rw [map_zero, Polynomial.hom_eval₂] at h0
    have hcomp : (IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[K] 𝒪[L]) =
        (algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K]) := by
      ext x
      exact (IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[K]) (S := 𝒪[L]) x).symm
    rw [hcomp, ← Polynomial.eval₂_map, hfO_res, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  let M : IntermediateField 𝓀[K] 𝓀[L] := adjoin 𝓀[K] {ϑbar}
  have hM_rank : Module.finrank 𝓀[K] M = p := by
    have haev : Polynomial.aeval ϑbar (Polynomial.X ^ p - Polynomial.C α) = 0 := by
      simp [hϑbar_pow]
    rw [adjoin.finrank ⟨_, Polynomial.monic_X_pow_sub_C α hp.ne_zero, haev⟩,
      ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hno)
        haev (Polynomial.monic_X_pow_sub_C α hp.ne_zero), Polynomial.natDegree_X_pow_sub_C]
  have : Module.Finite 𝓀[K] 𝓀[L] := finite_residueField_extension
  have hp_le_f : p ≤ inertiaDeg K L := hM_rank ▸ Submodule.finrank_le M.toSubmodule
  have := one_le_ramificationIdx (K := K) (L := L)
  have := ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)
  have hf_eq : inertiaDeg K L = p := by nlinarith [hp.pos]
  have hM_top : M = ⊤ := eq_top_iff.mpr fun y _ ↦ show y ∈ M.toSubmodule by
    rw [Submodule.eq_top_of_finrank_eq (S := M.toSubmodule)
      (show Module.finrank 𝓀[K] M = inertiaDeg K L by rw [hM_rank, hf_eq])]; trivial
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : CharP 𝓀[L] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective p
  have : ExpChar 𝓀[L] p := .prime hp
  let S₀ : Subfield 𝓀[L] := (algebraMap 𝓀[K] 𝓀[L]).fieldRange.comap (frobenius 𝓀[L] p)
  let S : IntermediateField 𝓀[K] 𝓀[L] :=
    { S₀ with algebraMap_mem' := fun r ↦ ⟨r ^ p, by rw [map_pow]; rfl⟩ }
  have hMS : M ≤ S := adjoin_simple_le_iff.mpr ⟨α, hϑbar_pow.symm⟩
  exact ⟨L, hL_sep, inferInstance, by nlinarith [hp.pos], fun u ↦ hMS (hM_top ▸ mem_top)⟩

/-- **Kuhlmann, §13.10, Lemma 13.47** (case `P₁` trivial): every non-trivial coarsening `w` of a
separably tame valued field `(K, v)` is again separably tame. -/
theorem isSeparablyTameField_of_coarsening {K : Type u} [Field K] [v : ValuativeRel K]
    [hv : IsHenselian K] (hK : IsSeparablyTameField K)
    {w : ValuativeRel K} (hvw : IsCoarsening v w)
    (hw_nt : letI := w; Nontrivial (ValueGroupWithZero K)ˣ) :
    letI := w
    haveI : IsHenselian K := @isHenselian_of_isCoarsening K _ v hv w hvw
    IsSeparablyTameField K := by
  have hw_hens : @IsHenselian K _ w := @isHenselian_of_isCoarsening K _ v hv w hvw
  have hw_sam : @IsSeparableAlgebraicallyMaximal K _ w hw_hens :=
    @IsSeparableAlgebraicallyMaximal.of_coarsening K _ v hv
      (@IsSeparablyTameField.isSeparableAlgebraicallyMaximal K _ v hv hK) w hvw hw_hens
  let := v; have := hv
  have hv_nt : Nontrivial (ValueGroupWithZero K)ˣ := by
    obtain ⟨c, hc0, hcw⟩ := @exists_lt_one_of_nontrivial K _ w hw_nt
    have hcv : valuation K c < 1 := valuation_lt_one_of_coarsening_lt_one hvw hcw
    exact ⟨⟨Units.mk0 (valuation K c) ((Valuation.ne_zero_iff _).mpr hc0), 1,
      fun h ↦ hcv.ne (congrArg Units.val h)⟩⟩
  have h3 : IsSeparableAlgebraicallyMaximal K ∧
      (∀ γ : (ValueGroupWithZero K)ˣ,
        ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ) ∧
      PerfectField 𝓀[K] :=
    ((isSeparablyTameField_tfae (K := K)).out 1 3).mp hK
  have hdiv_v := h3.2.1
  have hp_exp : ExpChar (letI := w; 𝓀[K]) (ringExpChar (letI := w; 𝓀[K])) := inferInstance
  generalize ringExpChar (letI := w; 𝓀[K]) = p at hp_exp
  cases hp_exp with
  | zero =>
    have hzero_w : CharZero (letI := w; 𝓀[K]) := inferInstance
    exact @isSeparablyTameField_of_charZero_residue K _ w hw_hens hzero_w
  | prime hp =>
    have hchar_w : CharP (letI := w; 𝓀[K]) p := inferInstance
    have hpw_lt : letI := w; valuation K (p : K) < 1 := by
      let := w
      exact (mem_maximalIdeal_iff_valuation_lt_one (p : 𝒪[K])).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_natCast, CharP.cast_eq_zero]))
    have hchar_v : CharP 𝓀[K] p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
      rw [← map_natCast (IsLocalRing.residue 𝒪[K])]
      exact (IsLocalRing.residue_eq_zero_iff (p : 𝒪[K])).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one (p : 𝒪[K])).mpr
          (valuation_lt_one_of_coarsening_lt_one hvw hpw_lt))
    have : ExpChar 𝓀[K] p := .prime hp
    have hring_v : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
    have hw_div : ∀ γ : (letI := w; (ValueGroupWithZero K)ˣ),
        ∃ δ : (letI := w; (ValueGroupWithZero K)ˣ), δ ^ p = γ := fun γ ↦ by
      obtain ⟨x, hx⟩ := @valuation_surjective K _ w γ.1
      have hx0 : x ≠ 0 := fun h0 ↦ γ.ne_zero (by rw [← hx, h0, map_zero])
      obtain ⟨δv, hδv⟩ := hdiv_v (Units.mk0 (valuation K x) ((Valuation.ne_zero_iff _).mpr hx0))
      rw [hring_v] at hδv
      obtain ⟨y, hy⟩ := valuation_surjective (K := K) δv.1
      have hy0 : y ≠ 0 := fun h0 ↦ δv.ne_zero (by rw [← hy, h0, map_zero])
      have hv_eq : valuation K (y ^ p) = valuation K x := by
        rw [map_pow, hy, ← Units.val_pow_eq_pow_val, hδv, Units.val_mk0]
      have hvw_eq : letI := w; valuation K (y ^ p) = valuation K x := by
        have h1 := hvw _ _ (((valuation K).vle_iff_le).mpr hv_eq.le)
        have h2 := hvw _ _ (((valuation K).vle_iff_le).mpr hv_eq.ge)
        let := w; exact le_antisymm (((valuation K).vle_iff_le).mp h1)
          (((valuation K).vle_iff_le).mp h2)
      let := w
      refine ⟨Units.mk0 (valuation K y) ((Valuation.ne_zero_iff _).mpr hy0), Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hvw_eq, hx]
    refine @isSeparablyTameField_of_prime_residue K _ w hw_hens hw_sam p hp hchar_w hw_div ?_
    intro α
    by_contra hno; push Not at hno
    obtain ⟨L, hL_sep, hL_fin, hL_rank, hwL_pow⟩ :=
      @exists_separable_extension_res_pow_mem K _ w hw_hens hw_nt p hp hchar_w α hno
    let wA := @absoluteValuativeRel K _ w hw_hens
    let wL := @ValuativeRel.comap L (K̃ K) _ _ wA (algebraMap L (K̃ K))
    have hwA_ext : @ValuativeExtension K (K̃ K) _ _ w wA _ :=
      @absoluteValuativeExtension K _ w hw_hens
    have hwL_ext : @ValuativeExtension K L _ _ w wL _ := by
      let := w; let := wA; have := hwA_ext; let := wL
      exact valuativeExtension_of_intermediateField L
    have ⟨hcop, hsep_res, hdef⟩ := hK L hL_sep hL_fin
    let vA := absoluteValuativeRel K; have hvA_ext := absoluteValuativeExtension K
    let vL := @ValuativeRel.comap L (K̃ K) _ _ vA (algebraMap L (K̃ K))
    have hvL_ext : @ValuativeExtension K L _ _ v vL _ := by
      let := vA; have := hvA_ext; let := vL; exact valuativeExtension_of_intermediateField L
    have hcoarsL : IsCoarsening vL wL := isCoarsening_comap_absolute hvw hw_hens L
    have hvL_pow : ∀ u : (letI := vL; 𝓀[L]), u ^ p ∈ Set.range (@algebraMap 𝓀[K]
        (letI := vL; 𝓀[L]) _ _ (by let := vL; have := hvL_ext; exact inferInstance)) := by
      intro u; obtain ⟨z, rfl⟩ := @IsLocalRing.residue_surjective (letI := vL; 𝒪[L]) _ _ u
      have hzw_le : @valuation L _ wL z.1 ≤ 1 := by
        have hv1 : vL.vle z.1 1 := by
          let := vL
          exact ((valuation L).vle_iff_le).mpr
            (by simpa using mem_integer_iff_valuation_le_one.mp z.2)
        let := wL; exact by simpa using ((valuation L).vle_iff_le).mp (hcoarsL z.1 1 hv1)
      let z_w : (letI := wL; 𝒪[L]) := ⟨z.1, by
        let := wL; exact mem_integer_iff_valuation_le_one.mpr hzw_le⟩
      obtain ⟨β, hβ⟩ := hwL_pow (@IsLocalRing.residue (letI := wL; 𝒪[L]) _ _ z_w)
      obtain ⟨k_w, rfl⟩ := @IsLocalRing.residue_surjective (letI := w; 𝒪[K]) _ _ β
      have hw_sub : @valuation L _ wL (z.1 ^ p - algebraMap K L k_w.1) < 1 := by
        let := w; let := wL; have := hwL_ext
        exact (mem_maximalIdeal_iff_valuation_lt_one (z_w ^ p - algebraMap 𝒪[K] 𝒪[L] k_w)).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp (by
            rw [map_sub, map_pow]
            change _ - algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] k_w) = 0
            rw [hβ, sub_self]))
      have hv_sub : @valuation L _ vL (z.1 ^ p - algebraMap K L k_w.1) < 1 :=
        valuation_lt_one_of_coarsening_lt_one hcoarsL hw_sub
      have hkv_le : valuation K k_w.1 ≤ 1 := by
        let := vL; have := hvL_ext
        have h1 : valuation L (algebraMap K L k_w.1) ≤ 1 := by
          rw [show algebraMap K L k_w.1 = z.1 ^ p + -(z.1 ^ p - algebraMap K L k_w.1) by ring]
          refine ((valuation L).map_add _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one₀ zero_le (mem_integer_iff_valuation_le_one.mp z.2)
          · exact (Valuation.map_neg (valuation L) _).trans_le hv_sub.le
        rwa [← mapValueGroupWithZero_valuation (A := K) (B := L),
          ← map_one (mapValueGroupWithZero K L),
          (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le] at h1
      let k_v : 𝒪[K] := ⟨k_w.1, mem_integer_iff_valuation_le_one.mpr hkv_le⟩
      let := vL; have := hvL_ext
      refine ⟨IsLocalRing.residue 𝒪[K] k_v, ?_⟩
      change IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] k_v) = _
      refine (sub_eq_zero.mp ?_).symm
      rw [← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_iff_valuation_lt_one]; exact hv_sub
    let := vL; have := hvL_ext
    have : Subsingleton (extensions K L) :=
      IsHenselian.subsingleton_extensions (K := K) (L := L)
    have hef : ramificationIdx K L * inertiaDeg K L = p :=
      ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L).mp
        hdef).trans hL_rank
    have he1 : ramificationIdx K L = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ ⟨inertiaDeg K L, hef.symm⟩ with h1 | hp'
      · exact h1
      · change Nat.Coprime (ramificationIdx K L) (ringExpChar 𝓀[K]) at hcop
        rw [hp', hring_v] at hcop
        exact (hp.ne_one (by simpa [Nat.gcd_self] using hcop.gcd_eq_one)).elim
    have hf_p : inertiaDeg K L = p := by rwa [he1, one_mul] at hef
    have : IsPurelyInseparable 𝓀[K] 𝓀[L] :=
      (isPurelyInseparable_iff_pow_mem 𝓀[K] p).mpr fun u ↦
        let ⟨c, hc⟩ := hvL_pow u; ⟨1, c, by rw [pow_one]; exact hc⟩
    have : Algebra.IsSeparable 𝓀[K] 𝓀[L] := hsep_res
    have : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := IsPurelyInseparable.isAlgebraic 𝓀[K] 𝓀[L]
    have hsurj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable 𝓀[K] 𝓀[L]
    have hf1 : inertiaDeg K L = 1 := by
      have h1 := LinearMap.finrank_range_of_inj (f := Algebra.linearMap 𝓀[K] 𝓀[L])
        (algebraMap 𝓀[K] 𝓀[L]).injective
      have htop : LinearMap.range (Algebra.linearMap 𝓀[K] 𝓀[L]) = ⊤ :=
        eq_top_iff.mpr fun y _ ↦ hsurj y
      rw [htop, finrank_top, Module.finrank_self] at h1
      exact h1
    exact hp.ne_one (hf_p.symm.trans hf1)


end ValuativeRel
