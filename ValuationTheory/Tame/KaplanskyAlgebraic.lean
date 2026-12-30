/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.Sylow
public import ValuationTheory.Tame.Kaplansky

/-!
# Algebraic extensions and degree criteria for Kaplansky fields (Kuhlmann, §13.11)

* **(R1)** `IsKaplanskyField.of_isAlgebraic`: algebraic extensions of Kaplansky fields are
  Kaplansky.
* **(R2)** `exists_pow_eq_of_no_extension_finrank_eq`,
  `perfectField_residueField_of_no_extension_finrank_eq` (`(KAP1)`/`(KAP2)` from no degree-`p`
  extension); `isKaplanskyField_of_forall_not_dvd_finrank` and
  `isKaplanskyField_of_forall_not_dvd_finrank_of_charP` (strengthened `(R2)`: no finite extension
  of degree divisible by `p`). See the note at the end of the file.
-/

@[expose] public section

open Polynomial ValuativeExtension
open scoped ValuativeRel IntermediateField

universe u

namespace ValuativeRel

/-! ### Valuation and polynomial helpers over `𝒪[K]` -/

private theorem pow_strictMono_of_ne_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {k : ℕ} (hk : k ≠ 0) : StrictMono (fun x : Γ ↦ x ^ k) :=
  fun _ _ hxy ↦ pow_lt_pow_left₀ hxy zero_le hk
private theorem valuation_eq_one_of_residue_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    {a : 𝒪[K]} (ha : IsLocalRing.residue 𝒪[K] a ≠ 0) : valuation K (a : K) = 1 := by
  refine le_antisymm a.2 (not_lt.mp fun hlt ↦ ha ?_)
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr fun ⟨u, hu⟩ ↦ ?_)
  have h1 : valuation K (a : K) * valuation K (u.inv : K) = 1 := by
    rw [← map_mul, show (a : K) * u.inv = 1 from congrArg Subtype.val (hu ▸ u.val_inv), map_one]
  have h2 := mul_le_of_le_one_right (a := valuation K (a : K)) zero_le
    (show valuation K (u.inv : K) ≤ 1 from u.inv.2)
  rw [h1] at h2; exact hlt.not_ge h2

private theorem exists_primitive_of_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    {f : K[X]} (hf : f ≠ 0) :
    ∃ (c : K) (g : 𝒪[K][X]), c ≠ 0 ∧ g.map (algebraMap 𝒪[K] K) = C c * f ∧
      g.map (IsLocalRing.residue 𝒪[K]) ≠ 0 := by
  classical
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image f.support
    (fun i ↦ valuation K (f.coeff i)) (support_nonempty.mpr hf)
  have hfj : f.coeff j ≠ 0 := mem_support_iff.mp hj_mem
  set c : K := (f.coeff j)⁻¹
  have hval_le : ∀ i : ℕ, valuation K (c * f.coeff i) ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ f.support
    · rw [map_mul, map_inv₀]
      exact (mul_le_mul_of_nonneg_left (hj_max i hi) zero_le).trans_eq
        (inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hfj))
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero]; exact zero_le
  let g : 𝒪[K][X] := ∑ i ∈ f.support, monomial i (⟨c * f.coeff i, hval_le i⟩ : 𝒪[K])
  have hg_coeff : ∀ n : ℕ, g.coeff n =
      if n ∈ f.support then (⟨c * f.coeff n, hval_le n⟩ : 𝒪[K]) else 0 := fun n ↦ by
    dsimp only [g]; rw [finsetSum_coeff]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  refine ⟨c, g, inv_ne_zero hfj, ?_, fun h0 ↦ ?_⟩
  · ext n; rw [coeff_map, coeff_C_mul, hg_coeff n]
    split_ifs with hn
    · rfl
    · rw [map_zero, notMem_support_iff.mp hn, mul_zero]
  · have hc0 : (g.map (IsLocalRing.residue 𝒪[K])).coeff j = 0 := by rw [h0, coeff_zero]
    simp only [coeff_map, hg_coeff j, hj_mem, ite_true] at hc0
    rw [show (⟨c * f.coeff j, hval_le j⟩ : 𝒪[K]) = 1 from Subtype.ext (inv_mul_cancel₀ hfj),
      map_one] at hc0
    exact one_ne_zero hc0

/-! ### Remark 1: Algebraic extensions of Kaplansky fields -/

private theorem ringExpChar_residueField_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ringExpChar 𝓀[L] = ringExpChar 𝓀[K] := by
  have : ExpChar 𝓀[L] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective (ringExpChar 𝓀[K])
  exact ringExpChar.eq 𝓀[L] (ringExpChar 𝓀[K])

/-- For any algebraic valuative field extension `L / K`, `𝓀[L] / 𝓀[K]` is algebraic.
(Kuhlmann, §13.11) -/
theorem isAlgebraic_residueField_of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := by
  refine ⟨fun ζ ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective ζ
  have ha_int : IsIntegral K (a : L) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (a : L)).isIntegral
  obtain ⟨c, g, _, hg_map, hg_res⟩ := exists_primitive_of_ne_zero (minpoly.ne_zero ha_int)
  have haeval_O : aeval a g = 0 := Subtype.val_injective <| by
    change algebraMap 𝒪[L] L (eval₂ (algebraMap 𝒪[K] 𝒪[L]) a g) = 0
    have hcomp : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) =
        (algebraMap K L).comp (algebraMap 𝒪[K] K) := by ext x; rfl
    rw [hom_eval₂, hcomp, ← eval₂_map, hg_map, eval₂_mul, eval₂_C, ← aeval_def,
      show algebraMap 𝒪[L] L a = (a : L) from rfl, minpoly.aeval, mul_zero]
  have hcomm : (algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K]) =
      (IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[K] 𝒪[L]) := by
    ext x; exact IsLocalRing.ResidueField.algebraMap_residue x
  refine ⟨g.map (IsLocalRing.residue 𝒪[K]), hg_res, ?_⟩
  rw [← ha, aeval_def, eval₂_map, hcomm, ← hom_eval₂]
  change IsLocalRing.residue 𝒪[L] (aeval a g) = 0; rw [haeval_O, map_zero]

private theorem exists_pow_mem_range_of_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [ValuativeRel K] [ValuativeRel L]
    [ValuativeExtension K L] (u : (ValueGroupWithZero L)ˣ) :
    ∃ (n : ℕ) (γ : (ValueGroupWithZero K)ˣ), 0 < n ∧
      Units.map (mapValueGroupWithZero K L).toMonoidHom γ = u ^ n := by
  classical
  obtain ⟨x, hx⟩ := valuation_surjective (K := L) u.1
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff (valuation L)).mp (hx.symm ▸ u.ne_zero)
  have hx_int : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  set f : K[X] := minpoly K x
  let t : ℕ → L := fun i ↦ algebraMap K L (f.coeff i) * x ^ i
  have hsum0 : ∑ i ∈ f.support, t i = 0 := by
    have haev : aeval x f = 0 := minpoly.aeval K x; rwa [aeval_def, eval₂_eq_sum, sum_def] at haev
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image f.support
    (fun i ↦ valuation L (t i)) (support_nonempty.mpr (minpoly.ne_zero hx_int))
  have hti₀_pos : 0 < valuation L (t i₀) := (Valuation.pos_iff _).mpr <| mul_ne_zero
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (mem_support_iff.mp hi₀_mem))
    (pow_ne_zero i₀ hx0)
  have hex : ∃ j ∈ f.support, j ≠ i₀ ∧ valuation L (t j) = valuation L (t i₀) := by
    by_contra hno; push Not at hno
    have hlt : valuation L (∑ j ∈ f.support.erase i₀, t j) < valuation L (t i₀) :=
      (valuation L).map_sum_lt' hti₀_pos fun j hj ↦ lt_of_le_of_ne
        (hi₀_max j (Finset.mem_of_mem_erase hj))
        (hno j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hadd : t i₀ + ∑ j ∈ f.support.erase i₀, t j = 0 := by
      rw [Finset.add_sum_erase f.support t hi₀_mem]; exact hsum0
    rw [eq_neg_of_add_eq_zero_left hadd, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨j, hj_mem, hj_ne, hj_val⟩ := hex
  have hpair : ∀ a b : ℕ, a ∈ f.support → b ∈ f.support → a < b →
      valuation L (t a) = valuation L (t b) →
      ∃ (n : ℕ) (γ : (ValueGroupWithZero K)ˣ), 0 < n ∧
        Units.map (mapValueGroupWithZero K L).toMonoidHom γ = u ^ n := by
    intro a b ha hb hab hval
    let γa := Units.mk0 (valuation K (f.coeff a))
      ((Valuation.ne_zero_iff _).mpr (mem_support_iff.mp ha))
    let γb := Units.mk0 (valuation K (f.coeff b))
      ((Valuation.ne_zero_iff _).mpr (mem_support_iff.mp hb))
    let φ := Units.map (mapValueGroupWithZero K L).toMonoidHom
    refine ⟨b - a, γa * γb⁻¹, Nat.sub_pos_of_lt hab, ?_⟩
    have hmul : φ γa * u ^ a = φ γb * u ^ b := Units.ext <| by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      change mapValueGroupWithZero K L (valuation K (f.coeff a)) * u.1 ^ a =
        mapValueGroupWithZero K L (valuation K (f.coeff b)) * u.1 ^ b
      simpa only [t, map_mul, map_pow, hx, mapValueGroupWithZero_valuation] using hval
    have hcancel : φ γa = φ γb * u ^ (b - a) := mul_right_cancel (b := u ^ a) <| by
      rw [hmul, mul_assoc, ← pow_add, add_comm (b - a) a, Nat.add_sub_of_le hab.le]
    change φ (γa * γb⁻¹) = u ^ (b - a)
    rw [map_mul, map_inv, hcancel, mul_comm, inv_mul_cancel_left]
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · exact hpair j i₀ hj_mem hi₀_mem hlt hj_val
  · exact hpair i₀ j hi₀_mem hj_mem hgt hj_val.symm

private theorem exists_pow_eq_of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {p : ℕ} (hp : p.Prime)
    (hK : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ)
    (u : (ValueGroupWithZero L)ˣ) : ∃ w : (ValueGroupWithZero L)ˣ, w ^ p = u := by
  let φ := Units.map (mapValueGroupWithZero K L).toMonoidHom
  suffices ∀ n : ℕ, 0 < n → ∀ γ : (ValueGroupWithZero K)ˣ, φ γ = u ^ n →
      ∃ w : (ValueGroupWithZero L)ˣ, w ^ p = u by
    obtain ⟨n, γ, hn, hγ⟩ := exists_pow_mem_range_of_isAlgebraic (K := K) u; exact this n hn γ hγ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn γ hγ
    by_cases hdvd : p ∣ n
    · obtain ⟨k, rfl⟩ := hdvd; have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn
      obtain ⟨γ₁, hγ₁⟩ := hK γ
      have hpow : (φ γ₁) ^ p = (u ^ k) ^ p := by
        rw [← map_pow, hγ₁, hγ, ← pow_mul, mul_comm k p]
      have heq : φ γ₁ = u ^ k := Units.ext <|
        (pow_strictMono_of_ne_zero hp.ne_zero).injective (by
          simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hpow)
      exact ih k (lt_mul_of_one_lt_left hk0 hp.one_lt) hk0 γ₁ heq
    · have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hdvd).symm
      obtain ⟨γ₁, hγ₁⟩ := hK γ
      have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p := by
        have h := Nat.gcd_eq_gcd_ab n p; rwa [hcop.gcd_eq_one, Nat.cast_one] at h
      refine ⟨φ γ₁ ^ Nat.gcdA n p * u ^ Nat.gcdB n p, ?_⟩
      rw [mul_pow, ← zpow_natCast (φ γ₁ ^ Nat.gcdA n p) p, ← zpow_mul, mul_comm (Nat.gcdA n p),
        zpow_mul, zpow_natCast, ← map_pow, hγ₁, hγ, ← zpow_natCast u n, ← zpow_mul,
        ← zpow_natCast (u ^ Nat.gcdB n p) p, ← zpow_mul, mul_comm (Nat.gcdB n p), ← zpow_add,
        ← hbez, zpow_one]

private theorem not_dvd_finrank_of_isAlgebraic_of_perfectField
    {k k' : Type u} [Field k] [Field k'] [Algebra k k'] [Algebra.IsAlgebraic k k']
    [PerfectField k] {p : ℕ} [hp : Fact p.Prime]
    (hk : ∀ (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E]
      [Algebra.IsSeparable k E], ¬ p ∣ Module.finrank k E)
    (E : Type u) [Field E] [Algebra k' E] [FiniteDimensional k' E]
    [Algebra.IsSeparable k' E] : ¬ p ∣ Module.finrank k' E := by
  intro hdvd; have : Algebra.IsAlgebraic k' E := Algebra.IsAlgebraic.of_finite k' E
  let φ : E →ₐ[k'] AlgebraicClosure k' := IsAlgClosed.lift
  let E₀ := φ.fieldRange; let e := φ.equivFieldRange
  have : FiniteDimensional k' E₀ := e.toLinearEquiv.finiteDimensional
  have hE₀_dvd : p ∣ Module.finrank k' E₀ := by rwa [← e.toLinearEquiv.finrank_eq]
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Normal k' (AlgebraicClosure k') := IsAlgClosure.normal k' (AlgebraicClosure k')
  let M := IntermediateField.normalClosure k' E₀ (AlgebraicClosure k')
  have : FiniteDimensional k' M := normalClosure.is_finiteDimensional k' E₀ (AlgebraicClosure k')
  have : Normal k' M := normalClosure.normal k' E₀ (AlgebraicClosure k')
  have : Algebra.IsAlgebraic k' M := Algebra.IsAlgebraic.of_finite k' M
  have : Algebra.IsSeparable k' M := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois k' M := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hM_dvd : p ∣ Module.finrank k' M := hE₀_dvd.trans <| by
    have := Module.Free.of_divisionRing k' E₀; have := Module.Free.of_divisionRing E₀ M
    exact Module.finrank_dvd_finrank_right k' E₀ M
  obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := M ≃ₐ[k'] M) p (n := 1)
    (by rw [pow_one, IsGalois.card_aut_eq_finrank k' M]; exact hM_dvd)
  let F₁ : IntermediateField k' M := IntermediateField.fixedField H
  have : FiniteDimensional F₁ M := Module.Finite.of_restrictScalars_finite k' F₁ M
  have : Algebra.IsSeparable F₁ M := Algebra.isSeparable_tower_top_of_isSeparable k' F₁ M
  obtain ⟨β, hβ_prim⟩ := Field.exists_primitive_element F₁ M
  have hβ_int_F₁ : IsIntegral F₁ β := Algebra.IsSeparable.isIntegral F₁ β
  have hmin_deg : (minpoly F₁ β).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hβ_int_F₁, hβ_prim,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      IntermediateField.finrank_fixedField_eq_card H, hH_card, pow_one]
  let : Algebra k M := ((algebraMap k' M).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic k M := Algebra.IsAlgebraic.trans k k' M
  let gM : M[X] := (minpoly F₁ β).map (algebraMap F₁ M)
  let K₁ : IntermediateField k M := IntermediateField.adjoin k (gM.coeffs : Set M)
  have : FiniteDimensional k K₁ := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  let F₁k : IntermediateField k M :=
    { F₁.toSubfield with algebraMap_mem' := fun c ↦ F₁.algebraMap_mem (algebraMap k k' c) }
  have hK₁_le_F₁ : K₁ ≤ F₁k := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
    rw [Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨n, -, rfl⟩ := hx; rw [coeff_map]; exact ((minpoly F₁ β).coeff n).2
  let gK₁ : K₁[X] := gM.toSubring K₁.toSubring (IntermediateField.subset_adjoin k _)
  have haeval_gK₁ : aeval β gK₁ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; erw [gM.map_toSubring K₁.toSubring]
    rw [eval_map_algebraMap]; exact minpoly.aeval F₁ β
  have hgK₁_mon : gK₁.Monic := (gM.monic_toSubring _ _).mpr ((minpoly.monic hβ_int_F₁).map _)
  have hβ_int_K₁ : IsIntegral K₁ β := ⟨gK₁, hgK₁_mon, haeval_gK₁⟩
  have hmin_le : (minpoly K₁ β).natDegree ≤ p := by
    have hle := natDegree_le_of_dvd (minpoly.dvd K₁ β haeval_gK₁) hgK₁_mon.ne_zero
    rwa [natDegree_toSubring, natDegree_map, hmin_deg] at hle
  let ι : K₁ →+* F₁ :=
    { toFun := fun x ↦ ⟨x.1, hK₁_le_F₁ x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmin_ge : p ≤ (minpoly K₁ β).natDegree := by
    have hι : (algebraMap F₁ M).comp ι = algebraMap K₁ M := by ext x; rfl
    have haeval_ι : aeval β ((minpoly K₁ β).map ι) = 0 := by
      rw [aeval_def, eval₂_map, hι, ← aeval_def, minpoly.aeval]
    have hle := natDegree_le_of_dvd (minpoly.dvd F₁ β haeval_ι)
      ((minpoly.monic hβ_int_K₁).map ι).ne_zero
    rwa [hmin_deg, natDegree_map] at hle
  let K₂ : IntermediateField K₁ M := IntermediateField.adjoin K₁ {β}
  let : Algebra k K₂ := ((algebraMap K₁ K₂).comp (algebraMap k K₁)).toAlgebra
  have : IsScalarTower k K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₁ K₂ := IntermediateField.adjoin.finiteDimensional hβ_int_K₁
  have : FiniteDimensional k K₂ := Module.Finite.trans K₁ K₂
  have : Algebra.IsAlgebraic k K₂ := Algebra.IsAlgebraic.of_finite k K₂
  have : Algebra.IsSeparable k K₂ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.Free k K₁ := Module.Free.of_divisionRing k K₁
  have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
  exact hk K₂ ⟨Module.finrank k K₁, by
    rw [← Module.finrank_mul_finrank k K₁ K₂, IntermediateField.adjoin.finrank hβ_int_K₁,
      le_antisymm hmin_le hmin_ge, mul_comm]⟩

/-- **Kuhlmann, §13.11 (Remark 1)**: every algebraic extension of a Kaplansky field (equipped with
an arbitrary extension of the valuation) is again a Kaplansky field. -/
theorem IsKaplanskyField.of_isAlgebraic {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (hK : IsKaplanskyField K) : IsKaplanskyField L := by
  have hexp : ringExpChar 𝓀[L] = ringExpChar 𝓀[K] := ringExpChar_residueField_eq (K := K) (L := L)
  have : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := isAlgebraic_residueField_of_isAlgebraic
  have : PerfectField 𝓀[K] := hK.perfectField_residueField
  have hperfL : PerfectField 𝓀[L] := Algebra.IsAlgebraic.perfectField 𝓀[K]
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp
  cases hp_exp with
  | zero => exact isKaplanskyField_of_ringExpChar_eq_one (hexp.trans hpdef)
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun u ↦ ?_, hperfL, Or.inr fun E _ _ _ _ ↦ ?_⟩
    · rw [hexp, hpdef]
      exact exists_pow_eq_of_isAlgebraic (K := K) hp (by simpa only [hpdef] using hK.1) u
    · rw [hexp, hpdef]
      refine not_dvd_finrank_of_isAlgebraic_of_perfectField (k := 𝓀[K]) (k' := 𝓀[L])
        (fun E' _ _ _ _ ↦ ?_) E
      rcases hK.2.2 with h1 | hsep
      · exact absurd (hpdef.symm.trans h1) hp.ne_one
      · exact hpdef ▸ hsep E'

/-! ### Remark 2: Criteria via non-existence of extensions of degree `p` or divisible by `p` -/

private theorem exists_monic_lift_of_monic {K : Type*} [Field K] [ValuativeRel K]
    {f : 𝓀[K][X]} (hf : f.Monic) :
    ∃ F : 𝒪[K][X], F.Monic ∧ F.map (IsLocalRing.residue 𝒪[K]) = f := by
  classical
  choose lift hlift using IsLocalRing.residue_surjective (R := 𝒪[K])
  let d : ℕ := f.natDegree
  let F : 𝒪[K][X] := X ^ d + ∑ i ∈ Finset.range d, monomial i (lift (f.coeff i))
  have hF_coeff : ∀ n : ℕ, F.coeff n =
      if n = d then 1 else if n < d then lift (f.coeff n) else 0 := fun n ↦ by
    dsimp only [F]; rw [coeff_add, coeff_X_pow, finsetSum_coeff]; simp only [coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range d) n (fun i ↦ lift (f.coeff i))]
    simp only [Finset.mem_range]
    split_ifs <;> simp_all
  have hdeg_le : F.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    simp [hF_coeff n, Nat.ne_of_gt hn, not_lt_of_gt hn]
  have hcoeff_d : F.coeff d = 1 := by simp [hF_coeff d]
  refine ⟨F, by rw [Monic, leadingCoeff,
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by simp [hcoeff_d])), hcoeff_d], ?_⟩
  ext n; rw [coeff_map, hF_coeff n]
  split_ifs with h1 h2
  · subst h1; rw [map_one, hf.coeff_natDegree]
  · exact hlift (f.coeff n)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1))]

private theorem irreducible_map_of_monic_of_irreducible_residue {K : Type*} [Field K]
    [ValuativeRel K] {F : 𝒪[K][X]} (hF_mon : F.Monic)
    (hF_irr : Irreducible (F.map (IsLocalRing.residue 𝒪[K]))) :
    Irreducible (F.map (algebraMap 𝒪[K] K)) := by
  have hFK_mon := hF_mon.map (algebraMap 𝒪[K] K)
  have hFK_deg := hF_mon.natDegree_map (algebraMap 𝒪[K] K)
  have hFres_deg := hF_mon.natDegree_map (IsLocalRing.residue 𝒪[K])
  refine ⟨fun hu ↦ hF_irr.not_isUnit ?_, fun G H hGH ↦ ?_⟩
  · have h0 : F.natDegree = 0 := hFK_deg ▸ natDegree_eq_zero_of_isUnit hu
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hF_irr.ne_zero, hFres_deg, h0, Nat.cast_zero]
  · have hG0 : G ≠ 0 := left_ne_zero_of_mul (hGH ▸ hFK_mon.ne_zero)
    have hH0 : H ≠ 0 := right_ne_zero_of_mul (hGH ▸ hFK_mon.ne_zero)
    obtain ⟨c₁, G₀, hc₁, hG₀_map, hG₀_res⟩ := exists_primitive_of_ne_zero hG0
    obtain ⟨c₂, H₀, hc₂, hH₀_map, hH₀_res⟩ := exists_primitive_of_ne_zero hH0
    have hprod_map : (G₀ * H₀).map (algebraMap 𝒪[K] K) =
        C (c₁ * c₂) * F.map (algebraMap 𝒪[K] K) := by
      rw [Polynomial.map_mul, hG₀_map, hH₀_map, map_mul, hGH]; ring
    have hprod_res : (G₀ * H₀).map (IsLocalRing.residue 𝒪[K]) ≠ 0 := by
      rw [Polynomial.map_mul]; exact mul_ne_zero hG₀_res hH₀_res
    have hc12_le : valuation K (c₁ * c₂) ≤ 1 := by
      have hlead : ((G₀ * H₀).map (algebraMap 𝒪[K] K)).coeff F.natDegree = c₁ * c₂ := by
        rw [hprod_map, coeff_C_mul, coeff_map, hF_mon.coeff_natDegree, map_one, mul_one]
      rw [coeff_map] at hlead; rw [← hlead]; exact ((G₀ * H₀).coeff F.natDegree).2
    have hc12_ge : 1 ≤ valuation K (c₁ * c₂) := by
      obtain ⟨j, hj⟩ := support_nonempty.mpr hprod_res
      have hj_val : valuation K (algebraMap 𝒪[K] K ((G₀ * H₀).coeff j)) = 1 :=
        valuation_eq_one_of_residue_ne_zero (by rwa [mem_support_iff, coeff_map] at hj)
      have hj_eq : algebraMap 𝒪[K] K ((G₀ * H₀).coeff j) =
          (c₁ * c₂) * algebraMap 𝒪[K] K (F.coeff j) := by
        have h := congrArg (fun p : K[X] ↦ p.coeff j) hprod_map
        rwa [coeff_map, coeff_C_mul, coeff_map] at h
      rw [← hj_val, hj_eq, map_mul]; exact mul_le_of_le_one_right zero_le (F.coeff j).2
    let u : 𝒪[K] := ⟨(c₁ * c₂)⁻¹, by
      change valuation K (c₁ * c₂)⁻¹ ≤ 1; rw [map_inv₀, le_antisymm hc12_le hc12_ge, inv_one]⟩
    have hinj : Function.Injective (algebraMap 𝒪[K] K) := Subtype.val_injective
    have hF_eq : F = C u * (G₀ * H₀) :=
      Polynomial.map_injective (algebraMap 𝒪[K] K) hinj <| by
        rw [Polynomial.map_mul, map_C, hprod_map, ← mul_assoc, ← map_mul]
        change F.map (algebraMap 𝒪[K] K) =
          C ((c₁ * c₂)⁻¹ * (c₁ * c₂)) * F.map (algebraMap 𝒪[K] K)
        rw [inv_mul_cancel₀ (mul_ne_zero hc₁ hc₂), map_one, one_mul]
    have hf_fac : F.map (IsLocalRing.residue 𝒪[K]) =
        (C (IsLocalRing.residue 𝒪[K] u) * G₀.map (IsLocalRing.residue 𝒪[K])) *
          H₀.map (IsLocalRing.residue 𝒪[K]) := by
      rw [hF_eq, Polynomial.map_mul, Polynomial.map_mul, map_C, mul_assoc]
    have hmap_le : ∀ {P : 𝒪[K][X]}, (P.map (IsLocalRing.residue 𝒪[K])).natDegree ≤ P.natDegree :=
      fun {P} ↦ natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        rw [coeff_map, coeff_eq_zero_of_natDegree_lt hn, map_zero]
    have hdeg_le_G :
        (C (IsLocalRing.residue 𝒪[K] u) * G₀.map (IsLocalRing.residue 𝒪[K])).natDegree ≤
          G.natDegree :=
      (natDegree_C_mul_le (IsLocalRing.residue 𝒪[K] u)
        (G₀.map (IsLocalRing.residue 𝒪[K]))).trans (hmap_le.trans_eq (by
          rw [← natDegree_map_eq_of_injective hinj G₀, hG₀_map, natDegree_C_mul hc₁]))
    have hdeg_le_H : (H₀.map (IsLocalRing.residue 𝒪[K])).natDegree ≤ H.natDegree :=
      hmap_le.trans_eq (by
        rw [← natDegree_map_eq_of_injective hinj H₀, hH₀_map, natDegree_C_mul hc₂])
    have hdeg_sum :
        (C (IsLocalRing.residue 𝒪[K] u) * G₀.map (IsLocalRing.residue 𝒪[K])).natDegree +
          (H₀.map (IsLocalRing.residue 𝒪[K])).natDegree = G.natDegree + H.natDegree := by
      rw [← natDegree_mul (left_ne_zero_of_mul (hf_fac ▸ hF_irr.ne_zero)) hH₀_res, ← hf_fac,
        hFres_deg, ← hFK_deg, hGH, natDegree_mul hG0 hH0]
    rcases hF_irr.isUnit_or_isUnit hf_fac with hu1 | hu2
    · left; have h0 := natDegree_eq_zero_of_isUnit hu1
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hG0, show G.natDegree = 0 by omega,
        Nat.cast_zero]
    · right; have h0 := natDegree_eq_zero_of_isUnit hu2
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hH0, show H.natDegree = 0 by omega,
        Nat.cast_zero]

private theorem exists_extension_finrank_eq_of_irreducible {K : Type u} [Field K]
    {f : K[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
      Module.finrank K L = f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf_irr⟩; let pb := AdjoinRoot.powerBasis' hf_mon
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, Module.Finite.of_basis pb.basis, ?_⟩
  rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]; rfl

/-- If `(K, v)` admits no field extension of degree `p = ringExpChar 𝓀[K]`, then its value group
is `p`-divisible (`(KAP1)` of Kuhlmann, §13.11). -/
theorem exists_pow_eq_of_no_extension_finrank_eq {K : Type u} [Field K] [ValuativeRel K]
    (hno : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≠ ringExpChar 𝓀[K])
    (γ : (ValueGroupWithZero K)ˣ) :
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp hno
  cases hp_exp with
  | zero => exact ⟨γ, pow_one γ⟩
  | prime hp =>
    by_contra hnot; push Not at hnot
    obtain ⟨x, hx⟩ := valuation_surjective (K := K) γ.1
    have hno_root : ∀ b : K, b ^ p ≠ x := fun b hb ↦ by
      have hb0 : b ≠ 0 := fun h0 ↦
        γ.ne_zero (by rw [← hx, ← hb, h0, zero_pow hp.ne_zero, map_zero])
      refine hnot (Units.mk0 (valuation K b) ((Valuation.ne_zero_iff _).mpr hb0)) (Units.ext ?_)
      change (valuation K b) ^ p = γ.1; rw [← map_pow, hb, hx]
    obtain ⟨L, _, _, _, hrank⟩ := exists_extension_finrank_eq_of_irreducible
      (monic_X_pow_sub_C x hp.ne_zero) (X_pow_sub_C_irreducible_of_prime hp hno_root)
    rw [natDegree_X_pow_sub_C] at hrank; exact hno L hrank

/-- If `(K, v)` admits no field extension of degree `p = ringExpChar 𝓀[K]`, then its residue
field `𝓀[K]` is perfect (`(KAP2)` of Kuhlmann, §13.11). -/
theorem perfectField_residueField_of_no_extension_finrank_eq {K : Type u} [Field K]
    [ValuativeRel K]
    (hno : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≠ ringExpChar 𝓀[K]) :
    PerfectField 𝓀[K] := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp hno
  cases hp_exp with
  | zero => exact PerfectField.ofCharZero
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩; have : ExpChar 𝓀[K] p := .prime hp
    have : PerfectRing 𝓀[K] p := PerfectRing.ofSurjective 𝓀[K] p fun a' ↦ by
      by_contra hnot; push Not at hnot
      have hnot' : ∀ r : 𝓀[K], r ^ p ≠ a' := fun r ↦ by simpa [frobenius_def] using hnot r
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective a'
      have ha_val : valuation K (a : K) = 1 := valuation_eq_one_of_residue_ne_zero
        (ha.symm ▸ fun h0 ↦ hnot' 0 (by rw [zero_pow hp.ne_zero, h0]))
      have hno_root : ∀ b : K, b ^ p ≠ (a : K) := fun b hb ↦ by
        have hb_val : valuation K b = 1 := (pow_strictMono_of_ne_zero hp.ne_zero).injective <| by
          rw [← map_pow, hb, ha_val, one_pow]
        let b_int : 𝒪[K] := ⟨b, by change valuation K b ≤ 1; rw [hb_val]⟩
        exact hnot' (IsLocalRing.residue 𝒪[K] b_int)
          (by rw [← map_pow, show b_int ^ p = a from Subtype.ext hb, ha])
      obtain ⟨L, _, _, _, hrank⟩ := exists_extension_finrank_eq_of_irreducible
        (monic_X_pow_sub_C (a : K) hp.ne_zero) (X_pow_sub_C_irreducible_of_prime hp hno_root)
      rw [natDegree_X_pow_sub_C] at hrank; exact hno L hrank
    exact PerfectRing.toPerfectField 𝓀[K] p

/-- **Kuhlmann, §13.11 (remark)**, with the hypothesis strengthened to: `(K, v)` admits no finite
field extension of degree divisible by `p = ringExpChar 𝓀[K]` (when `char 𝓀[K] = p > 0`), then
`(K, v)` is a Kaplansky field. -/
theorem isKaplanskyField_of_forall_not_dvd_finrank {K : Type u} [Field K] [ValuativeRel K]
    (hK : ringExpChar 𝓀[K] = 1 ∨
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        ¬ ringExpChar 𝓀[K] ∣ Module.finrank K L) :
    IsKaplanskyField K := by
  rcases hK with h1 | hno
  · exact isKaplanskyField_of_ringExpChar_eq_one h1
  · have hno_eq : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≠ ringExpChar 𝓀[K] := fun L _ _ _ heq ↦ hno L (heq ▸ dvd_refl _)
    refine ⟨exists_pow_eq_of_no_extension_finrank_eq hno_eq,
      perfectField_residueField_of_no_extension_finrank_eq hno_eq, Or.inr ?_⟩
    intro E _ _ _ _ hdvd
    obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element 𝓀[K] E
    have hα_int : IsIntegral 𝓀[K] α := Algebra.IsSeparable.isIntegral 𝓀[K] α
    have hf_deg : (minpoly 𝓀[K] α).natDegree = Module.finrank 𝓀[K] E := by
      rw [← IntermediateField.adjoin.finrank hα_int, hα_prim,
        IntermediateField.topEquiv.toLinearEquiv.finrank_eq]
    obtain ⟨F, hF_mon, hF_map⟩ := exists_monic_lift_of_monic (minpoly.monic hα_int)
    obtain ⟨L, _, _, _, hrank⟩ := exists_extension_finrank_eq_of_irreducible (hF_mon.map _)
      (irreducible_map_of_monic_of_irreducible_residue hF_mon
        (hF_map.symm ▸ minpoly.irreducible hα_int))
    rw [hF_mon.natDegree_map _, ← hF_mon.natDegree_map (IsLocalRing.residue 𝒪[K]), hF_map,
      hf_deg] at hrank
    exact hno L (hrank.symm ▸ hdvd)

/-- **Kuhlmann, §13.11 (remark, prime residue characteristic)**, with the hypothesis strengthened
to: if `char 𝓀[K] = p` is prime and `K` admits no finite extension of degree divisible by `p`,
then `K` is Kaplansky. -/
theorem isKaplanskyField_of_forall_not_dvd_finrank_of_charP {K : Type u} [Field K]
    [ValuativeRel K] {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (hno : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      ¬ p ∣ Module.finrank K L) : IsKaplanskyField K := by
  have : ExpChar 𝓀[K] p := .prime hp.out
  exact isKaplanskyField_of_forall_not_dvd_finrank (Or.inr (ringExpChar.eq 𝓀[K] p ▸ hno))

end ValuativeRel

/-!
Kuhlmann, §13.11 states: "If a field `(K, v)` does not admit extensions of degree `p`, then it is a
Kaplansky field." `(KAP1)` and `(KAP2)` follow from the absence of extensions of degree `p`. For
`(KAP3)` the argument here uses the stronger hypothesis that `K` admits no finite extension of
degree divisible by `p`; the literal statement is not formalized.
-/
