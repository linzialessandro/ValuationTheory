/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_50Base
public import ValuationTheory.Tame.RatFuncTAdic
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Examples 14.50: maximal valuations on `ℂ` with non-henselian restriction to `ℝ` (§14.14)

Formalizes the `ℂ|ℝ` examples of **Kuhlmann, *Valuation Theory*, §14.14, Examples 14.50**:
* `ValuativeRel.example14_50_complex_charZero`: residue characteristic `0`.
* `ValuativeRel.example14_50_complex_mixedChar`: residue characteristic `p` (mixed characteristic).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Examples 14.50 (p. 388).
-/

@[expose] public section

open scoped ValuativeRel Cardinal WithZero
open ValuativeExtension

namespace ValuativeRel

/-! ### Private transfer and restriction helpers -/

private lemma not_isTrivial_of_valuativeExtension {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (hnt : ¬ IsTrivial (inferInstance : ValuativeRel K)) :
    ¬ IsTrivial (inferInstance : ValuativeRel L) := fun hL ↦ hnt <|
  (isTrivial_iff_integer_eq_top _).mpr (eq_top_iff.mpr fun a _ ↦ by
    have haL : algebraMap K L a ∈ 𝒪[L] := (isTrivial_iff_integer_eq_top _).mp hL ▸ trivial
    rw [mem_integer_iff_vle_one (inferInstance : ValuativeRel L), ← map_one (algebraMap K L)] at haL
    exact (mem_integer_iff_vle_one (inferInstance : ValuativeRel K) a).mpr
      ((ValuativeExtension.vle_iff_vle (A := K) (B := L) a 1).mp haL))

private lemma val_lt_one_of_compatible_exp_neg_one {K : Type*} [Field K] [ValuativeRel K]
    {v : Valuation K ℤᵐ⁰} [v.Compatible] {x : K} (hx : v x = WithZero.exp (-1 : ℤ)) :
    valuation K x < 1 := by
  have hle : x ≤ᵥ (1 : K) := by
    rw [Valuation.vle_iff_le (v := v), hx, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide
  have hnle : ¬ ((1 : K) ≤ᵥ x) := fun h ↦ by
    rw [Valuation.vle_iff_le (v := v), hx, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    exact (by decide : ¬ ((0 : ℤ) ≤ -1)) h
  exact lt_of_le_of_ne (by simpa using (valuation K).vle_iff_le.mp hle)
    fun h1 ↦ hnle ((valuation K).vle_iff_le.mpr (by simp [h1]))

private lemma not_isTrivial_of_val_lt_one {K : Type*} [Field K] [ValuativeRel K]
    {x : K} (hx0 : x ≠ 0) (hx : valuation K x < 1) :
    ¬ IsTrivial (inferInstance : ValuativeRel K) := fun hK ↦ by
  have hle : (valuation K x)⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    exact mem_integer_iff_valuation_le_one.mp ((isTrivial_iff_integer_eq_top _).mp hK ▸ trivial)
  have hne : valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  have hlt := mul_lt_mul_of_pos_right hx (lt_of_le_of_ne zero_le (inv_ne_zero hne).symm)
  rw [mul_inv_cancel₀ hne, one_mul] at hlt; exact not_lt_of_ge hle hlt

private lemma example14_50_isImmediate_of_ringEquiv {K M : Type*} [Field K] [Field M]
    [ValuativeRel K] [ValuativeRel M] (e : K ≃+* M) (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y) :
    letI : Algebra K M := e.toRingHom.toAlgebra
    haveI : ValuativeExtension K M := ⟨he⟩
    IsImmediate K M := by
  let : Algebra K M := e.toRingHom.toAlgebra; have : ValuativeExtension K M := ⟨he⟩
  refine ⟨fun γ ↦ ?_, fun ζ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := valuation_surjective (K := M) γ
    refine ⟨valuation K (e.symm y), ?_⟩
    rw [mapValueGroupWithZero_valuation]; exact congrArg (valuation M) (e.apply_symm_apply y)
  · obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ζ
    have hy : e.symm y.1 ∈ 𝒪[K] := by
      rw [mem_integer_iff_vle_one (inferInstance : ValuativeRel K), ← he, map_one,
        e.apply_symm_apply]
      exact (mem_integer_iff_vle_one (inferInstance : ValuativeRel M) y.1).mp y.2
    refine ⟨IsLocalRing.residue 𝒪[K] ⟨e.symm y.1, hy⟩, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[M]) _ = _
    rw [IsLocalRing.ResidueField.map_residue]; congr 1; exact Subtype.ext (e.apply_symm_apply y.1)

private lemma isMaximalField_comap_ringEquiv {K M : Type} [Field K] [Field M]
    [ValuativeRel M] (e : K ≃+* M) (hmax : IsMaximalField M) :
    letI : ValuativeRel K := ValuativeRel.comap e.toRingHom
    IsMaximalField K := by
  let : ValuativeRel K := ValuativeRel.comap e.toRingHom
  intro L _ _ _ _ himmKL
  let : Algebra M K := e.symm.toRingHom.toAlgebra
  let : Algebra M L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower M K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have he_symm : ∀ x y : M, e.symm x ≤ᵥ e.symm y ↔ x ≤ᵥ y := fun x y ↦ by
    rw [ValuativeRel.comap_vle_iff]; change e (e.symm x) ≤ᵥ e (e.symm y) ↔ x ≤ᵥ y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have : ValuativeExtension M K := ⟨he_symm⟩
  have : ValuativeExtension M L := ⟨fun x y ↦
    (ValuativeExtension.vle_iff_vle (A := K) (B := L) (e.symm x) (e.symm y)).trans (he_symm x y)⟩
  intro z
  obtain ⟨m, hm⟩ := hmax L
    (isImmediate_trans (example14_50_isImmediate_of_ringEquiv e.symm he_symm) himmKL) z
  exact ⟨e.symm m, hm⟩

private lemma not_isTrivial_comap_real_complex (v : ValuativeRel ℂ) (hnt : ¬ IsTrivial v) :
    ¬ IsTrivial (ValuativeRel.comap (algebraMap ℝ ℂ)) := by
  let := v; let vℝ : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ); let := vℝ
  have : ValuativeExtension ℝ ℂ :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
  intro htriv
  have hR_le : ∀ r : ℝ, valuation ℂ (algebraMap ℝ ℂ r) ≤ 1 := fun r ↦ by
    have hr := (mem_integer_iff_vle_one vℝ r).mp
      ((isTrivial_iff_integer_eq_top vℝ).mp htriv ▸ trivial)
    have hle : algebraMap ℝ ℂ r ≤ᵥ (1 : ℂ) := by
      rw [← map_one (algebraMap ℝ ℂ)]; exact (ValuativeExtension.vle_iff_vle r 1).mpr hr
    simpa using (valuation ℂ).vle_iff_le.mp hle
  apply hnt; refine (isTrivial_iff_integer_eq_top v).mpr (eq_top_iff.mpr fun z _ ↦ ?_)
  by_contra hz
  have hgt : 1 < valuation ℂ z := lt_of_not_ge fun h ↦ hz (mem_integer_iff_valuation_le_one.mpr h)
  have hpos : (0 : ValueGroupWithZero ℂ) < valuation ℂ z := lt_of_le_of_lt zero_le hgt
  have hsq_gt : valuation ℂ z < valuation ℂ (z ^ 2) := by
    rw [map_pow, sq]; simpa using mul_lt_mul_of_pos_right hgt hpos
  have hquad : z ^ 2 = algebraMap ℝ ℂ (2 * z.re) * z +
      (-(algebraMap ℝ ℂ (z.re * z.re + z.im * z.im))) := by
    rw [sq]
    change z * z = ((2 * z.re : ℝ) : ℂ) * z + (-((z.re * z.re + z.im * z.im : ℝ) : ℂ))
    apply Complex.ext <;> simp <;> ring
  have hmul_le : valuation ℂ (algebraMap ℝ ℂ (2 * z.re) * z) ≤ valuation ℂ z := by
    rw [map_mul]
    exact (eq_or_lt_of_le (hR_le (2 * z.re))).elim (fun h1 ↦ by rw [h1, one_mul])
      (fun hlt ↦ by simpa using (mul_lt_mul_of_pos_right hlt hpos).le)
  have hsq_le : valuation ℂ (z ^ 2) ≤ valuation ℂ z := by
    rw [hquad]; refine le_trans ((valuation ℂ).map_add _ _) (max_le hmul_le ?_)
    rw [Valuation.map_neg]; exact le_trans (hR_le _) hgt.le
  exact not_lt_of_ge hsq_le hsq_gt

private lemma isImmediate_real_complex_of_not_isHenselian (v : ValuativeRel ℂ)
    (hnh : ¬ @IsHenselian ℝ _ (ValuativeRel.comap (algebraMap ℝ ℂ))) :
    letI : ValuativeRel ℂ := v
    letI : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ)
    haveI : ValuativeExtension ℝ ℂ :=
      ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
    IsImmediate ℝ ℂ := by
  classical
  let := v; let vℝ : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ); let := vℝ
  have hExt : ValuativeExtension ℝ ℂ :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
  have hnsub : ¬ Subsingleton (extensions ℝ ℂ) := fun hsub ↦ by
    have : Subsingleton ((valuation ℝ).valuationSubring.lyingOver ℂ) :=
      (extensionsEquivLyingOver ℝ ℂ).subsingleton_congr.mp hsub
    have : Subsingleton ((valuation ℝ).valuationSubring.lyingOver (AlgebraicClosure ℝ)) :=
      ValuationSubring.subsingleton_lyingOver_of_algHom
        (IsAlgClosed.lift : AlgebraicClosure ℝ →ₐ[ℝ] ℂ)
    exact hnh ((isHenselian_iff_subsingleton_extensions_algebraicClosure ℝ).mpr
      ((extensionsEquivLyingOver ℝ (AlgebraicClosure ℝ)).subsingleton_congr.mpr inferInstance))
  let w₁ : extensions ℝ ℂ := ⟨v, hExt⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : extensions ℝ ℂ, w₂ ≠ w₁ := by
    by_contra hall; push Not at hall; exact hnsub ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  let : Fintype (extensions ℝ ℂ) := Fintype.ofFinite (extensions ℝ ℂ)
  have hsum := sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank ℝ ℂ
  rw [Complex.finrank_real_complex] at hsum
  have hpair : extensionRamificationIdx w₁ * extensionInertiaDeg w₁ +
      extensionRamificationIdx w₂ * extensionInertiaDeg w₂ ≤ 2 :=
    (Finset.sum_pair hw₂.symm).symm.trans_le
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum)
  have h2 := one_le_extensionRamificationIdx_mul_extensionInertiaDeg w₂
  have h1 := one_le_extensionRamificationIdx_mul_extensionInertiaDeg w₁
  exact isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
    (mul_eq_one.mp (by omega : extensionRamificationIdx w₁ * extensionInertiaDeg w₁ = 1))

private lemma countable_algebraicClosure (K : Type) [Field K] [Countable K] :
    Countable (AlgebraicClosure K) :=
  Cardinal.mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max K
    (AlgebraicClosure K)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

private lemma charP_of_prime_cast_eq_zero {R : Type*} [Ring R] [Nontrivial R]
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) : CharP R p := by
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
  by_contra hndvd
  have hbez : (1 : ℤ) = p * Nat.gcdA p n + n * Nat.gcdB p n := by
    have h := Nat.gcd_eq_gcd_ab p n
    rw [(hp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one] at h; simpa using h
  have h := congrArg (Int.cast (R := R)) hbez
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hp0, hn,
    zero_mul, add_zero] at h
  exact one_ne_zero h

/-! ### 1. General transfer from a countable algebraically closed char-0 valued field to `ℂ` -/

/-- Given a countable algebraically closed valued field `(F, vF)` of characteristic `0`
with a non-trivial valuation, transferring a maximal immediate extension of `F` to `ℂ`
yields a non-trivial maximal valuation `v` on `ℂ` whose residue field is isomorphic to
`𝓀[F]`, whose restriction `vℝ` to `ℝ` is non-trivial and not henselian (with trivial
henselian part), and for which `(ℂ|ℝ, v)` is an immediate extension.
(Kuhlmann, §14.14, Examples 14.50) -/
theorem exists_example14_50_complex_of_countable
    (F : Type) [Field F] [CharZero F] [IsAlgClosed F] [Countable F]
    [ValuativeRel F] (hnt : ¬ IsTrivial (inferInstance : ValuativeRel F)) :
    ∃ v : ValuativeRel ℂ,
      letI : ValuativeRel ℂ := v
      letI : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ)
      haveI : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      ¬ IsTrivial v ∧ IsMaximalField ℂ ∧ Nonempty (𝓀[ℂ] ≃+* 𝓀[F]) ∧
      ¬ IsTrivial (inferInstance : ValuativeRel ℝ) ∧
      ¬ IsHenselian ℝ ∧ IsTrivial (henselianPart (inferInstance : ValuativeRel ℝ)) ∧
      IsImmediate ℝ ℂ := by
  obtain ⟨M, _, _, _, _, himmFM, hmaxM⟩ := exists_maximal_immediate_extension (K := F)
  have : IsAlgClosed M := isAlgClosed_of_isMaximalField_of_isImmediate himmFM hmaxM
  have : CharZero M :=
    ⟨fun m n h ↦ Nat.cast_injective ((algebraMap F M).injective (by simpa using h))⟩
  have hcardM : #M = 𝔠 := mk_eq_continuum_of_countable_of_isMaximalField hnt himmFM hmaxM
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := M)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (Cardinal.mk_complex.trans hcardM.symm))
  let v : ValuativeRel ℂ := ValuativeRel.comap e.toRingHom; let := v
  let vℝ : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ); let := vℝ
  have hntM := not_isTrivial_of_valuativeExtension (K := F) (L := M) hnt
  have hntℂ : ¬ IsTrivial v := fun hℂ ↦ hntM <|
    (isTrivial_iff_integer_eq_top _).mpr (eq_top_iff.mpr fun a _ ↦ by
      have ha' := (ValuativeRel.comap_vle_iff e.toRingHom).mp
        ((mem_integer_iff_vle_one v (e.symm a)).mp
          ((isTrivial_iff_integer_eq_top v).mp hℂ ▸ trivial))
      change e (e.symm a) ≤ᵥ e 1 at ha'; rw [e.apply_symm_apply, map_one] at ha'
      exact (mem_integer_iff_vle_one _ a).mpr ha')
  have hres : Nonempty (𝓀[ℂ] ≃+* 𝓀[F]) := by
    let : Algebra ℂ M := e.toRingHom.toAlgebra
    have he : ∀ x y : ℂ, e x ≤ᵥ e y ↔ x ≤ᵥ y :=
      fun _ _ ↦ (ValuativeRel.comap_vle_iff e.toRingHom).symm
    have : ValuativeExtension ℂ M := ⟨he⟩
    exact ⟨(RingEquiv.ofBijective _ ⟨(algebraMap 𝓀[ℂ] 𝓀[M]).injective,
      (example14_50_isImmediate_of_ringEquiv e he).2⟩).trans (RingEquiv.ofBijective _
        ⟨(algebraMap 𝓀[F] 𝓀[M]).injective, himmFM.2⟩).symm⟩
  have hntℝ := not_isTrivial_comap_real_complex v hntℂ
  have hnhℝ := not_isHenselian_real_of_not_isTrivial vℝ hntℝ
  exact ⟨v, hntℂ, isMaximalField_comap_ringEquiv e hmaxM, hres, hntℝ, hnhℝ,
    isTrivial_henselianPart_real vℝ, isImmediate_real_complex_of_not_isHenselian v hnhℝ⟩

/-! ### 2. Residue characteristic 0 example -/

/-- **Kuhlmann, §14.14, Examples 14.50** (residue characteristic 0): there exists a
non-trivial maximal valuation `v` on `ℂ` of residue characteristic `0` such that, with
the restricted valuation `vℝ` on `ℝ`, `(ℂ|ℝ, v)` is a finite immediate extension,
`(ℝ, vℝ)` is not henselian, and its henselian part is trivial. -/
theorem example14_50_complex_charZero :
    ∃ v : ValuativeRel ℂ,
      letI : ValuativeRel ℂ := v
      letI : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ)
      haveI : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      ¬ IsTrivial v ∧ IsMaximalField ℂ ∧ CharZero 𝓀[ℂ] ∧
      ¬ IsTrivial (inferInstance : ValuativeRel ℝ) ∧
      ¬ IsHenselian ℝ ∧ IsTrivial (henselianPart (inferInstance : ValuativeRel ℝ)) ∧
      IsImmediate ℝ ℂ := by
  let := ratFuncValuativeRel ℚ; have := ratFuncValuation_compatible ℚ
  have : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp
    ((Polynomial.cardinalMk_le_max (R := ℚ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : Countable (RatFunc ℚ) :=
    (show Function.Injective (fun x : RatFunc ℚ ↦ (x.num, x.denom)) from fun x y hxy ↦ by
      rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y,
        (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]).countable
  let F := AlgebraicClosure (RatFunc ℚ); let w := defaultExtension (RatFunc ℚ)
  let := w.1
  have : ValuativeExtension (RatFunc ℚ) F := mem_extensions.mp w.2
  have : Countable F := countable_algebraicClosure (RatFunc ℚ)
  have : CharZero F :=
    ⟨fun m n h ↦ Nat.cast_injective ((algebraMap (RatFunc ℚ) F).injective (by simpa using h))⟩
  have hntF := not_isTrivial_of_valuativeExtension (K := RatFunc ℚ) (L := F)
    (not_isTrivial_of_val_lt_one RatFunc.X_ne_zero
      (val_lt_one_of_compatible_exp_neg_one (valued_ratFunc_X ℚ)))
  have hnat_ne : ∀ k : ℕ, k ≠ 0 → (k : 𝓀[RatFunc ℚ]) ≠ 0 := fun k hk h0 ↦ by
    have hlt : valuation (RatFunc ℚ) ((k : 𝒪[RatFunc ℚ]) : RatFunc ℚ) < 1 :=
      (mem_maximalIdeal_iff_valuation_lt_one _).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by simpa using h0))
    have hcoe : ((k : 𝒪[RatFunc ℚ]) : RatFunc ℚ) = RatFunc.C (k : ℚ) := by simp
    exact lt_irrefl _ (((valuation_ratFunc_eq_one_iff ℚ _).mpr
      (valued_ratFunc_C ℚ (Nat.cast_ne_zero.mpr hk))) ▸ (hcoe ▸ hlt))
  have hcharK : CharZero 𝓀[RatFunc ℚ] := ⟨fun m n h ↦ by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact absurd (by rw [Nat.cast_sub hlt.le, h, sub_self])
        (hnat_ne _ (Nat.sub_pos_of_lt hlt).ne')
    · exact heq
    · exact absurd (by rw [Nat.cast_sub hgt.le, h, sub_self])
        (hnat_ne _ (Nat.sub_pos_of_lt hgt).ne')⟩
  have hcharF : CharZero 𝓀[F] := ⟨fun m n h ↦
    hcharK.cast_injective ((algebraMap 𝓀[RatFunc ℚ] 𝓀[F]).injective (by simpa using h))⟩
  obtain ⟨v, hntℂ, hmaxℂ, ⟨eRes⟩, hntℝ, hnhℝ, htrivHP, himmℝℂ⟩ :=
    exists_example14_50_complex_of_countable F hntF
  exact ⟨v, hntℂ, hmaxℂ,
    ⟨fun m n h ↦ hcharF.cast_injective (by simpa only [map_natCast] using congrArg eRes h)⟩,
    hntℝ, hnhℝ, htrivHP, himmℝℂ⟩

/-! ### 3. Mixed characteristic example (for every prime `p`) -/

/-- **Kuhlmann, §14.14, Examples 14.50** (mixed characteristic): for every prime `p`,
there exists a non-trivial maximal valuation `v` on `ℂ` of residue characteristic `p`
(mixed characteristic, as `CharZero ℂ`) such that, with the restricted valuation `vℝ` on
`ℝ`, `(ℂ|ℝ, v)` is a finite immediate extension, `(ℝ, vℝ)` is not henselian, and its
henselian part is trivial. -/
theorem example14_50_complex_mixedChar (p : ℕ) [Fact p.Prime] :
    ∃ v : ValuativeRel ℂ,
      letI : ValuativeRel ℂ := v
      letI : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ)
      haveI : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      ¬ IsTrivial v ∧ IsMaximalField ℂ ∧ CharP 𝓀[ℂ] p ∧
      ¬ IsTrivial (inferInstance : ValuativeRel ℝ) ∧
      ¬ IsHenselian ℝ ∧ IsTrivial (henselianPart (inferInstance : ValuativeRel ℝ)) ∧
      IsImmediate ℝ ℂ := by
  let vℚ : ValuativeRel ℚ := ValuativeRel.ofValuation (Rat.padicValuation p); let := vℚ
  have : Valuation.Compatible (Rat.padicValuation p) := Valuation.Compatible.ofValuation _
  let F := AlgebraicClosure ℚ; let w := defaultExtension ℚ; let := w.1
  have : ValuativeExtension ℚ F := mem_extensions.mp w.2
  have : Countable F := countable_algebraicClosure ℚ
  have : CharZero F :=
    ⟨fun m n h ↦ Nat.cast_injective ((algebraMap ℚ F).injective (by simpa using h))⟩
  have hp_lt : valuation ℚ (p : ℚ) < 1 := by
    have hle : (p : ℚ) ≤ᵥ (1 : ℚ) := by
      rw [Valuation.vle_iff_le (v := Rat.padicValuation p), Rat.padicValuation_self, map_one,
        ← WithZero.exp_zero, WithZero.exp_le_exp]
      decide
    have hnle : ¬ ((1 : ℚ) ≤ᵥ (p : ℚ)) := fun h ↦ by
      rw [Valuation.vle_iff_le (v := Rat.padicValuation p), Rat.padicValuation_self, map_one,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at h
      exact (by decide : ¬ ((0 : ℤ) ≤ -1)) h
    exact lt_of_le_of_ne (by simpa using (valuation ℚ).vle_iff_le.mp hle)
      fun h1 ↦ hnle ((valuation ℚ).vle_iff_le.mpr (by simp [h1]))
  have hntF := not_isTrivial_of_valuativeExtension (K := ℚ) (L := F)
    (not_isTrivial_of_val_lt_one (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp_lt)
  have hp_res : (p : 𝓀[ℚ]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[ℚ]) p]
    refine (IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_iff_valuation_lt_one _).mpr ?_)
    rwa [show ((p : 𝒪[ℚ]) : ℚ) = (p : ℚ) by
      change algebraMap 𝒪[ℚ] ℚ (p : 𝒪[ℚ]) = _; rw [map_natCast]]
  have hp_F : (p : 𝓀[F]) = 0 := by rw [← map_natCast (algebraMap 𝓀[ℚ] 𝓀[F]) p, hp_res, map_zero]
  obtain ⟨v, hntℂ, hmaxℂ, ⟨eRes⟩, hntℝ, hnhℝ, htrivHP, himmℝℂ⟩ :=
    exists_example14_50_complex_of_countable F hntF
  exact ⟨v, hntℂ, hmaxℂ,
    charP_of_prime_cast_eq_zero Fact.out (eRes.injective (by rw [map_natCast, map_zero, hp_F])),
    hntℝ, hnhℝ, htrivHP, himmℝℂ⟩

end ValuativeRel
