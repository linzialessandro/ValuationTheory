/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ResidueCharZero
public import ValuationTheory.Henselian.IsHenselization
public import ValuationTheory.Ramification.Absolute

/-!
# Algebraically closed fields and Galois groups in residue char 0 (Kuhlmann, Cor. 11.24, Lem. 11.25)

This file proves two consequences of **Kuhlmann, Theorem 11.23** (every valued field of residue
characteristic zero is defectless):

* **Kuhlmann, Corollary 11.24**: a valued field `(K, v)` of residue characteristic zero with
  divisible value group and algebraically closed residue field is algebraically closed if it is
  henselian, and every henselization of `(K, v)` is algebraically closed.
* **Kuhlmann, Lemma 11.25**: for a henselian valued field `(K, v)` of residue characteristic zero
  and any normal algebraic extension `(L / K, v)` with `vL = vK`, the residue automorphism map
  induces an isomorphism `(L ≃ₐ[K] L) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`. In particular, if `vK` is
  divisible, `(AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ≃*
  (𝓀[AlgebraicClosure K] ≃ₐ[𝓀[K]] 𝓀[AlgebraicClosure K])`.

## Main results

* `ValuativeExtension.mapValueGroupWithZero_surjective_of_divisible_of_finite`,
  `ValuativeExtension.mapValueGroupWithZero_surjective_of_divisible_of_algebraic` :
  **Kuhlmann, Corollary 6.15** (divisible case): an algebraic extension of a valued field with
  divisible value group has the same value group (`vL = vK`).
* `ValuativeRel.isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian` :
  **Kuhlmann, Corollary 11.24** (henselian case).
* `ValuativeRel.isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible`,
  `ValuativeRel.isAlgClosed_henselization_of_charZero_residueField_of_divisible` :
  **Kuhlmann, Corollary 11.24** (henselization case).
* `ValuativeExtension.galEquivResidueGal_of_charZero_of_isHenselian` :
  **Kuhlmann, Lemma 11.25**: `(L ≃ₐ[K] L) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])` for any normal algebraic
  extension `L / K` with `vL = vK`.
* `ValuativeExtension.absoluteGalEquivResidueGal_of_charZero_of_divisible_of_isHenselian` :
  **Kuhlmann, Lemma 11.25** (second assertion, divisible value group).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.4 (“More about defectless
  fields”), Corollary 11.24 and Lemma 11.25.
-/

@[expose] public section

open scoped Polynomial ValuativeRel

open ValuativeRel Valuation.HasExtension

universe u v

namespace ValuativeExtension

section DivisibleValueGroup

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Corollary 6.15** (finite divisible case): if the value group
`(ValueGroupWithZero K)ˣ` is divisible and `L / K` is finite, then `mapValueGroupWithZero K L` is
surjective (i.e. `vL = vK`). -/
theorem mapValueGroupWithZero_surjective_of_divisible_of_finite [FiniteDimensional K L]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ) :
    Function.Surjective (mapValueGroupWithZero K L) := by
  let H : Subgroup (ValueGroupWithZero L)ˣ :=
    (Units.map (mapValueGroupWithZero K L).toMonoidHom).range
  have he_ne : ramificationIdx K L ≠ 0 := ramificationIdx_ne_zero (K := K) (L := L)
  have he_pos : 0 < ramificationIdx K L := Nat.pos_of_ne_zero he_ne
  have hfinQ : Finite ((ValueGroupWithZero L)ˣ ⧸ H) := Nat.finite_of_card_ne_zero he_ne
  let : Fintype ((ValueGroupWithZero L)ˣ ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card ((ValueGroupWithZero L)ˣ ⧸ H) = ramificationIdx K L := by
    rw [← Nat.card_eq_fintype_card]; rfl
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero]⟩
  · let u : (ValueGroupWithZero L)ˣ := Units.mk0 y hy
    have hu_pow : u ^ ramificationIdx K L ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]
      exact pow_card_eq_one
    obtain ⟨α, hα⟩ := hu_pow
    obtain ⟨β, hβ⟩ := hdiv α (ramificationIdx K L) he_pos
    have heq_pow :
        (Units.map (mapValueGroupWithZero K L).toMonoidHom β) ^ ramificationIdx K L =
          u ^ ramificationIdx K L := by
      rw [← map_pow, hβ, hα]
    have heq_u : Units.map (mapValueGroupWithZero K L).toMonoidHom β = u := by
      apply Units.ext
      have hval : (mapValueGroupWithZero K L (β : _)) ^ ramificationIdx K L =
          (u : _) ^ ramificationIdx K L := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val heq_pow
      exact (StrictMono.injective fun _ _ hab ↦ pow_lt_pow_left₀ hab zero_le he_ne) hval
    exact ⟨β, by simpa [u] using congrArg Units.val heq_u⟩

/-- **Kuhlmann, Corollary 6.15** (algebraic divisible case): if `(ValueGroupWithZero K)ˣ` is
divisible and `L / K` is algebraic, then `mapValueGroupWithZero K L` is surjective (`vL = vK`). -/
theorem mapValueGroupWithZero_surjective_of_divisible_of_algebraic [Algebra.IsAlgebraic K L]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ) :
    Function.Surjective (mapValueGroupWithZero K L) := by
  intro y
  obtain ⟨x, rfl⟩ := valuation_surjective (K := L) y
  let E : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)
  have hfinE : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let := ValuativeRel.comap (algebraMap E L)
  have hKE : ValuativeExtension K E := valuativeExtension_of_intermediateField E
  have hEL : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have hsurjE := mapValueGroupWithZero_surjective_of_divisible_of_finite (K := K) (L := E) hdiv
  let xE : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  obtain ⟨γ, hγ⟩ := hsurjE (valuation E xE)
  refine ⟨γ, ?_⟩
  have hcomp : mapValueGroupWithZero K L γ =
      mapValueGroupWithZero E L (mapValueGroupWithZero K E γ) :=
    (congrArg (fun f ↦ f γ) (mapValueGroupWithZero_comp (K := K) (F := E) (L := L))).symm
  rw [hcomp, hγ]
  simp [xE]

end DivisibleValueGroup

end ValuativeExtension

namespace ValuativeRel

section Corollary1124

/-- **Kuhlmann, Corollary 11.24** (henselian case): a henselian valued field `(K, v)` of residue
characteristic zero with divisible value group and algebraically closed residue field is
algebraically closed. -/
theorem isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian
    (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K] [CharZero 𝓀[K]] [IsAlgClosed 𝓀[K]]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ) :
    IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p hp_monic hp_irred ↦ ?_
  have : Fact (Irreducible p) := ⟨hp_irred⟩
  let L := AdjoinRoot p
  let hpb := AdjoinRoot.powerBasis hp_monic.ne_zero
  have hfinL : FiniteDimensional K L := hpb.finite
  obtain ⟨w⟩ := instNonemptyExtensions K L
  let := w.1
  have hKL : ValuativeExtension K L := w.2
  have he1 : ValuativeExtension.ramificationIdx K L = 1 :=
    ValuativeExtension.ramificationIdx_eq_one_iff.mpr
      (ValuativeExtension.mapValueGroupWithZero_surjective_of_divisible_of_finite
        (K := K) (L := L) hdiv)
  have hf1 : ValuativeExtension.inertiaDeg K L = 1 := by
    have hfin_res : FiniteDimensional 𝓀[K] 𝓀[L] :=
      Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := L))
    have halg_res : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := Algebra.IsAlgebraic.of_finite 𝓀[K] 𝓀[L]
    have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) := fun y ↦ by
      have hint : IsIntegral 𝓀[K] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
      have hirr : Irreducible (minpoly 𝓀[K] y) := minpoly.irreducible hint
      have hdeg0 : (minpoly 𝓀[K] y).degree ≠ 0 := by
        have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr hirr.degree_pos
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
        exact Nat.cast_ne_zero.mpr hpos.ne'
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly 𝓀[K] y) hdeg0
      have hdvd : Polynomial.X - Polynomial.C r ∣ minpoly 𝓀[K] y :=
        Polynomial.dvd_iff_isRoot.mpr hr
      have hassoc : Associated (Polynomial.X - Polynomial.C r) (minpoly 𝓀[K] y) :=
        (Polynomial.irreducible_X_sub_C r).associated_of_dvd hirr hdvd
      have hlin : minpoly 𝓀[K] y = Polynomial.X - Polynomial.C r :=
        (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r)
          (minpoly.monic hint) hassoc).symm
      have hy0 : Polynomial.aeval y (minpoly 𝓀[K] y) = 0 := minpoly.aeval 𝓀[K] y
      rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hy0
      exact ⟨r, hy0.symm⟩
    exact ValuativeExtension.inertiaDeg_eq_one_iff.mpr hsurj
  have hdeg1 : Module.finrank K L = 1 := by
    rw [← ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian
      (K := K) (L := L), he1, hf1, mul_one]
  have hpdeg : p.natDegree = 1 := by
    have hdim : hpb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp_monic.ne_zero
    rw [← hdim, ← hpb.finrank]
    exact hdeg1
  refine ⟨-p.coeff 0, ?_⟩
  have hpeq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
      have hlc : p.coeff p.natDegree = 1 := hp_monic.leadingCoeff
      rw [hpdeg] at hlc
      simpa using hlc
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
      have hgt : p.natDegree < n + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp
  rw [hpeq]
  simp

/-- **Kuhlmann, Corollary 11.24** (general henselization case): if `(K, v)` has residue
characteristic zero, divisible value group, and algebraically closed residue field, then every
henselization `H` of `(K, v)` is algebraically closed. -/
theorem isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible
    (K : Type u) (H : Type v) [Field K] [Field H] [Algebra K H]
    [ValuativeRel K] [ValuativeRel H] [IsHenselization K H] [CharZero 𝓀[K]] [IsAlgClosed 𝓀[K]]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ) :
    IsAlgClosed H := by
  have himm : ValuativeExtension.IsImmediate K H := IsHenselization.isImmediate
  have hres_bij : Function.Bijective (algebraMap 𝓀[K] 𝓀[H]) :=
    ⟨(algebraMap 𝓀[K] 𝓀[H]).injective, himm.2⟩
  let eRes : 𝓀[K] ≃+* 𝓀[H] := RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[H]) hres_bij
  have hcharH : CharZero 𝓀[H] :=
    charZero_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[H]).injective
  have halgH : IsAlgClosed 𝓀[H] := by
    refine IsAlgClosed.of_exists_root 𝓀[H] fun f hf_mon hf_irr ↦ ?_
    let fK := f.map eRes.symm.toRingHom
    have hfK_mon : fK.Monic := hf_mon.map eRes.symm.toRingHom
    have hfK_deg : fK.degree ≠ 0 := by
      have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr hf_irr.degree_pos
      rw [Polynomial.degree_eq_natDegree hfK_mon.ne_zero, hf_mon.natDegree_map eRes.symm.toRingHom]
      exact Nat.cast_ne_zero.mpr hpos.ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root fK hfK_deg
    refine ⟨eRes r, ?_⟩
    have hmap : fK.map eRes.toRingHom = f := by
      simp [fK, Polynomial.map_map]
    rw [← hmap]
    change Polynomial.eval (eRes.toRingHom r) (fK.map eRes.toRingHom) = 0
    rw [Polynomial.eval_map_apply, Polynomial.IsRoot.def.mp hr, map_zero]
  have hdivH : ∀ γ : (ValueGroupWithZero H)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero H)ˣ, δ ^ n = γ := fun γ n hn ↦ by
    obtain ⟨a, ha⟩ := himm.1 (γ : ValueGroupWithZero H)
    have ha0 : a ≠ 0 := fun h0 ↦ γ.ne_zero (by rw [← ha, h0, map_zero])
    let α : (ValueGroupWithZero K)ˣ := Units.mk0 a ha0
    obtain ⟨β, hβ⟩ := hdiv α n hn
    refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero K H).toMonoidHom β, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, ← map_pow]
    have hβval : (β : ValueGroupWithZero K) ^ n = a := by
      simpa [α, Units.val_pow_eq_pow_val] using congrArg Units.val hβ
    rw [hβval]
    exact ha
  exact isAlgClosed_of_charZero_residueField_of_divisible_of_isHenselian H hdivH

/-- **Kuhlmann, Corollary 11.24** (bundled `henselization w` case): if `(K, v)` has residue
characteristic zero, divisible value group, and algebraically closed residue field, then
`henselization w` is algebraically closed for every `w : extensions K (AlgebraicClosure K)`. -/
theorem isAlgClosed_henselization_of_charZero_residueField_of_divisible
    {K : Type u} [Field K] [ValuativeRel K] [CharZero 𝓀[K]] [IsAlgClosed 𝓀[K]]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ)
    (w : extensions K (AlgebraicClosure K)) :
    IsAlgClosed (henselization w) := by
  let := henselizationValuativeRel w
  have := henselization_valuativeExtension w
  have := henselization_isHenselization w
  exact isAlgClosed_of_isHenselization_of_charZero_residueField_of_divisible K (henselization w)
    hdiv

end Corollary1124

end ValuativeRel

namespace ValuativeExtension

section Lemma1125

/-- Finite normal core of **Kuhlmann, Lemma 11.25**: if `K` is henselian of residue characteristic
zero and `E / K` is a finite normal valuative extension with `vE = vK`, then `inertiaField K = ⊤`.
-/
private theorem inertiaField_eq_top_of_finite_normal_of_charZero_of_isHenselian
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [Normal K E] [ValuativeRel K] [ValuativeRel E] [ValuativeExtension K E]
    [ValuativeRel.IsHenselian K] [CharZero 𝓀[K]]
    (hsurj : Function.Surjective (mapValueGroupWithZero K E)) :
    ValuativeRel.inertiaField K (L := E) = ⊤ := by
  have heE : ramificationIdx K E = 1 := ramificationIdx_eq_one_iff.mpr hsurj
  have hdegE : Module.finrank K E = inertiaDeg K E := by
    have h := ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian (K := K) (L := E)
    rw [heE, one_mul] at h
    exact h.symm
  let Z := ValuativeRel.decompositionField K (L := E)
  let T := ValuativeRel.inertiaField K (L := E)
  let TZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := E))
  let := ValuativeRel.comap (algebraMap Z E)
  let := ValuativeRel.comap (algebraMap T E)
  let := ValuativeRel.comap (algebraMap TZ E)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hTE : ValuativeExtension T E := ValuativeExtension.of_comap T E
  have hZTZ : ValuativeExtension Z TZ := valuativeExtension_extendScalars _
  have hKTZ : ValuativeExtension K TZ := ValuativeExtension.comp (K := K) (F := Z) (L := TZ)
  have hZbot : Z = ⊥ := ValuativeRel.decompositionField_eq_bot_of_isHenselian
  have hgalZT : IsGalois Z TZ :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField
      (ValuativeRel.valuation E).valuationSubring
  let eTTZ : T ≃ₐ[K] TZ :=
    { toFun := fun y ↦ ⟨y.1, y.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfinZT : FiniteDimensional Z TZ := by
    have : FiniteDimensional K TZ := eTTZ.toLinearEquiv.finiteDimensional
    exact FiniteDimensional.right K Z TZ
  have hdegZT : Module.finrank Z TZ = inertiaDeg Z TZ :=
    finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField (K := K) (L := E)
      le_rfl ValuativeRel.decompositionField_le_inertiaField le_rfl
  have hZdeg : Module.finrank K Z = 1 := by
    rw [show Z = ⊥ from hZbot]
    exact IntermediateField.finrank_bot
  have hZimm : IsImmediate K Z := ValuativeRel.isImmediate_decompositionField (K := K) (L := E)
  have hfZ : inertiaDeg K Z = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hZimm).2
  have hcomapT : ValuativeRel.comap eTTZ.toRingHom = ValuativeRel.comap (algebraMap T E) := by
    ext a b
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  have hdegT : Module.finrank K T = inertiaDeg K T := by
    rw [eTTZ.toLinearEquiv.finrank_eq, inertiaDeg_eq_of_algEquiv eTTZ hcomapT,
      ← Module.finrank_mul_finrank K Z TZ, hZdeg, one_mul, hdegZT,
      ← inertiaDeg_mul_inertiaDeg (K := K) (F := Z) (L := TZ), hfZ, one_mul]
  have hfTE : inertiaDeg T E = 1 := by
    have hpi : IsPurelyInseparable 𝓀[T] 𝓀[E] :=
      isPurelyInseparable_residueField_inertiaField (K := K) (L := E)
    have hExp : ExpChar 𝓀[T] 1 := expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective 1
    refine inertiaDeg_eq_one_iff.mpr fun ζ ↦ ?_
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem 𝓀[T] 1 ζ
    exact ⟨c, by simpa using hc⟩
  have hmul : Module.finrank K T * Module.finrank T E = Module.finrank K E :=
    Module.finrank_mul_finrank K T E
  have hfinT_eq : Module.finrank K T = Module.finrank K E := by
    rw [hdegT, hdegE, ← inertiaDeg_mul_inertiaDeg (K := K) (F := T) (L := E), hfTE, mul_one]
  have hTE1 : Module.finrank T E = 1 :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos (by rw [hmul, hfinT_eq, mul_one])
  rw [eq_top_iff]
  intro y _
  have hsub : Submodule.span T ({(1 : E)} : Set E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hTE1, finrank_span_singleton one_ne_zero]
  have hy_mem : y ∈ Submodule.span T ({(1 : E)} : Set E) := hsub ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
  have hy_eq : (c : E) = y := by simpa [Algebra.smul_def] using hc
  exact hy_eq ▸ c.2

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Helper for **Kuhlmann, Lemma 11.25**: if `K` is henselian of residue characteristic zero and
`L / K` is a normal algebraic valuative extension with `vL = vK`, then the inertia group of `L / K`
is trivial. -/
theorem inertiaGroup_eq_bot_of_charZero_of_isHenselian_of_surjective
    [ValuativeRel.IsHenselian K] [CharZero 𝓀[K]]
    (hsurj : Function.Surjective (mapValueGroupWithZero K L)) :
    (ValuativeRel.valuation L).valuationSubring.inertiaGroup K = ⊥ := by
  let B := (ValuativeRel.valuation L).valuationSubring
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  ext x
  let E₀ : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)
  have hfinE₀ : FiniteDimensional K E₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E : IntermediateField K L := IntermediateField.normalClosure K E₀ L
  have hxE : x ∈ E := IntermediateField.le_normalClosure E₀
    (IntermediateField.mem_adjoin_simple_self K x)
  have hfinE : FiniteDimensional K E := normalClosure.is_finiteDimensional K E₀ L
  have hnormE : Normal K E := normalClosure.normal K E₀ L
  let := ValuativeRel.comap (algebraMap E L)
  have hKE : ValuativeExtension K E := valuativeExtension_of_intermediateField E
  have hEL : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have hsurjE : Function.Surjective (mapValueGroupWithZero K E) := fun γ ↦ by
    obtain ⟨c, hc⟩ := hsurj (mapValueGroupWithZero E L γ)
    refine ⟨c, (mapValueGroupWithZero_strictMono (A := E) (B := L)).injective ?_⟩
    have hcomp : mapValueGroupWithZero E L (mapValueGroupWithZero K E c) =
        mapValueGroupWithZero K L c :=
      congrArg (fun f ↦ f c) (mapValueGroupWithZero_comp (K := K) (F := E) (L := L))
    rw [hcomp, hc]
  have hTtop : ValuativeRel.inertiaField K (L := E) = ⊤ :=
    inertiaField_eq_top_of_finite_normal_of_charZero_of_isHenselian (K := K) (E := E) hsurjE
  let σE : E ≃ₐ[K] E := AlgEquiv.restrictNormalHom E σ
  have hσE_mem : σE ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup K := by
    rw [ValuativeRel.valuationSubring_comap (algebraMap E L),
      ← ValuationSubring.map_restrictNormalHom_inertiaGroup B E]
    exact ⟨σ, hσ, rfl⟩
  have hfix : σE ⟨x, hxE⟩ = ⟨x, hxE⟩ := by
    have hxT : (⟨x, hxE⟩ : E) ∈ ValuativeRel.inertiaField K (L := E) := hTtop ▸ trivial
    exact (ValuationSubring.mem_inertiaField_iff.mp hxT).1 σE hσE_mem
  have hcomm := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
  change (σE ⟨x, hxE⟩ : L) = σ x at hcomm
  rw [← hcomm, hfix]
  rfl

/-- **Kuhlmann, Lemma 11.25**: for a henselian valued field `(K, v)` of residue characteristic zero
and any normal algebraic valuative extension `(L / K, v)` with `vL = vK`
(`Function.Surjective (mapValueGroupWithZero K L)`), the residue automorphism map induces an
isomorphism `(L ≃ₐ[K] L) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`. -/
noncomputable def galEquivResidueGal_of_charZero_of_isHenselian
    [ValuativeRel.IsHenselian K] [CharZero 𝓀[K]]
    (hsurj : Function.Surjective (mapValueGroupWithZero K L)) :
    (L ≃ₐ[K] L) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  have hGd : B.decompositionSubgroup K = ⊤ :=
    (ValuativeRel.subsingleton_extensions_iff_decompositionSubgroup_eq_top (K := K) (L := L)).mp
      ValuativeRel.IsHenselian.subsingleton_extensions
  have hGi : B.inertiaGroup K = ⊥ :=
    inertiaGroup_eq_bot_of_charZero_of_isHenselian_of_surjective (K := K) (L := L) hsurj
  have hker : (residueAutHom K L).ker = ⊥ := by
    rw [ker_residueAutHom, ← ValuationSubring.subgroupOf_inertiaGroup_decompositionSubgroup B, hGi]
    ext g
    simp
  have hbij : Function.Bijective (residueAutHom K L) :=
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hker, residueAutHom_surjective⟩
  let eTop : (L ≃ₐ[K] L) ≃* B.decompositionSubgroup K :=
    (Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr hGd.symm)
  exact eTop.trans (MulEquiv.ofBijective (residueAutHom K L) hbij)

/-- **Kuhlmann, Lemma 11.25** (second assertion, absolute Galois group): for a henselian valued
field `(K, v)` of residue characteristic zero with divisible value group,
`Gal(K̃ / K) ≃* Gal(𝓀[K̃] / 𝓀[K])` (with `K̃ = AlgebraicClosure K` equipped with
`ValuativeRel.absoluteValuativeRel K`). -/
noncomputable def absoluteGalEquivResidueGal_of_charZero_of_divisible_of_isHenselian
    (K : Type u) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K] [CharZero 𝓀[K]]
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∀ n : ℕ, 0 < n →
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ) :
    letI := ValuativeRel.absoluteValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ≃*
      (𝓀[AlgebraicClosure K] ≃ₐ[𝓀[K]] 𝓀[AlgebraicClosure K]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact galEquivResidueGal_of_charZero_of_isHenselian (K := K) (L := AlgebraicClosure K)
    (mapValueGroupWithZero_surjective_of_divisible_of_algebraic
      (K := K) (L := AlgebraicClosure K) hdiv)

end Lemma1125

end ValuativeExtension
