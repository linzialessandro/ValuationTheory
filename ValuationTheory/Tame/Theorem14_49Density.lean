/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_49Helpers
public import ValuationTheory.Tame.Theorem14_47
public import ValuationTheory.Henselian.WeakApproximation
public import ValuationTheory.Conjugacy
public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Henselian.UniqueExtension

/-!
# Density of `K` in `K^h` when the henselian part is trivial

If `(K, v)` is henselian-by-finite and `henselianPart v` is trivial, then `v` admits two
independent extensions to `Henselization K`. Weak approximation and the average
`(x + σ x) / 2` show that `K` is dense in `(Henselization K, v)`. Consequently the
completion of `K` is isomorphic to the henselization, with the valuation preserved.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Theorem 14.49.
-/

@[expose] public section

noncomputable section

open UniformSpace
open scoped Topology ValuativeRel

universe u

namespace ValuativeRel

/-- Characteristic zero of the residue field implies characteristic zero of the field
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma charZero_of_charZero_residue {K : Type u} [Field K] [v : ValuativeRel K]
    (h : CharZero (letI := v; 𝓀[K])) : CharZero K := by
  let := v
  have : CharZero 𝓀[K] := h
  refine ⟨fun m n hmn ↦ Nat.cast_injective (R := 𝓀[K]) ?_⟩
  have hm : (m : 𝒪[K]) = n := Subtype.ext (by simpa using hmn)
  simpa using congrArg (IsLocalRing.residue 𝒪[K]) hm

/-- An algebraic extension of a trivial valuation is the trivial valuation
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma isTrivial_of_mem_extensions_of_isTrivial {K L : Type u} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {w : ValuativeRel K} {wL : ValuativeRel L}
    (hw : IsTrivial w) (hwL : wL ∈ @extensions K L _ _ _ w) : IsTrivial wL := by
  rw [isTrivial_iff_integer_eq_top] at hw ⊢
  let := w
  let := wL
  have : ValuativeExtension K L := hwL
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hxO : x ∈ 𝒪[L] := by
    have hintK : IsIntegral K x :=
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
    obtain ⟨p, hp, heval⟩ := hintK
    let e : K →+* (valuation K).valuationSubring :=
      { toFun := fun k ↦ ⟨k, by
          have hk : k ∈ 𝒪[K] := by
            rw [hw]
            exact Subring.mem_top k
          exact hk⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    refine ValuationSubring.mem_of_isIntegral (A := (valuation K).valuationSubring)
      (V := (valuation L).valuationSubring) ?_ ⟨p.map e, hp.map e, ?_⟩
    · intro a ha
      have haK : a ∈ 𝒪[K] := by
        rw [hw]
        exact Subring.mem_top a
      have : algebraMap K L a ≤ᵥ (1 : L) := by
        rw [← map_one (algebraMap K L)]
        exact (ValuativeExtension.vle_iff_vle (A := K) (B := L) a 1).mpr
          ((mem_integer_iff_vle_one w a).mp haK)
      exact (mem_integer_iff_vle_one wL _).mpr this
    · have hcomp : (algebraMap (valuation K).valuationSubring L).comp e =
          algebraMap K L :=
        RingHom.ext fun k ↦
          IsScalarTower.algebraMap_apply (valuation K).valuationSubring K L (e k)
      rw [Polynomial.eval₂_map, hcomp]
      exact heval
  exact hxO

/-- A field with the trivial valuation is henselian
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma isHenselian_of_isTrivial {K : Type u} [Field K] [v : ValuativeRel K]
    (hv : IsTrivial v) : IsHenselian K := by
  rw [isHenselian_iff_subsingleton_extensions_algebraicClosure]
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  have h1 := (isTrivial_iff_integer_eq_top w₁.1).mp
    (isTrivial_of_mem_extensions_of_isTrivial hv w₁.2)
  have h2 := (isTrivial_iff_integer_eq_top w₂.1).mp
    (isTrivial_of_mem_extensions_of_isTrivial hv w₂.2)
  exact isCoarsening_antisymm
    ((isCoarsening_iff_integer_le _ _).mpr (h2 ▸ le_top))
    ((isCoarsening_iff_integer_le _ _).mpr (h1 ▸ le_top))

/-- A non-henselian valued field has a nontrivial valuation
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma not_isTrivial_of_not_isHenselian {K : Type u} [Field K] [v : ValuativeRel K]
    (h : ¬ IsHenselian K) : ¬ IsTrivial v :=
  mt isHenselian_of_isTrivial h

/-- The henselization of a henselian-by-finite field is a normal extension
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma normal_henselization_of_isHenselianByFinite {K : Type u} [Field K]
    [v : ValuativeRel K] (h : IsHenselianByFinite K) :
    Normal K (Henselization K) := by
  have : FiniteDimensional K (Henselization K) :=
    finiteDimensional_henselization_of_isHenselianByFinite h
  have hfin2 : Module.finrank K (Henselization K) = 2 :=
    (henselization_eq_adjoin_sqrt_neg_one h).1
  refine { splits' := fun x ↦ ?_ }
  obtain hlt | heq := le_iff_lt_or_eq.mp (hfin2 ▸ minpoly.natDegree_le x)
  · exact Polynomial.Splits.of_natDegree_le_one <|
      Polynomial.natDegree_map_le.trans (by rwa [Nat.le_iff_lt_add_one])
  · exact Polynomial.Splits.of_natDegree_eq_two ((Polynomial.natDegree_map _).trans heq)
      ((Polynomial.eval_map_algebraMap _ _).trans (minpoly.aeval K x))

/-- If the henselian part is trivial, `v` has a second independent extension to `K^h`
(Kuhlmann, §9.14, Lemma 9.49, used in Theorem 14.49). -/
theorem exists_independent_extension_henselization_of_isTrivial_henselianPart
    {K : Type u} [Field K] [v : ValuativeRel K] (h : IsHenselianByFinite K)
    (htriv : IsTrivial (henselianPart v)) :
    ∃ v' : ValuativeRel (Henselization K),
      v' ∈ extensions K (Henselization K) ∧
        v' ≠ (Henselization.inst K) ∧
          IsIndependent (Henselization.inst K) v' := by
  have : FiniteDimensional K (Henselization K) :=
    finiteDimensional_henselization_of_isHenselianByFinite h
  have : ValuativeExtension K (Henselization K) := inferInstance
  have hvKh_ext :
      (Henselization.inst K) ∈
        @extensions K (Henselization K) _ _ _ v :=
    (@mem_extensions K (Henselization K) _ _ _ v _).mpr
      (Henselization.instValuativeExtension K)
  obtain ⟨vhKh, -, hvh_ext⟩ :=
    exists_isCoarsening_mem_extensions (isCoarsening_henselianPart v) hvKh_ext
  have hvh_triv : IsTrivial vhKh :=
    isTrivial_of_mem_extensions_of_isTrivial htriv hvh_ext
  have hcomap :
      @ValuativeRel.comap K (Henselization K) _ _
        (Henselization.inst K)
        (algebraMap K (Henselization K)) = v := by
    ext x y
    rw [@ValuativeRel.comap_vle_iff K (Henselization K) _ _
      (Henselization.inst K)]
    exact (Henselization.instValuativeExtension K).vle_iff_vle x y
  have hvh_uniq : vhKh ∈ @extensions K (Henselization K) _ _ _
      (uniqExtSup K (Henselization K)
        (@ValuativeRel.comap K (Henselization K) _ _
          (Henselization.inst K)
          (algebraMap K (Henselization K)))) := by
    rwa [hcomap]
  obtain ⟨v', hv'_ext, hfcc, -⟩ :=
    lemma9_49_independent (K := K) (L := Henselization K)
      (Henselization.inst K) vhKh hvh_uniq
  let := Henselization.inst K
  have hv'_ext' : v' ∈ extensions K (Henselization K) := by
    rwa [hcomap] at hv'_ext
  have hind :
      IsIndependent (Henselization.inst K) v' := by
    rw [isIndependent_iff_isTrivial_finestCommonCoarsening, hfcc]
    exact hvh_triv
  have hv'_ne : v' ≠ (Henselization.inst K) :=
    fun heq ↦ h.1 <|
      isHenselian_of_isTrivial <|
        isTrivial_of_isCoarsening (isCoarsening_refl v) <| by
          have htrKh :
              IsTrivial (Henselization.inst K) :=
            (heq ▸ hind) _ (isCoarsening_refl _) (isCoarsening_refl _)
          rw [isTrivial_iff_integer_eq_top] at htrKh ⊢
          refine eq_top_iff.mpr fun x _ ↦ ?_
          let := Henselization.inst K
          have hx : algebraMap K (Henselization K) x ∈ 𝒪[Henselization K] := by
            rw [htrKh]
            exact Subring.mem_top _
          exact (mem_integer_iff_vle_one v x).mpr
            (((Henselization.instValuativeExtension K).vle_iff_vle x 1).mp
              ((mem_integer_iff_vle_one
                (Henselization.inst K) _).mp hx))
  exact ⟨v', hv'_ext', hv'_ne, hind⟩

/-- A second extension of `v` to the henselization is conjugate to the henselian valuation
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma exists_conjugation_of_isHenselianByFinite {K : Type u} [Field K]
    [v : ValuativeRel K] (h : IsHenselianByFinite K)
    {v' : ValuativeRel (Henselization K)}
    (hv' : v' ∈ extensions K (Henselization K))
    (hne : v' ≠ (Henselization.inst K)) :
    ∃ σ : Henselization K ≃ₐ[K] Henselization K,
      σ ≠ 1 ∧
        @ValuativeRel.comap (Henselization K) (Henselization K) _ _
          (Henselization.inst K)
          (σ : Henselization K →+* Henselization K) = v' ∧
          ∀ x, σ (σ x) = x := by
  let := Henselization.inst K
  have : Normal K (Henselization K) :=
    normal_henselization_of_isHenselianByFinite h
  have : FiniteDimensional K (Henselization K) :=
    finiteDimensional_henselization_of_isHenselianByFinite h
  have : ValuativeExtension K (Henselization K) :=
    Henselization.instValuativeExtension K
  obtain ⟨σ, hσ⟩ := exists_comap_eq_of_mem_extensions
    ((@mem_extensions K (Henselization K) _ _ _ v _).mpr
      (Henselization.instValuativeExtension K)) hv'
  have hσ1 : σ ≠ 1 := by
    intro h1
    apply hne
    rw [← hσ, h1]
    ext x y
    exact (@ValuativeRel.comap_vle_iff (Henselization K) (Henselization K) _ _
      (Henselization.inst K)
      ((1 : Henselization K ≃ₐ[K] Henselization K) :
        Henselization K →+* Henselization K) x y).trans (by simp)
  obtain ⟨i, hi2, hadj⟩ := (henselization_eq_adjoin_sqrt_neg_one h).2
  have hmap (τ : Henselization K ≃ₐ[K] Henselization K) (p : Polynomial K) :
      τ (Polynomial.aeval i p) = Polynomial.aeval (τ i) p :=
    (Polynomial.aeval_algHom_apply
      (τ : Henselization K →ₐ[K] Henselization K) i p).symm
  have hσi : σ i = -i := by
    have hsq : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hmul : (σ i - i) * (σ i + i) = 0 := by
      rw [sub_mul, mul_add, mul_add, ← sq, ← sq, hsq, hi2]
      ring
    have hi0 : i ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hi2
      exact one_ne_zero (neg_eq_zero.mp hi2.symm)
    rcases mul_eq_zero.mp hmul with h | h
    · refine (hσ1 (AlgEquiv.ext fun x ↦ ?_)).elim
      have hx : x ∈ IntermediateField.adjoin K ({i} : Set _) := by
        rw [hadj]
        exact IntermediateField.mem_top
      obtain ⟨r, s, hx⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
      have hσi' : σ i = i := sub_eq_zero.mp h
      change σ x = x
      rw [hx, map_div₀, hmap, hmap, hσi']
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨σ, hσ1, hσ, fun x ↦ ?_⟩
  have hx : x ∈ IntermediateField.adjoin K ({i} : Set _) := by
    rw [hadj]
    exact IntermediateField.mem_top
  obtain ⟨r, s, hx⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
  have hσ2i : σ (σ i) = i := by rw [hσi, map_neg, hσi, neg_neg]
  have hσr : σ (σ (Polynomial.aeval i r)) = Polynomial.aeval i r := by
    rw [hmap σ r]
    exact (Polynomial.aeval_algHom_apply
      (σ : Henselization K →ₐ[K] Henselization K) (σ i) r).symm.trans
      (by simp [hσ2i])
  have hσs : σ (σ (Polynomial.aeval i s)) = Polynomial.aeval i s := by
    rw [hmap σ s]
    exact (Polynomial.aeval_algHom_apply
      (σ : Henselization K →ₐ[K] Henselization K) (σ i) s).symm.trans
      (by simp [hσ2i])
  rw [hx, map_div₀, map_div₀, hσr, hσs]

/-- The average `(x + σ x) / 2` of a henselian-by-finite conjugation lies in `K`
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma avg_mem_range_algebraMap {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) {σ : Henselization K ≃ₐ[K] Henselization K}
    (hσ1 : σ ≠ 1) (hσ2 : ∀ x, σ (σ x) = x) (x : Henselization K) :
    ∃ c : K, algebraMap K (Henselization K) c = (x + σ x) / 2 := by
  have : CharZero K :=
    @charZero_of_charZero_residue K _ (henselianPart v)
      (isRealClosed_and_isAlgClosed_henselianPart h).2.1
  have : CharZero (Henselization K) :=
    charZero_of_injective_algebraMap (algebraMap K (Henselization K)).injective
  have h2 : (2 : Henselization K) ≠ 0 := two_ne_zero
  let z : Henselization K := (x + σ x) / 2
  have hz : σ z = z := by
    simp [z, map_add, map_div₀, map_ofNat, hσ2, add_comm]
  by_cases hzK : z ∈ (⊥ : IntermediateField K (Henselization K))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hzK
    exact ⟨c, hc⟩
  · have hfin : Module.finrank K (Henselization K) = 2 :=
      (henselization_eq_adjoin_sqrt_neg_one h).1
    have : FiniteDimensional K (Henselization K) :=
      finiteDimensional_henselization_of_isHenselianByFinite h
    let M : IntermediateField K (Henselization K) :=
      IntermediateField.adjoin K ({z} : Set _)
    have hMne : M ≠ ⊥ := fun hbot ↦
      hzK (hbot ▸ IntermediateField.mem_adjoin_simple_self K z)
    have hM1 : Module.finrank K M ≠ 1 := fun h1 ↦
      hMne (IntermediateField.finrank_eq_one_iff.mp h1)
    have hmul : Module.finrank K M * Module.finrank M (Henselization K) = 2 := by
      rw [Module.finrank_mul_finrank K M (Henselization K), hfin]
    have hM2 : Module.finrank K M = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_left hM1
    have htop : M = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top
        (hM2.trans (hfin.symm.trans IntermediateField.finrank_top'.symm))
    have hσeq : σ = 1 := AlgEquiv.ext fun y ↦ by
      have hy : y ∈ M := htop ▸ IntermediateField.mem_top
      obtain ⟨r, s, hy⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hy
      have hmap (p : Polynomial K) :
          σ (Polynomial.aeval z p) = Polynomial.aeval (σ z) p :=
        (Polynomial.aeval_algHom_apply
          (σ : Henselization K →ₐ[K] Henselization K) z p).symm
      change σ y = y
      rw [hy, map_div₀, hmap, hmap, hz]
    exact (hσ1 hσeq).elim

/-- An extension of a non-henselian valuation to the henselization is nontrivial
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma not_isTrivial_extension_henselization {K : Type u} [Field K] [v : ValuativeRel K]
    (h : ¬ IsHenselian K) {w : ValuativeRel (Henselization K)}
    (hw : w ∈ extensions K (Henselization K)) : ¬ IsTrivial w := fun htr ↦
  not_isTrivial_of_not_isHenselian h <| by
    let := w
    rw [isTrivial_iff_integer_eq_top] at htr ⊢
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : algebraMap K (Henselization K) x ∈
        (letI := w; 𝒪[Henselization K]) := by
      rw [htr]
      exact Subring.mem_top _
    exact (mem_integer_iff_vle_one v x).mpr
      ((hw : letI := v; letI := w;
          ValuativeExtension K (Henselization K)).vle_iff_vle x 1 |>.mp
        ((mem_integer_iff_vle_one w _).mp hx))

/-- If `henselianPart v` is trivial, then `K` is dense in `(K^h, v)`
(Kuhlmann, §14.14, Theorem 14.49). -/
theorem isDenseIn_henselization_of_isTrivial_henselianPart
    {K : Type u} [Field K] [v : ValuativeRel K] (h : IsHenselianByFinite K)
    (htriv : IsTrivial (henselianPart v)) :
    IsDenseIn K (Henselization K) := by
  intro y γ
  have : ValuativeExtension K (Henselization K) := inferInstance
  have : CharZero K :=
    @charZero_of_charZero_residue K _ (henselianPart v)
      (isRealClosed_and_isAlgClosed_henselianPart h).2.1
  obtain ⟨v', hv'_ext, hv'_ne, hind⟩ :=
    exists_independent_extension_henselization_of_isTrivial_henselianPart h htriv
  let := Henselization.inst K
  obtain ⟨σ, hσ1, hσv, hσ2⟩ :=
    exists_conjugation_of_isHenselianByFinite h hv'_ext hv'_ne
  have hnt1 : ¬ IsTrivial (Henselization.inst K) :=
    not_isTrivial_extension_henselization h.1
      ((@mem_extensions K (Henselization K) _ _ _ v _).mpr
        (Henselization.instValuativeExtension K))
  have hnt2 : ¬ IsTrivial v' :=
    not_isTrivial_extension_henselization h.1 hv'_ext
  obtain ⟨a, ha⟩ :=
    letI := v
    valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  have ha0 : a ≠ 0 := by
    let := v
    exact (valuation K).ne_zero_iff.mp (ha ▸ γ.ne_zero)
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  let boundK : K := a * 2
  have hbound0 : boundK ≠ 0 := mul_ne_zero ha0 h2K
  let γ1 : ValueGroupWithZero (Henselization K) :=
    @valuation (Henselization K) _ (Henselization.inst K)
      (algebraMap K (Henselization K) boundK)
  let γ2 : (letI := v'; ValueGroupWithZero (Henselization K)) :=
    letI := v'
    valuation (Henselization K) (algebraMap K (Henselization K) boundK)
  have hγ1 : 0 < γ1 :=
    zero_lt_iff.mpr
      ((@valuation (Henselization K) _ (Henselization.inst K)).ne_zero_iff.mpr
        ((map_ne_zero (algebraMap K (Henselization K))).mpr hbound0))
  have hγ2 : 0 < γ2 := by
    let := v'
    exact zero_lt_iff.mpr ((valuation (Henselization K)).ne_zero_iff.mpr
      ((map_ne_zero (algebraMap K (Henselization K))).mpr hbound0))
  obtain ⟨x, hx1, hx2⟩ :=
    exists_val_sub_lt_of_isIndependent
      (v₁ := Henselization.inst K) (v₂ := v')
      hnt1 hnt2 hind y (σ y) γ1 hγ1 γ2 hγ2
  obtain ⟨c, hc⟩ := avg_mem_range_algebraMap h hσ1 hσ2 x
  refine ⟨c, ?_⟩
  let := Henselization.inst K
  have hrel : ∀ p q : Henselization K,
      v'.vle p q ↔
        (Henselization.inst K).vle (σ p) (σ q) :=
    fun p q ↦ by
      rw [← hσv]
      exact @ValuativeRel.comap_vle_iff (Henselization K) (Henselization K) _ _
        (Henselization.inst K) (σ : Henselization K →+* Henselization K) p q
  have hσx : valuation (Henselization K) (σ x - y) < γ1 := by
    have hx2' :
        @valuation (Henselization K) _ v' (x - σ y) <
          @valuation (Henselization K) _ v'
            (algebraMap K (Henselization K) boundK) := hx2
    have : valuation (Henselization K) (σ (x - σ y)) <
        valuation (Henselization K)
          (σ (algebraMap K (Henselization K) boundK)) := by
      refine lt_of_not_ge fun hle ↦ ?_
      have hvle :
          (Henselization.inst K).vle
            (σ (algebraMap K (Henselization K) boundK)) (σ (x - σ y)) :=
        ((@valuation (Henselization K) _ (Henselization.inst K)).vle_iff_le).mpr
          hle
      have hvle' : v'.vle (algebraMap K (Henselization K) boundK) (x - σ y) :=
        (hrel _ _).mpr hvle
      exact (not_le_of_gt hx2') <| by
        let := v'
        exact ((valuation (Henselization K)).vle_iff_le).mp hvle'
    simpa [hσ2, AlgEquiv.commutes] using this
  have hsum : valuation (Henselization K) ((x - y) + (σ x - y)) < γ1 :=
    (valuation (Henselization K)).map_add_lt hx1 hσx
  have : CharZero (Henselization K) :=
    charZero_of_injective_algebraMap
      (algebraMap K (Henselization K)).injective
  have havg : (x + σ x) / 2 - y = ((x - y) + (σ x - y)) / 2 := by
    field_simp [two_ne_zero (α := Henselization K)]
    ring
  have hval2 : valuation (Henselization K) (2 : Henselization K) =
      valuation (Henselization K)
        (algebraMap K (Henselization K) (2 : K)) :=
    rfl
  have : valuation (Henselization K) (((x + σ x) / 2) - y) <
      valuation (Henselization K) (algebraMap K (Henselization K) a) := by
    rw [havg, map_div₀, hval2]
    have hmul : valuation (Henselization K) ((x - y) + (σ x - y)) <
        valuation (Henselization K) (algebraMap K (Henselization K) a) *
          valuation (Henselization K)
            (algebraMap K (Henselization K) (2 : K)) := by
      simpa [γ1, boundK, map_mul] using hsum
    have h2pos : 0 < valuation (Henselization K)
        (algebraMap K (Henselization K) (2 : K)) :=
      zero_lt_iff.mpr ((valuation (Henselization K)).ne_zero_iff.mpr
        ((map_ne_zero (algebraMap K (Henselization K))).mpr h2K))
    rwa [div_lt_iff₀ h2pos]
  have hγmap : valuation (Henselization K) (algebraMap K (Henselization K) a) =
      ValuativeExtension.mapValueGroupWithZero K (Henselization K)
        (γ : ValueGroupWithZero K) := by
    rw [← ValuativeExtension.mapValueGroupWithZero_valuation
      (A := K) (B := Henselization K), ha]
  rw [Valuation.map_sub_swap, ← hc, hγmap] at this
  exact this

end ValuativeRel

end
