/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.DecompositionFieldProps
public import ValuationTheory.Ramification.Functorial
public import ValuationTheory.Ramification.ResidueNormal
public import Mathlib.RingTheory.Invariant.Profinite

/-!
# Surjectivity of the reduction homomorphism and restriction of inertia
(Kuhlmann, Theorem 7.13 and Lemma 7.14)

Let `L/K` be a normal algebraic extension of valued fields (of arbitrary degree, rank, and
characteristic, separable or inseparable). This file proves:

* `ValuativeExtension.residueAutHom_surjective` (**Kuhlmann, Theorem 7.13**): the reduction
  homomorphism `G^d(L/K, v) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])` of (7.2) is surjective.
  The Galois case is obtained from Mathlib's `Ideal.Quotient.stabilizerHom_surjective_of_profinite`
  applied to `Gal(L/K)` acting on `integralClosure A L`; the general normal case reduces to
  `separableClosure K L` using the fact that `𝓀[L] / 𝓀[K^s]` is purely inseparable.
* `ValuativeExtension.decompositionQuotientInertiaEquiv` (**Kuhlmann, Theorem 7.13**): the
  induced group isomorphism `G^d / G^i ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`.
* `ValuationSubring.map_restrictNormalHom_inertiaGroup`,
  `ValuationSubring.inertiaField_inf_eq_lift`,
  `ValuativeRel.inertiaField_inf_eq_lift` (**Kuhlmann, Lemma 7.14**): for any normal intermediate
  field `E` of `L/K`, restriction maps `G^i(L/K)` onto `G^i(E/K)` and `T ⊓ E` equals the inertia
  field of `E/K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.4, Theorem 7.13 and Lemma 7.14.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section GaloisSurjective

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

@[instance_reducible]
private noncomputable def integralClosureAction (A : ValuationSubring K) :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) where
  smul σ r := ⟨σ r, r.2.map ((σ : L →ₐ[K] L).restrictScalars A)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ _ _ := Subtype.ext (map_mul _ _ _)

private theorem residueAutHom_surjective_of_isGalois [IsGalois K L] :
    Function.Surjective (residueAutHom K L) := by
  let A := (ValuativeRel.valuation K).valuationSubring
  let B := (ValuativeRel.valuation L).valuationSubring
  have hB : B ∈ A.lyingOver L := (iff_comap_valuationSubring_eq K L).mp inferInstance
  let R := integralClosure A L
  let p := IsLocalRing.maximalIdeal A
  let q := ValuationSubring.idealOfLyingOver (A := A) ⟨B, hB⟩
  let : MulSemiringAction Gal(L/K) R := integralClosureAction A
  have hsmul (σ : Gal(L/K)) (r : R) : ((σ • r : R) : L) = σ r.1 := rfl
  have : SMulCommClass Gal(L/K) A R := ⟨fun σ a r ↦ Subtype.ext <| by
    rw [hsmul, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul,
      hsmul, map_mul]
    have ha : ((algebraMap A R a : R) : L) = algebraMap K L a.1 :=
      IsScalarTower.algebraMap_apply A K L a
    rw [ha, AlgEquiv.commutes]⟩
  have : Algebra.IsInvariant A R Gal(L/K) := ⟨fun r hr ↦ by
    have hfix : ∀ σ : Gal(L/K), σ r = r := fun σ ↦ congrArg Subtype.val (hr σ)
    obtain ⟨k, hk⟩ :=
      IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)
    have hint : IsIntegral A k := by
      have := r.2
      rw [mem_integralClosure_iff, ← hk, isIntegral_algebraMap_iff] at this
      exact this
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact ⟨a, Subtype.ext (by simpa [IsScalarTower.algebraMap_apply A K L] using hk)⟩⟩
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) R := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun r ↦ ?_
    convert stabilizer_isOpen_of_isIntegral (K := K) (r : L) using 2
    ext σ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have : q.IsPrime := (ValuationSubring.isMaximal_idealOfLyingOver ⟨B, hB⟩).isPrime
  have : q.LiesOver p := ⟨(ValuationSubring.under_idealOfLyingOver ⟨B, hB⟩).symm⟩
  -- Map `R →+* 𝓀[L]` with kernel `q` and surjective onto `𝓀[L]`.
  let ιR : R →+* 𝒪[L] :=
    (R.val : R →+* L).codRestrict 𝒪[L] fun r ↦
      ValuationSubring.mem_of_isIntegral (ValuationSubring.mem_lyingOver.mp hB).ge
        ((mem_integralClosure_iff A L).mp r.2)
  let φ : R →+* 𝓀[L] := (IsLocalRing.residue 𝒪[L]).comp ιR
  have hker : RingHom.ker φ = q := by
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.mem_idealOfLyingOver_iff]
    let e := integerEquivValuationSubring L
    have hunit : IsUnit (ιR r) ↔ IsUnit (e (ιR r)) :=
      ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
    exact ValuationSubring.coe_mem_nonunits_iff.symm
  have hsurj : Function.Surjective φ := fun ζ ↦ by
    let eL := integerEquivValuationSubring L
    have : IsLocalHom eL.toRingHom :=
      ⟨fun _ hx ↦ by simpa using hx.map eL.symm.toRingHom⟩
    let eResL : 𝓀[L] ≃+* IsLocalRing.ResidueField B := IsLocalRing.ResidueField.mapEquiv eL
    obtain ⟨r, hr⟩ := ValuationSubring.exists_residue_eq_of_lyingOver (A := A) (E := L)
      (fun _ : Unit ↦ ⟨B, hB⟩) (fun _ _ _ ↦ rfl) (fun _ ↦ eResL ζ)
    refine ⟨r, eResL.injective ?_⟩
    have hmap : eResL (φ r) = IsLocalRing.residue B ⟨r.1, _⟩ :=
      IsLocalRing.ResidueField.map_residue eL.toRingHom (ιR r)
    exact hmap.trans (hr ())
  let eQ : (R ⧸ q) ≃+* 𝓀[L] :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have heQ_mk (r : R) : eQ (Ideal.Quotient.mk q r) = φ r := rfl
  let eK : A ≃+* 𝒪[K] := (integerEquivValuationSubring K).symm
  have : IsLocalHom eK.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eK.symm.toRingHom⟩
  let eP : (A ⧸ p) ≃+* 𝓀[K] := IsLocalRing.ResidueField.mapEquiv eK
  have heQ_alg (a : A ⧸ p) :
      eQ (algebraMap (A ⧸ p) (R ⧸ q) a) = algebraMap 𝓀[K] 𝓀[L] (eP a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change eQ (Ideal.Quotient.mk q (algebraMap A R a)) =
      algebraMap 𝓀[K] 𝓀[L] (eP (IsLocalRing.residue A a))
    rw [heQ_mk]
    have hePa : eP (IsLocalRing.residue A a) = IsLocalRing.residue 𝒪[K] (eK a) :=
      IsLocalRing.ResidueField.map_residue eK.toRingHom a
    rw [hePa, IsLocalRing.ResidueField.algebraMap_residue]
    change IsLocalRing.residue 𝒪[L] (ιR (algebraMap A R a)) =
      IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] (eK a))
    congr 1
  -- Stabilizer of `q` equals `B.decompositionSubgroup K`.
  have hstab_eq : ∀ σ : Gal(L/K), σ ∈ MulAction.stabilizer Gal(L/K) q →
      σ ∈ B.decompositionSubgroup K := fun σ hσ ↦ by
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hsmul_q : σ • q = ValuationSubring.idealOfLyingOver ⟨σ • B,
        ValuationSubring.smul_mem_lyingOver σ hB⟩ := by
      ext r
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_idealOfLyingOver_iff,
        ValuationSubring.mem_idealOfLyingOver_iff, ValuationSubring.mem_nonunits_smul_iff]
      rfl
    have heq := ValuationSubring.idealOfLyingOver_injective A (hsmul_q.symm.trans hσ)
    exact MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val heq)
  -- Pull `τ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]` back to `(R ⧸ q) ≃ₐ[A ⧸ p] (R ⧸ q)`.
  intro τ
  let τQ : (R ⧸ q) ≃ₐ[A ⧸ p] (R ⧸ q) :=
    { toRingEquiv := (eQ.trans τ.toRingEquiv).trans eQ.symm
      commutes' := fun a ↦ eQ.injective <| by
        simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, RingEquiv.coe_toEquiv,
          RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
        change τ (eQ (algebraMap (A ⧸ p) (R ⧸ q) a)) = eQ (algebraMap (A ⧸ p) (R ⧸ q) a)
        rw [heQ_alg, τ.commutes] }
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K)) p q τQ
  refine ⟨⟨g.1, hstab_eq g.1 g.2⟩, ?_⟩
  ext ζ
  obtain ⟨r, rfl⟩ := hsurj ζ
  have h1 := congrArg eQ (AlgEquiv.congr_fun hg (Ideal.Quotient.mk q r))
  rw [Ideal.Quotient.stabilizerHom_apply, heQ_mk] at h1
  have hrhs : eQ (τQ (Ideal.Quotient.mk q r)) = τ (φ r) := by
    change eQ (eQ.symm (τ (eQ (Ideal.Quotient.mk q r)))) = τ (φ r)
    rw [eQ.apply_symm_apply, heQ_mk]
  rw [hrhs] at h1
  exact h1

end GaloisSurjective

section NormalSurjective

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

private theorem isPurelyInseparable_residueField_of_isPurelyInseparable
    [IsPurelyInseparable K L] : IsPurelyInseparable 𝓀[K] 𝓀[L] := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize hpdef : ringExpChar K = p at hExpK
  have hlift :
      ∀ ζ : 𝓀[L], ∃ n : ℕ, ∃ a : 𝓀[K],
        algebraMap 𝓀[K] 𝓀[L] a = ζ ^ (p ^ n) := by
    intro ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K p x.1
    have ha_mem : a ∈ 𝒪[K] := by
      have hpow_le : ValuativeRel.valuation L (x.1 ^ (p ^ n)) ≤ 1 := by
        rw [map_pow]
        exact pow_le_one₀ zero_le x.2
      have hle : ValuativeRel.valuation L (algebraMap K L a) ≤ 1 := ha.symm ▸ hpow_le
      change ValuativeRel.valuation K a ≤ 1
      apply (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le.mp
      rw [mapValueGroupWithZero_valuation, map_one]
      exact hle
    refine ⟨n, IsLocalRing.residue 𝒪[K] ⟨a, ha_mem⟩, ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow]
    congr 1
    exact Subtype.ext ha
  cases hExpK with
  | zero =>
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] (ringExpChar 𝓀[K])]
    intro ζ
    obtain ⟨n, a, ha⟩ := hlift ζ
    refine ⟨0, a, ?_⟩
    simpa using ha
  | prime hp_prime =>
    have hchar_res : CharP 𝓀[K] p := by
      refine (CharP.charP_iff_prime_eq_zero hp_prime).mpr ?_
      have hp0 : (p : 𝒪[K]) = 0 := Subtype.ext (by simp)
      rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hp0, map_zero]
    have hExpRes_p : ExpChar 𝓀[K] p := .prime hp_prime
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] p]
    exact hlift

private theorem eq_of_agree_on_isPurelyInseparable {k₁ k₂ k₃ : Type*} [Field k₁]
    [Field k₂] [Field k₃] [Algebra k₁ k₃] [Algebra k₂ k₃]
    [IsPurelyInseparable k₂ k₃] {f g : k₃ ≃ₐ[k₁] k₃}
    (h : ∀ x : k₂, f (algebraMap k₂ k₃ x) = g (algebraMap k₂ k₃ x)) : f = g := by
  ext y
  let q := ringExpChar k₂
  have : ExpChar k₃ q := expChar_of_injective_ringHom (algebraMap k₂ k₃).injective q
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem k₂ q y
  have hpow : (f y - g y) ^ (q ^ n) = 0 := by
    rw [sub_pow_expChar_pow (p := q), ← map_pow, ← map_pow, ← ha, h a, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)

/-- **Kuhlmann, Theorem 7.13** (surjectivity of (7.2)): for any normal algebraic valuative
extension `L/K` (of arbitrary degree, rank, and characteristic, separable or inseparable), the
reduction homomorphism `residueAutHom K L : G^d(L/K, v) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`
is surjective. -/
theorem residueAutHom_surjective [Normal K L] :
    Function.Surjective (residueAutHom K L) := by
  let S := separableClosure K L
  let : ValuativeRel S := ValuativeRel.comap (algebraMap S L)
  have : ValuativeExtension K S :=
    ⟨fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K S L,
        ← IsScalarTower.algebraMap_apply K S L, ValuativeExtension.vle_iff_vle]⟩
  have : ValuativeExtension S L := ValuativeExtension.of_comap S L
  have : IsPurelyInseparable 𝓀[S] 𝓀[L] :=
    isPurelyInseparable_residueField_of_isPurelyInseparable (K := S) (L := L)
  intro τ
  let τS : 𝓀[S] ≃ₐ[𝓀[K]] 𝓀[S] := τ.restrictNormal 𝓀[S]
  obtain ⟨gS, hgS⟩ := residueAutHom_surjective_of_isGalois (K := K) (L := S) τS
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := S) (E := L) gS.1
  have hσ_mem : σ ∈ (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K := by
    let BS := (ValuativeRel.valuation L).valuationSubring.comap (algebraMap S L)
    have hBS : (ValuativeRel.valuation S).valuationSubring = BS :=
      ValuativeRel.valuationSubring_comap (algebraMap S L)
    have hgS_stab : gS.1 • BS = BS := by
      rw [← hBS]
      exact MulAction.mem_stabilizer_iff.mp gS.2
    have hmem : σ • (ValuativeRel.valuation L).valuationSubring ∈ BS.lyingOver L := by
      rw [ValuationSubring.mem_lyingOver, ValuationSubring.comap_smul_restrictNormalHom S σ, hσ]
      exact hgS_stab
    exact MulAction.mem_stabilizer_iff.mpr
      (congrArg Subtype.val
        (Subsingleton.elim (⟨σ • _, hmem⟩ : BS.lyingOver L) ⟨_, rfl⟩))
  refine ⟨⟨σ, hσ_mem⟩,
    eq_of_agree_on_isPurelyInseparable (k₁ := 𝓀[K]) (k₂ := 𝓀[S]) fun ζ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
  rw [IsLocalRing.ResidueField.algebraMap_residue, residueAutHom_apply_residue]
  have hτ_comm : τ (algebraMap 𝓀[S] 𝓀[L] (IsLocalRing.residue 𝒪[S] x)) =
      algebraMap 𝓀[S] 𝓀[L] (τS (IsLocalRing.residue 𝒪[S] x)) :=
    (AlgEquiv.restrictNormal_commutes τ 𝓀[S] (IsLocalRing.residue 𝒪[S] x)).symm
  rw [← IsLocalRing.ResidueField.algebraMap_residue, hτ_comm, ← hgS,
    residueAutHom_apply_residue, IsLocalRing.ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  have hcomm := AlgEquiv.restrictNormal_commutes σ S x.1
  change ((AlgEquiv.restrictNormalHom S σ) x.1 : L) = σ x.1.1 at hcomm
  rw [hσ] at hcomm
  exact hcomm.symm

/-- **Kuhlmann, Theorem 7.13** (`G^d / G^i ≃* Aut(𝓀[L] / 𝓀[K])`): for any normal algebraic
valuative extension `L/K`, the reduction homomorphism induces an isomorphism from
`G^d / G^i` onto `𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]`. -/
noncomputable def decompositionQuotientInertiaEquiv [Normal K L] :
    ((ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K ⧸
        (ValuativeRel.valuation L).valuationSubring.inertiaSubgroup K) ≃*
      (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_residueAutHom K L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (residueAutHom K L) (residueAutHom_surjective))

/-- Evaluating `decompositionQuotientInertiaEquiv` on the coset of `g ∈ G^d` gives
`residueAutHom K L g`. -/
@[simp]
theorem decompositionQuotientInertiaEquiv_mk [Normal K L]
    (g : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) :
    decompositionQuotientInertiaEquiv (K := K) (L := L) g = residueAutHom K L g :=
  rfl

end NormalSurjective

end ValuativeExtension

namespace ValuationSubring

section Lemma714

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Lemma 7.14** (group form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, restriction `Gal(L/K) → Gal(E/K)` maps `B.inertiaGroup K` onto
`(B.comap (algebraMap E L)).inertiaGroup K`. -/
theorem map_restrictNormalHom_inertiaGroup (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E) (B.inertiaGroup K) =
      (B.comap (algebraMap E L)).inertiaGroup K := by
  apply le_antisymm (map_restrictNormalHom_inertiaGroup_le B E)
  intro ρ hρ
  have hρ_d : ρ ∈ (B.comap (algebraMap E L)).decompositionSubgroup K :=
    inertiaGroup_le_decompositionSubgroup _ hρ
  obtain ⟨σ, hσ_d, hσ_res⟩ :=
    (map_restrictNormalHom_decompositionSubgroup B E).ge hρ_d
  -- Equip `L` with `ValuativeRel.ofValuation B.valuation` and `E` with its comap.
  let : ValuativeRel L := ValuativeRel.ofValuation B.valuation
  have hBL : (ValuativeRel.valuation L).valuationSubring = B :=
    ValuativeRel.valuationSubring_ofValuation B
  let : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have hBE : (ValuativeRel.valuation E).valuationSubring = B.comap (algebraMap E L) := by
    rw [ValuativeRel.valuationSubring_comap, hBL]
  -- `σ` induces a `𝓀[E]`-automorphism of `𝓀[L]`.
  let eIntσ : 𝒪[L] ≃+* 𝒪[L] :=
    { toFun := fun x ↦ ⟨σ x.1, by
        have hxB : x.1 ∈ B := hBL ▸ x.2
        have hσxB : σ x.1 ∈ B := (mem_decompositionSubgroup_iff_forall_mem.mp hσ_d x.1).mpr hxB
        change σ x.1 ∈ (ValuativeRel.valuation L).valuationSubring
        rwa [hBL]⟩
      invFun := fun x ↦ ⟨σ.symm x.1, by
        have hxB : x.1 ∈ B := hBL ▸ x.2
        have hσxB : σ.symm x.1 ∈ B :=
          (mem_decompositionSubgroup_iff_forall_mem.mp hσ_d (σ.symm x.1)).mp (by simpa using hxB)
        change σ.symm x.1 ∈ (ValuativeRel.valuation L).valuationSubring
        rwa [hBL]⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _) }
  have : IsLocalHom eIntσ.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eIntσ.symm.toRingHom⟩
  let φ : 𝓀[L] ≃ₐ[𝓀[E]] 𝓀[L] :=
    { toRingEquiv := IsLocalRing.ResidueField.mapEquiv eIntσ
      commutes' := fun ζ ↦ by
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ζ
        rw [IsLocalRing.ResidueField.algebraMap_residue]
        change IsLocalRing.ResidueField.map eIntσ.toRingHom
            (IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[E] 𝒪[L] y)) =
          IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[E] 𝒪[L] y)
        rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
          IsLocalRing.residue_eq_zero_iff]
        have hyBE : y.1 ∈ B.comap (algebraMap E L) := hBE ▸ y.2
        have hρ_nu : ρ y.1 - y.1 ∈ (B.comap (algebraMap E L)).nonunits :=
          (mem_inertiaGroup_iff.mp hρ) y.1 hyBE
        have hcomm : (ρ y.1 : L) = σ y.1.1 := by
          have h1 := AlgEquiv.restrictNormal_commutes σ E y.1
          change ((AlgEquiv.restrictNormalHom E σ) y.1 : L) = σ y.1.1 at h1
          rwa [hσ_res] at h1
        have hdiff_nu : σ y.1.1 - y.1.1 ∈ B.nonunits := by
          rw [← hcomm]
          rw [mem_nonunits_iff_or] at hρ_nu ⊢
          rcases hρ_nu with h0 | hinv
          · exact Or.inl (by
              have := congrArg Subtype.val h0
              simpa using this)
          · refine Or.inr fun hmem ↦ hinv ?_
            change E.val ((ρ y.1 - y.1)⁻¹) ∈ B
            simpa [map_inv₀] using hmem
        let eL := ValuativeExtension.integerEquivValuationSubring L
        have hunit :
            IsUnit (eIntσ (algebraMap 𝒪[E] 𝒪[L] y) - algebraMap 𝒪[E] 𝒪[L] y) ↔
              IsUnit (eL (eIntσ (algebraMap 𝒪[E] 𝒪[L] y) - algebraMap 𝒪[E] 𝒪[L] y)) :=
          ⟨fun h ↦ h.map eL.toRingHom, fun h ↦ by simpa [eL] using h.map eL.symm.toRingHom⟩
        rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
        change ¬ IsUnit (eIntσ (algebraMap 𝒪[E] 𝒪[L] y) - algebraMap 𝒪[E] 𝒪[L] y)
        rw [hunit, ← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
          ← ValuationSubring.coe_mem_nonunits_iff]
        change σ y.1.1 - y.1.1 ∈ (ValuativeRel.valuation L).valuationSubring.nonunits
        rwa [hBL] }
  obtain ⟨τE, hτE⟩ := ValuativeExtension.residueAutHom_surjective (K := E) (L := L) φ
  let τ : L ≃ₐ[K] L := (E.fixingSubgroupEquiv.symm τE.1).1
  have hτ_coe : ∀ x : L, τ x = τE.1 x := congrFun (E.coe_fixingSubgroupEquiv_symm_apply τE.1)
  have hτ_d : τ ∈ B.decompositionSubgroup K := by
    rw [mem_decompositionSubgroup_iff_forall_mem]
    intro x
    rw [hτ_coe x, ← hBL]
    exact mem_decompositionSubgroup_iff_forall_mem.mp τE.2 x
  have hτ_res : AlgEquiv.restrictNormalHom E τ = 1 := by
    ext y
    have h1 := AlgEquiv.restrictNormal_commutes τ E y
    change ((AlgEquiv.restrictNormalHom E τ) y : L) = τ y.1 at h1
    exact h1.trans ((E.mem_fixingSubgroup_iff _).mp (E.fixingSubgroupEquiv.symm τE.1).2 y.1 y.2)
  refine ⟨τ⁻¹ * σ, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_inertiaGroup_iff]
    intro x hxB
    have hσxB : σ x ∈ B := (mem_decompositionSubgroup_iff_forall_mem.mp hσ_d x).mpr hxB
    have hres_eq : IsLocalRing.residue 𝒪[L] ⟨τE.1 x, by
          change τE.1 x ∈ (ValuativeRel.valuation L).valuationSubring
          rw [← hτ_coe x, hBL]
          exact (mem_decompositionSubgroup_iff_forall_mem.mp hτ_d x).mpr hxB⟩ =
        IsLocalRing.residue 𝒪[L] ⟨σ x, by
          change σ x ∈ (ValuativeRel.valuation L).valuationSubring
          rwa [hBL]⟩ := by
      have h1 := AlgEquiv.congr_fun hτE (IsLocalRing.residue 𝒪[L] ⟨x, by
        change x ∈ (ValuativeRel.valuation L).valuationSubring
        rwa [hBL]⟩)
      rw [ValuativeExtension.residueAutHom_apply_residue] at h1
      have h2 : φ (IsLocalRing.residue 𝒪[L] ⟨x, by
          change x ∈ (ValuativeRel.valuation L).valuationSubring
          rwa [hBL]⟩) =
          IsLocalRing.residue 𝒪[L] ⟨σ x, by
            change σ x ∈ (ValuativeRel.valuation L).valuationSubring
            rwa [hBL]⟩ :=
        IsLocalRing.ResidueField.map_residue eIntσ.toRingHom ⟨x, by
          change x ∈ (ValuativeRel.valuation L).valuationSubring
          rwa [hBL]⟩
      exact h1.trans h2
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at hres_eq
    have hdiff_nu : τ x - σ x ∈ B.nonunits := by
      let eL := ValuativeExtension.integerEquivValuationSubring L
      have hunit (z : 𝒪[L]) : IsUnit z ↔ IsUnit (eL z) :=
        ⟨fun h ↦ h.map eL.toRingHom, fun h ↦ by simpa [eL] using h.map eL.symm.toRingHom⟩
      rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, hunit,
        ← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        ← ValuationSubring.coe_mem_nonunits_iff] at hres_eq
      change τE.1 x - σ x ∈ (ValuativeRel.valuation L).valuationSubring.nonunits at hres_eq
      rw [← hτ_coe x, hBL] at hres_eq
      exact hres_eq
    have hneg : σ x - τ x ∈ B.nonunits := by
      have : σ x - τ x = -(τ x - σ x) := by ring
      rw [this]
      exact B.nonunits.neg_mem hdiff_nu
    have hB_tau : τ • B = B := MulAction.mem_stabilizer_iff.mp hτ_d
    have hmem' : σ x - τ x ∈ (τ • B).nonunits := hB_tau.symm ▸ hneg
    rw [mem_nonunits_smul_iff, map_sub] at hmem'
    simpa [AlgEquiv.mul_apply] using hmem'
  · rw [map_mul, map_inv, hτ_res, inv_one, one_mul, hσ_res]

/-- **Kuhlmann, Lemma 7.14** (field form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, `B.inertiaField K ⊓ E` equals the inertia field of `E/K`. -/
theorem inertiaField_inf_eq_lift (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    B.inertiaField K ⊓ E =
      IntermediateField.lift ((B.comap (algebraMap E L)).inertiaField K) := by
  have hinf : IntermediateField.fixedField (B.inertiaGroup K) ⊓ E =
      IntermediateField.lift
        (IntermediateField.fixedField ((B.comap (algebraMap E L)).inertiaGroup K)) := by
    rw [← map_restrictNormalHom_inertiaGroup B E]
    exact InfiniteGalois.restrict_fixedField (B.inertiaGroup K) E
  ext x
  constructor
  · intro hx
    have hxfix : x ∈ IntermediateField.fixedField (B.inertiaGroup K) ⊓ E := ⟨hx.1.1, hx.2⟩
    rw [hinf] at hxfix
    exact (IntermediateField.mem_lift (⟨x, hx.2⟩ : E)).mpr
      ⟨(IntermediateField.mem_lift (⟨x, hx.2⟩ : E)).mp hxfix,
        (map_mem_separableClosure_iff E.val).mp hx.1.2⟩
  · intro hx
    have hxE : x ∈ E := IntermediateField.lift_le _ hx
    have hxmem := (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mp hx
    have hxfix : x ∈ IntermediateField.fixedField (B.inertiaGroup K) ⊓ E := by
      rw [hinf]
      exact (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mpr hxmem.1
    exact ⟨⟨hxfix.1, (map_mem_separableClosure_iff E.val).mpr hxmem.2⟩, hxE⟩

end Lemma714

end ValuationSubring

namespace ValuativeRel

/-- **Kuhlmann, Lemma 7.14** (`ValuativeRel` form): for a normal intermediate field `E` of a normal
algebraic extension `L/K`, intersecting the inertia field of `L/K` with `E` yields the inertia
field of `E/K` for the restricted valuative relation. -/
theorem inertiaField_inf_eq_lift {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel L] (E : IntermediateField K L) [Normal K E] :
    inertiaField K (L := L) ⊓ E =
      IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); inertiaField K (L := E)) := by
  let := ValuativeRel.comap (algebraMap E L)
  change (valuation L).valuationSubring.inertiaField K ⊓ E =
    IntermediateField.lift ((valuation E).valuationSubring.inertiaField K)
  rw [valuationSubring_comap]
  exact ValuationSubring.inertiaField_inf_eq_lift (valuation L).valuationSubring E

end ValuativeRel
