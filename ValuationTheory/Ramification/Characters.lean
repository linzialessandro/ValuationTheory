/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.TameQuotient

/-!
# Faithfulness of the ramification pairing (Kuhlmann, §7.5)

Let `(L/K, v)` be a normal algebraic extension of valued fields (arbitrary degree, rank, and
characteristic, separable or inseparable), with inertia field `T`, ramification field `V`, and
`p = ringExpChar 𝓀[K]`.

This file proves:

* **Kuhlmann, Lemma 7.24** (`ValuativeExtension.ramificationPairingLeftHom`,
  `ValuativeExtension.ramificationPairingLeftHom_injective`): the dual homomorphism
  `vV / vT →* Hom(Gal(V/T), 𝓀[T]ˣ)` induced by the ramification pairing is injective.
* **Kuhlmann, Corollary 7.25** (`ValuativeExtension.ramificationPairing_faithful_right`,
  `ValuativeExtension.ramificationPairing_faithful_left`): the ramification pairing
  `vV / vT × Gal(V/T) → 𝓀[T]ˣ` is faithful in both arguments.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Lemma 7.24 and Corollary 7.25.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Lemma724Core

/-- If `n` is coprime to `ringExpChar 𝓀[F]`, then `ValuativeRel.valuation F (n : F) = 1`. -/
private theorem valuation_natCast_eq_one_of_coprime {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} (hn : n ≠ 0) (hcop : Nat.Coprime n (ringExpChar 𝓀[F])) :
    ValuativeRel.valuation F (n : F) = 1 := by
  have hne : (n : 𝓀[F]) ≠ 0 := by
    generalize hp : ringExpChar 𝓀[F] = p at hcop
    have hExp : ExpChar 𝓀[F] p := hp ▸ ringExpChar.expChar 𝓀[F]
    cases hExp with
    | zero =>
      intro h0'
      exact hn (Nat.cast_eq_zero.mp h0')
    | prime hp_prime =>
      intro h0'
      have hdvd : p ∣ n := (CharP.cast_eq_zero_iff 𝓀[F] p n).mp h0'
      have h1 : p ∣ Nat.gcd n p := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      exact hp_prime.ne_one (Nat.dvd_one.mp h1)
  have hres : IsLocalRing.residue 𝒪[F] (n : 𝒪[F]) ≠ 0 := by simpa [map_natCast] using hne
  have hunit : IsUnit (n : 𝒪[F]) :=
    (IsLocalRing.notMem_maximalIdeal).mp fun hm ↦
      hres ((IsLocalRing.residue_eq_zero_iff (n : 𝒪[F])).mpr hm)
  obtain ⟨u, hu⟩ := hunit
  have hle1 : ValuativeRel.valuation F (n : F) ≤ 1 := by
    simpa only [Subring.coe_natCast] using (Valuation.mem_integer_iff _ _).mp (n : 𝒪[F]).2
  have hge1 : 1 ≤ ValuativeRel.valuation F (n : F) := by
    have hinv : ValuativeRel.valuation F ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).1 ≤ 1 := ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2
    have hmul : (n : F) * ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).1 = 1 := by
      have h1 := congrArg (fun x : 𝒪[F] ↦ (x : F)) u.mul_inv
      simpa [hu] using h1
    have h1 : (1 : ValuativeRel.ValueGroupWithZero F) =
        ValuativeRel.valuation F (n : F) *
          ValuativeRel.valuation F ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).1 := by
      rw [← map_mul, hmul, map_one]
    calc (1 : ValuativeRel.ValueGroupWithZero F)
        = ValuativeRel.valuation F (n : F) *
            ValuativeRel.valuation F ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).1 := h1
      _ ≤ ValuativeRel.valuation F (n : F) * 1 := mul_le_mul_of_nonneg_left hinv zero_le
      _ = ValuativeRel.valuation F (n : F) := mul_one _
  exact le_antisymm hle1 hge1

/-- Abstract core of **Kuhlmann, Lemma 7.24**: for an abelian pro-`p'` Galois extension `E/F`
with `G^i(E/F) = ⊤`, if `q ∈ vE / vF` is killed by `inertiaPairingHom F E σ` for all
`σ ∈ Gal(E/F)`, then `q = 1`. -/
private theorem inertiaPairingHom_left_injective
    {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (q : valueGroupQuotient F E)
    (hq : ∀ σ : E ≃ₐ[F] E,
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ q = 1) :
    q = 1 := by
  classical
  obtain ⟨b, rfl⟩ := unitsValuationQuotMap_surjective F E q
  let M : IntermediateField F E := IntermediateField.adjoin F ({b.1} : Set E)
  have hM_fin : FiniteDimensional F M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic b.1).isIntegral
  have hM_gal : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
  have hcop : Nat.Coprime (Module.finrank F M) (ringExpChar 𝓀[F]) :=
    coprime_finrank_of_isProPPrimeGroup hcomm hp' M
  let bM : M := ⟨b.1, IntermediateField.mem_adjoin_simple_self F b.1⟩
  let c : (M ≃ₐ[F] M) → E := fun τ ↦ (τ bM : E) / b.1 - 1
  have hc_lt : ∀ τ : M ≃ₐ[F] M, ValuativeRel.valuation E (c τ) < 1 := by
    intro τ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective E τ
    have hσb : (τ bM : E) = σ b.1 := by
      have h1 := AlgEquiv.restrictNormal_commutes σ M bM
      change ((AlgEquiv.restrictNormalHom M σ) bM : E) = σ b.1 at h1
      rwa [hσ] at h1
    have hpair := hq σ
    have hres_eq := inertiaPairingHom_apply_valuation F E
      ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ b
    change ((inertiaPairingHom F E) ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩)
        ↑(Units.mk0 (ValuativeRel.valuation E b.1) ((Valuation.ne_zero_iff _).mpr b.ne_zero)) = 1
      at hpair
    rw [hpair, Units.val_one] at hres_eq
    have hresB : (ValuationSubring.ramificationPairingHom F
        (ValuativeRel.valuation E).valuationSubring
        ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ b :
        IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) = 1 := by
      apply (residueFieldEquivOfValuativeRel E).injective
      rw [map_one]
      exact hres_eq.symm
    have hnu : σ b.1 / b.1 - 1 ∈ (ValuativeRel.valuation E).valuationSubring.nonunits := by
      change IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring
        ⟨σ b.1 / b.1, _⟩ = 1 at hresB
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue _), ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at hresB
      exact hresB
    have hlt : ValuativeRel.valuation E (σ b.1 / b.1 - 1) < 1 :=
      ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu
    simpa [c, hσb] using hlt
  have hsum_lt : ValuativeRel.valuation E (∑ τ : M ≃ₐ[F] M, c τ) < 1 :=
    (ValuativeRel.valuation E).map_sum_lt one_ne_zero fun τ _ ↦ hc_lt τ
  have hcard : Fintype.card (M ≃ₐ[F] M) = Module.finrank F M := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F M]
  have hval_n : ValuativeRel.valuation E ((Fintype.card (M ≃ₐ[F] M) : ℕ) : E) = 1 := by
    rw [hcard, ← map_natCast (algebraMap F E), ← mapValueGroupWithZero_valuation (A := F) (B := E),
      valuation_natCast_eq_one_of_coprime Module.finrank_pos.ne' hcop, map_one]
  have hval_factor :
      ValuativeRel.valuation E (((Fintype.card (M ≃ₐ[F] M) : ℕ) : E) + ∑ τ, c τ) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left (ValuativeRel.valuation E) (hval_n.symm ▸ hsum_lt), hval_n]
  have htrace_eq : algebraMap F E (Algebra.trace F M bM) =
      b.1 * (((Fintype.card (M ≃ₐ[F] M) : ℕ) : E) + ∑ τ : M ≃ₐ[F] M, c τ) := by
    have htr := _root_.trace_eq_sum_automorphisms (K := F) (L := M) bM
    have htrE : algebraMap F E (Algebra.trace F M bM) =
        ∑ τ : M ≃ₐ[F] M, (τ bM : E) := by
      have h1 := congrArg (algebraMap M E) htr
      rw [← IsScalarTower.algebraMap_apply F M E] at h1
      rw [h1, map_sum]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    rw [htrE]
    have hterm : ∀ τ : M ≃ₐ[F] M, (τ bM : E) = b.1 * (1 + c τ) := fun τ ↦ by
      dsimp [c]; field_simp [b.ne_zero]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hval_trace :
      ValuativeRel.valuation E (algebraMap F E (Algebra.trace F M bM)) =
        ValuativeRel.valuation E b.1 := by
    rw [htrace_eq, map_mul, hval_factor, mul_one]
  have htr_ne : Algebra.trace F M bM ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hval_trace
    exact (Valuation.ne_zero_iff _).mpr b.ne_zero hval_trace.symm
  change (QuotientGroup.mk
      (Units.mk0 (ValuativeRel.valuation E b.1) ((Valuation.ne_zero_iff _).mpr b.ne_zero)) :
      valueGroupQuotient F E) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 (ValuativeRel.valuation F (Algebra.trace F M bM))
      ((Valuation.ne_zero_iff _).mpr htr_ne), ?_⟩
  apply Units.ext
  change mapValueGroupWithZero F E (ValuativeRel.valuation F (Algebra.trace F M bM)) =
    ValuativeRel.valuation E b.1
  rw [mapValueGroupWithZero_valuation, hval_trace]

end Lemma724Core

section Lemma724AndCor725

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- The dual homomorphism `vV / vT →* Hom(Gal(V/T), 𝓀[T]ˣ)` induced by the ramification pairing
(Kuhlmann, equation (7.15)). -/
noncomputable def ramificationPairingLeftHom :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
      ((IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
          ≃ₐ[ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
        (𝓀[ValuativeRel.inertiaField K (L := L)])ˣ) :=
  letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  { toFun := fun q ↦
      { toFun := fun σ ↦ ramificationPairingVEquiv (K := K) (L := L) σ q
        map_one' := by simp
        map_mul' := fun σ τ ↦ by simp }
    map_one' := MonoidHom.ext fun σ ↦ by simp
    map_mul' := fun q₁ q₂ ↦ MonoidHom.ext fun σ ↦ by simp }

@[simp]
theorem ramificationPairingLeftHom_apply
    (q :
      letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
      letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
      haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
        valuativeExtension_extendScalars _
      valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    (σ : IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :
    ramificationPairingLeftHom (K := K) (L := L) q σ =
      ramificationPairingVEquiv (K := K) (L := L) σ q :=
  rfl

private theorem ramificationPairingVEquiv_eq_one_iff
    (σ : IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))
    (q :
      letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
      letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
      haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
        valuativeExtension_extendScalars _
      valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    ramificationPairingVEquiv (K := K) (L := L) σ q = 1 ↔
      inertiaPairingHom _ _ ⟨σ, mem_inertiaGroup_of_eq_top
        (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) σ⟩ q = 1 := by
  let := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  let := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  have : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  let eRes := residueFieldInertiaEquivRamification (K := K) (L := L)
  change (Units.map eRes.symm.toRingHom.toMonoidHom)
    (inertiaPairingHom _ _ ⟨σ, _⟩ q) = 1 ↔ _
  constructor
  · intro h
    apply Units.ext
    apply eRes.symm.injective
    simpa [map_one] using congrArg Units.val h
  · intro h
    rw [h, map_one]

/-- **Kuhlmann, Lemma 7.24**: the homomorphism `ramificationPairingLeftHom` from `vV / vT` into
`Hom(Gal(V/T), 𝓀[T]ˣ)` is an embedding (injective). -/
theorem ramificationPairingLeftHom_injective :
    Function.Injective (ramificationPairingLeftHom (K := K) (L := L)) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  refine inertiaPairingHom_left_injective (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp' q fun σ ↦ ?_
  have h1 : ramificationPairingVEquiv (K := K) (L := L) σ q = 1 :=
    congrArg (fun f ↦ f σ) hq
  exact (ramificationPairingVEquiv_eq_one_iff (K := K) (L := L) σ q).mp h1

/-- **Kuhlmann, Corollary 7.25** (right faithfulness): if `1 ≠ σ ∈ Gal(V/T)`, then `(·, σ)'` is a
non-trivial character of `vV / vT`. -/
theorem ramificationPairing_faithful_right
    (σ : IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))
    (hσ : σ ≠ 1) :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    ∃ q : valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))),
      ramificationPairingVEquiv (K := K) (L := L) σ q ≠ 1 := by
  by_contra h
  push Not at h
  have heq : ramificationPairingVEquiv (K := K) (L := L) σ = 1 := MonoidHom.ext h
  exact hσ ((map_eq_one_iff _ (ramificationPairingVEquiv (K := K) (L := L)).injective).mp heq)

/-- **Kuhlmann, Corollary 7.25** (left faithfulness): if `1 ≠ α ∈ vV / vT`, then `(α, ·)'` is a
non-trivial character of `Gal(V/T)`. -/
theorem ramificationPairing_faithful_left
    (q :
      letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
      letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
      haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
        valuativeExtension_extendScalars _
      valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    (hq : q ≠ 1) :
    ∃ σ : IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)),
      ramificationPairingVEquiv (K := K) (L := L) σ q ≠ 1 := by
  by_contra h
  push Not at h
  have heq : ramificationPairingLeftHom (K := K) (L := L) q = 1 := MonoidHom.ext h
  exact hq ((map_eq_one_iff _ (ramificationPairingLeftHom_injective (K := K) (L := L))).mp heq)

end Lemma724AndCor725

end ValuativeExtension
