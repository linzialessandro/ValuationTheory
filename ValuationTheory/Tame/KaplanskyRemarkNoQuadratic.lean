/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkTwoClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# The `2`-closure has no extension of degree `2`

The compositum of all finite Galois `2`-extensions of the perfect closure of
`𝔽₄(t)` admits no field extension of degree `2`. This is the degree hypothesis
in the Kaplansky remark of Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma exists_algEquiv_apply_eq_of_aeval {α β : f4tAlgClosure}
    (hβ : aeval β (minpoly f4tPerfect α) = 0) :
    ∃ σ : f4tAlgClosure ≃ₐ[f4tPerfect] f4tAlgClosure, σ α = β := by
  have hα : IsIntegral f4tPerfect α := Algebra.IsIntegral.isIntegral α
  have hβroot : β ∈ (minpoly f4tPerfect α).aroots f4tAlgClosure :=
    mem_aroots.2 ⟨minpoly.ne_zero hα, hβ⟩
  let φ0 : f4tPerfect⟮α⟯ →ₐ[f4tPerfect] f4tAlgClosure :=
    (IntermediateField.algHomAdjoinIntegralEquiv f4tPerfect hα).symm ⟨β, hβroot⟩
  obtain ⟨φ, hφ⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := f4tPerfect) (L := f4tPerfect⟮α⟯) (M := f4tAlgClosure)
      (E := f4tAlgClosure) φ0
  have hbij : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hbij, ?_⟩
  have hgen :
      φ (IntermediateField.AdjoinSimple.gen f4tPerfect α) = β := by
    have hφ' : φ.domRestrict f4tPerfect⟮α⟯ = φ0 := hφ
    change φ.domRestrict f4tPerfect⟮α⟯
      (IntermediateField.AdjoinSimple.gen f4tPerfect α) = β
    rw [hφ']
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen
      f4tPerfect hα ⟨β, hβroot⟩
  simpa using hgen

lemma exists_poly_map_eq_of_coeff_mem
    {E : IntermediateField f4tPerfect f4tAlgClosure} {f : f4tAlgClosure[X]}
    (hf : ∀ n, f.coeff n ∈ E) :
    ∃ g : E[X], g.map (algebraMap E f4tAlgClosure) = f := by
  have hlifts : f ∈ lifts (algebraMap E f4tAlgClosure) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨f.coeff n, hf n⟩, rfl⟩
  exact (lifts_iff_set_range f).1 hlifts

lemma isGalois_adjoin_of_finrank_two
    {E : IntermediateField f4tPerfect f4tAlgClosure} {β : f4tAlgClosure}
    (hdeg : Module.finrank E E⟮β⟯ = 2) :
    IsGalois E E⟮β⟯ := by
  have : FiniteDimensional E E⟮β⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
  have : Algebra.IsQuadraticExtension E E⟮β⟯ := { finrank_eq_two' := hdeg }
  have : PerfectField E := Algebra.IsAlgebraic.perfectField f4tPerfect
  have : Algebra.IsSeparable E E⟮β⟯ :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  infer_instance

lemma isPGroup_gal_of_isGalois_pow
    {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    {A : IntermediateField F Ω} [FiniteDimensional F A] [IsGalois F A]
    {n : ℕ} (h : Module.finrank F A = 2 ^ n) :
    IsPGroup 2 (A ≃ₐ[F] A) := by
  refine (IsPGroup.iff_card (p := 2)).2 ⟨n, ?_⟩
  rw [IsGalois.card_aut_eq_finrank, h]

lemma isPGroup_gal_sup_of_isPGroup
    {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    {A B : IntermediateField F Ω}
    [FiniteDimensional F A] [FiniteDimensional F B]
    [IsGalois F A] [IsGalois F B]
    (hA : IsPGroup 2 (A ≃ₐ[F] A)) (hB : IsPGroup 2 (B ≃ₐ[F] B)) :
    IsPGroup 2
      ((A ⊔ B : IntermediateField F Ω) ≃ₐ[F]
        (A ⊔ B : IntermediateField F Ω)) := by
  have hinj := IntermediateField.restrictNormalHomSupProd_injective A B
  exact (isPGroup_prod hA hB).of_injective
    (IntermediateField.restrictNormalHomSupProd A B) hinj

lemma exists_pow_finrank_of_isPGroup_gal
    {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    {A : IntermediateField F Ω} [FiniteDimensional F A] [IsGalois F A]
    (h : IsPGroup 2 (A ≃ₐ[F] A)) :
    ∃ n, Module.finrank F A = 2 ^ n := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 h
  exact ⟨n, by rwa [← IsGalois.card_aut_eq_finrank]⟩

lemma isGalois_and_pow_finrank_finset_sup
    {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    {ι : Type*} (t : ι → IntermediateField F Ω) (s : Finset ι)
    (hgal : ∀ i ∈ s, IsGalois F (t i))
    (hfd : ∀ i ∈ s, FiniteDimensional F (t i))
    (hpow : ∀ i ∈ s, ∃ n, Module.finrank F (t i) = 2 ^ n) :
    IsGalois F ((⨆ i ∈ s, t i) : IntermediateField F Ω) ∧
      FiniteDimensional F ((⨆ i ∈ s, t i) : IntermediateField F Ω) ∧
      ∃ n, Module.finrank F ((⨆ i ∈ s, t i) : IntermediateField F Ω) =
        2 ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty :
        ((⨆ i ∈ (∅ : Finset ι), t i) : IntermediateField F Ω) = ⊥ := by
      simp
    rw [hempty]
    exact ⟨inferInstance, inferInstance, ⟨0, by simp⟩⟩
  | insert a s ha ih =>
    have hgal' : ∀ i ∈ s, IsGalois F (t i) :=
      fun i hi ↦ hgal i (Finset.mem_insert_of_mem hi)
    have hfd' : ∀ i ∈ s, FiniteDimensional F (t i) :=
      fun i hi ↦ hfd i (Finset.mem_insert_of_mem hi)
    have hpow' : ∀ i ∈ s, ∃ n, Module.finrank F (t i) = 2 ^ n :=
      fun i hi ↦ hpow i (Finset.mem_insert_of_mem hi)
    obtain ⟨hG, hF, n, hn⟩ := ih hgal' hfd' hpow'
    have := hgal a (Finset.mem_insert_self a s)
    have := hfd a (Finset.mem_insert_self a s)
    have := hG
    have := hF
    obtain ⟨m, hm⟩ := hpow a (Finset.mem_insert_self a s)
    rw [Finset.iSup_insert]
    refine ⟨inferInstance, inferInstance, ?_⟩
    have hpA : IsPGroup 2 (t a ≃ₐ[F] t a) :=
      isPGroup_gal_of_isGalois_pow hm
    have hpS : IsPGroup 2
        (((⨆ i ∈ s, t i) : IntermediateField F Ω) ≃ₐ[F]
          ((⨆ i ∈ s, t i) : IntermediateField F Ω)) :=
      isPGroup_gal_of_isGalois_pow hn
    exact exists_pow_finrank_of_isPGroup_gal
      (isPGroup_gal_sup_of_isPGroup hpA hpS)

lemma minpoly_natDegree_eq_two_of_coeff_mem
    {E : IntermediateField f4tPerfect f4tAlgClosure}
    {α : f4tAlgClosure} {m : twoClosure[X]}
    (hm : m = minpoly twoClosure α) (hdeg : m.natDegree = 2)
    (hcoeff : ∀ n, ((m.coeff n : twoClosure) : f4tAlgClosure) ∈ E)
    (hαE : α ∉ E) :
    (minpoly E α).natDegree = 2 := by
  let fΩ : f4tAlgClosure[X] := m.map (algebraMap twoClosure f4tAlgClosure)
  have hfcoeff : ∀ n, fΩ.coeff n ∈ E := by
    intro n
    simpa [fΩ, coeff_map] using hcoeff n
  obtain ⟨g, hg⟩ := exists_poly_map_eq_of_coeff_mem hfcoeff
  have hα0 : aeval α g = 0 := by
    have hf0 : aeval α fΩ = 0 := by
      simp [fΩ, hm]
    rwa [← hg, aeval_map_algebraMap] at hf0
  have hdvd : minpoly E α ∣ g := minpoly.dvd E α hα0
  have hg0 : g ≠ 0 := by
    intro hg0
    have hf0 : fΩ = 0 := by rw [← hg, hg0, Polynomial.map_zero]
    have hm0 : m = 0 :=
      (Polynomial.map_eq_zero_iff
        (algebraMap twoClosure f4tAlgClosure).injective).1 hf0
    exact minpoly.ne_zero
      (Algebra.IsIntegral.isIntegral (R := twoClosure) α) (hm ▸ hm0)
  have hgdeg : g.natDegree = 2 := by
    rw [← natDegree_map (algebraMap E f4tAlgClosure), hg, natDegree_map, hdeg]
  have hle : (minpoly E α).natDegree ≤ 2 :=
    (natDegree_le_of_dvd hdvd hg0).trans_eq hgdeg
  have hne1 : (minpoly E α).natDegree ≠ 1 := by
    intro h1
    have hbot : E⟮α⟯ = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.2
        (IntermediateField.mem_bot.2
          ((minpoly.natDegree_eq_one_iff).1 h1))
    have : α ∈ E := by
      have hmem : α ∈ (⊥ : IntermediateField E f4tAlgClosure) := by
        rw [← hbot]
        exact IntermediateField.mem_adjoin_simple_self E α
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hmem
      exact hy ▸ y.property
    exact hαE this
  have hpos : 0 < (minpoly E α).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  omega

lemma finrank_adjoin_eq_two_of_minpoly
    {E : IntermediateField f4tPerfect f4tAlgClosure} {β : f4tAlgClosure}
    (h : (minpoly E β).natDegree = 2) :
    Module.finrank E E⟮β⟯ = 2 := by
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), h]

lemma minpoly_natDegree_conj
    {E : IntermediateField f4tPerfect f4tAlgClosure} [Normal f4tPerfect E]
    {α β : f4tAlgClosure} {σ : f4tAlgClosure ≃ₐ[f4tPerfect] f4tAlgClosure}
    (hσ : σ α = β) :
    (minpoly E β).natDegree = (minpoly E α).natDegree := by
  have hmap : E.map σ.toAlgHom = E :=
    IntermediateField.normal_iff_forall_map_eq.1
      (inferInstance : Normal f4tPerfect E) σ.toAlgHom
  let τ : E ≃+* E :=
    { toFun := fun x ↦ ⟨σ x, by
        have hx : σ x ∈ E.map σ.toAlgHom :=
          (IntermediateField.mem_map _).2 ⟨x, x.property, rfl⟩
        rwa [hmap] at hx⟩
      invFun := fun x ↦ ⟨σ.symm x, by
        have hmap' : E.map σ.symm.toAlgHom = E :=
          IntermediateField.normal_iff_forall_map_eq.1
            (inferInstance : Normal f4tPerfect E) σ.symm.toAlgHom
        have hx : σ.symm x ∈ E.map σ.symm.toAlgHom :=
          (IntermediateField.mem_map _).2 ⟨x, x.property, rfl⟩
        rwa [hmap'] at hx⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _) }
  have hmapdeg :
      ((minpoly E α).map τ.toRingHom).natDegree =
        (minpoly E α).natDegree :=
    natDegree_map _
  have hroot : aeval β ((minpoly E α).map τ.toRingHom) = 0 := by
    have hcomp :
        (algebraMap E f4tAlgClosure).comp τ.toRingHom =
          (σ : f4tAlgClosure →+* f4tAlgClosure).comp
            (algebraMap E f4tAlgClosure) :=
      RingHom.ext fun _ ↦ rfl
    rw [← hσ, aeval_def, eval₂_map, hcomp]
    change eval₂ ((σ : f4tAlgClosure →+* f4tAlgClosure).comp
      (algebraMap E f4tAlgClosure))
      ((σ : f4tAlgClosure →+* f4tAlgClosure) α) (minpoly E α) = 0
    rw [← Polynomial.hom_eval₂ (p := minpoly E α)
      (f := algebraMap E f4tAlgClosure)
      (g := (σ : f4tAlgClosure →+* f4tAlgClosure)) α]
    simpa [aeval_def] using minpoly.aeval (A := E) α
  have hle : (minpoly E β).natDegree ≤ (minpoly E α).natDegree := by
    have hdvd : minpoly E β ∣ (minpoly E α).map τ.toRingHom :=
      minpoly.dvd E β hroot
    have hne : (minpoly E α).map τ.toRingHom ≠ 0 :=
      ((minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _).ne_zero
    exact (natDegree_le_of_dvd hdvd hne).trans_eq hmapdeg
  have hge : (minpoly E α).natDegree ≤ (minpoly E β).natDegree := by
    have hσ' : σ.symm β = α := by rw [← hσ, σ.symm_apply_apply]
    have hmap' : E.map σ.symm.toAlgHom = E :=
      IntermediateField.normal_iff_forall_map_eq.1
        (inferInstance : Normal f4tPerfect E) σ.symm.toAlgHom
    let τ' : E ≃+* E :=
      { toFun := fun x ↦ ⟨σ.symm x, by
          have hx : σ.symm x ∈ E.map σ.symm.toAlgHom :=
            (IntermediateField.mem_map _).2 ⟨x, x.property, rfl⟩
          rwa [hmap'] at hx⟩
        invFun := fun x ↦ ⟨σ x, by
          have hx : σ x ∈ E.map σ.toAlgHom :=
            (IntermediateField.mem_map _).2 ⟨x, x.property, rfl⟩
          rwa [hmap] at hx⟩
        left_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x)
        right_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ.symm _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add σ.symm _ _) }
    have hroot' : aeval α ((minpoly E β).map τ'.toRingHom) = 0 := by
      have hcomp :
          (algebraMap E f4tAlgClosure).comp τ'.toRingHom =
            (σ.symm : f4tAlgClosure →+* f4tAlgClosure).comp
              (algebraMap E f4tAlgClosure) :=
        RingHom.ext fun _ ↦ rfl
      rw [← hσ', aeval_def, eval₂_map, hcomp]
      change eval₂ ((σ.symm : f4tAlgClosure →+* f4tAlgClosure).comp
        (algebraMap E f4tAlgClosure))
        ((σ.symm : f4tAlgClosure →+* f4tAlgClosure) β)
        (minpoly E β) = 0
      rw [← Polynomial.hom_eval₂ (p := minpoly E β)
        (f := algebraMap E f4tAlgClosure)
        (g := (σ.symm : f4tAlgClosure →+* f4tAlgClosure)) β]
      simpa [aeval_def] using minpoly.aeval (A := E) β
    have hdvd : minpoly E α ∣ (minpoly E β).map τ'.toRingHom :=
      minpoly.dvd E α hroot'
    have hne : (minpoly E β).map τ'.toRingHom ≠ 0 :=
      ((minpoly.monic (Algebra.IsIntegral.isIntegral β)).map _).ne_zero
    exact (natDegree_le_of_dvd hdvd hne).trans_eq (natDegree_map _)
  exact le_antisymm hle hge

lemma not_mem_of_adjoin_finrank_two
    {M : IntermediateField twoClosure f4tAlgClosure}
    (hM : Module.finrank twoClosure M = 2) :
    ∃ α : f4tAlgClosure, α ∈ M ∧ α ∉ twoClosure := by
  by_contra h
  push Not at h
  have hbot : M = ⊥ := by
    ext x
    constructor
    · intro hx
      exact IntermediateField.mem_bot.2 ⟨⟨x, h x hx⟩, rfl⟩
    · intro hx
      exact (bot_le : (⊥ : IntermediateField twoClosure f4tAlgClosure) ≤ M) hx
  rw [hbot] at hM
  simp at hM

/-- No intermediate field of the algebraic closure has degree `2` over the
`2`-closure. (Kuhlmann, §13.11) -/
theorem twoClosure_no_intermediate_finrank_two
    (M : IntermediateField twoClosure f4tAlgClosure)
    [FiniteDimensional twoClosure M]
    (hM : Module.finrank twoClosure M = 2) : False := by
  classical
  obtain ⟨α, hαM, hαK⟩ := not_mem_of_adjoin_finrank_two hM
  have hαintK : IsIntegral twoClosure α := Algebra.IsIntegral.isIntegral α
  have hdegK : (minpoly twoClosure α).natDegree = 2 := by
    have hle : twoClosure⟮α⟯ ≤ M :=
      IntermediateField.adjoin_simple_le_iff.2 hαM
    have hdiv : Module.finrank twoClosure twoClosure⟮α⟯ ∣
        Module.finrank twoClosure M :=
      IntermediateField.finrank_dvd_of_le_right hle
    have hne1 : Module.finrank twoClosure twoClosure⟮α⟯ ≠ 1 := by
      intro h1
      have hbot : twoClosure⟮α⟯ = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 h1
      have : α ∈ twoClosure := by
        have hmem : α ∈ (⊥ : IntermediateField twoClosure f4tAlgClosure) := by
          rw [← hbot]
          exact IntermediateField.mem_adjoin_simple_self twoClosure α
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hmem
        exact hy ▸ y.property
      exact hαK this
    have hdvd2 : Module.finrank twoClosure twoClosure⟮α⟯ ∣ 2 := by
      rwa [hM] at hdiv
    have hfin2 : Module.finrank twoClosure twoClosure⟮α⟯ = 2 :=
      ((Nat.dvd_prime Nat.prime_two).1 hdvd2).resolve_left hne1
    rwa [IntermediateField.adjoin.finrank hαintK] at hfin2
  let coeffs : Finset f4tAlgClosure :=
    (Finset.range 3).image fun n ↦
      ((minpoly twoClosure α).coeff n : f4tAlgClosure)
  have hcoeffs : ∀ x ∈ coeffs, x ∈ twoClosure := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hx
    exact ((minpoly twoClosure α).coeff n).property
  obtain ⟨E, hE, hcoeffE⟩ := exists_twoExtension_of_finset hcoeffs
  have hαE : α ∉ E := fun h ↦ hαK (le_twoClosure_of_isTwoExtension hE h)
  have hcoeff :
      ∀ n, ((minpoly twoClosure α).coeff n : f4tAlgClosure) ∈ E := by
    intro n
    by_cases hn : n < 3
    · exact hcoeffE _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩)
    · have hzero : (minpoly twoClosure α).coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hzero]
  have hminE : (minpoly E α).natDegree = 2 :=
    minpoly_natDegree_eq_two_of_coeff_mem rfl hdegK hcoeff hαE
  have := hE.1
  have := hE.2.1
  let roots : Finset f4tAlgClosure :=
    ((minpoly f4tPerfect α).rootSet f4tAlgClosure).toFinset
  have hroot_deg : ∀ β ∈ roots, (minpoly E β).natDegree = 2 := by
    intro β hβ
    have hβroot : β ∈ (minpoly f4tPerfect α).rootSet f4tAlgClosure :=
      Set.mem_toFinset.1 hβ
    have haeval : aeval β (minpoly f4tPerfect α) = 0 :=
      (mem_rootSet.1 hβroot).2
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_aeval haeval
    have : Normal f4tPerfect E := hE.2.1.to_normal
    exact (minpoly_natDegree_conj hσ).trans hminE
  have hroot_fin : ∀ β ∈ roots, Module.finrank E E⟮β⟯ = 2 :=
    fun β hβ ↦ finrank_adjoin_eq_two_of_minpoly (hroot_deg β hβ)
  let t : f4tAlgClosure → IntermediateField E f4tAlgClosure := fun β ↦ E⟮β⟯
  have hgal : ∀ β ∈ roots, IsGalois E (t β) :=
    fun β hβ ↦ isGalois_adjoin_of_finrank_two (hroot_fin β hβ)
  have hfd : ∀ β ∈ roots, FiniteDimensional E (t β) := fun β _ ↦
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral β)
  have hpow : ∀ β ∈ roots, ∃ n, Module.finrank E (t β) = 2 ^ n :=
    fun β hβ ↦ ⟨1, by rw [hroot_fin β hβ, pow_one]⟩
  obtain ⟨hGsup, hFsup, k, hk⟩ :=
    isGalois_and_pow_finrank_finset_sup t roots hgal hfd hpow
  let N_E : IntermediateField E f4tAlgClosure := ⨆ β ∈ roots, t β
  let N : IntermediateField f4tPerfect f4tAlgClosure :=
    N_E.restrictScalars f4tPerfect
  let S : IntermediateField f4tPerfect f4tAlgClosure :=
    IntermediateField.adjoin f4tPerfect
      ((minpoly f4tPerfect α).rootSet f4tAlgClosure)
  have hsep : (minpoly f4tPerfect α).Separable :=
    PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral α))
  have hsplit : ((minpoly f4tPerfect α).map
      (algebraMap f4tPerfect f4tAlgClosure)).Splits :=
    IsAlgClosed.splits _
  have : (minpoly f4tPerfect α).IsSplittingField f4tPerfect S :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : IsGalois f4tPerfect S :=
    IsGalois.of_separable_splitting_field hsep
  have hN_eq : N = E ⊔ S := by
    apply le_antisymm
    · intro x hx
      have hxE : x ∈ N_E := (IntermediateField.mem_restrictScalars _).1 hx
      -- N_E is the compositum of the E⟮β⟯, each contained in E ⊔ S
      have hE_le : E ≤ E ⊔ S := le_sup_left
      let ES : IntermediateField E f4tAlgClosure :=
        IntermediateField.extendScalars (F := E) hE_le
      have hleES : N_E ≤ ES := by
        refine iSup_le fun β ↦ iSup_le fun hβ ↦ ?_
        refine IntermediateField.adjoin_simple_le_iff.2 ?_
        have hβroot : β ∈ (minpoly f4tPerfect α).rootSet f4tAlgClosure :=
          Set.mem_toFinset.1 hβ
        exact (IntermediateField.mem_extendScalars _).2
          ((le_sup_right : S ≤ E ⊔ S)
            (IntermediateField.subset_adjoin _ _ hβroot))
      exact (IntermediateField.mem_extendScalars _).1 (hleES hxE)
    · refine sup_le ?_ ?_
      · intro x hx
        exact (IntermediateField.mem_restrictScalars _).2
          (show x ∈ N_E from
            (bot_le : (⊥ : IntermediateField E f4tAlgClosure) ≤ N_E)
              (IntermediateField.mem_bot.2 ⟨⟨x, hx⟩, rfl⟩))
      · refine IntermediateField.adjoin_le_iff.2 ?_
        intro β hβ
        have hβfin : β ∈ roots := Set.mem_toFinset.2 hβ
        have : β ∈ t β := IntermediateField.mem_adjoin_simple_self E β
        have hβN : β ∈ N_E :=
          (le_iSup (fun i ↦ ⨆ (_ : i ∈ roots), t i) β)
            ((le_iSup (fun _ : β ∈ roots ↦ t β) hβfin) this)
        exact (IntermediateField.mem_restrictScalars _).2 hβN
  have : FiniteDimensional f4tPerfect N := by
    rw [hN_eq]
    infer_instance
  have : IsGalois f4tPerfect N := by
    rw [hN_eq]
    infer_instance
  have hfinN : ∃ n, Module.finrank f4tPerfect N = 2 ^ n := by
    have hmul := Module.finrank_mul_finrank f4tPerfect E N_E
    obtain ⟨a, ha⟩ :=
      (IsPGroup.iff_card (p := 2)).1 hE.2.2
    have hEfin : Module.finrank f4tPerfect E = 2 ^ a := by
      rwa [← IsGalois.card_aut_eq_finrank]
    refine ⟨a + k, ?_⟩
    have hcar : Module.finrank f4tPerfect N =
        Module.finrank f4tPerfect N_E := rfl
    -- Identify the P-dimension of N with that of N_E, then use the tower.
    have htower : Module.finrank f4tPerfect N_E =
        Module.finrank f4tPerfect E * Module.finrank E N_E := by
      exact (Module.finrank_mul_finrank f4tPerfect E N_E).symm
    rw [hcar, htower, hEfin, hk, ← pow_add]
  obtain ⟨n, hn⟩ := hfinN
  have htwo : IsTwoExtension N :=
    isTwoExtension_of_finiteDimensional_isGalois_card (by
      rw [IsGalois.card_aut_eq_finrank, hn])
  have hαN : α ∈ N := by
    have hαroot : α ∈ roots := by
      refine Set.mem_toFinset.2 ?_
      exact (mem_rootSet.2 ⟨minpoly.ne_zero
        (Algebra.IsIntegral.isIntegral α), minpoly.aeval _ _⟩)
    have : α ∈ t α := IntermediateField.mem_adjoin_simple_self E α
    have hαN_E : α ∈ N_E :=
      (le_iSup (fun i ↦ ⨆ (_ : i ∈ roots), t i) α)
        ((le_iSup (fun _ : α ∈ roots ↦ t α) hαroot) this)
    exact (IntermediateField.mem_restrictScalars _).2 hαN_E
  exact hαK (le_twoClosure_of_isTwoExtension htwo hαN)

/-- The `2`-closure admits no field extension of degree `2`.
(Kuhlmann, §13.11) -/
theorem twoClosure_no_finrank_two
    {L : Type} [Field L] [Algebra twoClosure L]
    [FiniteDimensional twoClosure L]
    (hL : Module.finrank twoClosure L = 2) : False := by
  have : Algebra.IsAlgebraic twoClosure L :=
    Algebra.IsAlgebraic.of_finite twoClosure L
  let φ : L →ₐ[twoClosure] f4tAlgClosure := IsAlgClosed.lift
  let M : IntermediateField twoClosure f4tAlgClosure := φ.fieldRange
  have hM : Module.finrank twoClosure M = 2 := by
    rw [← φ.equivFieldRange.toLinearEquiv.finrank_eq, hL]
  have : FiniteDimensional twoClosure M :=
    φ.equivFieldRange.toLinearEquiv.finiteDimensional
  exact twoClosure_no_intermediate_finrank_two M hM

end

end
