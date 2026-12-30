/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_6
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Standard valuation transcendence bases (Kuhlmann, §6.4 and §14.2)

This file develops the basic infrastructure for standard algebraically valuation
independent sets and standard valuation transcendence bases, toward
**Kuhlmann, Theorem 14.10** (inseparable defectlessness of a valued field
extension `F = K(T)` admitting a standard valuation transcendence basis `T`,
and of its henselization).

## Main definitions

* `ValuativeRel.ValuesRationallyIndependent`: a family `x : ι → F` whose values
  `v(x i)` are rationally independent over the value group of `K`.
* `ValuativeRel.IsStandardValuationIndependent`: a pair `(x, y)` of families
  forming a standard algebraically valuation independent set over `K`:
  the values of `x` are rationally independent over `vK`, and the elements of
  `y` have valuation `1` with residues algebraically independent over `𝓀[K]`.
* `ValuativeRel.IsStandardValuationTranscendenceBasis`: a standard algebraically
  valuation independent pair `(x, y)` such that `Sum.elim x y` is a
  transcendence basis of `F` over `K`.

## Main results

* `ValuativeRel.exists_max_val_aeval`: finite case of **Kuhlmann, Lemma 6.35**
  (first displayed formula): for a nonzero polynomial `f : MvPolynomial (ι ⊕ κ) K`,
  the valuation of `MvPolynomial.aeval (Sum.elim x y) f` is attained at a
  monomial term of maximal value.
* `ValuativeRel.valuation_aeval_eq_sup'`: the same formula expressed as a
  `Finset.sup'` over `f.support`.
* `ValuativeRel.algebraicIndependent_sum_elim`: finite case of
  **Kuhlmann, Lemma 6.30**: `Sum.elim x y` is algebraically independent over `K`.
* `ValuativeRel.linearIndependent_monomials`: the monomials
  `(∏ i, x i ^ a i) * (∏ j, y j ^ b j)` are `K`-linearly independent.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.4, Lemmas 6.30
  and 6.35, and §14.2, Theorem 14.10.
-/

@[expose] public section

open IsLocalRing ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Definitions

variable (K : Type u) {F : Type u} [Field K] [Field F] [Algebra K F]
  [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]

/-- A family `x : ι → F` has values rationally independent over the value group
of `K` if the only finitely supported integer exponent tuple `n : ι →₀ ℤ` with
`∏ i, valuation F (x i) ^ n i` in the image of `mapValueGroupWithZero K F` is
`n = 0` (Kuhlmann, §6.4). -/
def ValuesRationallyIndependent {ι : Type*} (x : ι → F) : Prop :=
  ∀ n : ι →₀ ℤ,
    (n.prod fun i k ↦ valuation F (x i) ^ k) ∈ Set.range (mapValueGroupWithZero K F) →
      n = 0

/-- A pair `(x, y)` forms a standard algebraically valuation independent set
over `K` if the values of `x` are rationally independent over the value group
of `K`, and every `y j` has valuation `1` with residues algebraically
independent over `𝓀[K]` (Kuhlmann, §6.4). -/
structure IsStandardValuationIndependent {ι κ : Type*} (x : ι → F) (y : κ → F) : Prop where
  /-- The values `valuation F (x i)` are rationally independent over `vK`. -/
  values_indep : ValuesRationallyIndependent K x
  /-- Every `y j` has valuation `1`. -/
  val_eq_one : ∀ j, valuation F (y j) = 1
  /-- The residues of `y j` are algebraically independent over `𝓀[K]`. -/
  residues_indep : AlgebraicIndependent 𝓀[K] (fun j ↦ residueOfValOne (val_eq_one j))

/-- A pair `(x, y)` is a standard valuation transcendence basis of `(F | K, v)`
if it is a standard algebraically valuation independent set and `Sum.elim x y`
is a transcendence basis of `F` over `K` (Kuhlmann, §6.4). -/
structure IsStandardValuationTranscendenceBasis {ι κ : Type*} (x : ι → F) (y : κ → F) : Prop
    extends IsStandardValuationIndependent K x y where
  /-- The combined family `Sum.elim x y` is a transcendence basis of `F` over `K`. -/
  isTranscendenceBasis : IsTranscendenceBasis K (Sum.elim x y)

end Definitions

section RationallyIndependent

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]

/-- Every element of a family with values rationally independent over `vK` is nonzero.
(Kuhlmann, Theorem 14.10) -/
theorem ValuesRationallyIndependent.ne_zero {ι : Type*} {x : ι → F}
    (hx : ValuesRationallyIndependent K x) (i : ι) : x i ≠ 0 := by
  intro h0
  have hmem : ((Finsupp.single i (1 : ℤ)).prod fun j k ↦ valuation F (x j) ^ k) ∈
      Set.range (mapValueGroupWithZero K F) := by
    refine ⟨0, ?_⟩
    rw [Finsupp.prod_single_index (zpow_zero _), zpow_one, h0, map_zero, map_zero]
  have hsingle := hx (Finsupp.single i (1 : ℤ)) hmem
  have h10 : (1 : ℤ) = 0 := by
    simpa using congrArg (fun f : ι →₀ ℤ ↦ f i) hsingle
  exact one_ne_zero h10

/-- Finite-index form of rational independence of values over `vK`. (Kuhlmann, Theorem 14.10) -/
theorem ValuesRationallyIndependent.eq_zero_of_prod_mem {ι : Type*} [Fintype ι] {x : ι → F}
    (hx : ValuesRationallyIndependent K x) (n : ι → ℤ)
    (hmem : (∏ i, valuation F (x i) ^ n i) ∈ Set.range (mapValueGroupWithZero K F)) :
    n = 0 := by
  let f : ι →₀ ℤ := Finsupp.onFinset Finset.univ n fun _ _ ↦ Finset.mem_univ _
  have hprod : (f.prod fun i k ↦ valuation F (x i) ^ k) = ∏ i, valuation F (x i) ^ n i := by
    rw [Finsupp.prod_onFinset _ _ _ _ fun i _ ↦ zpow_zero _]
  have hf0 : f = 0 := hx f (hprod.symm ▸ hmem)
  funext i
  have hi := congrArg (fun g : ι →₀ ℤ ↦ g i) hf0
  simpa [f] using hi

/-- Distinct exponent tuples in `x` yield monomials in distinct cosets of `v(Kˣ)`.
(Kuhlmann, Theorem 14.10) -/
theorem ValuesRationallyIndependent.val_mul_prod_ne {ι : Type*} [Fintype ι] {x : ι → F}
    (hx : ValuesRationallyIndependent K x) {a b : ι → ℕ} (hab : a ≠ b)
    {c d : K} (hc : c ≠ 0) :
    valuation F (algebraMap K F c * ∏ i, x i ^ a i) ≠
      valuation F (algebraMap K F d * ∏ i, x i ^ b i) := by
  intro heq
  have hvx (i : ι) : valuation F (x i) ≠ 0 :=
    (valuation F).ne_zero_iff.mpr (hx.ne_zero i)
  have hvc : valuation F (algebraMap K F c) ≠ 0 :=
    (valuation F).ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hc)
  have hvb : (∏ i, valuation F (x i) ^ b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (b i) (hvx i)
  have heq' : valuation F (algebraMap K F c) * (∏ i, valuation F (x i) ^ a i) =
      valuation F (algebraMap K F d) * (∏ i, valuation F (x i) ^ b i) := by
    simpa [map_mul, map_prod, map_pow] using heq
  have hmul : (∏ i, valuation F (x i) ^ ((a i : ℤ) - (b i : ℤ))) *
      (∏ i, valuation F (x i) ^ b i) = ∏ i, valuation F (x i) ^ a i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (valuation F (x i)) (b i), ← zpow_add₀ (hvx i),
      sub_add_cancel, zpow_natCast]
  have hprod_eq : (∏ i, valuation F (x i) ^ ((a i : ℤ) - (b i : ℤ))) =
      mapValueGroupWithZero K F (valuation K (d * c⁻¹)) := by
    rw [mapValueGroupWithZero_valuation, map_mul, map_inv₀, map_mul, map_inv₀]
    apply mul_right_cancel₀ hvb
    rw [hmul]
    apply mul_left_cancel₀ hvc
    calc valuation F (algebraMap K F c) * ∏ i, valuation F (x i) ^ a i
        _ = valuation F (algebraMap K F d) * ∏ i, valuation F (x i) ^ b i := heq'
        _ = valuation F (algebraMap K F c) *
              (valuation F (algebraMap K F d) * (valuation F (algebraMap K F c))⁻¹ *
                ∏ i, valuation F (x i) ^ b i) := by
            symm
            rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ hvc, mul_one]
  have hzero : (fun i ↦ (a i : ℤ) - (b i : ℤ)) = 0 :=
    hx.eq_zero_of_prod_mem _ ⟨valuation K (d * c⁻¹), hprod_eq.symm⟩
  apply hab
  funext i
  have hi : (a i : ℤ) - (b i : ℤ) = 0 := congrFun hzero i
  omega

end RationallyIndependent

section FiniteCase

/-- A nonzero multivariate polynomial has nonempty support. (Kuhlmann, Theorem 14.10) -/
theorem mvPolynomial_support_nonempty {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    (hf : f ≠ 0) : f.support.Nonempty := by
  by_contra h
  exact hf (MvPolynomial.ext f 0 fun d ↦ by
    have hd : d ∉ f.support := fun hmem ↦ h ⟨d, hmem⟩
    simpa [MvPolynomial.notMem_support_iff] using hd)

/-- Monomials in an algebraically independent family are linearly independent. -/
private lemma linearIndependent_prod_pow_of_algebraicIndependent
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {κ : Type*} [Fintype κ] {r : κ → A} (hr : AlgebraicIndependent R r) :
    LinearIndependent R (fun b : κ → ℕ ↦ ∏ j, r j ^ b j) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b hb
  let toFinsupp : (κ → ℕ) → (κ →₀ ℕ) :=
    fun e ↦ Finsupp.onFinset Finset.univ e fun _ _ ↦ Finset.mem_univ _
  have hto_inj : Function.Injective toFinsupp := fun e₁ e₂ h ↦ by
    funext j
    simpa [toFinsupp] using congrArg (fun f : κ →₀ ℕ ↦ f j) h
  let p : MvPolynomial κ R := ∑ e ∈ s, MvPolynomial.monomial (toFinsupp e) (g e)
  have hp_eval : MvPolynomial.aeval r p = 0 := by
    rw [map_sum]
    have hterm (e : κ → ℕ) :
        MvPolynomial.aeval r (MvPolynomial.monomial (toFinsupp e) (g e)) =
          g e • ∏ j, r j ^ e j := by
      rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
      congr 1
      rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ pow_zero _]
    simp_rw [hterm]
    exact hg
  have hp0 : p = 0 := hr.eq_zero_of_aeval_eq_zero p hp_eval
  have hcoeff : p.coeff (toFinsupp b) = 0 := by
    rw [hp0]
    simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hsum_eq : (∑ e ∈ s, (MvPolynomial.monomial (toFinsupp e) (g e)).coeff (toFinsupp b)) =
      g b := by
    rw [Finset.sum_eq_single b]
    · simp [MvPolynomial.coeff_monomial]
    · intro e _ heb
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ heb (hto_inj h))]
    · intro hnb
      exact (hnb hb).elim
  rw [hsum_eq] at hcoeff
  exact hcoeff

/-- Finitely supported monomials in an algebraically independent family are
linearly independent. -/
private lemma linearIndependent_finsupp_prod_pow_of_algebraicIndependent
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {κ : Type*} {r : κ → A} (hr : AlgebraicIndependent R r) :
    LinearIndependent R (fun b : κ →₀ ℕ ↦ b.prod fun j n ↦ r j ^ n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b hb
  let p : MvPolynomial κ R := ∑ e ∈ s, MvPolynomial.monomial e (g e)
  have hp_eval : MvPolynomial.aeval r p = 0 := by
    rw [map_sum]
    have hterm (e : κ →₀ ℕ) :
        MvPolynomial.aeval r (MvPolynomial.monomial e (g e)) =
          g e • e.prod fun j n ↦ r j ^ n := by
      rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
    simp_rw [hterm]
    exact hg
  have hp0 : p = 0 := hr.eq_zero_of_aeval_eq_zero p hp_eval
  have hcoeff : p.coeff b = 0 := by
    rw [hp0]
    simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hsum_eq : (∑ e ∈ s, (MvPolynomial.monomial e (g e)).coeff b) = g b := by
    rw [Finset.sum_eq_single b]
    · simp [MvPolynomial.coeff_monomial]
    · intro e _ heb
      rw [MvPolynomial.coeff_monomial, ite_eq_right heb]
    · intro hnb
      exact (hnb hb).elim
  rw [hsum_eq] at hcoeff
  exact hcoeff

/-- The residue of a product of powers of valuation-one elements is the product
of powers of their residues. -/
private lemma residueOfValOne_prod_pow {F : Type u} [Field F] [ValuativeRel F]
    {κ : Type*} [Fintype κ] {y : κ → F} (hy : ∀ j, valuation F (y j) = 1)
    (b : κ → ℕ) (hb : valuation F (∏ j, y j ^ b j) = 1) :
    residueOfValOne hb = ∏ j, residueOfValOne (hy j) ^ b j := by
  have hcoe : (⟨∏ j, y j ^ b j, hb.le⟩ : 𝒪[F]) =
      ∏ j, (⟨y j, (hy j).le⟩ : 𝒪[F]) ^ b j := by
    apply Subtype.ext
    symm
    rw [← Subring.coe_subtype, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, Subring.coe_subtype]
  simp only [residueOfValOne, hcoe, map_prod, map_pow]

/-- The residue of a finitely supported product of powers of valuation-one
elements is the corresponding product of residues. -/
private lemma residueOfValOne_finsupp_prod_pow {F : Type u} [Field F] [ValuativeRel F]
    {κ : Type*} {y : κ → F} (hy : ∀ j, valuation F (y j) = 1)
    (b : κ →₀ ℕ) (hb : valuation F (b.prod fun j n ↦ y j ^ n) = 1) :
    residueOfValOne hb = b.prod fun j n ↦ residueOfValOne (hy j) ^ n := by
  have hcoe : (⟨b.prod fun j n ↦ y j ^ n, hb.le⟩ : 𝒪[F]) =
      b.prod fun j n ↦ (⟨y j, (hy j).le⟩ : 𝒪[F]) ^ n := by
    apply Subtype.ext
    simp only [Finsupp.prod]
    rw [← Subring.coe_subtype, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, Subring.coe_subtype]
  simp only [residueOfValOne]
  rw [hcoe]
  change IsLocalRing.residue 𝒪[F] (∏ j ∈ b.support, (⟨y j, (hy j).le⟩ : 𝒪[F]) ^ b j) =
    ∏ j ∈ b.support, residueOfValOne (hy j) ^ b j
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow]
  rfl

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]

/-- Finite case of **Kuhlmann, Lemma 6.35** (first displayed formula): for a
standard algebraically valuation independent pair `(x, y)` and a nonzero
polynomial `f : MvPolynomial (ι ⊕ κ) K`, the valuation of
`MvPolynomial.aeval (Sum.elim x y) f` is attained at a monomial term of maximal
value in `f.support`. -/
theorem exists_max_val_aeval {ι κ : Type*} [Fintype ι]
    {x : ι → F} {y : κ → F} (hstd : IsStandardValuationIndependent K x y)
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ≠ 0) :
    ∃ d₀ ∈ f.support,
      valuation F (MvPolynomial.aeval (Sum.elim x y) f) =
        valuation F (algebraMap K F (f.coeff d₀)) *
          ∏ i, valuation F (x i) ^ d₀ (Sum.inl i) ∧
      ∀ d ∈ f.support,
        valuation F (algebraMap K F (f.coeff d)) *
          ∏ i, valuation F (x i) ^ d (Sum.inl i) ≤
        valuation F (algebraMap K F (f.coeff d₀)) *
          ∏ i, valuation F (x i) ^ d₀ (Sum.inl i) := by
  classical
  let left (d : (ι ⊕ κ) →₀ ℕ) : ι → ℕ := fun i ↦ d (Sum.inl i)
  let right (d : (ι ⊕ κ) →₀ ℕ) : κ →₀ ℕ :=
    d.comapDomain Sum.inr Sum.inr_injective.injOn
  let sI : Finset (ι → ℕ) := f.support.image left
  let sJ : Finset (κ →₀ ℕ) := f.support.image right
  let leftFinsupp (a : ι → ℕ) : ι →₀ ℕ :=
    Finsupp.onFinset Finset.univ a fun _ _ ↦ Finset.mem_univ _
  let combine : sI × sJ → ((ι ⊕ κ) →₀ ℕ) := fun p ↦
    (leftFinsupp p.1.1).mapDomain Sum.inl + p.2.1.mapDomain Sum.inr
  have hcomb_inl (p : sI × sJ) (i : ι) : combine p (Sum.inl i) = p.1.1 i := by
    simp [combine, leftFinsupp, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inr) (x := p.2.1) (a := Sum.inl i)
        (by rintro ⟨j, hj⟩; cases hj)]
  have hcomb_inr (p : sI × sJ) (j : κ) : combine p (Sum.inr j) = p.2.1 j := by
    simp [combine, leftFinsupp, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inl) (x := leftFinsupp p.1.1)
        (a := Sum.inr j) (by rintro ⟨i, hi⟩; cases hi)]
  have hcomb_inj : Function.Injective combine := by
    intro p q h
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (Subtype.ext (Finsupp.ext fun j ↦ ?_))
    · simpa [hcomb_inl] using congrArg (fun d : (ι ⊕ κ) →₀ ℕ ↦ d (Sum.inl i)) h
    · simpa [hcomb_inr] using congrArg (fun d : (ι ⊕ κ) →₀ ℕ ↦ d (Sum.inr j)) h
  let ofMem (d : (ι ⊕ κ) →₀ ℕ) (hd : d ∈ f.support) : sI × sJ :=
    (⟨left d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩,
     ⟨right d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
  have hcomb_ofMem (d : (ι ⊕ κ) →₀ ℕ) (hd : d ∈ f.support) :
      combine (ofMem d hd) = d := by
    ext k
    cases k with
    | inl i => simp [ofMem, hcomb_inl, left]
    | inr j => simp [ofMem, hcomb_inr, right]
  let z : sI → F := fun a ↦ ∏ i, x i ^ a.1 i
  let u : sJ → F := fun b ↦ b.1.prod fun j n ↦ y j ^ n
  let c : sI × sJ → K := fun p ↦ f.coeff (combine p)
  have hz_nz : ∀ a : sI, z a ≠ 0 := fun a ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a.1 i) (hstd.values_indep.ne_zero i)
  have hz_dist : ∀ a a' : sI, a ≠ a' → ∀ r s : K, r ≠ 0 → s ≠ 0 →
      valuation F (algebraMap K F r * z a) ≠ valuation F (algebraMap K F s * z a') := by
    intro a a' haa' r s hr _
    exact hstd.values_indep.val_mul_prod_ne (fun h ↦ haa' (Subtype.ext h)) hr
  have hu : ∀ b : sJ, valuation F (u b) = 1 := fun b ↦ by
    simp only [u, Finsupp.prod, map_prod, map_pow, hstd.val_eq_one, one_pow,
      Finset.prod_const_one]
  have hindep : LinearIndependent 𝓀[K] (fun b : sJ ↦ residueOfValOne (hu b)) := by
    have hli := (linearIndependent_finsupp_prod_pow_of_algebraicIndependent
      hstd.residues_indep).comp (Subtype.val : sJ → κ →₀ ℕ) Subtype.val_injective
    have heq : (fun b : sJ ↦ residueOfValOne (hu b)) =
        (fun b : κ →₀ ℕ ↦ b.prod fun j n ↦ residueOfValOne (hstd.val_eq_one j) ^ n) ∘
          (Subtype.val : sJ → κ →₀ ℕ) := by
      funext b
      exact residueOfValOne_finsupp_prod_pow hstd.val_eq_one b.1 (hu b)
    rwa [heq]
  obtain ⟨d₁, hd₁⟩ := mvPolynomial_support_nonempty hf
  have hc : ∃ p : sI × sJ, c p ≠ 0 := by
    refine ⟨ofMem d₁ hd₁, ?_⟩
    rw [show c (ofMem d₁ hd₁) = f.coeff d₁ by simp [c, hcomb_ofMem d₁ hd₁]]
    exact MvPolynomial.mem_support_iff.mp hd₁
  obtain ⟨p₀, hp₀_nz, hp₀_eq, hp₀_le⟩ :=
    exists_max_val_mul z u hz_nz hz_dist hu hindep c hc
  have hprod (d : (ι ⊕ κ) →₀ ℕ) :
      d.prod (fun k n ↦ Sum.elim x y k ^ n) =
        (∏ i, x i ^ d (Sum.inl i)) * (right d).prod fun j n ↦ y j ^ n := by
    have hd : d = (leftFinsupp (left d)).mapDomain Sum.inl +
        (right d).mapDomain Sum.inr := by
      ext k
      cases k with
      | inl i =>
        simp [left, leftFinsupp, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range (f := Sum.inr) (x := right d) (a := Sum.inl i)
            (by rintro ⟨j, hj⟩; cases hj)]
      | inr j =>
        simp [right, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range (f := Sum.inl) (x := leftFinsupp (left d))
            (a := Sum.inr j) (by rintro ⟨i, hi⟩; cases hi)]
    conv_lhs => rw [hd]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
      Finsupp.prod_mapDomain_index_inj Sum.inr_injective, Finsupp.prod_fintype]
    · simp [left, leftFinsupp]
    · intro; exact pow_zero _
  have hsum : (∑ p : sI × sJ, algebraMap K F (c p) * (z p.1 * u p.2)) =
      MvPolynomial.aeval (Sum.elim x y) f := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    have hsub : f.support ⊆ Finset.univ.image combine := fun d hd ↦
      Finset.mem_image.mpr ⟨ofMem d hd, Finset.mem_univ _, hcomb_ofMem d hd⟩
    have hterm (p : sI × sJ) :
        algebraMap K F (c p) * (z p.1 * u p.2) =
          algebraMap K F (f.coeff (combine p)) *
            (combine p).prod fun k n ↦ Sum.elim x y k ^ n := by
      have hz : z p.1 = ∏ i, x i ^ (combine p) (Sum.inl i) := by
        simp [z, hcomb_inl]
      have hu' : u p.2 = (right (combine p)).prod fun j n ↦ y j ^ n := by
        have hre : p.2.1 = right (combine p) := by
          ext j
          simp [right, hcomb_inr]
        change p.2.1.prod (fun j n ↦ y j ^ n) = _
        rw [hre]
      rw [hz, hu', hprod]
    have hsupp_prod (d : (ι ⊕ κ) →₀ ℕ) :
        (∏ i ∈ d.support, Sum.elim x y i ^ d i) =
          d.prod fun k n ↦ Sum.elim x y k ^ n :=
      rfl
    calc (∑ p : sI × sJ, algebraMap K F (c p) * (z p.1 * u p.2))
        _ = ∑ p : sI × sJ, algebraMap K F (f.coeff (combine p)) *
              (combine p).prod fun k n ↦ Sum.elim x y k ^ n :=
            Finset.sum_congr rfl fun p _ ↦ hterm p
        _ = ∑ d ∈ Finset.univ.image combine,
              algebraMap K F (f.coeff d) * d.prod fun k n ↦ Sum.elim x y k ^ n := by
            rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ hcomb_inj h]
        _ = ∑ d ∈ f.support,
              algebraMap K F (f.coeff d) * d.prod fun k n ↦ Sum.elim x y k ^ n := by
            symm
            refine Finset.sum_subset hsub fun d _ hd ↦ ?_
            rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
        _ = ∑ d ∈ f.support,
              algebraMap K F (f.coeff d) * ∏ i ∈ d.support, Sum.elim x y i ^ d i := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [hsupp_prod]
  have hval_term (p : sI × sJ) :
      valuation F (algebraMap K F (c p) * (z p.1 * u p.2)) =
        valuation F (algebraMap K F (f.coeff (combine p))) *
          ∏ i, valuation F (x i) ^ (combine p) (Sum.inl i) := by
    rw [map_mul, map_mul, hu p.2, mul_one]
    simp [c, z, map_prod, map_pow, hcomb_inl]
  refine ⟨combine p₀, MvPolynomial.mem_support_iff.mpr hp₀_nz, ?_, ?_⟩
  · rw [← hsum, hp₀_eq, hval_term p₀]
  · intro d hd
    have hle := hp₀_le (ofMem d hd)
    rw [hval_term (ofMem d hd), hval_term p₀, hcomb_ofMem d hd] at hle
    exact hle

/-- Finite case of **Kuhlmann, Lemma 6.35** (first displayed formula), stated
using `Finset.sup'` over `f.support`. -/
theorem valuation_aeval_eq_sup' {ι κ : Type*} [Fintype ι]
    {x : ι → F} {y : κ → F} (hstd : IsStandardValuationIndependent K x y)
    {f : MvPolynomial (ι ⊕ κ) K} (hf : f ≠ 0) :
    valuation F (MvPolynomial.aeval (Sum.elim x y) f) =
      f.support.sup' (mvPolynomial_support_nonempty hf) fun d ↦
        valuation F (algebraMap K F (f.coeff d)) *
          ∏ i, valuation F (x i) ^ d (Sum.inl i) := by
  obtain ⟨d₀, hd₀, heq, hle⟩ := exists_max_val_aeval hstd hf
  rw [heq]
  exact le_antisymm
    (Finset.le_sup' (fun d ↦ valuation F (algebraMap K F (f.coeff d)) *
      ∏ i, valuation F (x i) ^ d (Sum.inl i)) hd₀)
    (Finset.sup'_le _ _ hle)

/-- Finite case of **Kuhlmann, Lemma 6.30**: if `(x, y)` is a standard
algebraically valuation independent pair over `K`, then `Sum.elim x y` is
algebraically independent over `K`. -/
theorem algebraicIndependent_sum_elim {ι κ : Type*}
    {x : ι → F} {y : κ → F} (hstd : IsStandardValuationIndependent K x y) :
    AlgebraicIndependent K (Sum.elim x y) := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  by_contra hf0
  let used : Finset ι :=
    f.support.biUnion fun d ↦ d.support.preimage Sum.inl Sum.inl_injective.injOn
  let x' : used → F := fun i ↦ x i.1
  let ικ : Type _ := used ⊕ κ
  let emb : ικ → ι ⊕ κ := Sum.map Subtype.val id
  have hemb : Function.Injective emb :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have hsupp (d : (ι ⊕ κ) →₀ ℕ) (hd : d ∈ f.support) :
      ∀ k ∈ d.support, k ∈ Set.range emb := by
    intro k hk
    cases k with
    | inl i =>
      refine ⟨Sum.inl ⟨i, ?_⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_preimage.mpr hk⟩
    | inr j => exact ⟨Sum.inr j, rfl⟩
  let restrict (d : (ι ⊕ κ) →₀ ℕ) (hd : d ∈ f.support) : ικ →₀ ℕ :=
    d.comapDomain emb (hemb.injOn)
  have hmap (d : (ι ⊕ κ) →₀ ℕ) (hd : d ∈ f.support) :
      (restrict d hd).mapDomain emb = d :=
    Finsupp.mapDomain_comapDomain emb hemb d (hsupp d hd)
  let f' : MvPolynomial ικ K :=
    ∑ d ∈ f.support.attach, MvPolynomial.monomial (restrict d.1 d.2) (f.coeff d.1)
  have hf' : f' ≠ 0 := by
    obtain ⟨d, hd⟩ := mvPolynomial_support_nonempty hf0
    intro h0
    have : f'.coeff (restrict d hd) = 0 := by simp [h0]
    have hsum : f'.coeff (restrict d hd) = f.coeff d := by
      simp only [f', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro e _ hne
        refine ite_eq_right fun heq ↦ hne ?_
        apply Subtype.ext
        have hmap_eq := congrArg (Finsupp.mapDomain emb) heq
        simpa [hmap] using hmap_eq
      · intro hnot
        exact (hnot (Finset.mem_attach _ _)).elim
    exact (MvPolynomial.mem_support_iff.mp hd) (hsum ▸ this)
  have hstd' : IsStandardValuationIndependent K x' y :=
    { values_indep := fun n hn ↦ by
        let nι : ι →₀ ℤ := n.mapDomain Subtype.val
        have : (nι.prod fun i k ↦ valuation F (x i) ^ k) =
            n.prod fun i k ↦ valuation F (x' i) ^ k := by
          rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
        exact Finsupp.mapDomain_injective Subtype.val_injective (hstd.values_indep nι (this ▸ hn))
      val_eq_one := hstd.val_eq_one
      residues_indep := hstd.residues_indep }
  have haeval : MvPolynomial.aeval (Sum.elim x' y) f' =
      MvPolynomial.aeval (Sum.elim x y) f := by
    simp only [f', map_sum]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_bij (fun d _ ↦ d.1) ?_ ?_ ?_ ?_
    · intro d _; exact d.2
    · intro d₁ _ d₂ _ h; exact Subtype.ext h
    · intro d hd; exact ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩
    · intro d _
      rw [MvPolynomial.aeval_monomial]
      congr 1
      change (restrict d.1 d.2).prod (fun k n ↦ Sum.elim x' y k ^ n) =
        ∏ i ∈ d.1.support, Sum.elim x y i ^ d.1 i
      have hprod' :
          (restrict d.1 d.2).prod (fun k n ↦ Sum.elim x' y k ^ n) =
            ((restrict d.1 d.2).mapDomain emb).prod
              (fun k n ↦ Sum.elim x y k ^ n) := by
        rw [Finsupp.prod_mapDomain_index_inj hemb]
        refine Finsupp.prod_congr fun k _ ↦ ?_
        cases k <;> rfl
      rw [hprod', hmap d.1 d.2]
      rfl
  have := exists_max_val_aeval (ι := used) hstd' hf'
  obtain ⟨d₀, hd₀, heq, -⟩ := this
  have h0 : MvPolynomial.aeval (Sum.elim x' y) f' = 0 := by
    rw [haeval, hf]
  rw [h0, map_zero] at heq
  have hc0 : valuation F (algebraMap K F (f'.coeff d₀)) ≠ 0 :=
    (valuation F).ne_zero_iff.mpr
      ((map_ne_zero_iff _ (algebraMap K F).injective).mpr
        (MvPolynomial.mem_support_iff.mp hd₀))
  have hx0 : (∏ i, valuation F (x' i) ^ d₀ (Sum.inl i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ ((valuation F).ne_zero_iff.mpr (hstd'.values_indep.ne_zero i))
  exact mul_ne_zero hc0 hx0 heq.symm

/-- The monomials `(∏ i, x i ^ a i) * (∏ j, y j ^ b j)` of a finite standard
algebraically valuation independent pair `(x, y)` are `K`-linearly
independent. (Kuhlmann, Theorem 14.10) -/
theorem linearIndependent_monomials {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → F} {y : κ → F} (hstd : IsStandardValuationIndependent K x y) :
    LinearIndependent K (fun p : (ι → ℕ) × (κ → ℕ) ↦
      (∏ i, x i ^ p.1 i) * (∏ j, y j ^ p.2 j)) := by
  have hli := (linearIndependent_prod_pow_of_algebraicIndependent
    (algebraicIndependent_sum_elim hstd)).comp
    (fun p : (ι → ℕ) × (κ → ℕ) ↦ Sum.elim p.1 p.2)
    (fun p q h ↦ Prod.ext
      (funext fun i ↦ congrFun h (Sum.inl i))
      (funext fun j ↦ congrFun h (Sum.inr j)))
  have heq : (fun p : (ι → ℕ) × (κ → ℕ) ↦
      (∏ i, x i ^ p.1 i) * (∏ j, y j ^ p.2 j)) =
      (fun e : ι ⊕ κ → ℕ ↦ ∏ k, Sum.elim x y k ^ e k) ∘
        (fun p : (ι → ℕ) × (κ → ℕ) ↦ Sum.elim p.1 p.2) := by
    funext p
    simp only [Function.comp_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rwa [heq]

end FiniteCase

end ValuativeRel

end
