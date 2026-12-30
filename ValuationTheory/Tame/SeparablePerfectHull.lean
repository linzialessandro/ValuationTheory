/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_5
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Separability and the perfect hull (Kuhlmann, §6.7)

Mac Lane's criterion says that an extension `L / K` of characteristic `p > 0` is
separable when the image of `K` in `L` and `L^p` are linearly disjoint over `K^p`.
Kuhlmann records the equivalent formulation that `L / K` is linearly disjoint from
the perfect hull `K^{1/p^∞} / K`. The paragraph preceding Lemma 6.65 notes that
this does not depend on the embedding, because `K^{1/p^∞}` has a unique embedding
in `L^{1/p^∞}`. Lemma 6.65 itself characterizes valuation separability.

The ambient field is an arbitrary perfect extension `Ω` of `L`. Algebraic
closures and perfect closures are perfect, so the criterion applies to every
field extension, algebraic or not.

## Main results

* `ValuativeRel.pthRootLevel`: the intermediate field `K^{1/p^n}` inside `Ω`.
* `ValuativeRel.isSeparableExtension_iff_linearDisjoint_pthRootLevel_one`:
  Mac Lane's criterion is equivalent to linear disjointness from `K^{1/p}`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.7, p. 168,
  paragraph preceding Lemma 6.65.
-/

@[expose] public section

universe u v w

namespace ValuativeRel

variable {K : Type u} {L : Type v} {Ω : Type w}
  [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω]
  [IsScalarTower K L Ω] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The image of `L` as an intermediate field of `Ω / K`. (Kuhlmann, Lemma 6.65) -/
noncomputable def extensionImage : IntermediateField K Ω :=
  (IsScalarTower.toAlgHom K L Ω).fieldRange

/-- The field `K^{1/p^n}` of `p^n`-th roots of elements of `K`, inside `Ω`.
(Kuhlmann, Lemma 6.65) -/
noncomputable def pthRootLevel (n : ℕ) : IntermediateField K Ω :=
  haveI : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap K Ω).injective p
  { carrier := { x | x ^ p ^ n ∈ (algebraMap K Ω).range }
    mul_mem' := by
      intro x y hx hy
      change (x * y) ^ p ^ n ∈ (algebraMap K Ω).range
      rw [mul_pow]
      exact mul_mem hx hy
    one_mem' := by
      change (1 : Ω) ^ p ^ n ∈ (algebraMap K Ω).range
      simp
    add_mem' := by
      intro x y hx hy
      change (x + y) ^ p ^ n ∈ (algebraMap K Ω).range
      rw [add_pow_char_pow]
      exact add_mem hx hy
    zero_mem' := by
      change (0 : Ω) ^ p ^ n ∈ (algebraMap K Ω).range
      simp [zero_pow (pow_ne_zero n (Nat.Prime.ne_zero (Fact.out : p.Prime)))]
    algebraMap_mem' := by
      intro r
      change (algebraMap K Ω r) ^ p ^ n ∈ (algebraMap K Ω).range
      rw [← map_pow]
      exact ⟨r ^ p ^ n, rfl⟩
    inv_mem' := by
      intro x hx
      change x⁻¹ ^ p ^ n ∈ (algebraMap K Ω).range
      obtain ⟨a, ha⟩ := hx
      refine ⟨a⁻¹, ?_⟩
      rw [inv_pow, ← ha, map_inv₀] }

variable {n : ℕ} {x : Ω}

/-- Membership in `K^{1/p^n}`. (Kuhlmann, Lemma 6.65) -/
theorem mem_pthRootLevel :
    x ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) n ↔
      x ^ p ^ n ∈ (algebraMap K Ω).range :=
  Iff.rfl

/-- `K^{1/p^0}` is the image of `K` in `Ω`. (Kuhlmann, Lemma 6.65) -/
theorem pthRootLevel_zero :
    pthRootLevel (K := K) (Ω := Ω) (p := p) 0 =
      (⊥ : IntermediateField K Ω) := by
  ext y
  simp [mem_pthRootLevel, IntermediateField.mem_bot]

/-- The levels `K^{1/p^n}` increase with `n`. (Kuhlmann, Lemma 6.65) -/
theorem pthRootLevel_mono {m : ℕ} (h : n ≤ m) :
    pthRootLevel (K := K) (Ω := Ω) (p := p) n ≤
      pthRootLevel (K := K) (Ω := Ω) (p := p) m := by
  intro y hy
  obtain ⟨k, hk⟩ := hy
  refine ⟨k ^ p ^ (m - n), ?_⟩
  have : y ^ p ^ m = (y ^ p ^ n) ^ p ^ (m - n) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h]
  rw [this, ← hk, ← map_pow]

/-- Every level `K^{1/p^n}` is contained in the perfect hull of `K` in `Ω`.
(Kuhlmann, Lemma 6.65) -/
theorem pthRootLevel_le_perfectClosure (n : ℕ) :
    pthRootLevel (K := K) (Ω := Ω) (p := p) n ≤ perfectClosure K Ω := by
  intro y hy
  exact (mem_perfectClosure_iff_pow_mem p).mpr ⟨n, hy⟩

/-- Every element of the perfect hull of `K` lies in some level `K^{1/p^n}`.
(Kuhlmann, Lemma 6.65) -/
theorem exists_mem_pthRootLevel_of_mem_perfectClosure
    (hx : x ∈ perfectClosure K Ω) :
    ∃ n, x ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) n :=
  (mem_perfectClosure_iff_pow_mem p).mp hx

/-- An element of `K^{1/p^n}` is integral over `K`. (Kuhlmann, Lemma 6.65) -/
theorem isIntegral_of_mem_pthRootLevel
    (hx : x ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) n) :
    IsIntegral K x := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨Polynomial.X ^ p ^ n - Polynomial.C a,
    Polynomial.monic_X_pow_sub_C a (pow_ne_zero n (Nat.Prime.ne_zero Fact.out)), ?_⟩
  simp [ha]

/-- `K^{1/p^n} / K` is algebraic. (Kuhlmann, Lemma 6.65) -/
theorem isAlgebraic_pthRootLevel (n : ℕ) :
    Algebra.IsAlgebraic K (pthRootLevel (K := K) (Ω := Ω) (p := p) n) :=
  ⟨fun x ↦ by
    have hx := (isIntegral_of_mem_pthRootLevel (x := (x : Ω)) x.property).isAlgebraic
    rwa [← IntermediateField.isAlgebraic_iff] at hx⟩

section PerfectAmbient

variable [PerfectField Ω]

private theorem charP_omega {K : Type u} {Ω : Type w} [Field K] [Field Ω]
    [Algebra K Ω] {p : ℕ} [CharP K p] : CharP Ω p :=
  charP_of_injective_algebraMap (algebraMap K Ω).injective p

include K in
private theorem exists_pow_eq_omega (y : Ω) : ∃ z : Ω, z ^ p = y := by
  have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
  have : PerfectRing Ω p := PerfectField.toPerfectRing p
  exact surjective_frobenius Ω p y

omit [PerfectField Ω] in
include K in
private theorem pow_eq_pow_omega {a b : Ω} (h : a ^ p = b ^ p) : a = b := by
  have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
  exact frobenius_inj Ω p (by simpa [frobenius_def] using h)

omit [PerfectField Ω] in
include K in
private theorem pow_pow_eq_pow_pow_omega {a b : Ω} {n : ℕ}
    (h : a ^ p ^ n = b ^ p ^ n) : a = b := by
  have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
  exact iterateFrobenius_inj Ω p n (by simpa [iterateFrobenius_def] using h)

/-- Mac Lane's criterion: `K^p`-independent elements of `K` stay independent over `L^p`. -/
private theorem macLane_linearIndependent
    (hsep : IsSeparableExtension K L p) {ι : Type*} {a : ι → K}
    (ha : LinearIndependent (pthPowers K p) a) :
    haveI : CharP L p :=
      charP_of_injective_algebraMap (algebraMap K L).injective p
    LinearIndependent (pthPowers L p) (algebraMap K L ∘ a) := by
  let := pthPowersAlgebra K L p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  let A := pthPowersImageSubalgebra K L p
  let B := pthPowersTargetSubalgebra K L p
  let eA : K ≃ₐ[pthPowers K p] A :=
    AlgEquiv.ofInjective (pthPowersAlgHom K L p) (algebraMap K L).injective
  have haA : LinearIndependent (pthPowers K p) (fun i ↦ eA (a i)) :=
    ha.map' eA.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr eA.injective)
  have hliB : LinearIndependent B (A.val ∘ fun i ↦ eA (a i)) :=
    hsep.linearIndependent_left_of_flat haA
  rw [linearIndependent_iff'] at hliB ⊢
  intro s g hg i hi
  have hgB : ∑ j ∈ s, (⟨(g j : L), (g j).2⟩ : B) • (A.val (eA (a j))) = 0 := by
    convert hg using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (g j : L) * algebraMap K L (a j) = (g j : L) * A.val (eA (a j))
    rfl
  exact Subtype.ext (congrArg Subtype.val (hliB s (fun j ↦ ⟨g j, (g j).2⟩) hgB i hi))

/-- Conversely, independence over `L^p` of a `K^p`-basis of `K` gives Mac Lane's criterion. -/
private theorem isSeparableExtension_of_macLane_basis
    (h : haveI : CharP L p :=
        charP_of_injective_algebraMap (algebraMap K L).injective p
      LinearIndependent (pthPowers L p)
        (algebraMap K L ∘ Module.Basis.ofVectorSpace (pthPowers K p) K)) :
    IsSeparableExtension K L p := by
  let := pthPowersAlgebra K L p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  let A := pthPowersImageSubalgebra K L p
  let B := pthPowersTargetSubalgebra K L p
  let eA : K ≃ₐ[pthPowers K p] A :=
    AlgEquiv.ofInjective (pthPowersAlgHom K L p) (algebraMap K L).injective
  let bA := (Module.Basis.ofVectorSpace (pthPowers K p) K).map eA.toLinearEquiv
  refine Subalgebra.LinearDisjoint.of_basis_left A B bA ?_
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  have hgL : ∑ j ∈ s, (⟨(g j : L), (g j).2⟩ : pthPowers L p) •
      algebraMap K L (Module.Basis.ofVectorSpace (pthPowers K p) K j) = 0 := by
    convert hg using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bA, Module.Basis.map_apply, Function.comp_apply]
    rfl
  exact Subtype.ext (congrArg Subtype.val (h s (fun j ↦ ⟨g j, (g j).2⟩) hgL i hi))

omit [PerfectField Ω] in
/-- A finite `K`-independent family in `K^{1/p}` remains independent over `L`. -/
private theorem linearIndependent_pthRootLevel_one_of_macLane
    (hsep : IsSeparableExtension K L p) {ι : Type*} {y : ι → Ω}
    (hy : ∀ i, y i ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) 1)
    (hli : LinearIndependent K y) :
    LinearIndependent (extensionImage (K := K) (L := L) (Ω := Ω)) y := by
  have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  choose a ha using fun i ↦ (mem_pthRootLevel (n := 1)).mp (hy i)
  have ha_li : LinearIndependent (pthPowers K p) a := by
    rw [linearIndependent_iff'] at hli ⊢
    intro s g hg i hi
    choose c hc using fun j ↦ mem_pthPowers.mp (g j).2
    have hsum : ∑ j ∈ s, c j • y j = 0 := by
      apply pow_eq_pow_omega (K := K) (Ω := Ω) (p := p)
      have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
      rw [zero_pow (Nat.Prime.ne_zero Fact.out), sum_pow_char]
      have hgK : ∑ j ∈ s, algebraMap (pthPowers K p) K (g j) * a j = 0 := by
        simpa [Algebra.smul_def] using hg
      have hgΩ : ∑ j ∈ s, algebraMap K Ω (algebraMap (pthPowers K p) K (g j) * a j) =
          0 := by
        rw [← map_sum, hgK, map_zero]
      convert hgΩ using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hgj : algebraMap (pthPowers K p) K (g j) = c j ^ p := (hc j).symm
      simp [Algebra.smul_def, ha j, hgj, map_mul, map_pow, mul_pow]
    have hc0 : c i = 0 := hli s c hsum i hi
    exact Subtype.ext (by
      change (g i : K) = 0
      rw [← hc i, hc0, zero_pow (Nat.Prime.ne_zero Fact.out)])
  have hLp := macLane_linearIndependent hsep ha_li
  rw [linearIndependent_iff'] at hLp ⊢
  intro s g hg i hi
  choose ℓ hℓ using fun j ↦
    (AlgHom.mem_fieldRange (f := IsScalarTower.toAlgHom K L Ω)).mp (g j).2
  have hsum : ∑ j ∈ s, (⟨(ℓ j) ^ p, ⟨ℓ j, rfl⟩⟩ : pthPowers L p) •
      algebraMap K L (a j) = 0 := by
    apply (algebraMap L Ω).injective
    simp only [map_sum, map_zero, Algebra.smul_def, map_mul]
    have hg' : ∑ j ∈ s, ((g j : Ω) * y j) ^ p = 0 := by
      rw [← sum_pow_char, show ∑ j ∈ s, (g j : Ω) * y j = 0 from ?_,
        zero_pow (Nat.Prime.ne_zero Fact.out)]
      simpa [Algebra.smul_def] using hg
    convert hg' using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : algebraMap L Ω (ℓ j) = (g j : Ω) := hℓ j
    have haj : algebraMap L Ω (algebraMap K L (a j)) = y j ^ p := by
      rw [← IsScalarTower.algebraMap_apply, ha j, pow_one]
    change (algebraMap L Ω) (ℓ j ^ p) * (algebraMap L Ω) ((algebraMap K L) (a j)) =
      (↑(g j) * y j) ^ p
    rw [map_pow, hgj, haj, mul_pow]
  have h0 := hLp s (fun j ↦ ⟨(ℓ j) ^ p, ⟨ℓ j, rfl⟩⟩) hsum i hi
  have hℓ0 : ℓ i = 0 := eq_zero_of_pow_eq_zero (congrArg Subtype.val h0)
  exact Subtype.ext (by
    change (g i : Ω) = 0
    rw [← hℓ i, hℓ0, map_zero])

/-- Linear disjointness from `K^{1/p}` implies Mac Lane's criterion. -/
private theorem isSeparableExtension_of_linearDisjoint_one
    (hld : (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
      (pthRootLevel (K := K) (Ω := Ω) (p := p) 1)) :
    IsSeparableExtension K L p := by
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP Ω p := charP_omega (K := K) (Ω := Ω) (p := p)
  refine isSeparableExtension_of_macLane_basis (K := K) (L := L) (p := p) ?_
  let b := Module.Basis.ofVectorSpace (pthPowers K p) K
  choose y hy using fun i ↦ exists_pow_eq_omega (K := K) (Ω := Ω) (p := p)
    (algebraMap K Ω (b i))
  have hy_mem : ∀ i, y i ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) 1 := by
    intro i
    exact ⟨b i, by simpa [pow_one] using (hy i).symm⟩
  have hy_li : LinearIndependent K y := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hpow : ∑ j ∈ s, (g j) ^ p • b j = 0 := by
      apply (algebraMap K Ω).injective
      simp only [map_sum, map_zero, Algebra.smul_def, map_mul, map_pow]
      have := congrArg (· ^ p) hg
      rw [zero_pow (Nat.Prime.ne_zero Fact.out), sum_pow_char] at this
      convert this using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Algebra.smul_def, hy j, mul_pow]
    have hb := b.linearIndependent
    rw [linearIndependent_iff'] at hb
    have h0 : (g i) ^ p = 0 := by
      have := hb s (fun j ↦ ⟨(g j) ^ p, ⟨g j, rfl⟩⟩) hpow i hi
      exact congrArg Subtype.val this
    exact eq_zero_of_pow_eq_zero h0
  let yK : _ → pthRootLevel (K := K) (Ω := Ω) (p := p) 1 :=
    fun i ↦ ⟨y i, hy_mem i⟩
  have hyK : LinearIndependent K yK :=
    LinearIndependent.of_comp (pthRootLevel (K := K) (Ω := Ω) (p := p) 1).val.toLinearMap
      hy_li
  have hyL := hld.linearIndependent_right hyK
  rw [linearIndependent_iff'] at hyL ⊢
  intro s g hg i hi
  choose ℓ hℓ using fun j ↦ mem_pthPowers.mp (g j).2
  have hsum : ∑ j ∈ s, (⟨algebraMap L Ω (ℓ j),
      (AlgHom.mem_fieldRange).mpr ⟨ℓ j, rfl⟩⟩ : extensionImage (K := K) (L := L)
        (Ω := Ω)) • y j = 0 := by
    apply pow_eq_pow_omega (K := K) (Ω := Ω) (p := p)
    rw [zero_pow (Nat.Prime.ne_zero Fact.out), sum_pow_char]
    have hgL : ∑ j ∈ s, algebraMap (pthPowers L p) L (g j) *
        algebraMap K L (j : K) = 0 := by
      simpa [Algebra.smul_def] using hg
    have hgΩ := congrArg (algebraMap L Ω) hgL
    simp only [map_sum, map_zero, map_mul] at hgΩ
    convert hgΩ using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b j = (j : K) := Module.Basis.ofVectorSpace_apply_self _ _ _
    rw [Algebra.smul_def, mul_pow]
    change (algebraMap L Ω (ℓ j)) ^ p * y j ^ p =
      algebraMap L Ω (algebraMap (pthPowers L p) L (g j)) *
        algebraMap L Ω (algebraMap K L (j : K))
    rw [← map_pow, hℓ j, hy j, hbj, IsScalarTower.algebraMap_apply K L Ω]
    rfl
  have h0 : algebraMap L Ω (ℓ i) = 0 := by
    have := hyL s (fun j ↦ ⟨algebraMap L Ω (ℓ j),
      (AlgHom.mem_fieldRange).mpr ⟨ℓ j, rfl⟩⟩) ?_ i hi
    · exact congrArg Subtype.val this
    · simpa [Algebra.smul_def] using hsum
  have : ℓ i = 0 := (algebraMap L Ω).injective (by simpa using h0)
  exact Subtype.ext (by
    change (g i : L) = 0
    rw [← hℓ i, this, zero_pow (Nat.Prime.ne_zero Fact.out)])

/-- Mac Lane's criterion is equivalent to linear disjointness from `K^{1/p}`
inside a perfect ambient field (Kuhlmann, §6.7). -/
theorem isSeparableExtension_iff_linearDisjoint_pthRootLevel_one :
    IsSeparableExtension K L p ↔
      (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
        (pthRootLevel (K := K) (Ω := Ω) (p := p) 1) := by
  constructor
  · intro hsep
    refine IntermediateField.LinearDisjoint.of_basis_right
      (Module.Basis.ofVectorSpace K _) ?_
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    let b1 := Module.Basis.ofVectorSpace K
      (pthRootLevel (K := K) (Ω := Ω) (p := p) 1)
    refine linearIndependent_pthRootLevel_one_of_macLane hsep
      (fun i : s ↦ (b1 i.1).2) ?_
    exact (b1.linearIndependent.map'
      (pthRootLevel (K := K) (Ω := Ω) (p := p) 1).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp
      Subtype.val Subtype.val_injective
  · exact isSeparableExtension_of_linearDisjoint_one

end PerfectAmbient

end ValuativeRel
