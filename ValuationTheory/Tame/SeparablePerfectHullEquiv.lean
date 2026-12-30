/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.SeparablePerfectHull
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Separability and linear disjointness from the perfect hull

This file completes the equivalence between Mac Lane's criterion and linear
disjointness from the perfect hull `K^{1/p^∞}`. The one-step case is
`isSeparableExtension_iff_linearDisjoint_pthRootLevel_one`. The passage to the
full hull uses the tower property of linear disjointness: independence over
`K^{1/p^n}` lifts to `K^{1/p^{n+1}}` by taking `p^n`-th powers, and a finite
linear relation over the hull already lives in some finite level.

Kuhlmann records that the notion is independent of the embedding, because
`K^{1/p^∞}` has a unique embedding in `L^{1/p^∞}`. The criterion is therefore
stated in an arbitrary perfect ambient field, and specialised to
`AlgebraicClosure L`.

## Main results

* `ValuativeRel.linearDisjoint_pthRootLevel_of_isSeparableExtension`:
  Mac Lane's criterion implies linear disjointness from every `K^{1/p^n}`.
* `ValuativeRel.isSeparableExtension_iff_linearDisjoint_perfectClosure`:
  Mac Lane's criterion is equivalent to linear disjointness from `K^{1/p^∞}`.
* `ValuativeRel.isSeparableExtension_iff_linearDisjoint_perfectClosure_algebraicClosure`:
  the same criterion in `AlgebraicClosure L`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.7, p. 168,
  paragraph preceding Lemma 6.65.
-/

@[expose] public section

universe u v w

namespace ValuativeRel

variable {K : Type u} {L : Type v} {Ω : Type w}
  [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω]
  [IsScalarTower K L Ω] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectField Ω]

omit [PerfectField Ω] in
/-- The `p^n`-th power of an element of the compositum of `L` and `K^{1/p^n}`
lies in the image of `L`. -/
private theorem pow_mem_extensionImage_of_mem_sup {n : ℕ} {m : Ω}
    (hm : m ∈ extensionImage (K := K) (L := L) (Ω := Ω) ⊔
      pthRootLevel (K := K) (Ω := Ω) (p := p) n) :
    m ^ p ^ n ∈ extensionImage (K := K) (L := L) (Ω := Ω) := by
  have : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have halg := isAlgebraic_pthRootLevel (K := K) (Ω := Ω) (p := p) n
  have hsup : m ∈ (extensionImage (K := K) (L := L) (Ω := Ω)).toSubalgebra ⊔
      (pthRootLevel (K := K) (Ω := Ω) (p := p) n).toSubalgebra := by
    rwa [← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right]
  have hadj : m ∈ Algebra.adjoin K
      ((extensionImage (K := K) (L := L) (Ω := Ω) : Set Ω) ∪
        (pthRootLevel (K := K) (Ω := Ω) (p := p) n : Set Ω)) := by
    change m ∈ Algebra.adjoin K
      ((extensionImage (K := K) (L := L) (Ω := Ω) : Set Ω) ∪
        (pthRootLevel (K := K) (Ω := Ω) (p := p) n : Set Ω)) at hsup
    exact hsup
  refine Algebra.adjoin_induction (p := fun z _ ↦
      z ^ p ^ n ∈ extensionImage (K := K) (L := L) (Ω := Ω)) ?_ ?_ ?_ ?_ hadj
  · intro z hz
    rcases hz with hz | hz
    · obtain ⟨ℓ, rfl⟩ := (AlgHom.mem_fieldRange).mp hz
      exact (AlgHom.mem_fieldRange).mpr ⟨ℓ ^ p ^ n, map_pow _ _ _⟩
    · obtain ⟨a, ha⟩ := hz
      refine (AlgHom.mem_fieldRange).mpr ⟨algebraMap K L a, ?_⟩
      change algebraMap L Ω (algebraMap K L a) = z ^ p ^ n
      rw [← IsScalarTower.algebraMap_apply, ha]
  · intro r
    refine (AlgHom.mem_fieldRange).mpr ⟨algebraMap K L (r ^ p ^ n), ?_⟩
    change algebraMap L Ω (algebraMap K L (r ^ p ^ n)) = algebraMap K Ω r ^ p ^ n
    rw [← IsScalarTower.algebraMap_apply, map_pow]
  · intro x y _ _ hx hy
    rw [add_pow_char_pow]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [mul_pow]
    exact mul_mem hx hy

private theorem charP_omega' {K : Type u} {Ω : Type w} [Field K] [Field Ω]
    [Algebra K Ω] {p : ℕ} [CharP K p] : CharP Ω p :=
  charP_of_injective_algebraMap (algebraMap K Ω).injective p

private theorem exists_pow_pow_eq {K : Type u} {Ω : Type w} [Field K] [Field Ω]
    [Algebra K Ω] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectField Ω]
    (n : ℕ) (y : Ω) : ∃ z : Ω, z ^ p ^ n = y := by
  have : CharP Ω p := charP_omega' (K := K) (Ω := Ω) (p := p)
  have : ExpChar Ω p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectRing Ω p := PerfectField.toPerfectRing p
  induction n with
  | zero => exact ⟨y, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨z, hz⟩ := surjective_frobenius Ω p w
    refine ⟨z, ?_⟩
    calc z ^ p ^ (n + 1)
        = z ^ (p * p ^ n) := by rw [pow_succ']
      _ = (z ^ p) ^ p ^ n := pow_mul z p (p ^ n)
      _ = w ^ p ^ n := congrArg (· ^ p ^ n) hz
      _ = y := hw

/-- Mac Lane's criterion implies linear disjointness from every level `K^{1/p^n}`.
(Kuhlmann, Lemma 6.65) -/
theorem linearDisjoint_pthRootLevel_of_isSeparableExtension
    (hsep : IsSeparableExtension K L p) (n : ℕ) :
    (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
      (pthRootLevel (K := K) (Ω := Ω) (p := p) n) := by
  have h1 := (isSeparableExtension_iff_linearDisjoint_pthRootLevel_one
    (K := K) (L := L) (Ω := Ω) (p := p)).mp hsep
  induction n with
  | zero =>
    rw [pthRootLevel_zero]
    exact IntermediateField.LinearDisjoint.bot_right _
  | succ n ih =>
    let LΩ := extensionImage (K := K) (L := L) (Ω := Ω)
    let Kn := pthRootLevel (K := K) (Ω := Ω) (p := p) n
    let Kn1 := pthRootLevel (K := K) (Ω := Ω) (p := p) (n + 1)
    let bL := Module.Basis.ofVectorSpace K LΩ
    have hbKn : LinearIndependent Kn (LΩ.val ∘ bL) :=
      ih.linearIndependent_left bL.linearIndependent
    have hKle : Kn ≤ Kn1 := pthRootLevel_mono (Nat.le_succ n)
    let MF : IntermediateField Kn Ω :=
      IntermediateField.extendScalars (F := Kn) (E := LΩ ⊔ Kn) le_sup_right
    let Kn1F : IntermediateField Kn Ω :=
      IntermediateField.extendScalars (F := Kn) (E := Kn1) hKle
    have hMF : MF.LinearDisjoint Kn1F := by
      let b1 := Module.Basis.ofVectorSpace Kn Kn1F
      refine IntermediateField.LinearDisjoint.of_basis_right b1 ?_
      rw [linearIndependent_iff']
      intro s g hg i hi
      have : CharP Ω p := charP_omega' (K := K) (Ω := Ω) (p := p)
      have : ExpChar Ω p := ExpChar.prime (Fact.out : p.Prime)
      have hpow : ∑ j ∈ s, ((g j : Ω) * ((b1 j : Kn1F) : Ω)) ^ p ^ n = 0 := by
        have hgΩ : ∑ j ∈ s, (g j : Ω) * ((b1 j : Kn1F) : Ω) = 0 := by
          simpa [Algebra.smul_def] using hg
        have := congrArg (fun z : Ω ↦ z ^ p ^ n) hgΩ
        rwa [zero_pow (pow_ne_zero n (Nat.Prime.ne_zero Fact.out)),
          sum_pow_char_pow] at this
      have hcoeff : ∀ j : s, ((g j : Ω) ^ p ^ n) ∈ LΩ := fun j ↦
        pow_mem_extensionImage_of_mem_sup (g j).2
      have hroot : ∀ j : s,
          ((b1 j : Kn1F) : Ω) ^ p ^ n ∈
            pthRootLevel (K := K) (Ω := Ω) (p := p) 1 := by
        intro j
        have hmem : ((b1 j : Kn1F) : Ω) ∈ Kn1 := (b1 j).2
        obtain ⟨a, ha⟩ := hmem
        refine ⟨a, ?_⟩
        have hb : (((b1 j : Kn1F) : Ω) ^ p ^ n) ^ p = algebraMap K Ω a := by
          rw [← pow_mul, ← pow_succ]
          exact ha.symm
        simpa [pow_one] using hb.symm
      have hliK : LinearIndependent K
          (fun j : s ↦ ((b1 j : Kn1F) : Ω) ^ p ^ n) := by
        rw [linearIndependent_iff']
        intro t c hc k hk
        choose d hd using fun j : s ↦
          exists_pow_pow_eq (K := K) (Ω := Ω) (p := p) n (algebraMap K Ω (c j))
        have hd_mem : ∀ j : s, d j ∈ Kn := fun j ↦ ⟨c j, (hd j).symm⟩
        have hb1s : LinearIndependent Kn (fun j : s ↦ b1 j) :=
          b1.linearIndependent.comp Subtype.val Subtype.val_injective
        have hrel : ∑ j ∈ t, (⟨d j, hd_mem j⟩ : Kn) • b1 j = 0 := by
          apply Subtype.ext
          apply iterateFrobenius_inj Ω p n
          simp only [iterateFrobenius_def, ZeroMemClass.coe_zero,
            zero_pow (pow_ne_zero n (Nat.Prime.ne_zero Fact.out))]
          have hcoe :
              (((∑ j ∈ t, (⟨d j, hd_mem j⟩ : Kn) • b1 j : Kn1F) : Ω)) =
                ∑ j ∈ t, d j * ((b1 j : Kn1F) : Ω) := by
            simp [Algebra.smul_def]
          rw [hcoe, sum_pow_char_pow]
          convert hc using 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, hd j, Algebra.smul_def]
        have hd0 : d k = 0 :=
          congrArg Subtype.val ((linearIndependent_iff'.1 hb1s) t _ hrel k hk)
        have : algebraMap K Ω (c k) = 0 := by
          rw [← hd k, hd0, zero_pow (pow_ne_zero n (Nat.Prime.ne_zero Fact.out))]
        exact (algebraMap K Ω).injective (by simpa using this)
      let y1 : s → pthRootLevel (K := K) (Ω := Ω) (p := p) 1 :=
        fun j ↦ ⟨((b1 j : Kn1F) : Ω) ^ p ^ n, hroot j⟩
      have hy1 : LinearIndependent K y1 :=
        LinearIndependent.of_comp
          (pthRootLevel (K := K) (Ω := Ω) (p := p) 1).val.toLinearMap hliK
      have hliL := h1.linearIndependent_right hy1
      rw [Fintype.linearIndependent_iff] at hliL
      have hsumL : ∑ j : s, ((g j : Ω) ^ p ^ n) *
          (((b1 j : Kn1F) : Ω) ^ p ^ n) = 0 := by
        rw [Finset.sum_coe_sort s
          (fun j ↦ ((g j : Ω) ^ p ^ n) * (((b1 j : Kn1F) : Ω) ^ p ^ n))]
        convert hpow using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow]
      have h0 := hliL (fun j ↦ ⟨(g j : Ω) ^ p ^ n, hcoeff j⟩) (by
        simpa [Algebra.smul_def] using hsumL) ⟨i, hi⟩
      have : (g i : Ω) ^ p ^ n = 0 := congrArg Subtype.val h0
      exact Subtype.ext (eq_zero_of_pow_eq_zero this)
    have hbM : LinearIndependent Kn
        (fun i ↦ (⟨(LΩ.val ∘ bL) i,
          (le_sup_left : LΩ ≤ LΩ ⊔ Kn) (bL i).2⟩ : MF)) := by
      refine LinearIndependent.of_comp MF.val.toLinearMap ?_
      exact hbKn
    have hbKn1M := hMF.linearIndependent_left hbM
    have hbKn1 : LinearIndependent Kn1 (LΩ.val ∘ bL) := by
      rw [linearIndependent_iff'] at hbKn1M ⊢
      intro s g hg i hi
      have hg' : ∑ j ∈ s, (⟨(g j : Ω), (g j).2⟩ : Kn1F) •
          (LΩ.val ∘ bL) j = 0 := by
        simpa [Algebra.smul_def] using hg
      have := hbKn1M s (fun j ↦ ⟨(g j : Ω), (g j).2⟩) hg' i hi
      exact Subtype.ext (congrArg (fun z : Kn1F ↦ (z : Ω)) this)
    exact IntermediateField.LinearDisjoint.of_basis_left bL hbKn1

omit [PerfectField Ω] in
/-- Linear disjointness from every finite level `K^{1/p^n}` implies linear
disjointness from the perfect hull. (Kuhlmann, Lemma 6.65) -/
theorem linearDisjoint_perfectClosure_of_forall_pthRootLevel
    (h : ∀ n, (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
      (pthRootLevel (K := K) (Ω := Ω) (p := p) n)) :
    (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
      (perfectClosure K Ω) := by
  let LΩ := extensionImage (K := K) (L := L) (Ω := Ω)
  let bL := Module.Basis.ofVectorSpace K LΩ
  refine IntermediateField.LinearDisjoint.of_basis_left bL ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  choose n hn using fun j : s ↦
    exists_mem_pthRootLevel_of_mem_perfectClosure (K := K) (Ω := Ω) (p := p)
      (x := (g j.1 : Ω)) (g j.1).2
  let N := Finset.univ.sup n
  have hmemN : ∀ j : s, (g j.1 : Ω) ∈
      pthRootLevel (K := K) (Ω := Ω) (p := p) N := fun j ↦
    pthRootLevel_mono (Finset.le_sup (Finset.mem_univ j)) (hn j)
  have hliN := (h N).linearIndependent_left
    (bL.linearIndependent.comp (Subtype.val : s → _) Subtype.val_injective)
  rw [Fintype.linearIndependent_iff] at hliN
  have hsumN : ∑ j : s, (g j.1 : Ω) * ((bL j.1 : LΩ) : Ω) = 0 := by
    rw [Finset.sum_coe_sort s (fun j ↦ (g j : Ω) * ((bL j : LΩ) : Ω))]
    simpa [Algebra.smul_def] using hg
  have h0 := hliN (fun j ↦ ⟨(g j.1 : Ω), hmemN j⟩) (by
    simpa [Algebra.smul_def] using hsumN) ⟨i, hi⟩
  exact Subtype.ext (congrArg (fun z :
    pthRootLevel (K := K) (Ω := Ω) (p := p) N ↦ (z : Ω)) h0)

/-- Mac Lane's criterion is equivalent to linear disjointness of `L / K` from
the perfect hull `K^{1/p^∞} / K` inside a perfect ambient field
(Kuhlmann, §6.7, p. 168). -/
theorem isSeparableExtension_iff_linearDisjoint_perfectClosure :
    IsSeparableExtension K L p ↔
      (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
        (perfectClosure K Ω) := by
  constructor
  · intro hsep
    exact linearDisjoint_perfectClosure_of_forall_pthRootLevel
      (linearDisjoint_pthRootLevel_of_isSeparableExtension hsep)
  · intro hld
    have h1 : (extensionImage (K := K) (L := L) (Ω := Ω)).LinearDisjoint
        (pthRootLevel (K := K) (Ω := Ω) (p := p) 1) :=
      hld.of_le_right (pthRootLevel_le_perfectClosure (K := K) (Ω := Ω) (p := p) 1)
    exact (isSeparableExtension_iff_linearDisjoint_pthRootLevel_one
      (K := K) (L := L) (Ω := Ω) (p := p)).mpr h1

/-- The perfect-hull criterion, realised in `AlgebraicClosure L`. The same
equivalence holds in any perfect ambient field, which is the form in which
Kuhlmann notes independence of the embedding (Kuhlmann, §6.7, p. 168). -/
theorem isSeparableExtension_iff_linearDisjoint_perfectClosure_algebraicClosure :
    IsSeparableExtension K L p ↔
      (extensionImage (K := K) (L := L) (Ω := AlgebraicClosure L)).LinearDisjoint
        (perfectClosure K (AlgebraicClosure L)) :=
  isSeparableExtension_iff_linearDisjoint_perfectClosure
    (K := K) (L := L) (Ω := AlgebraicClosure L) (p := p)

end ValuativeRel
