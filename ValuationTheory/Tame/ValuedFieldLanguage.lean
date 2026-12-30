/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Proposition14_41K
public import Mathlib.ModelTheory.Semantics

/-!
# First-order language of valued fields and `K`-extremality sentences

Defines the first-order language `(0, 1, +, -, ·, 𝒪)` of valued fields, its canonical
structure on any valued field `(K, v)`, term/formula builders for polynomial evaluation,
valuation comparison, and iterated existential quantifiers, and the first-order sentences
expressing `K`-extremality of bounded-degree polynomials.

Used in `ValuationTheory.Tame.Elementarity14_12` for **Kuhlmann, §14.11, Corollary 14.42**
and **§14.12, Corollary 14.46**.
-/

@[expose] public section

open scoped ValuativeRel
open FirstOrder FirstOrder.Language

universe u

namespace ValuativeRel

/-! ### Language and structure of valued fields -/

/-- Function symbols of the first-order language of valued fields `(0, 1, +, -, ·, 𝒪)`. -/
inductive ValuedFieldFunc : ℕ → Type
  /-- The constant symbol `0`. -/
  | zero : ValuedFieldFunc 0
  /-- The constant symbol `1`. -/
  | one : ValuedFieldFunc 0
  /-- The binary addition symbol `+`. -/
  | add : ValuedFieldFunc 2
  /-- The unary negation symbol `-`. -/
  | neg : ValuedFieldFunc 1
  /-- The binary multiplication symbol `·`. -/
  | mul : ValuedFieldFunc 2

/-- Relation symbols of the first-order language of valued fields `(0, 1, +, -, ·, 𝒪)`. -/
inductive ValuedFieldRel : ℕ → Type
  /-- Unary predicate for membership in the valuation ring `𝒪`. -/
  | memO : ValuedFieldRel 1

/-- The first-order language of valued fields `(0, 1, +, -, ·, 𝒪)`. (Kuhlmann, Corollary 14.42) -/
abbrev valuedFieldLanguage : FirstOrder.Language :=
  ⟨ValuedFieldFunc, ValuedFieldRel⟩

/-- The canonical `valuedFieldLanguage`-structure on a valued field `(K, v)`.
(Kuhlmann, Corollary 14.42) -/
@[instance_reducible]
def valuedFieldStructure (K : Type u) [Field K] [ValuativeRel K] :
    valuedFieldLanguage.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
    | .neg, v => -v 0
    | .mul, v => v 0 * v 1
  RelMap
    | .memO, v => v 0 ∈ 𝒪[K]

/-! ### Term and formula builders -/

/-- The constant `0` term in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfZero {α : Type*} : valuedFieldLanguage.Term α :=
  Term.func ValuedFieldFunc.zero finZeroElim

/-- The constant `1` term in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfOne {α : Type*} : valuedFieldLanguage.Term α :=
  Term.func ValuedFieldFunc.one finZeroElim

/-- Addition of two terms in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfAdd {α : Type*} (t₁ t₂ : valuedFieldLanguage.Term α) : valuedFieldLanguage.Term α :=
  Functions.apply₂ (L := valuedFieldLanguage) ValuedFieldFunc.add t₁ t₂

/-- Negation of a term in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfNeg {α : Type*} (t : valuedFieldLanguage.Term α) : valuedFieldLanguage.Term α :=
  Functions.apply₁ (L := valuedFieldLanguage) ValuedFieldFunc.neg t

/-- Multiplication of two terms in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfMul {α : Type*} (t₁ t₂ : valuedFieldLanguage.Term α) : valuedFieldLanguage.Term α :=
  Functions.apply₂ (L := valuedFieldLanguage) ValuedFieldFunc.mul t₁ t₂

/-- Natural-number scalar multiplication of a term in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfNatMul {α : Type*} : ℕ → valuedFieldLanguage.Term α → valuedFieldLanguage.Term α
  | 0, _ => vfZero
  | n + 1, t => vfAdd (vfNatMul n t) t

/-- Natural-number power of a term in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfPow {α : Type*} (t : valuedFieldLanguage.Term α) : ℕ → valuedFieldLanguage.Term α
  | 0 => vfOne
  | n + 1 => vfMul (vfPow t n) t

/-- Finite sum of `Fin n`-indexed terms in `valuedFieldLanguage`. (Kuhlmann, §14.11) -/
def vfSum {α : Type*} :
    {n : ℕ} → (Fin n → valuedFieldLanguage.Term α) → valuedFieldLanguage.Term α
  | 0, _ => vfZero
  | _ + 1, f => vfAdd (vfSum fun i ↦ f i.castSucc) (f (Fin.last _))

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfZero {K : Type u} [Field K] [ValuativeRel K] {α : Type*} (v : α → K) :
    letI := valuedFieldStructure K
    (vfZero : valuedFieldLanguage.Term α).realize v = 0 := rfl

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfOne {K : Type u} [Field K] [ValuativeRel K] {α : Type*} (v : α → K) :
    letI := valuedFieldStructure K
    (vfOne : valuedFieldLanguage.Term α).realize v = 1 := rfl

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfAdd {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (t₁ t₂ : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := by
  let := valuedFieldStructure K
  rw [vfAdd, Term.realize_functions_apply₂]
  change (![t₁.realize v, t₂.realize v] 0) + (![t₁.realize v, t₂.realize v] 1) = _
  simp

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfNeg {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (t : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfNeg t).realize v = -(t.realize v) := by
  let := valuedFieldStructure K
  rw [vfNeg, Term.realize_functions_apply₁]
  change - (![t.realize v] 0) = _
  simp

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfMul {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (t₁ t₂ : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  let := valuedFieldStructure K
  rw [vfMul, Term.realize_functions_apply₂]
  change (![t₁.realize v, t₂.realize v] 0) * (![t₁.realize v, t₂.realize v] 1) = _
  simp

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfNatMul {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (n : ℕ) (t : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfNatMul n t).realize v = (n : K) * t.realize v := by
  let := valuedFieldStructure K
  induction n with
  | zero => rw [vfNatMul, realize_vfZero]; simp
  | succ n ih =>
    rw [vfNatMul, realize_vfAdd, ih]
    push_cast
    ring

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfPow {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (t : valuedFieldLanguage.Term α) (n : ℕ) (v : α → K) :
    letI := valuedFieldStructure K
    (vfPow t n).realize v = (t.realize v) ^ n := by
  let := valuedFieldStructure K
  induction n with
  | zero => rw [vfPow, realize_vfOne]; simp
  | succ n ih => rw [vfPow, realize_vfMul, ih, pow_succ]

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfSum {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    {n : ℕ} (f : Fin n → valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfSum f).realize v = ∑ i : Fin n, (f i).realize v := by
  let := valuedFieldStructure K
  induction n with
  | zero => rw [vfSum, realize_vfZero]; simp
  | succ n ih => rw [vfSum, realize_vfAdd, ih, Fin.sum_univ_castSucc]

/-- Bounded formula expressing `v(u) ≤ v(w)` via `∃ z, z ∈ 𝒪 ∧ u = z · w`. (Kuhlmann, §14.11) -/
def vfVle {α : Type*} {n : ℕ} (u w : valuedFieldLanguage.Term (α ⊕ Fin n)) :
    valuedFieldLanguage.BoundedFormula α n :=
  let u' := u.relabel (Sum.map id Fin.castSucc)
  let w' := w.relabel (Sum.map id Fin.castSucc)
  let z : valuedFieldLanguage.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  ((Relations.boundedFormula₁ (L := valuedFieldLanguage) ValuedFieldRel.memO z) ⊓
    u'.bdEqual (vfMul z w')).ex

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfVle {K : Type u} [Field K] [ValuativeRel K] {α : Type*} {n : ℕ}
    (u w : valuedFieldLanguage.Term (α ⊕ Fin n)) (v : α → K) (xs : Fin n → K) :
    letI := valuedFieldStructure K
    (vfVle u w).Realize v xs ↔
      valuation K (u.realize (Sum.elim v xs)) ≤ valuation K (w.realize (Sum.elim v xs)) := by
  let := valuedFieldStructure K
  rw [vfVle, BoundedFormula.realize_ex]
  have hcomp (z : K) :
      Sum.elim v (Fin.snoc xs z) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
    ext x
    rcases x with a | i
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.snoc_castSucc]
  have hbody (z : K) :
      ((Relations.boundedFormula₁ (L := valuedFieldLanguage) ValuedFieldRel.memO
          (Term.var (Sum.inr (Fin.last n)))) ⊓
        (u.relabel (Sum.map id Fin.castSucc)).bdEqual
          (vfMul (Term.var (Sum.inr (Fin.last n))) (w.relabel (Sum.map id Fin.castSucc)))).Realize
        v (Fin.snoc xs z) ↔
        z ∈ 𝒪[K] ∧ u.realize (Sum.elim v xs) = z * w.realize (Sum.elim v xs) := by
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual,
      realize_vfMul, Term.realize_relabel, Term.realize_relabel, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, hcomp z]
    change (![z] 0 ∈ 𝒪[K] ∧ _) ↔ _
    simp
  simp_rw [hbody]
  set a := u.realize (Sum.elim v xs)
  set b := w.realize (Sum.elim v xs)
  constructor
  · rintro ⟨z, hz, hab⟩
    rw [hab, map_mul]
    have hz1 : valuation K z ≤ 1 := (Valuation.mem_integer_iff (valuation K) z).mp hz
    exact (mul_le_mul' hz1 le_rfl).trans_eq (one_mul _)
  · intro hle
    by_cases hb : b = 0
    · refine ⟨0, (Valuation.mem_integer_iff (valuation K) 0).mpr (by simp), ?_⟩
      rw [hb, map_zero] at hle
      have ha : a = 0 := (Valuation.zero_iff (valuation K)).mp (le_antisymm hle zero_le)
      rw [ha, hb, mul_zero]
    · refine ⟨a * b⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]⟩
      rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
      have hb0 : 0 < valuation K b := zero_lt_iff.mpr ((Valuation.ne_zero_iff (valuation K)).mpr hb)
      exact (mul_inv_le_iff₀ hb0).mpr (by simpa using hle)

/-! ### Iterated existential quantifiers -/

/-- Prepend `m` existential quantifiers to a bounded formula with `n + m` bound variables.
(Kuhlmann, §14.11) -/
def vfExN {α : Type*} :
    ∀ (m : ℕ) {n : ℕ}, valuedFieldLanguage.BoundedFormula α (n + m) →
      valuedFieldLanguage.BoundedFormula α n
  | 0, _, φ => φ
  | m + 1, _, φ => vfExN m φ.ex

private lemma vf_snoc_append {K : Type u} {n m : ℕ} (xs : Fin n → K) (ys : Fin m → K) (y : K) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp)
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (m := n) (n := m) (fun j ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, show (Fin.castAdd m j).castSucc = Fin.castAdd (m + 1) j from rfl,
        Fin.append_left]
    · rw [Fin.append_right,
        show (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc from Fin.ext (by simp),
        Fin.append_right, Fin.snoc_castSucc]

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfExN {K : Type u} [Field K] [ValuativeRel K] {α : Type*} :
    ∀ (m : ℕ) {n : ℕ} (φ : valuedFieldLanguage.BoundedFormula α (n + m))
      (v : α → K) (xs : Fin n → K),
      letI := valuedFieldStructure K
      (vfExN m φ).Realize v xs ↔ ∃ ys : Fin m → K, φ.Realize v (Fin.append xs ys)
  | 0, _, φ, v, xs => by
    let := valuedFieldStructure K
    have heq (ys : Fin 0 → K) : Fin.append xs ys = xs := by
      ext i
      change Fin.append xs ys (Fin.castAdd 0 i) = xs i
      exact Fin.append_left xs ys i
    simp [vfExN, heq]
  | m + 1, _, φ, v, xs => by
    let := valuedFieldStructure K
    rw [vfExN, realize_vfExN m φ.ex]
    simp_rw [BoundedFormula.realize_ex, vf_snoc_append]
    constructor
    · rintro ⟨ys, y, h⟩
      exact ⟨Fin.snoc ys y, h⟩
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ys (Fin.last m), ?_⟩
      simpa [Fin.snoc_init_self] using h

/-! ### Polynomial evaluation and `K`-extremality sentences -/

/-- Term evaluating the degree-`≤ d` polynomial with coefficients `a` at `x`. (Kuhlmann, §14.11) -/
def vfPolyEval {α : Type*} (d : ℕ) (a : Fin (d + 1) → valuedFieldLanguage.Term α)
    (x : valuedFieldLanguage.Term α) : valuedFieldLanguage.Term α :=
  vfSum fun i : Fin (d + 1) ↦ vfMul (a i) (vfPow x i.1)

/-- Polynomial of degree `≤ d` associated to a coefficient vector `a : Fin (d + 1) → K`.
(Kuhlmann, §14.11) -/
noncomputable def vfPolyOfVec {K : Type u} [Field K] {d : ℕ} (a : Fin (d + 1) → K) :
    Polynomial K :=
  ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (a i)

/-- Helper for Kuhlmann §14.11. -/
lemma coeff_vfPolyOfVec {K : Type u} [Field K] {d : ℕ} (a : Fin (d + 1) → K) (k : ℕ) :
    (vfPolyOfVec a).coeff k = if h : k ≤ d then a ⟨k, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [vfPolyOfVec, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le h⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun hik ↦ (hi (Fin.ext hik)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hik ↦ by omega

/-- Helper for Kuhlmann §14.11. -/
lemma natDegree_vfPolyOfVec_le {K : Type u} [Field K] {d : ℕ} (a : Fin (d + 1) → K) :
    (vfPolyOfVec a).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_vfPolyOfVec]
    exact dite_eq_right_iff.mpr fun h ↦ by omega

/-- Helper for Kuhlmann §14.11. -/
lemma vfPolyOfVec_coeff {K : Type u} [Field K] {d : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ d) :
    vfPolyOfVec (fun i : Fin (d + 1) ↦ f.coeff i.1) = f := by
  ext k
  rw [coeff_vfPolyOfVec]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Helper for Kuhlmann §14.11. -/
lemma eval_vfPolyOfVec {K : Type u} [Field K] {d : ℕ} (a : Fin (d + 1) → K) (x : K) :
    (vfPolyOfVec a).eval x = ∑ i : Fin (d + 1), a i * x ^ (i : ℕ) := by
  rw [vfPolyOfVec, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfPolyEval {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (d : ℕ) (a : Fin (d + 1) → valuedFieldLanguage.Term α)
    (x : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfPolyEval d a x).realize v =
      (vfPolyOfVec fun i ↦ (a i).realize v).eval (x.realize v) := by
  let := valuedFieldStructure K
  rw [vfPolyEval, realize_vfSum, eval_vfPolyOfVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [realize_vfMul, realize_vfPow]

/-- Bounded formula in `d + 1` coefficient variables asserting `K`-extremality of the
corresponding degree-`≤ d` polynomial. (Kuhlmann, §14.11) -/
def vfKExtremalFormula (d : ℕ) : valuedFieldLanguage.BoundedFormula Empty (d + 1) :=
  let a : Fin (d + 1) → valuedFieldLanguage.Term (Empty ⊕ Fin (d + 1 + 1 + 1)) :=
    fun i ↦ Term.var (Sum.inr i.castSucc.castSucc)
  let x : valuedFieldLanguage.Term (Empty ⊕ Fin (d + 1 + 1 + 1)) :=
    Term.var (Sum.inr (Fin.last (d + 1)).castSucc)
  let y : valuedFieldLanguage.Term (Empty ⊕ Fin (d + 1 + 1 + 1)) :=
    Term.var (Sum.inr (Fin.last (d + 1 + 1)))
  ((vfVle (vfPolyEval d a x) (vfPolyEval d a y)).all).ex

/-- Helper for Kuhlmann §14.11. -/
lemma realize_vfKExtremalFormula {K : Type u} [Field K] [ValuativeRel K] (d : ℕ)
    (v : Empty → K) (a : Fin (d + 1) → K) :
    letI := valuedFieldStructure K
    (vfKExtremalFormula d).Realize v a ↔ IsKExtremalPoly (vfPolyOfVec a) := by
  let := valuedFieldStructure K
  rw [vfKExtremalFormula, BoundedFormula.realize_ex]
  refine exists_congr fun x ↦ ?_
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun y ↦ ?_
  rw [realize_vfVle, realize_vfPolyEval, realize_vfPolyEval]
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

/-- First-order sentence in `valuedFieldLanguage` asserting `K`-extremality for all univariate
polynomials of degree `≤ d`. (Kuhlmann, Corollary 14.42) -/
def kExtremalSentence (d : ℕ) : valuedFieldLanguage.Sentence :=
  (vfKExtremalFormula d).alls

/-- Helper for Kuhlmann §14.11. -/
lemma realize_kExtremalSentence {K : Type u} [Field K] [ValuativeRel K] (d : ℕ) :
    (letI := valuedFieldStructure K; K ⊨ kExtremalSentence d) ↔
      ∀ f : Polynomial K, f.natDegree ≤ d → IsKExtremalPoly f := by
  let := valuedFieldStructure K
  change (vfKExtremalFormula d).alls.Realize (default : Empty → K) ↔ _
  rw [BoundedFormula.realize_alls]
  simp_rw [realize_vfKExtremalFormula]
  exact ⟨fun h f hf ↦ by simpa [vfPolyOfVec_coeff hf] using h (fun i ↦ f.coeff i.1),
    fun h a ↦ h (vfPolyOfVec a) (natDegree_vfPolyOfVec_le a)⟩

end ValuativeRel
