/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ValuedFieldLanguage

/-!
# Elementarity of (separable-)algebraically maximal valued fields (Kuhlmann, §14.11–§14.12)

Formalization of **Kuhlmann, §14.11, Corollary 14.42** and **§14.12, Corollary 14.46**:
the properties "algebraically maximal" and "separable-algebraically maximal" are elementary
in the first-order language of valued fields `(0, 1, +, -, ·, 𝒪)`.
-/

@[expose] public section

open scoped ValuativeRel
open FirstOrder FirstOrder.Language

universe u

namespace ValuativeRel

/-! ### Bounded-degree Bézout characterization of separability -/

private lemma el_separable_iff_bezout_bounded {K : Type u} [Field K] {d : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ d) :
    f.Separable ↔
      ∃ u v : Polynomial K, u.natDegree ≤ d ∧ v.natDegree ≤ d ∧ u * f + v * f.derivative = 1 := by
  refine ⟨fun hsep ↦ ?_, fun ⟨u, v, _, _, huv⟩ ↦ ⟨u, v, huv⟩⟩
  obtain ⟨u, v, huv⟩ := hsep
  by_cases hf' : f.derivative = 0
  · refine ⟨u, 0, ?_, by simp, by simpa [hf'] using huv⟩
    have huf : u * f = 1 := by simpa [hf'] using huv
    have huf0 : u * f ≠ 0 := by rw [huf]; exact one_ne_zero
    have hdeg : u.natDegree + f.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul (left_ne_zero_of_mul huf0) (right_ne_zero_of_mul huf0),
        huf, Polynomial.natDegree_one]
    omega
  · let u' : Polynomial K := u % f.derivative
    let v' : Polynomial K := v + (u / f.derivative) * f
    have hdiv : f.derivative * (u / f.derivative) + u' = u :=
      EuclideanDomain.div_add_mod u f.derivative
    have hbez : u' * f + v' * f.derivative = 1 := by
      calc u' * f + v' * f.derivative
          = (f.derivative * (u / f.derivative) + u') * f + v * f.derivative := by
            dsimp only [v']; ring
        _ = u * f + v * f.derivative := by rw [hdiv]
        _ = 1 := huv
    have hlt_deg : u'.degree < f.derivative.degree := Polynomial.degree_mod_lt u hf'
    have hf'_le : f.derivative.natDegree ≤ d :=
      (Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hf)
    have hu'_le : u'.natDegree ≤ d := by
      by_cases hu' : u' = 0
      · simp [hu']
      · rw [Polynomial.degree_eq_natDegree hu', Polynomial.degree_eq_natDegree hf'] at hlt_deg
        have hlt_nat : u'.natDegree < f.derivative.natDegree := by exact_mod_cast hlt_deg
        omega
    have hv'_le : v'.natDegree ≤ d := by
      by_cases hv' : v' = 0
      · simp [hv']
      · have hvf' : v' * f.derivative = 1 - u' * f := eq_sub_of_add_eq' hbez
        have hsum : v'.natDegree + f.derivative.natDegree = (1 - u' * f).natDegree := by
          rw [← Polynomial.natDegree_mul hv' hf', hvf']
        by_cases hu' : u' = 0
        · rw [hu', zero_mul, sub_zero, Polynomial.natDegree_one] at hsum
          omega
        · have hsub : (1 - u' * f).natDegree ≤ (u' * f).natDegree := by
            simpa using Polynomial.natDegree_sub_le (1 : Polynomial K) (u' * f)
          rw [Polynomial.degree_eq_natDegree hu', Polynomial.degree_eq_natDegree hf'] at hlt_deg
          have hlt_nat : u'.natDegree < f.derivative.natDegree := by exact_mod_cast hlt_deg
          have hmul : (u' * f).natDegree ≤ u'.natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
          omega
    exact ⟨u', v', hu'_le, hv'_le, hbez⟩

private lemma el_coeff_mul_eq_sum_fin {K : Type u} [Field K] {d : ℕ} {p q : Polynomial K}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (k : ℕ) :
    (p * q).coeff k =
      ∑ i : Fin (d + 1),
        if i.1 ≤ k ∧ k - i.1 ≤ d then p.coeff i.1 * q.coeff (k - i.1) else 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) k,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ if i ≤ k ∧ k - i ≤ d then p.coeff i * q.coeff (k - i) else 0) (d + 1)]
  let N := max k d + 1
  have h1 : ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) =
      ∑ i ∈ Finset.range N, if i ≤ k then p.coeff i * q.coeff (k - i) else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (ite_eq_left_iff.mpr fun h ↦ (h hi').elim).symm
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun hle ↦ (hi (Finset.mem_range.mpr (by omega))).elim
  have h2 : ∑ i ∈ Finset.range (d + 1),
        (if i ≤ k ∧ k - i ≤ d then p.coeff i * q.coeff (k - i) else 0) =
      ∑ i ∈ Finset.range N, if i ≤ k then p.coeff i * q.coeff (k - i) else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i ≤ k
      · by_cases hkd : k - i ≤ d
        · simp [hik, hkd]
        · simp only [hik, hkd, and_false, ↓reduceIte]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k - i), mul_zero]
      · simp [hik]
    · intro i _ hi
      have hgt : p.natDegree < i := by
        have := Finset.mem_range.not.mp hi
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, ite_self]
  exact h1.trans h2.symm

/-- Term for the `j`-th coefficient of the formal derivative of the polynomial with coefficients
`a`. (Kuhlmann, Corollary 14.42) -/
def vfDerivCoeffTerm {α : Type*} (d : ℕ)
    (a : Fin (d + 1) → valuedFieldLanguage.Term α) (j : Fin (d + 1)) :
    valuedFieldLanguage.Term α :=
  if h : j.1 + 1 ≤ d then vfNatMul (j.1 + 1) (a ⟨j.1 + 1, by omega⟩) else vfZero

private lemma el_polyOfVec_derivCoeffTerm {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (d : ℕ) (a : Fin (d + 1) → valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    vfPolyOfVec (fun j : Fin (d + 1) ↦ (vfDerivCoeffTerm d a j).realize v) =
      (vfPolyOfVec (fun i ↦ (a i).realize v)).derivative := by
  let := valuedFieldStructure K
  ext j
  rw [coeff_vfPolyOfVec, Polynomial.coeff_derivative, coeff_vfPolyOfVec]
  split_ifs with h1 h2 h3
  · simp only [vfDerivCoeffTerm, h2, ↓reduceDIte, realize_vfNatMul]
    push_cast
    ring
  · simp only [vfDerivCoeffTerm, h2, ↓reduceDIte, realize_vfZero, zero_mul]
  · omega
  · rw [zero_mul]

/-- Term for the `k`-th coefficient of the product of two degree-`≤ d` polynomials.
(Kuhlmann, Corollary 14.42) -/
def vfMulCoeffTerm {α : Type*} (d : ℕ)
    (p q : Fin (d + 1) → valuedFieldLanguage.Term α) (k : ℕ) : valuedFieldLanguage.Term α :=
  vfSum fun i : Fin (d + 1) ↦
    if h : i.1 ≤ k ∧ k - i.1 ≤ d then vfMul (p i) (q ⟨k - i.1, by omega⟩) else vfZero

private lemma el_realize_mulCoeffTerm {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (d : ℕ) (p q : Fin (d + 1) → valuedFieldLanguage.Term α) (k : ℕ) (v : α → K) :
    letI := valuedFieldStructure K
    (vfMulCoeffTerm d p q k).realize v =
      (vfPolyOfVec (fun i ↦ (p i).realize v) *
        vfPolyOfVec (fun i ↦ (q i).realize v)).coeff k := by
  let := valuedFieldStructure K
  rw [vfMulCoeffTerm, realize_vfSum,
    el_coeff_mul_eq_sum_fin (natDegree_vfPolyOfVec_le _) (natDegree_vfPolyOfVec_le _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · simp only [realize_vfMul, coeff_vfPolyOfVec, Nat.lt_succ_iff.mp i.2, h.2, ↓reduceDIte]
  · rw [realize_vfZero]

/-- Bounded formula in `3 * (d + 1)` bound variables `(a, u, v)` asserting that the degree-`≤ d`
polynomials `f`, `u`, `v` satisfy the Bézout identity `u * f + v * f' = 1`.
(Kuhlmann, Corollary 14.46) -/
noncomputable def vfBezoutFormula (d : ℕ) :
    valuedFieldLanguage.BoundedFormula Empty ((d + 1) + (d + 1) + (d + 1)) :=
  let a : Fin (d + 1) →
      valuedFieldLanguage.Term (Empty ⊕ Fin ((d + 1) + (d + 1) + (d + 1))) :=
    fun i ↦ Term.var (Sum.inr (Fin.castAdd (d + 1) (Fin.castAdd (d + 1) i)))
  let u : Fin (d + 1) →
      valuedFieldLanguage.Term (Empty ⊕ Fin ((d + 1) + (d + 1) + (d + 1))) :=
    fun i ↦ Term.var (Sum.inr (Fin.castAdd (d + 1) (Fin.natAdd (d + 1) i)))
  let v : Fin (d + 1) →
      valuedFieldLanguage.Term (Empty ⊕ Fin ((d + 1) + (d + 1) + (d + 1))) :=
    fun i ↦ Term.var (Sum.inr (Fin.natAdd ((d + 1) + (d + 1)) i))
  BoundedFormula.iInf fun k : Fin (2 * d + 1) ↦
    (vfAdd (vfMulCoeffTerm d u a k.1) (vfMulCoeffTerm d v (vfDerivCoeffTerm d a) k.1)).bdEqual
      (if k.1 = 0 then vfOne else vfZero)

private lemma el_realize_vfBezoutFormula {K : Type u} [Field K] [ValuativeRel K] (d : ℕ)
    (w : Empty → K) (a u v : Fin (d + 1) → K) :
    letI := valuedFieldStructure K
    (vfBezoutFormula d).Realize w (Fin.append (Fin.append a u) v) ↔
      vfPolyOfVec u * vfPolyOfVec a + vfPolyOfVec v * (vfPolyOfVec a).derivative = 1 := by
  let := valuedFieldStructure K
  rw [vfBezoutFormula, BoundedFormula.realize_iInf]
  have hcoeff (k : Fin (2 * d + 1)) :
      ((vfAdd (vfMulCoeffTerm d
          (fun i ↦ Term.var (Sum.inr (Fin.castAdd (d + 1) (Fin.natAdd (d + 1) i))))
          (fun i ↦ Term.var (Sum.inr (Fin.castAdd (d + 1) (Fin.castAdd (d + 1) i)))) k.1)
        (vfMulCoeffTerm d
          (fun i ↦ Term.var (Sum.inr (Fin.natAdd ((d + 1) + (d + 1)) i)))
          (vfDerivCoeffTerm d
            (fun i ↦ Term.var (Sum.inr (Fin.castAdd (d + 1) (Fin.castAdd (d + 1) i)))))
          k.1)).bdEqual (if k.1 = 0 then vfOne else vfZero)).Realize
        w (Fin.append (Fin.append a u) v) ↔
        (vfPolyOfVec u * vfPolyOfVec a +
          vfPolyOfVec v * (vfPolyOfVec a).derivative).coeff k.1 =
          (1 : Polynomial K).coeff k.1 := by
    rw [BoundedFormula.realize_bdEqual, realize_vfAdd, el_realize_mulCoeffTerm,
      el_realize_mulCoeffTerm, el_polyOfVec_derivCoeffTerm]
    simp only [Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_right]
    rw [← Polynomial.coeff_add, Polynomial.coeff_one]
    split_ifs
    · rw [realize_vfOne]
    · rw [realize_vfZero]
  simp_rw [hcoeff]
  refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h]⟩
  ext k
  by_cases hk : k < 2 * d + 1
  · exact h ⟨k, hk⟩
  · have hdeg1 : (vfPolyOfVec u * vfPolyOfVec a).natDegree ≤ 2 * d :=
      Polynomial.natDegree_mul_le.trans (by
        have := natDegree_vfPolyOfVec_le u; have := natDegree_vfPolyOfVec_le a; omega)
    have hdeg2 : (vfPolyOfVec v * (vfPolyOfVec a).derivative).natDegree ≤ 2 * d :=
      Polynomial.natDegree_mul_le.trans (by
        have := natDegree_vfPolyOfVec_le v
        have := (Polynomial.natDegree_derivative_le (vfPolyOfVec a)).trans
          ((Nat.sub_le _ _).trans (natDegree_vfPolyOfVec_le a))
        omega)
    have hdeg : (vfPolyOfVec u * vfPolyOfVec a +
        vfPolyOfVec v * (vfPolyOfVec a).derivative).natDegree ≤ 2 * d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < k),
      Polynomial.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ by omega]

/-- First-order sentence in `valuedFieldLanguage` asserting `K`-extremality for all separable
univariate polynomials of degree `≤ d`. (Kuhlmann, Corollary 14.46) -/
noncomputable def sepKExtremalSentence (d : ℕ) : valuedFieldLanguage.Sentence :=
  ((vfExN (d + 1) (vfExN (d + 1) (vfBezoutFormula d))).imp (vfKExtremalFormula d)).alls

private lemma el_realize_sepKExtremalSentence {K : Type u} [Field K] [ValuativeRel K] (d : ℕ) :
    (letI := valuedFieldStructure K; K ⊨ sepKExtremalSentence d) ↔
      ∀ f : Polynomial K, f.natDegree ≤ d → f.Separable → IsKExtremalPoly f := by
  let := valuedFieldStructure K
  change ((vfExN (d + 1) (vfExN (d + 1) (vfBezoutFormula d))).imp
    (vfKExtremalFormula d)).alls.Realize (default : Empty → K) ↔ _
  rw [BoundedFormula.realize_alls]
  simp_rw [BoundedFormula.realize_imp, realize_vfExN, el_realize_vfBezoutFormula,
    realize_vfKExtremalFormula]
  constructor
  · intro h f hf hsep
    obtain ⟨u, v, hu, hv, huv⟩ := (el_separable_iff_bezout_bounded hf).mp hsep
    have h' := h (fun i ↦ f.coeff i.1) ⟨fun i ↦ u.coeff i.1, fun i ↦ v.coeff i.1, by
      simpa [vfPolyOfVec_coeff hf, vfPolyOfVec_coeff hu, vfPolyOfVec_coeff hv] using huv⟩
    rwa [vfPolyOfVec_coeff hf] at h'
  · intro h a ⟨u, v, huv⟩
    exact h (vfPolyOfVec a) (natDegree_vfPolyOfVec_le a)
      ((el_separable_iff_bezout_bounded (natDegree_vfPolyOfVec_le a)).mpr
        ⟨vfPolyOfVec u, vfPolyOfVec v, natDegree_vfPolyOfVec_le u,
          natDegree_vfPolyOfVec_le v, huv⟩)

/-! ### Elementary theories and main corollaries (Kuhlmann, Corollaries 14.42 and 14.46) -/

/-- First-order theory in `valuedFieldLanguage` axiomatizing algebraically maximal valued fields
(**Kuhlmann, §14.11, Corollary 14.42**). -/
def algMaximalTheory : valuedFieldLanguage.Theory :=
  Set.range kExtremalSentence

/-- First-order theory in `valuedFieldLanguage` axiomatizing separable-algebraically maximal valued
fields (**Kuhlmann, §14.12, Corollary 14.46**). -/
noncomputable def sepAlgMaximalTheory : valuedFieldLanguage.Theory :=
  Set.range sepKExtremalSentence

/-- **Kuhlmann, §14.11, Corollary 14.42**: a valued field `(K, v)` is a model of
`algMaximalTheory` in the first-order language `(0, 1, +, -, ·, 𝒪)` if and only if `(K, v)` is
henselian and algebraically maximal. Thus "algebraically maximal" is an elementary property in the
language of valued fields. -/
theorem models_algMaximalTheory_iff (K : Type u) [Field K] [ValuativeRel K] :
    (letI := valuedFieldStructure K; K ⊨ algMaximalTheory) ↔
      ∃ _ : IsHenselian K, IsAlgebraicallyMaximal K := by
  let := valuedFieldStructure K
  rw [algMaximalTheory, Theory.model_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    realize_kExtremalSentence]
  refine ⟨fun h ↦ isAlgebraicallyMaximal_of_forall_isKExtremalPoly fun f ↦ h f.natDegree f le_rfl,
    fun ⟨hH, hmax⟩ d f _ ↦ (@isAlgebraicallyMaximal_iff_forall_isKExtremalPoly K _ _ hH).mp hmax f⟩

/-- **Kuhlmann, §14.12, Corollary 14.46**: a valued field `(K, v)` is a model of
`sepAlgMaximalTheory` in the first-order language `(0, 1, +, -, ·, 𝒪)` if and only if `(K, v)` is
henselian and separable-algebraically maximal. Thus "separable-algebraically maximal" is an
elementary property in the language of valued fields. -/
theorem models_sepAlgMaximalTheory_iff (K : Type u) [Field K] [ValuativeRel K] :
    (letI := valuedFieldStructure K; K ⊨ sepAlgMaximalTheory) ↔
      ∃ _ : IsHenselian K, IsSeparableAlgebraicallyMaximal K := by
  let := valuedFieldStructure K
  rw [sepAlgMaximalTheory, Theory.model_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    el_realize_sepKExtremalSentence]
  refine ⟨fun h ↦ isSeparableAlgebraicallyMaximal_of_forall_separable_isKExtremalPoly
      fun f hsep ↦ h f.natDegree f le_rfl hsep,
    fun ⟨hH, hmax⟩ d f _ hsep ↦
      (@isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly K _ _ hH).mp
        hmax f hsep⟩

end ValuativeRel
