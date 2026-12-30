/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ValuedFieldLanguage
public import ValuationTheory.Tame.InseparablyDefectlessExtremal
public import ValuationTheory.Tame.Corollary14_4Basis

/-!
# Elementarity of inseparably defectless fields (Kuhlmann, §14.2, Corollary 14.4)

Formalizes **Kuhlmann, §14.2, Corollary 14.4**: the property "inseparably defectless" is
elementary in the first-order language `(0, 1, +, -, ·, 𝒪)` of valued fields.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.4 (p. 361).
-/

@[expose] public section

open FirstOrder Language ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

/-! ### First-order term and formula builders -/

/-- Subtraction term `t₁ - t₂` in `valuedFieldLanguage`. (Kuhlmann, Corollary 14.4) -/
def vfSub {α : Type*} (t₁ t₂ : valuedFieldLanguage.Term α) :
    valuedFieldLanguage.Term α :=
  vfAdd t₁ (vfNeg t₂)

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfSub {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (t₁ t₂ : valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  let := valuedFieldStructure K
  rw [vfSub, realize_vfAdd, realize_vfNeg, sub_eq_add_neg]

private lemma c14_4_snoc_append {K : Type u} {n m : ℕ}
    (xs : Fin n → K) (ys : Fin m → K) (y : K) :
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

/-- Prepend `m` universal quantifiers to a bounded formula with `n + m` bound variables.
(Kuhlmann, Corollary 14.4) -/
def vfAllN {α : Type*} :
    ∀ (m : ℕ) {n : ℕ}, valuedFieldLanguage.BoundedFormula α (n + m) →
      valuedFieldLanguage.BoundedFormula α n
  | 0, _, φ => φ
  | m + 1, _, φ => vfAllN m φ.all

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfAllN {K : Type u} [Field K] [ValuativeRel K] {α : Type*} :
    ∀ (m : ℕ) {n : ℕ} (φ : valuedFieldLanguage.BoundedFormula α (n + m))
      (v : α → K) (xs : Fin n → K),
      letI := valuedFieldStructure K
      (vfAllN m φ).Realize v xs ↔ ∀ ys : Fin m → K, φ.Realize v (Fin.append xs ys)
  | 0, _, φ, v, xs => by
    let := valuedFieldStructure K
    have heq (ys : Fin 0 → K) : Fin.append xs ys = xs := by
      ext i
      change Fin.append xs ys (Fin.castAdd 0 i) = xs i
      exact Fin.append_left xs ys i
    simp [vfAllN, heq]
  | m + 1, _, φ, v, xs => by
    let := valuedFieldStructure K
    rw [vfAllN, realize_vfAllN m φ.all]
    simp_rw [BoundedFormula.realize_all, c14_4_snoc_append]
    constructor
    · intro h ys
      have h' := h (Fin.init ys) (ys (Fin.last m))
      simpa [Fin.snoc_init_self] using h'
    · intro h ys y
      exact h (Fin.snoc ys y)

/-- Finite product of `Fin n`-indexed terms in `valuedFieldLanguage`. (Kuhlmann, Corollary 14.4) -/
def vfProd {α : Type*} :
    {n : ℕ} → (Fin n → valuedFieldLanguage.Term α) → valuedFieldLanguage.Term α
  | 0, _ => vfOne
  | _ + 1, f => vfMul (vfProd fun i ↦ f i.castSucc) (f (Fin.last _))

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfProd {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    {n : ℕ} (f : Fin n → valuedFieldLanguage.Term α) (v : α → K) :
    letI := valuedFieldStructure K
    (vfProd f).realize v = ∏ i : Fin n, (f i).realize v := by
  let := valuedFieldStructure K
  induction n with
  | zero => rw [vfProd, realize_vfOne]; simp
  | succ n ih => rw [vfProd, realize_vfMul, ih, Fin.prod_univ_castSucc]

/-- Finite conjunction of `Fin m`-indexed bounded formulas in `valuedFieldLanguage`.
(Kuhlmann, Corollary 14.4) -/
def vfBigAnd {α : Type*} :
    {m n : ℕ} → (Fin m → valuedFieldLanguage.BoundedFormula α n) →
      valuedFieldLanguage.BoundedFormula α n
  | 0, _, _ => ⊤
  | _ + 1, _, f => (vfBigAnd fun i ↦ f i.castSucc) ⊓ f (Fin.last _)

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfBigAnd {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    {m n : ℕ} (f : Fin m → valuedFieldLanguage.BoundedFormula α n)
    (v : α → K) (xs : Fin n → K) :
    letI := valuedFieldStructure K
    (vfBigAnd f).Realize v xs ↔ ∀ i : Fin m, (f i).Realize v xs := by
  let := valuedFieldStructure K
  induction m with
  | zero => simp [vfBigAnd]
  | succ m ih =>
    have ih' : (vfBigAnd fun i ↦ f i.castSucc).Realize v xs ↔
        ∀ i : Fin m, (f i.castSucc).Realize v xs := ih fun i ↦ f i.castSucc
    rw [vfBigAnd, BoundedFormula.realize_inf, ih']
    exact ⟨fun ⟨h, hl⟩ i ↦ Fin.lastCases hl h i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩⟩

/-! ### First-order sentences for `p`-polynomial `K`-extremality -/

/-- Term for the `k`-th monomial `∏ j, a j ^ ((k / p ^ j) % p)` in the `p`-basis expansion.
(Kuhlmann, Corollary 14.4) -/
def vfMonomialTerm {α : Type*} (p ν : ℕ) (a : Fin ν → valuedFieldLanguage.Term α)
    (k : Fin (p ^ ν)) : valuedFieldLanguage.Term α :=
  vfProd fun j : Fin ν ↦ vfPow (a j) ((k.1 / p ^ j.1) % p)

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfMonomialTerm {K : Type u} [Field K] [ValuativeRel K] {α : Type*}
    (p ν : ℕ) (a : Fin ν → valuedFieldLanguage.Term α) (k : Fin (p ^ ν)) (v : α → K) :
    letI := valuedFieldStructure K
    (vfMonomialTerm p ν a k).realize v =
      ∏ j : Fin ν, (a j).realize v ^ ((k.1 / p ^ j.1) % p) := by
  let := valuedFieldStructure K
  rw [vfMonomialTerm, realize_vfProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [realize_vfPow]

/-- Bounded formula in `ν` variables asserting that the `p ^ ν` monomials in `a` are
`K ^ p`-linearly independent. (Kuhlmann, Corollary 14.4) -/
def vfPIndepFormula (p ν : ℕ) : valuedFieldLanguage.BoundedFormula Empty ν :=
  let a : Fin ν → valuedFieldLanguage.Term (Empty ⊕ Fin (ν + p ^ ν)) :=
    fun j ↦ Term.var (Sum.inr (Fin.castAdd (p ^ ν) j))
  let c : Fin (p ^ ν) → valuedFieldLanguage.Term (Empty ⊕ Fin (ν + p ^ ν)) :=
    fun k ↦ Term.var (Sum.inr (Fin.natAdd ν k))
  vfAllN (p ^ ν)
    (((vfSum fun k : Fin (p ^ ν) ↦
        vfMul (vfMonomialTerm p ν a k) (vfPow (c k) p)).bdEqual vfZero).imp
      (vfBigAnd fun k ↦ (c k).bdEqual vfZero))

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfPIndepFormula {K : Type u} [Field K] [ValuativeRel K] (p ν : ℕ)
    (v : Empty → K) (a : Fin ν → K) :
    letI := valuedFieldStructure K
    (vfPIndepFormula p ν).Realize v a ↔
      ∀ c : Fin (p ^ ν) → K,
        (∑ k : Fin (p ^ ν), (∏ j : Fin ν, a j ^ ((k.1 / p ^ j.1) % p)) * (c k) ^ p = 0) →
          ∀ k : Fin (p ^ ν), c k = 0 := by
  let := valuedFieldStructure K
  rw [vfPIndepFormula, realize_vfAllN]
  dsimp only
  refine forall_congr' fun c ↦ ?_
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_vfSum, realize_vfZero,
    realize_vfBigAnd]
  simp_rw [realize_vfMul, realize_vfMonomialTerm, realize_vfPow, BoundedFormula.realize_bdEqual,
    realize_vfZero, Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_right]

/-- Bounded formula in `ν + 1` variables `(a, b)` asserting `K`-extremality of the
`p`-polynomial `b - ∑ k, (∏ j, a j ^ ((k / p ^ j) % p)) * X k ^ p`. (Kuhlmann, Corollary 14.4) -/
def vfPPolyKExtremalFormula (p ν : ℕ) : valuedFieldLanguage.BoundedFormula Empty (ν + 1) :=
  let a : Fin ν → valuedFieldLanguage.Term (Empty ⊕ Fin ((ν + 1) + p ^ ν + p ^ ν)) :=
    fun j ↦ Term.var (Sum.inr (Fin.castAdd (p ^ ν) (Fin.castAdd (p ^ ν) j.castSucc)))
  let b : valuedFieldLanguage.Term (Empty ⊕ Fin ((ν + 1) + p ^ ν + p ^ ν)) :=
    Term.var (Sum.inr (Fin.castAdd (p ^ ν) (Fin.castAdd (p ^ ν) (Fin.last ν))))
  let c : Fin (p ^ ν) → valuedFieldLanguage.Term (Empty ⊕ Fin ((ν + 1) + p ^ ν + p ^ ν)) :=
    fun k ↦ Term.var (Sum.inr (Fin.castAdd (p ^ ν) (Fin.natAdd (ν + 1) k)))
  let d : Fin (p ^ ν) → valuedFieldLanguage.Term (Empty ⊕ Fin ((ν + 1) + p ^ ν + p ^ ν)) :=
    fun k ↦ Term.var (Sum.inr (Fin.natAdd ((ν + 1) + p ^ ν) k))
  vfExN (p ^ ν) (vfAllN (p ^ ν)
    (vfVle
      (vfSub b (vfSum fun k ↦ vfMul (vfMonomialTerm p ν a k) (vfPow (c k) p)))
      (vfSub b (vfSum fun k ↦ vfMul (vfMonomialTerm p ν a k) (vfPow (d k) p)))))

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_vfPPolyKExtremalFormula {K : Type u} [Field K] [ValuativeRel K] (p ν : ℕ)
    (v : Empty → K) (xs : Fin (ν + 1) → K) :
    letI := valuedFieldStructure K
    (vfPPolyKExtremalFormula p ν).Realize v xs ↔
      IsKExtremal (K := K)
        (pPolynomial p (xs (Fin.last ν))
          (fun k : Fin (p ^ ν) ↦ ∏ j : Fin ν, xs j.castSucc ^ ((k.1 / p ^ j.1) % p))) := by
  let := valuedFieldStructure K
  rw [vfPPolyKExtremalFormula, realize_vfExN, isKExtremal_iff]
  dsimp only
  refine exists_congr fun c ↦ ?_
  rw [realize_vfAllN]
  refine forall_congr' fun d ↦ ?_
  rw [realize_vfVle, realize_vfSub, realize_vfSub, realize_vfSum, realize_vfSum,
    eval_pPolynomial, eval_pPolynomial]
  simp_rw [realize_vfMul, realize_vfMonomialTerm, realize_vfPow, Term.realize_var,
    Sum.elim_inr, Fin.append_left, Fin.append_right]

/-- First-order sentence in `valuedFieldLanguage` asserting that if `char K = p`, then every
`p`-polynomial built from a `ν`-element `p`-independent tuple is `K`-extremal.
(Kuhlmann, Corollary 14.4) -/
def insepDefectlessSentence (p ν : ℕ) : valuedFieldLanguage.Sentence :=
  ((vfNatMul p vfOne).bdEqual vfZero).imp
    ((vfPIndepFormula p ν).imp (vfPPolyKExtremalFormula p ν).all).alls

/-- Kuhlmann, Corollary 14.4. -/
lemma realize_insepDefectlessSentence {K : Type u} [Field K] [ValuativeRel K] (p ν : ℕ) :
    (letI := valuedFieldStructure K; K ⊨ insepDefectlessSentence p ν) ↔
      ((p : K) = 0 → ∀ a : Fin ν → K,
        (∀ c : Fin (p ^ ν) → K,
          (∑ k : Fin (p ^ ν), (∏ j : Fin ν, a j ^ ((k.1 / p ^ j.1) % p)) * (c k) ^ p = 0) →
            ∀ k : Fin (p ^ ν), c k = 0) →
        ∀ b : K, IsKExtremal (K := K)
          (pPolynomial p b
            (fun k : Fin (p ^ ν) ↦ ∏ j : Fin ν, a j ^ ((k.1 / p ^ j.1) % p)))) := by
  let := valuedFieldStructure K
  change (((vfNatMul p vfOne).bdEqual vfZero).imp
      ((vfPIndepFormula p ν).imp (vfPPolyKExtremalFormula p ν).all).alls).Realize
      (default : Empty → K) (default : Fin 0 → K) ↔ _
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_vfNatMul, realize_vfOne, realize_vfZero, mul_one]
  refine imp_congr_right fun _ ↦ ?_
  change ((vfPIndepFormula p ν).imp (vfPPolyKExtremalFormula p ν).all).alls.Realize
    (default : Empty → K) ↔ _
  rw [BoundedFormula.realize_alls]
  simp_rw [BoundedFormula.realize_imp, realize_vfPIndepFormula, BoundedFormula.realize_all,
    realize_vfPPolyKExtremalFormula, Fin.snoc_last, Fin.snoc_castSucc]

/-- First-order theory in `valuedFieldLanguage` axiomatizing inseparably defectless valued fields
(**Kuhlmann, §14.2, Corollary 14.4**). -/
def inseparablyDefectlessTheory : valuedFieldLanguage.Theory :=
  { φ | ∃ p ν : ℕ, p.Prime ∧ φ = insepDefectlessSentence p ν }

private theorem c14_4_isInseparablyDefectless_of_charZero
    (K : Type u) [Field K] [ValuativeRel K] [CharZero K] :
    IsInseparablyDefectless K := by
  intro L _ hpi
  have : IsPurelyInseparable K L := hpi
  have hLbot : L = ⊥ := by
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K 1 (⟨x, hx⟩ : L)
    simp only [one_pow, pow_one] at hy
    exact IntermediateField.mem_bot.mpr ⟨y, congrArg Subtype.val hy⟩
  exact (isDefectlessIn_congr (IntermediateField.equivOfEq hLbot)).mpr
    (isDefectlessIn_bot K (AlgebraicClosure K))

private theorem c14_4_isKExtremal_pPolynomial_iff_of_basis
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : IntermediateField (pthPowers K p) K} {n m : ℕ}
    (bs : Module.Basis (Fin n) (pthPowers K p) L)
    (ms : Module.Basis (Fin m) (pthPowers K p) L) (b : K) :
    IsKExtremal (K := K) (pPolynomial p b (fun i ↦ (bs i : K))) ↔
      IsKExtremal (K := K) (pPolynomial p b (fun k ↦ (ms k : K))) := by
  have hiff : ∀ {r : ℕ} (e : Module.Basis (Fin r) (pthPowers K p) L),
      IsKExtremal (K := K) (pPolynomial p b (fun i ↦ (e i : K))) ↔
        ∃ c : L, ∀ c' : L, valuation K (b - (c : K)) ≤ valuation K (b - (c' : K)) := by
    intro r e
    have heval (a : Fin r → K) :
        ∃ c : L, ∑ i, (e i : K) * (a i) ^ p = (c : K) :=
      ⟨∑ i, (⟨(a i) ^ p, ⟨a i, rfl⟩⟩ : pthPowers K p) • e i, by
        change _ = L.val _
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩
    have hrepr (c : L) :
        ∃ a : Fin r → K, ∑ i, (e i : K) * (a i) ^ p = (c : K) := by
      refine ⟨fun i ↦ (frobeniusEquivPthPowers (K := K) (p := p)).symm (e.repr c i), ?_⟩
      have hsum := congrArg (IntermediateField.val L) (e.sum_repr c)
      rw [map_sum] at hsum
      change _ = L.val c
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi : ((frobeniusEquivPthPowers (K := K) (p := p)).symm (e.repr c i)) ^ p =
          (e.repr c i : K) :=
        congrArg Subtype.val
          ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply (e.repr c i))
      rw [hfi, mul_comm]
      rfl
    rw [isKExtremal_iff]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨c, hc⟩ := heval a
      refine ⟨c, fun c' ↦ ?_⟩
      obtain ⟨a', ha'⟩ := hrepr c'
      simpa only [eval_pPolynomial, hc, ha'] using ha a'
    · rintro ⟨c, hc⟩
      obtain ⟨a, ha⟩ := hrepr c
      refine ⟨a, fun a' ↦ ?_⟩
      obtain ⟨c', hc'⟩ := heval a'
      simpa only [eval_pPolynomial, ha, hc'] using hc c'
  exact (hiff bs).trans (hiff ms).symm

/-- **Kuhlmann, §14.2, Corollary 14.4**: a valued field `(K, v)` is a model of
`inseparablyDefectlessTheory` in the first-order language `(0, 1, +, -, ·, 𝒪)` if and only if
`(K, v)` is inseparably defectless. Thus "inseparably defectless" is an elementary property in
the language of valued fields. -/
theorem models_inseparablyDefectlessTheory_iff (K : Type u) [Field K] [ValuativeRel K] :
    (letI := valuedFieldStructure K; K ⊨ inseparablyDefectlessTheory) ↔
      IsInseparablyDefectless K := by
  let := valuedFieldStructure K
  have hmod : (K ⊨ inseparablyDefectlessTheory) ↔
      ∀ p ν : ℕ, p.Prime → (K ⊨ insepDefectlessSentence p ν) := by
    rw [inseparablyDefectlessTheory, Theory.model_iff]
    exact ⟨fun h p ν hp ↦ h _ ⟨p, ν, hp, rfl⟩,
      fun h _ ↦ by rintro ⟨p, ν, hp, rfl⟩; exact h p ν hp⟩
  rw [hmod]
  simp_rw [realize_insepDefectlessSentence]
  obtain ⟨q, hq⟩ := CharP.exists K
  have : CharP K q := hq
  rcases CharP.char_is_prime_or_zero K q with hprime | rfl
  · have : Fact q.Prime := ⟨hprime⟩
    rw [isInseparablyDefectless_iff_isKExtremal_pPolynomial (K := K) (p := q)]
    constructor
    · intro h L _ n bs b
      obtain ⟨ν, a, ms, hms⟩ := exists_pBasisMonom_basis (K := K) (p := q) L
      have hfun : (fun k ↦ (ms k : K)) = pBasisMonom (p := q) a := funext hms
      rw [c14_4_isKExtremal_pPolynomial_iff_of_basis bs ms b, hfun]
      have hli : LinearIndependent (pthPowers K q) (pBasisMonom (p := q) a) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        refine Fintype.linearIndependent_iff.mp ms.linearIndependent g ?_
        have hsum : (∑ i, g i • ms i : L).1 = ∑ i, g i • pBasisMonom (p := q) a i := by
          change L.val _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hms i]
          rfl
        exact Subtype.ext (hsum.trans hg)
      exact h q ν hprime (CharP.cast_eq_zero K q) a
        ((pBasisMonom_indep_iff (K := K) (p := q) a).mpr hli) b
    · intro h p ν hp hp0 a hindep b
      obtain rfl : q = p :=
        (Nat.prime_dvd_prime_iff_eq hprime hp).mp ((CharP.cast_eq_zero_iff K q p).mp hp0)
      have hli : LinearIndependent (pthPowers K q) (pBasisMonom (p := q) a) :=
        (pBasisMonom_indep_iff (K := K) (p := q) a).mp hindep
      obtain ⟨hfin, ms, hms⟩ := pBasisMonom_adjoin_basis (K := K) (p := q) a hli
      have := hfin
      have hfun : (fun k ↦ (ms k : K)) = pBasisMonom (p := q) a := funext hms
      change IsKExtremal (K := K) (pPolynomial q b (pBasisMonom (p := q) a))
      rw [← hfun]
      exact h (IntermediateField.adjoin (pthPowers K q) (Set.range a)) ms b
  · have : CharZero K := CharP.charP_to_charZero K
    exact ⟨fun _ ↦ c14_4_isInseparablyDefectless_of_charZero K,
      fun _ p _ hp hp0 ↦ absurd hp0 (Nat.cast_ne_zero.mpr hp.ne_zero)⟩

end ValuativeRel
