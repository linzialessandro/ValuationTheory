/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Dimension.Finrank
/-!
# Additive polynomials from finite subgroups and finite reduction of (12.9)

Pure field-theory results from Kuhlmann, *Valuation Theory*, Ch. 12:
* **Lemma 12.3 (a)**: `∏ a ∈ S, (X - C a)` for a finite additive subgroup `S` in char `p` is a
  monic additive `p`-polynomial.
* **Lemma 12.25**: if `L / K` satisfies (12.9) with Galois `K' / K`, `K'` may be chosen finite.
-/
@[expose] public section
open Polynomial IntermediateField
namespace FieldTheory
/-! ### Part 1: Kuhlmann, Lemma 12.3 (a) -/
private lemma zmod_pow_prime {p : ℕ} [Fact p.Prime] (c : ZMod p) : c ^ p = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  induction n with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
private lemma zmod_pow_prime_pow {p : ℕ} [Fact p.Prime] (c : ZMod p) (i : ℕ) :
    c ^ p ^ i = c := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, zmod_pow_prime]
private lemma sum_pow_char {R ι : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (s : Finset ι) (f : ι → R) : (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
private lemma prod_X_sub_C_zmod_mul {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (u : Ω) :
    ∏ c : ZMod p, (X - C (ZMod.castHom (dvd_refl p) Ω c * u)) =
      X ^ p - C (u ^ (p - 1)) * X := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set f := ZMod.castHom (dvd_refl p) Ω
  by_cases hu : u = 0
  · subst hu; simp [zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), ZMod.card]
  · set P : Ω[X] := ∏ c : ZMod p, (X - C (f c * u))
    set Q : Ω[X] := X ^ p - C (u ^ (p - 1)) * X
    rw [← sub_eq_zero]
    have hP_monic : P.Monic := monic_prod_X_sub_C (fun c : ZMod p ↦ f c * u) Finset.univ
    have hP_deg : P.natDegree = p := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        ZMod.card]
    have hf_inj : Function.Injective (fun c : ZMod p ↦ f c * u) :=
      fun _ _ h ↦ f.injective (mul_right_cancel₀ hu h)
    have heval : ∀ c : ZMod p, (P - Q).eval (f c * u) = 0 := fun c ↦ by
      rw [eval_sub, sub_eq_zero]
      have hP0 : P.eval (f c * u) = 0 := by
        change (evalRingHom (f c * u)) (∏ d : ZMod p, (X - C (f d * u))) = 0
        rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
      have hQ0 : Q.eval (f c * u) = 0 := by
        simp only [Q, eval_sub, eval_pow, eval_mul, eval_C, eval_X, mul_pow, ← map_pow,
          zmod_pow_prime]
        have hup : u ^ (p - 1) * u = u ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
        rw [← mul_assoc, mul_comm (u ^ (p - 1)) (f c), mul_assoc, hup, sub_self]
      rw [hP0, hQ0]
    have hdeg : (P - Q).natDegree < Fintype.card (ZMod p) := by
      rw [ZMod.card]; by_contra h; push Not at h
      have hcoeff : (P - Q).coeff (P - Q).natDegree = 0 := by
        rw [coeff_sub]
        have hQ : Q.coeff (P - Q).natDegree = if (P - Q).natDegree = p then 1 else 0 := by
          have hne : (P - Q).natDegree ≠ 1 := ne_of_gt (lt_of_lt_of_le hp.one_lt h)
          simp only [Q, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, hne.symm, ↓reduceIte,
            mul_zero, sub_zero]
        rcases eq_or_lt_of_le h with heq | hlt
        · rw [hQ, show (if (P - Q).natDegree = p then (1 : Ω) else 0) = 1 by simp [heq.symm],
            ← heq, ← hP_deg]
          have h1 : P.coeff P.natDegree = 1 := hP_monic
          rw [h1, sub_self]
        · rw [hQ, show (if (P - Q).natDegree = p then (1 : Ω) else 0) = 0 by simp [ne_of_gt hlt],
            coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hlt), sub_zero]
      rw [leadingCoeff_eq_zero.mp hcoeff, natDegree_zero] at h
      exact not_lt_of_ge h hp.pos
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hf_inj heval hdeg
private lemma comp_X_sub_C_of_support_pow {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {A : Ω[X]} (hA : ∀ n ∈ A.support, ∃ i : ℕ, n = p ^ i) (a : Ω) :
    A.comp (X - C a) = A - C (A.eval a) := by
  have : CharP Ω[X] p := charP_of_injective_ringHom C_injective p
  rw [comp_eq_sum_left]
  conv_rhs => lhs; rw [← A.comp_X, comp_eq_sum_left]
  conv_rhs => rhs; rw [eval_eq_sum]
  simp only [Polynomial.sum, map_sum]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hA n hn
  rw [sub_pow_char_pow_of_commute p i (Commute.all X (C a)), mul_sub, ← C_pow, ← C_mul]
private lemma eval_zmod_mul_of_support_pow {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] {A : Ω[X]} (hA : ∀ n ∈ A.support, ∃ i : ℕ, n = p ^ i) (c : ZMod p) (v : Ω) :
    A.eval (ZMod.castHom (dvd_refl p) Ω c * v) = ZMod.castHom (dvd_refl p) Ω c * A.eval v := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hA n hn
  rw [mul_pow, ← map_pow, zmod_pow_prime_pow, mul_left_comm]
private lemma support_pow_char_sub_C_mul {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {A : Ω[X]} (hA : ∀ n ∈ A.support, ∃ i : ℕ, n = p ^ i) (c : Ω) :
    ∀ n ∈ (A ^ p - C c * A).support, ∃ i : ℕ, n = p ^ i := by
  have : CharP Ω[X] p := charP_of_injective_ringHom C_injective p
  have hAp : ∀ n ∈ (A ^ p).support, ∃ i : ℕ, n = p ^ i := by
    have heq : A ^ p = ∑ k ∈ A.support, C (A.coeff k ^ p) * X ^ (k * p) := by
      conv_lhs => rw [← A.comp_X, comp_eq_sum_left, Polynomial.sum]
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← C_pow, ← pow_mul]
    rw [heq]; intro n hn
    rw [mem_support_iff, finsetSum_coeff] at hn
    obtain ⟨k, hk, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨i, rfl⟩ := hA k hk
    rw [coeff_C_mul, coeff_X_pow] at hkn
    split_ifs at hkn with h
    · exact ⟨i + 1, h.trans (pow_succ p i).symm⟩
    · simp at hkn
  intro n hn
  rw [mem_support_iff, coeff_sub, coeff_C_mul] at hn
  by_cases h1 : (A ^ p).coeff n ≠ 0
  · exact hAp n (mem_support_iff.mpr h1)
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hn
    exact hA n (mem_support_iff.mpr (right_ne_zero_of_mul hn))
private lemma support_prod_X_sub_C_pow {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (n : ℕ) : ∀ (S : AddSubgroup Ω) [Fintype S], Fintype.card S = n →
    ∀ k ∈ (∏ a : S, (X - C (a : Ω))).support, ∃ i : ℕ, k = p ^ i := by
  refine Nat.strong_induction_on n fun n ih S _ hcard ↦ ?_
  by_cases hS : S = ⊥
  · have hprod : (∏ a : S, (X - C (a : Ω))) = X := by
      rw [Finset.prod_eq_single ⟨0, S.zero_mem⟩]
      · simp
      · exact fun a _ ha ↦ absurd (Subtype.ext (by simpa [hS] using a.2)) ha
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hprod]; intro k hk; rw [mem_support_iff, coeff_X] at hk
    split_ifs at hk with h
    · exact ⟨0, h.symm.trans (pow_zero p).symm⟩
    · exact absurd rfl hk
  · have ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h
      exact hS (AddSubgroup.ext fun x ↦ ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ S.zero_mem⟩)
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let : Algebra (ZMod p) Ω := (ZMod.castHom (dvd_refl p) Ω).toAlgebra
    let M : Submodule (ZMod p) Ω :=
      { S with smul_mem' := fun c x hx ↦ zmod_smul_mem (show x ∈ S from hx) c }
    let vM : M := ⟨v, hvS⟩
    let L : Submodule (ZMod p) M := Submodule.span (ZMod p) {vM}
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    let S₀ : AddSubgroup Ω := (W.map M.subtype).toAddSubgroup
    have hS₀_le : S₀ ≤ S := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have : Fintype S₀ := @Fintype.ofFinite S₀ (Finite.of_injective
      (fun a : S₀ ↦ (⟨a.1, hS₀_le a.2⟩ : S))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → Ω) h)))
    let f : S₀ × ZMod p → S := fun ⟨a, c⟩ ↦
      ⟨(a : Ω) + c • v, S.add_mem (hS₀_le a.2) (zmod_smul_mem hvS c)⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨a₁, ha₁⟩, c₁⟩ ⟨⟨a₂, ha₂⟩, c₂⟩ heq
      have h1 : a₁ + c₁ • v = a₂ + c₂ • v := congrArg Subtype.val heq
      have h2 : a₁ - a₂ = (c₂ - c₁) • v := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add, h1, add_comm]
      obtain ⟨w₁, hw₁, rfl⟩ := ha₁; obtain ⟨w₂, hw₂, rfl⟩ := ha₂
      have hzeroM : (c₂ - c₁) • vM = 0 := by
        have hinf : (c₂ - c₁) • vM ∈ L ⊓ W :=
          ⟨L.smul_mem (c₂ - c₁) (Submodule.subset_span rfl),
            (Subtype.ext h2.symm : (c₂ - c₁) • vM = w₁ - w₂) ▸ W.sub_mem hw₁ hw₂⟩
        rwa [hLW.inf_eq_bot, Submodule.mem_bot] at hinf
      have hzero : (algebraMap (ZMod p) Ω) (c₂ - c₁) * v = 0 := by
        have h' : (c₂ - c₁) • v = 0 := congrArg (Subtype.val : M → Ω) hzeroM
        rwa [Algebra.smul_def] at h'
      have hc : c₁ = c₂ := (sub_eq_zero.mp ((algebraMap (ZMod p) Ω).injective
        (by rw [map_zero]; exact (mul_eq_zero.mp hzero).resolve_right hv0))).symm
      subst hc; exact Prod.ext (Subtype.ext (add_right_cancel h1)) rfl
    have hf_surj : Function.Surjective f := fun x ↦ by
      have hx : (⟨x.1, x.2⟩ : M) ∈ L ⊔ W := by rw [hLW.sup_eq_top]; trivial
      obtain ⟨l, hl, w, hw, hlw⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hl
      refine ⟨⟨⟨w.1, ⟨w, hw, rfl⟩⟩, c⟩, Subtype.ext ?_⟩
      change w.1 + c • v = x.1; rw [add_comm]; exact congrArg Subtype.val hlw
    let e : S₀ × ZMod p ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hlt : Fintype.card S₀ < n := by
      rw [← hcard, ← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
      exact lt_mul_of_one_lt_right
        (Fintype.card_pos_iff.mpr ⟨⟨0, S₀.zero_mem⟩⟩) (Fact.out : p.Prime).one_lt
    set A₀ : Ω[X] := ∏ a : S₀, (X - C (a : Ω))
    have hA₀ : ∀ k ∈ A₀.support, ∃ i : ℕ, k = p ^ i := ih (Fintype.card S₀) hlt S₀ rfl
    have hprod : ∏ x : S, (X - C (x : Ω)) = A₀ ^ p - C (A₀.eval v ^ (p - 1)) * A₀ :=
      calc ∏ x : S, (X - C (x : Ω))
          = ∏ y : S₀ × ZMod p, (X - C ((e y : S) : Ω)) :=
            (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
        _ = ∏ c : ZMod p, ∏ a : S₀, (X - C ((a : Ω) + c • v)) := by
            rw [Fintype.prod_prod_type_right]; rfl
        _ = ∏ c : ZMod p, A₀.comp (X - C (c • v)) := Finset.prod_congr rfl fun c _ ↦ by
            change _ = (eval₂RingHom C (X - C (c • v))) (∏ a : S₀, (X - C (a : Ω)))
            rw [map_prod]
            exact Finset.prod_congr rfl fun a _ ↦ by
              rw [coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, map_add, ← sub_sub,
                sub_right_comm]
        _ = ∏ c : ZMod p, (A₀ - C (A₀.eval (c • v))) :=
            Finset.prod_congr rfl fun c _ ↦ comp_X_sub_C_of_support_pow hA₀ _
        _ = ∏ c : ZMod p, (A₀ - C (ZMod.castHom (dvd_refl p) Ω c * A₀.eval v)) :=
            Finset.prod_congr rfl fun c _ ↦ by
              change A₀ - C (A₀.eval (ZMod.castHom (dvd_refl p) Ω c * v)) = _
              rw [eval_zmod_mul_of_support_pow hA₀]
        _ = (∏ c : ZMod p, (X - C (ZMod.castHom (dvd_refl p) Ω c * A₀.eval v))).comp A₀ := by
            change _ = (eval₂RingHom C A₀) _; rw [map_prod]
            exact Finset.prod_congr rfl fun c _ ↦ by
              rw [coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C]
        _ = (X ^ p - C (A₀.eval v ^ (p - 1)) * X).comp A₀ := by rw [prod_X_sub_C_zmod_mul]
        _ = A₀ ^ p - C (A₀.eval v ^ (p - 1)) * A₀ := by
            change (eval₂RingHom C A₀) (X ^ p - C (A₀.eval v ^ (p - 1)) * X) = _
            simp only [map_sub, map_pow, map_mul, coe_eval₂RingHom, eval₂_X, eval₂_C]
    rw [hprod]; exact support_pow_char_sub_C_mul hA₀ (A₀.eval v ^ (p - 1))
/-- **Kuhlmann, Lemma 12.3 (a)**: if `S` is a finite additive subgroup of a field `Ω` of prime
characteristic `p`, then `A(X) = ∏ a ∈ S, (X - C a)` is a monic additive `p`-polynomial:
every exponent in `A.support` is a power of `p` and `A.coeff 0 = 0`. -/
theorem prod_X_sub_C_isAdditivePoly {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (S : AddSubgroup Ω) [Fintype S] :
    let A : Ω[X] := ∏ a : S, (X - C (a : Ω))
    A.Monic ∧ (∀ n ∈ A.support, ∃ i : ℕ, n = p ^ i) ∧ A.coeff 0 = 0 := by
  refine ⟨monic_prod_X_sub_C (fun a : S ↦ (a : Ω)) Finset.univ,
    support_prod_X_sub_C_pow (Fintype.card S) S rfl, ?_⟩
  rw [coeff_zero_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, S.zero_mem⟩ : S)) (by simp)
/-! ### Part 2: Kuhlmann, Condition (12.9) and Lemma 12.25 -/
/-- **Kuhlmann, §12.6, condition (12.9)**: `K' / K` is Galois, `L ⊓ K' = ⊥` (linear
disjointness since `K' / K` is Galois), `L ⊔ K' / K` is Galois, and `(L ⊔ K') / K'` is a
finite Galois `p`-elementary extension (abelian Galois group of exponent dividing `p`). -/
structure Condition12_9 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (L K' : IntermediateField K Ω) : Prop where
  isGalois_K' : IsGalois K K'
  inf_eq_bot : L ⊓ K' = ⊥
  isGalois_sup : IsGalois K ↥(L ⊔ K')
  finiteDimensional_sup : FiniteDimensional K' (extendScalars (le_sup_right : K' ≤ L ⊔ K'))
  isGalois_sup_K' : IsGalois K' (extendScalars (le_sup_right : K' ≤ L ⊔ K'))
  comm_gal : IsMulCommutative
    (extendScalars (le_sup_right : K' ≤ L ⊔ K') ≃ₐ[K'] extendScalars (le_sup_right : K' ≤ L ⊔ K'))
  pow_gal : ∀ σ : extendScalars (le_sup_right : K' ≤ L ⊔ K') ≃ₐ[K']
    extendScalars (le_sup_right : K' ≤ L ⊔ K'), σ ^ p = 1
private lemma mem_sup_iff_mul_of_normal {G : Type*} [Group G] (H N : Subgroup G) [hN : N.Normal]
    (σ : G) : σ ∈ H ⊔ N ↔ ∃ a ∈ H, ∃ b ∈ N, a * b = σ := by
  refine ⟨fun hσ ↦ ?_,
    fun ⟨_, ha, _, hb, h⟩ ↦ h ▸ (H ⊔ N).mul_mem ((le_sup_left : H ≤ H ⊔ N) ha)
      ((le_sup_right : N ≤ H ⊔ N) hb)⟩
  let M : Subgroup G :=
    { carrier := {x | ∃ a ∈ H, ∃ b ∈ N, a * b = x}
      one_mem' := ⟨1, H.one_mem, 1, N.one_mem, one_mul 1⟩
      mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * a₂, H.mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂,
          N.mul_mem (by simpa using hN.conj_mem b₁ hb₁ a₂⁻¹) hb₂,
          by rw [← h₁, ← h₂]; simp only [mul_assoc, mul_inv_cancel_left]⟩
      inv_mem' := fun ⟨a, ha, b, hb, h⟩ ↦
        ⟨a⁻¹, H.inv_mem ha, a * b⁻¹ * a⁻¹, hN.conj_mem b⁻¹ (N.inv_mem hb) a,
          by rw [← h]; simp only [mul_inv_rev, ← mul_assoc, inv_mul_cancel, one_mul]⟩ }
  exact (sup_le (fun a ha ↦ ⟨a, ha, 1, N.one_mem, mul_one a⟩)
    (fun b hb ↦ ⟨1, H.one_mem, b, hb, one_mul b⟩) : H ⊔ N ≤ M) hσ
/-- **Kuhlmann, §12.6, Lemma 12.25**: if `L / K` satisfies condition (12.9) with a (possibly
infinite) Galois extension `K' / K`, then there exists a **finite** Galois subextension
`K₀ ≤ K'` of `K' / K` such that `Condition12_9 p L K₀` holds (and hence `L / K` and
`(L ⊔ K₀) / K` are finite). -/
theorem lemma12_25 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {p : ℕ} {L K' : IntermediateField K Ω} (h : Condition12_9 p L K') :
    ∃ K₀ : IntermediateField K Ω, K₀ ≤ K' ∧ FiniteDimensional K K₀ ∧ Condition12_9 p L K₀ := by
  let L' : IntermediateField K Ω := L ⊔ K'
  have : IsGalois K L' := h.isGalois_sup
  let L_in : IntermediateField K L' := IntermediateField.restrict (le_sup_left : L ≤ L')
  let K'_in : IntermediateField K L' := IntermediateField.restrict (le_sup_right : K' ≤ L')
  have hsup_top : L_in ⊔ K'_in = ⊤ := eq_top_iff.mpr fun x _ ↦ (mem_lift x).mp <|
    (sup_le
      (fun y hy ↦ (mem_lift ⟨y, (le_sup_left : L ≤ L') hy⟩).mpr
        ((le_sup_left : L_in ≤ L_in ⊔ K'_in) ((mem_restrict _ _).mpr hy)))
      (fun y hy ↦ (mem_lift ⟨y, (le_sup_right : K' ≤ L') hy⟩).mpr
        ((le_sup_right : K'_in ≤ L_in ⊔ K'_in) ((mem_restrict _ _).mpr hy))) :
      L' ≤ IntermediateField.lift (L_in ⊔ K'_in)) x.2
  have hinf_bot : L_in ⊓ K'_in = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      (h.inf_eq_bot ▸ ⟨(mem_restrict _ _).mp hx.1, (mem_restrict _ _).mp hx.2⟩ :
        x.1 ∈ (⊥ : IntermediateField K Ω))
    exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩
  let N : Subgroup (L' ≃ₐ[K] L') := K'_in.fixingSubgroup
  let H : Subgroup (L' ≃ₐ[K] L') := L_in.fixingSubgroup
  let eN : N ≃* (extendScalars (le_sup_right : K' ≤ L') ≃ₐ[K']
      extendScalars (le_sup_right : K' ≤ L')) :=
    { toFun := fun σ ↦
        { σ.1.toRingEquiv with
          commutes' := fun k ↦ (IntermediateField.mem_fixingSubgroup_iff K'_in σ.1).mp σ.2
            ⟨k.1, (le_sup_right : K' ≤ L') k.2⟩ ((mem_restrict _ _).mpr k.2) }
      invFun := fun τ ↦
        ⟨{ τ.toRingEquiv with commutes' := fun c ↦ τ.commutes (algebraMap K K' c) },
         (IntermediateField.mem_fixingSubgroup_iff K'_in _).mpr fun y hy ↦
           τ.commutes ⟨y.1, (mem_restrict _ _).mp hy⟩⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have : FiniteDimensional K' (extendScalars (le_sup_right : K' ≤ L')) := h.finiteDimensional_sup
  have : Finite N :=
    let := AlgEquiv.fintype K' (extendScalars (le_sup_right : K' ≤ L'))
    Finite.of_equiv _ eN.symm.toEquiv
  have hN_comm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb ↦ by
    have hmul := h.comm_gal.is_comm.comm (eN ⟨a, ha⟩) (eN ⟨b, hb⟩)
    rw [← map_mul, ← map_mul] at hmul; exact congrArg Subtype.val (eN.injective hmul)
  have hN_pow : ∀ σ ∈ N, σ ^ p = 1 := fun σ hσ ↦ by
    have hp := h.pow_gal (eN ⟨σ, hσ⟩)
    rw [← map_pow, ← map_one eN] at hp; exact congrArg Subtype.val (eN.injective hp)
  have hN_norm : N.Normal := by
    have : IsGalois K K' := h.isGalois_K'
    have : IsGalois K K'_in := IsGalois.of_algEquiv (restrictAlgEquiv (le_sup_right : K' ≤ L'))
    exact (InfiniteGalois.normal_iff_isGalois K'_in).mpr inferInstance
  have hHN_inf : H ⊓ N = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_sup, hsup_top, IntermediateField.fixingSubgroup_top]
  have hHN_closed : IsClosed ((H ⊔ N : Subgroup (L' ≃ₐ[K] L')) : Set (L' ≃ₐ[K] L')) := by
    have hHN_set : ((H ⊔ N : Subgroup (L' ≃ₐ[K] L')) : Set (L' ≃ₐ[K] L')) =
        ⋃ b : N, (Homeomorph.mulRight b.1 : (L' ≃ₐ[K] L') → (L' ≃ₐ[K] L')) ''
          (H : Set (L' ≃ₐ[K] L')) := Set.ext fun σ ↦ by
      simp only [SetLike.mem_coe, mem_sup_iff_mul_of_normal, Set.mem_iUnion, Set.mem_image,
        Homeomorph.coe_mulRight]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨⟨b, hb⟩, a, ha, h⟩,
        fun ⟨b, a, ha, h⟩ ↦ ⟨a, ha, b.1, b.2, h⟩⟩
    rw [hHN_set]
    exact isClosed_iUnion_of_finite fun b ↦
      (Homeomorph.mulRight b.1).isClosed_image.mpr (InfiniteGalois.fixingSubgroup_isClosed L_in)
  have hHN_top : H ⊔ N = ⊤ := by
    have hfix : IntermediateField.fixedField (H ⊔ N) = ⊥ := eq_bot_iff.mpr <|
      (le_inf (fixedField_le le_sup_left) (fixedField_le le_sup_right)).trans <| by
        rw [InfiniteGalois.fixedField_fixingSubgroup L_in,
          InfiniteGalois.fixedField_fixingSubgroup K'_in, hinf_bot]
    have hcl := InfiniteGalois.fixingSubgroup_fixedField (⟨H ⊔ N, hHN_closed⟩ : ClosedSubgroup _)
    rw [hfix, IntermediateField.fixingSubgroup_bot] at hcl; exact hcl.symm
  have hG_decomp : ∀ σ : L' ≃ₐ[K] L', ∃ a ∈ H, ∃ b ∈ N, a * b = σ := fun σ ↦
    (mem_sup_iff_mul_of_normal H N σ).mp (hHN_top ▸ Subgroup.mem_top σ)
  let N₀ : Subgroup (L' ≃ₐ[K] L') := Subgroup.centralizer (N : Set (L' ≃ₐ[K] L'))
  have : N₀.Normal := Subgroup.normal_centralizer
  have hN_le_N₀ : N ≤ N₀ := fun a ha b hb ↦ hN_comm b hb a ha
  have : T2Space (L' ≃ₐ[K] L') := krullTopology_t2
  let ψ : (L' ≃ₐ[K] L') → (N → N) := fun σ τ ↦ ⟨σ * τ.1 * σ⁻¹, hN_norm.conj_mem τ.1 τ.2 σ⟩
  have hfiber_closed : ∀ f : N → N, IsClosed (ψ ⁻¹' {f}) := fun f ↦ by
    have heq : ψ ⁻¹' {f} = ⋂ τ : N, {σ : L' ≃ₐ[K] L' | σ * τ.1 * σ⁻¹ = (f τ).1} :=
      Set.ext fun σ ↦ by simp [funext_iff, Subtype.ext_iff, ψ]
    rw [heq]; exact isClosed_iInter fun τ ↦
      isClosed_eq ((continuous_id.mul continuous_const).mul continuous_inv) continuous_const
  have hN₀_fiber : (N₀ : Set (L' ≃ₐ[K] L')) = ψ ⁻¹' {id} := Set.ext fun σ ↦ by
    simp only [SetLike.mem_coe, N₀, Subgroup.mem_centralizer_iff, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, Subtype.ext_iff, id_eq, ψ]
    exact ⟨fun hσ τ ↦ by rw [mul_inv_eq_iff_eq_mul, (hσ τ.1 τ.2).symm],
      fun hσ τ hτ ↦ (mul_inv_eq_iff_eq_mul.mp (hσ ⟨τ, hτ⟩)).symm⟩
  have hN₀_closed : IsClosed (N₀ : Set (L' ≃ₐ[K] L')) := hN₀_fiber ▸ hfiber_closed id
  have hN₀_open : IsOpen (N₀ : Set (L' ≃ₐ[K] L')) := by
    rw [← isClosed_compl_iff]
    have hcompl : (N₀ : Set (L' ≃ₐ[K] L'))ᶜ =
        ⋃ f ∈ ({f : N → N | f ≠ id} : Set (N → N)), ψ ⁻¹' {f} := Set.ext fun σ ↦ by
      simp only [Set.mem_compl_iff, hN₀_fiber, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ ⟨ψ σ, hne, rfl⟩, fun ⟨_, hf, heq⟩ ↦ heq ▸ hf⟩
    rw [hcompl]; exact (Set.toFinite _).isClosed_biUnion fun f _ ↦ hfiber_closed f
  let K₀_in : IntermediateField K L' := IntermediateField.fixedField N₀
  have hK₀_fix : K₀_in.fixingSubgroup = N₀ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N₀, hN₀_closed⟩
  have hK₀_in_fg : FiniteDimensional K K₀_in ∧ IsGalois K K₀_in :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois K₀_in).mp
      (hK₀_fix.symm ▸ ⟨hN₀_open, inferInstance⟩)
  have := hK₀_in_fg.1; have := hK₀_in_fg.2
  have hK₀_in_le : K₀_in ≤ K'_in :=
    InfiniteGalois.fixedField_fixingSubgroup K'_in ▸ fixedField_le hN_le_N₀
  let L₀_in : IntermediateField K L' := L_in ⊔ K₀_in
  have hL₀_fix : L₀_in.fixingSubgroup = H ⊓ N₀ := by rw [fixingSubgroup_sup, hK₀_fix]
  have hHN₀_norm : (H ⊓ N₀).Normal := ⟨fun τ ⟨hτH, hτN₀⟩ σ ↦ by
    refine ⟨?_, (inferInstance : N₀.Normal).conj_mem τ hτN₀ σ⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hG_decomp σ
    have hconj : a * b * τ * (a * b)⁻¹ = a * τ * a⁻¹ := by
      calc a * b * τ * (a * b)⁻¹ = a * (b * τ) * b⁻¹ * a⁻¹ := by group
        _ = a * (τ * b) * b⁻¹ * a⁻¹ := by rw [hτN₀ b hb]
        _ = a * τ * a⁻¹ := by group
    rw [hconj]; exact H.mul_mem (H.mul_mem ha hτH) (H.inv_mem ha)⟩
  have hL₀_in_gal : IsGalois K L₀_in :=
    (InfiniteGalois.normal_iff_isGalois L₀_in).mp (hL₀_fix.symm ▸ hHN₀_norm)
  let K₀ : IntermediateField K Ω := IntermediateField.lift K₀_in
  have hK₀_le_K' : K₀ ≤ K' := fun x hx ↦
    (mem_restrict _ _).mp (hK₀_in_le ((mem_lift ⟨x, lift_le K₀_in hx⟩).mp hx))
  have hK₀_fin : FiniteDimensional K K₀ :=
    Module.Finite.equiv (IntermediateField.liftAlgEquiv K₀_in).toLinearEquiv
  have hK₀_gal : IsGalois K K₀ := IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv K₀_in)
  have hL₀_le_L' : L ⊔ K₀ ≤ L' := sup_le le_sup_left (hK₀_le_K'.trans le_sup_right)
  have hL₀_eq : IntermediateField.lift L₀_in = L ⊔ K₀ := le_antisymm
    (fun x hx ↦ (mem_restrict _ _).mp <| (sup_le
      (fun y hy ↦ (mem_restrict _ _).mpr ((le_sup_left : L ≤ L ⊔ K₀) ((mem_restrict _ _).mp hy)))
      (fun y hy ↦ (mem_restrict _ _).mpr ((le_sup_right : K₀ ≤ L ⊔ K₀) ((mem_lift y).mpr hy))) :
      L₀_in ≤ IntermediateField.restrict hL₀_le_L') ((mem_lift ⟨x, lift_le L₀_in hx⟩).mp hx))
    (sup_le
      (fun x hx ↦ (mem_lift ⟨x, (le_sup_left : L ≤ L') hx⟩).mpr
        ((le_sup_left : L_in ≤ L₀_in) ((mem_restrict _ _).mpr hx)))
      (fun x hx ↦ (mem_lift ⟨x, lift_le K₀_in hx⟩).mpr
        ((le_sup_right : K₀_in ≤ L₀_in) ((mem_lift ⟨x, lift_le K₀_in hx⟩).mp hx))))
  have hL₀_gal : IsGalois K ↥(L ⊔ K₀) :=
    IsGalois.of_algEquiv ((IntermediateField.liftAlgEquiv L₀_in).trans (equivOfEq hL₀_eq))
  let eExt : ↥(L ⊔ K₀) ≃ₐ[K] ↥(extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hgal_ext : IsGalois K ↥(extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) :=
    IsGalois.of_algEquiv eExt
  have hgal_top : IsGalois K₀ (extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) :=
    IsGalois.tower_top_of_isGalois K K₀ _
  have hmem_L₀_in : ∀ x (hx : x ∈ L ⊔ K₀), (⟨x, hL₀_le_L' hx⟩ : L') ∈ L₀_in := fun x hx ↦
    (mem_lift ⟨x, hL₀_le_L' hx⟩).mp (hL₀_eq.symm ▸ hx)
  have hstab_in : ∀ (σ : L' ≃ₐ[K] L') {y : L'}, y ∈ L₀_in → σ y ∈ L₀_in := fun σ y hy ↦ by
    have hcomm := AlgEquiv.restrictNormal_commutes σ L₀_in ⟨y, hy⟩
    change (AlgEquiv.restrictNormal σ L₀_in ⟨y, hy⟩).1 = σ y at hcomm
    rw [← hcomm]; exact (AlgEquiv.restrictNormal σ L₀_in ⟨y, hy⟩).2
  have hstab : ∀ (σ : L' ≃ₐ[K] L') (x : Ω) (hx : x ∈ L ⊔ K₀),
      (σ ⟨x, hL₀_le_L' hx⟩).1 ∈ L ⊔ K₀ := fun σ x hx ↦
    hL₀_eq ▸ (mem_lift _).mpr (hstab_in σ (hmem_L₀_in x hx))
  let φ : N →* (extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀) ≃ₐ[K₀]
      extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ.1 ⟨x.1, hL₀_le_L' x.2⟩).1, hstab σ.1 x.1 x.2⟩
          invFun := fun x ↦ ⟨(σ.1.symm ⟨x.1, hL₀_le_L' x.2⟩).1, hstab σ.1.symm x.1 x.2⟩
          left_inv := fun x ↦ Subtype.ext (congrArg (Subtype.val : L' → Ω)
            (σ.1.symm_apply_apply ⟨x.1, hL₀_le_L' x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg (Subtype.val : L' → Ω)
            (σ.1.apply_symm_apply ⟨x.1, hL₀_le_L' x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg (Subtype.val : L' → Ω)
            (map_mul σ.1 ⟨x.1, hL₀_le_L' x.2⟩ ⟨y.1, hL₀_le_L' y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg (Subtype.val : L' → Ω)
            (map_add σ.1 ⟨x.1, hL₀_le_L' x.2⟩ ⟨y.1, hL₀_le_L' y.2⟩))
          commutes' := fun k ↦ Subtype.ext <| congrArg (Subtype.val : L' → Ω) <|
            (IntermediateField.mem_fixingSubgroup_iff K₀_in σ.1).mp
              (hK₀_fix.symm ▸ hN_le_N₀ σ.2) _ ((mem_lift ⟨k.1, lift_le K₀_in k.2⟩).mp k.2) }
      map_one' := AlgEquiv.ext fun _ ↦ rfl, map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun σ₁ σ₂ heq ↦ by
    suffices h1 : σ₁.1⁻¹ * σ₂.1 = 1 from Subtype.ext (inv_mul_eq_one.mp h1)
    have hmemH : σ₁.1⁻¹ * σ₂.1 ∈ H := (IntermediateField.mem_fixingSubgroup_iff L_in _).mpr
      fun y hy ↦ by
        have hact : σ₁.1 y = σ₂.1 y := Subtype.ext <|
          congrArg (fun f ↦ (f ⟨y.1, (le_sup_left : L ≤ L ⊔ K₀) ((mem_restrict _ _).mp hy)⟩).1) heq
        change σ₁.1.symm (σ₂.1 y) = y; rw [← hact, σ₁.1.symm_apply_apply]
    have hinf : σ₁.1⁻¹ * σ₂.1 ∈ H ⊓ N := ⟨hmemH, N.mul_mem (N.inv_mem σ₁.2) σ₂.2⟩
    rwa [hHN_inf, Subgroup.mem_bot] at hinf
  have hφ_surj : Function.Surjective φ := fun τ ↦ by
    let eL₀ : L₀_in ≃ₐ[K] ↥(extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) :=
      ((IntermediateField.liftAlgEquiv L₀_in).trans (equivOfEq hL₀_eq)).trans eExt
    let τ_in : L₀_in ≃ₐ[K] L₀_in :=
      { (eL₀.toRingEquiv.trans τ.toRingEquiv).trans eL₀.symm.toRingEquiv with
        commutes' := fun c ↦ by
          change eL₀.symm (τ (eL₀ (algebraMap K L₀_in c))) = algebraMap K L₀_in c
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K K₀, τ.commutes,
            ← IsScalarTower.algebraMap_apply K K₀, ← AlgEquiv.commutes eL₀,
            eL₀.symm_apply_apply] }
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective L' τ_in
    have hσN₀ : σ ∈ N₀ := (hK₀_fix.symm ▸ (IntermediateField.mem_fixingSubgroup_iff K₀_in σ).mpr
      fun y hy ↦ by
        have hy_L₀ : y ∈ L₀_in := (le_sup_right : K₀_in ≤ L₀_in) hy
        have hτy : (τ_in ⟨y, hy_L₀⟩).1 = y := Subtype.ext <|
          congrArg (Subtype.val : ↥(extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) → Ω) <|
          τ.commutes ⟨y.1, (mem_lift y).mpr hy⟩
        have hcomm := AlgEquiv.restrictNormal_commutes σ L₀_in ⟨y, hy_L₀⟩
        change (AlgEquiv.restrictNormal σ L₀_in ⟨y, hy_L₀⟩).1 = σ y at hcomm
        rw [← hcomm]
        exact (congrArg (fun f : L₀_in ≃ₐ[K] L₀_in ↦ (f ⟨y, hy_L₀⟩).1) hσ).trans hτy)
    obtain ⟨a, haH, b, hbN, rfl⟩ := hG_decomp σ
    have haL₀ : a ∈ L₀_in.fixingSubgroup := hL₀_fix.symm ▸ ⟨haH,
      (mul_inv_cancel_right a b) ▸ N₀.mul_mem hσN₀ (N₀.inv_mem (hN_le_N₀ hbN))⟩
    refine ⟨⟨b, hbN⟩, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
    have hx_in : (⟨x.1, hL₀_le_L' x.2⟩ : L') ∈ L₀_in := hmem_L₀_in x.1 x.2
    have hab : (a * b) ⟨x.1, hL₀_le_L' x.2⟩ = b ⟨x.1, hL₀_le_L' x.2⟩ :=
      (IntermediateField.mem_fixingSubgroup_iff L₀_in a).mp haL₀ _ (hstab_in b hx_in)
    change (b ⟨x.1, hL₀_le_L' x.2⟩).1 = (τ x).1
    have hcomm := AlgEquiv.restrictNormal_commutes (a * b) L₀_in ⟨⟨x.1, hL₀_le_L' x.2⟩, hx_in⟩
    change (AlgEquiv.restrictNormal (a * b) L₀_in ⟨⟨x.1, hL₀_le_L' x.2⟩, hx_in⟩).1 =
      (a * b) ⟨x.1, hL₀_le_L' x.2⟩ at hcomm
    rw [← hab, ← hcomm]
    exact congrArg (fun f : L₀_in ≃ₐ[K] L₀_in ↦ (f ⟨⟨x.1, hL₀_le_L' x.2⟩, hx_in⟩).1.1) hσ
  let eGal := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have : Finite (extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀) ≃ₐ[K₀]
      extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)) := Finite.of_equiv N eGal.toEquiv
  exact ⟨K₀, hK₀_le_K', hK₀_fin,
    { isGalois_K' := hK₀_gal
      inf_eq_bot := le_antisymm (le_trans (inf_le_inf_left L hK₀_le_K') h.inf_eq_bot.le) bot_le
      isGalois_sup := hL₀_gal
      finiteDimensional_sup :=
        IsGalois.finiteDimensional_of_finite K₀ (extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀))
      isGalois_sup_K' := hgal_top
      comm_gal := ⟨⟨fun τ₁ τ₂ ↦ by
        obtain ⟨σ₁, rfl⟩ := eGal.surjective τ₁; obtain ⟨σ₂, rfl⟩ := eGal.surjective τ₂
        rw [← map_mul, ← map_mul]
        exact congrArg eGal (Subtype.ext (hN_comm _ σ₁.2 _ σ₂.2))⟩⟩
      pow_gal := fun τ ↦ by
        obtain ⟨σ, rfl⟩ := eGal.surjective τ; rw [← map_pow, ← map_one eGal]
        exact congrArg eGal (Subtype.ext (hN_pow _ σ.2)) }⟩
end FieldTheory
