/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_6
public import ValuationTheory.Tame.MaxMaximal
public import Mathlib.RingTheory.LinearDisjoint

/-!
# Theorem 14.5(c)–(d) (Kuhlmann, §14.2)

This file formalizes **Kuhlmann, Theorem 14.5(c)–(d)** for valued fields `(K, v)`
of characteristic `p > 0` and finite degree of inseparability `[K : K^p]`:
* `ValuativeRel.IsSeparableExtension`: separability of an arbitrary extension
  `L / K` in characteristic `p > 0` (Kuhlmann, §6.7, p. 168, paragraph
  preceding Lemma 6.65: linear disjointness from `K^{1/p^∞} / K`), stated
  intrinsically as linear disjointness of the image of `K` in `L` and `L^p`
  over `K^p`.
* `ValuativeRel.isSeparableExtension_of_isInseparablyDefectless_of_isImmediate`:
  every immediate extension of an inseparably defectless valued field is
  separable (Kuhlmann, §14.2, via Lemma 6.8).
* `ValuativeRel.finrank_pthPowers_le_of_isSeparableExtension`: separability
  implies `[K : K^p] ≤ [L : L^p]` when `[K : K^p]` and `[L : L^p]` are finite
  (Kuhlmann, Corollary 24.42).
* `ValuativeRel.isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension`:
  **Theorem 14.5(c)**, `(K, v)` is inseparably defectless iff every immediate
  extension is separable.
* `ValuativeRel.isInseparablyDefectless_iff_exists_maximal_immediate_separable`:
  **Theorem 14.5(d)**, `(K, v)` is inseparably defectless iff it admits a
  separable maximal immediate extension (using Theorem 8.22 and Corollary 11.29).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1 Lemma 6.8,
  §6.7 p. 168 (paragraph preceding Lemma 6.65), §8.5 Theorem 8.22,
  §11.4 Corollary 11.29, §14.2 Theorem 14.5, §24 Corollary 24.42.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u v

namespace ValuativeRel

/-- The canonical `K^p`-algebra structure on an extension `L / K` of
characteristic `p > 0`, compatible with the subtype scalar action of `K^p`.
(Kuhlmann, Theorem 14.5) -/
@[instance_reducible]
def pthPowersAlgebra (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Algebra (pthPowers K p) L where
  smul r x := (r : K) • x
  algebraMap := (algebraMap K L).comp (algebraMap (pthPowers K p) K)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := Algebra.smul_def (r : K) x

/-- The canonical `K^p`-algebra embedding `K →ₐ[K^p] L`. (Kuhlmann, Theorem 14.5) -/
def pthPowersAlgHom (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] :
    letI := pthPowersAlgebra K L p
    K →ₐ[pthPowers K p] L :=
  letI := pthPowersAlgebra K L p
  { toRingHom := algebraMap K L
    commutes' := fun _ ↦ rfl }

/-- The image of `K` as a `K^p`-subalgebra of `L`. (Kuhlmann, Theorem 14.5) -/
def pthPowersImageSubalgebra (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] :
    letI := pthPowersAlgebra K L p
    Subalgebra (pthPowers K p) L :=
  letI := pthPowersAlgebra K L p
  (pthPowersAlgHom K L p).range

/-- The subfield `L^p` viewed as a `K^p`-subalgebra of `L`. (Kuhlmann, Theorem 14.5) -/
def pthPowersTargetSubalgebra (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] :
    letI := pthPowersAlgebra K L p
    Subalgebra (pthPowers K p) L :=
  letI := pthPowersAlgebra K L p
  haveI : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  Subalgebra.mk (pthPowers L p).toSubring.toSubsemiring fun x ↦ by
    obtain ⟨y, hy⟩ := mem_pthPowers.mp x.2
    exact mem_pthPowers.mpr ⟨algebraMap K L y, by
      change (algebraMap K L y) ^ p = algebraMap K L (x : K)
      rw [← map_pow, hy]⟩

/-- An extension `L / K` of fields of characteristic `p > 0` is **separable**
(Kuhlmann, §6.7, p. 168, paragraph preceding Lemma 6.65: linearly disjoint
from `K^{1/p^∞} / K`), stated intrinsically as linear disjointness of the
image of `K` in `L` and the subfield `L^p` over `K^p`. The equivalence with
linear disjointness from the perfect hull is
`isSeparableExtension_iff_linearDisjoint_perfectClosure`. Lemma 6.65 itself
characterizes valuation separability. -/
def IsSeparableExtension (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  letI := pthPowersAlgebra K L p
  (pthPowersImageSubalgebra K L p).LinearDisjoint (pthPowersTargetSubalgebra K L p)

private theorem residue_eq_zero_iff_val_lt_one
    {A : Type*} [Field A] [ValuativeRel A] (x : 𝒪[A]) :
    IsLocalRing.residue 𝒪[A] x = 0 ↔ valuation A (x : A) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation A)).isUnit_iff_valuation_eq_one]
  exact ⟨fun h ↦ lt_of_le_of_ne x.2 h, fun h ↦ h.ne⟩

private theorem val_pow_lt_pow {A : Type*} [Field A] [ValuativeRel A]
    {a b : ValueGroupWithZero A} (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    a ^ n < b ^ n := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
  clear hn
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    have hb : 0 < b := lt_of_le_of_lt zero_le hab
    have hbk : 0 < b ^ (k + 1) :=
      lt_of_le_of_ne zero_le (pow_ne_zero (k + 1) hb.ne').symm
    calc a ^ (k + 1).succ
        = a ^ (k + 1) * a := pow_succ a (k + 1)
      _ ≤ b ^ (k + 1) * a := mul_le_mul_of_nonneg_right ih.le zero_le
      _ < b ^ (k + 1) * b := mul_lt_mul_of_pos_left hab hbk
      _ = b ^ (k + 1).succ := (pow_succ b (k + 1)).symm

private theorem val_sum_lt {A : Type*} [Field A] [ValuativeRel A]
    {ι : Type*} (s : Finset ι) (f : ι → A) {M : ValueGroupWithZero A}
    (hM : 0 < M) (hf : ∀ i ∈ s, valuation A (f i) < M) :
    valuation A (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((valuation A).map_add _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem exists_val_sub_lt_of_isImmediate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (himm : IsImmediate K L) {a : L} (ha : a ≠ 0) :
    ∃ c : K, valuation L (a - algebraMap K L c) < valuation L a := by
  obtain ⟨γ, hγ⟩ := himm.1 (valuation L a)
  obtain ⟨d, hd⟩ := valuation_surjective (K := K) γ
  have hdv : valuation L (algebraMap K L d) = valuation L a := by
    rw [← mapValueGroupWithZero_valuation, hd, hγ]
  have hd0 : algebraMap K L d ≠ 0 :=
    (valuation L).ne_zero_iff.mp (hdv.symm ▸ (valuation L).ne_zero_iff.mpr ha)
  let u : L := a / algebraMap K L d
  have hu : valuation L u = 1 := by
    rw [map_div₀, hdv, div_self ((valuation L).ne_zero_iff.mpr ha)]
  let uO : 𝒪[L] := ⟨u, (Valuation.mem_integer_iff _ _).mpr hu.le⟩
  obtain ⟨r, hr⟩ := himm.2 (IsLocalRing.residue 𝒪[L] uO)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) r
  have hres : IsLocalRing.residue 𝒪[L] (uO - algebraMap 𝒪[K] 𝒪[L] e) = 0 := by
    rw [map_sub, ← IsLocalRing.ResidueField.algebraMap_residue, he, hr, sub_self]
  have hlt1 : valuation L (u - algebraMap K L (e : K)) < 1 := by
    simpa [uO, Valuation.HasExtension.val_algebraMap] using
      (residue_eq_zero_iff_val_lt_one _).mp hres
  refine ⟨(e : K) * d, ?_⟩
  have hsub : a - algebraMap K L ((e : K) * d) =
      (u - algebraMap K L (e : K)) * algebraMap K L d := by
    rw [sub_mul, div_mul_cancel₀ _ hd0, map_mul]
  have hpos : 0 < valuation L (algebraMap K L d) :=
    lt_of_le_of_ne zero_le ((valuation L).ne_zero_iff.mpr hd0).symm
  have h := mul_lt_mul_of_pos_right hlt1 hpos
  rw [one_mul, hdv] at h
  rwa [hsub, map_mul, hdv]

private theorem linearIndependent_pthPowers_of_val_sup
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {p : ℕ} [Fact p.Prime] [CharP K p] (himm : IsImmediate K L)
    {ι : Type*} [Fintype ι] {b : ι → K}
    (hb_nz : ∀ i, b i ≠ 0)
    (hb_val : ∀ c : ι → pthPowers K p,
      valuation K (∑ i, (c i : K) * b i) =
        Finset.univ.sup fun i ↦ valuation K ((c i : K) * b i)) :
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    LinearIndependent (pthPowers L p) (fun i ↦ algebraMap K L (b i)) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hnz
  push Not at hnz
  have happrox : ∀ i : ι, ∃ c : pthPowers K p,
      valuation L (algebraMap K L (c : K)) = valuation L (g i : L) ∧
      (g i ≠ 0 →
        valuation L ((g i : L) - algebraMap K L (c : K)) < valuation L (g i : L)) ∧
      (g i = 0 → (g i : L) - algebraMap K L (c : K) = 0) := by
    intro i
    by_cases hgi : g i = 0
    · exact ⟨0, by simp [hgi], fun h ↦ (h hgi).elim, fun _ ↦ by simp [hgi]⟩
    · obtain ⟨x, hx⟩ := mem_pthPowers.mp (g i).2
      have hx0 : x ≠ 0 := fun h0 ↦ hgi (Subtype.ext (by
        rw [← hx, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
      obtain ⟨y, hy⟩ := exists_val_sub_lt_of_isImmediate himm hx0
      have hlt :
          valuation L ((g i : L) - algebraMap K L (y ^ p)) < valuation L (g i : L) := by
        rw [← hx, map_pow, ← sub_pow_char, map_pow, map_pow]
        exact val_pow_lt_pow hy (Fact.out : p.Prime).ne_zero
      refine ⟨⟨y ^ p, ⟨y, rfl⟩⟩, ?_, fun _ ↦ hlt, fun h ↦ (hgi h).elim⟩
      have heq : algebraMap K L (y ^ p) =
          (g i : L) - ((g i : L) - algebraMap K L (y ^ p)) := by ring
      change valuation L (algebraMap K L (y ^ p)) = valuation L (g i : L)
      rw [heq, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right _ hlt]
  choose c hc_val hc_lt hc_zero using happrox
  let S₁ : L := ∑ i, algebraMap K L ((c i : K) * b i)
  let S₂ : L := ∑ i, ((g i : L) - algebraMap K L (c i : K)) * algebraMap K L (b i)
  have hS_add : S₁ + S₂ = 0 := by
    have hsum : S₁ + S₂ = ∑ i, (g i : L) * algebraMap K L (b i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]; ring
    rw [hsum]
    exact hg
  have hS_val : valuation L S₁ = valuation L S₂ := by
    have hneg : S₁ = -S₂ := eq_neg_of_add_eq_zero_left hS_add
    rw [hneg, Valuation.map_neg]
  let M : ValueGroupWithZero L :=
    Finset.univ.sup fun i ↦ valuation L ((g i : L) * algebraMap K L (b i))
  obtain ⟨i0, hi0⟩ := hnz
  have hM_pos : 0 < M := by
    have hpos : 0 < valuation L ((g i0 : L) * algebraMap K L (b i0)) :=
      lt_of_le_of_ne zero_le ((valuation L).ne_zero_iff.mpr
        (mul_ne_zero (Subtype.coe_ne_coe.mpr hi0)
          ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb_nz i0)))).symm
    exact hpos.trans_le (Finset.le_sup
      (f := fun i ↦ valuation L ((g i : L) * algebraMap K L (b i)))
      (Finset.mem_univ i0))
  have hM_le : M ≤ valuation L S₁ := by
    refine Finset.sup_le fun i _ ↦ ?_
    have h1 : valuation L ((g i : L) * algebraMap K L (b i)) =
        mapValueGroupWithZero K L (valuation K ((c i : K) * b i)) := by
      rw [map_mul, ← hc_val i, ← map_mul (valuation L), ← map_mul (algebraMap K L),
        mapValueGroupWithZero_valuation]
    have h2 : valuation K ((c i : K) * b i) ≤ valuation K (∑ j, (c j : K) * b j) := by
      rw [hb_val c]
      exact Finset.le_sup
        (f := fun j ↦ valuation K ((c j : K) * b j)) (Finset.mem_univ i)
    have h3 : mapValueGroupWithZero K L (valuation K (∑ j, (c j : K) * b j)) =
        valuation L S₁ := by
      rw [mapValueGroupWithZero_valuation, map_sum]
    rw [h1, ← h3]
    exact (mapValueGroupWithZero_strictMono (A := K) (B := L)).monotone h2
  have hS₂_lt : valuation L S₂ < M := by
    refine val_sum_lt Finset.univ _ hM_pos fun i _ ↦ ?_
    by_cases hgi : g i = 0
    · rw [hc_zero i hgi, zero_mul, map_zero]; exact hM_pos
    · have hbpos : 0 < valuation L (algebraMap K L (b i)) :=
        lt_of_le_of_ne zero_le ((valuation L).ne_zero_iff.mpr
          ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb_nz i))).symm
      calc valuation L (((g i : L) - algebraMap K L (c i : K)) * algebraMap K L (b i))
          = valuation L ((g i : L) - algebraMap K L (c i : K)) *
              valuation L (algebraMap K L (b i)) := map_mul _ _ _
        _ < valuation L (g i : L) * valuation L (algebraMap K L (b i)) :=
            mul_lt_mul_of_pos_right (hc_lt i hgi) hbpos
        _ = valuation L ((g i : L) * algebraMap K L (b i)) := (map_mul _ _ _).symm
        _ ≤ M := Finset.le_sup
            (f := fun j ↦ valuation L ((g j : L) * algebraMap K L (b j)))
            (Finset.mem_univ i)
  exact (not_lt_of_ge hM_le) (hS_val ▸ hS₂_lt)

/-- **Kuhlmann, §14.2** (via **Lemma 6.8**): every immediate extension of an
inseparably defectless valued field of characteristic `p > 0` is separable. -/
theorem isSeparableExtension_of_isInseparablyDefectless_of_isImmediate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hdef : IsInseparablyDefectless K) (himm : IsImmediate K L) :
    IsSeparableExtension K L p := by
  classical
  let := pthPowersAlgebra K L p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  let A : Subalgebra (pthPowers K p) L := pthPowersImageSubalgebra K L p
  let B : Subalgebra (pthPowers K p) L := pthPowersTargetSubalgebra K L p
  change A.LinearDisjoint B
  let eA : K ≃ₐ[pthPowers K p] A :=
    AlgEquiv.ofInjective (pthPowersAlgHom K L p) (algebraMap K L).injective
  let bK := Module.Basis.ofVectorSpace (pthPowers K p) K
  let bA := bK.map eA.toLinearEquiv
  refine Subalgebra.LinearDisjoint.of_basis_left A B bA ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  let t : Finset K := s.image bK
  have : Finite (t : Set K) := t.finite_toSet.to_subtype
  let E : IntermediateField (pthPowers K p) K :=
    IntermediateField.adjoin (pthPowers K p) (t : Set K)
  have : FiniteDimensional (pthPowers K p) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      Algebra.IsIntegral.isIntegral x
  let := pthPowersValuativeRel K p
  have := valuativeExtension_pthPowers (K := K) (p := p)
  let := pthPowersIntermediateValuativeRel E
  have := valuativeExtension_pthPowersIntermediate E
  have : ValuativeExtension E K := ValuativeExtension.of_comap _ _
  have : IsPurelyInseparable (pthPowers K p) E :=
    isPurelyInseparable_pthPowersIntermediate E
  have hEdef : IsDefectlessIn (pthPowers K p) E :=
    hdef.isDefectlessOverPthPowers E
  obtain ⟨e, he⟩ := exists_isValuationBasis_of_isDefectlessIn hEdef
  let fE : E →ₐ[pthPowers K p] L := (pthPowersAlgHom K L p).comp E.val
  have hfE_inj : Function.Injective fE :=
    (algebraMap K L).injective.comp Subtype.val_injective
  let EA : Subalgebra (pthPowers K p) L := fE.range
  let eEA : E ≃ₐ[pthPowers K p] EA := AlgEquiv.ofInjective fE hfE_inj
  let bE : Module.Basis (Fin (Module.finrank (pthPowers K p) E)) (pthPowers K p) E :=
    Module.Basis.mk (linearIndependent_of_isValuationBasis he) (eq_top_iff.mp he.2.1)
  let bEA := bE.map eEA.toLinearEquiv
  have hli_e : LinearIndependent (pthPowers L p) (fun j ↦ algebraMap K L (e j : K)) := by
    refine linearIndependent_pthPowers_of_val_sup himm
      (fun j h0 ↦ he.1 j (Subtype.ext h0)) (fun c ↦ ?_)
    have hterm (j : Fin (Module.finrank (pthPowers K p) E)) :
        algebraMap E K (algebraMap (pthPowers K p) E (c j) * e j) =
          (c j : K) * (e j : K) := by
      rw [map_mul]; rfl
    have hsum_coe : (∑ j, (c j : K) * (e j : K)) =
        algebraMap E K (∑ j, algebraMap (pthPowers K p) E (c j) * e j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
    rw [hsum_coe, ← mapValueGroupWithZero_valuation (A := E) (B := K), he.2.2 c]
    rcases Finset.eq_empty_or_nonempty
        (Finset.univ : Finset (Fin (Module.finrank (pthPowers K p) E))) with hemp | hne
    · simp only [hemp, Finset.sup_empty]
      have hbotE : (⊥ : ValueGroupWithZero E) = 0 := le_antisymm bot_le zero_le
      have hbotK : (⊥ : ValueGroupWithZero K) = 0 := le_antisymm bot_le zero_le
      rw [hbotE, hbotK, map_zero]
    · obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
        (fun j ↦ valuation E (algebraMap (pthPowers K p) E (c j) * e j)) hne
      have hsupE : (Finset.univ.sup fun j ↦
          valuation E (algebraMap (pthPowers K p) E (c j) * e j)) =
          valuation E (algebraMap (pthPowers K p) E (c j0) * e j0) :=
        le_antisymm (Finset.sup_le fun j _ ↦ hj0 j (Finset.mem_univ j))
          (Finset.le_sup
            (f := fun j ↦ valuation E (algebraMap (pthPowers K p) E (c j) * e j))
            (Finset.mem_univ j0))
      rw [hsupE, mapValueGroupWithZero_valuation (A := E) (B := K), hterm j0]
      refine le_antisymm
        (Finset.le_sup (f := fun j ↦ valuation K ((c j : K) * (e j : K)))
          (Finset.mem_univ j0))
        (Finset.sup_le fun j _ ↦ ?_)
      have hle := (mapValueGroupWithZero_strictMono (A := E) (B := K)).monotone
        (hj0 j (Finset.mem_univ j))
      rw [mapValueGroupWithZero_valuation (A := E) (B := K),
        mapValueGroupWithZero_valuation (A := E) (B := K), hterm j, hterm j0] at hle
      exact hle
  have hbEA_val (k : Fin (Module.finrank (pthPowers K p) E)) :
      EA.val (bEA k) = algebraMap K L (e k : K) := by
    simp only [bEA, Module.Basis.map_apply, bE, Module.Basis.coe_mk]
    rfl
  have hli_bEA : LinearIndependent B (EA.val ∘ bEA) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd j
    have hd' :
        ∑ k, (⟨(d k : L), (d k).2⟩ : pthPowers L p) • algebraMap K L (e k : K) = 0 := by
      convert hd using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (d k : L) * algebraMap K L (e k : K) = (d k : L) * EA.val (bEA k)
      rw [hbEA_val k]
    have h0 := Fintype.linearIndependent_iff.mp hli_e _ hd' j
    exact Subtype.ext (congrArg Subtype.val h0)
  have hdisj : EA.LinearDisjoint B :=
    Subalgebra.LinearDisjoint.of_basis_left EA B bEA hli_bEA
  let vEA : s → EA := fun x ↦
    ⟨algebraMap K L (bK x.1),
      ⟨⟨bK x.1, IntermediateField.subset_adjoin (pthPowers K p) (t : Set K)
        (Finset.mem_image_of_mem bK x.2)⟩, rfl⟩⟩
  have hvEA_li : LinearIndependent (pthPowers K p) vEA := by
    have hsub : LinearIndependent (pthPowers K p) (fun x : s ↦ bK x.1) :=
      bK.linearIndependent.comp Subtype.val Subtype.val_injective
    have hL :
        LinearIndependent (pthPowers K p) (fun x : s ↦ algebraMap K L (bK x.1)) :=
      hsub.map' (pthPowersAlgHom K L p).toLinearMap
        (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
    exact LinearIndependent.of_comp EA.val.toLinearMap hL
  have hli_s : LinearIndependent B (EA.val ∘ vEA) :=
    hdisj.linearIndependent_left_of_flat hvEA_li
  have hbA_val (x : _) : (A.val ∘ bA) x = algebraMap K L (bK x) := by
    simp only [Function.comp_apply, bA, Module.Basis.map_apply]
    rfl
  have hg_s : ∑ x : s, g x.1 • (EA.val ∘ vEA) x = 0 := by
    rw [← hg, ← Finset.sum_coe_sort s fun x ↦ g x • (A.val ∘ bA) x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hbA_val x.1]
    rfl
  exact Fintype.linearIndependent_iff.mp hli_s (fun x : s ↦ g x.1) hg_s ⟨i, hi⟩

/-- **Kuhlmann, Corollary 24.42** (degree inequality): if `L / K` is a separable
extension of fields of characteristic `p > 0` with `[K : K^p] < ∞` and
`[L : L^p] < ∞`, then `[K : K^p] ≤ [L : L^p]`. -/
theorem finrank_pthPowers_le_of_isSeparableExtension
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [CharP K p] [FiniteDimensional (pthPowers K p) K]
    (hsep : IsSeparableExtension K L p)
    (hfinL : haveI : CharP L p :=
        charP_of_injective_algebraMap (algebraMap K L).injective p
      FiniteDimensional (pthPowers L p) L) :
    haveI : CharP L p :=
      charP_of_injective_algebraMap (algebraMap K L).injective p
    Module.finrank (pthPowers K p) K ≤ Module.finrank (pthPowers L p) L := by
  let := pthPowersAlgebra K L p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K L).injective p
  have : FiniteDimensional (pthPowers L p) L := hfinL
  let A : Subalgebra (pthPowers K p) L := pthPowersImageSubalgebra K L p
  let B : Subalgebra (pthPowers K p) L := pthPowersTargetSubalgebra K L p
  have hdisj : A.LinearDisjoint B := hsep
  let eA : K ≃ₐ[pthPowers K p] A :=
    AlgEquiv.ofInjective (pthPowersAlgHom K L p) (algebraMap K L).injective
  let bK := Module.finBasis (pthPowers K p) K
  let bA := bK.map eA.toLinearEquiv
  have hliB : LinearIndependent B (A.val ∘ bA) :=
    hdisj.linearIndependent_left_of_flat bA.linearIndependent
  have hliLp : LinearIndependent (pthPowers L p)
      (fun i ↦ algebraMap K L (bK i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgB : ∑ j, (⟨(g j : L), (g j).2⟩ : B) • (A.val ∘ bA) j = 0 := by
      convert hg using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (g j : L) * A.val (bA j) = (g j : L) * algebraMap K L (bK j)
      simp only [bA, Module.Basis.map_apply]
      rfl
    have h0 := Fintype.linearIndependent_iff.mp hliB _ hgB i
    exact Subtype.ext (congrArg Subtype.val h0)
  simpa using hliLp.fintype_card_le_finrank

/-- **Kuhlmann, Theorem 14.5(d)**: for a valued field `(K, v)` of characteristic
`p > 0` and finite degree of inseparability `[K : K^p]`, `(K, v)` is inseparably
defectless iff it admits a separable maximal immediate extension
(combining **Theorem 8.22**, **Corollary 11.29**, **Lemma 6.8**, and
**Corollary 24.42**). -/
theorem isInseparablyDefectless_iff_exists_maximal_immediate_separable
    {K : Type u} [Field K] [ValuativeRel K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [FiniteDimensional (pthPowers K p) K] :
    IsInseparablyDefectless K ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : ValuativeRel L)
        (_ : ValuativeExtension K L),
        IsImmediate K L ∧ IsMaximalField L ∧ IsSeparableExtension K L p := by
  constructor
  · intro hdef
    obtain ⟨L, hF, hA, hV, hVE, himm, hmax⟩ := exists_maximal_immediate_extension (K := K)
    exact ⟨L, hF, hA, hV, hVE, himm, hmax,
      isSeparableExtension_of_isInseparablyDefectless_of_isImmediate
        (K := K) (L := L) (p := p) hdef himm⟩
  · rintro ⟨L, _, _, _, _, himm, hmax, hsep⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hfinL : FiniteDimensional (pthPowers L p) L :=
      finiteDimensional_pthPowers_of_isMaximalField_of_isImmediate himm hmax
    have hle₁ : Module.finrank (pthPowers K p) K ≤ Module.finrank (pthPowers L p) L :=
      finrank_pthPowers_le_of_isSeparableExtension (K := K) (L := L) (p := p) hsep hfinL
    let := pthPowersValuativeRel K p
    have := valuativeExtension_pthPowers (K := K) (p := p)
    have := charP_residueField_of_charP (K := K) (p := p)
    have hLeq : Module.finrank (pthPowers L p) L =
        (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index *
          Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] :=
      finrank_pthPowers_eq_pow_index_mul_residue_of_isMaximalField_of_isImmediate himm hmax
    have hle₂ : (powMonoidHom (α := (ValueGroupWithZero K)ˣ) p).range.index *
        Module.finrank (pthPowers 𝓀[K] p) 𝓀[K] ≤ Module.finrank (pthPowers K p) K := by
      rw [← ramificationIdx_pthPowers_eq_pow_index (K := K) (p := p),
        ← inertiaDeg_pthPowers_eq_finrank_pthPowers (K := K) (p := p)]
      exact ramificationIdx_mul_inertiaDeg_le_finrank (K := pthPowers K p) (L := K)
    exact (corollary14_6 himm hmax).mp (le_antisymm (hLeq.le.trans hle₂) hle₁)

/-- **Kuhlmann, Theorem 14.5(c)**: for a valued field `(K, v)` of characteristic
`p > 0` and finite degree of inseparability `[K : K^p]`, `(K, v)` is inseparably
defectless iff every immediate extension of `(K, v)` is separable
(combining **Lemma 6.8**, **Theorem 8.22**, **Corollary 11.29**, and
**Corollary 24.42**). -/
theorem isInseparablyDefectless_iff_forall_isImmediate_isSeparableExtension
    {K : Type u} [Field K] [ValuativeRel K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [FiniteDimensional (pthPowers K p) K] :
    IsInseparablyDefectless K ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [ValuativeRel L]
        [ValuativeExtension K L],
        IsImmediate K L → IsSeparableExtension K L p := by
  constructor
  · intro hdef L _ _ _ _ himm
    exact isSeparableExtension_of_isInseparablyDefectless_of_isImmediate hdef himm
  · intro h
    rw [isInseparablyDefectless_iff_exists_maximal_immediate_separable (K := K) (p := p)]
    obtain ⟨L, hF, hA, hV, hVE, himm, hmax⟩ := exists_maximal_immediate_extension (K := K)
    exact ⟨L, hF, hA, hV, hVE, himm, hmax, @h L hF hA hV hVE himm⟩

end ValuativeRel
