/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.WeakApproximation

/-!
# Weak Approximation for a finite family of independent valuations

Generalizes `ValuationTheory.Henselian.WeakApproximation` from two valuations to any finite
family of pairwise independent non-trivial valuations on a field `K` of arbitrary rank and
arbitrary characteristic.

## Main results

* `ValuativeRel.weakApproximation_finset`: weak approximation for a `Finset` of pairwise
  independent non-trivial valuations.
* `ValuativeRel.weakApproximation`: weak approximation for a `[Finite ι]`-indexed family of
  pairwise independent non-trivial valuations.

## References

* [N. Bourbaki, *Commutative Algebra*][bourbaki1972], Ch. VI, §7.2, Theorem 1.
* [A. J. Engler and A. Prestel, *Valued Fields*][englerPrestel2005], Theorem 2.4.1.
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Ch. 9 & Ch. 14.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

private lemma one_le_inv_of_le_one {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a : G} (ha : 0 < a) (h : a ≤ 1) : 1 ≤ a⁻¹ := by
  have ha_inv : 0 < a⁻¹ := zero_lt_iff.mpr (inv_ne_zero ha.ne')
  have h1 := mul_le_mul_of_nonneg_right h ha_inv.le
  rwa [mul_inv_cancel₀ ha.ne', one_mul] at h1

private lemma inv_lt_of_inv_lt {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a b : G} (ha : 0 < a) (h : a⁻¹ < b) : b⁻¹ < a := by
  have ha_inv : 0 < a⁻¹ := zero_lt_iff.mpr (inv_ne_zero ha.ne')
  have hb : 0 < b := ha_inv.trans h
  have hb_inv : 0 < b⁻¹ := zero_lt_iff.mpr (inv_ne_zero hb.ne')
  have h1 := mul_lt_mul_of_pos_right h hb_inv
  rw [mul_inv_cancel₀ hb.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 ha
  rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_one] at h2

private lemma valuation_div_one_add_of_lt_one {v : ValuativeRel K} {x : K}
    (hx : (letI := v; valuation K x < 1)) :
    (letI := v; valuation K (x / (1 + x)) = valuation K x) := by
  let := v
  have hlt : valuation K (-x) < valuation K (1 : K) := by
    rw [Valuation.map_neg, map_one]; exact hx
  have h1x : valuation K (1 + x) = 1 := by
    have hsub := Valuation.map_sub_eq_of_lt_left (valuation K) hlt
    rwa [sub_neg_eq_add, map_one] at hsub
  rw [map_div₀, h1x, div_one]

private lemma valuation_div_one_add_of_one_lt {v : ValuativeRel K} {x : K}
    (hx : (letI := v; 1 < valuation K x)) :
    (letI := v; valuation K (x / (1 + x)) = 1 ∧
      valuation K (x / (1 + x) - 1) = (valuation K x)⁻¹) := by
  let := v
  have hlt : valuation K (-1 : K) < valuation K x := by
    rw [Valuation.map_neg, map_one]; exact hx
  have h1x : valuation K (1 + x) = valuation K x := by
    have hsub := Valuation.map_sub_eq_of_lt_left (valuation K) hlt
    rwa [sub_neg_eq_add, add_comm] at hsub
  have hx0 : valuation K x ≠ 0 := (zero_lt_one.trans hx).ne'
  have h1x0 : 1 + x ≠ 0 := (valuation K).ne_zero_iff.mp (by rw [h1x]; exact hx0)
  refine ⟨by rw [map_div₀, div_eq_mul_inv, h1x, mul_inv_cancel₀ hx0], ?_⟩
  have hsub : x / (1 + x) - 1 = -(1 + x)⁻¹ := by
    calc x / (1 + x) - 1
        = x * (1 + x)⁻¹ - (1 + x) * (1 + x)⁻¹ := by rw [div_eq_mul_inv, mul_inv_cancel₀ h1x0]
      _ = -(1 + x)⁻¹ := by ring
  rw [hsub, Valuation.map_neg, map_inv₀, h1x]

private lemma valuation_eq_of_sub_lt {v : ValuativeRel K} {a c : K}
    (h : (letI := v; valuation K (a - c) < valuation K c)) :
    (letI := v; valuation K a = valuation K c) := by
  let := v
  have hlt : valuation K (-(a - c)) < valuation K c := by rwa [Valuation.map_neg]
  have hsub := Valuation.map_sub_eq_of_lt_left (valuation K) hlt
  rwa [show c - -(a - c) = a by ring] at hsub

private lemma exists_val_gt_inv {v : ValuativeRel K} (hv : ¬ IsTrivial v)
    {δ : (letI := v; ValueGroupWithZero K)} (hδ : 0 < δ) :
    ∃ c : K, (letI := v; δ⁻¹ < valuation K c) := by
  have hne : (letI := v; 𝒪[K]) ≠ ⊤ := mt (isTrivial_iff_integer_eq_top v).mpr hv
  let := v
  have he_ex : ∃ e : K, 1 < valuation K e := by
    by_contra h
    exact hne (eq_top_iff.mpr fun y _ ↦
      (Valuation.mem_integer_iff _ _).mpr (le_of_not_gt fun hgt ↦ h ⟨y, hgt⟩))
  obtain ⟨e, he⟩ := he_ex
  obtain ⟨d, hd⟩ := valuation_surjective (K := K) δ
  refine ⟨d⁻¹ * e, ?_⟩
  rw [map_mul, map_inv₀, hd]
  have hpos : 0 < δ⁻¹ := zero_lt_iff.mpr (inv_ne_zero hδ.ne')
  have hlt := mul_lt_mul_of_pos_left he hpos
  rwa [mul_one] at hlt

private lemma valuation_sum_lt {ι : Type*} {v : ValuativeRel K}
    (s : Finset ι) (f : ι → K) {γ : (letI := v; ValueGroupWithZero K)} (hγ : 0 < γ)
    (hf : ∀ i ∈ s, (letI := v; valuation K (f i) < γ)) :
    (letI := v; valuation K (∑ i ∈ s, f i) < γ) := by
  classical
  let := v
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((valuation K).map_add _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_ge_one_and_valuation {ι : Type*}
    (v : ValuativeRel K) (s : Finset ι) (a : ι → K) :
    ∃ M : (letI := v; ValueGroupWithZero K),
      (letI := v; 1 ≤ M ∧ ∀ i ∈ s, valuation K (a i) ≤ M) := by
  classical
  let := v
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun _ h ↦ by simp at h⟩
  | insert i s _ ih =>
    obtain ⟨M, hM1, hMs⟩ := ih
    refine ⟨max M (valuation K (a i)), hM1.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact le_max_right _ _
    · exact (hMs k hks).trans (le_max_left _ _)

private lemma exists_indicator_of_ih {ι : Type*} {s : Finset ι}
    {v : ι → ValuativeRel K}
    (hnt : ∀ i ∈ s, ¬ IsTrivial (v i))
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsIndependent (v i) (v j))
    (hcard : 1 < s.card)
    (hih : ∀ s' : Finset ι, s' ⊆ s → s'.card < s.card →
      ∀ (a : ι → K) (γ : ∀ j, (letI := v j; ValueGroupWithZero K)),
      (∀ j ∈ s', 0 < γ j) →
      ∃ x : K, ∀ j ∈ s', (letI := v j; valuation K (x - a j) < γ j))
    {i : ι} (hi : i ∈ s)
    (δ : ∀ j, (letI := v j; ValueGroupWithZero K))
    (hδ : ∀ j ∈ s, 0 < δ j) :
    ∃ t : K, (letI := v i; valuation K (t - 1) < δ i) ∧
      ∀ j ∈ s, j ≠ i → (letI := v j; valuation K t < δ j) := by
  classical
  let δ' : ∀ j, (letI := v j; ValueGroupWithZero K) := fun j ↦ (letI := v j; min (δ j) 1)
  have hδ'_pos : ∀ j ∈ s, 0 < δ' j := fun j hj ↦ by
    let := v j; exact lt_min (hδ j hj) zero_lt_one
  have hδ'_le_one : ∀ j, (letI := v j; δ' j ≤ 1) := fun j ↦ by let := v j; exact min_le_right _ _
  have hδ'_le : ∀ j, (letI := v j; δ' j ≤ δ j) := fun j ↦ by let := v j; exact min_le_left _ _
  obtain ⟨k, hk_erase⟩ : (s.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  have hki : k ≠ i := (Finset.mem_erase.mp hk_erase).1
  have hks : k ∈ s := (Finset.mem_erase.mp hk_erase).2
  let s' : Finset ι := s.erase k
  have hs'_lt : s'.card < s.card := by
    dsimp only [s']; rw [Finset.card_erase_of_mem hks]; omega
  have his' : i ∈ s' := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
  have hs'_sub : s' ⊆ s := Finset.erase_subset k s
  obtain ⟨b, hbi, hbk⟩ := exists_val_sub_lt_of_isIndependent
    (hnt i hi) (hnt k hks) (hind i hi k hks hki.symm)
    1 0 (δ' i) (hδ'_pos i hi) (δ' k) (hδ'_pos k hks)
  rw [sub_zero] at hbk
  have hbi_val : (letI := v i; valuation K b = 1) := by
    have hlt : (letI := v i; valuation K (b - 1) < valuation K (1 : K)) := by
      let := v i; rw [map_one]; exact hbi.trans_le (hδ'_le_one i)
    have heq := valuation_eq_of_sub_lt hlt
    let := v i; rwa [map_one] at heq
  obtain ⟨c, hc⟩ := exists_val_gt_inv (hnt i hi) (hδ'_pos i hi)
  have hc1 : (letI := v i; 1 < valuation K c) :=
    (one_le_inv_of_le_one (hδ'_pos i hi) (hδ'_le_one i)).trans_lt hc
  let η : ∀ j, (letI := v j; ValueGroupWithZero K) := fun j ↦
    if j = i then (letI := v j; 1)
    else (letI := v j; δ' j * (max 1 (valuation K b))⁻¹)
  have hη_pos : ∀ j ∈ s', 0 < η j := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      have h1 : η j = (letI := v j; 1) := by simp [η]
      rw [h1]; let := v j; exact zero_lt_one
    · simp only [η, hji, ↓reduceIte]
      let := v j
      have hM0 : 0 < max (1 : ValueGroupWithZero K) (valuation K b) :=
        zero_lt_one.trans_le (le_max_left _ _)
      exact zero_lt_iff.mpr (mul_ne_zero (hδ'_pos j (hs'_sub hj)).ne' (inv_ne_zero hM0.ne'))
  obtain ⟨a₀, ha₀⟩ := hih s' hs'_sub hs'_lt (fun j ↦ if j = i then c else 0) η hη_pos
  have ha₀i_sub : (letI := v i; valuation K (a₀ - c) < 1) := by
    have h := ha₀ i his'; simpa [η] using h
  have ha₀i_eq : (letI := v i; valuation K a₀ = valuation K c) :=
    valuation_eq_of_sub_lt (ha₀i_sub.trans hc1)
  have ha₀i_gt : (letI := v i; (δ' i)⁻¹ < valuation K a₀) := by let := v i; rwa [ha₀i_eq]
  have ha₀i_gt1 : (letI := v i; 1 < valuation K a₀) := by let := v i; rwa [ha₀i_eq]
  have ha₀j : ∀ j ∈ s', j ≠ i →
      (letI := v j; valuation K a₀ < 1 ∧ valuation K a₀ * valuation K b < δ' j) := by
    intro j hj hji
    have h := ha₀ j hj
    simp only [η, hji, ↓reduceIte, sub_zero] at h
    let := v j
    let M : ValueGroupWithZero K := max 1 (valuation K b)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : 0 < M := zero_lt_one.trans_le hM1
    have hMinv : M⁻¹ ≤ 1 := by
      have hpos : 0 < M⁻¹ := zero_lt_iff.mpr (inv_ne_zero hM0.ne')
      have hle := mul_le_mul_of_nonneg_right hM1 hpos.le
      rwa [one_mul, mul_inv_cancel₀ hM0.ne'] at hle
    refine ⟨?_, ?_⟩
    · calc valuation K a₀ < δ' j * M⁻¹ := h
        _ ≤ 1 * 1 := (mul_le_mul_of_nonneg_right (hδ'_le_one j) zero_le).trans
            (mul_le_mul_of_nonneg_left hMinv zero_le)
        _ = 1 := mul_one 1
    · calc valuation K a₀ * valuation K b
          ≤ valuation K a₀ * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
        _ < (δ' j * M⁻¹) * M := mul_lt_mul_of_pos_right h hM0
        _ = δ' j := by rw [mul_assoc, inv_mul_cancel₀ hM0.ne', mul_one]
  by_cases hk_gt : (letI := v k; 1 < valuation K a₀)
  · refine ⟨a₀ / (1 + a₀) * b, ?_, ?_⟩
    · let := v i
      have hsub : a₀ / (1 + a₀) * b - 1 = (a₀ / (1 + a₀) - 1) * b + (b - 1) := by ring
      rw [hsub]
      refine (((valuation K).map_add _ _).trans_lt (max_lt ?_ hbi)).trans_le (hδ'_le i)
      rw [map_mul, hbi_val, mul_one, (valuation_div_one_add_of_one_lt ha₀i_gt1).2]
      exact inv_lt_of_inv_lt (hδ'_pos i hi) ha₀i_gt
    · intro j hj hji
      by_cases hjk : j = k
      · subst hjk
        let := v j
        rw [map_mul, (valuation_div_one_add_of_one_lt hk_gt).1, one_mul]
        exact hbk.trans_le (hδ'_le j)
      · obtain ⟨ha_lt1, hab_lt⟩ := ha₀j j (Finset.mem_erase.mpr ⟨hjk, hj⟩) hji
        let := v j
        rw [map_mul, valuation_div_one_add_of_lt_one ha_lt1]
        exact hab_lt.trans_le (hδ'_le j)
  · have hk_le : (letI := v k; valuation K a₀ ≤ 1) := le_of_not_gt hk_gt
    let u : K := a₀ * b
    refine ⟨u / (1 + u), ?_, ?_⟩
    · have hui_eq : (letI := v i; valuation K u = valuation K a₀) := by
        let := v i; dsimp only [u]; rw [map_mul, hbi_val, mul_one]
      have hui_gt : (letI := v i; (δ' i)⁻¹ < valuation K u) := by let := v i; rwa [hui_eq]
      have hui_gt1 : (letI := v i; 1 < valuation K u) := by let := v i; rwa [hui_eq]
      let := v i
      rw [(valuation_div_one_add_of_one_lt hui_gt1).2]
      exact (inv_lt_of_inv_lt (hδ'_pos i hi) hui_gt).trans_le (hδ'_le i)
    · intro j hj hji
      have huj : (letI := v j; valuation K u < δ' j) := by
        by_cases hjk : j = k
        · subst hjk
          let := v j
          dsimp only [u]; rw [map_mul]
          calc valuation K a₀ * valuation K b
              ≤ 1 * valuation K b := mul_le_mul_of_nonneg_right hk_le zero_le
            _ = valuation K b := one_mul _
            _ < δ' j := hbk
        · obtain ⟨_, hab_lt⟩ := ha₀j j (Finset.mem_erase.mpr ⟨hjk, hj⟩) hji
          let := v j; dsimp only [u]; rwa [map_mul]
      let := v j
      rw [valuation_div_one_add_of_lt_one (huj.trans_le (hδ'_le_one j))]
      exact huj.trans_le (hδ'_le j)

private lemma weakApproximation_finset_card {ι : Type*} :
    ∀ n : ℕ, ∀ (s : Finset ι), s.card = n →
      ∀ (v : ι → ValuativeRel K),
      (∀ i ∈ s, ¬ IsTrivial (v i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsIndependent (v i) (v j)) →
      ∀ (a : ι → K) (γ : ∀ i, (letI := v i; ValueGroupWithZero K)),
      (∀ i ∈ s, 0 < γ i) →
      ∃ x : K, ∀ i ∈ s, (letI := v i; valuation K (x - a i) < γ i) := by
  classical
  intro n
  refine Nat.strongRecOn n fun n ih s hcard v hnt hind a γ hγ ↦ ?_
  rcases n with _ | _ | n
  · have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨0, fun i hi ↦ by subst hs; simp at hi⟩
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨a i₀, fun i hi ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rw [sub_self]
    let := v i; rw [map_zero]; exact hγ i hi
  · have hδ_ex : ∀ j : ι, ∃ d : (letI := v j; ValueGroupWithZero K),
        j ∈ s → (letI := v j; 0 < d ∧ ∀ i ∈ s, ∀ r : ValueGroupWithZero K,
          r < d → valuation K (a i) * r < γ j) := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨M, hM1, hMs⟩ := exists_ge_one_and_valuation (v j) s a
        let := v j
        have hM0 : 0 < M := zero_lt_one.trans_le hM1
        refine ⟨γ j * M⁻¹, fun _ ↦ ⟨zero_lt_iff.mpr (mul_ne_zero (hγ j hj).ne'
          (inv_ne_zero hM0.ne')), fun i hi r hr ↦ ?_⟩⟩
        calc valuation K (a i) * r
            ≤ M * r := mul_le_mul_of_nonneg_right (hMs i hi) zero_le
          _ < M * (γ j * M⁻¹) := mul_lt_mul_of_pos_left hr hM0
          _ = γ j * (M * M⁻¹) := mul_left_comm _ _ _
          _ = γ j := by rw [mul_inv_cancel₀ hM0.ne', mul_one]
      · exact ⟨(letI := v j; 1), fun h ↦ (hj h).elim⟩
    let δ : ∀ j, (letI := v j; ValueGroupWithZero K) := fun j ↦ (hδ_ex j).choose
    have hδ : ∀ j ∈ s, (letI := v j; 0 < δ j ∧ ∀ i ∈ s, ∀ r : ValueGroupWithZero K,
        r < δ j → valuation K (a i) * r < γ j) := fun j hj ↦ (hδ_ex j).choose_spec hj
    have hih : ∀ s' : Finset ι, s' ⊆ s → s'.card < s.card →
        ∀ (a' : ι → K) (γ' : ∀ j, (letI := v j; ValueGroupWithZero K)),
        (∀ j ∈ s', 0 < γ' j) →
        ∃ x : K, ∀ j ∈ s', (letI := v j; valuation K (x - a' j) < γ' j) :=
      fun s' hs'_sub hs'_lt a' γ' hγ' ↦
        ih s'.card (by omega) s' rfl v
          (fun j hj ↦ hnt j (hs'_sub hj))
          (fun j₁ hj₁ j₂ hj₂ hne ↦ hind j₁ (hs'_sub hj₁) j₂ (hs'_sub hj₂) hne)
          a' γ' hγ'
    have ht_ex : ∀ i : ι, ∃ t : K, i ∈ s →
        (letI := v i; valuation K (t - 1) < δ i) ∧
        ∀ j ∈ s, j ≠ i → (letI := v j; valuation K t < δ j) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨t, ht1, ht2⟩ := exists_indicator_of_ih hnt hind (by omega) hih hi δ
          (fun j hj ↦ (hδ j hj).1)
        exact ⟨t, fun _ ↦ ⟨ht1, ht2⟩⟩
      · exact ⟨0, fun h ↦ (hi h).elim⟩
    let t : ι → K := fun i ↦ (ht_ex i).choose
    have ht : ∀ i ∈ s, (letI := v i; valuation K (t i - 1) < δ i) ∧
        ∀ j ∈ s, j ≠ i → (letI := v j; valuation K (t i) < δ j) :=
      fun i hi ↦ (ht_ex i).choose_spec hi
    refine ⟨∑ i ∈ s, a i * t i, fun j hj ↦ ?_⟩
    have hx_sub : (∑ i ∈ s, a i * t i) - a j =
        a j * (t j - 1) + ∑ i ∈ s.erase j, a i * t i := by
      rw [← Finset.add_sum_erase s (fun i ↦ a i * t i) hj]
      ring
    let := v j
    rw [hx_sub]
    refine ((valuation K).map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact (hδ j hj).2 j hj _ (ht j hj).1
    · refine valuation_sum_lt (v := v j) (s.erase j) (fun i ↦ a i * t i) (hγ j hj) fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have his : i ∈ s := (Finset.mem_erase.mp hi).2
      rw [map_mul]
      exact (hδ j hj).2 i his _ ((ht i his).2 j hj hij.symm)

/-- **Weak Approximation** for a `Finset` of pairwise independent non-trivial valuations
on a field `K` of arbitrary rank and characteristic. (Kuhlmann, Theorem 14.47) -/
theorem weakApproximation_finset {ι : Type*} (s : Finset ι)
    (v : ι → ValuativeRel K)
    (hnt : ∀ i ∈ s, ¬ IsTrivial (v i))
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsIndependent (v i) (v j))
    (a : ι → K) (γ : ∀ i, (letI := v i; ValueGroupWithZero K))
    (hγ : ∀ i ∈ s, 0 < γ i) :
    ∃ x : K, ∀ i ∈ s, (letI := v i; valuation K (x - a i) < γ i) :=
  weakApproximation_finset_card s.card s rfl v hnt hind a γ hγ

/-- **Weak Approximation** for a finite family of pairwise independent non-trivial valuations
on a field `K` of arbitrary rank and characteristic. (Kuhlmann, Theorem 14.47) -/
theorem weakApproximation {ι : Type*} [Finite ι] (v : ι → ValuativeRel K)
    (hnt : ∀ i, ¬ IsTrivial (v i))
    (hind : Pairwise (fun i j ↦ IsIndependent (v i) (v j)))
    (a : ι → K) (γ : ∀ i, (letI := v i; ValueGroupWithZero K))
    (hγ : ∀ i, 0 < γ i) :
    ∃ x : K, ∀ i, (letI := v i; valuation K (x - a i) < γ i) := by
  let := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := weakApproximation_finset Finset.univ v
    (fun i _ ↦ hnt i) (fun i _ j _ hij ↦ hind hij) a γ (fun i _ ↦ hγ i)
  exact ⟨x, fun i ↦ hx i (Finset.mem_univ i)⟩

end ValuativeRel

end
