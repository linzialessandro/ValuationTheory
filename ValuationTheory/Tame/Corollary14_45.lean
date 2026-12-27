/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_44
public import ValuationTheory.Tame.Section14_11
public import ValuationTheory.Tame.CompletionHenselian

/-!
# Corollary 14.45: Completion of a separable-algebraically maximal field (Kuhlmann, §14.12)

Formalization of **Kuhlmann, §14.12, Corollary 14.45** (Delon [D1]):
* `ValuativeRel.IsSeparableAlgebraicallyMaximal.isAlgebraicallyMaximal_completion`:
  the completion `Completion K` of a separable-algebraically maximal henselian valued field
  `(K, v)` is algebraically maximal.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.12, Corollary 14.45 (Delon [D1]).
-/

@[expose] public section

open UniformSpace Polynomial ValuativeExtension IntermediateField
open scoped Polynomial Topology Uniformity ValuativeRel

universe u

namespace ValuativeRel

private lemma sub_pow_eq_mul_sum {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [show ∑ j ∈ Finset.range k, x ^ j * y ^ (k - j) =
        y * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj; rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]; ring,
      mul_add, mul_left_comm, ← ih]; ring

private lemma valuation_sum_le_of_forall {F : Type*} [Field F] [ValuativeRel F] {α : Type*}
    (s : Finset α) (g : α → F) {B : ValueGroupWithZero F}
    (hg : ∀ x ∈ s, valuation F (g x) ≤ B) : valuation F (∑ x ∈ s, g x) ≤ B := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Valuation.map_add_le_max' (valuation F) _ _).trans (max_le
      (hg a (Finset.mem_insert_self a s)) (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)))

private lemma valuation_sum_lt_of_forall {F : Type*} [Field F] [ValuativeRel F] {α : Type*}
    (s : Finset α) (g : α → F) {B : ValueGroupWithZero F} (hB : 0 < B)
    (hg : ∀ x ∈ s, valuation F (g x) < B) : valuation F (∑ x ∈ s, g x) < B := by
  classical
  induction s using Finset.induction_on with | empty => simpa | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Valuation.map_add_le_max' (valuation F) _ _).trans_lt (max_lt
      (hg a (Finset.mem_insert_self a s)) (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)))

private lemma multiset_prod_le_prod {G : Type*} [LinearOrderedCommGroupWithZero G] {α : Type*}
    (s : Multiset α) (f g : α → G) (h : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with | empty => simp | cons x t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact mul_le_mul' (h x (Multiset.mem_cons_self x t))
      (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))

private lemma units_val_multiset_prod {M : Type*} [CommMonoid M] (s : Multiset Mˣ) :
    ((s.prod : Mˣ) : M) = (s.map Units.val).prod :=
  Multiset.induction_on s (by simp) fun u t ih ↦ by simp [ih]

private lemma pow_le_pow_of_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a b : G} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ', pow_succ']; exact mul_le_mul' h ih) n

private lemma pow_le_pow_of_one_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a : G} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [pow_add]
  refine (mul_one _).symm.trans_le (mul_le_mul' le_rfl (Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ]; exact (one_mul (1 : G)).symm.trans_le (mul_le_mul' ih ha)) k))

private theorem exists_mapValueGroupWithZero_le_of_ne_zero
    {F : Type u} [Field F] [ValuativeRel F] [IsHenselian F] {z : AlgebraicClosure F}
    (hz0 : z ≠ 0) :
    letI := absoluteValuativeRel F; haveI := absoluteValuativeExtension F
    ∃ γ : (ValueGroupWithZero F)ˣ, mapValueGroupWithZero F (AlgebraicClosure F)
      (γ : ValueGroupWithZero F) ≤ valuation (AlgebraicClosure F) z := by
  let := absoluteValuativeRel F; have := absoluteValuativeExtension F
  by_cases h1 : 1 ≤ valuation (AlgebraicClosure F) z
  · exact ⟨1, by simpa using h1⟩
  · let L : IntermediateField F (AlgebraicClosure F) := F⟮z⟯
    let := ValuativeRel.comap (algebraMap L (AlgebraicClosure F))
    have := valuativeExtension_of_intermediateField L; have := of_comap L (AlgebraicClosure F)
    have : FiniteDimensional F L :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    have : Finite (valueGroupQuotient F L) := finite_valueGroup_quotient (K := F) (L := L)
    let zL : L := ⟨z, mem_adjoin_simple_self F z⟩
    let u : (ValueGroupWithZero L)ˣ := Units.mk0 (valuation L zL)
      ((Valuation.ne_zero_iff _).mpr fun h ↦ hz0 (congrArg Subtype.val h))
    let q : valueGroupQuotient F L := QuotientGroup.mk u
    have hqp := pow_orderOf_eq_one q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqp
    obtain ⟨γ₀, hγ₀⟩ := hqp
    obtain ⟨c, hc⟩ := valuation_surjective (K := F) (γ₀ : ValueGroupWithZero F)
    have hval_L : valuation L (algebraMap F L c) = valuation L zL ^ orderOf q := by
      have h1 := congrArg Units.val hγ₀; rw [Units.val_pow_eq_pow_val] at h1
      simpa [u, ← hc, mapValueGroupWithZero_valuation (A := F) (B := L)] using h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_zero_of_dvd_ne_zero (by
      rw [show Nat.card (valueGroupQuotient F L) = ramificationIdx F L by
        rw [ramificationIdx, Subgroup.index_eq_card]]
      exact ramificationIdx_ne_zero (K := F) (L := L)) (orderOf_dvd_natCard q))
    refine ⟨γ₀, ?_⟩; rw [← hc, mapValueGroupWithZero_valuation (A := F) (B := AlgebraicClosure F),
      IsScalarTower.algebraMap_apply F L (AlgebraicClosure F),
      ← mapValueGroupWithZero_valuation (A := L) (B := AlgebraicClosure F), hval_L, map_pow,
      mapValueGroupWithZero_valuation (A := L) (B := AlgebraicClosure F), hm, pow_succ]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (lt_of_not_ge h1).le)

private theorem not_hasTrivialBreadth_of_completeSpace {F : Type*} [Field F] [UniformSpace F]
    [IsUniformAddGroup F] [CompleteSpace F] [ValuativeRel F] [IsValuativeTopology F]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι] {c : ι → F}
    (hc : IsPseudoCauchy c) (hno : ∀ x : F, ¬ IsPseudoLimitIn c x) :
    ¬ HasTrivialBreadth c := by
  intro hbr; let vC := valuation F
  have hswap (x y : F) : vC (x - y) = vC (y - x) := by
    rw [← neg_sub y x, Valuation.map_neg]
  have hCauchy : Cauchy (Filter.map c Filter.atTop) := ⟨Filter.map_neBot, fun U hU ↦ by
    rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨δ, hδV⟩ := IsValuativeTopology.mem_nhds_iff'.mp hV
    obtain ⟨i₀, j₀, hij₀, hlt₀⟩ := hbr δ
    have hlt {a b : ι} (ha : j₀ ≤ a) (hab : a < b) : vC (c b - c a) < δ := by
      have h1 := hc (hij₀.trans_le ha) hab
      rw [hc.val_sub_eq_of_lt (hij₀.trans_le ha) hij₀, hswap (c a) (c b),
        hswap (c i₀) (c j₀)] at h1; exact h1.trans hlt₀
    have hmem : c '' Set.Ici j₀ ∈ Filter.map c Filter.atTop := Filter.mem_map.mpr
      (Filter.mem_of_superset (Filter.Ici_mem_atTop j₀) (Set.subset_preimage_image c _))
    refine Filter.mem_of_superset (Filter.prod_mem_prod hmem hmem) ?_
    rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩; apply hVU; apply hδV
    simp only [Set.mem_ofPred_eq, sub_zero]; change vC (c b - c a) < δ
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt ha hab
    · rw [sub_self, map_zero]; exact zero_lt_iff.mpr δ.ne_zero
    · rw [hswap]; exact hlt hb hba⟩
  obtain ⟨x, hx⟩ := CompleteSpace.complete hCauchy
  have hval (i j : ι) (hij : i < j) : vC (x - c i) = vC (c j - c i) := by
    obtain ⟨m, hjm⟩ := exists_gt j
    let δ : (ValueGroupWithZero F)ˣ :=
      Units.mk0 (vC (c j - c i)) (by rw [hswap]; exact (lt_of_le_of_lt zero_le (hc hij hjm)).ne')
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.mem_map.mp (hx
      (IsValuativeTopology.mem_nhds_iff'.mpr ⟨δ, Set.Subset.rfl⟩)))
    obtain ⟨k, hjk⟩ := exists_gt (max j n)
    have hki : vC (c k - c i) = vC (c j - c i) := by
      rw [hswap (c k), hswap (c j)]
      exact hc.val_sub_eq_of_lt (hij.trans ((le_max_left j n).trans_lt hjk)) hij
    rw [show x - c i = (c k - c i) - (c k - x) by ring]
    exact (Valuation.map_sub_eq_of_lt_left vC
      (hki.symm ▸ hn k ((le_max_right j n).trans hjk.le))).trans hki
  refine hno x fun i j hij ↦ ?_; obtain ⟨k, hjk⟩ := exists_gt j
  rw [hval j k hjk, hval i j hij, hswap (c k) (c j), hswap (c j) (c i)]; exact hc hij hjk

/-- **Kuhlmann, §14.12, Corollary 14.45** (Delon [D1]): the completion `Completion K` of a
separable-algebraically maximal henselian valued field `(K, v)` is algebraically maximal. -/
theorem IsSeparableAlgebraicallyMaximal.isAlgebraicallyMaximal_completion
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    (hmax : IsSeparableAlgebraicallyMaximal K) : IsAlgebraicallyMaximal (Completion K) := by
  classical
  by_contra hnotmax
  obtain ⟨f, hf⟩ : ∃ f : Polynomial (Completion K), ¬ IsKExtremalPoly f :=
    Classical.not_forall.mp fun h ↦
      hnotmax (isAlgebraicallyMaximal_iff_forall_isKExtremalPoly.mpr h)
  let E := AlgebraicClosure (Completion K); let := absoluteValuativeRel (Completion K)
  have : ValuativeExtension (Completion K) E := absoluteValuativeExtension (Completion K)
  obtain ⟨ι, _, _, _, c, _, hc, _, hno, _, _, hdec, _⟩ := lemma14_38_K hf
  have hf0 : f ≠ 0 := by
    rintro rfl; obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨j, hij⟩ := exists_gt i; simpa using hdec hij
  let vC := valuation (Completion K); let mC := mapValueGroupWithZero K (Completion K)
  let coeK : K →+* Completion K := algebraMap K (Completion K)
  let aE := algebraMap (Completion K) E
  have hmC_mono : StrictMono mC := mapValueGroupWithZero_strictMono (A := K) (B := Completion K)
  have hcoe (x : K) : mC (valuation K x) = vC (coeK x) := mapValueGroupWithZero_valuation x
  have hcoeE (x : Completion K) : mapValueGroupWithZero (Completion K) E (vC x) =
      valuation E (aE x) := mapValueGroupWithZero_valuation x
  have hswap (x y : Completion K) : vC (x - y) = vC (y - x) := by
    rw [← neg_sub y x, Valuation.map_neg]
  have hlift (δ : (ValueGroupWithZero (Completion K))ˣ) :
      ∃ γ : (ValueGroupWithZero K)ˣ, mC (γ : ValueGroupWithZero K) = δ := by
    obtain ⟨γ₀, hγ₀⟩ := mapValueGroupWithZero_completion_surjective K (δ : ValueGroupWithZero _)
    exact ⟨Units.mk0 γ₀ fun h0 ↦ δ.ne_zero (by rw [← hγ₀, h0, map_zero]), hγ₀⟩
  obtain ⟨γC, hγC⟩ : ∃ γC : (ValueGroupWithZero (Completion K))ˣ,
      ∀ i j : ι, i < j → (γC : ValueGroupWithZero (Completion K)) ≤ vC (c j - c i) := by
    simpa only [HasTrivialBreadth, not_forall, not_exists, not_and, not_lt] using
      @not_hasTrivialBreadth_of_completeSpace (Completion K) _
        (UniformSpace.Completion.uniformSpace K) inferInstance
        (UniformSpace.Completion.completeSpace K) _ inferInstance _ _ _ _ c hc hno
  obtain ⟨γ, hγ_eq⟩ := hlift γC
  have hγ {i j : ι} (hij : i < j) : mC (γ : ValueGroupWithZero K) ≤ vC (c j - c i) :=
    hγ_eq.symm ▸ hγC i j hij
  obtain ⟨iu⟩ := ‹Nonempty ι›; obtain ⟨ju, hiju⟩ := exists_gt iu
  obtain ⟨ku, hjku⟩ := exists_gt ju; obtain ⟨lu, hklu⟩ := exists_gt ku
  obtain ⟨aK, haK⟩ := hlift (Units.mk0 _ (lt_of_le_of_lt zero_le (hc hjku hklu)).ne')
  obtain ⟨bK, hbK⟩ := hlift (Units.mk0 _ (lt_of_le_of_lt zero_le (hc hiju hjku)).ne')
  have habK : (aK : ValueGroupWithZero K) < bK :=
    hmC_mono.lt_iff_lt.mp (by rw [haK, hbK]; exact hc hiju hjku)
  let u : (ValueGroupWithZero K)ˣ := aK * bK⁻¹
  have hu_lt : (u : ValueGroupWithZero K) < 1 := lt_of_not_ge fun h1 ↦ not_lt_of_ge
    (((one_mul _).symm.trans_le (mul_le_mul' h1 le_rfl)).trans_eq
      (by rw [← Units.val_mul]; simp [u, mul_assoc])) habK
  let fE := f.map aE; let s : Multiset E := fE.roots
  have hev (i : ι) : aE (f.eval (c i)) = aE f.leadingCoeff * (s.map (aE (c i) - ·)).prod := by
    rw [show aE (f.eval (c i)) = fE.eval (aE (c i)) by
      rw [eval_map, ← aeval_def, aeval_algebraMap_apply]; simp [aE, aeval_def]]
    conv_lhs =>
      rw [(IsAlgClosed.splits fE).eq_prod_roots, leadingCoeff_map_of_injective aE.injective]
    simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, s]
  have hroot_bound (r : E) : ∃ (ir : ι) (ur : (ValueGroupWithZero K)ˣ), ∀ i : ι, ir < i →
      mapValueGroupWithZero (Completion K) E (mC (ur : ValueGroupWithZero K)) ≤
        valuation E (aE (c i) - r) := by
    by_cases hr : IsPseudoLimit c r
    · refine ⟨Classical.arbitrary ι, γ, fun i _ ↦ ?_⟩; obtain ⟨j, hij⟩ := exists_gt i
      rw [← neg_sub r (aE (c i)), Valuation.map_neg, hr.val_sub_eq hij, hswap (c i) (c j)]
      exact (mapValueGroupWithZero_strictMono (A := Completion K) (B := E)).monotone (hγ hij)
    · obtain ⟨ir, hir⟩ := hc.eventually_val_sub_eq_of_not_isPseudoLimit hr
      have hne : r - aE (c ir) ≠ 0 := fun h0 ↦ by
        obtain ⟨j, hij⟩ := exists_gt ir
        have hj0 : valuation E (r - aE (c j)) = 0 := by rw [hir j hij, h0, map_zero]
        have hdiff : aE (c j - c ir) = 0 := by
          rw [map_sub, show aE (c j) - aE (c ir) = (r - aE (c ir)) - (r - aE (c j)) by ring,
            h0, (Valuation.zero_iff (valuation E)).mp hj0, sub_self]
        have hle := hγ hij; rw [aE.injective (hdiff.trans (map_zero _).symm), map_zero] at hle
        exact not_lt_of_ge hle (by simpa [map_zero] using hmC_mono (zero_lt_iff.mpr γ.ne_zero))
      obtain ⟨uC, huC⟩ := exists_mapValueGroupWithZero_le_of_ne_zero (F := Completion K) hne
      obtain ⟨ur, hur⟩ := hlift uC
      exact ⟨ir, ur, fun i hi ↦ by
        rw [← neg_sub r (aE (c i)), Valuation.map_neg, hir i hi, hur]; exact huC⟩
  choose ir ur hir using hroot_bound
  let t : Finset ι := insert (Classical.arbitrary ι) (s.toFinset.image ir)
  let i₀ : ι := t.max' (Finset.insert_nonempty _ _)
  obtain ⟨lcK, hlcK⟩ := hlift (Units.mk0 (vC f.leadingCoeff)
    ((Valuation.ne_zero_iff _).mpr (leadingCoeff_ne_zero.mpr hf0)))
  let δ : (ValueGroupWithZero K)ˣ := lcK * (s.map ur).prod
  have hδ (i : ι) (hi : i₀ < i) : mC (δ : ValueGroupWithZero K) ≤ vC (f.eval (c i)) := by
    refine (mapValueGroupWithZero_strictMono (A := Completion K) (B := E)).le_iff_le.mp ?_
    rw [hcoeE, hev i, map_mul, map_multiset_prod, Multiset.map_map,
      show (δ : ValueGroupWithZero K) = (lcK : ValueGroupWithZero K) *
        ((s.map ur).map Units.val).prod by rw [← units_val_multiset_prod]; rfl,
      map_mul, map_mul, show mC (lcK : ValueGroupWithZero K) = vC f.leadingCoeff from hlcK,
      hcoeE, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    exact mul_le_mul' le_rfl (multiset_prod_le_prod s _ _ fun r hr ↦ hir r i
      ((Finset.le_max' t (ir r) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩))).trans_lt hi))
  obtain ⟨i₁, hi₁⟩ := hc.eventually_val_le
  obtain ⟨M, hM1, hMc⟩ : ∃ M : (ValueGroupWithZero K)ˣ, (1 : ValueGroupWithZero K) ≤ M ∧
      ∀ i : ι, i₁ ≤ i → vC (c i) ≤ mC (M : ValueGroupWithZero K) := by
    by_cases h1 : vC (c i₁) ≤ 1
    · exact ⟨1, le_rfl, fun i hi ↦ by simpa using (hi₁ i hi).trans h1⟩
    · obtain ⟨M, hM⟩ := hlift (Units.mk0 (vC (c i₁)) (zero_lt_one.trans (lt_of_not_ge h1)).ne')
      exact ⟨M, hmC_mono.le_iff_le.mp (by rw [map_one, hM]; exact (lt_of_not_ge h1).le),
        fun i hi ↦ by rw [hM]; exact hi₁ i hi⟩
  let sCf : Finset (ValueGroupWithZero (Completion K)) :=
    insert 1 ((Finset.range (f.natDegree + 1)).image fun k ↦ vC (f.coeff k))
  let Cf_val := sCf.max' (Finset.insert_nonempty _ _)
  have hCf1 : 1 ≤ Cf_val := Finset.le_max' sCf 1 (Finset.mem_insert_self _ _)
  obtain ⟨Cf, hCf_eq⟩ := hlift (Units.mk0 Cf_val (zero_lt_one.trans_le hCf1).ne')
  have hCf_eq' : mC (Cf : ValueGroupWithZero K) = Cf_val := hCf_eq
  have hCf_bound (k : ℕ) (hk : k ≤ f.natDegree) : vC (f.coeff k) ≤ mC (Cf : ValueGroupWithZero K) :=
    hCf_eq' ▸ Finset.le_max' sCf _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
  let γ₁ : (ValueGroupWithZero K)ˣ := u * δ * Cf⁻¹ * (M ^ f.natDegree)⁻¹
  let γ₂ : (ValueGroupWithZero K)ˣ := if (γ : ValueGroupWithZero K) ≤ 1 then γ else 1
  let γ' : (ValueGroupWithZero K)ˣ := if (γ₂ : ValueGroupWithZero K) ≤ γ₁ then γ₂ else γ₁
  have hγ'_le_γ₂ : (γ' : ValueGroupWithZero K) ≤ γ₂ := by
    dsimp [γ']; split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
  have hγ'_le_γ : (γ' : ValueGroupWithZero K) ≤ γ := by
    refine hγ'_le_γ₂.trans ?_
    dsimp [γ₂]; split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
  have hγ'_le_one : (γ' : ValueGroupWithZero K) ≤ 1 :=
    hγ'_le_γ₂.trans (by dsimp [γ₂]; split_ifs with h <;> simp [h])
  have hmC_mul_lt : mC (γ' : ValueGroupWithZero K) * mC (Cf : ValueGroupWithZero K) *
      (mC (M : ValueGroupWithZero K)) ^ f.natDegree < mC (δ : ValueGroupWithZero K) := by
    rw [← map_pow, ← map_mul, ← map_mul]; refine hmC_mono ?_
    have hγ'_le_γ₁ : (γ' : ValueGroupWithZero K) ≤ γ₁ := by
      dsimp [γ']; split_ifs with h <;> simp [h]
    have h1 : (γ₁ : ValueGroupWithZero K) * Cf * (M : ValueGroupWithZero K) ^ f.natDegree =
        (u : ValueGroupWithZero K) * δ := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val (show
        γ₁ * Cf * M ^ f.natDegree = u * δ by
        rw [show γ₁ * Cf * M ^ f.natDegree = u * δ * (Cf⁻¹ * Cf) *
          ((M ^ f.natDegree)⁻¹ * M ^ f.natDegree) by dsimp [γ₁]; ac_rfl]; simp)
    exact (mul_le_mul' (mul_le_mul' hγ'_le_γ₁ le_rfl) le_rfl).trans_lt (h1.symm ▸
      lt_of_le_of_ne ((mul_le_mul' hu_lt.le le_rfl).trans_eq (one_mul _)) fun h ↦
        hu_lt.ne (mul_right_cancel₀ δ.ne_zero (h.trans (one_mul _).symm)))
  have hmC_M1 : (1 : ValueGroupWithZero (Completion K)) ≤ mC (M : ValueGroupWithZero K) :=
    (map_one mC) ▸ hmC_mono.monotone hM1
  have hmC_δ_pos : 0 < mC (δ : ValueGroupWithZero K) := by
    simpa [map_zero] using hmC_mono (zero_lt_iff.mpr δ.ne_zero)
  choose cStar hcStar using fun i : ι ↦ isDenseIn_completion K (c i) γ'
  choose cfStar hcfStar using fun k : ℕ ↦ isDenseIn_completion K (f.coeff k) γ'
  let fStar : K[X] := ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (cfStar k)
  have hfStar_coeff (k : ℕ) : fStar.coeff k = if k ≤ f.natDegree then cfStar k else 0 := by
    simp [fStar, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
  have hfStar_deg : fStar.natDegree ≤ f.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun k hk ↦ by simp [hfStar_coeff, not_le_of_gt hk]
  let m₀ : ι := max i₀ i₁
  have hval_eval_eq (i : ι) (hi : m₀ < i) :
      vC (coeK (fStar.eval (cStar i))) = vC (f.eval (c i)) := by
    have hi₁_le : i₁ ≤ i := (le_max_right i₀ i₁).trans hi.le
    have hcStar_le : vC (coeK (cStar i)) ≤ mC (M : ValueGroupWithZero K) := by
      rw [show coeK (cStar i) = c i - (c i - coeK (cStar i)) by ring]
      exact Valuation.map_sub_le vC (hMc i hi₁_le)
        ((hcStar i).le.trans (hmC_mono.monotone (hγ'_le_one.trans hM1)))
    have hdiff1 : vC (f.eval (coeK (cStar i)) - f.eval (c i)) < mC (δ : ValueGroupWithZero K) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
      refine valuation_sum_lt_of_forall _ _ hmC_δ_pos fun k hk ↦ ?_
      have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← mul_sub, sub_pow_eq_mul_sum, map_mul, map_mul, hswap (coeK (cStar i)) (c i)]
      refine ((mul_le_mul' (hCf_bound k hk_le) (mul_le_mul' (hcStar i).le
        (valuation_sum_le_of_forall _ _ fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          rw [map_mul, map_pow, map_pow]
          exact (mul_le_mul' (pow_le_pow_of_le hcStar_le j)
            (pow_le_pow_of_le (hMc i hi₁_le) _)).trans
            ((pow_add _ j (k - 1 - j)).symm.trans_le
              (pow_le_pow_of_one_le hmC_M1 (n := f.natDegree) (by omega)))))).trans_eq
        (by dsimp only [mC]; rw [mul_left_comm, mul_assoc])).trans_lt hmC_mul_lt
    have hdiff2 : vC (coeK (fStar.eval (cStar i)) - f.eval (coeK (cStar i))) <
        mC (δ : ValueGroupWithZero K) := by
      rw [show coeK (fStar.eval (cStar i)) =
          ∑ k ∈ Finset.range (f.natDegree + 1), coeK (cfStar k) * (coeK (cStar i)) ^ k by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hfStar_deg), map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [map_mul, map_pow, hfStar_coeff k]
        simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte],
        Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
      refine valuation_sum_lt_of_forall _ _ hmC_δ_pos fun k hk ↦ ?_
      have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← sub_mul, map_mul, map_pow, hswap (coeK (cfStar k)) (f.coeff k)]
      have h0 : vC (f.coeff k - coeK (cfStar k)) * vC (coeK (cStar i)) ^ k ≤
          mC (γ' : ValueGroupWithZero K) * mC (M : ValueGroupWithZero K) ^ f.natDegree :=
        mul_le_mul' (hcfStar k).le ((pow_le_pow_of_le hcStar_le k).trans
          (pow_le_pow_of_one_le hmC_M1 hk_le))
      have h1 : mC (γ' : ValueGroupWithZero K) * mC (M : ValueGroupWithZero K) ^ f.natDegree ≤
          mC (γ' : ValueGroupWithZero K) * mC (Cf : ValueGroupWithZero K) *
            mC (M : ValueGroupWithZero K) ^ f.natDegree := by
        have hCf1' : (1 : ValueGroupWithZero (Completion K)) ≤ mC (Cf : ValueGroupWithZero K) :=
          hCf_eq'.symm ▸ hCf1
        have hle := mul_le_mul' (mul_le_mul' (le_refl (mC (γ' : ValueGroupWithZero K))) hCf1')
          (le_refl (mC (M : ValueGroupWithZero K) ^ f.natDegree))
        rwa [mul_one] at hle
      exact (h0.trans h1).trans_lt hmC_mul_lt
    rw [show coeK (fStar.eval (cStar i)) =
        (coeK (fStar.eval (cStar i)) - f.eval (c i)) + f.eval (c i) by ring]
    refine Valuation.map_add_eq_of_lt_right vC ?_
    rw [show coeK (fStar.eval (cStar i)) - f.eval (c i) =
        (coeK (fStar.eval (cStar i)) - f.eval (coeK (cStar i))) +
          (f.eval (coeK (cStar i)) - f.eval (c i)) by ring]
    exact ((Valuation.map_add_le_max' vC _ _).trans_lt (max_lt hdiff2 hdiff1)).trans_le
      (hδ i ((le_max_left i₀ i₁).trans_lt hi))
  have hsub_eq {i j : ι} (hij : i < j) : mC (valuation K (cStar j - cStar i)) = vC (c j - c i) := by
    rw [hcoe, map_sub, show coeK (cStar j) - coeK (cStar i) =
        ((coeK (cStar j) - c j) - (coeK (cStar i) - c i)) + (c j - c i) by ring]
    refine Valuation.map_add_eq_of_lt_right vC ?_
    rw [sub_eq_add_neg]
    refine (Valuation.map_add_le_max' vC _ _).trans_lt (max_lt ?_ ?_)
    · change vC _ < vC _; rw [hswap (coeK (cStar j)) (c j)]
      exact (hcStar j).trans_le ((hmC_mono.monotone hγ'_le_γ).trans (hγ hij))
    · change vC _ < vC _; rw [Valuation.map_neg, hswap (coeK (cStar i)) (c i)]
      exact (hcStar i).trans_le ((hmC_mono.monotone hγ'_le_γ).trans (hγ hij))
  have hcStar_pc : IsPseudoCauchy cStar := fun i j k hij hjk ↦ by
    rw [← hmC_mono.lt_iff_lt, ← neg_sub (cStar k) (cStar j), Valuation.map_neg,
      ← neg_sub (cStar j) (cStar i), Valuation.map_neg, hsub_eq hjk, hsub_eq hij,
      hswap (c k) (c j), hswap (c j) (c i)]; exact hc hij hjk
  obtain ⟨iStar, hiStar⟩ := exists_gt m₀
  have hfStar_dec {i j : ι} (hi : iStar ≤ i) (hij : i < j) :
      valuation K (fStar.eval (cStar j)) < valuation K (fStar.eval (cStar i)) := by
    rw [← hmC_mono.lt_iff_lt, hcoe, hcoe, hval_eval_eq j ((hiStar.trans_le hi).trans hij),
      hval_eval_eq i (hiStar.trans_le hi)]; exact hdec hij
  have hcStar_no : ∀ x : K, ¬ IsPseudoLimitIn cStar x := fun x hx ↦ by
    have hxa (i : ι) : vC (coeK x - c i) = mC (valuation K (x - cStar i)) := by
      obtain ⟨j, hij⟩ := exists_gt i
      rw [hcoe, show coeK x - c i = (coeK (cStar i) - c i) + coeK (x - cStar i) by
        rw [map_sub]; ring]
      refine Valuation.map_add_eq_of_lt_right vC ?_
      rw [← hcoe, hx.val_sub_eq hij, ← neg_sub (cStar j) (cStar i), Valuation.map_neg,
        hsub_eq hij, hswap]
      exact (hcStar i).trans_le ((hmC_mono.monotone hγ'_le_γ).trans (hγ hij))
    exact hno (coeK x) fun i j hij ↦ by rw [hxa j, hxa i]; exact hmC_mono (hx hij)
  exact (fun hbr ↦ by
      obtain ⟨i, j, hij, hlt⟩ := hbr γ; exact not_lt_of_ge (hγ hij) (hsub_eq hij ▸ hmC_mono hlt))
    (hmax.hasTrivialBreadth_of_isAlgebraicType hcStar_pc
      ⟨fStar, by
        intro h0; obtain ⟨j, hj⟩ := exists_gt iStar
        have := hfStar_dec le_rfl hj; rw [h0] at this; simp at this,
        iStar, fun _ _ hi hij ↦ hfStar_dec hi hij⟩ hcStar_no)

end ValuativeRel
