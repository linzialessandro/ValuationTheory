/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary6_10Arbitrary

/-!
# Kuhlmann, Lemma 6.5 (transitivity of vs-defectless extensions)

Formalizes the second half (transitivity) of Kuhlmann, Lemma 6.5: if `K → E → L` is a tower of
valued fields and `(L|E, v)` and `(E|K, v)` are vs-defectless, then `(L|K, v)` is vs-defectless.
Together with `IsVsDefectless.subextension` in `ValuationTheory.Tame.Corollary6_10Arbitrary`,
this completes Kuhlmann, Lemma 6.5.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.2 (p. 141), Lemma 6.5.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

namespace ValuativeRel

private lemma valuation_map_sum_eq_sup
    {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [ValuativeRel E] [ValuativeRel L] [ValuativeExtension E L]
    {n : ℕ} (a : Fin n → E) (c : Fin n → K)
    (h : valuation E (∑ i, algebraMap K E (c i) * a i) =
      Finset.univ.sup fun i ↦ valuation E (algebraMap K E (c i) * a i)) :
    valuation L (algebraMap E L (∑ i, algebraMap K E (c i) * a i)) =
      Finset.univ.sup fun i ↦
        valuation L (algebraMap K L (c i) * algebraMap E L (a i)) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sup_empty, map_zero]
    exact bot_eq_zero.symm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ valuation E (algebraMap K E (c i) * a i))
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hm := mapValueGroupWithZero_strictMono (A := E) (B := L)
    have hterm : ∀ i : Fin n,
        mapValueGroupWithZero (A := E) (B := L) (valuation E (algebraMap K E (c i) * a i)) =
          valuation L (algebraMap K L (c i) * algebraMap E L (a i)) := fun i ↦ by
      rw [mapValueGroupWithZero_valuation, map_mul, ← IsScalarTower.algebraMap_apply K E L]
    have hsupE : (Finset.univ.sup fun i ↦ valuation E (algebraMap K E (c i) * a i)) =
        valuation E (algebraMap K E (c i₀) * a i₀) :=
      le_antisymm (Finset.sup_le fun i hi ↦ hi₀ i hi)
        (Finset.le_sup (f := fun i ↦ valuation E (algebraMap K E (c i) * a i))
          (Finset.mem_univ _))
    have hsupL : (Finset.univ.sup fun i ↦
          valuation L (algebraMap K L (c i) * algebraMap E L (a i))) =
        valuation L (algebraMap K L (c i₀) * algebraMap E L (a i₀)) :=
      le_antisymm (Finset.sup_le fun i hi ↦ by
          rw [← hterm i, ← hterm i₀]; exact hm.monotone (hi₀ i hi))
        (Finset.le_sup
          (f := fun i ↦ valuation L (algebraMap K L (c i) * algebraMap E L (a i)))
          (Finset.mem_univ _))
    rw [hsupL, ← hterm i₀, ← mapValueGroupWithZero_valuation (A := E) (B := L), h, hsupE]

private lemma sup_mul_eq_sup {L : Type*} [Field L] [ValuativeRel L]
    {n : ℕ} (f : Fin n → ValueGroupWithZero L) (x : ValueGroupWithZero L) :
    (Finset.univ.sup f) * x = Finset.univ.sup fun i ↦ f i * x := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero, zero_mul]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ f
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hsup : Finset.univ.sup f = f i₀ :=
      le_antisymm (Finset.sup_le fun i hi ↦ hi₀ i hi)
        (Finset.le_sup (f := f) (Finset.mem_univ _))
    refine le_antisymm ?_ (Finset.sup_le fun i _ ↦
      mul_le_mul_left (Finset.le_sup (f := f) (Finset.mem_univ i)) x)
    rw [hsup]
    exact Finset.le_sup (f := fun i ↦ f i * x) (Finset.mem_univ i₀)

private lemma linearIndependent_of_valuation_sum_eq_sup
    {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel L]
    {n : ℕ} {b : Fin n → L}
    (hb0 : ∀ i, b i ≠ 0)
    (hbval : ∀ c : Fin n → K,
      valuation L (∑ i, algebraMap K L (c i) * b i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i)) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ j, algebraMap K L (c j) * b j = 0 := by
    simpa [Algebra.smul_def] using hc
  have hsup := hbval c
  rw [hsum, map_zero] at hsup
  have hle : valuation L (algebraMap K L (c i) * b i) ≤ 0 := by
    rw [hsup]
    exact Finset.le_sup (f := fun j ↦ valuation L (algebraMap K L (c j) * b j))
      (Finset.mem_univ i)
  have hterm : algebraMap K L (c i) * b i = 0 :=
    (valuation L).zero_iff.mp (le_antisymm hle zero_le)
  rcases mul_eq_zero.mp hterm with h | h
  · exact (map_eq_zero_iff _ (algebraMap K L).injective).mp h
  · exact (hb0 i h).elim

private lemma exists_valuationBasis_of_le_span
    {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel L]
    {n : ℕ} {d : Fin n → L}
    (hd0 : ∀ i, d i ≠ 0)
    (hdval : ∀ c : Fin n → K,
      valuation L (∑ i, algebraMap K L (c i) * d i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * d i))
    {W : Submodule K L} (hW : W ≤ Submodule.span K (Set.range d)) :
    ∃ (r : ℕ) (u : Fin r → L),
      (∀ k, u k ≠ 0) ∧ Submodule.span K (Set.range u) = W ∧
      ∀ c : Fin r → K,
        valuation L (∑ k, algebraMap K L (c k) * u k) =
          Finset.univ.sup fun k ↦ valuation L (algebraMap K L (c k) * u k) := by
  induction n generalizing W with
  | zero =>
    have hWbot : W = ⊥ :=
      le_bot_iff.mp (hW.trans (le_of_eq (by rw [Set.range_eq_empty, Submodule.span_empty])))
    refine ⟨0, Fin.elim0, fun k ↦ k.elim0, ?_, fun c ↦ ?_⟩
    · rw [hWbot, Set.range_eq_empty, Submodule.span_empty]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sup_empty, map_zero]
      exact bot_eq_zero.symm
  | succ n ih =>
    by_cases hWbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun k ↦ k.elim0, ?_, fun c ↦ ?_⟩
      · rw [hWbot, Set.range_eq_empty, Submodule.span_empty]
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sup_empty, map_zero]
        exact bot_eq_zero.symm
    · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hW hwW)
      have hw_eq : w = ∑ i, algebraMap K L (α i) * d i :=
        hα.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i ↦ valuation L (algebraMap K L (α i) * d i)) ⟨0, Finset.mem_univ 0⟩
      have hw_val : valuation L w = valuation L (algebraMap K L (α i₀) * d i₀) := by
        rw [hw_eq, hdval α]
        exact le_antisymm (Finset.sup_le fun i hi ↦ hi₀ i hi)
          (Finset.le_sup (f := fun i ↦ valuation L (algebraMap K L (α i) * d i))
            (Finset.mem_univ i₀))
      have hα₀ : α i₀ ≠ 0 := fun h0 ↦
        hw0 ((valuation L).zero_iff.mp (by rw [hw_val, h0, map_zero, zero_mul, map_zero]))
      let d' : Fin n → L := fun j ↦ d (i₀.succAbove j)
      have hd'val : ∀ c : Fin n → K,
          valuation L (∑ j, algebraMap K L (c j) * d' j) =
            Finset.univ.sup fun j ↦ valuation L (algebraMap K L (c j) * d' j) := fun c ↦ by
        let c' : Fin (n + 1) → K := Fin.insertNth i₀ (0 : K) c
        have hc'_same : c' i₀ = 0 := by simp only [c', Fin.insertNth_apply_same]
        have hc'_succ : ∀ j : Fin n, c' (i₀.succAbove j) = c j := fun j ↦ by
          simp only [c', Fin.insertNth_apply_succAbove]
        have hsum : ∑ i : Fin (n + 1), algebraMap K L (c' i) * d i =
            ∑ j : Fin n, algebraMap K L (c j) * d' j := by
          rw [Fin.sum_univ_succAbove _ i₀]
          simp [d', hc'_same, hc'_succ]
        have hsup : (Finset.univ.sup fun i : Fin (n + 1) ↦
              valuation L (algebraMap K L (c' i) * d i)) =
            Finset.univ.sup fun j : Fin n ↦ valuation L (algebraMap K L (c j) * d' j) := by
          refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
          · by_cases hi : i = i₀
            · subst hi
              simp only [hc'_same, map_zero, zero_mul]
              exact zero_le
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              simpa only [d', hc'_succ] using
                Finset.le_sup (f := fun j ↦ valuation L (algebraMap K L (c j) * d' j))
                  (Finset.mem_univ j)
          · simpa only [d', hc'_succ] using
              Finset.le_sup
                (f := fun i ↦ valuation L (algebraMap K L (c' i) * d i))
                (Finset.mem_univ (i₀.succAbove j))
        rw [← hsum, hdval c', hsup]
      let W₀ : Submodule K L := W ⊓ Submodule.span K (Set.range d')
      have hd'0 : ∀ j : Fin n, d' j ≠ 0 := fun j ↦ hd0 (i₀.succAbove j)
      have hW₀ : W₀ ≤ Submodule.span K (Set.range d') := inf_le_right
      obtain ⟨r, u, hu0, huspan, huval⟩ := ih hd'0 hd'val hW₀
      let u' : Fin (r + 1) → L := Fin.cons w u
      refine ⟨r + 1, u',
        fun k ↦ Fin.cases (by simpa [u'] using hw0) (fun j ↦ by simpa [u'] using hu0 j) k,
        ?_, fun c ↦ ?_⟩
      · refine le_antisymm (Submodule.span_le.mpr ?_) fun y hyW ↦ ?_
        · rintro _ ⟨k, rfl⟩
          refine Fin.cases (by simpa [u'] using hwW) (fun j ↦ ?_) k
          have huW₀ : u j ∈ W₀ := by
            rw [← huspan]
            exact Submodule.subset_span (Set.mem_range_self j)
          simpa [u'] using huW₀.1
        · obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hW hyW)
          have hy_eq : y = ∑ i, algebraMap K L (γ i) * d i :=
            hγ.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
          let t : K := γ i₀ / α i₀
          have hsubW : y - t • w ∈ W := W.sub_mem hyW (W.smul_mem t hwW)
          have hsub_eq : y - t • w =
              ∑ j : Fin n,
                algebraMap K L (γ (i₀.succAbove j) - t * α (i₀.succAbove j)) * d' j := by
            have h1 : y - t • w =
                ∑ i : Fin (n + 1), algebraMap K L (γ i - t * α i) * d i := by
              rw [hy_eq, Algebra.smul_def, hw_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by
                rw [map_sub, map_mul, sub_mul, mul_assoc]
            rw [h1, Fin.sum_univ_succAbove _ i₀]
            have h0 : γ i₀ - t * α i₀ = 0 := by simp [t, div_mul_cancel₀ _ hα₀]
            simp [h0, d']
          have hsubW₀ : y - t • w ∈ W₀ := ⟨hsubW, by
            rw [hsub_eq]
            exact sum_mem fun j _ ↦ by
              rw [← Algebra.smul_def]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩
          have hsub_span : y - t • w ∈ Submodule.span K (Set.range u) := by
            rw [huspan]
            exact hsubW₀
          obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hsub_span
          let a' : Fin (r + 1) → K := Fin.cons t a
          refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨a', ?_⟩
          rw [Fin.sum_univ_succ]
          simp only [a', u', Fin.cons_zero, Fin.cons_succ]
          rw [ha]
          abel
      · let x : L := ∑ k : Fin r, algebraMap K L (c k.succ) * u k
        have hsum_eq : ∑ k : Fin (r + 1), algebraMap K L (c k) * u' k =
            algebraMap K L (c 0) * w + x := by
          rw [Fin.sum_univ_succ]
          simp [x, u']
        have hxW₀ : x ∈ W₀ := by
          rw [← huspan]
          exact sum_mem fun k _ ↦ by
            rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
        obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxW₀.2
        have hx_eq : x = ∑ j : Fin n, algebraMap K L (β j) * d' j :=
          hβ.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
        let β' : Fin (n + 1) → K := Fin.insertNth i₀ (0 : K) β
        have hβ'_same : β' i₀ = 0 := by simp only [β', Fin.insertNth_apply_same]
        have hβ'_succ : ∀ j : Fin n, β' (i₀.succAbove j) = β j := fun j ↦ by
          simp only [β', Fin.insertNth_apply_succAbove]
        have hcomb : algebraMap K L (c 0) * w + x =
            ∑ i : Fin (n + 1), algebraMap K L (c 0 * α i + β' i) * d i := by
          rw [Fin.sum_univ_succAbove _ i₀]
          simp only [hβ'_same, add_zero, hβ'_succ]
          rw [hw_eq, hx_eq, Finset.mul_sum, Fin.sum_univ_succAbove _ i₀, add_assoc,
            ← Finset.sum_add_distrib]
          congr 1
          · rw [map_mul, mul_assoc]
          · exact Finset.sum_congr rfl fun j _ ↦ by
              rw [map_add, map_mul, add_mul, mul_assoc]
        have hcw_le : valuation L (algebraMap K L (c 0) * w) ≤
            valuation L (algebraMap K L (c 0) * w + x) := by
          rw [hcomb, hdval (fun i ↦ c 0 * α i + β' i)]
          calc valuation L (algebraMap K L (c 0) * w)
              = valuation L (algebraMap K L (c 0)) * valuation L w := map_mul _ _ _
            _ = valuation L (algebraMap K L (c 0)) *
                  valuation L (algebraMap K L (α i₀) * d i₀) := by rw [hw_val]
            _ = valuation L (algebraMap K L (c 0 * α i₀ + β' i₀) * d i₀) := by
                  simp [hβ'_same, map_mul, mul_assoc]
            _ ≤ _ := Finset.le_sup
                  (f := fun i ↦ valuation L (algebraMap K L (c 0 * α i + β' i) * d i))
                  (Finset.mem_univ i₀)
        have hx_le : valuation L x ≤ valuation L (algebraMap K L (c 0) * w + x) := by
          have hx' : x = (algebraMap K L (c 0) * w + x) - algebraMap K L (c 0) * w := by ring
          exact (congrArg (valuation L) hx').trans_le
            (Valuation.map_sub_le (valuation L) le_rfl hcw_le)
        have hmax : valuation L (algebraMap K L (c 0) * w + x) =
            max (valuation L (algebraMap K L (c 0) * w)) (valuation L x) :=
          le_antisymm (Valuation.map_add_le_max' (valuation L) _ _) (max_le hcw_le hx_le)
        rw [hsum_eq, hmax, huval (fun k ↦ c k.succ)]
        refine le_antisymm ?_ (Finset.sup_le fun k _ ↦ ?_)
        · refine max_le ?_ (Finset.sup_le fun k _ ↦ ?_)
          · simpa [u'] using Finset.le_sup
              (f := fun k : Fin (r + 1) ↦ valuation L (algebraMap K L (c k) * u' k))
              (Finset.mem_univ (0 : Fin (r + 1)))
          · simpa [u'] using Finset.le_sup
              (f := fun k : Fin (r + 1) ↦ valuation L (algebraMap K L (c k) * u' k))
              (Finset.mem_univ k.succ)
        · refine Fin.cases ?_ (fun j ↦ ?_) k
          · simp only [u', Fin.cons_zero]
            exact le_max_left _ _
          · simp only [u', Fin.cons_succ]
            exact (Finset.le_sup
              (f := fun k : Fin r ↦ valuation L (algebraMap K L (c k.succ) * u k))
              (Finset.mem_univ j)).trans (le_max_right _ _)

/-- **Kuhlmann, Lemma 6.5** (second half, transitivity): if `K → E → L` is a tower of valued
fields and `(L|E, v)` and `(E|K, v)` are vs-defectless, then `(L|K, v)` is vs-defectless. -/
theorem IsVsDefectless.trans
    {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [ValuativeRel K] [ValuativeRel E] [ValuativeRel L]
    [ValuativeExtension K E] [ValuativeExtension E L] [ValuativeExtension K L]
    (hLE : IsVsDefectless E L) (hEK : IsVsDefectless K E) : IsVsDefectless K L := by
  classical
  intro W hW
  have : FiniteDimensional K W := hW
  let v := Module.finBasis K W
  let S : Set L := Set.range fun i ↦ (v i : L)
  let V : Submodule E L := Submodule.span E (W : Set L)
  have hV_eq : V = Submodule.span E S := by
    refine le_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span (v i).2)
    have hrepr : ∑ i, v.repr ⟨w, hw⟩ i • (v i : L) = w := by
      have h1 := congrArg Subtype.val (v.sum_repr ⟨w, hw⟩)
      rw [Submodule.coe_sum] at h1
      simpa only [SetLike.val_smul] using h1
    rw [← hrepr]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K E L, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hV : FiniteDimensional E V := by
    rw [hV_eq]
    exact FiniteDimensional.span_of_finite E (Set.finite_range _)
  obtain ⟨m, b, hb0, hbspan, hbval⟩ := hLE V hV
  have hb_mem : ∀ j : Fin m, b j ∈ V := fun j ↦
    hbspan ▸ Submodule.subset_span (Set.mem_range_self j)
  let bV : Fin m → V := fun j ↦ ⟨b j, hb_mem j⟩
  have hli : LinearIndependent E b := linearIndependent_of_valuation_sum_eq_sup hb0 hbval
  have hliV : LinearIndependent E bV := by
    rw [Fintype.linearIndependent_iff]
    intro e he
    apply (Fintype.linearIndependent_iff.mp hli) e
    have h := congrArg Subtype.val he
    simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using h
  have hspV : ⊤ ≤ Submodule.span E (Set.range bV) := by
    intro x _
    have hx : (x : L) ∈ Submodule.span E (Set.range b) := by
      rw [hbspan]
      exact x.2
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hx
    refine (Submodule.mem_span_range_iff_exists_fun E).mpr ⟨e, Subtype.ext ?_⟩
    simpa only [Submodule.coe_sum, SetLike.val_smul] using he
  let B : Module.Basis (Fin m) E V := Module.Basis.mk hliV hspV
  have hB_apply : ∀ j : Fin m, (B j : L) = b j := fun j ↦
    congrArg Subtype.val (Module.Basis.mk_apply hliV hspV j)
  let ιW : W → V := fun w ↦ ⟨(w : L), Submodule.subset_span w.2⟩
  let coordK : Fin m → (W →ₗ[K] E) := fun j ↦
    { toFun := fun w ↦ B.repr (ιW w) j
      map_add' := fun x y ↦ by
        have h : ιW (x + y) = ιW x + ιW y := Subtype.ext rfl
        rw [h, map_add, Finsupp.add_apply]
      map_smul' := fun k x ↦ by
        have h : ιW (k • x) = algebraMap K E k • ιW x := Subtype.ext <| by
          simp only [ιW, SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply K E L]
        rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def] }
  have hreprW : ∀ w : W,
      ∑ j : Fin m, algebraMap E L (coordK j w) * b j = (w : L) := fun w ↦ by
    have h1 := congrArg Subtype.val (B.sum_repr (ιW w))
    rw [Submodule.coe_sum] at h1
    simp only [SetLike.val_smul, Algebra.smul_def, hB_apply] at h1
    exact h1
  let U : Fin m → Submodule K E := fun j ↦ (⊤ : Submodule K W).map (coordK j)
  have hU_ex : ∀ j : Fin m, ∃ (s : ℕ) (a : Fin s → E),
      (∀ k, a k ≠ 0) ∧ Submodule.span K (Set.range a) = U j ∧
      ∀ c : Fin s → K,
        valuation E (∑ k, algebraMap K E (c k) * a k) =
          Finset.univ.sup fun k ↦ valuation E (algebraMap K E (c k) * a k) :=
    fun j ↦ hEK (U j) (Module.Finite.map (⊤ : Submodule K W) (coordK j))
  choose s a ha0 haspan haval using hU_ex
  let ι := Σ j : Fin m, Fin (s j)
  let d0 : ι → L := fun p ↦ algebraMap E L (a p.1 p.2) * b p.1
  have hd0_nz : ∀ p : ι, d0 p ≠ 0 := fun p ↦
    mul_ne_zero ((map_ne_zero (algebraMap E L)).mpr (ha0 p.1 p.2)) (hb0 p.1)
  have hW_le0 : W ≤ Submodule.span K (Set.range d0) := by
    intro w hw
    rw [show w = ∑ j : Fin m, algebraMap E L (coordK j ⟨w, hw⟩) * b j from
      (hreprW ⟨w, hw⟩).symm]
    refine sum_mem fun j _ ↦ ?_
    have hmem : coordK j ⟨w, hw⟩ ∈ U j :=
      Submodule.mem_map.mpr ⟨⟨w, hw⟩, Submodule.mem_top, rfl⟩
    have hmem_span : coordK j ⟨w, hw⟩ ∈ Submodule.span K (Set.range (a j)) := by
      rw [haspan j]
      exact hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem_span
    have hcoord : coordK j ⟨w, hw⟩ = ∑ k : Fin (s j), algebraMap K E (c k) * a j k :=
      hc.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
    rw [hcoord, map_sum, Finset.sum_mul]
    refine sum_mem fun k _ ↦ ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply K E L, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, k⟩, rfl⟩)
  have hd0_val : ∀ c : ι → K,
      valuation L (∑ p : ι, algebraMap K L (c p) * d0 p) =
        Finset.univ.sup fun p : ι ↦ valuation L (algebraMap K L (c p) * d0 p) := by
    intro c
    let e : Fin m → E := fun j ↦ ∑ k : Fin (s j), algebraMap K E (c ⟨j, k⟩) * a j k
    have hsum : ∑ p : ι, algebraMap K L (c p) * d0 p =
        ∑ j : Fin m, algebraMap E L (e j) * b j := by
      change ∑ p : Σ j : Fin m, Fin (s j), algebraMap K L (c p) * d0 p = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply K E L, mul_assoc]
    have hterm : ∀ j : Fin m,
        valuation L (algebraMap E L (e j) * b j) =
          Finset.univ.sup fun k : Fin (s j) ↦
            valuation L (algebraMap K L (c ⟨j, k⟩) * d0 ⟨j, k⟩) := fun j ↦ by
      rw [map_mul, valuation_map_sum_eq_sup (a j) (fun k ↦ c ⟨j, k⟩) (haval j _),
        sup_mul_eq_sup]
      refine Finset.sup_congr rfl fun k _ ↦ ?_
      rw [← map_mul, mul_assoc]
    rw [hsum, hbval e]
    simp_rw [hterm]
    refine le_antisymm (Finset.sup_le fun j _ ↦ Finset.sup_le fun k _ ↦
        Finset.le_sup (f := fun p : ι ↦ valuation L (algebraMap K L (c p) * d0 p))
          (Finset.mem_univ (⟨j, k⟩ : ι)))
      (Finset.sup_le fun p _ ↦
        (Finset.le_sup (f := fun k : Fin (s p.1) ↦
            valuation L (algebraMap K L (c ⟨p.1, k⟩) * d0 ⟨p.1, k⟩))
          (Finset.mem_univ p.2)).trans
        (Finset.le_sup (f := fun j : Fin m ↦
            Finset.univ.sup fun k : Fin (s j) ↦
              valuation L (algebraMap K L (c ⟨j, k⟩) * d0 ⟨j, k⟩))
          (Finset.mem_univ p.1)))
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → L := fun i ↦ d0 (eqv.symm i)
  have hd_nz : ∀ i, d i ≠ 0 := fun i ↦ hd0_nz (eqv.symm i)
  have hW_le : W ≤ Submodule.span K (Set.range d) := by
    have hrange : Set.range d = Set.range d0 := eqv.symm.surjective.range_comp d0
    rwa [hrange]
  have hd_val : ∀ c : Fin (Fintype.card ι) → K,
      valuation L (∑ i, algebraMap K L (c i) * d i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * d i) := by
    intro c
    let c0 : ι → K := fun p ↦ c (eqv p)
    have hsum : ∑ i, algebraMap K L (c i) * d i = ∑ p, algebraMap K L (c0 p) * d0 p := by
      refine Fintype.sum_equiv eqv.symm _ _ fun i ↦ ?_
      simp [c0, d]
    have hsup : (Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * d i)) =
        Finset.univ.sup fun p ↦ valuation L (algebraMap K L (c0 p) * d0 p) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        simpa [c0, d] using Finset.le_sup (s := Finset.univ)
          (f := fun p ↦ valuation L (algebraMap K L (c0 p) * d0 p))
          (Finset.mem_univ (eqv.symm i))
      · refine Finset.sup_le fun p _ ↦ ?_
        simpa [c0, d] using Finset.le_sup (s := Finset.univ)
          (f := fun i ↦ valuation L (algebraMap K L (c i) * d i))
          (Finset.mem_univ (eqv p))
    rw [hsum, hsup, hd0_val]
  exact exists_valuationBasis_of_le_span hd_nz hd_val hW_le

end ValuativeRel
