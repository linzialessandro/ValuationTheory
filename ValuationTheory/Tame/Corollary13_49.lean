/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary13_41
public import ValuationTheory.Tame.Lemma13_48

/-!
# Finite-rank reduction for valued function fields over separably tame fields (Corollary 13.49)

This file formalizes **Kuhlmann, §13.10, Corollary 13.49**: Corollary 13.41 holds for separably
tame fields in place of tame fields, preserving separability of `F / K(T)` and cofinality of
`vK` in `vF`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.10, Corollary 13.49.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

private lemma inv_le_inv_of_le {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {a b : G} (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rw [← mul_le_mul_iff_left b, mul_inv_cancel, ← mul_le_mul_iff_right a,
    one_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact h

private lemma isConvexSubgroup_total {K : Type u} [Field K] [ValuativeRel K]
    {H₁ H₂ : Subgroup (ValueGroupWithZero K)ˣ}
    (h₁ : IsConvexSubgroup H₁) (h₂ : IsConvexSubgroup H₂) : H₁ ≤ H₂ ∨ H₂ ≤ H₁ := by
  by_cases hle : H₁ ≤ H₂; · exact Or.inl hle
  right; obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  have haux : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → ∀ x ∈ H₂, 1 ≤ x → x ∈ H₁ := fun a ha1 ha2 ha x hx2 hx ↦
    (le_total x a).elim (h₁ a ha1 x hx) fun hax ↦ (ha2 (h₂ x hx2 a ha hax)).elim
  have hmem : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → H₂ ≤ H₁ := fun a ha1 ha2 ha x hx2 ↦
    (le_total 1 x).elim (haux a ha1 ha2 ha x hx2) fun hx ↦
      H₁.inv_mem_iff.mp (haux a ha1 ha2 ha x⁻¹ (H₂.inv_mem hx2) (Left.one_le_inv_iff.mpr hx))
  exact (le_total 1 g).elim (hmem g hg1 hg2) fun hg ↦
    hmem g⁻¹ (H₁.inv_mem hg1) (fun h ↦ hg2 (H₂.inv_mem_iff.mp h)) (Left.one_le_inv_iff.mpr hg)

private lemma mem_of_zpow_mem_of_isConvex {K : Type u} [Field K] [ValuativeRel K]
    {H : Subgroup (ValueGroupWithZero K)ˣ} (hH : IsConvexSubgroup H)
    {g : (ValueGroupWithZero K)ˣ} {n : ℤ} (hn : n ≠ 0) (hg : g ^ n ∈ H) : g ∈ H := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact mem_of_pow_mem_of_isConvex hH (by exact_mod_cast hn) (by simpa [zpow_natCast] using hg)
  · exact mem_of_pow_mem_of_isConvex hH (fun h ↦ hn (by simp [h]))
      (H.inv_mem_iff.mp (by simpa [zpow_neg, zpow_natCast] using hg))

private def convexHull {F : Type u} [Field F] [ValuativeRel F]
    (G : Subgroup (ValueGroupWithZero F)ˣ) : Subgroup (ValueGroupWithZero F)ˣ where
  carrier := { g | ∃ a ∈ G, 1 ≤ a ∧ a⁻¹ ≤ g ∧ g ≤ a }
  one_mem' := ⟨1, G.one_mem, le_rfl, by simp, le_rfl⟩
  mul_mem' := by
    rintro x y ⟨a, haG, ha1, hax, hxa⟩ ⟨b, hbG, hb1, hby, hyb⟩
    refine ⟨a * b, G.mul_mem haG hbG, one_le_mul ha1 hb1, ?_,
      ((mul_le_mul_iff_right y).mpr hxa).trans ((mul_le_mul_iff_left a).mpr hyb)⟩
    rw [mul_inv_rev, mul_comm b⁻¹ a⁻¹]
    exact ((mul_le_mul_iff_right b⁻¹).mpr hax).trans ((mul_le_mul_iff_left x).mpr hby)
  inv_mem' := by
    rintro x ⟨a, haG, ha1, hax, hxa⟩
    exact ⟨a, haG, ha1, inv_le_inv_of_le hxa, by simpa using inv_le_inv_of_le hax⟩

private lemma isConvexSubgroup_convexHull {F : Type u} [Field F] [ValuativeRel F]
    (G : Subgroup (ValueGroupWithZero F)ˣ) : IsConvexSubgroup (convexHull G) := by
  rintro a ⟨b, hbG, hb1, -, hab⟩ x hx1 hxa
  exact ⟨b, hbG, hb1, (by simpa using inv_le_inv_of_le hb1 : b⁻¹ ≤ 1).trans hx1, hxa.trans hab⟩

private lemma le_convexHull {F : Type u} [Field F] [ValuativeRel F]
    (G : Subgroup (ValueGroupWithZero F)ˣ) : G ≤ convexHull G := fun g hg ↦ by
  rcases le_total 1 g with h | h
  · exact ⟨g, hg, h, (by simpa using inv_le_inv_of_le h : g⁻¹ ≤ 1).trans h, le_rfl⟩
  · exact ⟨g⁻¹, G.inv_mem hg, Left.one_le_inv_iff.mpr h, by simp,
      h.trans (Left.one_le_inv_iff.mpr h)⟩

private lemma convexHull_le_of_isConvex {F : Type u} [Field F] [ValuativeRel F]
    {G H : Subgroup (ValueGroupWithZero F)ˣ} (hH : IsConvexSubgroup H) (hGH : G ≤ H) :
    convexHull G ≤ H := by
  rintro x ⟨a, haG, -, hax, hxa⟩
  rcases le_total 1 x with hx | hx
  · exact hH a (hGH haG) x hx hxa
  · exact H.inv_mem_iff.mp (hH a (hGH haG) x⁻¹ (Left.one_le_inv_iff.mpr hx)
      (by simpa using inv_le_inv_of_le hax))

private lemma exists_gt_one_not_mem {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {H : Subgroup G} (hne : H ≠ ⊤) : ∃ g : G, 1 < g ∧ g ∉ H := by
  obtain ⟨γ, hγ⟩ := not_forall.mp fun h ↦ hne (eq_top_iff.mpr fun g _ ↦ h g)
  exact (le_total 1 γ).elim
    (fun h ↦ ⟨γ, lt_of_le_of_ne h (fun h1 ↦ hγ (h1 ▸ H.one_mem)), hγ⟩)
    fun h ↦ ⟨γ⁻¹, lt_of_le_of_ne (Left.one_le_inv_iff.mpr h)
      (fun h1 ↦ hγ (H.inv_mem_iff.mp (h1 ▸ H.one_mem))), fun hm ↦ hγ (H.inv_mem_iff.mp hm)⟩

private lemma finset_exists_max_of_total {α : Type*} [PartialOrder α]
    (A : Finset α) (hAne : A.Nonempty) (htot : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x) :
    ∃ M ∈ A, ∀ x ∈ A, x ≤ M := by
  classical
  refine Finset.induction_on A (fun h ↦ (Finset.not_nonempty_empty h).elim)
    (fun a s _ ih _ htot ↦ ?_) hAne htot
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ le_of_eq (Finset.mem_singleton.mp hx)⟩
  · obtain ⟨M, hMs, hMmax⟩ := ih hne fun x hx y hy ↦
      htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    rcases htot a (Finset.mem_insert_self a s) M (Finset.mem_insert_of_mem hMs) with hle | hle
    · exact ⟨M, Finset.mem_insert_of_mem hMs, fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hle) (hMmax x)⟩
    · exact ⟨a, Finset.mem_insert_self a s, fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ le_of_eq h) fun h ↦ (hMmax x h).trans hle⟩

private lemma finset_strictMono_enum {α : Type*} [PartialOrder α] :
    ∀ (n : ℕ) (A : Finset α), A.card = n → (∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x) →
      ∃ e : Fin n → α, StrictMono e ∧ ∀ i, e i ∈ A := by
  intro n; induction n with
  | zero => intro _ _ _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro A hcard htot; classical
    obtain ⟨M, hMA, hMmax⟩ := finset_exists_max_of_total A (Finset.card_pos.mp (by omega)) htot
    obtain ⟨e', he'mono, he'mem⟩ := ih (A.erase M)
      (by rw [Finset.card_erase_of_mem hMA, hcard]; simp)
      fun x hx y hy ↦ htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    refine ⟨fun i ↦ if h : i.1 < n then e' ⟨i.1, h⟩ else M, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hi : i.1 < n := by omega
      by_cases hj : j.1 < n
      · simp only [hi, hj, ↓reduceDIte]; exact he'mono (Fin.mk_lt_mk.mpr hij)
      · simp only [hi, hj, ↓reduceDIte]; have hm := he'mem ⟨i.1, hi⟩
        exact lt_of_le_of_ne (hMmax _ (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
    · by_cases hi : i.1 < n
      · simp only [hi, ↓reduceDIte]; exact Finset.mem_of_mem_erase (he'mem ⟨i.1, hi⟩)
      · simp only [hi, ↓reduceDIte]; exact hMA

private def relAlgClosure {K : Type u} [Field K] (L : Subfield K) : Subfield K where
  carrier := { x : K | IsAlgebraic L x }
  zero_mem' := isIntegral_zero.isAlgebraic
  one_mem' := isIntegral_one.isAlgebraic
  add_mem' := fun hx hy ↦ (hx.isIntegral.add hy.isIntegral).isAlgebraic
  neg_mem' := fun hx ↦ hx.isIntegral.neg.isAlgebraic
  mul_mem' := fun hx hy ↦ (hx.isIntegral.mul hy.isIntegral).isAlgebraic
  inv_mem' := fun {x} hx ↦ by
    have : FiniteDimensional L (IntermediateField.adjoin L {x}) :=
      adjoin.finiteDimensional hx.isIntegral
    exact ((IsIntegral.of_finite L (⟨x⁻¹, inv_mem (subset_adjoin L {x} rfl)⟩ :
      IntermediateField.adjoin L {x})).map (IntermediateField.adjoin L {x}).val).isAlgebraic

private lemma isSeparable_of_separable_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} {p : K[X]} (hp : p.Separable) (h0 : Polynomial.aeval x p = 0) : IsSeparable K x := by
  obtain ⟨q, hq⟩ := minpoly.dvd K x h0; obtain ⟨u, v, huv⟩ := hp
  refine ⟨u * q + v * Polynomial.derivative q, v * q, ?_⟩
  rw [hq, Polynomial.derivative_mul] at huv
  calc (u * q + v * Polynomial.derivative q) * minpoly K x +
        v * q * Polynomial.derivative (minpoly K x)
      _ = u * (minpoly K x * q) + v * (Polynomial.derivative (minpoly K x) * q +
            minpoly K x * Polynomial.derivative q) := by ring
      _ = 1 := huv

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma isFinite_convexSubgroups_of_finite_trdeg
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    [ValuativeRel k] [ValuativeRel L] [ValuativeExtension k L]
    (hfin_k : { H : Subgroup (ValueGroupWithZero k)ˣ | IsConvexSubgroup H }.Finite)
    (S : Finset L) (halg : ∀ x : L, IsAlgebraic (IntermediateField.adjoin k (S : Set L)) x) :
    { H : Subgroup (ValueGroupWithZero L)ˣ | IsConvexSubgroup H }.Finite := by
  classical; by_contra hinf
  let N : ℕ := hfin_k.toFinset.card; let m : ℕ := N + S.card + 1
  obtain ⟨G, hGsub, hGcard⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
  obtain ⟨C, hCmono, hCmem⟩ := finset_strictMono_enum (m + 1) G hGcard
    fun H₁ h₁ H₂ h₂ ↦ isConvexSubgroup_total (hGsub h₁) (hGsub h₂)
  have hCconv : ∀ i, IsConvexSubgroup (C i) := fun i ↦ hGsub (hCmem i)
  let φ : (ValueGroupWithZero k)ˣ →* (ValueGroupWithZero L)ˣ :=
    Units.map (mapValueGroupWithZero k L).toMonoidHom
  have hφ_mono : Monotone φ := fun _ _ h ↦
    (mapValueGroupWithZero_strictMono (A := k) (B := L)).monotone h
  let D : Fin (m + 1) → Subgroup (ValueGroupWithZero k)ˣ := fun i ↦ (C i).comap φ
  have hDmono : Monotone D := fun _ _ h _ hg ↦ hCmono.monotone h hg
  have hDconv : ∀ i, IsConvexSubgroup (D i) := fun i a ha x hx1 hxa ↦
    hCconv i (φ a) ha (φ x) (map_one φ ▸ hφ_mono hx1) (hφ_mono hxa)
  let B_ne : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ D i.castSucc ≠ D i.succ
  let B_eq : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ D i.castSucc = D i.succ
  have hBne_le : B_ne.card ≤ N := by
    have hinj : Set.InjOn (fun i : Fin m ↦ D i.succ) (B_ne : Set (Fin m)) := fun i hi j hj heq ↦ by
      have hlt : ∀ {a b : Fin m}, a ∈ B_ne → b ∈ B_ne → a < b → D a.succ ≠ D b.succ :=
        fun _ hb hab ↦ (lt_of_le_of_lt (hDmono (by simp [Fin.le_def]; omega))
          (lt_of_le_of_ne (hDmono (Fin.castSucc_lt_succ (i := _)).le)
            (Finset.mem_filter.mp hb).2)).ne
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hlt hi hj h heq).elim
      · rfl
      · exact (hlt hj hi h heq.symm).elim
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun H hH ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH; exact hfin_k.mem_toFinset.mpr (hDconv i.succ)
  have hBsum : B_eq.card + B_ne.card = m := by
    simpa [B_eq, B_ne] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ D i.castSucc = D i.succ)
  let r : ℕ := B_eq.card
  obtain ⟨e, he_mono, he_mem⟩ := finset_strictMono_enum r B_eq rfl fun x _ y _ ↦ le_total x y
  choose g hg_mem hg_nmem using fun j : Fin r ↦
    IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt (hCmono (Fin.castSucc_lt_succ (i := e j))))
  choose y hy using fun j ↦ valuation_surjective (K := L) (g j : ValueGroupWithZero L)
  have hy_indep : AlgebraicIndependent k y := algebraicIndependent_iff.mpr fun P hP ↦ by
    by_contra hP0
    let term : (Fin r →₀ ℕ) → L := fun d ↦ algebraMap k L (P.coeff d) * ∏ j : Fin r, y j ^ d j
    have hdist : ∀ d₁ ∈ P.support, ∀ d₂ ∈ P.support, d₁ ≠ d₂ →
        valuation L (term d₁) ≠ valuation L (term d₂) := fun d₁ hd₁ d₂ hd₂ hdne hval ↦ by
      have hc₁ := MvPolynomial.mem_support_iff.mp hd₁; have hc₂ := MvPolynomial.mem_support_iff.mp hd₂
      let q : k := P.coeff d₂ * (P.coeff d₁)⁻¹
      have hq0 : q ≠ 0 := mul_ne_zero hc₂ (inv_ne_zero hc₁)
      let u_qk := Units.mk0 (valuation k q) ((valuation k).ne_zero_iff.mpr hq0)
      let u_q := φ u_qk
      let u₁ := Units.mk0 (valuation L (algebraMap k L (P.coeff d₁)))
        ((valuation L).ne_zero_iff.mpr (by simpa using hc₁))
      let u₂ := Units.mk0 (valuation L (algebraMap k L (P.coeff d₂)))
        ((valuation L).ne_zero_iff.mpr (by simpa using hc₂))
      let f : Fin r → (ValueGroupWithZero L)ˣ := fun j ↦ g j ^ ((d₁ j : ℤ) - (d₂ j : ℤ))
      have hprod : ∏ j : Fin r, f j = u_q := by
        have h1 : u₁ * ∏ j, g j ^ d₁ j = u₂ * ∏ j, g j ^ d₂ j := by
          apply Units.ext; simpa [u₁, u₂, term, hy] using hval
        have h2 : u_q = u₂ * u₁⁻¹ := by
          apply Units.ext; change mapValueGroupWithZero k L (valuation k q) = _
          rw [mapValueGroupWithZero_valuation]; simp [u₁, u₂, q]
        have h3 : (∏ j, g j ^ d₁ j) * (∏ j, g j ^ d₂ j)⁻¹ = u₂ * u₁⁻¹ := by
          apply mul_left_cancel (a := u₁)
          rw [← mul_assoc, h1, mul_inv_cancel_right, mul_comm u₂, mul_inv_cancel_left]
        rw [h2, ← h3, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [f]; rw [zpow_sub, zpow_natCast, zpow_natCast]
      let Sdiff := Finset.univ.filter fun j : Fin r ↦ d₁ j ≠ d₂ j
      have hSdiff : Sdiff.Nonempty := by
        obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hdne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ := Sdiff.max' hSdiff
      have hj₀ : d₁ j₀ ≠ d₂ j₀ := (Finset.mem_filter.mp (Finset.max'_mem Sdiff hSdiff)).2
      have hmax : ∀ j : Fin r, j₀ < j → d₁ j = d₂ j := fun j hj ↦ by
        by_contra hne
        exact (not_le_of_gt hj)
          (Finset.le_max' Sdiff j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hsplit : ∏ j : Fin r, f j = f j₀ * ∏ j ∈ Finset.univ.filter (· < j₀), f j := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]; congr 1; symm
        refine Finset.prod_subset (fun j hj ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩) fun j hj hnot ↦ ?_
        simp [f, hmax j (lt_of_le_of_ne (not_lt.mp (by simpa using hnot))
          (Ne.symm (Finset.mem_erase.mp hj).1))]
      let P_lt := ∏ j ∈ Finset.univ.filter (· < j₀), f j
      have hPlt : P_lt ∈ C (e j₀).castSucc := Subgroup.prod_mem _ fun j hj ↦
        (C _).zpow_mem (hCmono.monotone
          (by have := he_mono (Finset.mem_filter.mp hj).2; simp [Fin.le_def]; omega) (hg_mem j)) _
      have huq_cast : u_q ∈ C (e j₀).castSucc := by
        have hsucc : u_qk ∈ D (e j₀).succ := by
          change u_q ∈ C (e j₀).succ; rw [← hprod, hsplit]
          exact (C _).mul_mem ((C _).zpow_mem (hg_mem j₀) _)
            (hCmono.monotone (Fin.castSucc_lt_succ (i := e j₀)).le hPlt)
        rwa [← (Finset.mem_filter.mp (he_mem j₀)).2] at hsucc
      have hfj : g j₀ ^ ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) ∈ C (e j₀).castSucc := by
        rw [show g j₀ ^ ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) = u_q * P_lt⁻¹ from by
          change f j₀ = _; rw [← hprod, hsplit, mul_inv_cancel_right]]
        exact (C _).mul_mem huq_cast ((C _).inv_mem hPlt)
      exact hg_nmem j₀ (mem_of_zpow_mem_of_isConvex (hCconv _)
        (sub_ne_zero.mpr (show (d₁ j₀ : ℤ) ≠ (d₂ j₀ : ℤ) by exact_mod_cast hj₀)) hfj)
    obtain ⟨d₀, hd₀, hd₀_max⟩ := Finset.exists_max_image P.support (fun d ↦ valuation L (term d))
      (MvPolynomial.support_nonempty.mpr hP0)
    have hval_eq : valuation L (MvPolynomial.aeval y P) = valuation L (term d₀) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine Valuation.map_sum_eq_of_lt _ hd₀ fun d hd ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hd
      exact lt_of_le_of_ne (hd₀_max d hd.1) (hdist d hd.1 d₀ hd₀ hd.2)
    have hterm0 : valuation L (term d₀) ≠ 0 := by
      rw [map_mul, map_prod]
      exact mul_ne_zero
        ((valuation L).ne_zero_iff.mpr (by simpa using MvPolynomial.mem_support_iff.mp hd₀))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by rw [map_pow, hy]; exact pow_ne_zero _ (g j).ne_zero)
    exact hterm0 (by rw [← hval_eq, hP, map_zero])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (S : Set L)) L := ⟨halg⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set L)) L :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (S : Set L))
      (IntermediateField.adjoin k (S : Set L)) L
  obtain ⟨t, hyt, ht⟩ := exists_isTranscendenceBasis_superset hy_indep.to_subtype_range
  have hr : r ≤ S.card := Nat.cast_le.mp (show (r : Cardinal.{u}) ≤ (S.card : Cardinal.{u}) from
    calc (r : Cardinal.{u}) = Cardinal.lift.{u} (Cardinal.mk (Fin r)) := by simp
      _ = Cardinal.mk (Set.range y) := by
        simpa [Cardinal.lift_id] using (Cardinal.mk_range_eq_of_injective hy_indep.injective).symm
      _ ≤ Cardinal.mk t := Cardinal.mk_le_mk_of_subset hyt
      _ = Algebra.trdeg k L := ht.cardinalMk_eq_trdeg
      _ ≤ Cardinal.mk (S : Set L) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set L)
      _ = (S.card : Cardinal.{u}) := by simp)
  omega

private lemma subfield_span_of_basis
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    {K₀ : Subfield K} {F₀ : Subfield F} (hKF : K₀.map (algebraMap K F) ≤ F₀)
    {ι : Type*} {t : ι → F} (htF : Set.range t ⊆ F₀)
    {d : ℕ} (M : Subfield F)
    (b₀ : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
          let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
          Module.Basis (Fin d) (IntermediateField.adjoin K₀ (Set.range t₀)) F₀)
    (hK₀T₀M : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
             let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
             ∀ z ∈ IntermediateField.adjoin K₀ (Set.range t₀), (z : F) ∈ M) :
    ∃ A : Subfield F, M ≤ A ∧ F₀ ≤ A ∧
      ∀ x ∈ A, ∃ c : Fin d → M, ∑ i, (c i : F) * (b₀ i).1 = x := by
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let ψ : (Fin d → M) →ₗ[M] F :=
    { toFun := fun c ↦ ∑ i, (c i : F) * (b₀ i).1
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        change ∑ i, ((r • c) i : F) * (b₀ i).1 = (r : F) * ∑ i, (c i : F) * (b₀ i).1
        simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum] }
  have hF₀_span : ∀ x : F₀, x.1 ∈ Set.range ψ := fun x ↦
    ⟨fun i ↦ ⟨(b₀.repr x i : F₀).1, hK₀T₀M _ (b₀.repr x i).2⟩, congrArg Subtype.val (b₀.sum_repr x)⟩
  let A_alg : Subalgebra M F :=
    { carrier := Set.range ψ, one_mem' := hF₀_span 1, zero_mem' := ⟨0, map_zero ψ⟩
      add_mem' := by rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩; exact ⟨cx + cy, (map_add ψ cx cy).symm⟩
      mul_mem' := by
        rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun k ↦ ∑ i, ∑ j, cx i * cy j *
          ⟨(b₀.repr (b₀ i * b₀ j) k : F₀).1, hK₀T₀M _ (b₀.repr (b₀ i * b₀ j) k).2⟩, ?_⟩
        calc ∑ k, ((∑ i, ∑ j, cx i * cy j *
              (⟨(b₀.repr (b₀ i * b₀ j) k : F₀).1, _⟩ : M) : M) : F) * (b₀ k).1
            _ = ∑ k, ∑ i, ∑ j, (cx i : F) * (cy j : F) *
                  (b₀.repr (b₀ i * b₀ j) k : F₀).1 * (b₀ k).1 :=
                Finset.sum_congr rfl fun _ _ ↦ by push_cast; simp only [Finset.sum_mul]
            _ = ∑ i, ∑ j, (cx i : F) * (cy j : F) *
                  ∑ k, (b₀.repr (b₀ i * b₀ j) k : F₀).1 * (b₀ k).1 := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                simp only [Finset.mul_sum, mul_assoc]
            _ = (∑ i, (cx i : F) * (b₀ i).1) * (∑ j, (cy j : F) * (b₀ j).1) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [show ∑ k, (b₀.repr (b₀ i * b₀ j) k : F₀).1 * (b₀ k).1 = (b₀ i).1 * (b₀ j).1
                  from congrArg Subtype.val (b₀.sum_repr (b₀ i * b₀ j))]; ring
      algebraMap_mem' := fun a ↦ by
        obtain ⟨c, hc⟩ := hF₀_span 1; exact ⟨a • c, by rw [map_smul, hc, Algebra.smul_def, mul_one]; rfl⟩ }
  have : FiniteDimensional M A_alg := Module.Finite.of_surjective
    (ψ.codRestrict A_alg.toSubmodule fun c ↦ ⟨c, rfl⟩) fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩
  let A : Subfield F :=
    { carrier := A_alg.carrier, zero_mem' := zero_mem A_alg, one_mem' := one_mem A_alg
      add_mem' := fun hx hy ↦ A_alg.add_mem hx hy, neg_mem' := fun hx ↦ A_alg.neg_mem hx
      mul_mem' := fun hx hy ↦ A_alg.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by
        rcases eq_or_ne x 0 with rfl | hx0; · rw [inv_zero]; exact zero_mem A_alg
        have hinj : Function.Injective (LinearMap.mulLeft M (⟨x, hx⟩ : A_alg)) := fun _ _ h ↦
          Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
        obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
        exact (mul_left_cancel₀ hx0
          ((congrArg Subtype.val hy).trans (mul_inv_cancel₀ hx0).symm)) ▸ y.2 }
  exact ⟨A, fun x hx ↦ A_alg.algebraMap_mem ⟨x, hx⟩, fun x hx ↦ hF₀_span ⟨x, hx⟩, fun _ hx ↦ hx⟩

private lemma extend_functionField_of_le
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F)
    {K₀ K₀' : Subfield K} {F₀ : Subfield F}
    (hK₀K₀' : K₀ ≤ K₀') (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀)
    (htop : IntermediateField.adjoin K (F₀ : Set F) = ⊤)
    (hfd₀ : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
            let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
            FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀)
    (hrank : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
             let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
             Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
               Module.finrank (IntermediateField.adjoin K (Set.range t)) F)
    (hsep : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
            let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
            Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
              Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀) :
    let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
    have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
      rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
    have htF' : Set.range t ⊆ F₀' := htF.trans fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
    letI : Algebra K₀' F₀' := subfieldAlgebra K₀' F₀' hKF'
    let t₀' : ι → F₀' := fun i ↦ ⟨t i, htF' ⟨i, rfl⟩⟩
    IsTranscendenceBasis K₀' t₀' ∧ IntermediateField.adjoin K (F₀' : Set F) = ⊤ ∧
    FiniteDimensional (IntermediateField.adjoin K₀' (Set.range t₀')) F₀' ∧
    Module.finrank (IntermediateField.adjoin K₀' (Set.range t₀')) F₀' =
      Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
    (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
      Algebra.IsSeparable (IntermediateField.adjoin K₀' (Set.range t₀')) F₀') := by
  classical
  let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
  have hF₀F₀' : F₀ ≤ F₀' := fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
  have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
    rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  have htF' : Set.range t ⊆ F₀' := htF.trans hF₀F₀'
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let : Algebra K₀' F₀' := subfieldAlgebra K₀' F₀' hKF'
  let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
  let t₀' : ι → F₀' := fun i ↦ ⟨t i, htF' ⟨i, rfl⟩⟩
  let KT := IntermediateField.adjoin K (Set.range t)
  let K₀T₀ := IntermediateField.adjoin K₀ (Set.range t₀)
  let K₀'T₀' := IntermediateField.adjoin K₀' (Set.range t₀')
  have := hfd; have := hfd₀
  let d : ℕ := Module.finrank KT F
  let b₀ : Module.Basis (Fin d) K₀T₀ F₀ := (Module.finBasis K₀T₀ F₀).reindex (finCongr hrank)
  let b' : Fin d → F₀' := fun i ↦ ⟨(b₀ i).1, hF₀F₀' (b₀ i).2⟩
  have hK₀T₀_le : ∀ z ∈ K₀T₀, (⟨z.1, hF₀F₀' z.2⟩ : F₀') ∈ K₀'T₀' := by
    let M : IntermediateField K₀ F₀ :=
      { carrier := { z : F₀ | (⟨z.1, hF₀F₀' z.2⟩ : F₀') ∈ K₀'T₀' }
        mul_mem' := fun hx hy ↦ K₀'T₀'.mul_mem hx hy, add_mem' := fun hx hy ↦ K₀'T₀'.add_mem hx hy
        algebraMap_mem' := fun c ↦ IntermediateField.algebraMap_mem K₀'T₀' ⟨c.1, hK₀K₀' c.2⟩
        inv_mem' := fun _ hx ↦ K₀'T₀'.inv_mem hx }
    exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K₀' (Set.range t₀') ⟨i, rfl⟩ : K₀T₀ ≤ M) hz
  have hK₀'T₀'_le : ∀ z ∈ K₀'T₀', (z : F) ∈ KT := by
    let M : IntermediateField K₀' F₀' :=
      { carrier := { z : F₀' | (z : F) ∈ KT }
        mul_mem' := fun hx hy ↦ KT.mul_mem hx hy, add_mem' := fun hx hy ↦ KT.add_mem hx hy
        algebraMap_mem' := fun c ↦ KT.algebraMap_mem c.1, inv_mem' := fun _ hx ↦ KT.inv_mem hx }
    exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K (Set.range t) ⟨i, rfl⟩ : K₀'T₀' ≤ M) hz
  let M' : Subfield F :=
    { carrier := { x : F | ∃ hx : x ∈ F₀', (⟨x, hx⟩ : F₀') ∈ K₀'T₀' }
      zero_mem' := ⟨zero_mem F₀', zero_mem K₀'T₀'⟩, one_mem' := ⟨one_mem F₀', one_mem K₀'T₀'⟩
      add_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨add_mem hx hy, add_mem hx' hy'⟩
      neg_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨neg_mem hx, neg_mem hx'⟩
      mul_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨mul_mem hx hy, mul_mem hx' hy'⟩
      inv_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨inv_mem hx, inv_mem hx'⟩ }
  obtain ⟨A', hM'A', hF₀A', hA'span⟩ := subfield_span_of_basis hKF htF M' b₀
    fun z hz ↦ ⟨hF₀F₀' z.2, hK₀T₀_le z hz⟩
  have hF₀'A' : F₀' ≤ A' := Subfield.closure_le.mpr <| Set.union_subset
    (by rintro _ ⟨a, ha, rfl⟩; exact hM'A' ⟨hKF' ⟨a, ha, rfl⟩,
      IntermediateField.algebraMap_mem K₀'T₀' ⟨a, ha⟩⟩) hF₀A'
  let φ' : (Fin d → K₀'T₀') →ₗ[K₀'T₀'] F₀' :=
    { toFun := fun c ↦ ∑ i, c i • b' i
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ'_surj : Function.Surjective φ' := fun z ↦ by
    obtain ⟨c, hc⟩ := hA'span z.1 (hF₀'A' z.2)
    refine ⟨fun i ↦ ⟨⟨(c i : F), (c i).2.1⟩, (c i).2.2⟩, Subtype.ext ?_⟩
    change F₀'.subtype (∑ i, _ • b' i) = z.1; rw [map_sum]; exact hc
  obtain ⟨AKT, hKTAKT, hF₀AKT, hAKTspan⟩ := subfield_span_of_basis hKF htF KT.toSubfield b₀
    fun z hz ↦ hK₀'T₀'_le _ (hK₀T₀_le z hz)
  have hAKT_top : ∀ x : F, x ∈ AKT := fun x ↦ by
    let M : IntermediateField K F :=
      { carrier := AKT.carrier, mul_mem' := fun hx hy ↦ AKT.mul_mem hx hy
        add_mem' := fun hx hy ↦ AKT.add_mem hx hy
        algebraMap_mem' := fun a ↦ hKTAKT (KT.algebraMap_mem a), inv_mem' := fun _ hx ↦ AKT.inv_mem hx }
    exact (htop ▸ IntermediateField.adjoin_le_iff.mpr hF₀AKT : (⊤ : IntermediateField K F) ≤ M) trivial
  let ψKT : (Fin d → KT) →ₗ[KT] F :=
    { toFun := fun c ↦ ∑ i, (c i : F) * (b₀ i).1
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        change ∑ i, ((r • c) i : F) * (b₀ i).1 = (r : F) * ∑ i, (c i : F) * (b₀ i).1
        simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum] }
  have hψKT_inj : Function.Injective ψKT := by
    let eF := (Module.finBasis KT F).equivFun
    have hinj := LinearMap.injective_iff_surjective.mpr
      (eF.surjective.comp fun x ↦ hAKTspan x (hAKT_top x))
    exact fun c₁ c₂ h ↦ hinj (by simp [h])
  have hφ'_inj : Function.Injective φ' := fun c₁ c₂ h ↦ by
    have h' : ψKT (fun i ↦ ⟨(c₁ i : F₀').1, hK₀'T₀'_le _ (c₁ i).2⟩) =
        ψKT (fun i ↦ ⟨(c₂ i : F₀').1, hK₀'T₀'_le _ (c₂ i).2⟩) := by
      have hsub := congrArg F₀'.subtype h
      change F₀'.subtype (∑ i, c₁ i • b' i) = F₀'.subtype (∑ i, c₂ i • b' i) at hsub
      rw [map_sum, map_sum] at hsub; exact hsub
    funext i; exact Subtype.ext (Subtype.ext (congrArg Subtype.val (congrFun (hψKT_inj h') i)))
  let e' : (Fin d → K₀'T₀') ≃ₗ[K₀'T₀'] F₀' := LinearEquiv.ofBijective φ' ⟨hφ'_inj, hφ'_surj⟩
  have hfd₀' : FiniteDimensional K₀'T₀' F₀' := e'.finiteDimensional
  have htb₀' : IsTranscendenceBasis K₀' t₀' := by
    have hind := hT.1.of_ringHom_of_comp_eq K₀'.subtype F₀'.subtype Subtype.val_injective
      (RingHom.ext fun _ ↦ rfl)
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin K₀' (Set.range t₀')) K₀'T₀' F₀'
  have hsep' : Algebra.IsSeparable KT F → Algebra.IsSeparable K₀'T₀' F₀' := fun hsepKT ↦ by
    have hsep₀ := hsep hsepKT
    let emb : K₀T₀ →+* K₀'T₀' :=
      { toFun := fun z ↦ ⟨⟨z.1.1, hF₀F₀' z.1.2⟩, hK₀T₀_le z.1 z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hb'_sep : ∀ i : Fin d, IsSeparable K₀'T₀' (b' i) := fun i ↦
      isSeparable_of_separable_aeval ((Polynomial.separable_map emb).mpr
        (hsep₀.isSeparable K₀T₀ (b₀ i))) (Subtype.ext <| by
          change F₀'.subtype (Polynomial.aeval (b' i) ((minpoly K₀T₀ (b₀ i)).map emb)) = 0
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          have hcomp : (F₀'.subtype.comp (algebraMap K₀'T₀' F₀')).comp emb =
              F₀.subtype.comp (algebraMap K₀T₀ F₀) := RingHom.ext fun _ ↦ rfl
          rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero])
    refine (separableClosure.eq_top_iff K₀'T₀' F₀').mp (eq_top_iff.mpr fun z _ ↦ ?_)
    obtain ⟨c, rfl⟩ := hφ'_surj z
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ (c i))
        (mem_separableClosure_iff.mpr (hb'_sep i))
  exact ⟨htb₀', eq_top_iff.mpr (htop ▸ IntermediateField.adjoin_mono hF₀F₀'), hfd₀',
    by rw [← e'.finrank_eq, Module.finrank_fin_fun], hsep'⟩

private lemma cofinal_of_out_convexHull
    {K F : Type u} [Field K] [Field F] [Algebra K F] [ValuativeRel F]
    {K₀ K₀' : Subfield K} {F₀ : Subfield F} {c₁ : K}
    (hc₁0 : c₁ ≠ 0) (hc₁K₀' : c₁ ∈ K₀') (hKF : K₀.map (algebraMap K F) ≤ F₀)
    (hK₀'_alg : ∀ a ∈ K₀', IsAlgebraic (Subfield.closure ((K₀ : Set K) ∪ {c₁})) a)
    {H : Subgroup (ValueGroupWithZero F)ˣ} (hHconv : IsConvexSubgroup H)
    (hF₀H : ∀ (x : F₀) (hx : x ≠ 0), Units.mk0 (valuation F x.1)
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hx (Subtype.ext h0)) ∈ H)
    (hu₁1 : 1 < Units.mk0 (valuation F (algebraMap K F c₁))
      ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0)))
    (hu₁H : Units.mk0 (valuation F (algebraMap K F c₁))
      ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0)) ∉ H) :
    let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
    ∀ x : F₀', x ≠ 0 →
      ∃ a : K₀', a ≠ 0 ∧ valuation F (x : F) ≤ valuation F (algebraMap K F (a : K)) := by
  intro F₀'; let c₁F : F := algebraMap K F c₁
  have hc₁F0 : c₁F ≠ 0 := by simpa [c₁F] using hc₁0
  let u₁ := Units.mk0 (valuation F c₁F) ((valuation F).ne_zero_iff.mpr hc₁F0)
  have hH_lt : ∀ h ∈ H, h < u₁ := fun h hh ↦ by
    by_contra hle; push Not at hle; exact hu₁H (hHconv h hh u₁ hu₁1.le hle)
  have hpoly : ∀ p : F₀[X], p ≠ 0 → ∃ (v : (ValueGroupWithZero F)ˣ) (i : ℕ), v ∈ H ∧
      valuation F (Polynomial.aeval c₁F p) =
        (v : ValueGroupWithZero F) * (u₁ ^ i : ValueGroupWithZero F) := by
    intro p hp0; let term : ℕ → F := fun i ↦ (p.coeff i : F) * c₁F ^ i
    have hdist : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j →
        valuation F (term i) ≠ valuation F (term j) := fun i hi j hj hij hval ↦ by
      have haux : ∀ {r s : ℕ}, r ∈ p.support → s ∈ p.support → s < r →
          valuation F (term r) ≠ valuation F (term s) := fun {r s} hr hs hsr heq ↦ by
        have hcr := Polynomial.mem_support_iff.mp hr; have hcs := Polynomial.mem_support_iff.mp hs
        let vr := Units.mk0 (valuation F (p.coeff r : F))
          ((valuation F).ne_zero_iff.mpr fun h0 ↦ hcr (Subtype.ext h0))
        let vs := Units.mk0 (valuation F (p.coeff s : F))
          ((valuation F).ne_zero_iff.mpr fun h0 ↦ hcs (Subtype.ext h0))
        have hu_eq : vr * u₁ ^ r = vs * u₁ ^ s := by
          apply Units.ext; simpa [vr, vs, u₁, term] using heq
        have hpow : u₁ ^ (r - s) = vs * vr⁻¹ := by
          apply mul_right_cancel (b := u₁ ^ s); rw [← pow_add, Nat.sub_add_cancel hsr.le]
          apply mul_left_cancel (a := vr)
          rw [hu_eq, ← mul_assoc, mul_comm vs, mul_inv_cancel_left]
        exact hu₁H (mem_of_pow_mem_of_isConvex hHconv (Nat.sub_ne_zero_of_lt hsr)
          (hpow ▸ H.mul_mem (hF₀H _ hcs) (H.inv_mem (hF₀H _ hcr))))
      rcases lt_or_gt_of_ne hij with h | h
      · exact haux hj hi h hval.symm
      · exact haux hi hj h hval
    obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image p.support
      (fun i ↦ valuation F (term i)) (Polynomial.support_nonempty.mpr hp0)
    have hval_eq : valuation F (Polynomial.aeval c₁F p) = valuation F (term i₀) := by
      have hsum : Polynomial.aeval c₁F p = ∑ i ∈ p.support, term i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl
      rw [hsum]; exact Valuation.map_sum_eq_of_lt (valuation F) hi₀ fun j hj ↦ by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
        exact lt_of_le_of_ne (hi₀_max j hj.1) (hdist j hj.1 i₀ hi₀ hj.2)
    have hci₀ := Polynomial.mem_support_iff.mp hi₀
    let v₀ := Units.mk0 (valuation F (p.coeff i₀ : F))
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hci₀ (Subtype.ext h0))
    exact ⟨v₀, i₀, hF₀H _ hci₀, by rw [hval_eq]; simp [v₀, u₁, term]⟩
  have hpoly_ne : ∀ p : F₀[X], p ≠ 0 → Polynomial.aeval c₁F p ≠ 0 := fun p hp0 h0 ↦ by
    obtain ⟨v, i, -, hv⟩ := hpoly p hp0; rw [h0, map_zero] at hv
    exact (mul_ne_zero v.ne_zero (pow_ne_zero i u₁.ne_zero)) hv.symm
  let E : Subfield F := Subfield.closure ((F₀ : Set F) ∪ {c₁F})
  have hpow_ge1 : ∀ (u : (ValueGroupWithZero F)ˣ) (k : ℕ), 1 ≤ u → 1 ≤ u ^ k := fun u k hu ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ]; exact one_le_mul ih hu
  have hE_bound : ∀ y ∈ E, y ≠ 0 → ∃ m : ℕ, valuation F y ≤ valuation F (c₁F ^ m) := by
    let Q : Subfield F :=
      { carrier := { y : F | ∃ p q : F₀[X], q ≠ 0 ∧
          y = Polynomial.aeval c₁F p / Polynomial.aeval c₁F q }
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩, one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
            simp only [map_add, map_mul]
            rw [div_add_div _ _ (hpoly_ne q₁ hq₁) (hpoly_ne q₂ hq₂)]⟩
        neg_mem' := by rintro _ ⟨p, q, hq, rfl⟩; exact ⟨-p, q, hq, by simp [neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [div_mul_div_comm]⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩; by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hp]⟩
          · exact ⟨q, p, hp, by simp [inv_div]⟩ }
    have hEQ : E ≤ Q := Subfield.closure_le.mpr <| Set.union_subset
      (fun x hx ↦ ⟨Polynomial.C ⟨x, hx⟩, 1, one_ne_zero, by simp⟩)
      (by rintro _ rfl; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩)
    intro y hy hy0; obtain ⟨p, q, hq, rfl⟩ := hEQ hy
    obtain ⟨vp, ip, hvp, hval_p⟩ := hpoly p (fun h0 ↦ hy0 (by simp [h0]))
    obtain ⟨vq, iq, hvq, hval_q⟩ := hpoly q hq
    refine ⟨ip + 1, ?_⟩
    have h1 : (vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹ ≤ u₁ ^ (ip + 1) :=
      calc (vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹
          _ ≤ (vp * vq⁻¹) * u₁ ^ ip * 1 := (mul_le_mul_iff_left _).mpr
              (by simpa using inv_le_inv_of_le (hpow_ge1 u₁ iq hu₁1.le))
          _ = (vp * vq⁻¹) * u₁ ^ ip := mul_one _
          _ ≤ u₁ * u₁ ^ ip := (mul_le_mul_iff_right _).mpr
              (hH_lt _ (H.mul_mem hvp (H.inv_mem hvq))).le
          _ = u₁ ^ (ip + 1) := (pow_succ' u₁ ip).symm
    change valuation F (Polynomial.aeval c₁F p / Polynomial.aeval c₁F q) ≤
      valuation F (c₁F ^ (ip + 1))
    rw [map_div₀, hval_p, hval_q, map_pow]
    have hlhs : ((vp : ValueGroupWithZero F) * (u₁ ^ ip : ValueGroupWithZero F)) /
        ((vq : ValueGroupWithZero F) * (u₁ ^ iq : ValueGroupWithZero F)) =
        (((vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹ : (ValueGroupWithZero F)ˣ) :
          ValueGroupWithZero F) := by
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [hlhs]; exact h1
  let K₁' : Subfield K := Subfield.closure ((K₀ : Set K) ∪ {c₁})
  have hK₁'E : K₁'.map (algebraMap K F) ≤ E := by
    rintro _ ⟨a, ha, rfl⟩
    exact (Subfield.closure_le.mpr <| Set.union_subset
      (fun b hb ↦ Subfield.subset_closure (Or.inl (hKF ⟨b, hb, rfl⟩)))
      (by rintro _ rfl; exact Subfield.subset_closure (Or.inr rfl)) :
      K₁' ≤ E.comap (algebraMap K F)) ha
  have hF₀'_alg : F₀' ≤ relAlgClosure E := Subfield.closure_le.mpr <| Set.union_subset
    (by
      rintro _ ⟨a, ha, rfl⟩; obtain ⟨p, hp0, hpa⟩ := hK₀'_alg a ha
      let f : K₁' →+* E :=
        { toFun := fun z ↦ ⟨algebraMap K F z.1, hK₁'E ⟨z.1, z.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      refine ⟨p.map f, fun h ↦ hp0 ?_, ?_⟩
      · ext n; exact f.injective (by simpa using congrArg (fun q ↦ q.coeff n) h)
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap E F).comp f = (algebraMap K F).comp (algebraMap K₁' K) :=
          RingHom.ext fun _ ↦ rfl
        rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpa, map_zero])
    (fun x hx ↦ isAlgebraic_algebraMap (⟨x, Subfield.subset_closure (Or.inl hx)⟩ : E))
  intro x hx0; have hxF0 : (x : F) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
  obtain ⟨n, hn, y, hy0, hval_y⟩ := exists_pow_val_eq_of_isAlgebraic E hxF0 (hF₀'_alg x.2)
  obtain ⟨m, hm⟩ := hE_bound y.1 y.2 (fun h0 ↦ hy0 (Subtype.ext h0))
  refine ⟨⟨c₁ ^ m, K₀'.pow_mem hc₁K₀' m⟩, fun h0 ↦ pow_ne_zero m hc₁0 (congrArg Subtype.val h0), ?_⟩
  let ux := Units.mk0 (valuation F x.1) ((valuation F).ne_zero_iff.mpr hxF0)
  have huxn : ux ^ n ≤ (u₁ ^ m) ^ n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : ux ^ (t + 1) ≤ u₁ ^ m := by
      change (ux ^ (t + 1) : ValueGroupWithZero F) ≤ (u₁ ^ m : ValueGroupWithZero F)
      simpa [ux, u₁, map_pow] using hval_y.trans_le hm
    exact h1.trans (by rw [pow_succ']; exact le_mul_of_one_le_right'
      (hpow_ge1 (u₁ ^ m) t (hpow_ge1 u₁ m hu₁1.le)))
  have hle : ux ≤ u₁ ^ m := by
    by_contra hlt; push Not at hlt; obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hgt : ∀ s : ℕ, (u₁ ^ m) ^ (s + 1) < ux ^ (s + 1) := fun s ↦ by
      induction s with
      | zero => simpa using hlt
      | succ s ih =>
        rw [pow_succ, pow_succ]
        exact ((mul_lt_mul_iff_right _).mpr ih).trans ((mul_lt_mul_iff_left _).mpr hlt)
    exact not_le_of_gt (hgt t) huxn
  simpa [ux, u₁, c₁F, map_pow] using
    (show (ux : ValueGroupWithZero F) ≤ (u₁ ^ m : ValueGroupWithZero F) from hle)

/-- **Kuhlmann, §13.10, Corollary 13.49**: Corollary 13.41 holds for separably tame fields in
place of tame fields; moreover, separability of `F / K(T)` and cofinality of `vK` in `vF` are
preserved by `F₀ / K₀(T)` and `vK₀` in `vF₀`. -/
theorem corollary13_49
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    (hK : IsSeparablyTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F) :
    ∃ (K₀ : Subfield K) (F₀ : Subfield F)
      (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀),
      (letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
       letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
       IsHenselian K₀ ∧
       (∀ [IsHenselian K₀], IsSeparablyTameField K₀) ∧
       { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite ∧
       Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) ∧
       (∀ {a : K}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : K₀}, b ≠ 0 →
         valuation K (a ^ n) = valuation K (algebraMap K₀ K b) →
           ∃ x : K₀, x ≠ 0 ∧ valuation K (algebraMap K₀ K x) = valuation K a)) ∧
      (letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
       let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
       IsTranscendenceBasis K₀ t₀ ∧
       IntermediateField.adjoin K (F₀ : Set F) = ⊤ ∧
       FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ ∧
       Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
         Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
       (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
         Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀) ∧
       ((∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a)) →
         (∀ x : F₀, x ≠ 0 →
           ∃ a : K₀, a ≠ 0 ∧ valuation F (x : F) ≤ valuation F (algebraMap K F (a : K))))) := by
  classical
  rcases subsingleton_or_nontrivial (ValueGroupWithZero K)ˣ with hsub | hnt
  · let K₀ : Subfield K := ⊤; let F₀ : Subfield F := ⊤
    have hKF : K₀.map (algebraMap K F) ≤ F₀ := le_top
    have htF : Set.range t ⊆ F₀ := fun _ _ ↦ trivial
    let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
    let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
    have hrel : ∀ x : K, IsAlgebraic K₀ x → x ∈ Set.range (algebraMap K₀ K) :=
      fun x _ ↦ ⟨⟨x, trivial⟩, rfl⟩
    have hresSurj : Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) := fun y ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      have ha₀ : valuation K₀ (⟨a.1, trivial⟩ : K₀) ≤ 1 :=
        (mapValueGroupWithZero_strictMono (A := K₀) (B := K)).le_iff_le.mp <| by
          rw [mapValueGroupWithZero_valuation, map_one]; exact a.2
      exact ⟨IsLocalRing.residue 𝒪[K₀] ⟨⟨a.1, trivial⟩, ha₀⟩, by
        rw [IsLocalRing.ResidueField.algebraMap_residue]
        exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext rfl)⟩
    have hresAlg : Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K] := ⟨fun y ↦ by
      obtain ⟨x, rfl⟩ := hresSurj y; exact isAlgebraic_algebraMap x⟩
    have : Subsingleton (ValueGroupWithZero K₀)ˣ := ⟨fun u v ↦ Units.ext <|
      (mapValueGroupWithZero_strictMono (A := K₀) (B := K)).injective <| congrArg Units.val
        (Subsingleton.elim (Units.map (mapValueGroupWithZero K₀ K).toMonoidHom u)
          (Units.map (mapValueGroupWithZero K₀ K).toMonoidHom v))⟩
    let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
    let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
    let KT := IntermediateField.adjoin K (Set.range t)
    let K₀T₀ := IntermediateField.adjoin K₀ (Set.range t₀)
    have hK₀T₀_le : ∀ z ∈ K₀T₀, (z : F) ∈ KT := by
      let M : IntermediateField K₀ F₀ :=
        { carrier := { z : F₀ | (z : F) ∈ KT }, mul_mem' := fun hx hy ↦ KT.mul_mem hx hy
          add_mem' := fun hx hy ↦ KT.add_mem hx hy, algebraMap_mem' := fun c ↦ KT.algebraMap_mem c.1
          inv_mem' := fun _ hx ↦ KT.inv_mem hx }
      exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ IntermediateField.subset_adjoin K (Set.range t) ⟨i, rfl⟩ : K₀T₀ ≤ M) hz
    have hKT_le : ∀ x ∈ KT, (⟨x, trivial⟩ : F₀) ∈ K₀T₀ := by
      let M : IntermediateField K F :=
        { carrier := { x : F | (⟨x, trivial⟩ : F₀) ∈ K₀T₀ }
          mul_mem' := fun hx hy ↦ K₀T₀.mul_mem hx hy, add_mem' := fun hx hy ↦ K₀T₀.add_mem hx hy
          algebraMap_mem' := fun a ↦ IntermediateField.algebraMap_mem K₀T₀ ⟨a, trivial⟩
          inv_mem' := fun _ hx ↦ K₀T₀.inv_mem hx }
      exact fun _ hx ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ IntermediateField.subset_adjoin K₀ (Set.range t₀) ⟨i, rfl⟩ : KT ≤ M) hx
    let eKT : K₀T₀ ≃+* KT :=
      { toFun := fun z ↦ ⟨z.1.1, hK₀T₀_le z.1 z.2⟩, invFun := fun x ↦ ⟨⟨x.1, trivial⟩, hKT_le x.1 x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have := hfd; let d := Module.finrank KT F; let b := Module.finBasis KT F
    let φ : (Fin d → K₀T₀) →ₗ[K₀T₀] F₀ :=
      { toFun := fun c ↦ ∑ i, c i • (⟨b i, trivial⟩ : F₀)
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
      have h0 : ∑ i, eKT (c₁ i - c₂ i) • b i = 0 := by
        have hsub := congrArg F₀.subtype (sub_eq_zero.mpr h)
        rw [← map_sub, map_zero] at hsub
        change F₀.subtype (∑ i, (c₁ i - c₂ i) • (⟨b i, trivial⟩ : F₀)) = 0 at hsub
        rw [map_sum] at hsub; exact hsub
      funext i; exact sub_eq_zero.mp (eKT.injective (by
        rw [map_zero]; exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i))
    have hφ_surj : Function.Surjective φ := fun z ↦
      ⟨fun i ↦ eKT.symm (b.repr z.1 i), Subtype.ext <| by
        change F₀.subtype (∑ i, eKT.symm (b.repr z.1 i) • (⟨b i, trivial⟩ : F₀)) = z.1
        rw [map_sum]; exact b.sum_repr z.1⟩
    let e : (Fin d → K₀T₀) ≃ₗ[K₀T₀] F₀ := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hfd₀ : FiniteDimensional K₀T₀ F₀ := e.finiteDimensional
    have htb₀ : IsTranscendenceBasis K₀ t₀ := by
      have hind := hT.1.of_ringHom_of_comp_eq K₀.subtype F₀.subtype Subtype.val_injective
        (RingHom.ext fun _ ↦ rfl)
      rw [hind.isTranscendenceBasis_iff_isAlgebraic]
      exact Algebra.IsAlgebraic.trans (Algebra.adjoin K₀ (Set.range t₀)) K₀T₀ F₀
    refine ⟨K₀, F₀, hKF, htF,
      ⟨isHenselian_of_separableClosure_eq_bot (separableClosure_eq_bot_of_relativelyAlgClosed hrel),
        fun {_} ↦ isSeparablyTameField_of_relativelyAlgClosed hK hrel hresAlg,
        (Set.finite_singleton ⊤).subset fun H _ ↦
          eq_top_iff.mpr fun g _ ↦ Subsingleton.elim g 1 ▸ H.one_mem,
        hresSurj, fun {a} ha _ _ _ _ _ ↦ ⟨⟨a, trivial⟩, fun h0 ↦ ha (congrArg Subtype.val h0), rfl⟩⟩,
      htb₀, eq_top_iff.mpr fun _ _ ↦ subset_adjoin K (F₀ : Set F) trivial, hfd₀,
      by rw [← e.finrank_eq, Module.finrank_fin_fun],
      fun hsepKT ↦ ⟨fun z ↦ isSeparable_of_separable_aeval
        ((Polynomial.separable_map eKT.symm.toRingHom).mpr (hsepKT.isSeparable KT z.1))
        (Subtype.ext <| by
          change F₀.subtype (Polynomial.aeval z ((minpoly KT z.1).map eKT.symm.toRingHom)) = 0
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          have hcomp : (F₀.subtype.comp (algebraMap K₀T₀ F₀)).comp eKT.symm.toRingHom =
              algebraMap KT F := RingHom.ext fun _ ↦ rfl
          rw [hcomp]; exact minpoly.aeval KT z.1)⟩,
      fun hcof x hx ↦ let ⟨a, ha, hle⟩ := hcof x.1 (fun h0 ↦ hx (Subtype.ext h0))
        ⟨⟨a, trivial⟩, fun h0 ↦ ha (congrArg Subtype.val h0), hle⟩⟩
  · obtain ⟨u₀, hu₀⟩ := exists_ne (1 : (ValueGroupWithZero K)ˣ)
    obtain ⟨c₀, hc₀⟩ := valuation_surjective (K := K) (u₀ : ValueGroupWithZero K)
    have hc₀0 : c₀ ≠ 0 := fun h0 ↦ u₀.ne_zero (by rw [← hc₀, h0, map_zero])
    have hc₀1 : valuation K c₀ ≠ 1 := fun h1 ↦ hu₀ (Units.ext (hc₀.symm.trans h1))
    have hnt_of_mem : ∀ (K₀ : Subfield K), c₀ ∈ K₀ →
        letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
        Nontrivial (ValueGroupWithZero K₀)ˣ := fun K₀ hc₀K₀ ↦ by
      let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
      let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
      refine ⟨⟨Units.mk0 (valuation K₀ ⟨c₀, hc₀K₀⟩)
        ((valuation K₀).ne_zero_iff.mpr fun h0 ↦ hc₀0 (congrArg Subtype.val h0)), 1, fun h ↦ hc₀1 ?_⟩⟩
      rw [← mapValueGroupWithZero_valuation (A := K₀) (B := K), congrArg Units.val h, map_one]
    by_cases hcof : ∀ x : F, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ valuation F x ≤ valuation F (algebraMap K F a)
    · by_cases hbig : ∃ Hmax : Subgroup (ValueGroupWithZero F)ˣ,
          IsConvexSubgroup Hmax ∧ Hmax ≠ ⊤ ∧ ∀ H, IsConvexSubgroup H → H ≠ ⊤ → H ≤ Hmax
      · obtain ⟨Hmax, hHmax_conv, hHmax_ne, hHmax_max⟩ := hbig
        obtain ⟨γ', hγ'1, hγ'⟩ := exists_gt_one_not_mem hHmax_ne
        obtain ⟨x, hx⟩ := valuation_surjective (K := F) (γ' : ValueGroupWithZero F)
        obtain ⟨c₁, hc₁0, hc₁_le⟩ := hcof x (fun h0 ↦ γ'.ne_zero (by rw [← hx, h0, map_zero]))
        let u₁ := Units.mk0 (valuation F (algebraMap K F c₁))
          ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0))
        have hu₁_nmem : u₁ ∉ Hmax := fun hm ↦ hγ' (hHmax_conv u₁ hm γ' hγ'1.le (by
          change (γ' : ValueGroupWithZero F) ≤ u₁; rw [← hx]; exact hc₁_le))
        obtain ⟨K₀, F₀, hKF, htF, hS, hrel, ⟨hresAlg, hfin⟩, htb, htop, hfd₀, hrank, hsep⟩ :=
          exists_finiteRank_subfield_functionField hT hfd {c₀, c₁}
        let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
        let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
        have : Nontrivial (ValueGroupWithZero K₀)ˣ := hnt_of_mem K₀ (hS (by simp))
        obtain ⟨hHens, hST, hresSurj, hpure⟩ := lemma13_48 (k := K₀) (K := K) hK hrel hresAlg
        have hcof₀ : ∀ y : F₀, y ≠ 0 →
            ∃ a : K₀, a ≠ 0 ∧ valuation F (y : F) ≤ valuation F (algebraMap K F (a : K)) := by
          let G : Subgroup (ValueGroupWithZero F)ˣ :=
            { carrier := { g | ∃ a : K₀, a ≠ 0 ∧ valuation F (algebraMap K F a.1) = g.1 }
              one_mem' := ⟨1, one_ne_zero, by simp⟩
              mul_mem' := by
                rintro _ _ ⟨a, ha, ha_v⟩ ⟨b, hb, hb_v⟩
                exact ⟨a * b, mul_ne_zero ha hb, by simp [ha_v, hb_v]⟩
              inv_mem' := by rintro _ ⟨a, ha, ha_v⟩; exact ⟨a⁻¹, inv_ne_zero ha, by simp [ha_v]⟩ }
          have hHtop : convexHull G = ⊤ := by
            by_contra hne
            exact hu₁_nmem (hHmax_max (convexHull G) (isConvexSubgroup_convexHull G) hne
              (le_convexHull G ⟨⟨c₁, hS (by simp)⟩, fun h0 ↦ hc₁0 (congrArg Subtype.val h0), rfl⟩))
          intro y hy0
          let gy := Units.mk0 (valuation F y.1)
            ((valuation F).ne_zero_iff.mpr fun h0 ↦ hy0 (Subtype.ext h0))
          obtain ⟨_, ⟨a, ha0, ha_v⟩, -, -, hle⟩ : gy ∈ convexHull G := by rw [hHtop]; trivial
          exact ⟨a, ha0, by rw [ha_v]; exact hle⟩
        exact ⟨K₀, F₀, hKF, htF, ⟨hHens, hST, hfin, hresSurj, hpure⟩,
          htb, htop, hfd₀, hrank, hsep, fun _ ↦ hcof₀⟩
      · obtain ⟨K₀, F₀, hKF, htF, hS, -, ⟨hresAlg, hfinK₀⟩, -, htop, hfd₀, hrank, hsep⟩ :=
          exists_finiteRank_subfield_functionField hT hfd {c₀}
        have hc₀K₀ : c₀ ∈ K₀ := hS (by simp)
        let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
        let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
        let : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
        let : ValuativeExtension F₀ F := ValuativeExtension.of_comap F₀ F
        let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
        have : ValuativeExtension K₀ F₀ := ⟨fun _ _ ↦ by
          rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
          exact ValuativeExtension.vle_iff_vle⟩
        let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
        have hfinF₀ : { H : Subgroup (ValueGroupWithZero F₀)ˣ | IsConvexSubgroup H }.Finite := by
          have := Fintype.ofFinite ι; have := hfd₀
          let S_t : Finset F₀ := Finset.univ.image t₀
          have hSt : (S_t : Set F₀) = Set.range t₀ := by ext x; simp [S_t]
          exact isFinite_convexSubgroups_of_finite_trdeg hfinK₀ S_t fun x ↦ by
            rw [hSt]; exact Algebra.IsAlgebraic.isAlgebraic x
        let ψ : (ValueGroupWithZero F₀)ˣ →* (ValueGroupWithZero F)ˣ :=
          Units.map (mapValueGroupWithZero F₀ F).toMonoidHom
        have hψ_mono : StrictMono ψ := fun _ _ h ↦ mapValueGroupWithZero_strictMono h
        let H : Subgroup (ValueGroupWithZero F)ˣ := convexHull ψ.range
        have hHne : H ≠ ⊤ := fun hHtop ↦ hbig <| by
          have : Nontrivial (ValueGroupWithZero F₀)ˣ := by
            let c₀F₀ : F₀ := ⟨algebraMap K F c₀, hKF ⟨c₀, hc₀K₀, rfl⟩⟩
            have hc₀F₀0 : c₀F₀ ≠ 0 := fun h0 ↦ hc₀0 <| (algebraMap K F).injective <| by
              simpa [c₀F₀] using congrArg Subtype.val h0
            refine ⟨⟨Units.mk0 (valuation F₀ c₀F₀) ((valuation F₀).ne_zero_iff.mpr hc₀F₀0), 1,
              fun h ↦ hc₀1 <| (mapValueGroupWithZero_strictMono (A := K) (B := F)).injective ?_⟩⟩
            rw [mapValueGroupWithZero_valuation, map_one,
              show valuation F (algebraMap K F c₀) = valuation F (algebraMap F₀ F c₀F₀) from rfl,
              ← mapValueGroupWithZero_valuation (A := F₀) (B := F), congrArg Units.val h, map_one]
          let P := hfinF₀.toFinset.filter (· ≠ ⊤)
          have hbot_mem : (⊥ : Subgroup (ValueGroupWithZero F₀)ˣ) ∈ P := by
            refine Finset.mem_filter.mpr ⟨hfinF₀.mem_toFinset.mpr fun a ha x hx1 hxa ↦
              le_antisymm (hxa.trans (le_of_eq ha)) hx1, fun htop ↦ ?_⟩
            obtain ⟨u, hu⟩ := exists_ne (1 : (ValueGroupWithZero F₀)ˣ)
            exact hu (show u ∈ (⊥ : Subgroup _) from htop.symm ▸ trivial)
          obtain ⟨Cmax, hCmaxP, hCmax_max⟩ := finset_exists_max_of_total P ⟨⊥, hbot_mem⟩
            fun C₁ h₁ C₂ h₂ ↦ isConvexSubgroup_total
              (hfinF₀.mem_toFinset.mp (Finset.mem_filter.mp h₁).1)
              (hfinF₀.mem_toFinset.mp (Finset.mem_filter.mp h₂).1)
          obtain ⟨γ₀, hγ₀1, hγ₀⟩ := exists_gt_one_not_mem (Finset.mem_filter.mp hCmaxP).2
          have hu₀_nmem : ∀ C : Subgroup (ValueGroupWithZero F)ˣ,
              IsConvexSubgroup C → C ≠ ⊤ → ψ γ₀ ∉ C := fun C hC hCne hmem ↦ by
            have hcomap_conv : IsConvexSubgroup (C.comap ψ) := fun a ha x hx1 hxa ↦
              hC (ψ a) ha (ψ x) (map_one ψ ▸ hψ_mono.monotone hx1) (hψ_mono.monotone hxa)
            have hcomap_top : C.comap ψ = ⊤ := by
              by_contra hne
              exact hγ₀ (hCmax_max (C.comap ψ)
                (Finset.mem_filter.mpr ⟨hfinF₀.mem_toFinset.mpr hcomap_conv, hne⟩) hmem)
            have hrange : ψ.range ≤ C := by
              rintro _ ⟨g, rfl⟩; exact show g ∈ C.comap ψ from hcomap_top.symm ▸ trivial
            exact hCne (eq_top_iff.mpr (hHtop ▸ convexHull_le_of_isConvex hC hrange))
          let Hmax : Subgroup (ValueGroupWithZero F)ˣ :=
            { carrier := { g | ∃ C : Subgroup (ValueGroupWithZero F)ˣ,
                IsConvexSubgroup C ∧ C ≠ ⊤ ∧ g ∈ C }
              one_mem' := ⟨⊥, fun a ha x hx1 hxa ↦ le_antisymm (hxa.trans (le_of_eq ha)) hx1,
                fun htop ↦ (hψ_mono hγ₀1).ne' (show ψ γ₀ ∈ (⊥ : Subgroup _) from
                  htop.symm ▸ trivial), Subgroup.one_mem _⟩
              mul_mem' := by
                rintro x y ⟨C₁, hC₁, hC₁ne, hx⟩ ⟨C₂, hC₂, hC₂ne, hy⟩
                rcases isConvexSubgroup_total hC₁ hC₂ with hle | hle
                · exact ⟨C₂, hC₂, hC₂ne, C₂.mul_mem (hle hx) hy⟩
                · exact ⟨C₁, hC₁, hC₁ne, C₁.mul_mem hx (hle hy)⟩
              inv_mem' := by rintro x ⟨C, hC, hCne, hx⟩; exact ⟨C, hC, hCne, C.inv_mem hx⟩ }
          refine ⟨Hmax, ?_, fun htop ↦ ?_, fun C hC hCne g hg ↦ ⟨C, hC, hCne, hg⟩⟩
          · rintro a ⟨C, hC, hCne, ha⟩ x hx1 hxa; exact ⟨C, hC, hCne, hC a ha x hx1 hxa⟩
          · obtain ⟨C, hC, hCne, hmem⟩ : ψ γ₀ ∈ Hmax := htop.symm ▸ trivial
            exact hu₀_nmem C hC hCne hmem
        obtain ⟨γ', hγ'1, hγ'⟩ := exists_gt_one_not_mem hHne
        obtain ⟨x, hx⟩ := valuation_surjective (K := F) (γ' : ValueGroupWithZero F)
        obtain ⟨c₁, hc₁0, hc₁_le⟩ := hcof x (fun h0 ↦ γ'.ne_zero (by rw [← hx, h0, map_zero]))
        let u₁ := Units.mk0 (valuation F (algebraMap K F c₁))
          ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0))
        have hγ'u₁ : γ' ≤ u₁ := by change (γ' : ValueGroupWithZero F) ≤ u₁; rw [← hx]; exact hc₁_le
        have hu₁1 : 1 < u₁ := lt_of_lt_of_le hγ'1 hγ'u₁
        have hu₁H : u₁ ∉ H := fun hm ↦ hγ' (isConvexSubgroup_convexHull _ u₁ hm γ' hγ'1.le hγ'u₁)
        let K₁' : Subfield K := Subfield.closure ((K₀ : Set K) ∪ {c₁})
        let K₀' : Subfield K := relAlgClosure K₁'
        have hK₁'K₀' : K₁' ≤ K₀' := fun a ha ↦ isAlgebraic_algebraMap (⟨a, ha⟩ : K₁')
        have hK₀K₀' : K₀ ≤ K₀' := fun a ha ↦ hK₁'K₀' (Subfield.subset_closure (Or.inl ha))
        have hc₁K₀' : c₁ ∈ K₀' := hK₁'K₀' (Subfield.subset_closure (Or.inr rfl))
        let : Algebra K₁' K₀' := RingHom.toAlgebra
          { toFun := fun a ↦ ⟨a.1, hK₁'K₀' a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have : IsScalarTower K₁' K₀' K := .of_algebraMap_eq fun _ ↦ rfl
        have : Algebra.IsIntegral K₁' K₀' := ⟨fun a ↦
          (isIntegral_algHom_iff (IsScalarTower.toAlgHom K₁' K₀' K)
            (algebraMap K₀' K).injective).mp a.2.isIntegral⟩
        have hrel' : ∀ a : K, IsAlgebraic K₀' a → a ∈ Set.range (algebraMap K₀' K) := fun a ha ↦
          ⟨⟨a, (isIntegral_trans (R := K₁') (A := K₀') a ha.isIntegral).isAlgebraic⟩, rfl⟩
        let : ValuativeRel K₀' := ValuativeRel.comap (algebraMap K₀' K)
        let : ValuativeExtension K₀' K := ValuativeExtension.of_comap K₀' K
        let : Algebra K₀ K₀' := RingHom.toAlgebra
          { toFun := fun a ↦ ⟨a.1, hK₀K₀' a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have : IsScalarTower K₀ K₀' K := .of_algebraMap_eq fun _ ↦ rfl
        have : ValuativeExtension K₀ K₀' :=
          ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
        have : IsScalarTower 𝓀[K₀] 𝓀[K₀'] 𝓀[K] := IsScalarTower.of_algebraMap_eq fun y ↦ by
          obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
          simp only [IsLocalRing.ResidueField.algebraMap_residue]
          exact congrArg (IsLocalRing.residue 𝒪[K]) (Subtype.ext rfl)
        have : Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K] := hresAlg
        have hresAlg' : Algebra.IsAlgebraic 𝓀[K₀'] 𝓀[K] :=
          Algebra.IsAlgebraic.tower_top (K := 𝓀[K₀]) 𝓀[K₀']
        have hfinK₀' : { C : Subgroup (ValueGroupWithZero K₀')ˣ | IsConvexSubgroup C }.Finite := by
          let S₁ : Finset K₀' := {⟨c₁, hc₁K₀'⟩}
          let E₁ : IntermediateField K₀ K₀' := IntermediateField.adjoin K₀ (S₁ : Set K₀')
          have hK₁'E₁ : ∀ z ∈ K₁', (⟨z, hK₁'K₀' hz⟩ : K₀') ∈ E₁ := by
            let M : Subfield K :=
              { carrier := { z : K | ∃ hz : z ∈ K₀', (⟨z, hz⟩ : K₀') ∈ E₁ }
                zero_mem' := ⟨zero_mem K₀', zero_mem E₁⟩, one_mem' := ⟨one_mem K₀', one_mem E₁⟩
                add_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨add_mem hx hy, add_mem hx' hy'⟩
                neg_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨neg_mem hx, neg_mem hx'⟩
                mul_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨mul_mem hx hy, mul_mem hx' hy'⟩
                inv_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨inv_mem hx, inv_mem hx'⟩ }
            exact fun _ hz ↦ (Subfield.closure_le.mpr <| Set.union_subset
              (fun z hz ↦ ⟨hK₀K₀' hz, IntermediateField.algebraMap_mem E₁ ⟨z, hz⟩⟩)
              (by rintro _ rfl; exact ⟨hc₁K₀', IntermediateField.subset_adjoin K₀ (S₁ : Set K₀')
                (by simp [S₁])⟩) : K₁' ≤ M) hz |>.2
          refine isFinite_convexSubgroups_of_finite_trdeg hfinK₀ S₁ fun a ↦ ?_
          obtain ⟨p, hp0, hpa⟩ := a.2
          let f : K₁' →+* E₁ :=
            { toFun := fun z ↦ ⟨⟨z.1, hK₁'K₀' z.2⟩, hK₁'E₁ z.1 z.2⟩
              map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          refine ⟨p.map f, fun h ↦ hp0 ?_, Subtype.ext ?_⟩
          · ext n; exact f.injective (by simpa using congrArg (fun q ↦ q.coeff n) h)
          · change K₀'.subtype (Polynomial.aeval a (p.map f)) = 0
            rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
            have hcomp : (K₀'.subtype.comp (algebraMap E₁ K₀')).comp f = algebraMap K₁' K :=
              RingHom.ext fun _ ↦ rfl
            rw [hcomp]; exact hpa
        have : Nontrivial (ValueGroupWithZero K₀')ˣ := hnt_of_mem K₀' (hK₀K₀' hc₀K₀)
        obtain ⟨hHens', hST', hresSurj', hpure'⟩ := lemma13_48 (k := K₀') (K := K) hK hrel' hresAlg'
        obtain ⟨htb', htop', hfd₀', hrank', hsep'⟩ :=
          extend_functionField_of_le hT hfd hK₀K₀' hKF htF htop hfd₀ hrank hsep
        have hF₀H : ∀ (y : F₀) (hy : y ≠ 0), Units.mk0 (valuation F y.1)
            ((valuation F).ne_zero_iff.mpr fun h0 ↦ hy (Subtype.ext h0)) ∈ H := fun y hy ↦
          le_convexHull ψ.range ⟨Units.mk0 (valuation F₀ y) ((valuation F₀).ne_zero_iff.mpr hy),
            Units.ext <| mapValueGroupWithZero_valuation y⟩
        have hcof' := cofinal_of_out_convexHull hc₁0 hc₁K₀' hKF (fun _ ha ↦ ha)
          (isConvexSubgroup_convexHull _) hF₀H hu₁1 hu₁H
        let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
        have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
          rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
        have htF' : Set.range t ⊆ F₀' := htF.trans fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
        exact ⟨K₀', F₀', hKF', htF', ⟨hHens', hST', hfinK₀', hresSurj', hpure'⟩,
          htb', htop', hfd₀', hrank', hsep', fun _ ↦ hcof'⟩
    · obtain ⟨K₀, F₀, hKF, htF, hS, hrel, ⟨hresAlg, hfin⟩, htb, htop, hfd₀, hrank, hsep⟩ :=
        exists_finiteRank_subfield_functionField hT hfd {c₀}
      let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
      let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
      have : Nontrivial (ValueGroupWithZero K₀)ˣ := hnt_of_mem K₀ (hS (by simp))
      obtain ⟨hHens, hST, hresSurj, hpure⟩ := lemma13_48 (k := K₀) (K := K) hK hrel hresAlg
      exact ⟨K₀, F₀, hKF, htF, ⟨hHens, hST, hfin, hresSurj, hpure⟩,
        htb, htop, hfd₀, hrank, hsep, fun h ↦ (hcof h).elim⟩

end ValuativeRel

end
