/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary13_41Helpers
public import Mathlib.FieldTheory.Separable

/-!
# Convex-subgroup and finite-rank helpers for Corollary 13.49

Convex hull, total order, and finite-rank transfer lemmas for convex subgroups of value groups,
together with relative algebraic closure and separability helpers used in
`ValuationTheory.Tame.Corollary13_49Extend` and `ValuationTheory.Tame.Corollary13_49`.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-- Inversion reverses order in an ordered commutative group. (Kuhlmann, Corollary 13.49) -/
lemma inv_le_inv_of_le {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {a b : G} (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rw [← mul_le_mul_iff_left b, mul_inv_cancel, ← mul_le_mul_iff_right a,
    one_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact h

/-- Convex subgroups of a value group are totally ordered by inclusion.
(Kuhlmann, Corollary 13.49) -/
lemma isConvexSubgroup_total {K : Type u} [Field K] [ValuativeRel K]
    {H₁ H₂ : Subgroup (ValueGroupWithZero K)ˣ}
    (h₁ : IsConvexSubgroup H₁) (h₂ : IsConvexSubgroup H₂) : H₁ ≤ H₂ ∨ H₂ ≤ H₁ := by
  by_cases hle : H₁ ≤ H₂; · exact Or.inl hle
  right; obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  have haux : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → ∀ x ∈ H₂, 1 ≤ x → x ∈ H₁ :=
    fun a ha1 ha2 ha x hx2 hx ↦
      (le_total x a).elim (h₁ a ha1 x hx) fun hax ↦ (ha2 (h₂ x hx2 a ha hax)).elim
  have hmem : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → H₂ ≤ H₁ := fun a ha1 ha2 ha x hx2 ↦
    (le_total 1 x).elim (haux a ha1 ha2 ha x hx2) fun hx ↦
      H₁.inv_mem_iff.mp (haux a ha1 ha2 ha x⁻¹ (H₂.inv_mem hx2) (Left.one_le_inv_iff.mpr hx))
  exact (le_total 1 g).elim (hmem g hg1 hg2) fun hg ↦
    hmem g⁻¹ (H₁.inv_mem hg1) (fun h ↦ hg2 (H₂.inv_mem_iff.mp h)) (Left.one_le_inv_iff.mpr hg)

/-- If `H` is a convex subgroup and `g ^ n ∈ H` for a nonzero integer `n`, then `g ∈ H`.
(Kuhlmann, Corollary 13.49) -/
lemma mem_of_zpow_mem_of_isConvex {K : Type u} [Field K] [ValuativeRel K]
    {H : Subgroup (ValueGroupWithZero K)ˣ} (hH : IsConvexSubgroup H)
    {g : (ValueGroupWithZero K)ˣ} {n : ℤ} (hn : n ≠ 0) (hg : g ^ n ∈ H) : g ∈ H := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact mem_of_pow_mem_of_isConvex hH (by exact_mod_cast hn) (by simpa [zpow_natCast] using hg)
  · exact mem_of_pow_mem_of_isConvex hH (fun (h : m = 0) ↦ hn (by simp [h]))
      (H.inv_mem_iff.mp (by simpa [zpow_neg, zpow_natCast] using hg))

/-- The convex hull of a subgroup `G` of the value group `(ValueGroupWithZero F)ˣ`.
(Kuhlmann, Corollary 13.49) -/
def convexHull {F : Type u} [Field F] [ValuativeRel F]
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

/-- The convex hull of a subgroup is convex. (Kuhlmann, Corollary 13.49) -/
lemma isConvexSubgroup_convexHull {F : Type u} [Field F] [ValuativeRel F]
    (G : Subgroup (ValueGroupWithZero F)ˣ) : IsConvexSubgroup (convexHull G) := by
  rintro a ⟨b, hbG, hb1, -, hab⟩ x hx1 hxa
  exact ⟨b, hbG, hb1, (by simpa using inv_le_inv_of_le hb1 : b⁻¹ ≤ 1).trans hx1, hxa.trans hab⟩

/-- Every subgroup is contained in its convex hull. (Kuhlmann, Corollary 13.49) -/
lemma le_convexHull {F : Type u} [Field F] [ValuativeRel F]
    (G : Subgroup (ValueGroupWithZero F)ˣ) : G ≤ convexHull G := fun g hg ↦ by
  rcases le_total 1 g with h | h
  · exact ⟨g, hg, h, (by simpa using inv_le_inv_of_le h : g⁻¹ ≤ 1).trans h, le_rfl⟩
  · exact ⟨g⁻¹, G.inv_mem hg, Left.one_le_inv_iff.mpr h, by simp,
      h.trans (Left.one_le_inv_iff.mpr h)⟩

/-- Any convex subgroup containing `G` contains `convexHull G`. (Kuhlmann, Corollary 13.49) -/
lemma convexHull_le_of_isConvex {F : Type u} [Field F] [ValuativeRel F]
    {G H : Subgroup (ValueGroupWithZero F)ˣ} (hH : IsConvexSubgroup H) (hGH : G ≤ H) :
    convexHull G ≤ H := by
  rintro x ⟨a, haG, -, hax, hxa⟩
  rcases le_total 1 x with hx | hx
  · exact hH a (hGH haG) x hx hxa
  · exact H.inv_mem_iff.mp (hH a (hGH haG) x⁻¹ (Left.one_le_inv_iff.mpr hx)
      (by simpa using inv_le_inv_of_le hax))

/-- Any proper subgroup of a linearly ordered commutative group omits some element `g > 1`.
(Kuhlmann, Corollary 13.49) -/
lemma exists_gt_one_not_mem {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {H : Subgroup G} (hne : H ≠ ⊤) : ∃ g : G, 1 < g ∧ g ∉ H := by
  obtain ⟨γ, hγ⟩ := not_forall.mp fun h ↦ hne (eq_top_iff.mpr fun g _ ↦ h g)
  exact (le_total 1 γ).elim
    (fun h ↦ ⟨γ, lt_of_le_of_ne h (fun h1 ↦ hγ (h1 ▸ H.one_mem)), hγ⟩)
    fun h ↦ ⟨γ⁻¹, lt_of_le_of_ne (Left.one_le_inv_iff.mpr h)
      (fun h1 ↦ hγ (H.inv_mem_iff.mp (h1 ▸ H.one_mem))), fun hm ↦ hγ (H.inv_mem_iff.mp hm)⟩

/-- A nonempty finite set of pairwise comparable elements in a partial order has a maximum.
(Kuhlmann, Corollary 13.49) -/
lemma finset_exists_max_of_total {α : Type*} [PartialOrder α]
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

/-- A finite set of `n` pairwise comparable elements can be enumerated strictly monotonically.
(Kuhlmann, Corollary 13.49) -/
lemma finset_strictMono_enum {α : Type*} [PartialOrder α] :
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

/-- The relative algebraic closure of a subfield `L` inside `K`. (Kuhlmann, Corollary 13.49) -/
def subfieldRelAlgClosure {K : Type u} [Field K] (L : Subfield K) : Subfield K where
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

/-- If `x` is a root of a separable polynomial over `K`, then `x` is separable over `K`.
(Kuhlmann, Corollary 13.49) -/
lemma isSeparable_of_separable_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} {p : K[X]} (hp : p.Separable) (h0 : Polynomial.aeval x p = 0) :
    IsSeparable K x := by
  obtain ⟨q, hq⟩ := minpoly.dvd K x h0; obtain ⟨u, v, huv⟩ := hp
  refine ⟨u * q + v * Polynomial.derivative q, v * q, ?_⟩
  rw [hq, Polynomial.derivative_mul] at huv
  calc (u * q + v * Polynomial.derivative q) * minpoly K x +
        v * q * Polynomial.derivative (minpoly K x)
      _ = u * (minpoly K x * q) + v * (Polynomial.derivative (minpoly K x) * q +
            minpoly K x * Polynomial.derivative q) := by ring
      _ = 1 := huv

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- If `k` has finite rank and `L / k` has finite transcendence degree, then `L` has finite
rank. (Kuhlmann, Corollary 13.49) -/
lemma isFinite_convexSubgroups_of_finite_trdeg
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    [ValuativeRel k] [ValuativeRel L] [ValuativeExtension k L]
    (hfin_k : { H : Subgroup (ValueGroupWithZero k)ˣ | IsConvexSubgroup H }.Finite)
    (S : Finset L) (halg : ∀ x : L, IsAlgebraic (IntermediateField.adjoin k (S : Set L)) x) :
    { H : Subgroup (ValueGroupWithZero L)ˣ | IsConvexSubgroup H }.Finite := by
  classical
  by_contra hinf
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
    have hinj : Set.InjOn (fun i : Fin m ↦ D i.succ) (B_ne : Set (Fin m)) :=
      fun i hi j hj heq ↦ by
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
    simpa [B_eq, B_ne] using Finset.card_filter_add_card_filter_not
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
      have hc₁ := MvPolynomial.mem_support_iff.mp hd₁
      have hc₂ := MvPolynomial.mem_support_iff.mp hd₂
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
          (by have := he_mono (Finset.mem_filter.mp hj).2; simp [Fin.le_def]; omega)
          (hg_mem j)) _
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
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
          rw [map_pow, hy]; exact pow_ne_zero _ (g j).ne_zero)
    exact hterm0 (by rw [← hval_eq, hP, map_zero])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (S : Set L)) L := ⟨halg⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set L)) L :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (S : Set L))
      (IntermediateField.adjoin k (S : Set L)) L
  obtain ⟨t, hyt, ht⟩ := exists_isTranscendenceBasis_superset hy_indep.to_subtype_range
  have hr : r ≤ S.card := Nat.cast_le.mp (show (r : Cardinal.{u}) ≤ (S.card : Cardinal.{u}) from
    calc (r : Cardinal.{u}) = Cardinal.lift.{u} (Cardinal.mk (Fin r)) := by simp
      _ = Cardinal.mk (Set.range y) := by
        simpa [Cardinal.lift_id] using
          (Cardinal.mk_range_eq_of_injective hy_indep.injective).symm
      _ ≤ Cardinal.mk t := Cardinal.mk_le_mk_of_subset hyt
      _ = Algebra.trdeg k L := ht.cardinalMk_eq_trdeg
      _ ≤ Cardinal.mk (S : Set L) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set L)
      _ = (S.card : Cardinal.{u}) := by simp)
  omega

end ValuativeRel

end
