/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.Inertia

/-!
# The ramification group and the pairing (Kuhlmann, §7.1)

Let `L/K` be a field extension and `B` a valuation subring of `L` (or `ValuativeRel L`).
Following Kuhlmann (§7.1, (7.4)–(7.8), Theorem 7.2(c)), this file defines the ramification group
`G^r(L/K, B)` as a subgroup of `L ≃ₐ[K] L` and proves its basic properties, together with the
bilinear pairing (7.4)–(7.6) for algebraic extensions:

* `ValuationSubring.ramificationGroup`, `ValuativeRel.ramificationGroup` : the ramification group
  `G^r(L/K, B)` as a subgroup of `L ≃ₐ[K] L`.
* `ValuationSubring.ramificationGroup_le_inertiaGroup`,
  `ValuationSubring.ramificationGroup_le_decompositionSubgroup`,
  `ValuationSubring.conj_mem_ramificationGroup_of_mem_decompositionSubgroup`,
  `ValuationSubring.instNormalRamificationGroupSubgroupOfDecomposition`,
  `ValuationSubring.instNormalRamificationGroupSubgroupOfInertia` :
  `G^r ≤ G^i ≤ G^d` and normality in `G^d` and `G^i` (**Kuhlmann, Theorem 7.2(c), Lemma 7.6**).
* `ValuationSubring.ramificationGroup_smul`, `ValuativeRel.ramificationGroup_smul` : conjugation
  `(ι • B).ramificationGroup K = conj ι (B.ramificationGroup K)` (**Kuhlmann, Corollary 7.4**).
* `ValuationSubring.mem_ramificationGroup_iff`,
  `ValuationSubring.mem_ramificationGroup_iff_forall_mem`,
  `ValuativeRel.mem_ramificationGroup_iff_valuation_lt`,
  `ValuativeRel.mem_ramificationGroup_iff_vlt`,
  `ValuativeRel.mem_ramificationGroup_iff_forall_mem_vlt` : the characterization
  `G^r = {σ ∈ Gal(L/K) | ∀ x ∈ Lˣ, v(σ x - x) > v x}` (**Kuhlmann, §7.1, (7.8)**).
* `ValuationSubring.ramificationPairingHom` and `ValuationSubring.ker_ramificationPairingHom` :
  the group homomorphism `G^i →* (Lˣ →* (IsLocalRing.ResidueField B)ˣ)` sending `σ` to
  `a ↦ (σ a / a)̄`, whose kernel is `G^r` (**Kuhlmann, §7.1, (7.4)–(7.6), Theorem 7.2(c)**).
* `ValuationSubring.isClosed_ramificationGroup`, `ValuativeRel.isClosed_ramificationGroup` :
  closedness of `G^r` in the Krull topology (**Kuhlmann, Theorem 7.2(c)**).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1 ((7.4)–(7.8), Theorem 7.2(c)),
  §7.2 (Corollary 7.4, Lemma 7.6).
-/

@[expose] public section

open Polynomial
open scoped Pointwise ValuativeRel

namespace ValuationSubring

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem mul_mem_nonunits_of_mem {B : ValuationSubring L} {a b : L}
    (ha : a ∈ B.nonunits) (hb : b ∈ B) : a * b ∈ B.nonunits := by
  rw [mem_nonunits_iff] at ha ⊢
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le ha ((B.valuation_le_one_iff _).mpr hb)

private theorem inv_sub_one_mem_nonunits {B : ValuationSubring L} {u : L}
    (hu : u - 1 ∈ B.nonunits) : u⁻¹ - 1 ∈ B.nonunits := by
  have huB : u ∈ B := by
    have : u = 1 + (u - 1) := by ring
    rw [this]
    exact B.add_mem _ _ B.one_mem (B.nonunits_subset hu)
  have hu_not_nu : u ∉ B.nonunits := by
    intro hnu
    have h1 : (1 : L) ∈ B.nonunits := by
      have : (1 : L) = u - (u - 1) := by ring
      rw [this]
      exact B.nonunits.sub_mem hnu hu
    simp [mem_nonunits_iff] at h1
  have hu_ne : u ≠ 0 := by
    rintro rfl
    exact hu_not_nu B.nonunits.zero_mem
  have hu_inv : u⁻¹ ∈ B := by
    rw [mem_nonunits_iff_or, not_or, not_not] at hu_not_nu
    exact hu_not_nu.2
  have heq : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by
    field_simp
    ring
  rw [heq]
  exact mul_mem_nonunits_of_mem (B.nonunits.neg_mem hu) hu_inv

/-- The ramification group `G^r(L/K, B)` as a subgroup of `L ≃ₐ[K] L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.8), Theorem 7.2(c)). -/
noncomputable def ramificationGroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | σ ∈ B.inertiaGroup K ∧ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits}
  one_mem' := ⟨Subgroup.one_mem _, fun x hx ↦ by
    simp [div_self hx, B.nonunits.zero_mem]⟩
  mul_mem' := fun {σ τ} hσ hτ ↦ ⟨Subgroup.mul_mem _ hσ.1 hτ.1, fun x hx ↦ by
    have hτx_ne : τ x ≠ 0 := by simpa using hx
    have h1 : σ (τ x) / τ x - 1 ∈ B.nonunits := hσ.2 (τ x) hτx_ne
    have h2 : τ x / x - 1 ∈ B.nonunits := hτ.2 x hx
    have hτ_mem : τ x / x ∈ B := by
      have : τ x / x = 1 + (τ x / x - 1) := by ring
      rw [this]
      exact B.add_mem _ _ B.one_mem (B.nonunits_subset h2)
    have heq : (σ * τ) x / x - 1 = (σ (τ x) / τ x - 1) * (τ x / x) + (τ x / x - 1) := by
      change σ (τ x) / x - 1 = _
      field_simp
      ring
    rw [heq]
    exact B.nonunits.add_mem (mul_mem_nonunits_of_mem h1 hτ_mem) h2⟩
  inv_mem' := fun {σ} hσ ↦ ⟨Subgroup.inv_mem _ hσ.1, fun x hx ↦ by
    have hinv_ne : σ⁻¹ x ≠ 0 := by simpa using hx
    have h1 : σ (σ⁻¹ x) / σ⁻¹ x - 1 ∈ B.nonunits := hσ.2 (σ⁻¹ x) hinv_ne
    have h2 : x / σ⁻¹ x - 1 ∈ B.nonunits := by simpa using h1
    simpa [inv_div] using inv_sub_one_mem_nonunits h2⟩

/-- Membership in `B.ramificationGroup K` without an algebraicity hypothesis. -/
theorem mem_ramificationGroup_iff_mem_inertiaGroup_and {B : ValuationSubring L}
    {σ : L ≃ₐ[K] L} :
    σ ∈ B.ramificationGroup K ↔
      σ ∈ B.inertiaGroup K ∧ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits :=
  Iff.rfl

/-- The ramification group is contained in the inertia group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem ramificationGroup_le_inertiaGroup (B : ValuationSubring L) :
    B.ramificationGroup K ≤ B.inertiaGroup K :=
  fun _ hσ ↦ hσ.1

/-- The ramification group is contained in the decomposition group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem ramificationGroup_le_decompositionSubgroup (B : ValuationSubring L) :
    B.ramificationGroup K ≤ B.decompositionSubgroup K :=
  (ramificationGroup_le_inertiaGroup B).trans (inertiaGroup_le_decompositionSubgroup B)

/-- **Kuhlmann, Corollary 7.4** (membership form for ramification groups): conjugacy of
ramification groups under `L ≃ₐ[K] L`. -/
theorem mem_ramificationGroup_smul_iff (ι σ : L ≃ₐ[K] L) (B : ValuationSubring L) :
    σ ∈ (ι • B).ramificationGroup K ↔ ι⁻¹ * σ * ι ∈ B.ramificationGroup K := by
  rw [mem_ramificationGroup_iff_mem_inertiaGroup_and,
    mem_ramificationGroup_iff_mem_inertiaGroup_and, mem_inertiaGroup_smul_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hιx : ι x ≠ 0 := by simpa using hx
    have hmem := h (ι x) hιx
    rw [mem_nonunits_smul_iff, map_sub, map_div₀, map_one] at hmem
    simpa [AlgEquiv.mul_apply] using hmem
  · have hιy : ι⁻¹ y ≠ 0 := by simpa using hy
    rw [mem_nonunits_smul_iff, map_sub, map_div₀, map_one]
    simpa [AlgEquiv.mul_apply] using h (ι⁻¹ y) hιy

/-- **Kuhlmann, Corollary 7.4** (subgroup form for ramification groups):
`(ι • B).ramificationGroup K =
  Subgroup.map (MulAut.conj ι).toMonoidHom (B.ramificationGroup K)`. -/
theorem ramificationGroup_smul (ι : L ≃ₐ[K] L) (B : ValuationSubring L) :
    (ι • B).ramificationGroup K =
      Subgroup.map (MulAut.conj ι).toMonoidHom (B.ramificationGroup K) := by
  ext σ
  rw [mem_ramificationGroup_smul_iff, Subgroup.mem_map]
  constructor
  · exact fun h ↦ ⟨ι⁻¹ * σ * ι, h, by simp [MulAut.conj_apply, mul_assoc]⟩
  · rintro ⟨τ, hτ, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hτ

/-- `B.ramificationGroup K` is invariant under conjugation by elements of
`B.decompositionSubgroup K` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation],
Theorem 7.2(c), Lemma 7.6). -/
theorem conj_mem_ramificationGroup_of_mem_decompositionSubgroup {B : ValuationSubring L}
    {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ B.ramificationGroup K)
    (hτ : τ ∈ B.decompositionSubgroup K) :
    τ * σ * τ⁻¹ ∈ B.ramificationGroup K := by
  have hB : τ • B = B := MulAction.mem_stabilizer_iff.mp hτ
  rw [← hB, mem_ramificationGroup_smul_iff]
  simpa [mul_assoc] using hσ

/-- The ramification group is a normal subgroup of the decomposition group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.2(c), Lemma 7.6). -/
instance instNormalRamificationGroupSubgroupOfDecomposition (B : ValuationSubring L) :
    ((B.ramificationGroup K).subgroupOf (B.decompositionSubgroup K)).Normal where
  conj_mem _ hg h := conj_mem_ramificationGroup_of_mem_decompositionSubgroup hg h.2

/-- The ramification group is a normal subgroup of the inertia group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.2(c), Lemma 7.6). -/
instance instNormalRamificationGroupSubgroupOfInertia (B : ValuationSubring L) :
    ((B.ramificationGroup K).subgroupOf (B.inertiaGroup K)).Normal where
  conj_mem _ hg h :=
    conj_mem_ramificationGroup_of_mem_decompositionSubgroup hg
      (inertiaGroup_le_decompositionSubgroup B h.2)

end Basic

section Algebraic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **Kuhlmann, §7.1, (7.8) and Theorem 7.2(c)**: for an algebraic extension `L/K`,
`σ ∈ L ≃ₐ[K] L` lies in `B.ramificationGroup K` if and only if `σ x / x - 1 ∈ B.nonunits`
for every `x ≠ 0`. -/
theorem mem_ramificationGroup_iff {B : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ B.ramificationGroup K ↔ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits := by
  rw [mem_ramificationGroup_iff_mem_inertiaGroup_and, and_iff_right_iff_imp]
  intro h
  rw [mem_inertiaGroup_iff]
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [B.nonunits.zero_mem]
  · have heq : σ x - x = (σ x / x - 1) * x := by field_simp
    rw [heq]
    exact mul_mem_nonunits_of_mem (h x hx0) hx

/-- **Kuhlmann, §7.1, (7.8)** (integral-element form): for an algebraic extension `L/K`,
`σ ∈ B.ramificationGroup K` if and only if `σ x / x - 1 ∈ B.nonunits` for all nonzero
`x ∈ B`. -/
theorem mem_ramificationGroup_iff_forall_mem {B : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ B.ramificationGroup K ↔ ∀ x ∈ B, x ≠ 0 → σ x / x - 1 ∈ B.nonunits := by
  rw [mem_ramificationGroup_iff]
  refine ⟨fun h x _ hx0 ↦ h x hx0, fun h x hx0 ↦ ?_⟩
  rcases B.mem_or_inv_mem x with hxB | hinvB
  · exact h x hxB hx0
  · have h1 := h x⁻¹ hinvB (inv_ne_zero hx0)
    have h2 : x / σ x - 1 ∈ B.nonunits := by
      simpa [map_inv₀, div_inv_eq_mul, inv_mul_eq_div] using h1
    simpa [inv_div] using inv_sub_one_mem_nonunits h2

/-- **Kuhlmann, Theorem 7.2(c)**: for an algebraic extension `L/K`, the ramification group is closed
in the Krull topology on `L ≃ₐ[K] L`. -/
theorem isClosed_ramificationGroup (B : ValuationSubring L) :
    IsClosed (B.ramificationGroup K : Set (L ≃ₐ[K] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro σ hσ
  have hnot : ¬ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits := by
    rwa [Set.mem_compl_iff, SetLike.mem_coe, mem_ramificationGroup_iff] at hσ
  push Not at hnot
  obtain ⟨x, hx0, hx⟩ := hnot
  have hopen : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) :=
    stabilizer_isOpen_of_isIntegral (K := K) x
  refine mem_nhds_iff.mpr ⟨σ • (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)),
    fun τ hτ ↦ ?_, hopen.smul σ, ⟨1, Subgroup.one_mem _, by simp⟩⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hτ
  have hτx : τ x = σ x := by
    have h1 : (σ⁻¹ * τ) x = x := MulAction.mem_stabilizer_iff.mp hτ
    calc τ x = σ ((σ⁻¹ * τ) x) := by simp
      _ = σ x := by rw [h1]
  rw [Set.mem_compl_iff, SetLike.mem_coe, mem_ramificationGroup_iff]
  intro hall
  exact hx (hτx ▸ hall x hx0)

private theorem exists_pow_apply_eq_self (σ : L ≃ₐ[K] L) (a : L) :
    ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := by
  classical
  let p : L[X] := (minpoly K a).map (algebraMap K L)
  have hp_ne : p ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  have hmem (k : ℕ) : (σ ^ k) a ∈ (p.roots.toFinset : Set L) := by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algEquiv]
    change (σ ^ k) (Polynomial.aeval a (minpoly K a)) = 0
    rw [minpoly.aeval, map_zero]
  have hfin : Set.Finite (Set.range fun k : ℕ ↦ (σ ^ k) a) :=
    (p.roots.toFinset.finite_toSet).subset fun _ ⟨k, hk⟩ ↦ hk ▸ hmem k
  have ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i ≠ j ∧ (σ ^ i) a = (σ ^ j) a := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun k : ℕ ↦ (σ ^ k) a) := fun i j h ↦ by
      by_contra hne
      exact hall i j hne h
    exact Set.infinite_range_of_injective hinj hfin
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have hji : i + (j - i) = j := Nat.add_sub_cancel' hlt.le
    apply (σ ^ i).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, hji]
    exact heq.symm
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    have hij' : j + (i - j) = i := Nat.add_sub_cancel' hgt.le
    apply (σ ^ j).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, hij']
    exact heq

/-- In an algebraic extension `L/K`, any `σ ∈ B.decompositionSubgroup K` preserves the valuation:
`σ a / a ∈ B` for every `a ∈ Lˣ` (cf. Kuhlmann, Remark 7.1). -/
theorem div_mem_of_mem_decompositionSubgroup {B : ValuationSubring L} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ B.decompositionSubgroup K) (a : Lˣ) :
    σ a / a ∈ B := by
  by_contra hnot
  have hinv_nu : (a : L) / σ a ∈ B.nonunits := by
    rw [mem_nonunits_iff_or]
    exact Or.inr (by simpa [inv_div] using hnot)
  have hpres : ∀ x : L, x ∈ B.nonunits → σ x ∈ B.nonunits := fun x hx ↦ by
    have hB : σ • B = B := MulAction.mem_stabilizer_iff.mp hσ
    rw [← hB, mem_nonunits_smul_iff]
    simpa using hx
  have hpow_pres : ∀ (k : ℕ) (x : L), x ∈ B.nonunits → (σ ^ k) x ∈ B.nonunits := by
    intro k
    induction k with
    | zero => exact fun _ hx ↦ by simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ']
      exact hpres _ (ih x hx)
  have hstep : ∀ n : ℕ, 0 < n → (a : L) / (σ ^ n) a ∈ B.nonunits := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction m with
    | zero => simpa using hinv_nu
    | succ m ih =>
      have h1 : (a : L) / (σ ^ (m + 1)) a ∈ B.nonunits := ih (Nat.succ_pos m)
      have h2 : (σ ^ (m + 1)) a / (σ ^ (m + 2)) a ∈ B.nonunits := by
        have := hpow_pres (m + 1) ((a : L) / σ a) hinv_nu
        rw [map_div₀] at this
        have heq : (σ ^ (m + 1)) (σ a) = (σ ^ (m + 2)) a := by
          rw [pow_succ]
          rfl
        rwa [heq] at this
      have hprod : (a : L) / (σ ^ (m + 2)) a =
          ((a : L) / (σ ^ (m + 1)) a) * ((σ ^ (m + 1)) a / (σ ^ (m + 2)) a) := by
        have hne : (σ ^ (m + 1)) (a : L) ≠ 0 :=
          (map_ne_zero_iff (σ ^ (m + 1)) (σ ^ (m + 1)).injective).mpr a.ne_zero
        field_simp
      rw [hprod]
      exact mul_mem_nonunits_of_mem h1 (B.nonunits_subset h2)
  obtain ⟨n, hn_pos, hn_eq⟩ := exists_pow_apply_eq_self σ (a : L)
  have h1 : (1 : L) ∈ B.nonunits := by
    have := hstep n hn_pos
    rwa [hn_eq, div_self a.ne_zero] at this
  simp [mem_nonunits_iff] at h1

/-- For `σ ∈ B.decompositionSubgroup K` and `a ∈ Lˣ` in an algebraic extension `L/K`,
`σ a / a` is a unit of `B` (so its residue lies in `(IsLocalRing.ResidueField B)ˣ`). -/
theorem div_notMem_nonunits_of_mem_decompositionSubgroup {B : ValuationSubring L}
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ B.decompositionSubgroup K) (a : Lˣ) :
    σ a / a ∉ B.nonunits := by
  have hinv : σ⁻¹ ∈ B.decompositionSubgroup K := Subgroup.inv_mem _ hσ
  have hmem : σ⁻¹ (σ a) / σ a ∈ B :=
    div_mem_of_mem_decompositionSubgroup hinv (Units.map σ.toMonoidHom a)
  have hmem' : (a : L) / σ a ∈ B := by simpa using hmem
  rw [mem_nonunits_iff_or, not_or, not_not]
  exact ⟨div_ne_zero (by simp) a.ne_zero, by simpa [inv_div] using hmem'⟩

/-- **Kuhlmann, §7.1, (7.4)–(7.6)**: for an algebraic extension `L/K`, the bilinear pairing
`G^i →* (Lˣ →* (IsLocalRing.ResidueField B)ˣ)` sending `σ ∈ G^i` and `a ∈ Lˣ` to
`(σ a / a)̄ ∈ (IsLocalRing.ResidueField B)ˣ`. -/
noncomputable def ramificationPairingHom (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    B.inertiaGroup K →* (Lˣ →* (IsLocalRing.ResidueField B)ˣ) where
  toFun σ :=
    { toFun := fun a ↦
        Units.mk0
          (IsLocalRing.residue B ⟨σ.1 a / a,
            div_mem_of_mem_decompositionSubgroup
              (inertiaGroup_le_decompositionSubgroup B σ.2) a⟩)
          (by
            rw [ne_eq, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
            exact div_notMem_nonunits_of_mem_decompositionSubgroup
              (inertiaGroup_le_decompositionSubgroup B σ.2) a)
      map_one' := by
        apply Units.ext
        change IsLocalRing.residue B ⟨σ.1 1 / 1, _⟩ = 1
        simp only [map_one, div_one]
        exact map_one (IsLocalRing.residue B)
      map_mul' := fun a b ↦ by
        apply Units.ext
        change IsLocalRing.residue B ⟨σ.1 (a * b : Lˣ) / (a * b : Lˣ), _⟩ =
          IsLocalRing.residue B ⟨σ.1 a / a, _⟩ * IsLocalRing.residue B ⟨σ.1 b / b, _⟩
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        change σ.1 (a * b) / (a * b) = (σ.1 a / a) * (σ.1 b / b)
        rw [map_mul, mul_div_mul_comm] }
  map_one' := by
    ext a
    change IsLocalRing.residue B ⟨(1 : L ≃ₐ[K] L) a / a, _⟩ = 1
    simp only [AlgEquiv.one_apply, div_self a.ne_zero]
    exact map_one (IsLocalRing.residue B)
  map_mul' := fun σ τ ↦ by
    ext a
    change IsLocalRing.residue B ⟨σ.1 (τ.1 a) / a, _⟩ =
      IsLocalRing.residue B ⟨σ.1 a / a, _⟩ * IsLocalRing.residue B ⟨τ.1 a / a, _⟩
    have hτ_mem : τ.1 a / a ∈ B :=
      div_mem_of_mem_decompositionSubgroup (inertiaGroup_le_decompositionSubgroup B τ.2) a
    have hσ_fix : IsLocalRing.residue B
        ⟨σ.1 (τ.1 a / a),
          (mem_decompositionSubgroup_iff_forall_mem.mp
            (inertiaGroup_le_decompositionSubgroup B σ.2) _).mpr hτ_mem⟩ =
        IsLocalRing.residue B ⟨τ.1 a / a, hτ_mem⟩ := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
      exact (mem_inertiaGroup_iff.mp σ.2) (τ.1 a / a) hτ_mem
    have hmul : IsLocalRing.residue B ⟨σ.1 (τ.1 a) / a,
        div_mem_of_mem_decompositionSubgroup
          (inertiaGroup_le_decompositionSubgroup B (σ * τ).2) a⟩ =
        IsLocalRing.residue B
          ⟨σ.1 (τ.1 a / a),
            (mem_decompositionSubgroup_iff_forall_mem.mp
              (inertiaGroup_le_decompositionSubgroup B σ.2) _).mpr hτ_mem⟩ *
        IsLocalRing.residue B ⟨σ.1 a / a,
          div_mem_of_mem_decompositionSubgroup
            (inertiaGroup_le_decompositionSubgroup B σ.2) a⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      change σ.1 (τ.1 a) / a = σ.1 (τ.1 a / a) * (σ.1 a / a)
      rw [map_div₀]
      have hne : σ.1 a ≠ 0 := by simp
      field_simp
    rw [hmul, hσ_fix, mul_comm]

/-- **Kuhlmann, §7.1, Theorem 7.2(c)**: the kernel of `ramificationPairingHom K B` coincides with
`(B.ramificationGroup K).subgroupOf (B.inertiaGroup K)`. -/
theorem ker_ramificationPairingHom (B : ValuationSubring L) :
    (ramificationPairingHom K B).ker = (B.ramificationGroup K).subgroupOf (B.inertiaGroup K) := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff, Subgroup.mem_subgroupOf, mem_ramificationGroup_iff]
  constructor
  · intro h x hx0
    have ha := congrArg Units.val (h (Units.mk0 x hx0))
    change IsLocalRing.residue B ⟨σ.1 x / x, _⟩ = 1 at ha
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff] at ha
    exact ha
  · intro h a
    apply Units.ext
    change IsLocalRing.residue B ⟨σ.1 a / a, _⟩ = 1
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    exact h a.1 a.ne_zero

end Algebraic

end ValuationSubring

namespace ValuativeRel

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The ramification group `G^r(L/K, v)` of a valued field extension `(L/K, v)` as a subgroup of
`L ≃ₐ[K] L` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.1, (7.8)). -/
noncomputable abbrev ramificationGroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : Subgroup (L ≃ₐ[K] L) :=
  (valuation L).valuationSubring.ramificationGroup K

/-- The ramification group is contained in the inertia group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem ramificationGroup_le_inertiaGroup [ValuativeRel L] :
    ramificationGroup K (L := L) ≤ inertiaGroup K (L := L) :=
  ValuationSubring.ramificationGroup_le_inertiaGroup _

/-- The ramification group is contained in the decomposition group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 7.6). -/
theorem ramificationGroup_le_decompositionSubgroup [ValuativeRel L] :
    ramificationGroup K (L := L) ≤ (valuation L).valuationSubring.decompositionSubgroup K :=
  ValuationSubring.ramificationGroup_le_decompositionSubgroup _

/-- **Kuhlmann, §7.1, (7.8)** (`valuation` form): for an algebraic extension `L/K`, `σ ∈ G^r` if
and only if `valuation L (σ x - x) < valuation L x` for all `x ≠ 0`. -/
theorem mem_ramificationGroup_iff_valuation_lt [Algebra.IsAlgebraic K L] [ValuativeRel L]
    {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup K (L := L) ↔
      ∀ x : L, x ≠ 0 → valuation L (σ x - x) < valuation L x := by
  rw [ramificationGroup, ValuationSubring.mem_ramificationGroup_iff]
  refine forall_congr' fun x ↦ forall_congr' fun hx0 ↦ ?_
  rw [mem_nonunits_valuationSubring_iff_valuation_lt_one]
  have hsub : σ x / x - 1 = (σ x - x) / x := by field_simp
  have hpos : 0 < valuation L x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
  rw [hsub, map_div₀, div_lt_one₀ hpos]

/-- **Kuhlmann, §7.1, (7.8)** (`vlt` form): for an algebraic extension `L/K`, `σ ∈ G^r` if and
only if `σ x - x <ᵥ x` for all `x ≠ 0`. -/
theorem mem_ramificationGroup_iff_vlt [Algebra.IsAlgebraic K L] [ValuativeRel L]
    {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup K (L := L) ↔ ∀ x : L, x ≠ 0 → σ x - x <ᵥ x := by
  rw [mem_ramificationGroup_iff_valuation_lt]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  exact (valuation L).vlt_iff_lt.symm

/-- **Kuhlmann, §7.1, (7.8)** (integral-element `vlt` form): for an algebraic extension `L/K`,
`σ ∈ G^r` if and only if `σ x - x <ᵥ x` for all nonzero `x ∈ 𝒪[L]`. -/
theorem mem_ramificationGroup_iff_forall_mem_vlt [Algebra.IsAlgebraic K L] [ValuativeRel L]
    {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup K (L := L) ↔ ∀ x ∈ 𝒪[L], x ≠ 0 → σ x - x <ᵥ x := by
  rw [ramificationGroup, ValuationSubring.mem_ramificationGroup_iff_forall_mem]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ forall_congr' fun hx0 ↦ ?_
  have hsub : σ x / x - 1 = (σ x - x) / x := by field_simp
  have hpos : 0 < valuation L x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
  rw [mem_nonunits_valuationSubring_iff_valuation_lt_one, hsub, map_div₀, div_lt_one₀ hpos,
    ← (valuation L).vlt_iff_lt]

/-- **Kuhlmann, Theorem 7.2(c)** (`ValuativeRel` form): for an algebraic extension `L/K`, the
ramification group is closed in the Krull topology. -/
theorem isClosed_ramificationGroup [Algebra.IsAlgebraic K L] [ValuativeRel L] :
    IsClosed (ramificationGroup K (L := L) : Set (L ≃ₐ[K] L)) :=
  ValuationSubring.isClosed_ramificationGroup _

/-- **Kuhlmann, Corollary 7.4** (`ValuativeRel` form): conjugacy of ramification groups under the
Galois action on `ValuativeRel L`. -/
theorem ramificationGroup_smul [w : ValuativeRel L] (ι : L ≃ₐ[K] L) :
    (letI := ι • w; ramificationGroup K (L := L)) =
      Subgroup.map (MulAut.conj ι).toMonoidHom (ramificationGroup K (L := L)) := by
  have hB : (letI := ι • w; (valuation L).valuationSubring) =
      ι • (valuation L).valuationSubring := by
    simpa [valuationSubringEquiv_apply] using valuationSubringEquiv_smul ι w
  change (letI := ι • w; (valuation L).valuationSubring.ramificationGroup K) = _
  rw [hB]
  exact ValuationSubring.ramificationGroup_smul ι (valuation L).valuationSubring

end Basic

end ValuativeRel
