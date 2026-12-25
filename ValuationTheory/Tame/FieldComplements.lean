/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PurelyWildConverse
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Field complements of the absolute ramification field (Kuhlmann, §13.8)

This file develops the field-theoretic and Zorn parts of Kuhlmann's Lemma 13.30 and
Theorem 13.31 (§13.8) for a henselian valued field `(K, v)` with absolute ramification field
`K^r := absoluteRamificationField K` inside `K̃ := AlgebraicClosure K`.

## Main definitions and results

* `ValuativeRel.exists_maximal_isPurelyWild`: every algebraic purely wild extension of `K` is
  contained in a maximal algebraic purely wild extension (Zorn's lemma, Kuhlmann §13.8).
* `ValuativeRel.exists_maximal_isPurelyWild_le_separableClosure`: every separable algebraic
  purely wild extension of `K` is contained in a maximal separable algebraic purely wild
  extension (Zorn's lemma, Kuhlmann §13.8).
* `ValuativeRel.perfectHull`: the perfect hull `L^{1/p^∞}` of an intermediate field `L` of
  `K̃ / K`, with `mem_perfectHull_iff`, `le_perfectHull`, `perfectHull_mono`, and
  `instPerfectField_perfectHull` (Kuhlmann, Lemma 13.30).
* `ValuativeRel.isPurelyWild_perfectHull`: if `L / K` is purely wild, then `perfectHull L / K`
  is purely wild (Kuhlmann, Lemma 13.30).
* `ValuativeRel.perfectHull_eq_self_of_maximal_isPurelyWild` and
  `ValuativeRel.perfectField_of_maximal_isPurelyWild`: every maximal algebraic purely wild
  extension equals its own perfect hull and is a perfect field (Kuhlmann, Lemma 13.30).
* `ValuativeRel.perfectHull_sup_absoluteRamificationField_eq_top`,
  `ValuativeRel.sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top`, and
  `ValuativeRel.isComplement_separableClosure_iff_perfectHull_isComplement`: for `Ws ≤ K^sep`,
  `Ws` is a field complement of `K^r` in `K^sep` iff `perfectHull Ws` is a field complement of
  `K^r` in `K̃` (Kuhlmann, Lemma 13.30).
* `ValuativeRel.perfectHull_isComplement_of_separableComplement`: conditional form of
  Kuhlmann, Theorem 13.31 — if `Ws` is a field complement of `K^r` in `K^sep`, then
  `perfectHull Ws` is a field complement of `K^r` in `K̃` and both are linearly disjoint from
  `K^r` over `K`.
* `ValuativeRel.maximal_isPurelyWild_of_isComplement` and
  `ValuativeRel.maximal_isPurelyWild_le_separableClosure_of_isComplement`: any field complement
  of `K^r` in `K̃` (resp. in `K^sep`) is a maximal (resp. maximal separable) algebraic purely
  wild extension of `K` (Kuhlmann, Theorem 13.31).

## What is not proved here

The existence of field complements of `K^r` in `K^sep` (and hence in `K̃`) is **not** proved
here: Kuhlmann's proof of Theorem 13.31 obtains them from group complements of
`G^r = Gal(K^sep | K^r)` in `Gal(K^sep | K)` via Theorem 13.28 (profinite group complements,
pro-`p` Sylow / Frattini arguments) and Lemma 13.29 (`p`-Sylow subgroups of `G / G^r` are
`p`-free), which requires profinite Sylow theory not yet available in Mathlib at this pin.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.30, Theorem 13.31.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

section Zorn

/-- The union of a nonempty chain of intermediate fields is an intermediate field. -/
private noncomputable def chainUnion (c : Set (IntermediateField K K̃)) (hc : IsChain (· ≤ ·) c)
    {M₀ : IntermediateField K K̃} (hM₀ : M₀ ∈ c) : IntermediateField K K̃ where
  carrier := ⋃ M ∈ c, (M : Set K̃)
  mul_mem' := by
    rintro x y hx hy
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, hM₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨M₂, hM₂, hy₂⟩
    rcases hc.total hM₁ hM₂ with h | h
    · exact Set.mem_iUnion₂.mpr ⟨M₂, hM₂, M₂.mul_mem (h hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨M₁, hM₁, M₁.mul_mem hx₁ (h hy₂)⟩
  add_mem' := by
    rintro x y hx hy
    rcases Set.mem_iUnion₂.mp hx with ⟨M₁, hM₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨M₂, hM₂, hy₂⟩
    rcases hc.total hM₁ hM₂ with h | h
    · exact Set.mem_iUnion₂.mpr ⟨M₂, hM₂, M₂.add_mem (h hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨M₁, hM₁, M₁.add_mem hx₁ (h hy₂)⟩
  algebraMap_mem' a := Set.mem_iUnion₂.mpr ⟨M₀, hM₀, M₀.algebraMap_mem a⟩
  inv_mem' := by
    rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨M, hM, hxM⟩
    exact Set.mem_iUnion₂.mpr ⟨M, hM, M.inv_mem hxM⟩

private theorem le_chainUnion {c : Set (IntermediateField K K̃)} {hc : IsChain (· ≤ ·) c}
    {M₀ : IntermediateField K K̃} {hM₀ : M₀ ∈ c} {M : IntermediateField K K̃} (hM : M ∈ c) :
    M ≤ chainUnion c hc hM₀ :=
  fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨M, hM, hx⟩

section HenselianZorn

variable [ValuativeRel K] [IsHenselian K]

private theorem isPurelyWild_chainUnion {c : Set (IntermediateField K K̃)} {hc : IsChain (· ≤ ·) c}
    {M₀ : IntermediateField K K̃} {hM₀ : M₀ ∈ c}
    (hpw : ∀ M ∈ c, IsPurelyWild K M) :
    IsPurelyWild K (chainUnion c hc hM₀) := by
  rw [isPurelyWild_iff_inf_absoluteRamificationField_eq_bot, eq_bot_iff]
  rintro x ⟨hxU, hxR⟩
  rcases Set.mem_iUnion₂.mp hxU with ⟨M, hM, hxM⟩
  have hbot := (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot).mp (hpw M hM)
  rw [← hbot]
  exact ⟨hxM, hxR⟩

/-- **Kuhlmann, §13.8 (Theorem 13.31)**: every algebraic purely wild extension `L / K` of a
henselian valued field is contained in a maximal algebraic purely wild extension `W / K`. -/
theorem exists_maximal_isPurelyWild {L : IntermediateField K K̃} (hL : IsPurelyWild K L) :
    ∃ W : IntermediateField K K̃, L ≤ W ∧
      Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W := by
  refine zorn_le_nonempty₀ {M : IntermediateField K K̃ | IsPurelyWild K M}
    (fun c hcsub hc M₀ hM₀ ↦ ?_) L hL
  exact ⟨chainUnion c hc hM₀, isPurelyWild_chainUnion (fun M hM ↦ hcsub hM),
    fun M hM ↦ le_chainUnion hM⟩

/-- **Kuhlmann, §13.8 (Theorem 13.31)**: every separable algebraic purely wild extension `L / K` of
a henselian valued field is contained in a maximal separable algebraic purely wild extension
`Ws / K`. -/
theorem exists_maximal_isPurelyWild_le_separableClosure {L : IntermediateField K K̃}
    (hLsep : L ≤ separableClosure K K̃) (hL : IsPurelyWild K L) :
    ∃ Ws : IntermediateField K K̃, L ≤ Ws ∧
      Maximal (fun M : IntermediateField K K̃ ↦ M ≤ separableClosure K K̃ ∧ IsPurelyWild K M)
        Ws := by
  refine zorn_le_nonempty₀
    {M : IntermediateField K K̃ | M ≤ separableClosure K K̃ ∧ IsPurelyWild K M}
    (fun c hcsub hc M₀ hM₀ ↦ ?_) L ⟨hLsep, hL⟩
  refine ⟨chainUnion c hc hM₀, ⟨?_, isPurelyWild_chainUnion (fun M hM ↦ (hcsub hM).2)⟩,
    fun M hM ↦ le_chainUnion hM⟩
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨M, hM, hxM⟩
  exact (hcsub hM).1 hxM

end HenselianZorn

end Zorn

section PerfectHull

/-- The perfect hull `L^{1/p^∞}` of an intermediate field `L` of `K̃ / K`, defined as the relative
perfect closure of `L` in `K̃` restricted to `K` (Kuhlmann, §13.8, Lemma 13.30). -/
noncomputable def perfectHull (L : IntermediateField K K̃) : IntermediateField K K̃ :=
  (perfectClosure L K̃).restrictScalars K

/-- Characterization of membership in `perfectHull L`: an element `x ∈ K̃` belongs to
`perfectHull L` iff `x ^ (ringExpChar K) ^ n ∈ L` for some `n : ℕ` (Kuhlmann, Lemma 13.30). -/
theorem mem_perfectHull_iff {L : IntermediateField K K̃} {x : K̃} :
    x ∈ perfectHull L ↔ ∃ n : ℕ, x ^ (ringExpChar K) ^ n ∈ L := by
  have : ExpChar L (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K L).injective (ringExpChar K)
  change x ∈ perfectClosure L K̃ ↔ _
  rw [mem_perfectClosure_iff_pow_mem (ringExpChar K)]
  constructor
  · rintro ⟨n, y, hy⟩
    exact ⟨n, hy ▸ y.2⟩
  · rintro ⟨n, hx⟩
    exact ⟨n, ⟨x ^ (ringExpChar K) ^ n, hx⟩, rfl⟩

/-- `L ≤ perfectHull L` (Kuhlmann, Lemma 13.30). -/
theorem le_perfectHull (L : IntermediateField K K̃) : L ≤ perfectHull L := by
  intro x hx
  exact mem_perfectHull_iff.mpr ⟨0, by simpa using hx⟩

/-- `perfectHull` is monotone (Kuhlmann, Lemma 13.30). -/
theorem perfectHull_mono : Monotone (perfectHull (K := K)) := by
  intro L₁ L₂ hL x hx
  rcases mem_perfectHull_iff.mp hx with ⟨n, hxn⟩
  exact mem_perfectHull_iff.mpr ⟨n, hL hxn⟩

/-- The perfect hull of any intermediate field `L` of `K̃ / K` is a perfect field
(Kuhlmann, Lemma 13.30). -/
instance instPerfectField_perfectHull (L : IntermediateField K K̃) :
    PerfectField (perfectHull L) := by
  have : PerfectField (perfectClosure L K̃) := perfectClosure.perfectField L K̃
  let e : perfectClosure L K̃ ≃+* perfectHull L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact PerfectField.of_ringEquiv e

section HenselianPerfectHull

variable [ValuativeRel K] [IsHenselian K]

/-- **Kuhlmann, Lemma 13.30** (key step): if `L / K` is purely wild, then its perfect hull
`perfectHull L / K` is also purely wild. -/
theorem isPurelyWild_perfectHull {L : IntermediateField K K̃} (hL : IsPurelyWild K L) :
    IsPurelyWild K (perfectHull L) := by
  rw [isPurelyWild_iff_inf_absoluteRamificationField_eq_bot] at hL ⊢
  rw [eq_bot_iff]
  rintro x ⟨hxP, hxR⟩
  rcases mem_perfectHull_iff.mp hxP with ⟨n, hxnL⟩
  have hxnR : x ^ (ringExpChar K) ^ n ∈ absoluteRamificationField K := pow_mem hxR _
  have hxnbot : x ^ (ringExpChar K) ^ n ∈ (⊥ : IntermediateField K K̃) := by
    rw [← hL]
    exact ⟨hxnL, hxnR⟩
  have hxpc : x ∈ perfectClosure K K̃ :=
    mem_perfectClosure_iff.mpr ⟨n, IntermediateField.mem_bot.mp hxnbot⟩
  have hxsep : x ∈ separableClosure K K̃ :=
    absoluteRamificationField_le_separableClosure (K := K) hxR
  have hinf := separableClosure_inf_perfectClosure K K̃
  rw [← hinf]
  exact ⟨hxsep, hxpc⟩

/-- **Kuhlmann, Lemma 13.30**: every maximal algebraic purely wild extension `W / K` equals its own
perfect hull (and is therefore perfect). -/
theorem perfectHull_eq_self_of_maximal_isPurelyWild {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W) :
    perfectHull W = W :=
  le_antisymm (hW.le_of_ge (isPurelyWild_perfectHull hW.prop) (le_perfectHull W))
    (le_perfectHull W)

/-- **Kuhlmann, Lemma 13.30**: every maximal algebraic purely wild extension `W / K` is a perfect
field. -/
theorem perfectField_of_maximal_isPurelyWild {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W) :
    PerfectField W :=
  PerfectField.of_ringEquiv
    (IntermediateField.equivOfEq (perfectHull_eq_self_of_maximal_isPurelyWild hW)).toRingEquiv

/-- **Kuhlmann, Lemma 13.30** (complement half): if `Ws ≤ K^sep` satisfies `Ws ⊔ K^r = K^sep`,
then `perfectHull Ws ⊔ K^r = ⊤`. -/
theorem perfectHull_sup_absoluteRamificationField_eq_top {Ws : IntermediateField K K̃}
    (hsup : Ws ⊔ absoluteRamificationField K = separableClosure K K̃) :
    perfectHull Ws ⊔ absoluteRamificationField K = ⊤ := by
  set M : IntermediateField K K̃ := perfectHull Ws ⊔ absoluteRamificationField K
  have hsepM : separableClosure K K̃ ≤ M := by
    rw [← hsup]
    exact sup_le_sup_right (le_perfectHull Ws) (absoluteRamificationField K)
  let : Algebra (perfectHull Ws) M := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower K (perfectHull Ws) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic (perfectHull Ws) M :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := perfectHull Ws) (A := M)
  have : PerfectField M := Algebra.IsAlgebraic.perfectField (perfectHull Ws)
  let q := ringExpChar K
  have : ExpChar M q := expChar_of_injective_algebraMap (algebraMap K M).injective q
  have : ExpChar K̃ q := expChar_of_injective_algebraMap (algebraMap K K̃).injective q
  have : ExpChar (separableClosure K K̃) q :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K K̃)).injective q
  have : IsPurelyInseparable (separableClosure K K̃) K̃ :=
    (separableClosure.eq_bot_iff).mp (separableClosure.separableClosure_eq_bot K K̃)
  have : PerfectRing M q := PerfectField.toPerfectRing q
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K K̃) q x
  have hxnM : x ^ q ^ n ∈ M := by
    rw [← hy]
    exact hsepM y.2
  obtain ⟨z, hz⟩ := (bijective_iterateFrobenius M q n).2 ⟨x ^ q ^ n, hxnM⟩
  have hpow : (z : K̃) ^ q ^ n = x ^ q ^ n := by
    have hz' : z ^ q ^ n = ⟨x ^ q ^ n, hxnM⟩ := hz
    exact congrArg Subtype.val hz'
  have hzx : (z : K̃) = x := iterateFrobenius_inj K̃ q n hpow
  exact hzx ▸ z.2

/-- **Kuhlmann, Lemma 13.30** (converse complement half): if `Ws ≤ K^sep` satisfies
`perfectHull Ws ⊔ K^r = ⊤`, then `Ws ⊔ K^r = K^sep`. -/
theorem sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top
    {Ws : IntermediateField K K̃} (hsep : Ws ≤ separableClosure K K̃)
    (hsup : perfectHull Ws ⊔ absoluteRamificationField K = ⊤) :
    Ws ⊔ absoluteRamificationField K = separableClosure K K̃ := by
  set M : IntermediateField K K̃ := Ws ⊔ absoluteRamificationField K
  have htop : perfectHull M = ⊤ := eq_top_iff.mpr <|
    hsup ▸ sup_le (perfectHull_mono le_sup_left) (le_sup_right.trans (le_perfectHull M))
  refine le_antisymm (sup_le hsep (absoluteRamificationField_le_separableClosure (K := K)))
    fun x hx ↦ ?_
  have hxsep : x ∈ separableClosure M K̃ := (mem_separableClosure_iff.mp hx).tower_top M
  have hxpc : x ∈ perfectClosure M K̃ := by
    change x ∈ perfectHull M
    rw [htop]
    trivial
  have hxbot : x ∈ (⊥ : IntermediateField M K̃) := by
    rw [← separableClosure_inf_perfectClosure M K̃]
    exact ⟨hxsep, hxpc⟩
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hxbot
  exact y.2

/-- **Kuhlmann, Lemma 13.30**: a separable extension `Ws ≤ K^sep` is a field complement of `K^r`
in `K^sep` if and only if `perfectHull Ws` is a field complement of `K^r` in `K̃`. -/
theorem isComplement_separableClosure_iff_perfectHull_isComplement {Ws : IntermediateField K K̃}
    (hsep : Ws ≤ separableClosure K K̃) :
    (Ws ⊓ absoluteRamificationField K = ⊥ ∧
      Ws ⊔ absoluteRamificationField K = separableClosure K K̃) ↔
    (perfectHull Ws ⊓ absoluteRamificationField K = ⊥ ∧
      perfectHull Ws ⊔ absoluteRamificationField K = ⊤) := by
  constructor
  · rintro ⟨hinf, hsup⟩
    have hpw : IsPurelyWild K (perfectHull Ws) :=
      isPurelyWild_perfectHull (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hinf)
    exact ⟨isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hpw,
      perfectHull_sup_absoluteRamificationField_eq_top hsup⟩
  · rintro ⟨hinf, hsup⟩
    exact ⟨le_bot_iff.mp ((inf_le_inf_right _ (le_perfectHull Ws)).trans hinf.le),
      sup_absoluteRamificationField_eq_separableClosure_of_perfectHull_sup_eq_top hsep hsup⟩

end HenselianPerfectHull

end PerfectHull

section ConditionalComplement

variable [ValuativeRel K] [IsHenselian K]

/-- **Kuhlmann, Theorem 13.31** (conditional form): if `Ws` is a field complement of `K^r` in
`K^sep`, then `W := perfectHull Ws` is a field complement of `K^r` in `K̃` (`W ⊓ K^r = ⊥`,
`W ⊔ K^r = ⊤`, and `W` is linearly disjoint from `K^r` over `K`), and `Ws` is linearly disjoint
from `K^r` over `K`. -/
theorem perfectHull_isComplement_of_separableComplement {Ws : IntermediateField K K̃}
    (hinf : Ws ⊓ absoluteRamificationField K = ⊥)
    (hsup : Ws ⊔ absoluteRamificationField K = separableClosure K K̃) :
    perfectHull Ws ⊓ absoluteRamificationField K = ⊥ ∧
      perfectHull Ws ⊔ absoluteRamificationField K = ⊤ ∧
      (perfectHull Ws).LinearDisjoint (absoluteRamificationField K) ∧
      Ws.LinearDisjoint (absoluteRamificationField K) := by
  have hpwWs : IsPurelyWild K Ws :=
    isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hinf
  have hpwW : IsPurelyWild K (perfectHull Ws) := isPurelyWild_perfectHull hpwWs
  exact ⟨isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hpwW,
    perfectHull_sup_absoluteRamificationField_eq_top hsup,
    isPurelyWild_iff_linearDisjoint'.mp hpwW,
    isPurelyWild_iff_linearDisjoint'.mp hpwWs⟩

end ConditionalComplement

section ComplementMaximal

/-- If `W ≤ W' ≤ W ⊔ A` are intermediate fields of `K̃ / K` and `W'` is linearly disjoint from `A`
over `K`, then `W' = W`. -/
private theorem eq_of_le_of_le_sup_of_linearDisjoint {W W' A : IntermediateField K K̃}
    (hWW' : W ≤ W') (hW'sup : W' ≤ W ⊔ A) (hld : W'.LinearDisjoint A) : W' = W := by
  refine le_antisymm (fun x hx ↦ ?_) hWW'
  let b := Module.Basis.ofVectorSpace K A
  have hli : LinearIndependent W' (A.val ∘ b) := hld.linearIndependent_right b.linearIndependent
  have hxspan : x ∈ Submodule.span W (Set.range (A.val ∘ b)) := by
    have hA_sub : (A : Set K̃) ⊆ Submodule.span W (Set.range (A.val ∘ b)) := by
      intro a ha
      have hmem : (⟨a, ha⟩ : A) ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]
        trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp]
      rcases hmem with ⟨c, hc⟩
      refine ⟨c.mapRange (algebraMap K W) (map_zero _), ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp)]
      have hval := congrArg Subtype.val hc
      simpa [Finsupp.sum, Algebra.smul_def] using hval
    let T : Subalgebra K K̃ :=
      { carrier := (Submodule.span W (A : Set K̃) : Set K̃)
        mul_mem' := by
          intro u v hu hv
          refine Submodule.span_induction (p := fun u _ ↦ u * v ∈ Submodule.span W (A : Set K̃))
            (fun a ha ↦ ?_) (by simp) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
            (fun w u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ w hu) hu
          refine Submodule.span_induction (p := fun v _ ↦ a * v ∈ Submodule.span W (A : Set K̃))
            (fun a' ha' ↦ Submodule.subset_span (A.mul_mem ha ha')) (by simp)
            (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
            (fun w v _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ w hv) hv
        one_mem' := Submodule.subset_span A.one_mem
        add_mem' := add_mem
        zero_mem' := zero_mem _
        algebraMap_mem' := fun r ↦ by
          have : algebraMap K K̃ r = (algebraMap K W r) • (1 : K̃) := by
            simp [Algebra.smul_def]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span A.one_mem) }
    have hWA : (W ⊔ A).toSubalgebra ≤ T := by
      rw [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right]
      refine sup_le ?_ ?_
      · intro w hw
        have : w = (⟨w, hw⟩ : W) • (1 : K̃) := by simp [Algebra.smul_def]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span A.one_mem)
      · intro a ha
        exact Submodule.subset_span ha
    have hxT : x ∈ Submodule.span W (A : Set K̃) := hWA (hW'sup hx)
    exact Submodule.span_le.mpr hA_sub hxT
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxspan
  rcases hxspan with ⟨f, hf⟩
  let c := b.repr 1
  have hc_sum : c.sum (fun i r ↦ algebraMap K K̃ r * (b i : K̃)) = 1 := by
    have h1 : c.sum (fun i r ↦ r • b i) = 1 := by
      simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr 1
    simpa [Finsupp.sum, Algebra.smul_def] using congrArg Subtype.val h1
  have hc_ne : c ≠ 0 := by
    intro h0
    have h1 := b.linearCombination_repr 1
    rw [show b.repr 1 = 0 from h0, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by
    by_contra! h
    exact hc_ne (Finsupp.ext h)
  let g : _ →₀ W' :=
    c.mapRange (fun r ↦ (⟨x, hx⟩ : W') * algebraMap K W' r) (by simp) -
      f.mapRange (fun w ↦ (⟨w.1, hWW' w.2⟩ : W')) rfl
  have hg_zero : Finsupp.linearCombination W' (A.val ∘ b) g = 0 := by
    rw [map_sub]
    have h1 : Finsupp.linearCombination W' (A.val ∘ b)
        (c.mapRange (fun r ↦ (⟨x, hx⟩ : W') * algebraMap K W' r) (by simp)) = x := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      simp only [Function.comp_apply, IntermediateField.coe_val, Algebra.smul_def,
        IntermediateField.coe_mul, IntermediateField.algebraMap_apply]
      calc ∑ i ∈ c.support, x * algebraMap K K̃ (c i) * (b i : K̃)
          = ∑ i ∈ c.support, x * (algebraMap K K̃ (c i) * (b i : K̃)) := by
            refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
        _ = x * ∑ i ∈ c.support, algebraMap K K̃ (c i) * (b i : K̃) := (Finset.mul_sum ..).symm
        _ = x * 1 := by rw [← hc_sum]; rfl
        _ = x := mul_one x
    have h2 : Finsupp.linearCombination W' (A.val ∘ b)
        (f.mapRange (fun w ↦ (⟨w.1, hWW' w.2⟩ : W')) rfl) = x := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      simpa [Finsupp.sum, Algebra.smul_def] using hf
    rw [h1, h2, sub_self]
  have hg : g = 0 := linearIndependent_iff.mp hli g hg_zero
  have hgi₀ : g i₀ = 0 := by rw [hg]; rfl
  have hval : x * algebraMap K K̃ (c i₀) - (f i₀ : K̃) = 0 := by
    simpa [g] using congrArg Subtype.val hgi₀
  have hxmul : x * algebraMap K K̃ (c i₀) = (f i₀ : K̃) := sub_eq_zero.mp hval
  have hne : algebraMap K K̃ (c i₀) ≠ 0 := by
    simpa using hi₀
  have hxeq : x = (f i₀ : K̃) * (algebraMap K K̃ (c i₀))⁻¹ := by
    rw [← hxmul, mul_inv_cancel_right₀ hne]
  rw [hxeq]
  exact W.mul_mem (f i₀).2 (W.inv_mem (W.algebraMap_mem (c i₀)))

variable [ValuativeRel K] [IsHenselian K]

/-- **Kuhlmann, Theorem 13.31** (maximality of field complements): any field complement `W` of
`K^r` in `K̃` (`W ⊓ K^r = ⊥` and `W ⊔ K^r = ⊤`) is a maximal algebraic purely wild extension of
`K`. -/
theorem maximal_isPurelyWild_of_isComplement {W : IntermediateField K K̃}
    (hinf : W ⊓ absoluteRamificationField K = ⊥)
    (hsup : W ⊔ absoluteRamificationField K = ⊤) :
    Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W := by
  refine ⟨isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hinf, ?_⟩
  intro W' hW' hWW'
  have hld : W'.LinearDisjoint (absoluteRamificationField K) :=
    isPurelyWild_iff_linearDisjoint'.mp hW'
  have hW'sup : W' ≤ W ⊔ absoluteRamificationField K := by rw [hsup]; exact le_top
  exact (eq_of_le_of_le_sup_of_linearDisjoint hWW' hW'sup hld).le

/-- **Kuhlmann, Theorem 13.31** (maximality of separable field complements): any field complement
`Ws` of `K^r` in `K^sep` (`Ws ≤ K^sep`, `Ws ⊓ K^r = ⊥`, and `Ws ⊔ K^r = K^sep`) is a maximal
separable algebraic purely wild extension of `K`. -/
theorem maximal_isPurelyWild_le_separableClosure_of_isComplement {Ws : IntermediateField K K̃}
    (hsep : Ws ≤ separableClosure K K̃)
    (hinf : Ws ⊓ absoluteRamificationField K = ⊥)
    (hsup : Ws ⊔ absoluteRamificationField K = separableClosure K K̃) :
    Maximal (fun M : IntermediateField K K̃ ↦ M ≤ separableClosure K K̃ ∧ IsPurelyWild K M)
      Ws := by
  refine ⟨⟨hsep, isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr hinf⟩, ?_⟩
  rintro W' ⟨hW'sep, hW'pw⟩ hWsW'
  have hld : W'.LinearDisjoint (absoluteRamificationField K) :=
    isPurelyWild_iff_linearDisjoint'.mp hW'pw
  have hW'sup : W' ≤ Ws ⊔ absoluteRamificationField K := by rw [hsup]; exact hW'sep
  exact (eq_of_le_of_le_sup_of_linearDisjoint hWsW' hW'sup hld).le

end ComplementMaximal

end ValuativeRel
