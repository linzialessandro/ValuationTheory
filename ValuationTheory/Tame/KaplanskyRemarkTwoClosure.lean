/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkA4Resolvent
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.GroupTheory.PGroup

/-!
# The maximal Galois `2`-extension used in the Kaplansky counterexample

Starting from the perfect closure of `𝔽₄(t)`, this file forms the compositum of
all finite Galois extensions whose Galois group is a `2`-group. The resulting
field is perfect, has no extension of degree `2`, and is the base of the
counterexample to the Kaplansky remark in Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

/-- Algebraic closure of `𝔽₄(t)`. -/
abbrev f4tAlgClosure : Type := AlgebraicClosure F4t

instance : CharP f4tAlgClosure 2 :=
  charP_of_injective_algebraMap (algebraMap F4t f4tAlgClosure).injective 2

instance : IsAlgClosed f4tAlgClosure := inferInstance

/-- Perfect closure of `𝔽₄(t)` inside its algebraic closure. -/
abbrev f4tPerfect : IntermediateField F4t f4tAlgClosure :=
  perfectClosure F4t f4tAlgClosure

instance : CharP f4tPerfect 2 :=
  charP_of_injective_algebraMap (algebraMap F4t f4tPerfect).injective 2

instance : PerfectField f4tPerfect :=
  perfectClosure.perfectField F4t f4tAlgClosure

instance : IsPurelyInseparable F4t f4tPerfect :=
  inferInstance

instance : Algebra.IsAlgebraic f4tPerfect f4tAlgClosure :=
  Algebra.IsAlgebraic.tower_top (K := F4t) f4tPerfect

instance : IsAlgClosure f4tPerfect f4tAlgClosure where
  isAlgebraic := inferInstance
  isAlgClosed := inferInstance

instance : Normal f4tPerfect f4tAlgClosure :=
  IsAlgClosure.normal f4tPerfect f4tAlgClosure

instance : Normal F4t f4tAlgClosure :=
  IsAlgClosure.normal F4t f4tAlgClosure

/-- A finite Galois extension of the perfect closure whose Galois group is a
`2`-group. -/
def IsTwoExtension (E : IntermediateField f4tPerfect f4tAlgClosure) : Prop :=
  FiniteDimensional f4tPerfect E ∧ IsGalois f4tPerfect E ∧
    IsPGroup 2 (E ≃ₐ[f4tPerfect] E)

/-- The compositum of all finite Galois `2`-extensions of the perfect closure. -/
def twoClosure : IntermediateField f4tPerfect f4tAlgClosure :=
  sSup {E | IsTwoExtension E}

lemma isTwoExtension_bot : IsTwoExtension ⊥ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine IsPGroup.of_card (n := 0) ?_
  rw [IsGalois.card_aut_eq_finrank]
  simp

lemma twoClosure_nonempty :
    ({E | IsTwoExtension E} : Set (IntermediateField f4tPerfect f4tAlgClosure)).Nonempty :=
  ⟨⊥, isTwoExtension_bot⟩

lemma isPGroup_prod {G H : Type*} [Group G] [Group H]
    (hG : IsPGroup 2 G) (hH : IsPGroup 2 H) : IsPGroup 2 (G × H) := by
  intro g
  obtain ⟨m, hm⟩ := hG g.1
  obtain ⟨n, hn⟩ := hH g.2
  refine ⟨m + n, ?_⟩
  apply Prod.ext
  · change g.1 ^ 2 ^ (m + n) = 1
    rw [pow_add, pow_mul, hm, one_pow]
  · change g.2 ^ 2 ^ (m + n) = 1
    rw [add_comm, pow_add, pow_mul, hn, one_pow]

lemma isTwoExtension_sup {E F : IntermediateField f4tPerfect f4tAlgClosure}
    (hE : IsTwoExtension E) (hF : IsTwoExtension F) : IsTwoExtension (E ⊔ F) := by
  have := hE.1
  have := hF.1
  have := hE.2.1
  have := hF.2.1
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hinj := IntermediateField.restrictNormalHomSupProd_injective E F
  refine (isPGroup_prod hE.2.2 hF.2.2).of_injective
    (IntermediateField.restrictNormalHomSupProd E F) hinj

lemma isTwoExtension_finset_sup (s : Finset {E // IsTwoExtension E}) :
    IsTwoExtension (⨆ E ∈ s, (E : IntermediateField f4tPerfect f4tAlgClosure)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isTwoExtension_bot
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    exact isTwoExtension_sup a.property ih

lemma twoClosure_eq_iSup_subtype :
    twoClosure =
      ⨆ E : {E // IsTwoExtension E},
        (E : IntermediateField f4tPerfect f4tAlgClosure) :=
  sSup_eq_iSup' _

lemma exists_twoExtension_of_mem_twoClosure {x : f4tAlgClosure}
    (hx : x ∈ twoClosure) :
    ∃ E : IntermediateField f4tPerfect f4tAlgClosure,
      IsTwoExtension E ∧ x ∈ E := by
  classical
  have hx' : x ∈ ⨆ E : {E // IsTwoExtension E},
      (E : IntermediateField f4tPerfect f4tAlgClosure) := by
    rwa [← twoClosure_eq_iSup_subtype]
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hx'
  refine ⟨⨆ E ∈ s, (E : IntermediateField f4tPerfect f4tAlgClosure),
    isTwoExtension_finset_sup s, hs⟩

lemma exists_twoExtension_of_finset {s : Finset f4tAlgClosure}
    (hs : ∀ x ∈ s, x ∈ twoClosure) :
    ∃ E : IntermediateField f4tPerfect f4tAlgClosure,
      IsTwoExtension E ∧ ∀ x ∈ s, x ∈ E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊥, isTwoExtension_bot, by simp⟩
  | insert a s ha ih =>
    obtain ⟨E, hE, haE⟩ :=
      exists_twoExtension_of_mem_twoClosure (hs a (Finset.mem_insert_self a s))
    obtain ⟨F, hF, hsF⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    refine ⟨E ⊔ F, isTwoExtension_sup hE hF, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (le_sup_left : E ≤ E ⊔ F) haE
    · exact (le_sup_right : F ≤ E ⊔ F) (hsF x hx')

lemma le_twoClosure_of_isTwoExtension
    {E : IntermediateField f4tPerfect f4tAlgClosure} (hE : IsTwoExtension E) :
    E ≤ twoClosure :=
  le_sSup hE

instance : Algebra.IsAlgebraic f4tPerfect twoClosure :=
  inferInstance

instance : PerfectField twoClosure :=
  Algebra.IsAlgebraic.perfectField f4tPerfect

instance : CharP twoClosure 2 :=
  charP_of_injective_algebraMap (algebraMap f4tPerfect twoClosure).injective 2

lemma isTwoExtension_of_finiteDimensional_isGalois_card
    {E : IntermediateField f4tPerfect f4tAlgClosure}
    [FiniteDimensional f4tPerfect E] [IsGalois f4tPerfect E]
    {n : ℕ} (hcard : Nat.card (E ≃ₐ[f4tPerfect] E) = 2 ^ n) :
    IsTwoExtension E :=
  ⟨inferInstance, inferInstance, (IsPGroup.iff_card (p := 2)).2 ⟨n, hcard⟩⟩

lemma isPGroup_gal_of_finrank_pow
    {E : IntermediateField f4tPerfect f4tAlgClosure}
    [FiniteDimensional f4tPerfect E] [IsGalois f4tPerfect E]
    {n : ℕ} (h : Module.finrank f4tPerfect E = 2 ^ n) :
    IsPGroup 2 (E ≃ₐ[f4tPerfect] E) := by
  refine (IsPGroup.iff_card (p := 2)).2 ⟨n, ?_⟩
  rw [IsGalois.card_aut_eq_finrank, h]

/-- The compositum of all `2`-extensions is normal over the perfect closure.
(Kuhlmann, §13.11) -/
instance : Normal f4tPerfect twoClosure := by
  let t : {E // IsTwoExtension E} → IntermediateField f4tPerfect f4tAlgClosure :=
    fun E ↦ E
  have : ∀ E, Normal f4tPerfect (t E) := fun E ↦ E.property.2.1.to_normal
  have hN : Normal f4tPerfect
      ((⨆ E : {E // IsTwoExtension E}, t E) :
        IntermediateField f4tPerfect f4tAlgClosure) :=
    IntermediateField.normal_iSup (F := f4tPerfect) (K := f4tAlgClosure) t
  have hEq :
      ((⨆ E : {E // IsTwoExtension E}, t E) :
        IntermediateField f4tPerfect f4tAlgClosure) = twoClosure :=
    twoClosure_eq_iSup_subtype.symm
  rwa [hEq] at hN

lemma algHom_fixes_perfect {σ : f4tAlgClosure →ₐ[F4t] f4tAlgClosure}
    {z : f4tAlgClosure} (hz : z ∈ f4tPerfect) : σ z = z := by
  obtain ⟨n, hn⟩ := (mem_perfectClosure_iff_pow_mem (q := 2)).1 hz
  obtain ⟨a, ha⟩ := hn
  have hpow : (σ z) ^ 2 ^ n = z ^ 2 ^ n := by
    rw [← map_pow, ← ha]
    exact σ.commutes a
  exact iterateFrobenius_inj f4tAlgClosure 2 n hpow

lemma twoClosure_map_eq_of_algHom (σ : f4tAlgClosure →ₐ[F4t] f4tAlgClosure) :
    (twoClosure.restrictScalars F4t).map σ = twoClosure.restrictScalars F4t := by
  have hfix : ∀ z ∈ f4tPerfect, σ z = z := fun z hz ↦ algHom_fixes_perfect hz
  let σP : f4tAlgClosure →ₐ[f4tPerfect] f4tAlgClosure :=
    { σ with
      commutes' := fun r ↦ hfix r r.property }
  have hmap : twoClosure.map σP = twoClosure :=
    (IntermediateField.normal_iff_forall_map_eq.1
      (inferInstance : Normal f4tPerfect twoClosure) σP)
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
    have : σP y ∈ twoClosure := by
      rw [← hmap]
      exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
    exact this
  · intro hx
    have : x ∈ twoClosure.map σP := by
      rw [hmap]
      exact hx
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 this
    exact (IntermediateField.mem_map _).2 ⟨y, hy, hyx⟩

/-- The `2`-closure is normal over `𝔽₄(t)`. (Kuhlmann, §13.11) -/
instance : Normal F4t (twoClosure.restrictScalars F4t) :=
  IntermediateField.normal_iff_forall_map_eq.2 twoClosure_map_eq_of_algHom

lemma minpoly_perfect_eq_of_separable {x : f4tAlgClosure}
    (hsep : IsSeparable F4t x) :
    (minpoly F4t x).map (algebraMap F4t f4tPerfect) = minpoly f4tPerfect x :=
  minpoly.map_eq_of_isSeparable_of_isPurelyInseparable
    (E := f4tPerfect) x hsep

lemma finrank_adjoin_perfect_eq_of_separable {x : f4tAlgClosure}
    (hsep : IsSeparable F4t x) :
    Module.finrank f4tPerfect (f4tPerfect⟮x⟯) =
      Module.finrank F4t (F4t⟮x⟯) := by
  have hxF : IsIntegral F4t x := IsSeparable.isIntegral hsep
  have hxP : IsIntegral f4tPerfect x := IsIntegral.tower_top hxF
  rw [IntermediateField.adjoin.finrank hxP, IntermediateField.adjoin.finrank hxF,
    ← minpoly_perfect_eq_of_separable hsep, natDegree_map]

end

end
