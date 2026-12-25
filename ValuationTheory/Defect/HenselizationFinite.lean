/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Henselization

/-!
# Finite subextensions over the henselization (Kuhlmann, Lemma 24.37)

This file formalizes the field-theoretic compositum descent result cited by Kuhlmann as
**Lemma 24.37** in the proof of Lemma 11.11 (§11.2): if `Ω / K` is an algebraic field extension,
`L` and `K'` are intermediate fields of `Ω / K`, and `E'` is a finite extension of `K'` inside
`L ⊔ K'`, then there exists a finite intermediate field `E ≤ L` over `K` such that `E' ≤ E ⊔ K'`.
When `Ω = AlgebraicClosure K` and `L / K` is normal, `E` can additionally be chosen normal over `K`.

Specializing to `K' = henselization w` inside `AlgebraicClosure K` yields that every finite
extension of `henselization w` inside `L ⊔ henselization w` (and in particular every finite
extension of `henselization w` inside `AlgebraicClosure K`) is contained in `E ⊔ henselization w`
for some finite normal intermediate field `E` of `L / K` (respectively of `AlgebraicClosure K / K`).

## Main results

* `ValuativeRel.exists_finiteDimensional_le_and_le_sup` : **Kuhlmann, Lemma 24.37** (general
  compositum form): for algebraic `Ω / K`, intermediate fields `L, K'` of `Ω / K`, and finite
  `E' / K'` with `E' ≤ L ⊔ K'`, there exists `E ≤ L` finite over `K` with `E' ≤ E ⊔ K'`.
* `ValuativeRel.exists_finiteDimensional_normal_le_and_le_sup` : **Kuhlmann, Lemma 24.37** (normal
  form inside `AlgebraicClosure K`): when `L / K` is normal, `E ≤ L` can be chosen finite and normal
  over `K`.
* `ValuativeRel.exists_finiteDimensional_normal_le_and_le_sup_henselization`,
  `ValuativeRel.exists_finiteDimensional_le_sup_henselization`,
  `ValuativeRel.exists_finiteDimensional_normal_le_sup_henselization` : specializations to
  `henselization w`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.2 (proof of Lemma 11.11,
  citing Lemma 24.37).
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeRel

section CompositumDescent

/-- Every element of a compositum `L ⊔ K'` inside an algebraic extension `Ω / K` already lies in
`F ⊔ K'` for some finite-dimensional intermediate field `F ≤ L` over `K`. -/
private theorem exists_finiteDimensional_le_and_mem_sup {K : Type u} {Ω : Type v}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (L K' : IntermediateField K Ω) {x : Ω} (hx : x ∈ L ⊔ K') :
    ∃ (F : IntermediateField K Ω), F ≤ L ∧ FiniteDimensional K F ∧ x ∈ F ⊔ K' := by
  have hbot_fin : FiniteDimensional K (⊥ : IntermediateField K Ω) :=
    (IntermediateField.botEquiv K Ω).symm.toLinearEquiv.finiteDimensional
  let U : IntermediateField K Ω :=
    { carrier := {z : Ω | ∃ F : IntermediateField K Ω, F ≤ L ∧ FiniteDimensional K F ∧ z ∈ F ⊔ K'}
      algebraMap_mem' := fun k ↦
        ⟨⊥, bot_le, hbot_fin, (⊥ ⊔ K').algebraMap_mem k⟩
      add_mem' := by
        rintro a b ⟨F₁, h₁, hF₁, ha⟩ ⟨F₂, h₂, hF₂, hb⟩
        exact ⟨F₁ ⊔ F₂, sup_le h₁ h₂, IntermediateField.finiteDimensional_sup F₁ F₂,
          add_mem (sup_le_sup_right le_sup_left K' ha) (sup_le_sup_right le_sup_right K' hb)⟩
      zero_mem' := ⟨⊥, bot_le, hbot_fin, zero_mem _⟩
      mul_mem' := by
        rintro a b ⟨F₁, h₁, hF₁, ha⟩ ⟨F₂, h₂, hF₂, hb⟩
        exact ⟨F₁ ⊔ F₂, sup_le h₁ h₂, IntermediateField.finiteDimensional_sup F₁ F₂,
          mul_mem (sup_le_sup_right le_sup_left K' ha) (sup_le_sup_right le_sup_right K' hb)⟩
      one_mem' := ⟨⊥, bot_le, hbot_fin, one_mem _⟩
      inv_mem' := by
        rintro a ⟨F, h, hF, ha⟩
        exact ⟨F, h, hF, inv_mem ha⟩ }
  have hL_le : L ≤ U := fun a ha ↦
    ⟨IntermediateField.adjoin K ({a} : Set Ω),
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha),
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
      (le_sup_left : IntermediateField.adjoin K ({a} : Set Ω) ≤ _)
        (IntermediateField.subset_adjoin K ({a} : Set Ω) (Set.mem_singleton a))⟩
  have hK'_le : K' ≤ U := fun c hc ↦
    ⟨⊥, bot_le, hbot_fin, (le_sup_right : K' ≤ ⊥ ⊔ K') hc⟩
  exact sup_le hL_le hK'_le hx

/-- A `Finset.sup` of finite-dimensional intermediate fields is finite-dimensional. -/
private theorem finiteDimensional_finset_sup {K : Type u} {Ω : Type v} {ι : Type*}
    [Field K] [Field Ω] [Algebra K Ω] (s : Finset ι) (F : ι → IntermediateField K Ω)
    (hF : ∀ i ∈ s, FiniteDimensional K (F i)) :
    FiniteDimensional K (s.sup F : IntermediateField K Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact (IntermediateField.botEquiv K Ω).symm.toLinearEquiv.finiteDimensional
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have : FiniteDimensional K (F a) := hF a (Finset.mem_insert_self a s)
    have : FiniteDimensional K (s.sup F : IntermediateField K Ω) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact IntermediateField.finiteDimensional_sup (F a) (s.sup F)

/-- **Kuhlmann, Lemma 24.37** (general compositum form): let `Ω / K` be an algebraic field
extension, `L` and `K'` intermediate fields of `Ω / K`, and `E'` a finite extension of `K'` inside
`Ω` with `E' ≤ L ⊔ K'`. Then there exists a finite intermediate field `E ≤ L` over `K` such that
`E' ≤ E ⊔ K'`. -/
theorem exists_finiteDimensional_le_and_le_sup {K : Type u} {Ω : Type v}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (L K' : IntermediateField K Ω) (E' : IntermediateField K' Ω) [FiniteDimensional K' E']
    (hE' : E'.restrictScalars K ≤ L ⊔ K') :
    ∃ E : IntermediateField K Ω,
      E ≤ L ∧ FiniteDimensional K E ∧ E'.restrictScalars K ≤ E ⊔ K' := by
  let b := Module.finBasis K' E'
  have hb_mem : ∀ i, ∃ F : IntermediateField K Ω,
      F ≤ L ∧ FiniteDimensional K F ∧ (b i : Ω) ∈ F ⊔ K' :=
    fun i ↦ exists_finiteDimensional_le_and_mem_sup L K' (hE' (b i).2)
  choose F hFL hFfin hbF using hb_mem
  let E : IntermediateField K Ω := Finset.univ.sup F
  have hEL : E ≤ L := Finset.sup_le fun i _ ↦ hFL i
  have hEfin : FiniteDimensional K E := finiteDimensional_finset_sup Finset.univ F fun i _ ↦ hFfin i
  refine ⟨E, hEL, hEfin, fun x hx ↦ ?_⟩
  have hrepr := b.sum_repr ⟨x, hx⟩
  have hval : x = ∑ i, ((b.repr ⟨x, hx⟩ i : K') : Ω) * (b i : Ω) := by
    have := congrArg (fun z : E' ↦ (z : Ω)) hrepr.symm
    simpa [Algebra.smul_def] using this
  rw [hval]
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · exact (le_sup_right : K' ≤ E ⊔ K') (b.repr ⟨x, hx⟩ i).2
  · have hFiE : F i ≤ E := Finset.le_sup (Finset.mem_univ i)
    exact sup_le_sup_right hFiE K' (hbF i)

/-- **Kuhlmann, Lemma 24.37** (normal form inside `AlgebraicClosure K`): let `L` be a normal
intermediate field of `AlgebraicClosure K / K`, `K'` any intermediate field of
`AlgebraicClosure K / K`, and `E'` a finite extension of `K'` with `E' ≤ L ⊔ K'`. Then there exists
a finite normal intermediate field `E ≤ L` over `K` such that `E' ≤ E ⊔ K'`. -/
theorem exists_finiteDimensional_normal_le_and_le_sup {K : Type u} [Field K]
    (L K' : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (E' : IntermediateField K' (AlgebraicClosure K)) [FiniteDimensional K' E']
    (hE' : E'.restrictScalars K ≤ L ⊔ K') :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      E ≤ L ∧ FiniteDimensional K E ∧ Normal K E ∧ E'.restrictScalars K ≤ E ⊔ K' := by
  obtain ⟨E₀, hE₀L, hE₀fin, hE'₀⟩ := exists_finiteDimensional_le_and_le_sup L K' E' hE'
  let E : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K E₀ (AlgebraicClosure K)
  have hE₀E : E₀ ≤ E := IntermediateField.le_normalClosure E₀
  have hEfin : FiniteDimensional K E :=
    normalClosure.is_finiteDimensional K E₀ (AlgebraicClosure K)
  have hEnorm : Normal K E := normalClosure.normal K E₀ (AlgebraicClosure K)
  have hEL : E ≤ L := by
    rw [normalClosure_le_iff]
    intro f x hx
    obtain ⟨y, rfl⟩ := hx
    let φ := f.liftNormal (AlgebraicClosure K)
    let ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
      AlgEquiv.ofBijective φ (φ.normal_bijective K _ _)
    have hfy : f y = ι y.1 := (AlgHom.liftNormal_commutes f (AlgebraicClosure K) y).symm
    change f y ∈ L
    rw [hfy]
    have hcomm := AlgEquiv.restrictNormal_commutes ι L ⟨y.1, hE₀L y.2⟩
    change (ι.restrictNormal L ⟨y.1, hE₀L y.2⟩ : AlgebraicClosure K) = ι y.1 at hcomm
    rw [← hcomm]
    exact (ι.restrictNormal L ⟨y.1, hE₀L y.2⟩).2
  exact ⟨E, hEL, hEfin, hEnorm, hE'₀.trans (sup_le_sup_right hE₀E K')⟩

end CompositumDescent

section Henselization

variable {K : Type u} [Field K] [ValuativeRel K]

/-- **Kuhlmann, Lemma 24.37** (relative normal henselization form, used in Lemma 11.11): for a
normal intermediate field `L` of `AlgebraicClosure K / K`, `w : extensions K (AlgebraicClosure K)`,
and any finite extension `E'` of `henselization w` inside `L ⊔ henselization w`, there exists a
finite normal intermediate field `E ≤ L` over `K` such that `E' ≤ E ⊔ henselization w`. -/
theorem exists_finiteDimensional_normal_le_and_le_sup_henselization
    (w : extensions K (AlgebraicClosure K))
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (E' : IntermediateField (henselization w) (AlgebraicClosure K))
    [FiniteDimensional (henselization w) E']
    (hE' : E'.restrictScalars K ≤ L ⊔ henselization w) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      E ≤ L ∧ FiniteDimensional K E ∧ Normal K E ∧
        E'.restrictScalars K ≤ E ⊔ henselization w :=
  exists_finiteDimensional_normal_le_and_le_sup L (henselization w) E' hE'

/-- **Kuhlmann, Lemma 24.37** (henselization form): every finite extension `E'` of `henselization w`
inside `AlgebraicClosure K` is contained in `E ⊔ henselization w` for some finite normal
intermediate field `E` of `AlgebraicClosure K / K`. -/
theorem exists_finiteDimensional_normal_le_sup_henselization
    (w : extensions K (AlgebraicClosure K))
    (E' : IntermediateField (henselization w) (AlgebraicClosure K))
    [FiniteDimensional (henselization w) E'] :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ Normal K E ∧ E'.restrictScalars K ≤ E ⊔ henselization w := by
  have htop_norm : Normal K (⊤ : IntermediateField K (AlgebraicClosure K)) :=
    Normal.of_equiv_equiv (f := RingEquiv.refl K) (g := IntermediateField.topEquiv.symm.toRingEquiv)
      (by ext k; rfl)
  obtain ⟨E, -, hEfin, hEnorm, hE'⟩ :=
    exists_finiteDimensional_normal_le_and_le_sup (⊤ : IntermediateField K (AlgebraicClosure K))
      (henselization w) E' (fun _ _ ↦ (le_sup_left : (⊤ : IntermediateField K _) ≤ _) trivial)
  exact ⟨E, hEfin, hEnorm, hE'⟩

/-- **Kuhlmann, Lemma 24.37** (finite non-normal henselization form): every finite extension `E'` of
`henselization w` inside `AlgebraicClosure K` is contained in `E ⊔ henselization w` for some finite
intermediate field `E` of `AlgebraicClosure K / K`. -/
theorem exists_finiteDimensional_le_sup_henselization
    (w : extensions K (AlgebraicClosure K))
    (E' : IntermediateField (henselization w) (AlgebraicClosure K))
    [FiniteDimensional (henselization w) E'] :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ E'.restrictScalars K ≤ E ⊔ henselization w := by
  obtain ⟨E, hEfin, -, hE'⟩ := exists_finiteDimensional_normal_le_sup_henselization w E'
  exact ⟨E, hEfin, hE'⟩

end Henselization

end ValuativeRel
