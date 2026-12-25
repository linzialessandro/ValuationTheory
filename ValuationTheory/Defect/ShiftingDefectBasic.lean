/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Maximal

/-!
# Shifting the defect: helpers (Kuhlmann, §11.8)

Algebraic, group-theoretic, and valuation-theoretic helper lemmas for Kuhlmann's Lemma 11.78
(shifting the defect through subextensions of the absolute ramification field).

## Main results

* `ValuativeRel.linearDisjoint_of_isGalois_of_inf_eq_bot` : a finite extension and a (possibly
  infinite) Galois extension with trivial intersection are linearly disjoint.
* `ValuativeRel.sup_inf_eq_right_of_linearDisjoint` : tower property `(F ⊔ L) ⊓ A = L` when `F` is
  finite and linearly disjoint from `A`, and `L ≤ A` (Kuhlmann, Lemma 24.12).
* `ValuativeRel.finrank_extendScalars_sup_eq_of_linearDisjoint` : `[E ⊔ L : L] = [E : K]` when `E`
  is finite and linearly disjoint from `L`.
* `ValuativeRel.linearDisjoint_of_isPurelyInseparable_of_isSeparable` : a finite purely inseparable
  subextension and an arbitrary separable subextension are linearly disjoint.
* `ValuativeRel.index_eq_of_isPGroup_of_isPPrimeGroup` : second-isomorphism index equality from
  `p`-group / `p'`-group hypotheses.
* `ValuativeRel.finrank_eq_of_isPurelyInseparable_of_isSeparable` : residue-degree equality from
  purely inseparable / separable hypotheses.
* `ValuativeRel.isPPrimeGroup_valueGroupQuotient_of_le_absoluteRamificationField` : for any
  `L ≤ K^r`, `vL / vK` is a `p'`-group.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Lemma 11.78; §24, Lemma 24.12.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

section LinearDisjointHelpers

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A finite intermediate field `F` and a (possibly infinite) Galois intermediate field `A` with
`F ⊓ A = ⊥` are linearly disjoint over `K`. -/
theorem linearDisjoint_of_isGalois_of_inf_eq_bot
    {F A : IntermediateField K Ω} [FiniteDimensional K F] [IsGalois K A]
    (hinf : F ⊓ A = ⊥) : F.LinearDisjoint A := by
  let b := Module.finBasis K F
  refine IntermediateField.LinearDisjoint.of_basis_left b ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  let S : Set A := (fun j : s ↦ g j) '' Set.univ
  have hSfin : S.Finite := Set.toFinite S
  let A₀_in : IntermediateField K A :=
    IntermediateField.normalClosure K (IntermediateField.adjoin K S) A
  have hfin_adj : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hfin_A₀_in : FiniteDimensional K A₀_in :=
    normalClosure.is_finiteDimensional K (IntermediateField.adjoin K S) A
  have hnorm_A₀_in : Normal K A₀_in := normalClosure.normal K (IntermediateField.adjoin K S) A
  have hsep_A₀_in : Algebra.IsSeparable K A₀_in :=
    ⟨fun x ↦ by
      have h := Algebra.IsSeparable.isSeparable K (algebraMap A₀_in A x)
      rwa [IsSeparable, minpoly.algebraMap_eq (algebraMap A₀_in A).injective] at h⟩
  have hgal_A₀_in : IsGalois K A₀_in := ⟨⟩
  let A₀ : IntermediateField K Ω := A₀_in.map A.val
  let eA₀ : A₀_in ≃ₐ[K] A₀ := IntermediateField.equivMap A₀_in A.val
  have hfin_A₀ : FiniteDimensional K A₀ := eA₀.toLinearEquiv.finiteDimensional
  have hgal_A₀ : IsGalois K A₀ := IsGalois.of_algEquiv eA₀
  have hA₀_le : A₀ ≤ A := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hinf₀ : A₀ ⊓ F = ⊥ := by
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf_left F hA₀_le).trans hinf.le)
  have hld₀ : F.LinearDisjoint A₀ :=
    (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf₀).symm
  have hli₀ : LinearIndependent A₀ (F.val ∘ b) := hld₀.linearIndependent_left b.linearIndependent
  have hmem_A₀ : ∀ j : s, (g j : Ω) ∈ A₀ := fun j ↦
    ⟨g j, IntermediateField.le_normalClosure _
      (IntermediateField.subset_adjoin K S ⟨j, trivial, rfl⟩), rfl⟩
  let g₀ : Fin (Module.finrank K F) → A₀ := fun j ↦
    if hj : j ∈ s then ⟨(g j : Ω), hmem_A₀ ⟨j, hj⟩⟩ else 0
  have hg₀ : ∑ j ∈ s, g₀ j • (F.val ∘ b) j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [g₀, dite_eq_left, hj, Algebra.smul_def]
    rfl
  have hzero := (linearIndependent_iff'.mp hli₀) s g₀ hg₀ i hi
  simp only [g₀, dite_eq_left, hi] at hzero
  exact Subtype.ext (congrArg (Subtype.val : A₀ → Ω) hzero)

/-- If `F` is finite and linearly disjoint from `A`, and `L ≤ A`, then `(F ⊔ L) ⊓ A = L`
(Kuhlmann, Lemma 24.12). -/
theorem sup_inf_eq_right_of_linearDisjoint
    {F A L : IntermediateField K Ω} [FiniteDimensional K F]
    (hld : F.LinearDisjoint A) (hLA : L ≤ A) :
    (F ⊔ L) ⊓ A = L := by
  refine le_antisymm ?_ (le_inf le_sup_right hLA)
  intro x ⟨hxFL, hxA⟩
  have hldL : F.LinearDisjoint L := hld.of_le_right hLA
  let b := Module.finBasis K F
  have hspan : (F ⊔ L).toSubalgebra = F.toSubalgebra ⊔ L.toSubalgebra :=
    IntermediateField.sup_toSubalgebra_of_isAlgebraic_left F L
  have hx_mem : x ∈ F.toSubalgebra ⊔ L.toSubalgebra := hspan ▸ hxFL
  have hliA : LinearIndependent A (F.val ∘ b) := hld.linearIndependent_left b.linearIndependent
  have hx_span : ∃ c : Fin (Module.finrank K F) → L,
      x = ∑ i, (c i : Ω) * (b i : Ω) := by
    let S : Submodule L Ω := Submodule.span L (Set.range (F.val ∘ b))
    have hF_le : ∀ y ∈ F, y ∈ S := fun y hy ↦ by
      have hrepr := b.sum_repr ⟨y, hy⟩
      have hval : y = ∑ i, (b.repr ⟨y, hy⟩ i) • (b i : Ω) := by
        simpa [Algebra.smul_def] using congrArg Subtype.val hrepr.symm
      rw [hval]
      refine S.sum_mem fun i _ ↦ ?_
      have hsmul : (b.repr ⟨y, hy⟩ i) • (b i : Ω) =
          (algebraMap K L (b.repr ⟨y, hy⟩ i)) • (b i : Ω) := by
        simp [Algebra.smul_def]
      rw [hsmul]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmul : ∀ y ∈ S, ∀ z ∈ S, y * z ∈ S := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩ z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨j, rfl⟩
          exact hF_le _ (F.mul_mem (b i).2 (b j).2)
        · simp
        · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
        · intro r u _ hu; rw [mul_smul_comm]; exact S.smul_mem r hu
      · intro z _; simp
      · intro u v _ _ hu hv z hz; rw [add_mul]; exact S.add_mem (hu z hz) (hv z hz)
      · intro r u _ hu z hz; rw [smul_mul_assoc]; exact S.smul_mem r (hu z hz)
    have h1 : (1 : Ω) ∈ S := hF_le 1 F.one_mem
    have hL_le : ∀ y ∈ L, y ∈ S := fun y hy ↦ by
      have : y = (⟨y, hy⟩ : L) • (1 : Ω) := by simp [Algebra.smul_def]
      rw [this]
      exact S.smul_mem ⟨y, hy⟩ h1
    let SA : Subalgebra K Ω :=
      { carrier := S
        mul_mem' := fun ha hb ↦ hmul _ ha _ hb
        one_mem' := h1
        add_mem' := S.add_mem
        zero_mem' := S.zero_mem
        algebraMap_mem' := fun r ↦ hL_le _ (L.algebraMap_mem r) }
    have hle_SA : F.toSubalgebra ⊔ L.toSubalgebra ≤ SA :=
      sup_le (fun y hy ↦ hF_le y hy) (fun y hy ↦ hL_le y hy)
    have hxS : x ∈ S := hle_SA hx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hxS
    obtain ⟨c, hc⟩ := hxS
    exact ⟨c, hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.smul_def])⟩
  obtain ⟨c, hc⟩ := hx_span
  have h1_repr := b.sum_repr (1 : F)
  have h1_val : (1 : Ω) = ∑ i, (algebraMap K Ω (b.repr 1 i)) * (b i : Ω) := by
    simpa [Algebra.smul_def] using congrArg Subtype.val h1_repr.symm
  have hx_val : x = ∑ i, (x * algebraMap K Ω (b.repr 1 i)) * (b i : Ω) := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * ∑ i, (algebraMap K Ω (b.repr 1 i)) * (b i : Ω) := by rw [← h1_val]
      _ = ∑ i, (x * algebraMap K Ω (b.repr 1 i)) * (b i : Ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let d : Fin (Module.finrank K F) → A := fun i ↦
    ⟨(c i : Ω) - x * algebraMap K Ω (b.repr 1 i),
      A.sub_mem (hLA (c i).2) (A.mul_mem hxA (A.algebraMap_mem _))⟩
  have hsum0 : ∑ i, d i • (F.val ∘ b) i = 0 := by
    have hsub : (∑ i, (c i : Ω) * (b i : Ω)) -
        (∑ i, (x * algebraMap K Ω (b.repr 1 i)) * (b i : Ω)) = 0 := by
      rw [← hc, ← hx_val, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((c i : Ω) - x * algebraMap K Ω (b.repr 1 i)) * (b i : Ω) = _
    ring
  have hd0 : ∀ i, d i = 0 := fun i ↦
    (linearIndependent_iff'.mp hliA) Finset.univ d hsum0 i (Finset.mem_univ i)
  have hex : ∃ i, b.repr 1 i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (1 : Ω) = 0 := by
      rw [h1_val]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    exact one_ne_zero h0
  obtain ⟨i, hi⟩ := hex
  have hci : (c i : Ω) = x * algebraMap K Ω (b.repr 1 i) :=
    sub_eq_zero.mp (congrArg Subtype.val (hd0 i))
  have hne : algebraMap K Ω (b.repr 1 i) ≠ 0 := by
    simpa using (algebraMap K Ω).injective.ne hi
  have hx_eq : x = (c i : Ω) * (algebraMap K Ω (b.repr 1 i))⁻¹ := by
    rw [hci, mul_inv_cancel_right₀ hne]
  rw [hx_eq]
  exact L.mul_mem (c i).2 (L.inv_mem (L.algebraMap_mem _))

/-- If `E` is finite and linearly disjoint from `L`, then `[E ⊔ L : L] = [E : K]`. -/
theorem finrank_extendScalars_sup_eq_of_linearDisjoint
    {E L : IntermediateField K Ω} [FiniteDimensional K E]
    (hld : E.LinearDisjoint L) :
    Module.finrank L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) =
      Module.finrank K E := by
  have hrank : Module.rank L (IntermediateField.adjoin L (E : Set Ω)) = Module.rank K E :=
    hld.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hadj : IntermediateField.adjoin L (E : Set Ω) =
      IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L) := by
    refine le_antisymm ?_ ?_
    · exact IntermediateField.adjoin_le_iff.mpr fun x hx ↦ (le_sup_left : E ≤ E ⊔ L) hx
    · intro x hx
      have hle : E ⊔ L ≤ (IntermediateField.adjoin L (E : Set Ω)).restrictScalars K :=
        sup_le (fun y hy ↦ IntermediateField.subset_adjoin L (E : Set Ω) hy)
          (fun y hy ↦ (IntermediateField.adjoin L (E : Set Ω)).algebraMap_mem ⟨y, hy⟩)
      exact hle hx
  rw [hadj] at hrank
  exact congrArg Cardinal.toNat hrank

/-- A finite purely inseparable subextension and an arbitrary separable subextension are linearly
disjoint. -/
theorem linearDisjoint_of_isPurelyInseparable_of_isSeparable
    {A B : IntermediateField K Ω} [FiniteDimensional K A]
    [IsPurelyInseparable K A] [Algebra.IsSeparable K B] :
    A.LinearDisjoint B := by
  let b := Module.finBasis K A
  refine IntermediateField.LinearDisjoint.of_basis_left b ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  let S : Set Ω := (fun j : s ↦ (g j : Ω)) '' Set.univ
  let B₀ : IntermediateField K Ω := IntermediateField.adjoin K S
  have hB₀_le : B₀ ≤ B :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, _, rfl⟩; exact (g j).2)
  have hSfin : S.Finite := Set.toFinite S
  have hB₀_sep : Algebra.IsSeparable K B₀ :=
    ⟨fun x ↦ by
      have h := Algebra.IsSeparable.isSeparable K (IntermediateField.inclusion hB₀_le x)
      rwa [IsSeparable, minpoly.algHom_eq (IntermediateField.inclusion hB₀_le)
        (IntermediateField.inclusion hB₀_le).injective] at h⟩
  have hB₀_fin : FiniteDimensional K B₀ :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      have hxB : x ∈ B := by rcases hx with ⟨j, _, rfl⟩; exact (g j).2
      exact (Algebra.IsSeparable.isIntegral K (⟨x, hxB⟩ : B)).map B.val
  let C : IntermediateField K Ω := A ⊔ B₀
  have hC_fin : FiniteDimensional K C := IntermediateField.finiteDimensional_sup A B₀
  have : Algebra.IsAlgebraic K C := Algebra.IsAlgebraic.of_finite K C
  let ι : C →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let A_C : IntermediateField K C := A.restrict le_sup_left
  let B₀_C : IntermediateField K C := B₀.restrict le_sup_right
  let A' : IntermediateField K (AlgebraicClosure K) := A_C.map ι
  let B₀' : IntermediateField K (AlgebraicClosure K) := B₀_C.map ι
  let eA : A ≃ₐ[K] A' :=
    (IntermediateField.restrictAlgEquiv (le_sup_left : A ≤ C)).trans
      (IntermediateField.equivMap A_C ι)
  let eB₀ : B₀ ≃ₐ[K] B₀' :=
    (IntermediateField.restrictAlgEquiv (le_sup_right : B₀ ≤ C)).trans
      (IntermediateField.equivMap B₀_C ι)
  have hA'_fin : FiniteDimensional K A' := eA.toLinearEquiv.finiteDimensional
  have hB₀'_fin : FiniteDimensional K B₀' := eB₀.toLinearEquiv.finiteDimensional
  have hB₀'_sep : Algebra.IsSeparable K B₀' :=
    Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K) eB₀.toRingEquiv
      (by ext x; simp)
  have hA'_pi : IsPurelyInseparable K A' :=
    ⟨Algebra.IsIntegral.of_finite K A', fun x hx ↦ by
      obtain ⟨a, rfl⟩ := eA.surjective x
      have ha : IsSeparable K a := by
        rwa [IsSeparable, ← minpoly.algHom_eq eA.toAlgHom eA.injective]
      obtain ⟨r, hr⟩ := IsPurelyInseparable.inseparable' a ha
      exact ⟨r, by simpa using congrArg eA hr⟩⟩
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K B₀' (AlgebraicClosure K)
  have hN_fin : FiniteDimensional K N :=
    normalClosure.is_finiteDimensional K B₀' (AlgebraicClosure K)
  have hN_norm : Normal K N := normalClosure.normal K B₀' (AlgebraicClosure K)
  have hN_sep : Algebra.IsSeparable K N := by
    have hle : N ≤ separableClosure K (AlgebraicClosure K) := by
      rw [normalClosure_le_iff]
      intro f x hx
      obtain ⟨y, rfl⟩ := hx
      rw [mem_separableClosure_iff]
      have hy := Algebra.IsSeparable.isSeparable K y
      rwa [IsSeparable, ← minpoly.algHom_eq f f.injective] at hy
    refine ⟨fun x ↦ ?_⟩
    have hx := mem_separableClosure_iff.mp (hle x.2)
    rwa [IsSeparable, ← minpoly.algHom_eq N.val Subtype.val_injective]
  have hN_gal : IsGalois K N := ⟨⟩
  have hinf : N ⊓ A' = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x ⟨hxN, hxA'⟩
    let M : IntermediateField K (AlgebraicClosure K) := N ⊓ A'
    let : Algebra M N := RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    have : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra M A' := RingHom.toAlgebra (IntermediateField.inclusion inf_le_right).toRingHom
    have : IsScalarTower K M A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hM_sep : Algebra.IsSeparable K M :=
      ⟨fun y ↦ by
        have h := Algebra.IsSeparable.isSeparable K (algebraMap M N y)
        rwa [IsSeparable, minpoly.algebraMap_eq (algebraMap M N).injective] at h⟩
    have hM_pi : IsPurelyInseparable K M := IsPurelyInseparable.tower_bot K M A'
    have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable (F := K) (E := M)
    obtain ⟨r, hr⟩ := hbij.2 ⟨x, hxN, hxA'⟩
    have hx_eq : x = algebraMap K (AlgebraicClosure K) r :=
      (congrArg Subtype.val hr).symm
    rw [hx_eq]
    exact (⊥ : IntermediateField K (AlgebraicClosure K)).algebraMap_mem r
  have hld_NA' : N.LinearDisjoint A' :=
    IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
  have hld_A'B₀' : A'.LinearDisjoint B₀' :=
    (hld_NA'.of_le_left (IntermediateField.le_normalClosure B₀')).symm
  have hli' : LinearIndependent B₀' (A'.val ∘ (b.map eA.toLinearEquiv)) :=
    hld_A'B₀'.linearIndependent_left (b.map eA.toLinearEquiv).linearIndependent
  have hmem_B₀ : ∀ j : s, (g j : Ω) ∈ B₀ := fun j ↦
    IntermediateField.subset_adjoin K S ⟨j, trivial, rfl⟩
  let g₀ : Fin (Module.finrank K A) → B₀' := fun j ↦
    if hj : j ∈ s then eB₀ ⟨(g j : Ω), hmem_B₀ ⟨j, hj⟩⟩ else 0
  have hg_C : (∑ j ∈ s, (if hj : j ∈ s then
        (⟨(g j : Ω), (le_sup_right : B₀ ≤ C) (hmem_B₀ ⟨j, hj⟩)⟩ : C) else 0) *
      ⟨(b j : Ω), (le_sup_left : A ≤ C) (b j).2⟩) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hg]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [dite_eq_left, hj, Algebra.smul_def, Function.comp_apply, IntermediateField.coe_val]
    rfl
  have hg₀ : ∑ j ∈ s, g₀ j • (A'.val ∘ (b.map eA.toLinearEquiv)) j = 0 := by
    have hmap := congrArg ι hg_C
    rw [map_sum, map_zero] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [g₀, dite_eq_left, hj, Algebra.smul_def, Function.comp_apply, Module.Basis.map_apply,
      IntermediateField.coe_val, map_mul]
    rfl
  have hzero := (linearIndependent_iff'.mp hli') s g₀ hg₀ i hi
  simp only [g₀, dite_eq_left, hi] at hzero
  have hzero' : (⟨(g i : Ω), hmem_B₀ ⟨i, hi⟩⟩ : B₀) = 0 := by
    apply eB₀.injective
    simpa using hzero
  exact Subtype.ext (congrArg (Subtype.val : B₀ → Ω) hzero')

end LinearDisjointHelpers

section GroupAndFieldIndexHelpers

/-- Second-isomorphism index equality under `p`-group / `p'`-group hypotheses. -/
theorem index_eq_of_isPGroup_of_isPPrimeGroup {G : Type*} [CommGroup G] {p : ℕ}
    {HK HE HL : Subgroup G} (hKE : HK ≤ HE) (hKL : HK ≤ HL)
    (hpL : IsPGroup p (G ⧸ HL))
    (hp'E : IsPPrimeGroup p (G ⧸ HE))
    (hpE : IsPGroup p (HE ⧸ HK.subgroupOf HE))
    (hp'L : IsPPrimeGroup p (HL ⧸ HK.subgroupOf HL)) :
    HL.index = (HK.subgroupOf HE).index := by
  have hsup : HE ⊔ HL = ⊤ := by
    let φL : G ⧸ HL →* G ⧸ (HE ⊔ HL) := QuotientGroup.map HL (HE ⊔ HL) (.id G) le_sup_right
    have hφL : Function.Surjective φL := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk x, rfl⟩
    let φE : G ⧸ HE →* G ⧸ (HE ⊔ HL) := QuotientGroup.map HE (HE ⊔ HL) (.id G) le_sup_left
    have hφE : Function.Surjective φE := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hp_sup : IsPGroup p (G ⧸ (HE ⊔ HL)) := hpL.of_surjective φL hφL
    have hp'_sup : IsPPrimeGroup p (G ⧸ (HE ⊔ HL)) := by
      intro q
      obtain ⟨x, rfl⟩ := hφE q
      obtain ⟨m, hm_pos, hm_cop, hpow⟩ := hp'E x
      exact ⟨m, hm_pos, hm_cop, by rw [← map_pow, hpow, map_one]⟩
    have hsub := subsingleton_of_isPGroup_of_isPPrimeGroup hp_sup hp'_sup
    exact QuotientGroup.subgroup_eq_top_of_subsingleton (HE ⊔ HL) hsub
  have hinf : HE ⊓ HL = HK := by
    refine le_antisymm ?_ (le_inf hKE hKL)
    let ιE : ↥(HE ⊓ HL) →* HE := Subgroup.inclusion inf_le_left
    let ιL : ↥(HE ⊓ HL) →* HL := Subgroup.inclusion inf_le_right
    have hleE : HK.subgroupOf (HE ⊓ HL) ≤ (HK.subgroupOf HE).comap ιE := fun _ hx ↦ hx
    have hleL : HK.subgroupOf (HE ⊓ HL) ≤ (HK.subgroupOf HL).comap ιL := fun _ hx ↦ hx
    let ψE : ↥(HE ⊓ HL) ⧸ HK.subgroupOf (HE ⊓ HL) →* HE ⧸ HK.subgroupOf HE :=
      QuotientGroup.map _ _ ιE hleE
    let ψL : ↥(HE ⊓ HL) ⧸ HK.subgroupOf (HE ⊓ HL) →* HL ⧸ HK.subgroupOf HL :=
      QuotientGroup.map _ _ ιL hleL
    have hψE_inj : Function.Injective ψE := by
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [ψE, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq ⊢
      exact hq
    have hψL_inj : Function.Injective ψL := by
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [ψL, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq ⊢
      exact hq
    have hp_inf : IsPGroup p (↥(HE ⊓ HL) ⧸ HK.subgroupOf (HE ⊓ HL)) :=
      hpE.of_injective ψE hψE_inj
    have hp'_inf : IsPPrimeGroup p (↥(HE ⊓ HL) ⧸ HK.subgroupOf (HE ⊓ HL)) := by
      intro q
      obtain ⟨m, hm_pos, hm_cop, hpow⟩ := hp'L (ψL q)
      refine ⟨m, hm_pos, hm_cop, hψL_inj ?_⟩
      rwa [map_pow, map_one]
    have hsub := subsingleton_of_isPGroup_of_isPPrimeGroup hp_inf hp'_inf
    have htop := QuotientGroup.subgroup_eq_top_of_subsingleton (HK.subgroupOf (HE ⊓ HL)) hsub
    intro x hx
    have hmem : (⟨x, hx⟩ : ↥(HE ⊓ HL)) ∈ HK.subgroupOf (HE ⊓ HL) := by rw [htop]; trivial
    exact hmem
  have hsub_eq : HL.subgroupOf HE = HK.subgroupOf HE := by
    ext ⟨x, hxE⟩
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun hxL ↦ hinf ▸ ⟨hxE, hxL⟩, fun hxK ↦ hKL hxK⟩
  let e1 : HE ⧸ HK.subgroupOf HE ≃* HE ⧸ HL.subgroupOf HE :=
    QuotientGroup.quotientMulEquivOfEq hsub_eq.symm
  let e2 : HE ⧸ HL.subgroupOf HE ≃* ↥(HE ⊔ HL) ⧸ HL.subgroupOf (HE ⊔ HL) :=
    QuotientGroup.quotientInfEquivProdNormalQuotient HE HL
  let e3 : ↥(HE ⊔ HL) ⧸ HL.subgroupOf (HE ⊔ HL) ≃* G ⧸ HL :=
    QuotientGroup.congr (HL.subgroupOf (HE ⊔ HL)) HL
      ((MulEquiv.subgroupCongr hsup).trans Subgroup.topEquiv)
      (by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
          fun hx ↦ ⟨⟨x, hsup.symm ▸ trivial⟩, hx, rfl⟩⟩)
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact (Nat.card_congr (e1.trans (e2.trans e3)).toEquiv).symm

/-- Residue-degree equality when `M / B` is purely inseparable, `M / A` is separable,
`A / k` is finite purely inseparable, and `B / k` is separable. -/
theorem finrank_eq_of_isPurelyInseparable_of_isSeparable
    {k M : Type*} [Field k] [Field M] [Algebra k M]
    {A B : IntermediateField k M} [FiniteDimensional k A]
    [IsPurelyInseparable B M] [Algebra.IsSeparable A M]
    [IsPurelyInseparable k A] [Algebra.IsSeparable k B] :
    Module.finrank B M = Module.finrank k A := by
  have hsup : A ⊔ B = ⊤ := by
    let C : IntermediateField k M := A ⊔ B
    let : Algebra B C := RingHom.toAlgebra (IntermediateField.inclusion le_sup_right).toRingHom
    have : IsScalarTower B C M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra A C := RingHom.toAlgebra (IntermediateField.inclusion le_sup_left).toRingHom
    have : IsScalarTower A C M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hC_pi : IsPurelyInseparable C M := IsPurelyInseparable.tower_top B C M
    have hC_sep : Algebra.IsSeparable C M :=
      ⟨fun x ↦ IsSeparable.tower_top C (Algebra.IsSeparable.isSeparable A x)⟩
    have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable (F := C) (E := M)
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨y, hy⟩ := hbij.2 x
    rw [← hy]
    exact y.2
  have hld : A.LinearDisjoint B := linearDisjoint_of_isPurelyInseparable_of_isSeparable
  have hfin := finrank_extendScalars_sup_eq_of_linearDisjoint hld
  let e : IntermediateField.extendScalars (le_sup_right : B ≤ A ⊔ B) ≃ₐ[B] M :=
    (IntermediateField.equivOfEq (by
      apply IntermediateField.restrictScalars_injective k
      simpa using hsup)).trans IntermediateField.topEquiv
  rw [← e.toLinearEquiv.finrank_eq]
  exact hfin

end GroupAndFieldIndexHelpers

section AbsoluteRamificationPPrime

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- For any (possibly infinite) subextension `L ≤ K^r`, the value-group quotient `vL / vK` is a
`p'`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isPPrimeGroup_valueGroupQuotient_of_le_absoluteRamificationField
    (L : IntermediateField K K̃) (hL : L ≤ absoluteRamificationField K) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K L := by
      have := absoluteValuativeExtension K
      exact ValuativeExtension.valuativeExtension_of_intermediateField L
    IsPPrimeGroup (ringExpChar 𝓀[K]) (ValuativeExtension.valueGroupQuotient K L) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hLalg : ValuativeExtension L K̃ := ValuativeExtension.of_comap L _
  let := absoluteRamificationFieldValuativeRel K
  have : ValuativeExtension (absoluteRamificationField K) K̃ := ValuativeExtension.of_comap _ _
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  let γ : (ValueGroupWithZero K̃)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero L K̃).toMonoidHom u
  have hγ_mem : γ ∈ ValuativeExtension.valueGroupSubgroup (absoluteRamificationField K) K̃ := by
    obtain ⟨y, hy⟩ := valuation_surjective (K := L) (u : ValueGroupWithZero L)
    have hy0 : (y : L) ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact u.ne_zero hy.symm
    let yV : absoluteRamificationField K := ⟨y.1, hL y.2⟩
    have hyV0 : yV ≠ 0 := fun h0 ↦
      hy0 (Subtype.ext (congrArg (fun z : absoluteRamificationField K ↦ (z : K̃)) h0))
    refine ⟨Units.mk0 (valuation _ yV) ((Valuation.ne_zero_iff _).mpr hyV0), Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero (absoluteRamificationField K) K̃
        (valuation _ yV) =
      ValuativeExtension.mapValueGroupWithZero L K̃ u.1
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, ← hy,
      ValuativeExtension.mapValueGroupWithZero_valuation]
    rfl
  rw [ValuativeExtension.valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K]
    at hγ_mem
  obtain ⟨m, hm_pos, hm_cop, uK, huK⟩ := hγ_mem
  refine ⟨m, hm_pos, hm_cop, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine ⟨uK, ?_⟩
  apply Units.map_injective
    (f := (ValuativeExtension.mapValueGroupWithZero L K̃).toMonoidHom)
    (ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := K̃)).injective
  apply Units.ext
  change ValuativeExtension.mapValueGroupWithZero L K̃
      (ValuativeExtension.mapValueGroupWithZero K L uK.1) =
    ValuativeExtension.mapValueGroupWithZero L K̃ (u ^ m).1
  have hcomp : ValuativeExtension.mapValueGroupWithZero L K̃
      (ValuativeExtension.mapValueGroupWithZero K L uK.1) =
      ValuativeExtension.mapValueGroupWithZero K K̃ uK.1 :=
    congrArg (fun f : _ →*₀ _ ↦ f uK.1)
      (ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := L) (L := K̃))
  rw [hcomp]
  simpa [γ, map_pow] using congrArg Units.val huK

end AbsoluteRamificationPPrime

end ValuativeRel
