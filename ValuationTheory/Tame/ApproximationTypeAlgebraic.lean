/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ApproximationTypeAlgebraicBase
public import ValuationTheory.Tame.NestedBallAlgLimit

/-!
# Algebraic approximation types and Theorem 8.26 (Kuhlmann, §8.6–§8.7)

Formalizes evaluation approximation and value-fixing below the degree of an associated minimal
polynomial, immediacy of `K⟮z⟯ | K` for a root `z` realizing an algebraic approximation type
(`isImmediate_adjoin_of_isAssocMinPoly`), and **Kuhlmann, Theorem 8.26** (existence and
uniqueness of the immediate algebraic extension `K⟮y⟯ | K` realizing a nontrivial algebraic
approximation type `A`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§8.6–§8.7, Theorem 8.26).
-/

@[expose] public section

noncomputable section
open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u

namespace ValuativeRel

section Universal
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

private lemma valuation_multiset_prod_sub_lt {R : Type*} [Field R] [ValuativeRel R]
    (s : Multiset R) {u v : R → R}
    (h : ∀ r ∈ s, valuation R (u r - v r) < valuation R (u r)) :
    valuation R ((s.map u).prod - (s.map v).prod) < valuation R (s.map u).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, map_zero, map_one]
    exact zero_lt_one
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self a t)
    have ht := ih fun r hr ↦ h r (Multiset.mem_cons_of_mem hr)
    have hva : valuation R (v a) ≤ valuation R (u a) := by
      rw [show v a = u a - (u a - v a) by ring]
      exact Valuation.map_sub_le (valuation R) le_rfl ha.le
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [show u a * (t.map u).prod - v a * (t.map v).prod =
      (u a - v a) * (t.map u).prod + v a * ((t.map u).prod - (t.map v).prod) by ring]
    refine (Valuation.map_add_le_max' (valuation R) _ _).trans_lt (max_lt ?_ ?_)
    · change valuation R _ < _; rw [map_mul]
      exact mul_lt_mul_of_pos_right ha (lt_of_le_of_lt zero_le ht)
    · change valuation R _ < _; rw [map_mul]
      calc valuation R (v a) * valuation R ((t.map u).prod - (t.map v).prod)
          ≤ valuation R (u a) * valuation R ((t.map u).prod - (t.map v).prod) := by gcongr
        _ < valuation R (u a) * valuation R (t.map u).prod :=
            mul_lt_mul_of_pos_left ht (lt_of_le_of_lt zero_le ha)

/-- For nonzero `g : K[X]` of degree `< deg f` (where `f` is an associated minimal polynomial
of a nontrivial immediate type `A`) and `z : L` with `at(z, K) = A`, `g(c)` eventually
approximates `g(z)` strictly closer than `v(g(z))`. -/
theorem eventually_valuation_aeval_sub_lt_of_isAssocMinPoly {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : A.IsAssocMinPoly f)
    {z : L} (hz : approxType K z = A) {g : K[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree < f.natDegree) :
    A.Eventually (fun c ↦
      valuation L (aeval z g - algebraMap K L (g.eval c)) < valuation L (aeval z g)) := by
  classical
  let Lbar := AlgebraicClosure L
  obtain ⟨w, hw⟩ := ValuativeExtension.exists_valuativeRel L Lbar
  let : ValuativeRel Lbar := w
  have : ValuativeExtension L Lbar := hw
  have : ValuativeExtension K Lbar := ValuativeExtension.comp (K := K) (F := L) (L := Lbar)
  set z' := algebraMap L Lbar z
  let g' : Lbar[X] := g.map (algebraMap K Lbar)
  have hg' : g' ≠ 0 := map_ne_zero hg
  have hsp : g'.Splits := IsAlgClosed.splits g'
  have hroots : ∀ r ∈ g'.roots.toFinset, A.Eventually (fun c ↦
      valuation Lbar (z' - algebraMap K Lbar c) < valuation Lbar (z' - r)) := fun r hr ↦ by
    have hr_root : aeval r g = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots hg').mp (Multiset.mem_toFinset.mp hr)
    have hmin_deg : (minpoly K r).natDegree < f.natDegree :=
      (natDegree_le_of_dvd (minpoly.dvd K r hr_root) hg).trans_lt hdeg
    exact eventually_valuation_sub_lt_root_of_fixesVal himm hnt hz
      (isAlgebraic_iff_isIntegral.mp ⟨g, hg, hr_root⟩) (hf.2.2 (minpoly K r) hmin_deg)
  refine (ApproximationType.Eventually.finset himm g'.roots.toFinset hroots).mono fun c hrc ↦ ?_
  have hev_z : algebraMap L Lbar (aeval z g) = g'.leadingCoeff * (g'.roots.map (z' - ·)).prod := by
    have := hsp.eval_eq_prod_roots z'
    rw [eval_map_algebraMap] at this
    rw [← aeval_algebraMap_apply]
    exact this
  have hev_c : algebraMap L Lbar (algebraMap K L (g.eval c)) =
      g'.leadingCoeff * (g'.roots.map (algebraMap K Lbar c - ·)).prod := by
    rw [← IsScalarTower.algebraMap_apply K L Lbar]
    have := hsp.eval_eq_prod_roots (algebraMap K Lbar c)
    rw [eval_map_algebraMap, aeval_algebraMap_apply] at this
    exact this
  have hprod_lt := valuation_multiset_prod_sub_lt g'.roots (u := fun r ↦ z' - r)
    (v := fun r ↦ algebraMap K Lbar c - r) fun r hr ↦ by
      rw [show (z' - r) - (algebraMap K Lbar c - r) = z' - algebraMap K Lbar c by ring]
      exact hrc r (Multiset.mem_toFinset.mpr hr)
  have hlt_Lbar : valuation Lbar (algebraMap L Lbar (aeval z g - algebraMap K L (g.eval c))) <
      valuation Lbar (algebraMap L Lbar (aeval z g)) := by
    rw [map_sub, hev_z, hev_c, ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hprod_lt
      (bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff _).mpr (leadingCoeff_ne_zero.mpr hg')))
  rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation] at hlt_Lbar
  exact (mapValueGroupWithZero_strictMono (A := L) (B := Lbar)).lt_iff_lt.mp hlt_Lbar

/-- For `z : L` with nontrivial immediate type `A` and associated minimal polynomial `f`,
`v(g(z))` equals the fixed value of `g` along `A` for every `g` of degree `< deg f`. -/
theorem valuation_aeval_eq_of_isAssocMinPoly {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : A.IsAssocMinPoly f)
    {z : L} (hz : approxType K z = A) {g : K[X]} (hdeg : g.natDegree < f.natDegree) :
    valuation L (aeval z g) = mapValueGroupWithZero K L (hf.2.2 g hdeg).val := by
  by_cases hg : g = 0
  · subst hg
    obtain ⟨c, hc⟩ := (hf.2.2 0 hdeg).eventually_eq.exists
    rw [eval_zero, map_zero] at hc
    simp [← hc]
  obtain ⟨c, hgc, hlt⟩ := ((hf.2.2 g hdeg).eventually_eq.and
    (eventually_valuation_aeval_sub_lt_of_isAssocMinPoly himm hnt hf hz hg hdeg)).exists
  rw [← hgc, mapValueGroupWithZero_valuation,
    show algebraMap K L (g.eval c) =
      aeval z g - (aeval z g - algebraMap K L (g.eval c)) by ring]
  exact (Valuation.map_sub_eq_of_lt_left (valuation L) hlt).symm

omit [ValuativeRel K] in
private lemma exists_aeval_natDegree_lt {E : Type*} [Field E] [Algebra K E]
    {z : E} (hz : IsAlgebraic K z) {x : E} (hx : x ∈ IntermediateField.adjoin K ({z} : Set E))
    (hx0 : x ≠ 0) :
    ∃ g : K[X], g ≠ 0 ∧ x = aeval z g ∧ g.natDegree < (minpoly K z).natDegree := by
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz
  have hx' : x ∈ Algebra.adjoin K ({z} : Set E) := by rw [← hsub]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx'
  obtain ⟨g, hg⟩ := hx'
  let r := g %ₘ minpoly K z
  have hr : aeval z r = aeval z g := by
    have := Polynomial.modByMonic_add_div g (minpoly K z)
    conv_rhs => rw [← this]
    rw [map_add, map_mul, minpoly.aeval K z, zero_mul, add_zero]
  have hr0 : r ≠ 0 := fun h ↦ hx0 (by rw [← hg, ← hr, h, map_zero])
  refine ⟨r, hr0, by rw [← hg, hr], ?_⟩
  exact (Polynomial.natDegree_lt_natDegree_iff hr0).mpr
    (Polynomial.degree_modByMonic_lt g (minpoly.monic hz.isIntegral))

/-- If `z : L` is a root of an associated minimal polynomial `f` of a nontrivial immediate
approximation type `A` and `at(z, K) = A`, then `K⟮z⟯ | K` is immediate. -/
theorem isImmediate_adjoin_of_isAssocMinPoly {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) {f : K[X]} (hf : A.IsAssocMinPoly f)
    {z : L} (hzf : aeval z f = 0) (hz : approxType K z = A) :
    letI : ValuativeRel (IntermediateField.adjoin K ({z} : Set L)) :=
      ValuativeRel.comap (algebraMap (IntermediateField.adjoin K ({z} : Set L)) L)
    haveI : ValuativeExtension K (IntermediateField.adjoin K ({z} : Set L)) :=
      valuativeExtension_comap_intermediateField (IntermediateField.adjoin K ({z} : Set L))
    IsImmediate K (IntermediateField.adjoin K ({z} : Set L)) := by
  let E := IntermediateField.adjoin K ({z} : Set L)
  let : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
  have hirr : Irreducible f := ApproximationType.irreducible_of_isAssocMinPoly himm hf
  have hmin : minpoly K z = f := (minpoly.eq_of_irreducible_of_monic hirr hzf hf.1).symm
  have hzalg : IsAlgebraic K z := ⟨f, hf.1.ne_zero, hzf⟩
  rw [isImmediate_iff_forall_exists_valuation_sub_lt]
  intro x hx
  have hx0 : (x : L) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
  obtain ⟨g, hg0, hxg, hdeg⟩ := exists_aeval_natDegree_lt hzalg x.2 hx0
  rw [hmin] at hdeg
  obtain ⟨c, hc⟩ :=
    (eventually_valuation_aeval_sub_lt_of_isAssocMinPoly himm hnt hf hz hg0 hdeg).exists
  refine ⟨g.eval c, (mapValueGroupWithZero_strictMono (A := E) (B := L)).lt_iff_lt.mp ?_⟩
  rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
    map_sub, ← IsScalarTower.algebraMap_apply K E L]
  change valuation L ((x : L) - algebraMap K L (g.eval c)) < valuation L (x : L)
  rwa [hxg]
end Universal

section MainTheorems
variable {K : Type u} [Field K] [ValuativeRel K]

/-- **Kuhlmann, Theorem 8.26 (existence)**: if `A` is a nontrivial algebraic approximation type
over `K` with associated minimal polynomial `f` and `y` is a root of `f` in a field extension
`E | K`, then the valuation of `K` extends to `K⟮y⟯` making `K⟮y⟯ | K` immediate with
`at(y, K) = A`. -/
theorem theorem8_26_exists {E : Type u} [Field E] [Algebra K E]
    {A : ApproximationType K} (hA : A.IsAlgebraicType) (hnt : ¬ A.IsTrivial)
    {f : K[X]} (hf : A.IsAssocMinPoly f) {y : E} (hyf : aeval y f = 0) :
    ∃ (v : ValuativeRel (IntermediateField.adjoin K ({y} : Set E))), letI := v;
      ∃ (_ : ValuativeExtension K (IntermediateField.adjoin K ({y} : Set E))),
        IsImmediate K (IntermediateField.adjoin K ({y} : Set E)) ∧
          approxType K (⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ :
            IntermediateField.adjoin K ({y} : Set E)) = A := by
  let Ω := AlgebraicClosure K
  obtain ⟨wΩ, hwΩ⟩ := ValuativeExtension.exists_valuativeRel K Ω
  let : ValuativeRel Ω := wΩ
  have : ValuativeExtension K Ω := hwΩ
  obtain ⟨r, hrf, hrA⟩ := exists_root_approxType_eq_of_not_fixesVal (Ω := Ω) hA.1 hnt hf.2.1
  let Ey := IntermediateField.adjoin K ({y} : Set E)
  let Er := IntermediateField.adjoin K ({r} : Set Ω)
  let : ValuativeRel Er := ValuativeRel.comap (algebraMap Er Ω)
  have : ValuativeExtension Er Ω := ValuativeExtension.of_comap Er Ω
  have : ValuativeExtension K Er := valuativeExtension_comap_intermediateField Er
  have himm_r : IsImmediate K Er := isImmediate_adjoin_of_isAssocMinPoly hA.1 hnt hf hrf hrA
  have hy_int : IsIntegral K y := ⟨f, hf.1, hyf⟩
  have hr_int : IsIntegral K r := ⟨f, hf.1, hrf⟩
  have hirr : Irreducible f := ApproximationType.irreducible_of_isAssocMinPoly hA.1 hf
  have hmin_y : minpoly K y = f := (minpoly.eq_of_irreducible_of_monic hirr hyf hf.1).symm
  have hmin_r : minpoly K r = f := (minpoly.eq_of_irreducible_of_monic hirr hrf hf.1).symm
  let pb_y := IntermediateField.adjoin.powerBasis hy_int
  let pb_r := IntermediateField.adjoin.powerBasis hr_int
  have hmin_eq : minpoly K pb_y.gen = minpoly K pb_r.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, IntermediateField.minpoly_gen, hmin_y, hmin_r]
  let e : Ey ≃ₐ[K] Er := pb_y.equivOfMinpoly pb_r hmin_eq
  let yE : Ey := ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  let rE : Er := ⟨r, IntermediateField.mem_adjoin_simple_self K r⟩
  have he_gen : e yE = rE := by
    change e (IntermediateField.AdjoinSimple.gen K y) = IntermediateField.AdjoinSimple.gen K r
    rw [← IntermediateField.adjoin.powerBasis_gen hy_int,
      ← IntermediateField.adjoin.powerBasis_gen hr_int]
    exact pb_y.equivOfMinpoly_gen pb_r hmin_eq
  let v : ValuativeRel Ey := ValuativeRel.comap e.toRingHom
  let : ValuativeRel Ey := v
  have hvle_e : ∀ u w : Ey, u ≤ᵥ w ↔ e u ≤ᵥ e w := fun _ _ ↦
    ValuativeRel.comap_vle_iff e.toRingHom
  have hvle_r : ∀ u w : Er, u ≤ᵥ w ↔
      algebraMap Er Ω u ≤ᵥ algebraMap Er Ω w := fun _ _ ↦
    ValuativeRel.comap_vle_iff (algebraMap Er Ω)
  have hv_ext : ValuativeExtension K Ey := ⟨fun a b ↦ by
    rw [hvle_e, e.commutes, e.commutes]
    exact ValuativeExtension.vle_iff_vle a b⟩
  refine ⟨v, hv_ext, ?_, ?_⟩
  · rw [isImmediate_iff_forall_exists_valuation_sub_lt]
    intro a ha
    obtain ⟨c, hc⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp himm_r
      (e a) ((map_ne_zero e).mpr ha)
    refine ⟨c, ?_⟩
    rw [← not_le, ← (valuation Ey).vle_iff_le]
    rw [← not_le, ← (valuation Er).vle_iff_le] at hc
    rwa [hvle_e, map_sub, e.commutes]
  · rw [← hrA]
    refine ApproximationType.ext (fun α ↦ ?_) (fun α ↦ ?_) <;> ext c
    · obtain ⟨d, rfl⟩ := valuation_surjective (K := K) α
      rw [mem_approxType_ball, mem_approxType_ball,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        ← (valuation Ey).vle_iff_le, ← (valuation Ω).vle_iff_le,
        hvle_e, hvle_r, map_sub, he_gen, e.commutes, e.commutes,
        map_sub, ← IsScalarTower.algebraMap_apply K Er Ω,
        ← IsScalarTower.algebraMap_apply K Er Ω]
      rfl
    · obtain ⟨d, rfl⟩ := valuation_surjective (K := K) α
      rw [mem_approxType_openBall, mem_approxType_openBall,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        ← not_le, ← not_le, ← (valuation Ey).vle_iff_le, ← (valuation Ω).vle_iff_le,
        hvle_e, hvle_r, map_sub, he_gen, e.commutes, e.commutes,
        map_sub, ← IsScalarTower.algebraMap_apply K Er Ω,
        ← IsScalarTower.algebraMap_apply K Er Ω]
      rfl

/-- **Kuhlmann, Theorem 8.26 (uniqueness)**: any `K`-algebra equivalence
`K⟮y⟯ ≃ₐ[K] K⟮z⟯` sending `y ↦ z` between two realizations of a nontrivial
immediate approximation type `A` with associated minimal polynomial `f`
preserves the valuation. -/
theorem theorem8_26_unique {L₁ L₂ : Type u} [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [ValuativeRel L₁] [ValuativeRel L₂]
    [ValuativeExtension K L₁] [ValuativeExtension K L₂]
    {A : ApproximationType K} (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial)
    {f : K[X]} (hf : A.IsAssocMinPoly f)
    {y : L₁} {z : L₂} (hyf : aeval y f = 0) (hy : approxType K y = A) (hz : approxType K z = A)
    (e : IntermediateField.adjoin K ({y} : Set L₁) ≃ₐ[K]
      IntermediateField.adjoin K ({z} : Set L₂))
    (he : (e ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ : L₂) = z) :
    ∀ a b : IntermediateField.adjoin K ({y} : Set L₁),
      (a : L₁) ≤ᵥ (b : L₁) ↔ (e a : L₂) ≤ᵥ (e b : L₂) := by
  have hirr : Irreducible f := ApproximationType.irreducible_of_isAssocMinPoly himm hf
  have hmin_y : minpoly K y = f := (minpoly.eq_of_irreducible_of_monic hirr hyf hf.1).symm
  have hyalg : IsAlgebraic K y := ⟨f, hf.1.ne_zero, hyf⟩
  let yE : IntermediateField.adjoin K ({y} : Set L₁) :=
    ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  have hrep : ∀ a : IntermediateField.adjoin K ({y} : Set L₁),
      ∃ g : K[X], g.natDegree < f.natDegree ∧
        (a : L₁) = aeval y g ∧ (e a : L₂) = aeval z g := by
    intro a
    by_cases ha : (a : L₁) = 0
    · have ha0 : a = 0 := Subtype.ext ha
      refine ⟨0, ?_, by simp [ha], by simp [ha0]⟩
      rw [natDegree_zero]
      exact Nat.zero_lt_of_lt (ApproximationType.one_lt_natDegree_of_isAssocMinPoly himm hnt hf)
    · obtain ⟨g, _, hag, hdeg⟩ := exists_aeval_natDegree_lt hyalg a.2 ha
      rw [hmin_y] at hdeg
      have ha_eq : a = aeval yE g := by
        apply Subtype.ext
        rw [hag]
        exact aeval_algHom_apply (IntermediateField.adjoin K ({y} : Set L₁)).val yE g
      have hea_eq : (e a : L₂) = aeval z g := by
        have h1 : e a = aeval (e yE) g := by
          rw [ha_eq]
          exact (aeval_algHom_apply e.toAlgHom yE g).symm
        rw [h1]
        have h2 :=
          (aeval_algHom_apply (IntermediateField.adjoin K ({z} : Set L₂)).val (e yE) g).symm
        exact h2.trans (congrArg (fun t : L₂ ↦ aeval t g) he)
      exact ⟨g, hdeg, hag, hea_eq⟩
  intro a b
  obtain ⟨g₁, hdeg₁, ha₁, hea₁⟩ := hrep a
  obtain ⟨g₂, hdeg₂, hb₂, heb₂⟩ := hrep b
  rw [(valuation L₁).vle_iff_le, (valuation L₂).vle_iff_le, ha₁, hb₂, hea₁, heb₂,
    valuation_aeval_eq_of_isAssocMinPoly himm hnt hf hy hdeg₁,
    valuation_aeval_eq_of_isAssocMinPoly himm hnt hf hy hdeg₂,
    valuation_aeval_eq_of_isAssocMinPoly himm hnt hf hz hdeg₁,
    valuation_aeval_eq_of_isAssocMinPoly himm hnt hf hz hdeg₂,
    (mapValueGroupWithZero_strictMono (A := K) (B := L₁)).le_iff_le,
    (mapValueGroupWithZero_strictMono (A := K) (B := L₂)).le_iff_le]
end MainTheorems

end ValuativeRel
