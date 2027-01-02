/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary6_10

/-!
# Kuhlmann, Corollary 6.10 for extensions of arbitrary degree

Formalizes vs-defectless (separated) extensions of arbitrary degree from Kuhlmann, §6.2:
`IsVsDefectless` (p. 141), `IsVsDefectless.subextension` (Lemma 6.5),
`isVsDefectless_iff_forall_finite_intermediateField` (Lemma 6.6), best approximation in `K`
(`exists_min_valuation_sub_of_isVsDefectless`, Lemma 6.7), and descent of spherical
completeness and maximality (`corollary6_10`, `corollary6_10_of_forall_isValuationBasis`,
`corollary6_10_of_forall_isDefectlessIn`, `corollary6_10_of_isHenselian_of_forall_isDefectlessIn`,
using Lemma 6.17 and Corollary 6.10).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.2 (p. 141), Lemmas 6.5, 6.6, 6.7,
  6.17, and Corollary 6.10.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

/-- An extension `(L|K, v)` of valued fields is *vs-defectless* (or a *separated pair*,
Kuhlmann, §6.2, p. 141) if every finite-dimensional `K`-subspace of `L` admits a
`K`-valuation basis. -/
def IsVsDefectless (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] : Prop :=
  ∀ (W : Submodule K L), FiniteDimensional K W →
    ∃ (n : ℕ) (b : Fin n → L),
      (∀ i, b i ≠ 0) ∧ Submodule.span K (Set.range b) = W ∧
      ∀ c : Fin n → K,
        valuation L (∑ i, algebraMap K L (c i) * b i) =
          Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i)

/-- Restricting the valuative relation of `L` to an intermediate field
`E : IntermediateField K L` makes `E` a valuative extension of `K`. -/
theorem valuativeExtension_comap_intermediateField
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (E : IntermediateField K L) :
    letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
    ValuativeExtension K E := by
  let := ValuativeRel.comap (algebraMap E L)
  refine ⟨fun x y ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
    ← IsScalarTower.algebraMap_apply K E L, (valuation L).vle_iff_le, (valuation K).vle_iff_le,
    ← mapValueGroupWithZero_valuation (A := K) (B := L),
    ← mapValueGroupWithZero_valuation (A := K) (B := L),
    (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le]

private lemma valuation_sum_eq_sup_iff_map
    {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [ValuativeRel E] [ValuativeRel L] [ValuativeExtension E L]
    {n : ℕ} (a : Fin n → E) (c : Fin n → K) :
    (valuation E (∑ i, algebraMap K E (c i) * a i) =
      Finset.univ.sup fun i ↦ valuation E (algebraMap K E (c i) * a i)) ↔
    (valuation L (∑ i, algebraMap K L (c i) * algebraMap E L (a i)) =
      Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * algebraMap E L (a i))) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sup_empty, map_zero]
    exact ⟨fun _ ↦ bot_eq_zero.symm, fun _ ↦ bot_eq_zero.symm⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ valuation E (algebraMap K E (c i) * a i))
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hm := mapValueGroupWithZero_strictMono (A := E) (B := L)
    have hterm : ∀ i : Fin n,
        mapValueGroupWithZero (A := E) (B := L) (valuation E (algebraMap K E (c i) * a i)) =
          valuation L (algebraMap K L (c i) * algebraMap E L (a i)) := fun i ↦ by
      rw [mapValueGroupWithZero_valuation, map_mul, ← IsScalarTower.algebraMap_apply K E L]
    have hsum : mapValueGroupWithZero (A := E) (B := L)
          (valuation E (∑ i, algebraMap K E (c i) * a i)) =
        valuation L (∑ i, algebraMap K L (c i) * algebraMap E L (a i)) := by
      rw [mapValueGroupWithZero_valuation, map_sum]
      exact congrArg (valuation L) <| Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, ← IsScalarTower.algebraMap_apply K E L]
    have hsupE : (Finset.univ.sup fun i ↦ valuation E (algebraMap K E (c i) * a i)) =
        valuation E (algebraMap K E (c i₀) * a i₀) :=
      le_antisymm (Finset.sup_le fun i hi ↦ hi₀ i hi)
        (Finset.le_sup (f := fun i ↦ valuation E (algebraMap K E (c i) * a i)) (Finset.mem_univ _))
    have hsupL : (Finset.univ.sup fun i ↦
          valuation L (algebraMap K L (c i) * algebraMap E L (a i))) =
        valuation L (algebraMap K L (c i₀) * algebraMap E L (a i₀)) :=
      le_antisymm (Finset.sup_le fun i hi ↦ by
          rw [← hterm i, ← hterm i₀]; exact hm.monotone (hi₀ i hi))
        (Finset.le_sup
          (f := fun i ↦ valuation L (algebraMap K L (c i) * algebraMap E L (a i)))
          (Finset.mem_univ _))
    rw [hsupE, hsupL, ← hterm i₀, ← hsum, hm.injective.eq_iff]

/-- **Kuhlmann, Lemma 6.5** (first half): if `(L|K, v)` is vs-defectless and `E` is an
intermediate valued field (`K → E → L`), then `(E|K, v)` is vs-defectless. -/
theorem IsVsDefectless.subextension
    {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [ValuativeRel K] [ValuativeRel E] [ValuativeRel L]
    [ValuativeExtension K E] [ValuativeExtension E L] [ValuativeExtension K L]
    (h : IsVsDefectless K L) : IsVsDefectless K E := by
  intro W hW
  have : FiniteDimensional K W := hW
  let f : E →ₗ[K] L := (IsScalarTower.toAlgHom K E L).toLinearMap
  have hf : Function.Injective f := (algebraMap E L).injective
  obtain ⟨n, b, hb0, hbspan, hbval⟩ := h (W.map f) (Module.Finite.map W f)
  have hb_mem : ∀ i : Fin n, ∃ a ∈ W, algebraMap E L a = b i := fun i ↦ by
    obtain ⟨x, hx, hfx⟩ :=
      Submodule.mem_map.mp (hbspan ▸ Submodule.subset_span (Set.mem_range_self i))
    exact ⟨x, hx, hfx⟩
  choose a ha_mem ha_eq using hb_mem
  refine ⟨n, a, fun i hi ↦ hb0 i (by rw [← ha_eq i, hi, map_zero]), ?_, fun c ↦ ?_⟩
  · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ha_mem i) fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (hbspan.symm ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c, hf ?_⟩
    rw [map_sum]
    calc ∑ i, f (c i • a i)
        = ∑ i, c i • b i := Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul]; exact congrArg (c i • ·) (ha_eq i)
      _ = f x := hc
  · rw [valuation_sum_eq_sup_iff_map (L := L) a c]
    simp_rw [ha_eq]
    exact hbval c

/-- **Kuhlmann, Lemma 6.6**: an algebraic valued field extension `(L|K, v)` is vs-defectless
if and only if every finite subextension `(E|K, v)` is vs-defectless. -/
theorem isVsDefectless_iff_forall_finite_intermediateField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsVsDefectless K L ↔
      ∀ (E : IntermediateField K L), FiniteDimensional K E →
        letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
        haveI : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
        IsVsDefectless K E := by
  constructor
  · intro h E _
    let := ValuativeRel.comap (algebraMap E L)
    have : ValuativeExtension E L := ValuativeExtension.of_comap E L
    have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
    exact h.subextension (E := E)
  · intro h W hW
    have : FiniteDimensional K W := hW
    let v := Module.finBasis K W
    let S : Set L := Set.range fun i ↦ (v i : L)
    let E : IntermediateField K L := IntermediateField.adjoin K S
    have : Finite S := (Set.finite_range _).to_subtype
    have : Algebra.IsAlgebraic K E :=
      ⟨fun y ↦ IntermediateField.isAlgebraic_iff.mpr (Algebra.IsAlgebraic.isAlgebraic (y : L))⟩
    have hE : FiniteDimensional K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
    let := ValuativeRel.comap (algebraMap E L)
    have : ValuativeExtension E L := ValuativeExtension.of_comap E L
    have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
    let f : E →ₗ[K] L := (IsScalarTower.toAlgHom K E L).toLinearMap
    let W_E : Submodule K E := W.comap f
    have hW_sub_E : ∀ w ∈ W, w ∈ E := fun w hw ↦ by
      have hrepr : ∑ i, v.repr ⟨w, hw⟩ i • (v i : L) = w := by
        have h1 := congrArg Subtype.val (v.sum_repr ⟨w, hw⟩)
        rw [Submodule.coe_sum] at h1
        simpa only [SetLike.val_smul] using h1
      rw [← hrepr]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def]
      exact mul_mem (E.algebraMap_mem _) (IntermediateField.subset_adjoin K S ⟨i, rfl⟩)
    have hWE_map : W_E.map f = W := le_antisymm
      (fun _ hx ↦ by rcases Submodule.mem_map.mp hx with ⟨x, hx', rfl⟩; exact hx')
      (fun w hw ↦ Submodule.mem_map.mpr ⟨⟨w, hW_sub_E w hw⟩, hw, rfl⟩)
    obtain ⟨n, a, ha0, haspan, haval⟩ := h E hE W_E inferInstance
    refine ⟨n, fun i ↦ algebraMap E L (a i),
      fun i ↦ (map_ne_zero (algebraMap E L)).mpr (ha0 i), ?_,
      fun c ↦ (valuation_sum_eq_sup_iff_map (L := L) a c).mp (haval c)⟩
    have hrange : Set.range (fun i ↦ algebraMap E L (a i)) = f '' Set.range a := Set.range_comp f a
    rw [hrange, ← Submodule.map_span, haspan, hWE_map]

private lemma exists_proj_le_valuation_sub
    {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel L]
    {n : ℕ} {b : Fin n → L}
    (hbval : ∀ c : Fin n → K,
      valuation L (∑ i, algebraMap K L (c i) * b i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i))
    {x : L}
    (h1 : (1 : L) ∈ Submodule.span K (Set.range b))
    (hx : x ∈ Submodule.span K (Set.range b)) :
    ∃ a₀ : K, ∀ a : K,
      valuation L (algebraMap K L (a₀ - a)) ≤ valuation L (x - algebraMap K L a) := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h1
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have h1_eq : (1 : L) = ∑ i, algebraMap K L (r i) * b i :=
    hr.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
  have hx_eq : x = ∑ i, algebraMap K L (s i) * b i :=
    hs.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _)
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1_eq; exact one_ne_zero h1_eq
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ valuation L (algebraMap K L (r i) * b i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hrk_val : valuation L (algebraMap K L (r k) * b k) = 1 := by
    have hsup : (Finset.univ.sup fun i ↦ valuation L (algebraMap K L (r i) * b i)) =
        valuation L (algebraMap K L (r k) * b k) :=
      le_antisymm (Finset.sup_le fun i hi ↦ hk i hi)
        (Finset.le_sup (f := fun i ↦ valuation L (algebraMap K L (r i) * b i)) (Finset.mem_univ k))
    rw [← hsup, ← hbval r, ← h1_eq, map_one]
  have hrk_ne : r k ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_mul, map_zero] at hrk_val; exact zero_ne_one hrk_val
  refine ⟨s k / r k, fun a ↦ ?_⟩
  have hdiff : x - algebraMap K L a = ∑ i, algebraMap K L (s i - a * r i) * b i := by
    calc x - algebraMap K L a
        = (∑ i, algebraMap K L (s i) * b i) -
            ∑ i, algebraMap K L a * (algebraMap K L (r i) * b i) := by
          rw [← Finset.mul_sum, ← hx_eq, ← h1_eq, mul_one]
      _ = ∑ i, algebraMap K L (s i - a * r i) * b i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, map_mul, sub_mul, mul_assoc]
  calc valuation L (algebraMap K L (s k / r k - a))
      = valuation L (algebraMap K L (s k / r k - a)) *
          valuation L (algebraMap K L (r k) * b k) := by rw [hrk_val, mul_one]
    _ = valuation L (algebraMap K L ((s k / r k - a) * r k) * b k) := by
        rw [← map_mul, ← mul_assoc, ← map_mul]
    _ = valuation L (algebraMap K L (s k - a * r k) * b k) := by
        rw [sub_mul, div_mul_cancel₀ _ hrk_ne]
    _ ≤ valuation L (x - algebraMap K L a) := by
        rw [hdiff, hbval (fun i ↦ s i - a * r i)]
        exact Finset.le_sup
          (f := fun i ↦ valuation L (algebraMap K L (s i - a * r i) * b i)) (Finset.mem_univ k)

private lemma exists_proj_le_valuation_sub_of_isVsDefectless
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : IsVsDefectless K L) (x : L) :
    ∃ a₀ : K, ∀ a : K,
      valuation L (algebraMap K L (a₀ - a)) ≤ valuation L (x - algebraMap K L a) := by
  let W : Submodule K L := Submodule.span K ({1, x} : Set L)
  obtain ⟨n, b, _, hbspan, hbval⟩ :=
    h W (FiniteDimensional.span_of_finite K ((Set.finite_singleton x).insert 1))
  exact exists_proj_le_valuation_sub hbval
    (hbspan.symm ▸ Submodule.subset_span (Set.mem_insert 1 {x}))
    (hbspan.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton x)))

/-- **Kuhlmann, Lemma 6.7** (subspace valuation-basis form): if `1` and `x` lie in the `K`-span
of a finite family `b : Fin n → L` satisfying the valuation-basis maximum property, then there
exists `a₀ : K` minimizing `valuation L (x - algebraMap K L a)` over all `a : K`
(in Kuhlmann's additive notation, attaining the maximum of `v(x - K)`). -/
theorem exists_min_valuation_sub_of_isValuationBasis_subspace
    {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel L]
    {n : ℕ} {b : Fin n → L}
    (hbval : ∀ c : Fin n → K,
      valuation L (∑ i, algebraMap K L (c i) * b i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i))
    {x : L}
    (h1 : (1 : L) ∈ Submodule.span K (Set.range b))
    (hx : x ∈ Submodule.span K (Set.range b)) :
    ∃ a₀ : K, ∀ a : K,
      valuation L (x - algebraMap K L a₀) ≤ valuation L (x - algebraMap K L a) := by
  obtain ⟨a₀, ha₀⟩ := exists_proj_le_valuation_sub hbval h1 hx
  refine ⟨a₀, fun a ↦ ?_⟩
  rw [show x - algebraMap K L a₀ =
      (x - algebraMap K L a) - algebraMap K L (a₀ - a) by rw [map_sub]; ring]
  exact Valuation.map_sub_le (valuation L) le_rfl (ha₀ a)

/-- **Kuhlmann, Lemma 6.7**: if `(L|K, v)` is vs-defectless, then every `x : L` has a best
approximation in `K`: there exists `a₀ : K` minimizing `valuation L (x - algebraMap K L a)`
over all `a : K`. -/
theorem exists_min_valuation_sub_of_isVsDefectless
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : IsVsDefectless K L) (x : L) :
    ∃ a₀ : K, ∀ a : K,
      valuation L (x - algebraMap K L a₀) ≤ valuation L (x - algebraMap K L a) := by
  obtain ⟨a₀, ha₀⟩ := exists_proj_le_valuation_sub_of_isVsDefectless h x
  refine ⟨a₀, fun a ↦ ?_⟩
  rw [show x - algebraMap K L a₀ =
      (x - algebraMap K L a) - algebraMap K L (a₀ - a) by rw [map_sub]; ring]
  exact Valuation.map_sub_le (valuation L) le_rfl (ha₀ a)

private lemma closedBall_algebraMap_subset_of_closedBall_subset
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {c₁ c₂ γ₁ γ₂ : K} (hsub : closedBall c₁ γ₁ ⊆ closedBall c₂ γ₂) :
    closedBall (algebraMap K L c₁) (algebraMap K L γ₁) ⊆
      closedBall (algebraMap K L c₂) (algebraMap K L γ₂) := by
  have hc : valuation K (c₁ - c₂) ≤ valuation K γ₂ :=
    (valuation K).vle_iff_le.mp (hsub (centre_mem_closedBall c₁ γ₁))
  have hγ₁_mem : c₁ + γ₁ ∈ closedBall c₁ γ₁ := by
    change (c₁ + γ₁ - c₁) ≤ᵥ γ₁
    rw [add_sub_cancel_left]
  have hγ : valuation K γ₁ ≤ valuation K γ₂ := by
    rw [show γ₁ = (c₁ + γ₁ - c₂) - (c₁ - c₂) by ring]
    exact Valuation.map_sub_le (valuation K) ((valuation K).vle_iff_le.mp (hsub hγ₁_mem)) hc
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
  have hcL : valuation L (algebraMap K L c₁ - algebraMap K L c₂) ≤
      valuation L (algebraMap K L γ₂) := by
    rw [← map_sub, ← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
    exact hm.monotone hc
  have hγL : valuation L (algebraMap K L γ₁) ≤ valuation L (algebraMap K L γ₂) := by
    rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
    exact hm.monotone hγ
  intro y hy
  change (y - algebraMap K L c₂) ≤ᵥ algebraMap K L γ₂
  rw [(valuation L).vle_iff_le, show y - algebraMap K L c₂ =
      (y - algebraMap K L c₁) + (algebraMap K L c₁ - algebraMap K L c₂) by ring]
  exact (Valuation.map_add_le_max' (valuation L) _ _).trans
    (max_le (((valuation L).vle_iff_le.mp hy).trans hγL) hcL)

private lemma exists_mem_closedBall_in_extension
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (hL : IsSphericallyComplete (K := L)) (c γ : K → K)
    (hnest : ∀ i j, closedBall (c i) (γ i) ⊆ closedBall (c j) (γ j) ∨
      closedBall (c j) (γ j) ⊆ closedBall (c i) (γ i)) :
    ∃ x : L, ∀ j : K,
      valuation L (x - algebraMap K L (c j)) ≤ valuation L (algebraMap K L (γ j)) := by
  let ℱ : Set (Set L) :=
    {B | ∃ j : K, B = closedBall (algebraMap K L (c j)) (algebraMap K L (γ j))}
  obtain ⟨x, hx⟩ := nonempty_sInter_of_nested_closedBalls hL ℱ
    (by rintro B ⟨j, rfl⟩; exact ⟨_, _, rfl⟩) ⟨_, 0, rfl⟩ (by
      rintro B ⟨j, rfl⟩ C ⟨l, rfl⟩
      exact (hnest j l).imp closedBall_algebraMap_subset_of_closedBall_subset
        closedBall_algebraMap_subset_of_closedBall_subset)
  exact ⟨x, fun j ↦ (valuation L).vle_iff_le.mp (Set.mem_sInter.mp hx _ ⟨j, rfl⟩)⟩

/-- **Kuhlmann, Corollary 6.10** (spherical completeness, arbitrary-degree vs-defectless form):
if `(L|K, v)` is vs-defectless of arbitrary degree and `(L, v)` is spherically complete, then
`(K, v)` is spherically complete. -/
theorem isSphericallyComplete_of_isVsDefectless
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : IsVsDefectless K L) (hL : IsSphericallyComplete (K := L)) :
    IsSphericallyComplete (K := K) := by
  intro c γ _hne hnest
  obtain ⟨x, hx⟩ := exists_mem_closedBall_in_extension hL c γ hnest
  obtain ⟨a₀, ha₀⟩ := exists_proj_le_valuation_sub_of_isVsDefectless h x
  refine ⟨a₀, Set.mem_iInter.mpr fun j ↦ (valuation K).vle_iff_le.mpr ?_⟩
  rw [← (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le,
    mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
  exact (ha₀ (c j)).trans (hx j)

/-- **Kuhlmann, Corollary 6.10** (arbitrary-degree vs-defectless form): if `(L|K, v)` is
a vs-defectless extension of arbitrary degree and `(L, v)` is a maximal field, then `(K, v)`
is a maximal field. -/
theorem isMaximalField_of_isVsDefectless
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : IsVsDefectless K L) (hL : IsMaximalField L) :
    IsMaximalField K :=
  (isSphericallyComplete_of_isVsDefectless h hL.isSphericallyComplete).isMaximalField

/-- **Kuhlmann, Corollary 6.10** (arbitrary-degree vs-defectless form). -/
alias corollary6_10 := isMaximalField_of_isVsDefectless

/-- **Kuhlmann, Corollary 6.10** (spherical completeness, algebraic valuation-basis form): if
`(L|K, v)` is an algebraic extension in which every finite subextension admits a `K`-valuation
basis, and `(L, v)` is spherically complete, then `(K, v)` is spherically complete. -/
theorem isSphericallyComplete_of_forall_isValuationBasis
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : ∀ (E : IntermediateField K L), FiniteDimensional K E →
      letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
      haveI : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
      ∃ (n : ℕ) (b : Fin n → E), IsValuationBasis (K := K) b)
    (hL : IsSphericallyComplete (K := L)) :
    IsSphericallyComplete (K := K) := by
  intro c γ _hne hnest
  obtain ⟨x, hx⟩ := exists_mem_closedBall_in_extension hL c γ hnest
  let E : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)
  have : Finite ({x} : Set L) := (Set.finite_singleton x).to_subtype
  have : Algebra.IsAlgebraic K E :=
    ⟨fun y ↦ IntermediateField.isAlgebraic_iff.mpr (Algebra.IsAlgebraic.isAlgebraic (y : L))⟩
  have hE : FiniteDimensional K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
  obtain ⟨n, b, hb⟩ := h E hE
  let xE : E := ⟨x, IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)⟩
  obtain ⟨a₀, ha₀⟩ := exists_proj_le_valuation_sub (x := xE) hb.2.2
    (hb.2.1 ▸ Submodule.mem_top) (hb.2.1 ▸ Submodule.mem_top)
  refine ⟨a₀, Set.mem_iInter.mpr fun j ↦ ?_⟩
  change (a₀ - c j) ≤ᵥ γ j
  rw [(valuation K).vle_iff_le]
  have hmKE := mapValueGroupWithZero_strictMono (A := K) (B := E)
  have hmEL := mapValueGroupWithZero_strictMono (A := E) (B := L)
  rw [← hmKE.le_iff_le, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
  refine (ha₀ (c j)).trans ?_
  rw [← hmEL.le_iff_le, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
    map_sub, ← IsScalarTower.algebraMap_apply K E L, ← IsScalarTower.algebraMap_apply K E L]
  exact hx j

/-- **Kuhlmann, Corollary 6.10** (algebraic valuation-basis form): if `(L|K, v)` is an
algebraic extension in which every finite subextension admits a `K`-valuation basis, and
`(L, v)` is a maximal field, then `(K, v)` is a maximal field. -/
theorem corollary6_10_of_forall_isValuationBasis
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (h : ∀ (E : IntermediateField K L), FiniteDimensional K E →
      letI : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
      haveI : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
      ∃ (n : ℕ) (b : Fin n → E), IsValuationBasis (K := K) b)
    (hL : IsMaximalField L) :
    IsMaximalField K :=
  (isSphericallyComplete_of_forall_isValuationBasis h hL.isSphericallyComplete).isMaximalField

/-- **Kuhlmann, Corollary 6.10** and **Lemma 6.17** (arbitrary-degree algebraic defectless
form): if `(L|K, v)` is an algebraic extension in which every finite subextension `E/K` has
a unique extension of the valuation from `K` and is defectless (`IsDefectlessIn K E`), and
`(L, v)` is a maximal field, then `(K, v)` is a maximal field. -/
theorem corollary6_10_of_forall_isDefectlessIn
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (huniq : ∀ (E : IntermediateField K L), FiniteDimensional K E →
      Subsingleton (extensions K E))
    (hdef : ∀ (E : IntermediateField K L), FiniteDimensional K E →
      IsDefectlessIn K E)
    (hL : IsMaximalField L) :
    IsMaximalField K := by
  refine corollary6_10_of_forall_isValuationBasis (L := L) (fun E hE ↦ ?_) hL
  have : FiniteDimensional K E := hE
  let := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
  have : Subsingleton (extensions K E) := huniq E hE
  obtain ⟨b, hb⟩ := exists_isValuationBasis_of_isDefectlessIn_of_valuativeExtension (hdef E hE)
  exact ⟨Module.finrank K E, b, hb⟩

/-- **Kuhlmann, Corollary 6.10** and **Lemma 6.17** (henselian base, arbitrary-degree algebraic
defectless form): if `(K, v)` is henselian, `(L|K, v)` is an algebraic extension in which
every finite subextension `E/K` is defectless (`IsDefectlessIn K E`), and `(L, v)` is a
maximal field, then `(K, v)` is a maximal field. -/
theorem corollary6_10_of_isHenselian_of_forall_isDefectlessIn
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian K]
    (hdef : ∀ (E : IntermediateField K L), FiniteDimensional K E →
      IsDefectlessIn K E)
    (hL : IsMaximalField L) :
    IsMaximalField K :=
  corollary6_10_of_forall_isDefectlessIn (L := L)
    (fun E hE ↦ by have := hE; exact IsHenselian.subsingleton_extensions) hdef hL

end ValuativeRel
