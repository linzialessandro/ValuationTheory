/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_54Subfield
public import ValuationTheory.Tame.Corollary14_11
public import Mathlib.Order.Zorn

/-!
# The discretely valued field `K` of Kuhlmann, Example 14.54

This file completes the formalization of **Kuhlmann, §14.14, Example 14.54** (p. 389):
choosing a `p`-independent generating set `X` of `k((t))` over `k^p((t)).k`, picking
`x ∈ X`, and setting `K = k^p((t)).k(X \ {x})`.

## Main definitions and results

* `ValuativeRel.example14_54PIndep` : `p`-independence over `k^p((t)).k` inside `k((t))`.
* `ValuativeRel.exists_example14_54PBasis` : existence of a `p`-independent generating set
  `X` of `k((t))` over `k^p((t)).k` (by Zorn's lemma and the exchange lemma).
* `ValuativeRel.example14_54FieldK` : the subfield `K = k^p((t)).k(X \ {x}) ≤ k((t))`.
* `ValuativeRel.isPurelyInseparable_example14_54` : `k((t)) / K` is purely inseparable.
* `ValuativeRel.finrank_example14_54` : `[k((t)) : K] = p`.
* `ValuativeRel.isDenseIn_example14_54` : `K` is dense in `k((t))`.
* `ValuativeRel.isImmediate_example14_54` : `k((t)) / K` is immediate.
* `ValuativeRel.isDiscrete_example14_54` : `K` is discretely valued.
* `ValuativeRel.completeSpace_laurentSeries_example14_54` and
  `ValuativeRel.isMaximalField_laurentSeries_example14_54` : `k((t))` is complete (hence the
  completion of `K`) and maximally valued.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Example 14.54, p. 389.
-/

@[expose] public section

open scoped ValuativeRel WithZero LaurentSeries

universe u

namespace ValuativeRel

/-- A subset `S` of `k((t))` is `p`-independent over `k^p((t)).k` if no element `x ∈ S` lies
in the subfield generated over `k^p((t)).k` by `S \ {x}`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
def example14_54PIndep (p : ℕ) [Fact p.Prime]
    (S : Set (LaurentSeries (example14_54CoeffField p))) : Prop :=
  ∀ x ∈ S,
    x ∉ IntermediateField.adjoin (example14_54BaseSub (example14_54CoeffField p) p) (S \ {x})

private lemma example14_54_finrank_adjoin_of_pow_mem {F E : Type*} [Field F] [Field E]
    [Algebra F E] (p : ℕ) [Fact p.Prime] [CharP E p] {x : E}
    (hx_pow : ∃ a : F, algebraMap F E a = x ^ p) (hx : ∀ a : F, algebraMap F E a ≠ x) :
    Module.finrank F (IntermediateField.adjoin F ({x} : Set E)) = p := by
  have : CharP (Polynomial E) p :=
    charP_of_injective_algebraMap
      (Polynomial.C_injective : Function.Injective (algebraMap E (Polynomial E))) p
  obtain ⟨a, ha⟩ := hx_pow
  let f : Polynomial F := Polynomial.X ^ p - Polynomial.C a
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have hf_eval : Polynomial.aeval x f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha]
    exact sub_self _
  have hx_int : IsIntegral F x := ⟨f, hf_monic, hf_eval⟩
  have hdvd : minpoly F x ∣ f := minpoly.dvd F x hf_eval
  have hf_map : f.map (algebraMap F E) = (Polynomial.X - Polynomial.C x) ^ p := by
    dsimp only [f]
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      ← Polynomial.C_pow, ha]
  obtain ⟨q, hq⟩ := hdvd
  have hdvd_map : (minpoly F x).map (algebraMap F E) ∣ (Polynomial.X - Polynomial.C x) ^ p :=
    ⟨q.map (algebraMap F E), by rw [← hf_map, hq, Polynomial.map_mul]⟩
  have hprime : Prime (Polynomial.X - Polynomial.C x : Polynomial E) :=
    Polynomial.prime_of_degree_eq_one (Polynomial.degree_X_sub_C x)
  obtain ⟨d, hd_le, hassoc⟩ := (dvd_prime_pow hprime p).mp hdvd_map
  have hmap_eq : (minpoly F x).map (algebraMap F E) = (Polynomial.X - Polynomial.C x) ^ d :=
    Polynomial.eq_of_monic_of_associated
      ((minpoly.monic hx_int).map _) ((Polynomial.monic_X_sub_C x).pow d) hassoc
  have hd_eq : (minpoly F x).natDegree = d := by
    have h1 := congrArg Polynomial.natDegree hmap_eq
    rw [Polynomial.natDegree_map, (Polynomial.monic_X_sub_C x).natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one] at h1
    exact h1
  have hd_pos : 0 < d := hd_eq ▸ (minpoly.irreducible hx_int).natDegree_pos
  have hd_eq_p : d = p := by
    by_contra hne
    have hd_lt : d < p := lt_of_le_of_ne hd_le hne
    have hnc : (Polynomial.X - Polynomial.C x : Polynomial E).nextCoeff = -x := by
      rw [Polynomial.nextCoeff, Polynomial.natDegree_X_sub_C]; simp
    have hcoeff : algebraMap F E (minpoly F x).nextCoeff = -((d : E) * x) := by
      have h1 := congrArg Polynomial.nextCoeff hmap_eq
      rw [Polynomial.nextCoeff_map_eq, (Polynomial.monic_X_sub_C x).nextCoeff_pow,
        hnc, nsmul_eq_mul] at h1
      exact h1.trans (mul_neg (d : E) x)
    have hd_ne : (d : E) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff E p d] at h
      exact (Nat.le_of_dvd hd_pos h).not_gt hd_lt
    have hx_eq : algebraMap F E ((d : F)⁻¹ * -(minpoly F x).nextCoeff) = x := by
      rw [map_mul, map_inv₀, map_natCast, map_neg, hcoeff, neg_neg, inv_mul_cancel_left₀ hd_ne]
    exact hx _ hx_eq
  rw [IntermediateField.adjoin.finrank hx_int, hd_eq, hd_eq_p]

private lemma example14_54_finrank_adjoin_eq_prime (p : ℕ) [Fact p.Prime]
    (M : IntermediateField (example14_54BaseSub (example14_54CoeffField p) p)
      (LaurentSeries (example14_54CoeffField p)))
    {x : LaurentSeries (example14_54CoeffField p)} (hx : x ∉ M) :
    Module.finrank M
      (IntermediateField.adjoin M ({x} : Set (LaurentSeries (example14_54CoeffField p)))) = p :=
  example14_54_finrank_adjoin_of_pow_mem p
    ⟨⟨x ^ p, M.algebraMap_mem
      ⟨x ^ p, (example14_54BaseSub (example14_54CoeffField p) p).algebraMap_mem
        ⟨x ^ p, mem_pthPowers.mpr ⟨x, rfl⟩⟩⟩⟩, rfl⟩
    (fun a ha ↦ hx (by rw [← ha]; exact a.2))

private lemma example14_54_exchange (p : ℕ) [Fact p.Prime]
    (M : IntermediateField (example14_54BaseSub (example14_54CoeffField p) p)
      (LaurentSeries (example14_54CoeffField p)))
    {x y : LaurentSeries (example14_54CoeffField p)} (hx : x ∉ M) (hy : y ∉ M)
    (hyx : y ∈ IntermediateField.adjoin M
      ({x} : Set (LaurentSeries (example14_54CoeffField p)))) :
    x ∈ IntermediateField.adjoin M ({y} : Set (LaurentSeries (example14_54CoeffField p))) := by
  let L := LaurentSeries (example14_54CoeffField p)
  let F₀ := example14_54BaseSub (example14_54CoeffField p) p
  let Mx := IntermediateField.adjoin M ({x} : Set L)
  let My := IntermediateField.adjoin M ({y} : Set L)
  have hle : My ≤ Mx := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyx)
  have hfinx : Module.finrank M Mx = p := example14_54_finrank_adjoin_eq_prime p M hx
  have hfiny : Module.finrank M My = p := example14_54_finrank_adjoin_eq_prime p M hy
  have hx_pow : x ^ p ∈ M :=
    M.algebraMap_mem ⟨x ^ p, F₀.algebraMap_mem ⟨x ^ p, mem_pthPowers.mpr ⟨x, rfl⟩⟩⟩
  have hx_int : IsIntegral M x :=
    ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, hx_pow⟩,
      Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact sub_self _⟩
  have : FiniteDimensional M Mx.toSubalgebra := IntermediateField.adjoin.finiteDimensional hx_int
  have heq : My.toSubalgebra = Mx.toSubalgebra :=
    Subalgebra.eq_of_le_of_finrank_eq hle (hfiny.trans hfinx.symm)
  have hmem : x ∈ Mx.toSubalgebra := IntermediateField.mem_adjoin_simple_self M x
  rw [← heq] at hmem
  exact hmem

/-- There exists a `p`-independent generating set `X` of `k((t))` over `k^p((t)).k`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem exists_example14_54PBasis (p : ℕ) [Fact p.Prime] :
    ∃ X : Set (LaurentSeries (example14_54CoeffField p)),
      example14_54PIndep p X ∧
      IntermediateField.adjoin (example14_54BaseSub (example14_54CoeffField p) p) X = ⊤ := by
  classical
  let L := LaurentSeries (example14_54CoeffField p)
  let F₀ := example14_54BaseSub (example14_54CoeffField p) p
  have hzorn : ∃ X, Maximal (· ∈ {S : Set L | example14_54PIndep p S}) X :=
    zorn_subset {S : Set L | example14_54PIndep p S} fun C hC hchain ↦ by
      refine ⟨⋃₀ C, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      intro x hx hx_mem
      obtain ⟨T, hT_sub, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx_mem
      obtain ⟨S₀, hS₀C, hxS₀⟩ := Set.mem_sUnion.mp hx
      have hfin : ∀ (U : Finset L), (U : Set L) ⊆ ⋃₀ C → ∃ S ∈ C, x ∈ S ∧ (U : Set L) ⊆ S := by
        intro U
        induction U using Finset.induction_on with
        | empty => exact fun _ ↦ ⟨S₀, hS₀C, hxS₀, by simp⟩
        | @insert a U _ ih =>
          intro hU
          obtain ⟨S₁, hS₁C, hxS₁, hUS₁⟩ :=
            ih ((Finset.coe_subset.mpr (Finset.subset_insert a U)).trans hU)
          obtain ⟨S₂, hS₂C, haS₂⟩ :=
            Set.mem_sUnion.mp (hU (Finset.mem_coe.mpr (Finset.mem_insert_self a U)))
          obtain rfl | hne := eq_or_ne S₁ S₂
          · exact ⟨S₁, hS₁C, hxS₁, by rw [Finset.coe_insert]; exact Set.insert_subset haS₂ hUS₁⟩
          · rcases hchain hS₁C hS₂C hne with hle | hle
            · exact ⟨S₂, hS₂C, hle hxS₁,
                by rw [Finset.coe_insert]; exact Set.insert_subset haS₂ (hUS₁.trans hle)⟩
            · exact ⟨S₁, hS₁C, hxS₁,
                by rw [Finset.coe_insert]; exact Set.insert_subset (hle haS₂) hUS₁⟩
      obtain ⟨S, hSC, hxS, hTS⟩ := hfin T (hT_sub.trans Set.sdiff_subset)
      have hT_diff : (T : Set L) ⊆ S \ {x} := fun z hz ↦ ⟨hTS hz, (hT_sub hz).2⟩
      exact hC hSC x hxS (IntermediateField.adjoin.mono F₀ (T : Set L) (S \ {x}) hT_diff hxT)
  obtain ⟨X, hX_indep, hX_max⟩ := hzorn
  refine ⟨X, hX_indep, ?_⟩
  rw [eq_top_iff]
  intro y _
  by_contra hy
  have hins : example14_54PIndep p (insert y X) := by
    intro x hx hx_mem
    rcases Set.mem_insert_iff.mp hx with rfl | hxX
    · exact hy (IntermediateField.adjoin.mono F₀ (insert x X \ {x}) X
        (fun z hz ↦ (Set.mem_insert_iff.mp hz.1).resolve_left hz.2) hx_mem)
    · let M : IntermediateField F₀ L := IntermediateField.adjoin F₀ (X \ {x})
      have hxM : x ∉ M := hX_indep x hxX
      have hyM : y ∉ M := fun h ↦
        hy (IntermediateField.adjoin.mono F₀ (X \ {x}) X Set.sdiff_subset h)
      have hsub : insert y X \ {x} ⊆ (X \ {x}) ∪ {y} := fun z hz ↦
        (Set.mem_insert_iff.mp hz.1).elim (fun hzy ↦ Or.inr hzy) (fun hzX ↦ Or.inl ⟨hzX, hz.2⟩)
      have hxMy : x ∈ IntermediateField.adjoin M ({y} : Set L) := by
        rw [← IntermediateField.mem_restrictScalars F₀,
          show (IntermediateField.adjoin M ({y} : Set L)).restrictScalars F₀ =
            IntermediateField.adjoin F₀ ((X \ {x}) ∪ {y}) from
            IntermediateField.adjoin_adjoin_left F₀ (X \ {x}) {y}]
        exact IntermediateField.adjoin.mono F₀ _ _ hsub hx_mem
      have hyMx : y ∈ IntermediateField.adjoin M ({x} : Set L) :=
        example14_54_exchange p M hyM hxM hxMy
      rw [← IntermediateField.mem_restrictScalars F₀,
        show (IntermediateField.adjoin M ({x} : Set L)).restrictScalars F₀ =
          IntermediateField.adjoin F₀ ((X \ {x}) ∪ {x}) from
          IntermediateField.adjoin_adjoin_left F₀ (X \ {x}) {x}] at hyMx
      exact hy (IntermediateField.adjoin.mono F₀ _ _
        (Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr hxX)) hyMx)
  have hyX : y ∈ X := hX_max hins (Set.subset_insert y X) (Set.mem_insert y X)
  exact hy (IntermediateField.subset_adjoin F₀ X hyX)

/-- A `p`-independent generating set `X` of `k((t))` over `k^p((t)).k`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
noncomputable def example14_54PBasis (p : ℕ) [Fact p.Prime] :
    Set (LaurentSeries (example14_54CoeffField p)) :=
  (exists_example14_54PBasis p).choose

/-- The `p`-basis `X` of `k((t))` over `k^p((t)).k` is nonempty
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem example14_54PBasis_nonempty (p : ℕ) [Fact p.Prime] :
    (example14_54PBasis p).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have htop : IntermediateField.adjoin
      (example14_54BaseSub (example14_54CoeffField p) p) (example14_54PBasis p) = ⊤ :=
    (exists_example14_54PBasis p).choose_spec.2
  rw [hemp, IntermediateField.adjoin_empty] at htop
  apply example14_54BaseSub_ne_top p
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ (⊥ : IntermediateField (example14_54BaseSub (example14_54CoeffField p) p)
      (LaurentSeries (example14_54CoeffField p))) := by
    rw [htop]; trivial
  obtain ⟨⟨z, hz⟩, rfl⟩ := IntermediateField.mem_bot.mp hy
  exact hz

/-- A chosen element `x` of the `p`-basis `X` of `k((t))` over `k^p((t)).k`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
noncomputable def example14_54Elem (p : ℕ) [Fact p.Prime] :
    LaurentSeries (example14_54CoeffField p) :=
  (example14_54PBasis_nonempty p).choose

/-- The subfield `K = k^p((t)).k(X \ {x}) ≤ k((t))`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
noncomputable def example14_54FieldK (p : ℕ) [Fact p.Prime] :
    IntermediateField (example14_54BaseSub (example14_54CoeffField p) p)
      (LaurentSeries (example14_54CoeffField p)) :=
  IntermediateField.adjoin (example14_54BaseSub (example14_54CoeffField p) p)
    (example14_54PBasis p \ {example14_54Elem p})

/-- `k((t)) / K` is purely inseparable (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isPurelyInseparable_example14_54 (p : ℕ) [Fact p.Prime] :
    IsPurelyInseparable (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)) := by
  let F₀ := example14_54BaseSub (example14_54CoeffField p) p
  let K := example14_54FieldK p
  have : ExpChar F₀ p := expChar_of_injective_algebraMap
    (algebraMap (pthPowers (LaurentSeries (example14_54CoeffField p)) p) F₀).injective p
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap F₀ K).injective p
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro y
  refine ⟨1, ⟨y ^ p,
    K.algebraMap_mem ⟨y ^ p, F₀.algebraMap_mem ⟨y ^ p, mem_pthPowers.mpr ⟨y, rfl⟩⟩⟩⟩, ?_⟩
  rw [pow_one]; rfl

/-- `[k((t)) : K] = p` (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem finrank_example14_54 (p : ℕ) [Fact p.Prime] :
    Module.finrank (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)) = p := by
  let L := LaurentSeries (example14_54CoeffField p)
  let F₀ := example14_54BaseSub (example14_54CoeffField p) p
  let X := example14_54PBasis p
  let x := example14_54Elem p
  let K := example14_54FieldK p
  have hxX : x ∈ X := (example14_54PBasis_nonempty p).choose_spec
  have hxK : x ∉ K := (exists_example14_54PBasis p).choose_spec.1 x hxX
  have htop : IntermediateField.adjoin K ({x} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← IntermediateField.mem_restrictScalars F₀,
      show (IntermediateField.adjoin K ({x} : Set L)).restrictScalars F₀ =
        IntermediateField.adjoin F₀ ((X \ {x}) ∪ {x}) from
        IntermediateField.adjoin_adjoin_left F₀ (X \ {x}) {x},
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxX)]
    have hXtop : IntermediateField.adjoin F₀ X = ⊤ :=
      (exists_example14_54PBasis p).choose_spec.2
    rw [hXtop]; trivial
  have hfin := example14_54_finrank_adjoin_eq_prime p K hxK
  rw [htop] at hfin
  have htop_fin : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  exact htop_fin.symm.trans hfin

private lemma example14_54_isDenseIn_of_baseSub_le (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p]
    (K : IntermediateField (example14_54BaseSub k p) (LaurentSeries k)) :
    letI := laurentSeriesValuativeRel k
    letI := ValuativeRel.comap (algebraMap K (LaurentSeries k))
    haveI : ValuativeExtension K (LaurentSeries k) := ValuativeExtension.of_comap _ _
    IsDenseIn K (LaurentSeries k) := by
  let L := LaurentSeries k
  let F₀ := example14_54BaseSub k p
  let := laurentSeriesValuativeRel k
  let := ValuativeRel.comap (algebraMap F₀ L)
  let := ValuativeRel.comap (algebraMap K L)
  have : ValuativeExtension F₀ L := ValuativeExtension.of_comap _ _
  have : ValuativeExtension K L := ValuativeExtension.of_comap _ _
  have hdense := isDenseIn_baseSub_laurentSeries k p
  have himm := isImmediate_laurentSeries_over_baseSub k p
  intro f γ
  obtain ⟨γ₀, hγ₀⟩ := himm.1
    (ValuativeExtension.mapValueGroupWithZero K L (γ : ValueGroupWithZero K))
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hγ₀
    have hpos : (0 : ValueGroupWithZero L) <
        ValuativeExtension.mapValueGroupWithZero K L (γ : ValueGroupWithZero K) := by
      simpa [map_zero] using ValuativeExtension.mapValueGroupWithZero_strictMono
        (A := K) (B := L) (zero_lt_iff.mpr γ.ne_zero)
    exact hpos.ne hγ₀
  obtain ⟨a, ha⟩ := hdense f (Units.mk0 γ₀ hγ₀_ne)
  refine ⟨algebraMap F₀ K a, ?_⟩
  simpa [hγ₀] using ha

/-- `K` is dense in `k((t))` (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isDenseIn_example14_54 (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (example14_54CoeffField p)
    letI := ValuativeRel.comap
      (algebraMap (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)))
    haveI : ValuativeExtension (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)) :=
      ValuativeExtension.of_comap _ _
    IsDenseIn (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)) :=
  example14_54_isDenseIn_of_baseSub_le (example14_54CoeffField p) p (example14_54FieldK p)

private lemma example14_54_isImmediate_of_baseSub_le (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p]
    (K : IntermediateField (example14_54BaseSub k p) (LaurentSeries k)) :
    letI := laurentSeriesValuativeRel k
    letI := ValuativeRel.comap (algebraMap K (LaurentSeries k))
    haveI : ValuativeExtension K (LaurentSeries k) := ValuativeExtension.of_comap _ _
    ValuativeExtension.IsImmediate K (LaurentSeries k) := by
  let L := LaurentSeries k
  let F₀ := example14_54BaseSub k p
  let := laurentSeriesValuativeRel k
  let := ValuativeRel.comap (algebraMap F₀ L)
  let := ValuativeRel.comap (algebraMap K L)
  have : ValuativeExtension F₀ L := ValuativeExtension.of_comap _ _
  have : ValuativeExtension K L := ValuativeExtension.of_comap _ _
  have : ValuativeExtension F₀ K :=
    ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
  have himm := isImmediate_laurentSeries_over_baseSub k p
  refine ⟨?_, ?_⟩
  · intro γ
    obtain ⟨γ₀, hγ₀⟩ := himm.1 γ
    refine ⟨ValuativeExtension.mapValueGroupWithZero F₀ K γ₀, ?_⟩
    exact (congrArg (fun f : _ →*₀ _ ↦ f γ₀)
      (ValuativeExtension.mapValueGroupWithZero_comp (K := F₀) (F := K) (L := L))).trans hγ₀
  · intro y
    obtain ⟨r₀, hr₀⟩ := himm.2 y
    refine ⟨algebraMap 𝓀[F₀] 𝓀[K] r₀, ?_⟩
    exact (IsScalarTower.algebraMap_apply 𝓀[F₀] 𝓀[K] 𝓀[L] r₀).symm.trans hr₀

/-- `k((t)) / K` is immediate (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isImmediate_example14_54 (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (example14_54CoeffField p)
    letI := ValuativeRel.comap
      (algebraMap (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)))
    haveI : ValuativeExtension (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)) :=
      ValuativeExtension.of_comap _ _
    ValuativeExtension.IsImmediate (example14_54FieldK p)
      (LaurentSeries (example14_54CoeffField p)) :=
  example14_54_isImmediate_of_baseSub_le (example14_54CoeffField p) p (example14_54FieldK p)

/-- `K` is discretely valued (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isDiscrete_example14_54 (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (example14_54CoeffField p)
    letI := ValuativeRel.comap
      (algebraMap (example14_54FieldK p) (LaurentSeries (example14_54CoeffField p)))
    IsDiscrete (example14_54FieldK p) := by
  let k := example14_54CoeffField p
  let L := LaurentSeries k
  let K := example14_54FieldK p
  let := laurentSeriesValuativeRel k
  let := ValuativeRel.comap (algebraMap K L)
  have := laurentSeriesValuation_compatible k
  let vK : Valuation K ℤᵐ⁰ := (Valued.v : Valuation L ℤᵐ⁰).comap (algebraMap K L)
  have : vK.Compatible := ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff]
    exact Valuation.vle_iff_le (v := (Valued.v : Valuation L ℤᵐ⁰))⟩
  exact IsDiscrete.of_compatible_withZeroMulInt vK

/-- `k((t))` is complete for the `t`-adic valuation (hence is the completion of `K`)
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem completeSpace_laurentSeries_example14_54 (p : ℕ) [Fact p.Prime] :
    CompleteSpace (LaurentSeries (example14_54CoeffField p)) :=
  inferInstance

/-- `k((t))` is maximally valued (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isMaximalField_laurentSeries_example14_54 (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (example14_54CoeffField p)
    IsMaximalField (LaurentSeries (example14_54CoeffField p)) :=
  isMaximalField_laurentSeries (example14_54CoeffField p)

end ValuativeRel
