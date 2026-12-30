/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma13_40
public import ValuationTheory.Tame.Lemma13_48
public import ValuationTheory.Tame.StandardValuationTranscendence
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Valuation transcendence bases inside tame and separably tame fields

This file formalizes **Kuhlmann, §13.9, Corollary 13.42** and **§13.10, Corollary 13.50**:
for every valued field extension `(L | K, v)` with `(L, v)` a tame (resp. separably tame) field,
there exists a tame (resp. separably tame) intermediate field `L₀` such that `(L₀ | K, v)`
admits a standard valuation transcendence basis and `(L | L₀, v)` is immediate.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Corollary 13.42, and
  §13.10, Corollary 13.50.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-- The relative algebraic closure of an intermediate field `E` of `L / K` inside `L`. -/
private def relAlgClosure {K L : Type u} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) : IntermediateField K L where
  carrier := { x : L | IsAlgebraic E x }
  zero_mem' := isIntegral_zero.isAlgebraic
  one_mem' := isIntegral_one.isAlgebraic
  add_mem' hx hy := (hx.isIntegral.add hy.isIntegral).isAlgebraic
  mul_mem' hx hy := (hx.isIntegral.mul hy.isIntegral).isAlgebraic
  algebraMap_mem' c := by
    change IsAlgebraic E (algebraMap K L c)
    rw [IsScalarTower.algebraMap_apply K E L c]
    exact isAlgebraic_algebraMap (algebraMap K E c)
  inv_mem' x hx := by
    have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
    have hxinv : x⁻¹ ∈ E⟮x⟯ := inv_mem (mem_adjoin_simple_self E x)
    exact ((IsIntegral.of_finite E (⟨x⁻¹, hxinv⟩ : E⟮x⟯)).map E⟮x⟯.val).isAlgebraic

/-- By Zorn's lemma, there exists a maximal subset `T₁ ⊆ L` whose values are rationally
independent over `vK`. Maximality implies that the value group of `L` is torsion over the
value group of `K(T₁)`. -/
private lemma exists_maximal_valuesRationallyIndependent {K L : Type u} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ∃ T₁ : Set L,
      ValuesRationallyIndependent K (fun a : T₁ ↦ (a : L)) ∧
      ∀ a : L, a ≠ 0 →
        ∃ (n : ℕ), n ≠ 0 ∧ ∃ b ∈ IntermediateField.adjoin K T₁,
          b ≠ 0 ∧ valuation L (a ^ n) = valuation L b := by
  classical
  let S : Set (Set L) := { s | ValuesRationallyIndependent K (fun a : s ↦ (a : L)) }
  obtain ⟨T₁, hT₁_max⟩ := zorn_subset S fun c hc hchain ↦ by
    refine ⟨⋃₀ c, fun n hn ↦ ?_, fun _ ↦ Set.subset_sUnion_of_mem⟩
    by_cases hne : n.support.Nonempty
    · have hex : ∀ t : Finset (⋃₀ c), t.Nonempty → ∃ s ∈ c, ∀ a ∈ t, (a : L) ∈ s := by
        intro t
        induction t using Finset.induction_on with
        | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
        | insert a t _ ih =>
          intro _
          obtain ⟨sa, hsa, ha_mem⟩ := a.2
          rcases t.eq_empty_or_nonempty with rfl | ht
          · exact ⟨sa, hsa, fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact ha_mem⟩
          · obtain ⟨st, hst, ht_mem⟩ := ih ht
            obtain rfl | hne_s := eq_or_ne sa st
            · exact ⟨sa, hsa, fun b hb ↦
                (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ ha_mem) (ht_mem b)⟩
            · rcases hchain hsa hst hne_s with hle | hle
              · exact ⟨st, hst, fun b hb ↦
                  (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hle ha_mem) (ht_mem b)⟩
              · exact ⟨sa, hsa, fun b hb ↦
                  (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ ha_mem) fun h ↦ hle (ht_mem b h)⟩
      obtain ⟨s, hs_mem, hsupp⟩ := hex n.support hne
      let ι : s → (⋃₀ c) := Set.inclusion (Set.subset_sUnion_of_mem hs_mem)
      have hι : Function.Injective ι := Set.inclusion_injective _
      let n' : s →₀ ℤ := n.comapDomain ι hι.injOn
      have hmap : n'.mapDomain ι = n :=
        Finsupp.mapDomain_comapDomain ι hι n fun a ha ↦ ⟨⟨a.1, hsupp a ha⟩, Subtype.ext rfl⟩
      have hprod : (n'.prod fun a k ↦ valuation L (a : L) ^ k) =
          (n.prod fun a k ↦ valuation L (a : L) ^ k) := by
        rw [← hmap, Finsupp.prod_mapDomain_index_inj hι]
      have hn' : n' = 0 := hc hs_mem n' (hprod.symm ▸ hn)
      rw [← hmap, hn', Finsupp.mapDomain_zero]
    · exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hT₁ : ValuesRationallyIndependent K (fun a : T₁ ↦ (a : L)) := hT₁_max.1
  refine ⟨T₁, hT₁, fun a ha ↦ ?_⟩
  by_cases haT : a ∈ T₁
  · exact ⟨1, one_ne_zero, a, subset_adjoin K T₁ haT, ha, by rw [pow_one]⟩
  · have hnotS : insert a T₁ ∉ S := fun hmem ↦
      haT (hT₁_max.2 hmem (Set.subset_insert a T₁) (Set.mem_insert a T₁))
    simp only [S, Set.mem_ofPred_eq, ValuesRationallyIndependent, not_forall] at hnotS
    obtain ⟨m, ⟨γ, hγ⟩, hm0⟩ := hnotS
    let a₀ : (insert a T₁ : Set L) := ⟨a, Set.mem_insert a T₁⟩
    have hma₀ : m a₀ ≠ 0 := by
      intro h0
      let ι : T₁ → (insert a T₁ : Set L) := Set.inclusion (Set.subset_insert a T₁)
      have hι : Function.Injective ι := Set.inclusion_injective _
      have hsupp : ∀ x ∈ m.support, x ∈ Set.range ι := fun x hx ↦ by
        have hne : x ≠ a₀ := fun heq ↦ Finsupp.mem_support_iff.mp hx (heq ▸ h0)
        have hxT : (x : L) ∈ T₁ :=
          (Set.mem_insert_iff.mp x.2).resolve_left fun heq ↦ hne (Subtype.ext heq)
        exact ⟨⟨x.1, hxT⟩, Subtype.ext rfl⟩
      let m' : T₁ →₀ ℤ := m.comapDomain ι hι.injOn
      have hmap : m'.mapDomain ι = m := Finsupp.mapDomain_comapDomain ι hι m hsupp
      have hprod : (m'.prod fun x k ↦ valuation L (x : L) ^ k) =
          (m.prod fun x k ↦ valuation L (x : L) ^ k) := by
        rw [← hmap, Finsupp.prod_mapDomain_index_inj hι]
      have hm' : m' = 0 := hT₁ m' ⟨γ, hγ.trans hprod.symm⟩
      exact hm0 (by rw [← hmap, hm', Finsupp.mapDomain_zero])
    obtain ⟨c, rfl⟩ := valuation_surjective (K := K) γ
    rw [mapValueGroupWithZero_valuation] at hγ
    have hx_ne : ∀ x : (insert a T₁ : Set L), (x : L) ≠ 0 := fun x ↦
      (Set.mem_insert_iff.mp x.2).elim (fun h ↦ by rwa [h]) fun h ↦ hT₁.ne_zero ⟨x.1, h⟩
    have hc : c ≠ 0 := fun hc0 ↦ by
      have hprod0 : (m.prod fun x k ↦ valuation L (x : L) ^ k) = 0 := by
        rw [← hγ, hc0, map_zero, map_zero]
      obtain ⟨x, _, hx0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      exact zpow_ne_zero (m x) ((valuation L).ne_zero_iff.mpr (hx_ne x)) hx0
    have ha₀_supp : a₀ ∈ m.support := Finsupp.mem_support_iff.mpr hma₀
    let p : L := ∏ x ∈ m.support.erase a₀, (x : L) ^ m x
    have hp_mem : p ∈ IntermediateField.adjoin K T₁ :=
      prod_mem fun x hx ↦ zpow_mem (subset_adjoin K T₁ <|
        (Set.mem_insert_iff.mp x.2).resolve_left fun heq ↦
          Finset.ne_of_mem_erase hx (Subtype.ext heq)) (m x)
    have hp_ne : p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ zpow_ne_zero (m x) (hx_ne x)
    have hval_eq : valuation L a ^ m a₀ * valuation L p = valuation L (algebraMap K L c) := by
      rw [hγ]
      change valuation L (a₀ : L) ^ m a₀ * valuation L p =
        ∏ x ∈ m.support, valuation L (x : L) ^ m x
      rw [show valuation L p = ∏ x ∈ m.support.erase a₀, valuation L (x : L) ^ m x by
        simp only [p, map_prod, map_zpow₀]]
      exact Finset.mul_prod_erase m.support (fun x ↦ valuation L (x : L) ^ m x) ha₀_supp
    let d : L := algebraMap K L c * p⁻¹
    have hd_mem : d ∈ IntermediateField.adjoin K T₁ :=
      mul_mem (IntermediateField.algebraMap_mem _ c) (inv_mem hp_mem)
    have hd_ne : d ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc) (inv_ne_zero hp_ne)
    have hval_zpow : valuation L a ^ m a₀ = valuation L d := by
      rw [map_mul, map_inv₀, ← hval_eq,
        mul_inv_cancel_right₀ ((valuation L).ne_zero_iff.mpr hp_ne)]
    let n : ℕ := (m a₀).natAbs
    have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hma₀
    rcases Int.natAbs_eq (m a₀) with hmn | hmn
    · refine ⟨n, hn, d, hd_mem, hd_ne, ?_⟩
      rw [map_pow, ← zpow_natCast, ← hmn, hval_zpow]
    · refine ⟨n, hn, d⁻¹, inv_mem hd_mem, inv_ne_zero hd_ne, ?_⟩
      rw [map_inv₀, ← hval_zpow, hmn, zpow_neg, inv_inv, zpow_natCast, map_pow]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Shared construction for Corollaries 13.42 and 13.50: builds a relatively algebraically closed
intermediate field `L₀` of `L / K` admitting a standard valuation transcendence basis over `K`,
such that `𝓀[L] / 𝓀[L₀]` is algebraic and `vL / vL₀` is torsion. -/
private lemma exists_relAlgClosed_stdBasis {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ∃ (L₀ : IntermediateField K L),
      letI : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
      letI : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
      letI : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
      (∀ x : L, IsAlgebraic L₀ x → x ∈ Set.range (algebraMap L₀ L)) ∧
      Algebra.IsAlgebraic 𝓀[L₀] 𝓀[L] ∧
      (∀ a : L, a ≠ 0 → ∃ (n : ℕ), n ≠ 0 ∧ ∃ b : L₀, b ≠ 0 ∧
        valuation L (a ^ n) = valuation L (algebraMap L₀ L b)) ∧
      ∃ (S₁ S₂ : Set L₀),
        IsStandardValuationTranscendenceBasis K (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀)) :=
by
  obtain ⟨T₂, hT₂⟩ := exists_isTranscendenceBasis 𝓀[K] 𝓀[L]
  choose o ho using fun α : T₂ ↦ IsLocalRing.residue_surjective (α : 𝓀[L])
  let y : T₂ → L := fun α ↦ (o α : L)
  have hy_val : ∀ α : T₂, valuation L (y α) = 1 := fun α ↦ by
    have hunit : IsUnit (o α) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [ho α]; exact hT₂.1.ne_zero α)
    exact (Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mp hunit
  obtain ⟨T₁, hT₁, hT₁_tors⟩ := exists_maximal_valuesRationallyIndependent (K := K) (L := L)
  let E : IntermediateField K L := IntermediateField.adjoin K (T₁ ∪ Set.range y)
  let L₀ : IntermediateField K L := relAlgClosure E
  let : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
  let : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
  let : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
  have hEL₀ : E ≤ L₀ := fun x hx ↦ isAlgebraic_algebraMap (⟨x, hx⟩ : E)
  let : Algebra E L₀ := (inclusion hEL₀).toRingHom.toAlgebra
  have : IsScalarTower E L₀ L := .of_algebraMap_eq fun _ ↦ rfl
  have hE_alg_L₀ : Algebra.IsAlgebraic E L₀ :=
    ⟨fun x ↦ ((isIntegral_algHom_iff (IsScalarTower.toAlgHom E L₀ L)
      (algebraMap L₀ L).injective).mp x.2.isIntegral).isAlgebraic⟩
  have : Algebra.IsIntegral E L₀ := ⟨fun x ↦ (hE_alg_L₀.isAlgebraic x).isIntegral⟩
  have hrel : ∀ x : L, IsAlgebraic L₀ x → x ∈ Set.range (algebraMap L₀ L) := fun x hx ↦
    ⟨⟨x, (isIntegral_trans (R := E) (A := L₀) x hx.isIntegral).isAlgebraic⟩, rfl⟩
  have : IsScalarTower 𝓀[K] 𝓀[L₀] 𝓀[L] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := K) (B := L₀) (C := L)]; rfl
  have hresAlg : Algebra.IsAlgebraic 𝓀[L₀] 𝓀[L] := by
    refine hT₂.isAlgebraic_iff.mpr fun α ↦ ?_
    let y₀ : L₀ := ⟨y α, hEL₀ (subset_adjoin K _ (Or.inr ⟨α, rfl⟩))⟩
    have hy₀_val : valuation L₀ y₀ = 1 :=
      (mapValueGroupWithZero_strictMono (A := L₀) (B := L)).injective <| by
        rw [mapValueGroupWithZero_valuation, map_one]; exact hy_val α
    let o₀ : 𝒪[L₀] := ⟨y₀, hy₀_val.le⟩
    have hmap : algebraMap 𝓀[L₀] 𝓀[L] (IsLocalRing.residue 𝒪[L₀] o₀) = (α : 𝓀[L]) := by
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      have ho_eq : algebraMap 𝒪[L₀] 𝒪[L] o₀ = o α := Subtype.ext rfl
      rw [ho_eq, ho α]
    rw [← hmap]
    exact isAlgebraic_algebraMap _
  have htors : ∀ a : L, a ≠ 0 → ∃ (n : ℕ), n ≠ 0 ∧ ∃ b : L₀, b ≠ 0 ∧
      valuation L (a ^ n) = valuation L (algebraMap L₀ L b) := fun a ha ↦ by
    obtain ⟨n, hn, b, hb_mem, hb_ne, hval⟩ := hT₁_tors a ha
    have hbL₀ : b ∈ L₀ :=
      hEL₀ (adjoin_le_iff.mpr (Set.subset_union_left.trans (subset_adjoin K _)) hb_mem)
    exact ⟨n, hn, ⟨b, hbL₀⟩, fun h0 ↦ hb_ne (congrArg Subtype.val h0), hval⟩
  let S₁ : Set L₀ := { x : L₀ | (x : L) ∈ T₁ }
  let S₂ : Set L₀ := { x : L₀ | (x : L) ∈ Set.range y }
  have hval_indep : ValuesRationallyIndependent K (fun a : S₁ ↦ (a : L₀)) := by
    rintro n ⟨γ, hγ⟩
    let f₁ : S₁ → T₁ := fun a ↦ ⟨(a.1 : L), a.2⟩
    have hf₁ : Function.Injective f₁ :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : T₁ ↦ (z : L)) h))
    let n' : T₁ →₀ ℤ := n.mapDomain f₁
    have hprod_eq : (n'.prod fun a k ↦ valuation L (a : L) ^ k) = mapValueGroupWithZero K L γ := by
      rw [Finsupp.prod_mapDomain_index_inj hf₁]
      have h1 := congrArg (mapValueGroupWithZero L₀ L) hγ
      rw [← MonoidWithZeroHom.comp_apply, mapValueGroupWithZero_comp] at h1
      rw [h1, Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      change valuation L (algebraMap L₀ L a.1) ^ n a = _
      rw [map_zpow₀, mapValueGroupWithZero_valuation]
    have hn' : n' = 0 := hT₁ n' ⟨γ, hprod_eq.symm⟩
    exact Finsupp.mapDomain_injective hf₁ (by simpa [n'] using hn')
  have hval_one : ∀ b : S₂, valuation L₀ (b : L₀) = 1 := fun b ↦ by
    obtain ⟨α, hα⟩ := b.2
    exact (mapValueGroupWithZero_strictMono (A := L₀) (B := L)).injective <| by
      rw [mapValueGroupWithZero_valuation, map_one]
      change valuation L (b.1 : L) = 1
      rw [← hα, hy_val α]
  have hres_indep : AlgebraicIndependent 𝓀[K] (fun b : S₂ ↦ residueOfValOne (hval_one b)) := by
    choose g hg using fun b : S₂ ↦ b.2
    have hg_inj : Function.Injective g := fun b₁ b₂ h ↦
      Subtype.ext (Subtype.ext (by rw [← hg b₁, ← hg b₂, h]))
    have hcomp : algebraMap 𝓀[L₀] 𝓀[L] ∘ (fun b : S₂ ↦ residueOfValOne (hval_one b)) =
        ((↑) : T₂ → 𝓀[L]) ∘ g := by
      funext b
      simp only [Function.comp_apply, residueOfValOne, IsLocalRing.ResidueField.algebraMap_residue]
      have ho_eq : algebraMap 𝒪[L₀] 𝒪[L] (⟨b.1, (hval_one b).le⟩ : 𝒪[L₀]) = o (g b) :=
        Subtype.ext (hg b).symm
      rw [ho_eq, ho (g b)]
    have hH : AlgebraicIndependent 𝓀[K]
        (algebraMap 𝓀[L₀] 𝓀[L] ∘ (fun b : S₂ ↦ residueOfValOne (hval_one b))) := by
      rw [hcomp]; exact hT₂.1.comp g hg_inj
    refine hH.of_ringHom_of_comp_eq (RingHom.id 𝓀[K]) (algebraMap 𝓀[L₀] 𝓀[L])
      Function.injective_id ?_
    ext x
    exact IsScalarTower.algebraMap_apply 𝓀[K] 𝓀[L₀] 𝓀[L] x
  have hstd : IsStandardValuationIndependent K (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀)) :=
    ⟨hval_indep, hval_one, hres_indep⟩
  have htb : IsTranscendenceBasis K
      (Sum.elim (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀))) := by
    rw [(algebraicIndependent_sum_elim hstd).isTranscendenceBasis_iff_isAlgebraic]
    let s₀ : Set L₀ := Set.range (Sum.elim (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀)))
    let E₀ : IntermediateField K L₀ := IntermediateField.adjoin K s₀
    let E' : IntermediateField K L := E₀.map L₀.val
    have hEE' : E ≤ E' := by
      refine adjoin_le_iff.mpr fun z hz ↦ ?_
      rcases hz with hz₁ | ⟨α, rfl⟩
      · let z₀ : L₀ := ⟨z, hEL₀ (subset_adjoin K _ (Or.inl hz₁))⟩
        exact ⟨z₀, subset_adjoin K s₀ ⟨Sum.inl ⟨z₀, hz₁⟩, rfl⟩, rfl⟩
      · let z₀ : L₀ := ⟨y α, hEL₀ (subset_adjoin K _ (Or.inr ⟨α, rfl⟩))⟩
        exact ⟨z₀, subset_adjoin K s₀ ⟨Sum.inr ⟨z₀, ⟨α, rfl⟩⟩, rfl⟩, rfl⟩
    let : Algebra E E' := (inclusion hEE').toRingHom.toAlgebra
    have : IsScalarTower E E' L := .of_algebraMap_eq fun _ ↦ rfl
    let eMap : E₀ →+* E' :=
      { toFun := fun x ↦ ⟨(x.1 : L), ⟨x.1, x.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let e : E₀ ≃+* E' := RingEquiv.ofBijective eMap
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : E' ↦ (z : L)) h)),
       fun ⟨_, z, hz, hzEq⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hzEq⟩⟩
    have : Algebra.IsAlgebraic E₀ L₀ := ⟨fun x ↦ by
      obtain ⟨p, hp0, hp⟩ := x.2
      have hx_E' : IsAlgebraic E' (x : L) :=
        ⟨p.map (algebraMap E E'), Polynomial.map_ne_zero hp0, by
          rw [Polynomial.aeval_map_algebraMap]; exact hp⟩
      exact (isAlgebraic_ringHom_iff_of_comp_eq e L₀.val.toRingHom L₀.val.injective
        (RingHom.ext fun _ ↦ rfl)).mp hx_E'⟩
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin K s₀) E₀ L₀
  exact ⟨L₀, hrel, hresAlg, htors, S₁, S₂, ⟨hstd, htb⟩⟩

/-- **Kuhlmann, Corollary 13.42** (§13.9): for every valued field extension `(L | K, v)` with
`(L, v)` a tame field, there exists a tame intermediate field `L₀` such that `(L₀ | K, v)` admits
a standard valuation transcendence basis and `(L | L₀, v)` is immediate. -/
theorem corollary13_42 {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian L]
    (hL : IsTameField L) :
    ∃ (L₀ : IntermediateField K L),
      letI : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
      letI : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
      letI : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
      IsHenselian L₀ ∧
      (∀ [IsHenselian L₀], IsTameField L₀) ∧
      ValuativeExtension.IsImmediate L₀ L ∧
      ∃ (S₁ S₂ : Set L₀),
        IsStandardValuationTranscendenceBasis K (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀)) :=
by
  obtain ⟨L₀, hrel, hresAlg, htors, S₁, S₂, hbasis⟩ :=
    exists_relAlgClosed_stdBasis (K := K) (L := L)
  let : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
  let : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
  let : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
  obtain ⟨hHens, hTame, hresSurj, hpure⟩ := lemma13_40 (K := L₀) (L := L) hL hrel hresAlg
  have hvalSurj : Function.Surjective (mapValueGroupWithZero L₀ L) := fun γ ↦ by
    obtain ⟨a, rfl⟩ := valuation_surjective (K := L) γ
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn, b, hb, hval⟩ := htors a ha
      obtain ⟨x, -, hx⟩ := hpure ha hn hb hval
      exact ⟨valuation L₀ x, by rw [mapValueGroupWithZero_valuation, hx]⟩
  exact ⟨L₀, hHens, hTame, ⟨hvalSurj, hresSurj⟩, S₁, S₂, hbasis⟩

/-- **Kuhlmann, Corollary 13.50** (§13.10): for every valued field extension `(L | K, v)` with
`(L, v)` a separably tame field, there exists a separably tame intermediate field `L₀` such that
`(L₀ | K, v)` admits a standard valuation transcendence basis and `(L | L₀, v)` is immediate. -/
theorem corollary13_50 {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian L]
    (hL : IsSeparablyTameField L) :
    ∃ (L₀ : IntermediateField K L),
      letI : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
      letI : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
      letI : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
      IsHenselian L₀ ∧
      (∀ [IsHenselian L₀], IsSeparablyTameField L₀) ∧
      ValuativeExtension.IsImmediate L₀ L ∧
      ∃ (S₁ S₂ : Set L₀),
        IsStandardValuationTranscendenceBasis K (fun a : S₁ ↦ (a : L₀)) (fun b : S₂ ↦ (b : L₀)) :=
by
  obtain ⟨L₀, hrel, hresAlg, htors, S₁, S₂, hbasis⟩ :=
    exists_relAlgClosed_stdBasis (K := K) (L := L)
  let : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
  let : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
  let : ValuativeExtension L₀ L := ValuativeExtension.of_comap L₀ L
  rcases subsingleton_or_nontrivial (ValueGroupWithZero L₀)ˣ with hsub | hnt
  · have : Subsingleton (ValueGroupWithZero L₀)ˣ := hsub
    have htrivL : ∀ a : L, a ≠ 0 → valuation L a = 1 := fun a ha ↦ by
      obtain ⟨n, hn, b, hb, hval⟩ := htors a ha
      have hvb : valuation L₀ b = 1 :=
        congrArg Units.val
          (Subsingleton.elim (Units.mk0 (valuation L₀ b) ((valuation L₀).ne_zero_iff.mpr hb)) 1)
      have hpow : valuation L a ^ n = 1 ^ n := by
        rw [one_pow, ← map_pow, hval, ← mapValueGroupWithZero_valuation, hvb, map_one]
      have hmono : StrictMono (fun x : ValueGroupWithZero L ↦ x ^ n) :=
        fun _ _ h ↦ pow_lt_pow_left₀ h zero_le hn
      exact hmono.injective hpow
    let L' : IntermediateField K L := ⊤
    let : ValuativeRel L' := ValuativeRel.comap (algebraMap L' L)
    let : ValuativeExtension K L' := valuativeExtension_of_intermediateField L'
    let : ValuativeExtension L' L := ValuativeExtension.of_comap L' L
    have hrel' : ∀ x : L, IsAlgebraic L' x → x ∈ Set.range (algebraMap L' L) :=
      fun x _ ↦ ⟨⟨x, trivial⟩, rfl⟩
    have hHens' : IsHenselian L' :=
      isHenselian_of_separableClosure_eq_bot (separableClosure_eq_bot_of_relativelyAlgClosed hrel')
    have hresSurj' : Function.Surjective (algebraMap 𝓀[L'] 𝓀[L]) := fun ζ ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
      have ha' : valuation L' ⟨a.1, trivial⟩ ≤ 1 :=
        (mapValueGroupWithZero_strictMono (A := L') (B := L)).le_iff_le.mp <| by
          rw [mapValueGroupWithZero_valuation, map_one]
          exact a.2
      refine ⟨IsLocalRing.residue 𝒪[L'] ⟨⟨a.1, trivial⟩, ha'⟩, ?_⟩
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      rfl
    have hresAlg' : Algebra.IsAlgebraic 𝓀[L'] 𝓀[L] := ⟨fun ζ ↦ by
      obtain ⟨z, rfl⟩ := hresSurj' ζ; exact isAlgebraic_algebraMap z⟩
    have hvalSurj' : Function.Surjective (mapValueGroupWithZero L' L) := fun γ ↦ by
      obtain ⟨a, rfl⟩ := valuation_surjective (K := L) γ
      exact ⟨valuation L' ⟨a, trivial⟩, by rw [mapValueGroupWithZero_valuation]; rfl⟩
    have htriv' : ∀ a : L', a ≠ 0 → valuation L' a = 1 := fun a ha ↦
      (mapValueGroupWithZero_strictMono (A := L') (B := L)).injective <| by
        rw [mapValueGroupWithZero_valuation, map_one]
        exact htrivL a.1 fun h0 ↦ ha (Subtype.ext h0)
    have htrivK : ∀ c : K, c ≠ 0 → valuation K c = 1 := fun c hc ↦
      (mapValueGroupWithZero_strictMono (A := K) (B := L)).injective <| by
        rw [mapValueGroupWithZero_valuation, map_one]
        exact htrivL _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)
    have hle' : ∀ a : L', valuation L' a ≤ 1 := fun a ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (htriv' a ha).le
    have hleK : ∀ c : K, valuation K c ≤ 1 := fun c ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exact (htrivK c hc).le
    let φ' : L' →+* 𝓀[L'] :=
      { toFun := fun a ↦ IsLocalRing.residue 𝒪[L'] ⟨a, hle' a⟩
        map_one' := map_one (IsLocalRing.residue 𝒪[L'])
        map_mul' := fun a b ↦ map_mul (IsLocalRing.residue 𝒪[L']) ⟨a, hle' a⟩ ⟨b, hle' b⟩
        map_zero' := map_zero (IsLocalRing.residue 𝒪[L'])
        map_add' := fun a b ↦ map_add (IsLocalRing.residue 𝒪[L']) ⟨a, hle' a⟩ ⟨b, hle' b⟩ }
    let ψ : K →+* 𝓀[K] :=
      { toFun := fun c ↦ IsLocalRing.residue 𝒪[K] ⟨c, hleK c⟩
        map_one' := map_one (IsLocalRing.residue 𝒪[K])
        map_mul' := fun a b ↦ map_mul (IsLocalRing.residue 𝒪[K]) ⟨a, hleK a⟩ ⟨b, hleK b⟩
        map_zero' := map_zero (IsLocalRing.residue 𝒪[K])
        map_add' := fun a b ↦ map_add (IsLocalRing.residue 𝒪[K]) ⟨a, hleK a⟩ ⟨b, hleK b⟩ }
    have hψ_surj : Function.Surjective ψ := fun ζ ↦ by
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective ζ; exact ⟨o.1, rfl⟩
    have hcompat : (algebraMap 𝓀[K] 𝓀[L']).comp ψ = φ'.comp (algebraMap K L') := by
      ext c
      change algebraMap 𝓀[K] 𝓀[L'] (IsLocalRing.residue 𝒪[K] ⟨c, hleK c⟩) = _
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      rfl
    have : FaithfulSMul K L' := by
      constructor
      intro c₁ c₂ h
      have h1 := h 1; rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
      exact (algebraMap K L).injective (congrArg Subtype.val h1)
    obtain ⟨S₂', hS₂'⟩ := exists_isTranscendenceBasis K L'
    have hval1 : ∀ b : S₂', valuation L' (b : L') = 1 := fun b ↦ htriv' b.1 (hS₂'.1.ne_zero b)
    have hres_indep' : AlgebraicIndependent 𝓀[K] (fun b : S₂' ↦ residueOfValOne (hval1 b)) :=
      hS₂'.1.ringHom_of_comp_eq ψ φ' hψ_surj φ'.injective hcompat
    have hstd' : IsStandardValuationIndependent K
        (fun a : (∅ : Set L') ↦ (a : L')) (fun b : S₂' ↦ (b : L')) :=
      ⟨fun n _ ↦ Subsingleton.elim n 0, hval1, hres_indep'⟩
    have htb' : IsTranscendenceBasis K
        (Sum.elim (fun a : (∅ : Set L') ↦ (a : L')) (fun b : S₂' ↦ (b : L'))) := by
      rw [(algebraicIndependent_sum_elim hstd').isTranscendenceBasis_iff_isAlgebraic]
      have hrange : Set.range
          (Sum.elim (fun a : (∅ : Set L') ↦ (a : L')) (fun b : S₂' ↦ (b : L'))) =
          Set.range ((↑) : S₂' → L') := by
        ext x
        constructor
        · rintro ⟨a | b, rfl⟩
          · exact a.2.elim
          · exact ⟨b, rfl⟩
        · rintro ⟨b, rfl⟩
          exact ⟨Sum.inr b, rfl⟩
      rw [hrange]
      exact hS₂'.isAlgebraic
    exact ⟨L', hHens', fun {_} ↦ isSeparablyTameField_of_relativelyAlgClosed hL hrel' hresAlg',
      ⟨hvalSurj', hresSurj'⟩, ∅, S₂', ⟨hstd', htb'⟩⟩
  · have : Nontrivial (ValueGroupWithZero L₀)ˣ := hnt
    obtain ⟨hHens, hSepTame, hresSurj, hpure⟩ := lemma13_48 (k := L₀) (K := L) hL hrel hresAlg
    have hvalSurj : Function.Surjective (mapValueGroupWithZero L₀ L) := fun γ ↦ by
      obtain ⟨a, rfl⟩ := valuation_surjective (K := L) γ
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, by simp⟩
      · obtain ⟨n, hn, b, hb, hval⟩ := htors a ha
        obtain ⟨x, -, hx⟩ := hpure ha hn hb hval
        exact ⟨valuation L₀ x, by rw [mapValueGroupWithZero_valuation, hx]⟩
    exact ⟨L₀, hHens, hSepTame, ⟨hvalSurj, hresSurj⟩, S₁, S₂, hbasis⟩

end ValuativeRel

end
