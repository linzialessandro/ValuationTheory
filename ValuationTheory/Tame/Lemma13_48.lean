/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma13_40
public import ValuationTheory.Tame.SeparablyTame
public import ValuationTheory.Tame.KaplanskyAlgebraic

/-!
# Kuhlmann, Lemma 13.48

This file formalizes **Kuhlmann, Lemma 13.48** (§13.10): if `(K, v)` is a separably tame field,
`k ⊆ K` is relatively algebraically closed in `K`, and `𝓀[K] / 𝓀[k]` is algebraic, then `(k, v)`
is henselian and separably tame, `𝓀[k] → 𝓀[K]` is surjective, and `vk` is pure in `vK`.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel
open ValuativeRel ValuativeExtension IntermediateField

universe u

namespace ValuativeRel

/-- **Kuhlmann, Lemma 13.48** (§13.10, separably tame part): if `(K, v)` is a separably tame
field, `k` is relatively algebraically closed in `K`, and `𝓀[K] / 𝓀[k]` is algebraic, then
`(k, v)` is a separably tame field. -/
theorem isSeparablyTameField_of_relativelyAlgClosed {k K : Type u} [Field k] [Field K]
    [Algebra k K] [ValuativeRel k] [ValuativeRel K] [ValuativeExtension k K]
    [IsHenselian k] [IsHenselian K]
    (hK : IsSeparablyTameField K)
    (hrel : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (hresAlg : Algebra.IsAlgebraic 𝓀[k] 𝓀[K]) : IsSeparablyTameField k := by
  let kbar := AlgebraicClosure k
  let Kbar := AlgebraicClosure K
  let Pk : IntermediateField k kbar := perfectHull (⊥ : IntermediateField k kbar)
  let PK : IntermediateField K Kbar := perfectHull (⊥ : IntermediateField K Kbar)
  let := absoluteValuativeRel k
  have := absoluteValuativeExtension k
  let wPk : ValuativeRel Pk := ValuativeRel.comap (algebraMap Pk kbar)
  have := valuativeExtension_of_intermediateField Pk
  have : IsHenselian Pk := IsHenselian.of_algebraic (K := k) (L := Pk)
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap PK Kbar)
  have := valuativeExtension_of_intermediateField PK
  have : IsHenselian PK := IsHenselian.of_algebraic (K := K) (L := PK)
  have hPK : IsTameField PK := isSeparablyTameField_iff_isTameField_perfectHull_bot.mp hK
  let ι : kbar →ₐ[k] Kbar := IsAlgClosed.lift
  have hp_K : ringExpChar K = ringExpChar k := by
    have : ExpChar K (ringExpChar k) :=
      expChar_of_injective_ringHom (algebraMap k K).injective (ringExpChar k)
    exact ringExpChar.eq K (ringExpChar k)
  have hι_mem : ∀ x : Pk, ι x.1 ∈ PK := fun x ↦ by
    obtain ⟨n, hn⟩ := mem_perfectHull_iff.mp x.2
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hn
    refine mem_perfectHull_iff.mpr ⟨n, IntermediateField.mem_bot.mpr ⟨algebraMap k K c, ?_⟩⟩
    rw [hp_K, ← map_pow, ← hc, ι.commutes, IsScalarTower.algebraMap_apply k K Kbar]
  let f : Pk →+* PK :=
    { toFun := fun x ↦ ⟨ι x.1, hι_mem x⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  let : Algebra Pk PK := f.toAlgebra
  have : IsScalarTower k K PK := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k Pk PK := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Kbar c = ι (algebraMap k kbar c)
    exact (ι.commutes c).symm
  have : ValuativeExtension k PK := comp (K := k) (F := K) (L := PK)
  have hcomap : ValuativeRel.comap f = wPk := by
    have : Subsingleton (extensions k Pk) := IsHenselian.subsingleton_extensions
    let ext1 : extensions k Pk := ⟨ValuativeRel.comap f, by
      let := ValuativeRel.comap f
      exact ⟨fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff]
        change algebraMap Pk PK (algebraMap k Pk a) ≤ᵥ algebraMap Pk PK (algebraMap k Pk b) ↔
          a ≤ᵥ b
        rw [← IsScalarTower.algebraMap_apply k Pk PK, ← IsScalarTower.algebraMap_apply k Pk PK,
          vle_iff_vle]⟩⟩
    let ext2 : extensions k Pk := ⟨wPk, ‹ValuativeExtension k Pk›⟩
    exact congrArg Subtype.val (Subsingleton.elim ext1 ext2)
  have : ValuativeExtension Pk PK := ⟨fun x y ↦
    (ValuativeRel.comap_vle_iff f (x := x) (y := y)).symm.trans
      (congrFun (congrFun (congrArg (fun w ↦ @ValuativeRel.vle Pk _ w) hcomap) x) y).to_iff⟩
  have hrelP : ∀ y : PK, IsAlgebraic Pk y → y ∈ Set.range (algebraMap Pk PK) := by
    intro y hy
    have hy_int : IsIntegral k y := by
      have : Algebra.IsIntegral k Pk := inferInstance
      exact isIntegral_trans (R := k) (A := Pk) y hy.isIntegral
    obtain ⟨n, hn⟩ := mem_perfectHull_iff.mp y.2
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hn
    have hz_eq : algebraMap K PK z = y ^ (ringExpChar K) ^ n := Subtype.ext hz
    have hz_alg : IsAlgebraic k z :=
      ((isIntegral_algHom_iff (IsScalarTower.toAlgHom k K PK)
        (algebraMap K PK).injective).mp
        (hz_eq.symm ▸ hy_int.pow ((ringExpChar K) ^ n))).isAlgebraic
    obtain ⟨c, hc⟩ := hrel z hz_alg
    have hpos : 0 < (ringExpChar k) ^ n := by
      have hExp : ExpChar k (ringExpChar k) := inferInstance
      generalize ringExpChar k = p at hExp ⊢
      cases hExp with
      | zero => simp
      | prime hp => exact pow_pos hp.pos n
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k kbar c) hpos
    have hw_mem : w ∈ Pk := mem_perfectHull_iff.mpr ⟨n, IntermediateField.mem_bot.mpr ⟨c, hw.symm⟩⟩
    refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
    change ι w = y.1
    have hpow_eq : (ι w) ^ (ringExpChar k) ^ n = y.1 ^ (ringExpChar k) ^ n := by
      rw [← map_pow, hw, ι.commutes, IsScalarTower.algebraMap_apply k K Kbar, hc, hz, hp_K]
    have hinj : ∀ m : ℕ, (ι w) ^ (ringExpChar k) ^ m = y.1 ^ (ringExpChar k) ^ m → ι w = y.1 := by
      have hExpKbar : ExpChar Kbar (ringExpChar k) :=
        expChar_of_injective_ringHom (algebraMap k Kbar).injective (ringExpChar k)
      generalize ringExpChar k = p at hExpKbar ⊢
      intro m hm
      cases hExpKbar with
      | zero => simpa using hm
      | prime hp =>
        have : ExpChar Kbar p := .prime hp
        have : Fact p.Prime := ⟨hp⟩
        induction m with
        | zero => simpa using hm
        | succ m ih =>
          exact ih <| frobenius_inj Kbar p <| by
            simpa only [frobenius_def, ← pow_mul, ← pow_succ] using hm
    exact hinj n hpow_eq
  have : IsScalarTower 𝓀[k] 𝓀[K] 𝓀[PK] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := k) (B := K) (C := PK)]; rfl
  have : IsScalarTower 𝓀[k] 𝓀[Pk] 𝓀[PK] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := k) (B := Pk) (C := PK)]; rfl
  have : Algebra.IsAlgebraic 𝓀[k] 𝓀[K] := hresAlg
  have : Algebra.IsAlgebraic 𝓀[K] 𝓀[PK] := isAlgebraic_residueField_of_isAlgebraic
  have : Algebra.IsAlgebraic 𝓀[k] 𝓀[PK] := Algebra.IsAlgebraic.trans 𝓀[k] 𝓀[K] 𝓀[PK]
  have hresAlgP : Algebra.IsAlgebraic 𝓀[Pk] 𝓀[PK] :=
    Algebra.IsAlgebraic.tower_top (K := 𝓀[k]) 𝓀[Pk]
  have hPk : IsTameField Pk := isTameField_of_relativelyAlgClosed hPK hrelP hresAlgP
  exact isSeparablyTameField_iff_isTameField_perfectHull_bot.mpr hPk

/-- **Kuhlmann, Lemma 13.48** (§13.10): if `(K, v)` is a separably tame field, `k` is relatively
algebraically closed in `K` with nontrivial restricted valuation, and `𝓀[K] / 𝓀[k]` is algebraic,
then `(k, v)` is henselian and separably tame, `𝓀[k] → 𝓀[K]` is surjective, and `vk` is pure
in `vK`.

Note: `[Nontrivial (ValueGroupWithZero k)ˣ]` is required for surjectivity of `𝓀[k] → 𝓀[K]`,
matching `isSeparablyTameField_tfae` (if `v` is trivial on an imperfect `k`, `𝓀[k] ≃ k` need not
be perfect even when `K` is separably closed and `𝓀[K] / 𝓀[k]` is algebraic). -/
theorem lemma13_48 {k K : Type u} [Field k] [Field K] [Algebra k K]
    [ValuativeRel k] [ValuativeRel K] [ValuativeExtension k K] [IsHenselian K]
    [Nontrivial (ValueGroupWithZero k)ˣ]
    (hK : IsSeparablyTameField K)
    (hrel : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (hresAlg : Algebra.IsAlgebraic 𝓀[k] 𝓀[K]) :
    IsHenselian k ∧
      (∀ [IsHenselian k], IsSeparablyTameField k) ∧
      Function.Surjective (algebraMap 𝓀[k] 𝓀[K]) ∧
      ∀ {a : K}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : k}, b ≠ 0 →
        valuation K (a ^ n) = valuation K (algebraMap k K b) →
          ∃ x : k, x ≠ 0 ∧ valuation K (algebraMap k K x) = valuation K a := by
  have hsep : separableClosure k K = ⊥ := separableClosure_eq_bot_of_relativelyAlgClosed hrel
  have hHensk : IsHenselian k := isHenselian_of_separableClosure_eq_bot hsep
  have hk : IsSeparablyTameField k := isSeparablyTameField_of_relativelyAlgClosed hK hrel hresAlg
  obtain ⟨_, hdiv_u, hperf⟩ := ((isSeparablyTameField_tfae (K := k)).out 1 3).mp hk
  have : PerfectField 𝓀[k] := hperf
  have : Algebra.IsAlgebraic 𝓀[k] 𝓀[K] := hresAlg
  have : Algebra.IsSeparable 𝓀[k] 𝓀[K] := inferInstance
  have hsep_res : separableClosure 𝓀[k] 𝓀[K] = ⊥ := separableClosure_residueField_eq_bot hsep
  have hresSurj : Function.Surjective (algebraMap 𝓀[k] 𝓀[K]) := fun x ↦
    mem_bot.mp (hsep_res ▸ mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable 𝓀[k] x))
  have hdiv : ∀ y : k, y ≠ 0 →
      ∃ z : k, z ≠ 0 ∧ valuation k (z ^ ringExpChar 𝓀[k]) = valuation k y := fun y hy ↦ by
    obtain ⟨δ, hδ⟩ := hdiv_u (Units.mk0 (valuation k y) ((Valuation.ne_zero_iff _).mpr hy))
    obtain ⟨z, hz⟩ := valuation_surjective (K := k) δ.1
    exact ⟨z, fun h0 ↦ δ.ne_zero (by rw [← hz, h0, map_zero]),
      by rw [map_pow, hz]; exact congrArg Units.val hδ⟩
  refine ⟨hHensk, fun {_} ↦ isSeparablyTameField_of_relativelyAlgClosed hK hrel hresAlg, hresSurj,
    fun {_} ha {_} hn {_} hb hval ↦
      mem_range_valueGroup_of_pow_mem_of_isDivisible hsep hresSurj hdiv ha hn hb hval⟩

end ValuativeRel

end
