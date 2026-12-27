/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_30Setup
public import ValuationTheory.Tame.ArtinSchreier
public import ValuationTheory.Tame.SeparablePerfectHull
public import ValuationTheory.Defect.Basic

/-!
# Example 14.30: Artin–Schreier immediate defect extension (Kuhlmann, §14.9)

Formalizes the Artin–Schreier extension part of **Kuhlmann, *Valuation Theory*, §14.9,
Example 14.30** (pp. 375–377): for any `m` with `¬ p ∣ m`, `X^p - X - 1/t^m` generates a
degree-`p`, ramification-index-`p` extension of `k(t)` with unique valuation extension, and over
`K = k(t)^{1/p^∞}` (with `k` algebraically closed) an immediate degree-`p` defect extension
with unique valuation extension and `defect = p`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.30 (pp. 375–377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension IsDedekindDomain.HeightOneSpectrum
open scoped ValuativeRel WithZero Pointwise RatFunc

universe u

namespace ValuativeRel

/-! ### Artin–Schreier extensions `X^p - X - 1 / t^m` (`¬ p ∣ m`) -/

private theorem ratFunc_inv_pow_val_props {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]
    {m : ℕ} (hm : ¬ p ∣ m) :
    letI := ratFuncValuativeRel k
    1 < valuation (RatFunc k) (RatFunc.X⁻¹ ^ m) ∧
      ∀ x : RatFunc k, valuation (RatFunc k) x ^ p ≠ valuation (RatFunc k) (RatFunc.X⁻¹ ^ m) := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hexp (z : ℤ) (n : ℕ) : (WithZero.exp z) ^ n = WithZero.exp ((n : ℤ) * z) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ, ih, ← WithZero.exp_add, Nat.cast_succ, add_mul, one_mul]) n
  have hva : v (RatFunc.X⁻¹ ^ m : RatFunc k) = WithZero.exp (m : ℤ) := by
    have hXinv : (WithZero.exp (-1 : ℤ))⁻¹ = WithZero.exp (1 : ℤ) := by
      rw [← mul_left_inj' (WithZero.exp_ne_zero (a := (-1 : ℤ))),
        inv_mul_cancel₀ WithZero.exp_ne_zero, ← WithZero.exp_add]; simp
    rw [map_pow, map_inv₀, show v RatFunc.X = WithZero.exp (-1) from valued_ratFunc_X k,
      hXinv, hexp, mul_one]
  refine ⟨lt_of_le_of_ne ?_ fun h1 ↦ hm (by
    have h1' := (valuation_ratFunc_eq_one_iff k _).mp h1.symm
    rw [hva, WithZero.exp_eq_one] at h1'; rw [show m = 0 by exact_mod_cast h1']; exact dvd_zero p),
    fun x hx ↦ ?_⟩
  · rw [← map_one (valuation (RatFunc k)), ← (valuation (RatFunc k)).vle_iff_le, v.vle_iff_le,
      map_one, hva, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
  · have hxp : valuation (RatFunc k) (x ^ p) = valuation (RatFunc k) (RatFunc.X⁻¹ ^ m) := by
      rwa [map_pow]
    have hvxp : v x ^ p = WithZero.exp (m : ℤ) := by
      rw [← map_pow, le_antisymm (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hxp.le))
        (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hxp.ge)), hva]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, v x = WithZero.exp z := by
      cases h : v x with
      | zero => exact (WithZero.exp_ne_zero (by rw [← hvxp, h, zero_pow hp.out.ne_zero])).elim
      | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
    rw [hz, hexp] at hvxp; exact hm (Int.ofNat_dvd.mp ⟨z, (WithZero.exp_inj.mp hvxp).symm⟩)

private theorem finrank_and_ramificationIdx_artinSchreier_of_not_pow
    {F E : Type*} [Field F] [Field E] [Algebra F E] [ValuativeRel F]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] {a : F} {ϑ : E}
    (hϑ : ϑ ^ p - ϑ = algebraMap F E a) (ha1 : 1 < valuation F a)
    (hnp : ∀ x : F, valuation F x ^ p ≠ valuation F a) (w : extensions F F⟮ϑ⟯) :
    letI := w.1; haveI : ValuativeExtension F F⟮ϑ⟯ := w.2
    Module.finrank F F⟮ϑ⟯ = p ∧ ramificationIdx F F⟮ϑ⟯ = p ∧ Subsingleton (extensions F F⟮ϑ⟯) := by
  let := w.1; have : ValuativeExtension F F⟮ϑ⟯ := w.2
  have hmem : ϑ ∉ (⊥ : IntermediateField F E) := fun h ↦ by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    have hxa : x ^ p - x = a := (algebraMap F E).injective (by rw [map_sub, map_pow, hx, hϑ])
    exact hnp x (by
      rw [← hxa]; exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (hxa.symm ▸ ha1)).2)
  have hdeg : Module.finrank F F⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have := isGalois_adjoin_artinSchreier hϑ
  have : FiniteDimensional F F⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional
    ⟨artinSchreierPoly p a, artinSchreierPoly_monic a, by simp [artinSchreierPoly, hϑ]⟩
  let ϑ' : F⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self F ϑ⟩
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap F F⟮ϑ⟯ a := Subtype.ext hϑ
  obtain ⟨hvϑ1, hvϑp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := ϑ') (by
    rw [hϑ', ← mapValueGroupWithZero_valuation (A := F) (B := F⟮ϑ⟯),
      ← map_one (mapValueGroupWithZero F F⟮ϑ⟯)]; exact mapValueGroupWithZero_strictMono ha1)
  let u := Units.mk0 (valuation F⟮ϑ⟯ ϑ') (lt_trans zero_lt_one hvϑ1).ne'
  let q : valueGroupQuotient F F⟮ϑ⟯ := QuotientGroup.mk u
  have hq_ne : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
    obtain ⟨x, hx⟩ := valuation_surjective (K := F) v.1
    refine hnp x ((mapValueGroupWithZero_strictMono (A := F) (B := F⟮ϑ⟯)).injective ?_)
    rw [map_pow, hx, show mapValueGroupWithZero F F⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
      show u.1 = valuation F⟮ϑ⟯ ϑ' from rfl, hvϑp, hϑ', mapValueGroupWithZero_valuation]
  have hqp : q ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation F a) (lt_trans zero_lt_one ha1).ne', Units.ext ?_⟩
    change mapValueGroupWithZero F F⟮ϑ⟯ (valuation F a) = valuation F⟮ϑ⟯ ϑ' ^ p
    rw [hvϑp, hϑ', mapValueGroupWithZero_valuation]
  have hdvd : p ∣ ramificationIdx F F⟮ϑ⟯ := by
    have := finite_valueGroup_quotient (K := F) (L := F⟮ϑ⟯)
    have hord : orderOf q = p :=
      (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp)).resolve_left
        fun h1 ↦ hq_ne (orderOf_eq_one_iff.mp h1)
    rw [ramificationIdx, Subgroup.index_eq_card, ← hord]; exact orderOf_dvd_natCard q
  have hf : 1 ≤ inertiaDeg F F⟮ϑ⟯ := inertiaDeg_pos (K := F) (L := F⟮ϑ⟯)
  have he : ramificationIdx F F⟮ϑ⟯ = p := le_antisymm ((Nat.le_mul_of_pos_right _ hf).trans
      (hdeg ▸ ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := F⟮ϑ⟯)))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := F) (L := F⟮ϑ⟯))) hdvd)
  refine ⟨hdeg, he, ?_⟩; let : Fintype (extensions F F⟮ϑ⟯) := Fintype.ofFinite _
  have hbound := ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank F F⟮ϑ⟯
  rw [he, hdeg] at hbound
  have h1 : p * Nat.card (extensions F F⟮ϑ⟯) ≤ p :=
    (by rw [mul_one] : p * Nat.card (extensions F F⟮ϑ⟯) = p * 1 * Nat.card (extensions F F⟮ϑ⟯)) ▸
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hf)).trans hbound
  exact Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← Nat.card_eq_fintype_card]; exact Nat.le_of_mul_le_mul_left (by simpa using h1) hp.out.pos)

/-- Over `k(t)`, for `¬ p ∣ m`, `k(t)(ϑ) / k(t)` with `ϑ ^ p - ϑ = 1 / t ^ m` has degree `p`,
ramification index `p`, and unique valuation extension (Kuhlmann, §14.9, Example 14.30). -/
theorem finrank_and_ramificationIdx_ratFunc_artinSchreier_inv_pow
    {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {m : ℕ} (hm : ¬ p ∣ m)
    {ϑ : AlgebraicClosure (RatFunc k)}
    (hϑ : ϑ ^ p - ϑ = algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (RatFunc.X⁻¹ ^ m))
    (w : letI := ratFuncValuativeRel k
      letI : Algebra (RatFunc k) (RatFunc k)⟮ϑ⟯ := ((RatFunc k)⟮ϑ⟯).algebra'
      extensions (RatFunc k) (RatFunc k)⟮ϑ⟯) :
    letI := ratFuncValuativeRel k
    letI : Algebra (RatFunc k) (RatFunc k)⟮ϑ⟯ := ((RatFunc k)⟮ϑ⟯).algebra'
    letI := w.1; haveI : ValuativeExtension (RatFunc k) (RatFunc k)⟮ϑ⟯ := w.2
    Module.finrank (RatFunc k) (RatFunc k)⟮ϑ⟯ = p ∧
      ramificationIdx (RatFunc k) (RatFunc k)⟮ϑ⟯ = p ∧
      Subsingleton (extensions (RatFunc k) (RatFunc k)⟮ϑ⟯) := by
  let := ratFuncValuativeRel k; have := charP_ratFunc k p
  let : Algebra (RatFunc k) (RatFunc k)⟮ϑ⟯ := ((RatFunc k)⟮ϑ⟯).algebra'
  obtain ⟨ha1, hnp⟩ := ratFunc_inv_pow_val_props (k := k) (p := p) hm
  exact finrank_and_ramificationIdx_artinSchreier_of_not_pow hϑ ha1 hnp w

private theorem not_mem_of_artinSchreier_of_isPurelyInseparable
    {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] [IsPurelyInseparable F K]
    {a : F} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) (algebraMap F K a))
    (ha1 : 1 < valuation F a) (hnp : ∀ x : F, valuation F x ^ p ≠ valuation F a) :
    ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
  have : ExpChar F p := .prime hp.out
  intro hmem
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
  have hxa : x ^ p - x = algebraMap F K a :=
    (algebraMap K (AlgebraicClosure K)).injective (by rw [map_sub, map_pow, hx, hϑ])
  have : Algebra.IsSeparable F F⟮x⟯ := (isSeparable_adjoin_iff_isSeparable (F := F) (E := K)).mpr
    (fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact (artinSchreierPoly_separable a).of_dvd
        (minpoly.dvd F x (by simp [artinSchreierPoly, hxa])))
  have : IsPurelyInseparable F F⟮x⟯ := (isPurelyInseparable_iff_pow_mem F p).mpr fun y ↦ by
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem F p y.1; exact ⟨n, c, Subtype.ext hc⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable F⟮x⟯ ▸
      mem_adjoin_simple_self F x)
  have hca : c ^ p - c = a := (algebraMap F K).injective (by rw [map_sub, map_pow, hc, hxa])
  exact hnp c (by
    rw [← hca]; exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (hca.symm ▸ ha1)).2)

private theorem subsingleton_extensions_artinSchreier_of_isPurelyInseparable
    {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [ValuativeRel K]
    [ValuativeExtension F K] {p : ℕ} [hp : Fact p.Prime] [CharP F p] [IsPurelyInseparable F K]
    {a : F} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) (algebraMap F K a))
    (ha1 : 1 < valuation F a) (hnp : ∀ x : F, valuation F x ^ p ≠ valuation F a) :
    Subsingleton (extensions K K⟮ϑ⟯) := by
  have : ExpChar F p := .prime hp.out; let Kbar := AlgebraicClosure K
  have := charP_of_injective_algebraMap (algebraMap F Kbar).injective p
  let L₀ : IntermediateField F Kbar := F⟮ϑ⟯
  have hL₀_sub : Subsingleton (extensions F L₀) :=
    (finrank_and_ramificationIdx_artinSchreier_of_not_pow
      (by rwa [IsScalarTower.algebraMap_apply F K Kbar] : ϑ ^ p - ϑ = algebraMap F Kbar a)
      ha1 hnp (Classical.choice (instNonemptyExtensions F L₀))).2.2
  have hL₀_le : L₀ ≤ K⟮ϑ⟯.restrictScalars F :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K ϑ)
  let : Algebra F K⟮ϑ⟯ := ((algebraMap K K⟮ϑ⟯).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K K⟮ϑ⟯ := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra L₀ K⟮ϑ⟯ :=
    (RingHom.codRestrict (algebraMap L₀ Kbar) K⟮ϑ⟯.toSubring fun x ↦ hL₀_le x.2).toAlgebra
  have : IsScalarTower F L₀ K⟮ϑ⟯ := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have := charP_of_injective_algebraMap (algebraMap F L₀).injective p
  have : ExpChar L₀ p := .prime hp.out
  have hlift : ∀ {z : Kbar} {n m : ℕ}, n ≤ m → z ^ p ^ n ∈ L₀ → z ^ p ^ m ∈ L₀ :=
    fun hnm hz ↦ by rw [← Nat.add_sub_of_le hnm, pow_add, pow_mul]; exact pow_mem hz _
  let S : IntermediateField K Kbar :=
    { carrier := { z | ∃ n : ℕ, z ^ p ^ n ∈ L₀ }, one_mem' := ⟨0, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, by
        rw [mul_pow]; exact mul_mem (hlift (le_max_left _ _) hx) (hlift (le_max_right _ _) hy)⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, by
        rw [add_pow_char_pow]
        exact add_mem (hlift (le_max_left _ _) hx) (hlift (le_max_right _ _) hy)⟩
      algebraMap_mem' := fun c ↦ by
        obtain ⟨n, b, hb⟩ := IsPurelyInseparable.pow_mem F p c
        refine ⟨n, ?_⟩
        rw [← map_pow, ← hb, ← IsScalarTower.algebraMap_apply F K Kbar]
        exact L₀.algebraMap_mem b
      inv_mem' := fun _ ⟨n, hx⟩ ↦ ⟨n, by rw [inv_pow]; exact inv_mem hx⟩ }
  have hle : K⟮ϑ⟯ ≤ S := adjoin_simple_le_iff.mpr ⟨0, by simpa using mem_adjoin_simple_self F ϑ⟩
  have : IsPurelyInseparable L₀ K⟮ϑ⟯ := (isPurelyInseparable_iff_pow_mem L₀ p).mpr fun z ↦ by
    obtain ⟨n, hn⟩ := hle z.2; exact ⟨n, ⟨z.1 ^ p ^ n, hn⟩, Subtype.ext rfl⟩
  have hu (w : extensions K K⟮ϑ⟯) :
      letI := @ValuativeRel.comap L₀ K⟮ϑ⟯ _ _ w.1 (algebraMap L₀ K⟮ϑ⟯)
      ValuativeExtension F L₀ := by
    let := @ValuativeRel.comap L₀ K⟮ϑ⟯ _ _ w.1 (algebraMap L₀ K⟮ϑ⟯)
    let := w.1; have : ValuativeExtension K K⟮ϑ⟯ := w.2
    exact ⟨fun x y ↦ by
      rw [@comap_vle_iff L₀ K⟮ϑ⟯ _ _ w.1, ← IsScalarTower.algebraMap_apply F L₀ K⟮ϑ⟯,
        ← IsScalarTower.algebraMap_apply F L₀ K⟮ϑ⟯, IsScalarTower.algebraMap_apply F K K⟮ϑ⟯,
        IsScalarTower.algebraMap_apply F K K⟮ϑ⟯, vle_iff_vle, vle_iff_vle]⟩
  refine ⟨fun w₁ w₂ ↦ ?_⟩
  let u₁ := @ValuativeRel.comap L₀ K⟮ϑ⟯ _ _ w₁.1 (algebraMap L₀ K⟮ϑ⟯)
  let u₂ := @ValuativeRel.comap L₀ K⟮ϑ⟯ _ _ w₂.1 (algebraMap L₀ K⟮ϑ⟯)
  have hu_eq : u₁ = u₂ := congrArg Subtype.val (hL₀_sub.elim ⟨u₁, hu w₁⟩ ⟨u₂, hu w₂⟩); let := u₁
  exact Subtype.ext (Subtype.mk.inj
    ((instSubsingletonExtensions L₀ K⟮ϑ⟯).elim
      ⟨w₁.1, by
        let := w₁.1
        exact ⟨fun x y ↦ (@comap_vle_iff L₀ K⟮ϑ⟯ _ _ w₁.1 (algebraMap L₀ K⟮ϑ⟯) x y).symm⟩⟩
      ⟨w₂.1, by
        let := w₂.1
        exact ⟨fun x y ↦ by
          change w₂.1.vle (algebraMap L₀ K⟮ϑ⟯ x) (algebraMap L₀ K⟮ϑ⟯ y) ↔ u₁.vle x y
          rw [hu_eq]
          exact (@comap_vle_iff L₀ K⟮ϑ⟯ _ _ w₂.1 (algebraMap L₀ K⟮ϑ⟯) x y).symm⟩⟩))

private theorem isImmediate_of_isGalois_of_subsingleton {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [wL : ValuativeRel L] [hKL : ValuativeExtension K L]
    {p : ℕ} [hp : Fact p.Prime] [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton (extensions K L)] [IsAlgClosed 𝓀[K]] (hdeg : Module.finrank K L = p)
    (hpdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ) :
    ValuativeExtension.IsImmediate K L := by
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero
    (by rw [IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos.ne')
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have hle_aut (σ : L ≃ₐ[K] L) (z : L) : valuation L (σ z) ≤ valuation L z := by
    have heq : @ValuativeRel.comap L L _ _ wL (σ.symm : L →+* L) = wL := by
      simpa [coe_smul_extensions, smul_eq_comap] using congrArg Subtype.val
        (Subsingleton.elim (σ • (⟨wL, hKL⟩ : extensions K L)) ⟨wL, hKL⟩)
    have hstrict (a b : L) :
        valuation L (σ a) < valuation L (σ b) ↔ valuation L a < valuation L b := by
      have hvle (u v : L) : σ u ≤ᵥ σ v ↔ u ≤ᵥ v := by
        have h : (@ValuativeRel.comap L L _ _ wL (σ.symm : L →+* L)).vle (σ u) (σ v) ↔
            wL.vle (σ u) (σ v) := by rw [heq]
        rw [@comap_vle_iff L L _ _ wL] at h; simpa using h.symm
      simp only [lt_iff_le_not_ge, ← (valuation L).vle_iff_le, hvle]
    by_contra hnot; push Not at hnot
    have hiter : ∀ k : ℕ, valuation L z < valuation L ((σ ^ (k + 1)) z) := fun k ↦ Nat.rec
      (by simpa using hnot)
      (fun _ ih ↦ by rw [pow_succ']; exact hnot.trans ((hstrict _ _).mpr ih)) k
    have hc := hiter (orderOf σ - 1)
    rw [Nat.sub_add_cancel (isOfFinOrder_of_finite σ).orderOf_pos, pow_orderOf_eq_one,
      AlgEquiv.one_apply] at hc; exact lt_irrefl _ hc
  have hval_aut (σ : L ≃ₐ[K] L) (z : L) : valuation L (σ z) = valuation L z :=
    le_antisymm (hle_aut σ z) (by simpa [AlgEquiv.aut_inv] using hle_aut σ⁻¹ (σ z))
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := L) γ; let y : L := ∏ σ : L ≃ₐ[K] L, σ x
    have hy_fix : y ∈ (⊥ : IntermediateField K L) :=
      (InfiniteGalois.mem_bot_iff_fixed y).mpr (fun τ ↦ by
        simp only [y, map_prod]
        exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ ↦ rfl))
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hy_fix
    have hvy : valuation L y = valuation L x ^ p := by
      simp only [y, map_prod, hval_aut, Finset.prod_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hc0 : valuation K c ≠ 0 := fun h0 ↦
      pow_ne_zero p hγ0 (by rw [← hvy, ← hc, ← mapValueGroupWithZero_valuation, h0, map_zero])
    obtain ⟨δ, hδ⟩ := hpdiv (Units.mk0 (valuation K c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp ?_⟩
    rw [← map_pow, show δ.1 ^ p = valuation K c from congrArg Units.val hδ,
      mapValueGroupWithZero_valuation, hc, hvy], fun y ↦ by
    have := finite_residueField_extension (K := K) (L := L)
    have hint : IsIntegral 𝓀[K] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[K] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[K] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp (dvd_iff_isRoot.mpr hc)).resolve_left
          (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[K] y; rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

section PerfectHullArtinSchreier

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "K" => ratFuncPerfectHull k
local notation "Kbar" => AlgebraicClosure (ratFuncPerfectHull k)

/-- Over `K = k(t)^{1/p^∞}`, for `¬ p ∣ m`, `ϑ ∉ K` (Kuhlmann, §14.9, Example 14.30). -/
theorem not_mem_ratFuncPerfectHull_of_artinSchreier_inv_pow {m : ℕ} (hm : ¬ p ∣ m) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m))) :
    ϑ ∉ (⊥ : IntermediateField K Kbar) := by
  let := ratFuncValuativeRel k; have := charP_ratFunc k p
  obtain ⟨ha1, hnp⟩ := ratFunc_inv_pow_val_props (k := k) (p := p) hm
  exact not_mem_of_artinSchreier_of_isPurelyInseparable hϑ ha1 hnp

/-- Over `K = k(t)^{1/p^∞}`, for `¬ p ∣ m`, `[K(ϑ) : K] = p` (Kuhlmann, §14.9, Example 14.30). -/
theorem finrank_ratFuncPerfectHull_artinSchreier_inv_pow {m : ℕ} (hm : ¬ p ∣ m) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m))) :
    Module.finrank K K⟮ϑ⟯ = p :=
  have := charP_ratFuncPerfectHull k p
  (finrank_adjoin_eq_prime_of_artinSchreier hϑ
    (not_mem_ratFuncPerfectHull_of_artinSchreier_inv_pow hm hϑ)).1

/-- Over `K = k(t)^{1/p^∞}`, for `¬ p ∣ m`, `v` extends uniquely to `K(ϑ)` (Kuhlmann, §14.9). -/
theorem subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow {m : ℕ} (hm : ¬ p ∣ m)
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m))) :
    letI := ratFuncPerfectHullValuativeRel k; Subsingleton (extensions K K⟮ϑ⟯) := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k; have := charP_ratFunc k p
  obtain ⟨ha1, hnp⟩ := ratFunc_inv_pow_val_props (k := k) (p := p) hm
  exact subsingleton_extensions_artinSchreier_of_isPurelyInseparable hϑ ha1 hnp

/-- Over `K = k(t)^{1/p^∞}` with `k` alg. closed and `¬ p ∣ m`, `K(ϑ)/K` is immediate
(Kuhlmann, §14.9, Example 14.30). -/
theorem isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow [IsAlgClosed k] {m : ℕ} (hm : ¬ p ∣ m)
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m)))
    (v : letI := ratFuncPerfectHullValuativeRel k; extensions K K⟮ϑ⟯) :
    letI := ratFuncPerfectHullValuativeRel k; letI := v.1
    haveI : ValuativeExtension K K⟮ϑ⟯ := v.2; ValuativeExtension.IsImmediate K K⟮ϑ⟯ := by
  let := ratFuncPerfectHullValuativeRel k; let := v.1; have : ValuativeExtension K K⟮ϑ⟯ := v.2
  have := charP_ratFuncPerfectHull k p; have := isGalois_adjoin_artinSchreier hϑ
  have : FiniteDimensional K K⟮ϑ⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) ϑ)
  have := subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ
  have := isAlgClosed_residueField_ratFuncPerfectHull k (p := p)
  exact isImmediate_of_isGalois_of_subsingleton
    (finrank_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ)
    (valueGroup_ratFuncPerfectHull_p_divisible k (p := p))

/-- Over `K = k(t)^{1/p^∞}` with `k` alg. closed and `¬ p ∣ m`, `defect = p` (Kuhlmann, §14.9). -/
theorem defect_ratFuncPerfectHull_artinSchreier_inv_pow [IsAlgClosed k] {m : ℕ} (hm : ¬ p ∣ m)
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m)))
    (v : letI := ratFuncPerfectHullValuativeRel k; extensions K K⟮ϑ⟯) :
    letI := ratFuncPerfectHullValuativeRel k; defect K⟮ϑ⟯ v = (p : ℚ) := by
  let := ratFuncPerfectHullValuativeRel k
  have := subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ
  have : FiniteDimensional K K⟮ϑ⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) ϑ)
  let := v.1; have : ValuativeExtension K K⟮ϑ⟯ := v.2
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
    (isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ v)
  rw [defect_eq_finrank_div_of_subsingleton K⟮ϑ⟯ v,
    finrank_ratFuncPerfectHull_artinSchreier_inv_pow hm hϑ]
  change (p : ℚ) / ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

/-- `K = k(t)^{1/p^∞}` has no proper purely inseparable extensions (Kuhlmann, §14.9). -/
theorem not_exists_purelyInseparable_ratFuncPerfectHull :
    ∀ η : Kbar, η ^ p ∈ Set.range (algebraMap K Kbar) → η ∈ (⊥ : IntermediateField K Kbar) := by
  have := charP_ratFuncPerfectHull k p; have : PerfectRing K p := PerfectField.toPerfectRing p
  have := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  rintro η ⟨a, ha⟩; obtain ⟨b, hb⟩ := surjective_frobenius K p a
  refine IntermediateField.mem_bot.mpr ⟨b, frobenius_inj Kbar p ?_⟩
  simp only [frobenius_def]; rw [← map_pow, ← frobenius_def, hb, ha]

end PerfectHullArtinSchreier
end ValuativeRel
