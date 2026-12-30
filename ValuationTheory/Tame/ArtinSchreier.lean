/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AlgebraicallyMaximal
public import ValuationTheory.Tame.Diameter
public import ValuationTheory.Tame.PurelyWildConverse
public import ValuationTheory.Tame.Unramified
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Artin–Schreier extensions of henselian fields (Kuhlmann, §13.4)

For a henselian valued field `(K, v)` of characteristic `p > 0`, we formalize Kuhlmann §13.4 in
Mathlib's multiplicative valuation convention (additive `> 0`, `= 0`, `< 0`, `≤ 0`, and maximal
elements correspond to multiplicative `< 1`, `= 1`, `> 1`, `≥ 1`, and least elements):

* `ValuativeRel.adjoin_eq_of_artinSchreier_sub_mem` (**Lemma 13.15**),
* `ValuativeRel.one_lt_valuation_of_irreducible_artinSchreierPoly` (**Lemma 13.16**),
* `ValuativeRel.adjoin_eq_of_valuation_sub_lt_one`,
  `ValuativeRel.adjoin_eq_of_valuation_sub_le_one` (**Corollary 13.17**),
* `ValuativeRel.isPurelyWild_of_not_isTame_artinSchreier`.

**Lemma 13.18** is formalized in `ValuationTheory/Tame/ArtinSchreierCases.lean`
(cases 1–2) and `ValuationTheory/Tame/ArtinSchreierImmediate.lean` (case 3).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.4 (Lemmas 13.15–13.17) and
  §9.1 (Example 9.3, Lemma 9.4).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Polynomial

/-- The Artin–Schreier polynomial `X ^ p - X - C a` (Kuhlmann, §13.4). -/
noncomputable def artinSchreierPoly (p : ℕ) {K : Type*} [CommRing K] (a : K) : K[X] :=
  X ^ p - X - C a

/-- The image `℘(K) = { c ^ p - c | c ∈ K }` of the Artin–Schreier operator (Kuhlmann, §13.4). -/
def artinSchreierRange (p : ℕ) (K : Type*) [CommRing K] : Set K :=
  Set.range fun c : K ↦ c ^ p - c

/-- A field `F` is **Artin–Schreier closed** (for a prime `p`) if `℘ : F → F` is surjective
(Kuhlmann, §13.4). -/
def IsArtinSchreierClosed (p : ℕ) (F : Type*) [Field F] : Prop :=
  Function.Surjective fun x : F ↦ x ^ p - x

variable {p : ℕ} [hp : Fact p.Prime]

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem artinSchreierPoly_monic {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (artinSchreierPoly p a).Monic := by
  refine ((monic_X_pow p).sub_of_left (by simpa using hp.out.one_lt)).sub_of_left ?_
  rw [degree_eq_natDegree (X_pow_sub_X_ne_zero hp.out.one_lt),
    natDegree_X_pow_sub_X hp.out.one_lt]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem artinSchreierPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (artinSchreierPoly p a).natDegree = p := by
  rw [artinSchreierPoly, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow_sub_X hp.out.one_lt
  · rw [natDegree_C, natDegree_X_pow_sub_X hp.out.one_lt]; exact hp.out.pos

omit hp in

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem artinSchreierPoly_derivative {R : Type*} [CommRing R] [CharP R p] (a : R) :
    derivative (artinSchreierPoly p a) = -1 := by
  simp [artinSchreierPoly, derivative_sub, derivative_X_pow]

omit hp in

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem artinSchreierPoly_separable {R : Type*} [CommRing R] [CharP R p] (a : R) :
    (artinSchreierPoly p a).Separable := by
  rw [separable_def', artinSchreierPoly_derivative]; exact ⟨0, -1, by simp⟩

private theorem roots_artinSchreierPoly {L : Type*} [Field L] [CharP L p] {a r : L}
    (hr : r ^ p - r = a) :
    (artinSchreierPoly p a).roots =
      (Finset.univ.map ⟨fun i : ZMod p ↦ r + ZMod.castHom (dvd_refl p) L i,
        fun _ _ h ↦ (ZMod.castHom (dvd_refl p) L).injective (add_left_cancel h)⟩).val := by
  refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ (artinSchreierPoly_separable a).ne_zero
  · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    change (artinSchreierPoly p a).IsRoot (r + ZMod.castHom (dvd_refl p) L i)
    simp only [IsRoot, artinSchreierPoly, eval_sub, eval_pow, eval_X, eval_C, add_pow_char]
    rw [← map_pow, ZMod.pow_card]; linear_combination hr
  · simp [artinSchreierPoly_natDegree, ZMod.card]

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem artinSchreier_eq_add_zmod {L : Type*} [Field L] [CharP L p]
    {x y : L} (h : x ^ p - x = y ^ p - y) :
    ∃ i : ZMod p, x = y + ZMod.castHom (dvd_refl p) L i := by
  have hmem : x ∈ (artinSchreierPoly p (y ^ p - y)).roots :=
    (mem_roots (artinSchreierPoly_separable _).ne_zero).mpr (by simp [IsRoot, artinSchreierPoly, h])
  rw [roots_artinSchreierPoly rfl] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
  exact ⟨i, hi.symm⟩

/-- If `ϑ ^ p - ϑ = a ∈ K` in characteristic `p`, then `K(ϑ) / K` is a finite Galois extension
(Kuhlmann, §13.4, preceding Lemma 13.15). -/
theorem isGalois_adjoin_artinSchreier {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] {a : K} {ϑ : L} (hϑ : ϑ ^ p - ϑ = algebraMap K L a) : IsGalois K K⟮ϑ⟯ := by
  have : CharP K⟮ϑ⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮ϑ⟯).injective p
  have haeval : aeval ϑ (artinSchreierPoly p a) = 0 := by simp [artinSchreierPoly, hϑ]
  have hint : IsIntegral K ϑ := ⟨artinSchreierPoly p a, artinSchreierPoly_monic a, haeval⟩
  have : FiniteDimensional K K⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsSeparable K K⟮ϑ⟯ :=
    (isSeparable_adjoin_iff_isSeparable (F := K) (E := L)).mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact (artinSchreierPoly_separable a).of_dvd (minpoly.dvd K ϑ haeval)
  have : Polynomial.IsSplittingField K K⟮ϑ⟯ (artinSchreierPoly p a) := by
    let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
    refine ⟨?_, ?_⟩
    · rw [show (artinSchreierPoly p a).map (algebraMap K K⟮ϑ⟯) =
          artinSchreierPoly p (algebraMap K K⟮ϑ⟯ a) by simp [artinSchreierPoly],
        splits_iff_card_roots, roots_artinSchreierPoly (Subtype.ext hϑ : ϑ' ^ p - ϑ' = _)]
      simp [artinSchreierPoly_natDegree, ZMod.card]
    · rw [eq_top_iff]; intro x _
      have hϑ_mem : ϑ' ∈ (artinSchreierPoly p a).rootSet K⟮ϑ⟯ := by
        rw [mem_rootSet_of_ne (artinSchreierPoly_monic a).ne_zero]
        exact Subtype.ext (by simp [artinSchreierPoly, ϑ', hϑ])
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hϑ_mem) ?_
      change x ∈ Algebra.adjoin K {(IntermediateField.adjoin.powerBasis hint).gen}
      rw [(IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top]; trivial
  have : Normal K K⟮ϑ⟯ := Normal.of_isSplittingField (artinSchreierPoly p a)
  exact ⟨⟩

/-- **Kuhlmann, §13.4, Lemma 13.15**: if `char K = p > 0` and `b - a ∈ ℘(K)`, then any roots
`ϑ, η` of `X^p - X - a` and `X^p - X - b` generate the same Galois extension `K(ϑ) = K(η)`. -/
theorem adjoin_eq_of_artinSchreier_sub_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] {a b : K} {ϑ η : L}
    (hϑ : ϑ ^ p - ϑ = algebraMap K L a) (hη : η ^ p - η = algebraMap K L b)
    (hsub : b - a ∈ artinSchreierRange p K) : K⟮ϑ⟯ = K⟮η⟯ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨c, hc⟩ := hsub
  have hϑc : (ϑ + algebraMap K L c) ^ p - (ϑ + algebraMap K L c) = algebraMap K L b := by
    rw [add_pow_char]; have h1 := congrArg (algebraMap K L) hc.symm
    simp only [map_sub, map_pow] at h1; linear_combination hϑ - h1
  obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (hη.trans hϑc.symm)
  have hi_mem : ZMod.castHom (dvd_refl p) L i = algebraMap K L (ZMod.castHom (dvd_refl p) K i) := by
    rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
  have hη_eq : η = ϑ + algebraMap K L (c + ZMod.castHom (dvd_refl p) K i) := by
    rw [hi, hi_mem, map_add, add_assoc]
  refine le_antisymm ?_ ?_
  · rw [adjoin_simple_le_iff, show ϑ = η - algebraMap K L (c + ZMod.castHom (dvd_refl p) K i) by
      linear_combination -hη_eq]
    exact sub_mem (mem_adjoin_simple_self K η) (IntermediateField.algebraMap_mem K⟮η⟯ _)
  · rw [adjoin_simple_le_iff, hη_eq]
    exact add_mem (mem_adjoin_simple_self K ϑ) (IntermediateField.algebraMap_mem K⟮ϑ⟯ _)

/-- For `ϑ ^ p - ϑ = a ∈ K` with `ϑ ∉ K`, `[K(ϑ) : K] = p` and `X ^ p - X - a` is irreducible
(the minimal polynomial of `ϑ`). (Kuhlmann, Lemma 13.15) -/
theorem finrank_adjoin_eq_prime_of_artinSchreier {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] {a : K} {ϑ : L} (hϑ : ϑ ^ p - ϑ = algebraMap K L a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K L)) :
    Module.finrank K K⟮ϑ⟯ = p ∧ minpoly K ϑ = artinSchreierPoly p a ∧
      Irreducible (artinSchreierPoly p a) := by
  have : CharP K⟮ϑ⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮ϑ⟯).injective p
  have : IsGalois K K⟮ϑ⟯ := isGalois_adjoin_artinSchreier hϑ
  have haeval : aeval ϑ (artinSchreierPoly p a) = 0 := by simp [artinSchreierPoly, hϑ]
  have hint : IsIntegral K ϑ := ⟨artinSchreierPoly p a, artinSchreierPoly_monic a, haeval⟩
  have : FiniteDimensional K K⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional hint
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap K K⟮ϑ⟯ a := Subtype.ext hϑ
  have hshift : ∀ σ : K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯,
      ∃ i : ZMod p, σ ϑ' = ϑ' + ZMod.castHom (dvd_refl p) K⟮ϑ⟯ i := fun σ ↦
    artinSchreier_eq_add_zmod (by rw [← map_pow, ← map_sub, hϑ', σ.commutes])
  let φ : (K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯) → ZMod p := fun σ ↦ (hshift σ).choose
  have hφ : ∀ σ, σ ϑ' = ϑ' + ZMod.castHom (dvd_refl p) K⟮ϑ⟯ (φ σ) := fun σ ↦ (hshift σ).choose_spec
  have hφ_inj : Function.Injective φ := fun σ τ hστ ↦ AlgEquiv.ext fun x ↦
    congrArg (fun f : K⟮ϑ⟯ →ₐ[K] K⟮ϑ⟯ ↦ f x) <|
      (IntermediateField.adjoin.powerBasis hint).algHom_ext (f := σ.toAlgHom) (g := τ.toAlgHom)
        (by change σ ϑ' = τ ϑ'; rw [hφ σ, hφ τ, hστ])
  have hφ_mul : ∀ σ τ, φ (σ * τ) = φ σ + φ τ := fun σ τ ↦ by
    apply (ZMod.castHom (dvd_refl p) K⟮ϑ⟯).injective; apply add_left_cancel (a := ϑ')
    have h1 : (σ * τ) ϑ' = σ (τ ϑ') := rfl
    have hσz : σ (ZMod.castHom (dvd_refl p) K⟮ϑ⟯ (φ τ)) = ZMod.castHom (dvd_refl p) K⟮ϑ⟯ (φ τ) := by
      rw [← ZMod.natCast_zmod_val (φ τ), map_natCast, map_natCast]
    rw [hφ (σ * τ), hφ τ, map_add, hφ σ, hσz] at h1; rw [map_add]; linear_combination h1
  let ψ : (K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯) →* Multiplicative (ZMod p) :=
    ⟨⟨fun σ ↦ Multiplicative.ofAdd (φ σ), by
      change Multiplicative.ofAdd (φ 1) = Multiplicative.ofAdd 0; congr 1
      have h1 := hφ 1; rw [AlgEquiv.one_apply] at h1
      exact (ZMod.castHom (dvd_refl p) K⟮ϑ⟯).injective (by rw [map_zero]; linear_combination -h1)⟩,
      fun σ τ ↦ by simp [hφ_mul]⟩
  have hsub := Subgroup.card_subgroup_dvd_card ψ.range
  rw [← Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
      ⟨fun _ _ h ↦ hφ_inj (Multiplicative.ofAdd.injective (congrArg Subtype.val h)),
        ψ.rangeRestrict_surjective⟩), IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
    ZMod.card] at hsub
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (hp.out.eq_one_or_self_of_dvd _ hsub).resolve_left
    fun h1 ↦ hmem ((IntermediateField.finrank_eq_one_iff.mp h1) ▸ mem_adjoin_simple_self K ϑ)
  have hmin : minpoly K ϑ = artinSchreierPoly p a :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (artinSchreierPoly_monic a) (minpoly.dvd K ϑ haeval)
      (by rw [artinSchreierPoly_natDegree, ← IntermediateField.adjoin.finrank hint, hdeg])).symm
  exact ⟨hdeg, hmin, hmin ▸ minpoly.irreducible hint⟩

end Polynomial

section Henselian

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

omit [IsHenselian K] hp in
private theorem charP_integer : CharP 𝒪[K] p :=
  ⟨fun n ↦ by simp [← Subtype.coe_inj, CharP.cast_eq_zero_iff K p]⟩

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem charP_residueField : CharP 𝓀[K] p := by
  have : CharP 𝒪[K] p := charP_integer
  have hp0 : (p : 𝓀[K]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[K]), CharP.cast_eq_zero 𝒪[K] p, map_zero]
  have hne1 : ringChar 𝓀[K] ≠ 1 := fun h1 ↦ (one_ne_zero : (1 : 𝓀[K]) ≠ 0) (by
    simpa using (ringChar.spec 𝓀[K] 1).mpr (by rw [h1]))
  exact ((hp.out.eq_one_or_self_of_dvd _ (ringChar.dvd hp0)).resolve_left hne1) ▸
    ringChar.charP 𝓀[K]

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem ringChar_residueField : ringChar 𝓀[K] = p :=
  @ringChar.eq 𝓀[K] _ p charP_residueField

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem ringExpChar_residueField : ringExpChar 𝓀[K] = p := by
  rw [ringExpChar, ringChar_residueField, max_eq_left hp.out.one_le]

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem mem_integer_iff_valuation_le_one {F : Type*} [Field F] [ValuativeRel F] {x : F} :
    x ∈ 𝒪[F] ↔ valuation F x ≤ 1 := Iff.rfl

/-- Helper for Kuhlmann Lemma 13.15. -/
theorem mem_maximalIdeal_iff_valuation_lt_one {F : Type*} [Field F] [ValuativeRel F]
    (x : 𝒪[F]) : x ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ valuation F x.1 < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hnu ↦ lt_of_le_of_ne (mem_integer_iff_valuation_le_one.mp x.2) fun h1 ↦ hnu ?_,
      fun hlt ⟨u, hu⟩ ↦ ?_⟩
  · have hx0 : x.1 ≠ 0 := (Valuation.ne_zero_iff _).mp (h1.symm ▸ one_ne_zero)
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨x.1⁻¹, mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, h1, inv_one])⟩,
        Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · subst hu
    have h1 : valuation F (u.1 : F) * valuation F (u.inv : F) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.val_inv, OneMemClass.coe_one, map_one]
    have hpos : 0 < valuation F (u.inv : F) := by
      by_contra h0; rw [not_lt, le_zero_iff] at h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact ((mul_lt_mul_of_pos_right hlt hpos).trans_le
      (by rw [one_mul]; exact mem_integer_iff_valuation_le_one.mp u.inv.2)).ne h1

/-- **Kuhlmann, §9.1, Example 9.3**: Hensel lifting for `X^p - X - a`. -/
theorem exists_artinSchreier_root_of_residue_root (a : 𝒪[K])
    (hres : ∃ r : 𝓀[K], r ^ p - r = IsLocalRing.residue 𝒪[K] a) : ∃ b : 𝒪[K], b ^ p - b = a := by
  have : CharP 𝒪[K] p := charP_integer
  have : HenselianLocalRing 𝒪[K] := IsHenselian.henselianLocalRing
  obtain ⟨r, hr⟩ := hres; obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective r
  have heval : (artinSchreierPoly p a).eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [artinSchreierPoly, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hr,
      sub_self]
  obtain ⟨b, hb_root, -⟩ := HenselianLocalRing.is_henselian (artinSchreierPoly p a)
    (artinSchreierPoly_monic a) a₀ heval
    (by rw [artinSchreierPoly_derivative, eval_neg, eval_one]; exact isUnit_one.neg)
  exact ⟨b, sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hb_root)⟩

/-- **Kuhlmann, §9.1, Lemma 9.4 (part 1)**: `𝓂[K] ⊆ ℘(K)` (multiplicatively `v(a) < 1`). -/
theorem mem_artinSchreierRange_of_valuation_lt_one {a : K} (ha : valuation K a < 1) :
    a ∈ artinSchreierRange p K := by
  have haO : a ∈ 𝒪[K] := mem_integer_iff_valuation_le_one.mpr ha.le
  have hres : IsLocalRing.residue 𝒪[K] ⟨a, haO⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff_valuation_lt_one _).mpr ha)
  obtain ⟨b, hb⟩ := exists_artinSchreier_root_of_residue_root ⟨a, haO⟩
    ⟨0, by simp [hres, zero_pow hp.out.ne_zero]⟩
  exact ⟨b.1, congrArg Subtype.val hb⟩

/-- **Kuhlmann, §9.1, Lemma 9.4 (part 2)**: if `𝓀[K]` is Artin–Schreier closed, `𝒪[K] ⊆ ℘(K)`. -/
theorem mem_artinSchreierRange_of_valuation_le_one (hAS : IsArtinSchreierClosed p 𝓀[K])
    {a : K} (ha : valuation K a ≤ 1) : a ∈ artinSchreierRange p K := by
  have haO : a ∈ 𝒪[K] := mem_integer_iff_valuation_le_one.mpr ha
  obtain ⟨b, hb⟩ := exists_artinSchreier_root_of_residue_root ⟨a, haO⟩
    (hAS (IsLocalRing.residue 𝒪[K] ⟨a, haO⟩))
  exact ⟨b.1, congrArg Subtype.val hb⟩

/-- **Kuhlmann, §13.4, (13.6)–(13.7)**: `1 < v(x ^ p - x)` (additive `< 0`) implies
`1 < v(x)` and `v(x) ^ p = v(x ^ p - x)`. -/
theorem one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier {F : Type*} [Field F] [ValuativeRel F]
    {x : F} (h : 1 < valuation F (x ^ p - x)) :
    1 < valuation F x ∧ valuation F x ^ p = valuation F (x ^ p - x) := by
  have hx1 : 1 < valuation F x := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Valuation.map_sub_le (valuation F)
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hle) h
  exact ⟨hx1, by
    rw [Valuation.map_sub_eq_of_lt_left (valuation F)
      (by rw [map_pow]; exact lt_self_pow₀ hx1 hp.out.one_lt), map_pow]⟩

/-- **Kuhlmann, §13.4, (13.5)–(13.6)**: `v(x ^ p - x) = 1` (additive `0`) implies `v(x) = 1`. -/
theorem valuation_eq_one_of_artinSchreier_eq_one {F : Type*} [Field F] [ValuativeRel F]
    {x : F} (h : valuation F (x ^ p - x) = 1) : valuation F x = 1 := by
  rcases lt_trichotomy (valuation F x) 1 with hlt | heq | hgt
  · have hx0 : 0 < valuation F x := by
      by_contra h0
      have hx : x = 0 := (Valuation.zero_iff _).mp (le_antisymm (not_lt.mp h0) zero_le)
      rw [hx, zero_pow hp.out.ne_zero, sub_self, map_zero] at h; exact zero_ne_one h
    rw [Valuation.map_sub_eq_of_lt_right (valuation F)
      (by rw [map_pow]; exact pow_lt_self_of_lt_one₀ hx0 hlt hp.out.one_lt)] at h
    exact (hlt.ne h).elim
  · exact heq
  · rw [Valuation.map_sub_eq_of_lt_left (valuation F)
      (by rw [map_pow]; exact lt_self_pow₀ hgt hp.out.one_lt), map_pow] at h
    exact ((one_lt_pow₀ hgt hp.out.ne_zero).ne' h).elim

/-- **Kuhlmann, §13.4, Lemma 13.16**: every irreducible Artin–Schreier polynomial `X ^ p - X - a`
over a henselian field `(K, v)` of characteristic `p` with Artin–Schreier closed residue field
satisfies `1 < v(a)` (additive `v(a) < 0`). -/
theorem one_lt_valuation_of_irreducible_artinSchreierPoly (hAS : IsArtinSchreierClosed p 𝓀[K])
    {a : K} (hirr : Irreducible (artinSchreierPoly p a)) : 1 < valuation K a := by
  by_contra hle; push Not at hle
  obtain ⟨c, hc⟩ := mem_artinSchreierRange_of_valuation_le_one hAS hle
  rcases hirr.dvd_iff.mp (dvd_iff_isRoot.mpr (by simp [IsRoot, artinSchreierPoly, hc] :
      (artinSchreierPoly p a).IsRoot c)) with h1 | ⟨u, hu⟩
  · simpa using Polynomial.natDegree_eq_zero_of_isUnit h1
  · have hdeg := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (artinSchreierPoly_monic a).ne_zero u.ne_zero,
      artinSchreierPoly_natDegree, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero,
      natDegree_X_sub_C] at hdeg
    exact hp.out.ne_one hdeg

/-- **Kuhlmann, §13.4, Corollary 13.17 (part 1)**: `a ≡ b (mod 𝓂[K])` (`v(b - a) < 1`) implies
`K(ϑ) = K(η)`. -/
theorem adjoin_eq_of_valuation_sub_lt_one {a b : K} {ϑ η : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hη : η ^ p - η = algebraMap K K̃ b)
    (hsub : valuation K (b - a) < 1) : K⟮ϑ⟯ = K⟮η⟯ :=
  adjoin_eq_of_artinSchreier_sub_mem hϑ hη (mem_artinSchreierRange_of_valuation_lt_one hsub)

/-- **Kuhlmann, §13.4, Corollary 13.17 (part 2)**: if `𝓀[K]` is Artin–Schreier closed and
`a ≡ b (mod 𝒪[K])` (`v(b - a) ≤ 1`), then `K(ϑ) = K(η)`. -/
theorem adjoin_eq_of_valuation_sub_le_one (hAS : IsArtinSchreierClosed p 𝓀[K])
    {a b : K} {ϑ η : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hη : η ^ p - η = algebraMap K K̃ b)
    (hsub : valuation K (b - a) ≤ 1) : K⟮ϑ⟯ = K⟮η⟯ :=
  adjoin_eq_of_artinSchreier_sub_mem hϑ hη (mem_artinSchreierRange_of_valuation_le_one hAS hsub)

private theorem finrank_dvd_of_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E M : IntermediateField F L} [FiniteDimensional F M] (hEM : E ≤ M) :
    Module.finrank F E ∣ Module.finrank F M := by
  let : Algebra E M := RingHom.toAlgebra (IntermediateField.inclusion hEM).toRingHom
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨Module.finrank E M, (Module.finrank_mul_finrank F E M).symm⟩

/-- **Kuhlmann, §13.4** (paragraph after Lemma 13.16): a non-tame Artin–Schreier extension of a
henselian field of characteristic `p` is purely wild. -/
theorem isPurelyWild_of_not_isTame_artinSchreier {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (hnt : ¬ IsTame K K⟮ϑ⟯) : IsPurelyWild K K⟮ϑ⟯ := by
  apply isPurelyWild_of_inf_absoluteRamificationField_eq_bot
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  rcases hp.out.eq_one_or_self_of_dvd _ (hdeg ▸ finrank_dvd_of_le
      (inf_le_left : K⟮ϑ⟯ ⊓ absoluteRamificationField K ≤ K⟮ϑ⟯)) with h1 | hp_eq
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    have hEeq := IntermediateField.eq_of_le_of_finrank_eq
      (inf_le_left : K⟮ϑ⟯ ⊓ absoluteRamificationField K ≤ K⟮ϑ⟯) (hp_eq.trans hdeg.symm)
    exact hnt (IsTame.of_le isTame_absoluteRamificationField (hEeq ▸ inf_le_right))

end Henselian

end ValuativeRel
