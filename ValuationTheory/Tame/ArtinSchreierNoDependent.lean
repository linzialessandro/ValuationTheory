/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierCompletion
public import ValuationTheory.Tame.SeparablyTame

/-!
# Fields without dependent Artin–Schreier defect extensions (Kuhlmann, §14.5)

Formalization of Kuhlmann's *Valuation Theory*, §14.5:
* **Corollary 14.20** (`inCompletion_of_pow_mem_of_isImmediate`,
  `inCompletion_of_isPurelyInseparable_of_isImmediate`).
* **Lemma 14.21** (`IsArtinSchreierClosed.of_isDenseIn`,
  `HasNoDependentArtinSchreierDefect.of_isDenseIn`,
  `HasNoIndependentArtinSchreierDefect.of_isDenseIn`).
* **Corollary 14.22** (`IsSeparableAlgebraicallyMaximal.hasNoDependentArtinSchreierDefect`,
  `IsSeparableAlgebraicallyMaximal.hasNoIndependentArtinSchreierDefect`,
  `eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`,
  `IsSeparableAlgebraicallyMaximal.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn`).
* **Theorem at end of §14.5** (`IsArtinSchreierClosed.perfectField_of_isDenseIn`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.5 (Corollary 14.20, Lemma 14.21,
  Corollary 14.22, and the theorem at the end of §14.5).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel
universe u
namespace ValuativeRel

section Definitions

/-- A henselian valued field `(K, v)` of characteristic `p > 0` has **no dependent Artin–Schreier
defect extensions** if no immediate Artin–Schreier extension of `K` is dependent
(Kuhlmann, §14.5). -/
def HasNoDependentArtinSchreierDefect (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ (a : K) (ϑ : AlgebraicClosure K),
    ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) a →
    ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) →
    IsImmediateIn K K⟮ϑ⟯ → ¬ IsDependentArtinSchreierDefect p ϑ

/-- A henselian valued field `(K, v)` of characteristic `p > 0` has **no independent
Artin–Schreier defect extensions** if no immediate Artin–Schreier extension of `K` is independent
(Kuhlmann, §14.5). -/
def HasNoIndependentArtinSchreierDefect (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ (a : K) (ϑ : AlgebraicClosure K),
    ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) a →
    ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) →
    IsImmediateIn K K⟮ϑ⟯ → ¬ IsIndependentArtinSchreierDefect p ϑ

/-- A valued subfield `(K, v)` is **dense** in a valued extension `(L, v)` if every `x ∈ L` can
be approximated arbitrarily closely by elements of `K` with respect to the value group of `K`
(Kuhlmann, §14.5). -/
def IsDenseIn (K L : Type u) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] : Prop :=
  ∀ x : L, ∀ γ : (ValueGroupWithZero K)ˣ, ∃ c : K,
    valuation L (x - algebraMap K L c) <
      ValuativeExtension.mapValueGroupWithZero K L (γ : ValueGroupWithZero K)

/-- A henselian valued field `(L, v)` is **complete in its algebraic closure** if every element
of `L̃` lying in the completion `L^c` already belongs to `L` (Kuhlmann, §14.5). -/
def IsCompleteInAlgClosure (L : Type u) [Field L] [ValuativeRel L] [IsHenselian L] : Prop :=
  ∀ x : AlgebraicClosure L, InCompletion L x → x ∈ (⊥ : IntermediateField L (AlgebraicClosure L))

end Definitions
section Helpers
private theorem isImmediateIn_of_le {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {A B : IntermediateField K (AlgebraicClosure K)} (hAB : A ≤ B) (himm : IsImmediateIn K B) :
    IsImmediateIn K A := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap A (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap B (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField A
  have := valuativeExtension_of_intermediateField B
  let : Algebra A B := (inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have := valExtOfLe hAB
  refine ⟨fun γ ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := valuation_surjective (K := A) γ
    obtain ⟨k, hk⟩ := himm.1 (valuation B (algebraMap A B a))
    obtain ⟨c, rfl⟩ := valuation_surjective (K := K) k
    refine ⟨valuation K c, (mapValueGroupWithZero_strictMono (A := A) (B := B)).injective ?_⟩
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply K A B,
      ← mapValueGroupWithZero_valuation (A := K) (B := B), hk]
  · obtain ⟨x, hx⟩ := himm.2 (algebraMap 𝓀[A] 𝓀[B] y)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨IsLocalRing.residue 𝒪[K] r, (algebraMap 𝓀[A] 𝓀[B]).injective ?_⟩
    have hcomp : algebraMap 𝓀[K] 𝓀[B] (IsLocalRing.residue 𝒪[K] r) =
        algebraMap 𝓀[A] 𝓀[B] (algebraMap 𝓀[K] 𝓀[A] (IsLocalRing.residue 𝒪[K] r)) := by
      change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[B]) (IsLocalRing.residue 𝒪[K] r) =
        IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B])
          (IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[A]) (IsLocalRing.residue 𝒪[K] r))
      simp [IsLocalRing.ResidueField.map_residue,
        ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[A] 𝒪[B]]
    exact hcomp.symm.trans hx

private theorem inCompletion_of_mem_bot {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {x : AlgebraicClosure K} (hx : x ∈ (⊥ : IntermediateField K (AlgebraicClosure K))) :
    InCompletion K x := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  obtain ⟨c, hc⟩ := mem_bot.mp hx; intro γ; refine ⟨c, ?_⟩
  simpa [hc] using mapValueGroupWithZero_strictMono (A := K) (B := AlgebraicClosure K)
    (zero_lt_iff.mpr γ.ne_zero)

private theorem exists_artinSchreier_root {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime]
    (a : F) : ∃ ϑ : AlgebraicClosure F, ϑ ^ p - ϑ = algebraMap F (AlgebraicClosure F) a := by
  let b : AlgebraicClosure F := algebraMap F (AlgebraicClosure F) a
  obtain ⟨ϑ, hϑ⟩ := IsAlgClosed.exists_root (artinSchreierPoly p b) (by
    rw [degree_eq_natDegree (artinSchreierPoly_monic (R := AlgebraicClosure F) (p := p) b).ne_zero,
      artinSchreierPoly_natDegree (R := AlgebraicClosure F) (p := p) b]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨ϑ, sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hϑ)⟩

/-- For a henselian valued field `(L, v)` of characteristic `p > 0` and `d ∈ L` with `v(d) < 1`,
there exists `u ∈ L` such that `u ^ p - u = d` and `v(u) < 1`. (Kuhlmann, Corollary 14.20) -/
theorem exists_artinSchreier_root_lt_one_of_valuation_lt_one
    {L : Type u} [Field L] [ValuativeRel L] [IsHenselian L]
    {p : ℕ} [hp : Fact p.Prime] [CharP L p] {d : L} (hd : valuation L d < 1) :
    ∃ u : L, u ^ p - u = d ∧ valuation L u < 1 := by
  have : CharP 𝒪[L] p := ⟨fun n ↦ by simp [← Subtype.coe_inj, CharP.cast_eq_zero_iff L p]⟩
  have : HenselianLocalRing 𝒪[L] := IsHenselian.henselianLocalRing
  let dO : 𝒪[L] := ⟨d, mem_integer_iff_valuation_le_one.mpr hd.le⟩
  have heval : (artinSchreierPoly p dO).eval 0 ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [mem_maximalIdeal_iff_valuation_lt_one]
    simpa [artinSchreierPoly, zero_pow hp.out.ne_zero, Valuation.map_neg] using hd
  obtain ⟨b, hb_root, hb_sub⟩ := HenselianLocalRing.is_henselian (artinSchreierPoly p dO)
    (artinSchreierPoly_monic dO) 0 heval
    (by rw [artinSchreierPoly_derivative, eval_neg, eval_one]; exact isUnit_one.neg)
  refine ⟨b.1, congrArg Subtype.val (sub_eq_zero.mp (by
    simpa [IsRoot.def, artinSchreierPoly] using hb_root)), ?_⟩
  rw [sub_zero] at hb_sub; exact (mem_maximalIdeal_iff_valuation_lt_one b).mp hb_sub
end Helpers

section Corollary14_20
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, §14.5, Corollary 14.20** (element form): if a henselian valued field `(K, v)` of
characteristic `p > 0` has no dependent Artin–Schreier defect extensions and `η₀ ∈ K̃` satisfies
`η₀ ^ (p ^ n) ∈ K` with `K(η₀) / K` immediate, then `η₀ ∈ K^c`. -/
theorem inCompletion_of_pow_mem_of_isImmediate
    (hnd : HasNoDependentArtinSchreierDefect K p) {η₀ : K̃}
    (hn : ∃ n : ℕ, η₀ ^ (p ^ n) ∈ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η₀⟯) : InCompletion K η₀ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  by_contra hnc; classical
  have hex : ∃ n : ℕ, InCompletion K (η₀ ^ (p ^ n)) :=
    let ⟨n, hn⟩ := hn; ⟨n, inCompletion_of_mem_bot hn⟩
  set m := Nat.find hex
  have hm : InCompletion K (η₀ ^ (p ^ m)) := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h0 ↦ hnc (by simpa [h0] using hm)
  set η₁ : K̃ := η₀ ^ (p ^ (m - 1))
  have hη₁_nc : ¬ InCompletion K η₁ :=
    Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
  have hη₁_p : InCompletion K (η₁ ^ p) := by
    rwa [show η₁ ^ p = η₀ ^ (p ^ m) by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]]
  have hη₁_mem : η₁ ∉ (⊥ : IntermediateField K K̃) := fun h ↦ hη₁_nc (inCompletion_of_mem_bot h)
  have hη₁_imm : IsImmediateIn K K⟮η₁⟯ :=
    isImmediateIn_of_le (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self K η₀) _)) himm
  have hη₁_nc' := hη₁_nc; unfold InCompletion at hη₁_nc'; push Not at hη₁_nc'
  obtain ⟨γ, hγ⟩ := hη₁_nc'; obtain ⟨b, hb⟩ := hη₁_p (γ ^ p)
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ b) hp.out.pos
  have hdiff : valuation K̃ (η₁ - η) < mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
    by_contra hge; push Not at hge
    have hpow := pow_le_pow_left₀ zero_le hge p
    rw [← map_pow, ← map_pow, sub_pow_char, hη] at hpow
    rw [Units.val_pow_eq_pow_val] at hb; exact not_lt_of_ge hpow hb
  have hlt (c : K) : valuation K̃ (η₁ - η) < valuation K̃ (η₁ - algebraMap K K̃ c) :=
    hdiff.trans_le (hγ c)
  have hveq (c : K) :
      valuation K̃ (η₁ - algebraMap K K̃ c) = valuation K̃ (η - algebraMap K K̃ c) :=
    approxEquiv_valuation_sub_eq ⟨fun c ↦ (hlt c).le, hlt⟩ c
  have hη_nc : ¬ InCompletion K η := fun h ↦
    let ⟨c, hc⟩ := h γ; not_lt_of_ge (hγ c) (by rwa [hveq c])
  have hη_mem : η ∉ (⊥ : IntermediateField K K̃) := fun h ↦ hη_nc (inCompletion_of_mem_bot h)
  have hno_η (c : K) : ∃ c₁ : K,
      valuation K̃ (η - algebraMap K K̃ c₁) < valuation K̃ (η - algebraMap K K̃ c) :=
    let ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hη₁_mem hη₁_imm c
    ⟨c₁, by rwa [← hveq c₁, ← hveq c]⟩
  obtain ⟨a, ϑ, hϑ, hϑ_mem, hϑ_imm, hdep⟩ := exists_dependentArtinSchreierDefect_of_not_inCompletion
    hη hη_mem (isImmediate_adjoin_of_pow_mem_of_no_least hη hη_mem hno_η) hη_nc
  exact hnd a ϑ hϑ hϑ_mem hϑ_imm hdep

/-- **Kuhlmann, §14.5, Corollary 14.20**: if a henselian valued field `(K, v)` of characteristic
`p > 0` has no dependent Artin–Schreier defect extensions, then every immediate purely inseparable
algebraic extension `E / K` is contained in the completion `K^c`. -/
theorem inCompletion_of_isPurelyInseparable_of_isImmediate
    (hnd : HasNoDependentArtinSchreierDefect K p) {E : IntermediateField K K̃}
    (hpi : IsPurelyInseparable K E) (himm : IsImmediateIn K E) {x : K̃} (hx : x ∈ E) :
    InCompletion K x := by
  have : ExpChar K p := .prime hp.out
  obtain ⟨n, c, hc⟩ := (isPurelyInseparable_iff_pow_mem K p).mp hpi ⟨x, hx⟩
  exact inCompletion_of_pow_mem_of_isImmediate hnd
    ⟨n, mem_bot.mpr ⟨c, by simpa using congrArg Subtype.val hc⟩⟩
    (isImmediateIn_of_le (adjoin_simple_le_iff.mpr hx) himm)
end Corollary14_20

section Lemma14_21
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [IsHenselian K] [IsHenselian L] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "K̃" => AlgebraicClosure K
local notation "L̃" => AlgebraicClosure L

private theorem exists_artinSchreier_approx_of_isDenseIn [CharP L p]
    (hdense : IsDenseIn K L) {a : L} {ϑ : L̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap L L̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField L L̃))
    (himm : IsImmediateIn L L⟮ϑ⟯) :
    ∃ (a₀ : K) (ϑ₀ : K̃),
      ϑ₀ ^ p - ϑ₀ = algebraMap K K̃ a₀ ∧ ϑ₀ ∉ (⊥ : IntermediateField K K̃) ∧
      IsImmediateIn K K⟮ϑ₀⟯ ∧
      ((letI := absoluteValuativeRel L; IsIdempotentDistance p ϑ) ↔
        (letI := absoluteValuativeRel K; IsIdempotentDistance p ϑ₀)) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : CharP L̃ p := charP_of_injective_algebraMap (algebraMap L L̃).injective p
  let φ : K̃ →ₐ[K] L̃ := IsAlgClosed.lift
  have hcomap : ValuativeRel.comap φ.toRingHom = absoluteValuativeRel K := by
    let w : extensions K K̃ := ⟨ValuativeRel.comap φ.toRingHom, by
      let := ValuativeRel.comap φ.toRingHom
      exact ⟨fun x y ↦ by
        rw [ValuativeRel.comap_vle_iff]
        change φ (algebraMap K K̃ x) ≤ᵥ φ (algebraMap K K̃ y) ↔ _
        rw [φ.commutes x, φ.commutes y, IsScalarTower.algebraMap_apply K L L̃ x,
          IsScalarTower.algebraMap_apply K L L̃ y, (valuation L̃).vle_iff_le,
          ← mapValueGroupWithZero_valuation (A := L) (B := L̃),
          ← mapValueGroupWithZero_valuation (A := L) (B := L̃),
          (mapValueGroupWithZero_strictMono (A := L) (B := L̃)).le_iff_le,
          ← mapValueGroupWithZero_valuation (A := K) (B := L),
          ← mapValueGroupWithZero_valuation (A := K) (B := L),
          (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le,
          ← (valuation K).vle_iff_le]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian K w).symm
  let : Algebra K̃ L̃ := RingHom.toAlgebra φ.toRingHom
  have hφ_ext : ValuativeExtension K̃ L̃ := ⟨fun x y ↦ by
    change (absoluteValuativeRel L).vle (φ x) (φ y) ↔ (absoluteValuativeRel K).vle x y
    rw [← hcomap, ValuativeRel.comap_vle_iff]; rfl⟩
  let m := mapValueGroupWithZero K̃ L̃
  have hm_val (x : K̃) : m (valuation K̃ x) = valuation L̃ (φ x) :=
    mapValueGroupWithZero_valuation (A := K̃) (B := L̃) x
  obtain ⟨a₀, ha₀⟩ := hdense a 1; rw [Units.val_one, map_one] at ha₀
  obtain ⟨u, hu_eq, hu_lt⟩ := exists_artinSchreier_root_lt_one_of_valuation_lt_one (p := p) ha₀
  set ϑ' : L̃ := ϑ - algebraMap L L̃ u
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap L L̃ (algebraMap K L a₀) := by
    have huL := congrArg (algebraMap L L̃) hu_eq; simp only [map_sub, map_pow] at huL
    simp only [ϑ', sub_pow_char]; linear_combination hϑ - huL
  obtain ⟨ϑ₀', hϑ₀'⟩ := exists_artinSchreier_root (p := p) a₀
  obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := ϑ') (y := φ ϑ₀') (by
    rw [hϑ', ← map_pow, ← map_sub, hϑ₀', φ.commutes a₀, IsScalarTower.algebraMap_apply K L L̃])
  set ϑ₀ : K̃ := ϑ₀' + ZMod.castHom (dvd_refl p) K̃ i
  have hφϑ₀ : φ ϑ₀ = ϑ' := by
    rw [hi, show ϑ₀ = ϑ₀' + ZMod.castHom (dvd_refl p) K̃ i from rfl, map_add,
      ← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
  have hϑ₀ : ϑ₀ ^ p - ϑ₀ = algebraMap K K̃ a₀ := by
    simp only [ϑ₀, add_pow_char]; rw [← map_pow, ZMod.pow_card]; linear_combination hϑ₀'
  have hϑ₀_mem : ϑ₀ ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := mem_bot.mp hbot
    refine hmem (mem_bot.mpr ⟨algebraMap K L c + u, ?_⟩)
    have h1 : φ ϑ₀ = algebraMap L L̃ (algebraMap K L c) := by
      rw [← hc, φ.commutes c, IsScalarTower.algebraMap_apply K L L̃]
    rw [map_add, ← h1, hφϑ₀]; simp only [ϑ', sub_add_cancel]
  have hge1 (c : L) : 1 ≤ valuation L̃ (ϑ - algebraMap L L̃ c) := by
    by_contra hlt; push Not at hlt
    have h1 : (ϑ - algebraMap L L̃ c) ^ p - (ϑ - algebraMap L L̃ c) =
        algebraMap L L̃ (a - (c ^ p - c)) := by
      rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ
    have hlt' : valuation L (a - (c ^ p - c)) < 1 :=
      (mapValueGroupWithZero_strictMono (A := L) (B := L̃)).lt_iff_lt.mp <| by
        rw [mapValueGroupWithZero_valuation, map_one, ← h1, sub_eq_add_neg]
        refine lt_of_le_of_lt (Valuation.map_add_le_max' (valuation L̃) _ _) (max_lt ?_ ?_)
        · change valuation L̃ _ < 1; rw [map_pow]; exact pow_lt_one₀ zero_le hlt hp.out.ne_zero
        · change valuation L̃ _ < 1; rwa [Valuation.map_neg]
    exact not_lt_of_ge (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨c, rfl⟩) hlt'
  have huL_lt : valuation L̃ (ϑ - φ ϑ₀) < 1 := by
    rw [show ϑ - φ ϑ₀ = algebraMap L L̃ u by rw [hφϑ₀]; simp only [ϑ', sub_sub_cancel],
      ← mapValueGroupWithZero_valuation (A := L) (B := L̃),
      ← map_one (mapValueGroupWithZero L L̃)]
    exact mapValueGroupWithZero_strictMono hu_lt
  have hveq_L (c : L) :
      valuation L̃ (φ ϑ₀ - algebraMap L L̃ c) = valuation L̃ (ϑ - algebraMap L L̃ c) := by
    rw [show φ ϑ₀ - algebraMap L L̃ c = (ϑ - algebraMap L L̃ c) - (ϑ - φ ϑ₀) by ring]
    exact Valuation.map_sub_eq_of_lt_left (valuation _) (huL_lt.trans_le (hge1 c))
  have hveq_K (c' : K) :
      m (valuation K̃ (ϑ₀ - algebraMap K K̃ c')) =
        valuation L̃ (ϑ - algebraMap L L̃ (algebraMap K L c')) := by
    rw [hm_val, map_sub, φ.commutes c', IsScalarTower.algebraMap_apply K L L̃, hveq_L]
  have hex_K (c : L) : ∃ c' : K,
      m (valuation K̃ (ϑ₀ - algebraMap K K̃ c')) = valuation L̃ (ϑ - algebraMap L L̃ c) := by
    obtain ⟨c', hc'⟩ := hdense c 1; rw [Units.val_one, map_one] at hc'
    refine ⟨c', ?_⟩; rw [hveq_K c']
    have hlt : valuation L̃ (algebraMap L L̃ (c - algebraMap K L c')) < 1 := by
      rw [← mapValueGroupWithZero_valuation (A := L) (B := L̃),
        ← map_one (mapValueGroupWithZero L L̃)]
      exact mapValueGroupWithZero_strictMono hc'
    rw [show ϑ - algebraMap L L̃ (algebraMap K L c') =
        (ϑ - algebraMap L L̃ c) - -(algebraMap L L̃ (c - algebraMap K L c')) by rw [map_sub]; ring]
    exact Valuation.map_sub_eq_of_lt_left (valuation _)
      (by rw [Valuation.map_neg]; exact hlt.trans_le (hge1 c))
  have hno_ϑ₀ (c' : K) : ∃ c₁' : K,
      valuation K̃ (ϑ₀ - algebraMap K K̃ c₁') < valuation K̃ (ϑ₀ - algebraMap K K̃ c') := by
    obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm (algebraMap K L c')
    obtain ⟨c₁', hc₁'⟩ := hex_K c₁
    refine ⟨c₁', (mapValueGroupWithZero_strictMono (A := K̃) (B := L̃)).lt_iff_lt.mp ?_⟩
    rw [hc₁', hveq_K c']; exact hc₁
  have hgt1_K (c' : K) : 1 < valuation K̃ (ϑ₀ - algebraMap K K̃ c') := by
    obtain ⟨c₁', hc₁'⟩ := hno_ϑ₀ c'
    refine lt_of_le_of_lt ?_ hc₁'
    refine (mapValueGroupWithZero_strictMono (A := K̃) (B := L̃)).le_iff_le.mp ?_
    rw [map_one, hveq_K c₁']; exact hge1 (algebraMap K L c₁')
  have hv_pow_K (c' : K) : valuation K̃ (ϑ₀ - algebraMap K K̃ c') ^ p =
      mapValueGroupWithZero K K̃ (valuation K (a₀ - (c' ^ p - c'))) := by
    set z : K̃ := ϑ₀ - algebraMap K K̃ c'
    have h1 : z ^ p - z = algebraMap K K̃ (a₀ - (c' ^ p - c')) := by
      simp only [z, sub_pow_char, map_sub, map_pow]; linear_combination hϑ₀
    have hltz : valuation K̃ z < valuation K̃ (z ^ p) := by
      rw [map_pow]; exact lt_self_pow₀ (hgt1_K c') hp.out.one_lt
    rw [mapValueGroupWithZero_valuation, ← h1,
      Valuation.map_sub_eq_of_lt_left (valuation K̃) hltz, map_pow]
  have hϑ₀_imm : IsImmediateIn K K⟮ϑ₀⟯ := (artinSchreier_case3 hϑ₀ hϑ₀_mem fun ⟨_, hleast⟩ ↦ by
    obtain ⟨c', rfl⟩ := hleast.1; obtain ⟨c₁', hc₁'⟩ := hno_ϑ₀ c'
    refine not_lt_of_ge (hleast.2 ⟨c₁', rfl⟩)
      ((mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt.mp ?_)
    rw [← hv_pow_K c₁', ← hv_pow_K c']
    exact pow_lt_pow_left₀ hc₁' zero_le hp.out.ne_zero).1
  have hdist_iff (δ : ValueGroupWithZero K̃) : δ ∈ distance ϑ₀ ↔ m δ ∈ distance ϑ := by
    simp only [mem_distance_iff]
    refine ⟨fun h c ↦ ?_, fun h c' ↦ ?_⟩
    · obtain ⟨c', hc'⟩ := hex_K c; rw [← hc']
      exact (mapValueGroupWithZero_strictMono (A := K̃) (B := L̃)).monotone (h c')
    · refine (mapValueGroupWithZero_strictMono (A := K̃) (B := L̃)).le_iff_le.mp ?_
      rw [hveq_K c']; exact h (algebraMap K L c')
  refine ⟨a₀, ϑ₀, hϑ₀, hϑ₀_mem, hϑ₀_imm, ⟨fun hidem δ hδ ↦ ?_, fun hidem γ hγ ↦ ?_⟩⟩
  · rw [hdist_iff, map_pow]; exact hidem (m δ) ((hdist_iff δ).mp hδ)
  · rw [mem_distance_iff]; intro c; by_contra hlt; push Not at hlt
    obtain ⟨c', hc'⟩ := hex_K c
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ϑ₀ - algebraMap K K̃ c') hp.out.pos
    let δ : ValueGroupWithZero K̃ := valuation K̃ y
    have hδp : δ ^ p = valuation K̃ (ϑ₀ - algebraMap K K̃ c') := by rw [← map_pow, hy]
    have hmδ_lt : m δ < γ := by
      by_contra hge; push Not at hge
      have hpow := pow_le_pow_left₀ zero_le hge p
      rw [← map_pow, hδp, hc'] at hpow; exact not_lt_of_ge hpow hlt
    have hδp_mem : δ ^ p ∈ distance ϑ₀ :=
      hidem δ ((hdist_iff δ).mpr fun b ↦ hmδ_lt.le.trans (hγ b))
    obtain ⟨c₁', hc₁'⟩ := hno_ϑ₀ c'
    exact not_lt_of_ge (hδp ▸ hδp_mem c₁') hc₁'

omit [IsHenselian K] in
/-- **Kuhlmann, §14.5, Lemma 14.21 (part 1)**: if `(K, v)` is Artin–Schreier closed and dense in
a henselian valued field `(L, v)`, then `L` is Artin–Schreier closed. -/
theorem IsArtinSchreierClosed.of_isDenseIn (hAS : IsArtinSchreierClosed p K)
    (hdense : IsDenseIn K L) : IsArtinSchreierClosed p L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  intro a; obtain ⟨a₀, ha₀⟩ := hdense a 1; rw [Units.val_one, map_one] at ha₀
  obtain ⟨u, hu⟩ := mem_artinSchreierRange_of_valuation_lt_one (p := p) ha₀
  obtain ⟨x, hx⟩ := hAS a₀; refine ⟨algebraMap K L x + u, ?_⟩
  dsimp only at hu hx ⊢
  rw [add_pow_char, ← map_pow]
  have hxL := congrArg (algebraMap K L) hx; rw [map_sub] at hxL; linear_combination hxL + hu

/-- **Kuhlmann, §14.5, Lemma 14.21 (part 2)**: if a henselian valued field `(K, v)` has no
dependent Artin–Schreier defect extensions and is dense in a henselian field `(L, v)`, then
`(L, v)` also has no dependent Artin–Schreier defect extensions. -/
theorem HasNoDependentArtinSchreierDefect.of_isDenseIn [CharP L p]
    (hnd : HasNoDependentArtinSchreierDefect K p) (hdense : IsDenseIn K L) :
    HasNoDependentArtinSchreierDefect L p := by
  intro a ϑ hϑ hmem himm hdep
  obtain ⟨a₀, ϑ₀, hϑ₀, hϑ₀_mem, hϑ₀_imm, hidem_iff⟩ :=
    exists_artinSchreier_approx_of_isDenseIn hdense hϑ hmem himm
  have hind₀ : IsIndependentArtinSchreierDefect p ϑ₀ := hnd a₀ ϑ₀ hϑ₀ hϑ₀_mem hϑ₀_imm
  exact ((isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mpr
    (hidem_iff.mpr
      ((isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ₀ hϑ₀_mem hϑ₀_imm).mp hind₀)))
    hdep

/-- **Kuhlmann, §14.5, Lemma 14.21 (part 3)**: if a henselian valued field `(K, v)` has no
independent Artin–Schreier defect extensions and is dense in a henselian field `(L, v)`, then
`(L, v)` also has no independent Artin–Schreier defect extensions. -/
theorem HasNoIndependentArtinSchreierDefect.of_isDenseIn [CharP L p]
    (hni : HasNoIndependentArtinSchreierDefect K p) (hdense : IsDenseIn K L) :
    HasNoIndependentArtinSchreierDefect L p := by
  intro a ϑ hϑ hmem himm hind
  obtain ⟨a₀, ϑ₀, hϑ₀, hϑ₀_mem, hϑ₀_imm, hidem_iff⟩ :=
    exists_artinSchreier_approx_of_isDenseIn hdense hϑ hmem himm
  exact hni a₀ ϑ₀ hϑ₀ hϑ₀_mem hϑ₀_imm
    ((isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ₀ hϑ₀_mem hϑ₀_imm).mpr
      (hidem_iff.mp
        ((isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mp hind)))

end Lemma14_21
section Corollary14_22
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [IsHenselian K] [IsHenselian L]
local notation "L̃" => AlgebraicClosure L

/-- **Kuhlmann, §14.5, Corollary 14.22** (helper): every separable-algebraically maximal henselian
valued field of characteristic `p > 0` has no dependent Artin–Schreier defect extensions. -/
theorem IsSeparableAlgebraicallyMaximal.hasNoDependentArtinSchreierDefect
    {p : ℕ} [Fact p.Prime] [CharP K p] (hmax : IsSeparableAlgebraicallyMaximal K) :
    HasNoDependentArtinSchreierDefect K p := fun a ϑ hϑ hmem himm _ ↦
  hmem ((hmax K⟮ϑ⟯ (adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr
    ((artinSchreierPoly_separable a).of_dvd
      (minpoly.dvd K ϑ (by simp [artinSchreierPoly, hϑ]))))) himm) ▸
    mem_adjoin_simple_self K ϑ)

/-- **Kuhlmann, §14.5, Corollary 14.22** (helper): every separable-algebraically maximal henselian
valued field of characteristic `p > 0` has no independent Artin–Schreier defect extensions. -/
theorem IsSeparableAlgebraicallyMaximal.hasNoIndependentArtinSchreierDefect
    {p : ℕ} [Fact p.Prime] [CharP K p] (hmax : IsSeparableAlgebraicallyMaximal K) :
    HasNoIndependentArtinSchreierDefect K p := fun a ϑ hϑ hmem himm _ ↦
  hmem ((hmax K⟮ϑ⟯ (adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr
    ((artinSchreierPoly_separable a).of_dvd
      (minpoly.dvd K ϑ (by simp [artinSchreierPoly, hϑ]))))) himm) ▸
    mem_adjoin_simple_self K ϑ)

/-- **Kuhlmann, §14.5, Corollary 14.22**: if `(K, v)` is a henselian valued field of characteristic
`p > 0` with no dependent Artin–Schreier defect extensions, dense in a henselian field `(L, v)`
that is complete in its algebraic closure, then `(L, v)` admits no proper immediate purely
inseparable algebraic extension. -/
theorem eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hnd : HasNoDependentArtinSchreierDefect K p) (hdense : IsDenseIn K L)
    (hcomp : IsCompleteInAlgClosure L) {E : IntermediateField L L̃}
    (hpi : IsPurelyInseparable L E) (himm : IsImmediateIn L E) : E = ⊥ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact le_antisymm (fun x hx ↦ hcomp x (inCompletion_of_isPurelyInseparable_of_isImmediate
    (hnd.of_isDenseIn hdense) hpi himm hx)) bot_le

/-- **Kuhlmann, §14.5, Corollary 14.22** ("In particular" clause): if `(K, v)` is
separable-algebraically maximal and dense in a henselian field `(L, v)` that is complete in its
algebraic closure, then `(L, v)` admits no proper immediate purely inseparable algebraic
extension. -/
theorem IsSeparableAlgebraicallyMaximal.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn
    (hmax : IsSeparableAlgebraicallyMaximal K) (hdense : IsDenseIn K L)
    (hcomp : IsCompleteInAlgClosure L) {E : IntermediateField L L̃}
    (hpi : IsPurelyInseparable L E) (himm : IsImmediateIn L E) : E = ⊥ := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize ringExpChar K = p at hExpK
  cases hExpK with
  | zero =>
    have : CharZero L := ⟨fun m n h ↦
      Nat.cast_injective ((algebraMap K L).injective (by simpa using h))⟩
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    obtain ⟨c, hc⟩ := IsPurelyInseparable.inseparable L (⟨x, hx⟩ : E)
      ((inferInstance : Algebra.IsSeparable L E).isSeparable L _)
    exact mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact ValuativeRel.eq_bot_of_isPurelyInseparable_of_isImmediate_of_isDenseIn
      (p := p) hmax.hasNoDependentArtinSchreierDefect hdense hcomp hpi himm

omit [IsHenselian K] in
/-- **Kuhlmann, §14.5** (Theorem at end of §14.5): if `(K, v)` is a nontrivially valued
Artin–Schreier closed field of characteristic `p > 0` that is dense in a henselian field `(L, v)`
which is complete in its algebraic closure, then `L` is perfect. -/
theorem IsArtinSchreierClosed.perfectField_of_isDenseIn
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] [Nontrivial (ValueGroupWithZero K)ˣ]
    (hAS : IsArtinSchreierClosed p K) (hdense : IsDenseIn K L)
    (hcomp : IsCompleteInAlgClosure L) : PerfectField L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : ExpChar L p := .prime hp.out
  have hASL : IsArtinSchreierClosed p L := hAS.of_isDenseIn hdense
  have hpwL : IsClosedUnderPurelyWildArtinSchreier L p := fun a ϑ hϑ _ ↦ by
    obtain ⟨x, hx⟩ := hASL a
    have : CharP L̃ p := charP_of_injective_algebraMap (algebraMap L L̃).injective p
    obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := ϑ) (y := algebraMap L L̃ x)
      (by dsimp only at hx; rw [hϑ, ← map_pow, ← map_sub, hx])
    have hi_m : ZMod.castHom (dvd_refl p) L̃ i =
        algebraMap L L̃ (ZMod.castHom (dvd_refl p) L i) := by
      rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
    exact mem_bot.mpr ⟨x + ZMod.castHom (dvd_refl p) L i, by rw [map_add, ← hi_m, ← hi]⟩
  have : Nontrivial (ValueGroupWithZero L)ˣ := by
    obtain ⟨γ, hγ⟩ := exists_ne (1 : (ValueGroupWithZero K)ˣ)
    exact ⟨⟨Units.map (mapValueGroupWithZero K L).toMonoidHom γ, 1, fun h ↦ hγ <|
      Units.ext ((mapValueGroupWithZero_strictMono (A := K) (B := L)).injective
        ((congrArg Units.val h).trans (map_one _).symm))⟩⟩
  have : PerfectRing L p := PerfectRing.ofSurjective L p fun a ↦ by
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L L̃ a) hp.out.pos
    obtain ⟨b, hb⟩ := mem_bot.mp (hcomp η fun γ ↦
      hpwL.exists_valuation_sub_lt_of_pow_mem (mem_bot.mpr ⟨a, hη.symm⟩) γ)
    exact ⟨b, (algebraMap L L̃).injective (by rw [frobenius_def, map_pow, hb, hη])⟩
  exact PerfectRing.toPerfectField L p
end Corollary14_22
end ValuativeRel
