/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningImmediate
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Gravett's cardinality bound (Kuhlmann, Lemma 8.21)

For every valued field `(K, v)`, `|K| ≤ |Kv|^|vK|`. Immediate extensions
therefore have uniformly bounded cardinality, which is the input to the
Zorn construction of maximal immediate extensions.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Lemma 8.21 and Theorem 8.22.
* K. A. H. Gravett, *Note on a result of Krull*, 1956.
-/

@[expose] public section

open scoped ValuativeRel
open Cardinal

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Closed ball of radius `γ` in the multiplicative valuation. (Kuhlmann, Lemma 8.21) -/
def gravettBall (γ : (ValueGroupWithZero K)ˣ) : AddSubgroup K where
  carrier := {c | valuation K c ≤ (γ : ValueGroupWithZero K)}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦
    (Valuation.map_add_le_max' (valuation K) a b).trans (max_le ha hb)
  neg_mem' := fun {a} ha ↦ by simpa [Valuation.map_neg] using ha

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma mem_gravettBall {γ : (ValueGroupWithZero K)ˣ} {c : K} :
    c ∈ gravettBall (K := K) γ ↔
      valuation K c ≤ (γ : ValueGroupWithZero K) :=
  Iff.rfl

/-- Representatives of the additive quotient by a closed ball. (Kuhlmann, Lemma 8.21) -/
noncomputable def gravettRepr (γ : (ValueGroupWithZero K)ˣ) :
    K ⧸ gravettBall (K := K) γ → K :=
  Quotient.out

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettRepr_spec (γ : (ValueGroupWithZero K)ˣ) (q : K ⧸ gravettBall (K := K) γ) :
    QuotientAddGroup.mk (gravettRepr γ q) = q :=
  Quotient.out_eq' q

/-- A uniformizer of value `γ`. (Kuhlmann, Lemma 8.21) -/
noncomputable def gravettUniformizer (γ : (ValueGroupWithZero K)ˣ) : K :=
  Classical.choose (valuation_surjective (K := K) (γ : ValueGroupWithZero K))

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettUniformizer_spec (γ : (ValueGroupWithZero K)ˣ) :
    valuation K (gravettUniformizer γ) = (γ : ValueGroupWithZero K) :=
  Classical.choose_spec
    (valuation_surjective (K := K) (γ : ValueGroupWithZero K))

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettUniformizer_ne_zero (γ : (ValueGroupWithZero K)ˣ) :
    gravettUniformizer (K := K) γ ≠ 0 := by
  intro h0
  have := gravettUniformizer_spec (K := K) γ
  rw [h0, map_zero] at this
  exact γ.ne_zero this.symm

/-- The class of `a` modulo the ball of radius `γ`. (Kuhlmann, Lemma 8.21) -/
noncomputable def gravettClass (a : K) (γ : (ValueGroupWithZero K)ˣ) :
    K ⧸ gravettBall (K := K) γ :=
  QuotientAddGroup.mk a

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettClass_sub_repr_mem (a : K) (γ : (ValueGroupWithZero K)ˣ) :
    a - gravettRepr γ (gravettClass a γ) ∈ gravettBall (K := K) γ := by
  have hmk :
      QuotientAddGroup.mk (s := gravettBall (K := K) γ)
        (gravettRepr γ (gravettClass a γ)) =
      QuotientAddGroup.mk (s := gravettBall (K := K) γ) a := by
    rw [gravettRepr_spec, gravettClass]
  have : -a + gravettRepr γ (gravettClass a γ) ∈ gravettBall (K := K) γ :=
    QuotientAddGroup.eq.mp hmk.symm
  simpa [sub_eq_add_neg, add_comm] using
    (gravettBall (K := K) γ).neg_mem this

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma valuation_sub_gravettRepr_le (a : K) (γ : (ValueGroupWithZero K)ˣ) :
    valuation K (a - gravettRepr γ (gravettClass a γ)) ≤
      (γ : ValueGroupWithZero K) :=
  gravettClass_sub_repr_mem a γ

/-- The Gravett coordinate of `a` at `γ`. (Kuhlmann, Lemma 8.21) -/
noncomputable def gravettCoord (a : K) (γ : (ValueGroupWithZero K)ˣ) : 𝓀[K] :=
  let t := gravettUniformizer (K := K) γ
  let c := gravettRepr γ (gravettClass a γ)
  have ht : t ≠ 0 := gravettUniformizer_ne_zero γ
  have hle : valuation K ((a - c) * t⁻¹) ≤ 1 := by
    rw [map_mul, map_inv₀, gravettUniformizer_spec]
    exact (mul_inv_le_iff₀ (zero_lt_iff.mpr γ.ne_zero)).mpr
      (by simpa using valuation_sub_gravettRepr_le a γ)
  IsLocalRing.residue 𝒪[K] ⟨(a - c) * t⁻¹,
    (Valuation.mem_valuationSubring_iff _ _).mpr hle⟩

/-- Gravett's map sending `a` to its family of residue coordinates. (Kuhlmann, Lemma 8.21) -/
noncomputable def gravettMap (a : K) : (ValueGroupWithZero K)ˣ → 𝓀[K] :=
  gravettCoord a

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettClass_eq_of_valuation_sub_le {a b : K}
    {γ : (ValueGroupWithZero K)ˣ}
    (h : valuation K (a - b) ≤ (γ : ValueGroupWithZero K)) :
    gravettClass a γ = gravettClass b γ :=
  QuotientAddGroup.eq.mpr (by
    simpa [sub_eq_add_neg, add_comm] using
      (gravettBall (K := K) γ).neg_mem
        (show a - b ∈ gravettBall (K := K) γ from h))

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravettRepr_eq_of_valuation_sub_le {a b : K}
    {γ : (ValueGroupWithZero K)ˣ}
    (h : valuation K (a - b) ≤ (γ : ValueGroupWithZero K)) :
    gravettRepr γ (gravettClass a γ) =
      gravettRepr γ (gravettClass b γ) := by
  rw [gravettClass_eq_of_valuation_sub_le h]

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma valuation_gravettQuot_le_one (a : K) (γ : (ValueGroupWithZero K)ˣ) :
    valuation K
        ((a - gravettRepr γ (gravettClass a γ)) *
          (gravettUniformizer (K := K) γ)⁻¹) ≤ 1 := by
  rw [map_mul, map_inv₀, gravettUniformizer_spec]
  exact (mul_inv_le_iff₀ (zero_lt_iff.mpr γ.ne_zero)).mpr
    (by simpa using valuation_sub_gravettRepr_le a γ)

/-- **Gravett's lemma** (Kuhlmann, Lemma 8.21): the Gravett map is injective. -/
theorem gravettMap_injective : Function.Injective (gravettMap (K := K)) := by
  intro a b hab
  by_contra hne
  let γ : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K (a - b))
      ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hne))
  have hγ : (γ : ValueGroupWithZero K) = valuation K (a - b) := rfl
  have hcoord : gravettCoord a γ = gravettCoord b γ := congrFun hab γ
  have hrepr := gravettRepr_eq_of_valuation_sub_le (a := a) (b := b)
    (γ := γ) (le_of_eq hγ.symm)
  let t := gravettUniformizer (K := K) γ
  let c := gravettRepr γ (gravettClass a γ)
  have hvt : valuation K t = (γ : ValueGroupWithZero K) :=
    gravettUniformizer_spec γ
  have hle_a := valuation_gravettQuot_le_one a γ
  have hle_b : valuation K ((b - c) * t⁻¹) ≤ 1 := by
    have := valuation_gravettQuot_le_one b γ
    rwa [← hrepr] at this
  let xa : 𝒪[K] := ⟨(a - c) * t⁻¹,
    (Valuation.mem_valuationSubring_iff _ _).mpr hle_a⟩
  let xb : 𝒪[K] := ⟨(b - c) * t⁻¹,
    (Valuation.mem_valuationSubring_iff _ _).mpr hle_b⟩
  have hres : IsLocalRing.residue 𝒪[K] xa =
      IsLocalRing.residue 𝒪[K] xb := by
    simpa [gravettCoord, gravettMap, t, c, xa, xb, hrepr] using hcoord
  have hsub0 : IsLocalRing.residue 𝒪[K] (xa - xb) = 0 := by
    rw [map_sub, hres, sub_self]
  have hlt : valuation K ((xa - xb : 𝒪[K]) : K) < 1 :=
    (mem_maximalIdeal_iff_valuation_lt_one _).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hsub0)
  have hdiff : ((xa - xb : 𝒪[K]) : K) = (a - b) * t⁻¹ := by
    simp [xa, xb]; ring
  have hval : valuation K ((a - b) * t⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hvt, ← hγ, mul_inv_cancel₀ γ.ne_zero]
  rw [hdiff, hval] at hlt
  exact lt_irrefl _ hlt

/-- **Kuhlmann, Lemma 8.21**: `|K| ≤ |Kv|^|vK|`. -/
theorem card_le_residue_pow_valueGroup :
    Cardinal.mk K ≤ Cardinal.mk 𝓀[K] ^ Cardinal.mk (ValueGroupWithZero K)ˣ := by
  have hinj := gravettMap_injective (K := K)
  have hle := Cardinal.mk_le_of_injective hinj
  simpa [Cardinal.mk_arrow, Cardinal.lift_id] using hle

/-- Immediate extensions inherit Gravett's bound from the base field. (Kuhlmann, Lemma 8.21) -/
theorem card_le_of_isImmediate {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (himm : ValuativeExtension.IsImmediate K L) :
    Cardinal.mk L ≤
      Cardinal.mk 𝓀[K] ^ Cardinal.mk (ValueGroupWithZero K)ˣ := by
  have hL := card_le_residue_pow_valueGroup (K := L)
  have hres : Cardinal.mk 𝓀[L] = Cardinal.mk 𝓀[K] :=
    (Cardinal.mk_congr (Equiv.ofBijective (algebraMap 𝓀[K] 𝓀[L])
      ⟨(algebraMap 𝓀[K] 𝓀[L]).injective, himm.2⟩)).symm
  have hvg : Cardinal.mk (ValueGroupWithZero K)ˣ =
      Cardinal.mk (ValueGroupWithZero L)ˣ := by
    refine Cardinal.mk_congr (Equiv.ofBijective
      (Units.map
        (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom)
      ⟨?_, ?_⟩)
    · exact Units.map_injective
        (ValuativeExtension.mapValueGroupWithZero_strictMono
          (A := K) (B := L)).injective
    · intro u
      obtain ⟨γ, hγ⟩ := himm.1 (u : ValueGroupWithZero L)
      have hγ0 : γ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hγ
        exact u.ne_zero hγ.symm
      refine ⟨Units.mk0 γ hγ0, Units.ext ?_⟩
      simpa using hγ
  rw [hres, ← hvg] at hL
  exact hL

end ValuativeRel
