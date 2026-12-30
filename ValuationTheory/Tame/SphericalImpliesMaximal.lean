/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.SphericalMaximal

/-!
# Spherical completeness implies maximality

A common centre of the approximation balls of an element of an immediate
extension coincides with that element.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma approxBall_eq_closedBall {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (himm : IsImmediate K L) (x : L) (c : K) :
    ∃ γ : K, approxBall (K := K) x c = closedBall c γ := by
  by_cases hx : x = algebraMap K L c
  · refine ⟨0, ?_⟩
    ext a
    constructor
    · intro ha
      change algebraMap K L (a - c) ≤ᵥ (x - algebraMap K L c) at ha
      rw [hx, sub_self] at ha
      have : a - c = 0 := by
        have hv : valuation L (algebraMap K L (a - c)) ≤ 0 := by
          simpa using (valuation L).vle_iff_le.mp ha
        have : valuation L (algebraMap K L (a - c)) = 0 :=
          le_antisymm hv bot_le
        have := (Valuation.zero_iff _).mp this
        exact (map_eq_zero (algebraMap K L)).mp this
      change (a - c) ≤ᵥ (0 : K)
      rw [this]
    · intro ha
      change (a - c) ≤ᵥ (0 : K) at ha
      have : a - c = 0 := by
        have hv : valuation K (a - c) ≤ 0 :=
          (valuation K).vle_iff_le.mp ha
        have : valuation K (a - c) = 0 := le_antisymm hv bot_le
        exact (Valuation.zero_iff _).mp this
      change algebraMap K L (a - c) ≤ᵥ (x - algebraMap K L c)
      rw [this, hx, sub_self, map_zero]
  · obtain ⟨γ, hγ⟩ := exists_radius_of_isImmediate himm x c hx
    refine ⟨γ, ?_⟩
    ext a
    exact hγ a

/-- **Kuhlmann, Theorem 8.28** (one direction): spherical completeness
implies maximality. -/
theorem IsSphericallyComplete.isMaximalField
    (hK : IsSphericallyComplete (K := K)) :
    IsMaximalField K := by
  intro L _ _ _ _ himm x
  let B : K → Set K := fun c ↦ approxBall (K := K) x c
  have hB : ∀ c, ∃ γ, B c = closedBall c γ :=
    fun c ↦ approxBall_eq_closedBall himm x c
  have hne : ∀ c, (B c).Nonempty := approxBall_nonempty x
  have hnest : IsNestedBallFamily B := approxBall_nested x
  -- spherical completeness is stated for closed balls; transport
  let B' : K → Set K := fun c ↦
    closedBall c (Classical.choose (hB c))
  have hBB' : ∀ c, B c = B' c := fun c ↦ Classical.choose_spec (hB c)
  have hne' : ∀ c, (B' c).Nonempty := fun c ↦ by
    rw [← hBB']
    exact hne c
  have hnest' : IsNestedBallFamily B' := by
    intro c d
    simpa [← hBB'] using hnest c d
  obtain ⟨b, hb⟩ := hK (fun c ↦ c) (fun c ↦ Classical.choose (hB c))
    hne' hnest'
  refine ⟨b, ?_⟩
  by_contra hx
  have hxb : x ≠ algebraMap K L b := fun h ↦ hx h.symm
  obtain ⟨c, hc⟩ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := L)).mp himm
      (x - algebraMap K L b) (sub_ne_zero.mpr hxb)
  have hb_mem : b ∈ B (b + c) := by
    have : b ∈ B' (b + c) := Set.mem_iInter.mp hb (b + c)
    rwa [hBB']
  have hv1 : valuation L (algebraMap K L c) ≤
      valuation L (x - algebraMap K L (b + c)) := by
    have : algebraMap K L (b - (b + c)) ≤ᵥ
        (x - algebraMap K L (b + c)) := hb_mem
    have hneg : algebraMap K L (b - (b + c)) =
        -algebraMap K L c := by
      rw [map_sub, map_add]
      ring
    rw [hneg] at this
    have := (valuation L).vle_iff_le.mp this
    rwa [Valuation.map_neg] at this
  have hlt : valuation L ((x - algebraMap K L b) - algebraMap K L c) <
      valuation L (x - algebraMap K L b) := hc
  have heq : (x - algebraMap K L b) - algebraMap K L c =
      x - algebraMap K L (b + c) := by
    rw [map_add]
    ring
  rw [heq] at hlt
  have hvc : valuation L (algebraMap K L c) <
      valuation L (x - algebraMap K L b) :=
    hv1.trans_lt hlt
  have : valuation L (x - algebraMap K L (b + c)) =
      valuation L (x - algebraMap K L b) := by
    have hdiff : x - algebraMap K L (b + c) =
        (x - algebraMap K L b) - algebraMap K L c := heq.symm
    rw [hdiff]
    exact Valuation.map_sub_eq_of_lt_left (valuation L) hvc
  rw [this] at hlt
  exact lt_irrefl _ hlt

end ValuativeRel
