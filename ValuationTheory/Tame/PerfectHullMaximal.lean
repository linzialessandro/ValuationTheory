/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FieldComplements

/-!
# Perfect hulls of maximal separable purely wild extensions (Kuhlmann, Lemma 13.30)

This file proves the coincidence statement of Kuhlmann's Lemma 13.30 (§13.8) for a henselian
valued field `(K, v)` inside `K̃ := AlgebraicClosure K`: the perfect hulls of the maximal
separable algebraic purely wild extensions of `K` coincide with the maximal algebraic purely wild
extensions of `K`.

## Main results

* `ValuativeRel.le_perfectHull_inf_separableClosure`, `ValuativeRel.perfectHull_perfectHull`,
  `ValuativeRel.perfectHull_inf_separableClosure`, and
  `ValuativeRel.perfectHull_inf_separableClosure_eq_self`: basic interaction of `perfectHull` with
  `separableClosure K K̃`, valid in all characteristics (including characteristic `0`).
* `ValuativeRel.maximal_isPurelyWild_perfectHull`: if `Ws` is a maximal separable algebraic purely
  wild extension of `K`, then `perfectHull Ws` is a maximal algebraic purely wild extension of `K`
  (Kuhlmann, Lemma 13.30).
* `ValuativeRel.perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild` and
  `ValuativeRel.maximal_isPurelyWild_inf_separableClosure`: if `W` is a maximal algebraic purely
  wild extension of `K`, then `W ⊓ separableClosure K K̃` is a maximal separable algebraic purely
  wild extension of `K` whose perfect hull is `W` (Kuhlmann, Lemma 13.30).
* `ValuativeRel.maximal_isPurelyWild_iff_exists_perfectHull`: an intermediate field `W` of `K̃ / K`
  is a maximal algebraic purely wild extension of `K` iff `W = perfectHull Ws` for some maximal
  separable algebraic purely wild extension `Ws` of `K` (Kuhlmann, Lemma 13.30).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.30.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

section FieldTheory

/-- Every intermediate field `L` of `K̃ / K` is contained in the perfect hull of its maximal
separable subextension `L ⊓ K^sep` (Kuhlmann, Lemma 13.30). -/
theorem le_perfectHull_inf_separableClosure (L : IntermediateField K K̃) :
    L ≤ perfectHull (L ⊓ separableClosure K K̃) := by
  let q := ringExpChar K
  have : ExpChar (separableClosure K K̃) q :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K K̃)).injective q
  have : IsPurelyInseparable (separableClosure K K̃) K̃ :=
    (separableClosure.eq_bot_iff).mp (separableClosure.separableClosure_eq_bot K K̃)
  intro x hx
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K K̃) q x
  refine mem_perfectHull_iff.mpr ⟨n, pow_mem hx _, ?_⟩
  rw [← hy]
  exact y.2

/-- The perfect hull operator `perfectHull` is idempotent (Kuhlmann, Lemma 13.30). -/
theorem perfectHull_perfectHull (L : IntermediateField K K̃) :
    perfectHull (perfectHull L) = perfectHull L := by
  refine le_antisymm (fun x hx ↦ ?_) (le_perfectHull (perfectHull L))
  rcases mem_perfectHull_iff.mp hx with ⟨n, hxn⟩
  rcases mem_perfectHull_iff.mp hxn with ⟨m, hxnm⟩
  refine mem_perfectHull_iff.mpr ⟨n + m, ?_⟩
  simpa [pow_add, pow_mul] using hxnm

/-- For any intermediate field `L` of `K̃ / K`, the perfect hull of `L ⊓ K^sep` equals
the perfect hull of `L` (Kuhlmann, Lemma 13.30). -/
theorem perfectHull_inf_separableClosure (L : IntermediateField K K̃) :
    perfectHull (L ⊓ separableClosure K K̃) = perfectHull L := by
  refine le_antisymm (perfectHull_mono inf_le_left) ?_
  calc perfectHull L
      ≤ perfectHull (perfectHull (L ⊓ separableClosure K K̃)) :=
        perfectHull_mono (le_perfectHull_inf_separableClosure L)
    _ = perfectHull (L ⊓ separableClosure K K̃) :=
        perfectHull_perfectHull (L ⊓ separableClosure K K̃)

/-- For any separable algebraic extension `Ws ≤ K^sep`, the maximal separable subextension of
`perfectHull Ws` is `Ws` itself (Kuhlmann, Lemma 13.30). -/
theorem perfectHull_inf_separableClosure_eq_self {Ws : IntermediateField K K̃}
    (hsep : Ws ≤ separableClosure K K̃) :
    perfectHull Ws ⊓ separableClosure K K̃ = Ws := by
  refine le_antisymm ?_ (le_inf (le_perfectHull Ws) hsep)
  rintro x ⟨hxP, hxsep⟩
  have hxsepWs : x ∈ separableClosure Ws K̃ := (mem_separableClosure_iff.mp hxsep).tower_top Ws
  have hxpcWs : x ∈ perfectClosure Ws K̃ := hxP
  have hxbot : x ∈ (⊥ : IntermediateField Ws K̃) := by
    rw [← separableClosure_inf_perfectClosure Ws K̃]
    exact ⟨hxsepWs, hxpcWs⟩
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hxbot
  exact y.2

end FieldTheory

section MaximalPurelyWild

variable [ValuativeRel K] [IsHenselian K]

/-- Any subextension of an algebraic purely wild extension of a henselian valued field is purely
wild (Kuhlmann, Lemma 13.30). -/
theorem isPurelyWild_of_le {L₁ L₂ : IntermediateField K K̃} (h : L₁ ≤ L₂)
    (h₂ : IsPurelyWild K L₂) : IsPurelyWild K L₁ := by
  rw [isPurelyWild_iff_inf_absoluteRamificationField_eq_bot] at h₂ ⊢
  exact le_bot_iff.mp ((inf_le_inf_right _ h).trans h₂.le)

/-- **Kuhlmann, Lemma 13.30**: if `Ws` is a maximal separable algebraic purely wild extension of
`K`, then `perfectHull Ws` is a maximal algebraic purely wild extension of `K`. -/
theorem maximal_isPurelyWild_perfectHull {Ws : IntermediateField K K̃}
    (hWs : Maximal
      (fun M : IntermediateField K K̃ ↦ M ≤ separableClosure K K̃ ∧ IsPurelyWild K M) Ws) :
    Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) (perfectHull Ws) := by
  refine ⟨isPurelyWild_perfectHull hWs.prop.2, ?_⟩
  intro L₀ hL₀ hle
  have hL₀s_pw : IsPurelyWild K (L₀ ⊓ separableClosure K K̃) :=
    isPurelyWild_of_le inf_le_left hL₀
  have hWs_le : Ws ≤ L₀ ⊓ separableClosure K K̃ :=
    le_inf ((le_perfectHull Ws).trans hle) hWs.prop.1
  have hL₀s_le : L₀ ⊓ separableClosure K K̃ ≤ Ws :=
    hWs.le_of_ge ⟨inf_le_right, hL₀s_pw⟩ hWs_le
  exact (le_perfectHull_inf_separableClosure L₀).trans (perfectHull_mono hL₀s_le)

/-- **Kuhlmann, Lemma 13.30**: if `W` is a maximal algebraic purely wild extension of `K`, then `W`
is the perfect hull of its maximal separable subextension `W ⊓ K^sep`. -/
theorem perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W) :
    perfectHull (W ⊓ separableClosure K K̃) = W := by
  rw [perfectHull_inf_separableClosure, perfectHull_eq_self_of_maximal_isPurelyWild hW]

/-- **Kuhlmann, Lemma 13.30**: if `W` is a maximal algebraic purely wild extension of `K`, then its
maximal separable subextension `W ⊓ K^sep` is a maximal separable algebraic purely wild extension
of `K`. -/
theorem maximal_isPurelyWild_inf_separableClosure {W : IntermediateField K K̃}
    (hW : Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W) :
    Maximal (fun M : IntermediateField K K̃ ↦ M ≤ separableClosure K K̃ ∧ IsPurelyWild K M)
      (W ⊓ separableClosure K K̃) := by
  refine ⟨⟨inf_le_right, isPurelyWild_of_le inf_le_left hW.prop⟩, ?_⟩
  rintro M ⟨hMsep, hMpw⟩ hle
  have hW_le : W ≤ perfectHull M := by
    rw [← perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild hW]
    exact perfectHull_mono hle
  have hPM_le : perfectHull M ≤ W := hW.le_of_ge (isPurelyWild_perfectHull hMpw) hW_le
  exact le_inf ((le_perfectHull M).trans hPM_le) hMsep

/-- **Kuhlmann, Lemma 13.30** (coincidence): an intermediate field `W` of `K̃ / K` is a maximal
algebraic purely wild extension of `K` if and only if `W` is the perfect hull of a maximal
separable algebraic purely wild extension of `K`. -/
theorem maximal_isPurelyWild_iff_exists_perfectHull {W : IntermediateField K K̃} :
    Maximal (fun M : IntermediateField K K̃ ↦ IsPurelyWild K M) W ↔
      ∃ Ws : IntermediateField K K̃,
        Maximal
          (fun M : IntermediateField K K̃ ↦
            M ≤ separableClosure K K̃ ∧ IsPurelyWild K M) Ws ∧
        perfectHull Ws = W := by
  constructor
  · intro hW
    exact ⟨W ⊓ separableClosure K K̃,
      maximal_isPurelyWild_inf_separableClosure hW,
      perfectHull_inf_separableClosure_eq_of_maximal_isPurelyWild hW⟩
  · rintro ⟨Ws, hWs, rfl⟩
    exact maximal_isPurelyWild_perfectHull hWs

end MaximalPurelyWild

end ValuativeRel
