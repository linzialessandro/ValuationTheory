/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxAmbient

/-!
# Order on ambient immediate extensions

Max realizations of immediate extensions are ordered by
valuation-preserving `K`-embeddings of their carriers.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Inclusion of carriers, as a map of subtypes. (Kuhlmann, Theorem 8.22) -/
def MaxImm.incl {A B : MaxImm (K := K)} (h : A.carrier ⊆ B.carrier) :
    A.carrier → B.carrier :=
  fun x ↦ ⟨x.1, h x.2⟩

/-- `A ≤ B` when the carrier of `A` embeds into the carrier of `B` as a
valued `K`-algebra. (Kuhlmann, Theorem 8.22) -/
def MaxImm.le (A B : MaxImm (K := K)) : Prop :=
  ∃ h : A.carrier ⊆ B.carrier,
    (∀ x y : A.carrier,
        MaxImm.incl h (x + y) = MaxImm.incl h x + MaxImm.incl h y) ∧
      (∀ x y : A.carrier,
        MaxImm.incl h (x * y) = MaxImm.incl h x * MaxImm.incl h y) ∧
      (∀ c : K,
        MaxImm.incl h (algebraMap K A.carrier c) =
          algebraMap K B.carrier c) ∧
      (∀ x y : A.carrier,
        MaxImm.incl h x ≤ᵥ MaxImm.incl h y ↔ x ≤ᵥ y)

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma MaxImm.le_refl (A : MaxImm (K := K)) : A.le A :=
  ⟨fun _ hx ↦ hx, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma MaxImm.le_trans {A B C : MaxImm (K := K)}
    (hAB : A.le B) (hBC : B.le C) : A.le C := by
  obtain ⟨hAB, haddAB, hmulAB, halgAB, hvAB⟩ := hAB
  obtain ⟨hBC, haddBC, hmulBC, halgBC, hvBC⟩ := hBC
  refine ⟨hAB.trans hBC, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hx : MaxImm.incl (hAB.trans hBC) x =
        MaxImm.incl hBC (MaxImm.incl hAB x) := rfl
    have hy : MaxImm.incl (hAB.trans hBC) y =
        MaxImm.incl hBC (MaxImm.incl hAB y) := rfl
    have hxy : MaxImm.incl (hAB.trans hBC) (x + y) =
        MaxImm.incl hBC (MaxImm.incl hAB (x + y)) := rfl
    rw [hxy, haddAB, haddBC, hx, hy]
  · intro x y
    have hx : MaxImm.incl (hAB.trans hBC) x =
        MaxImm.incl hBC (MaxImm.incl hAB x) := rfl
    have hy : MaxImm.incl (hAB.trans hBC) y =
        MaxImm.incl hBC (MaxImm.incl hAB y) := rfl
    have hxy : MaxImm.incl (hAB.trans hBC) (x * y) =
        MaxImm.incl hBC (MaxImm.incl hAB (x * y)) := rfl
    rw [hxy, hmulAB, hmulBC, hx, hy]
  · intro c
    have : MaxImm.incl (hAB.trans hBC) (algebraMap K A.carrier c) =
        MaxImm.incl hBC
          (MaxImm.incl hAB (algebraMap K A.carrier c)) := rfl
    rw [this, halgAB, halgBC]
  · intro x y
    have hx : MaxImm.incl (hAB.trans hBC) x =
        MaxImm.incl hBC (MaxImm.incl hAB x) := rfl
    have hy : MaxImm.incl (hAB.trans hBC) y =
        MaxImm.incl hBC (MaxImm.incl hAB y) := rfl
    rw [hx, hy, hvBC, hvAB]

instance : LE (MaxImm (K := K)) := ⟨MaxImm.le⟩

instance : Preorder (MaxImm (K := K)) where
  le := MaxImm.le
  le_refl := MaxImm.le_refl
  le_trans := fun _ _ _ ↦ MaxImm.le_trans

end ValuativeRel
