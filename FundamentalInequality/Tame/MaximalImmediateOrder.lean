/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.MaximalImmediateAmbient

/-!
# Order on ambient immediate extensions

Ambient realizations of immediate extensions are ordered by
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

/-- Inclusion of carriers, as a map of subtypes. -/
def AmbientImm.incl {A B : AmbientImm (K := K)} (h : A.carrier ⊆ B.carrier) :
    A.carrier → B.carrier :=
  fun x ↦ ⟨x.1, h x.2⟩

/-- `A ≤ B` when the carrier of `A` embeds into the carrier of `B` as a
valued `K`-algebra. -/
def AmbientImm.le (A B : AmbientImm (K := K)) : Prop :=
  ∃ h : A.carrier ⊆ B.carrier,
    (∀ x y : A.carrier,
        AmbientImm.incl h (x + y) = AmbientImm.incl h x + AmbientImm.incl h y) ∧
      (∀ x y : A.carrier,
        AmbientImm.incl h (x * y) = AmbientImm.incl h x * AmbientImm.incl h y) ∧
      (∀ c : K,
        AmbientImm.incl h (algebraMap K A.carrier c) =
          algebraMap K B.carrier c) ∧
      (∀ x y : A.carrier,
        AmbientImm.incl h x ≤ᵥ AmbientImm.incl h y ↔ x ≤ᵥ y)

lemma AmbientImm.le_refl (A : AmbientImm (K := K)) : A.le A :=
  ⟨fun _ hx ↦ hx, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

lemma AmbientImm.le_trans {A B C : AmbientImm (K := K)}
    (hAB : A.le B) (hBC : B.le C) : A.le C := by
  obtain ⟨hAB, haddAB, hmulAB, halgAB, hvAB⟩ := hAB
  obtain ⟨hBC, haddBC, hmulBC, halgBC, hvBC⟩ := hBC
  refine ⟨hAB.trans hBC, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hx : AmbientImm.incl (hAB.trans hBC) x =
        AmbientImm.incl hBC (AmbientImm.incl hAB x) := rfl
    have hy : AmbientImm.incl (hAB.trans hBC) y =
        AmbientImm.incl hBC (AmbientImm.incl hAB y) := rfl
    have hxy : AmbientImm.incl (hAB.trans hBC) (x + y) =
        AmbientImm.incl hBC (AmbientImm.incl hAB (x + y)) := rfl
    rw [hxy, haddAB, haddBC, hx, hy]
  · intro x y
    have hx : AmbientImm.incl (hAB.trans hBC) x =
        AmbientImm.incl hBC (AmbientImm.incl hAB x) := rfl
    have hy : AmbientImm.incl (hAB.trans hBC) y =
        AmbientImm.incl hBC (AmbientImm.incl hAB y) := rfl
    have hxy : AmbientImm.incl (hAB.trans hBC) (x * y) =
        AmbientImm.incl hBC (AmbientImm.incl hAB (x * y)) := rfl
    rw [hxy, hmulAB, hmulBC, hx, hy]
  · intro c
    have : AmbientImm.incl (hAB.trans hBC) (algebraMap K A.carrier c) =
        AmbientImm.incl hBC
          (AmbientImm.incl hAB (algebraMap K A.carrier c)) := rfl
    rw [this, halgAB, halgBC]
  · intro x y
    have hx : AmbientImm.incl (hAB.trans hBC) x =
        AmbientImm.incl hBC (AmbientImm.incl hAB x) := rfl
    have hy : AmbientImm.incl (hAB.trans hBC) y =
        AmbientImm.incl hBC (AmbientImm.incl hAB y) := rfl
    rw [hx, hy, hvBC, hvAB]

instance : LE (AmbientImm (K := K)) := ⟨AmbientImm.le⟩

instance : Preorder (AmbientImm (K := K)) where
  le := AmbientImm.le
  le_refl := AmbientImm.le_refl
  le_trans := fun _ _ _ ↦ AmbientImm.le_trans

end ValuativeRel
