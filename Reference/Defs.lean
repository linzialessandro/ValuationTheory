/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Independent reference definitions for flagship statements

These definitions are written from Kuhlmann's book and Mathlib's valuative API.
They are not imported from the library sources. Comparator and the statement
map check that they agree with the library.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1, §7.8, §7.9,
  Lemma 6.13, Theorem 9.1.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeRel Valuation IsLocalRing

namespace Reference

universe u

/-- A ring with its own valuative relation is a valuative extension of itself. -/
instance (K : Type*) [CommRing K] [ValuativeRel K] : ValuativeExtension K K where
  vle_iff_vle _ _ := by simp

/-- Canonical valuations of a valuative field extension form a `HasExtension`. -/
instance valuation_hasExtension (K L : Type*) [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] :
    (valuation K).HasExtension (valuation L) where
  val_isEquiv_comap := fun x y ↦ by
    simp only [Valuation.comap_apply]
    rw [← Compatible.vle_iff_le (v := valuation L), ValuativeExtension.vle_iff_vle,
      Compatible.vle_iff_le (v := valuation K)]

/-- The map of valuation rings in a valuative field extension is local. -/
instance instIsLocalHomInteger (K L : Type*) [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] :
    IsLocalHom (algebraMap 𝒪[K] 𝒪[L]) where
  map_nonunit x hx := by
    have hx1 : valuation L (algebraMap 𝒪[K] 𝒪[L] x : L) = 1 :=
      (integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mp hx
    rw [Valuation.HasExtension.val_algebraMap] at hx1
    rw [(integer.integers (valuation K)).isUnit_iff_valuation_eq_one]
    exact (Valuation.HasExtension.val_map_eq_one_iff (valuation K) (valuation L) (x : K)).mp
      hx1

/-- The inertia degree `f(L/K) = [𝓀[L] : 𝓀[K]]` (Kuhlmann, §6.1).

Infinite residue degree is recorded as `0`, matching `Module.finrank`. -/
noncomputable def inertiaDeg (K L : Type*) [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] : ℕ :=
  Module.finrank 𝓀[K] 𝓀[L]

/-- The ramification index `e(L/K) = (vLˣ : vKˣ)` (Kuhlmann, §6.1).

Infinite index is recorded as `0`, matching `Subgroup.index`. -/
noncomputable def ramificationIdx (K L : Type*) [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] : ℕ :=
  (Units.map (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom).range.index

/-- An extension is immediate when the value group and residue field do not grow
(Kuhlmann, §6.1). -/
def IsImmediate (K L : Type*) [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] : Prop :=
  Function.Surjective (ValuativeExtension.mapValueGroupWithZero K L) ∧
    Function.Surjective (algebraMap 𝓀[K] 𝓀[L])

/-- Residue of an element of valuation `1`. -/
noncomputable def residueOfValOne {L : Type*} [Field L] [ValuativeRel L] {u : L}
    (hu : valuation L u = 1) : 𝓀[L] :=
  residue 𝒪[L] ⟨u, ((valuation L).mem_integer_iff u).mpr hu.le⟩

/-- Pull back a valuative relation along a ring homomorphism (Kuhlmann, §4.1.5). -/
@[instance_reducible]
noncomputable def comap {E L : Type*} [Ring E] [Ring L] [ValuativeRel L]
    (f : E →+* L) : ValuativeRel E :=
  .ofValuation ((valuation L).comap f)

/-- Valuative relations on `L` that extend the given relation on `K` (Kuhlmann, §4). -/
def extensions (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K] :
    Set (ValuativeRel L) :=
  {w | letI := w; ValuativeExtension K L}

/-- Kuhlmann's henselianity: unique extension to every algebraic extension in the
same universe (§7.8). -/
def HasUniqueExtensions (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
    Subsingleton (extensions K L)

/-- Henselianity as the simple-root form of Hensel's lemma on `𝒪[K]`
(Kuhlmann, Theorem 9.1). -/
class IsHenselian (K : Type*) [Field K] [ValuativeRel K] : Prop where
  /-- The valuation ring is a henselian local ring. -/
  henselianLocalRing : HenselianLocalRing 𝒪[K]

attribute [instance] IsHenselian.henselianLocalRing

/-- A henselization is a minimal henselian separable algebraic valuative extension
(Kuhlmann, §7.8, Theorem 7.39). -/
class IsHenselization (K : Type u) (H : Type*) [Field K] [Field H] [Algebra K H]
    [ValuativeRel K] [ValuativeRel H] : Prop extends ValuativeExtension K H where
  /-- A henselization is separable algebraic over `K`. -/
  isSeparable : Algebra.IsSeparable K H
  /-- A henselization is henselian. -/
  isHenselian : IsHenselian H
  /-- No proper intermediate field over `K` is henselian. -/
  eq_top_of_isHenselian : ∀ E : IntermediateField K H,
    (letI := comap (algebraMap E H); IsHenselian E) → E = ⊤

end Reference
