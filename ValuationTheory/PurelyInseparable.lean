/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.Conjugacy

/-!
# Valuation subrings of purely inseparable field extensions

The unique valuation subring of a purely inseparable extension `L/K` lying over
a valuation subring `A` of `K` is the relative perfect closure of `A` in `L`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 6, Corollary 6.57
  (uniqueness of the extension of a valuation to a purely inseparable extension).
-/

public section

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For purely inseparable `L/K`, the valuation subring of `L` lying over `A` is the relative
perfect closure of `A` in `L`. -/
theorem toSubring_eq_perfectClosure_of_mem_lyingOver [IsPurelyInseparable K L]
    {A : ValuationSubring K} {B : ValuationSubring L} (hB : B ∈ A.lyingOver L) :
    B.toSubring = (Subalgebra.perfectClosure A L (ringExpChar L)).toSubring := by
  let q := ringExpChar L
  let : ExpChar K q := (algebraMap K L).expChar (algebraMap K L).injective q
  rw [mem_lyingOver] at hB
  ext x
  change x ∈ B ↔ x ∈ Subalgebra.perfectClosure A L q
  rw [Subalgebra.mem_perfectClosure_iff]
  constructor
  · intro hx
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K q x
    have ha_mem : a ∈ A := by
      rw [← hB, mem_comap, ha]
      exact pow_mem hx _
    exact ⟨n, ⟨⟨a, ha_mem⟩, by
      rw [IsScalarTower.algebraMap_apply A K L]
      change algebraMap K L a = x ^ q ^ n
      exact ha⟩⟩
  · rintro ⟨n, a, ha⟩
    have hq : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos K q).ne'
    rw [← valuation_le_one_iff, ← pow_le_one_iff hq, ← map_pow, valuation_le_one_iff, ← ha,
      IsScalarTower.algebraMap_apply A K L, ← mem_comap, hB]
    exact a.property

end ValuationSubring
