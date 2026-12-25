/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationTowerArtinSchreier
public import ValuationTheory.Ramification.RamificationTowerStep

/-!
# Towers of degree-`p` normal extensions above the ramification field (Kuhlmann, Corollary 7.17)

Let `(L/K, v)` be a normal algebraic extension of valued fields and let `p = ringExpChar 𝓀[K]` be
the characteristic exponent of the residue field of `K`. Assume `p` is prime (`p > 1`).

This file is the stable import path for **Kuhlmann, Corollary 7.17**. The proofs are split
across:

* `ValuationTheory.Ramification.RamificationTowerPGroup` :
  `ValuativeExtension.exists_normal_subgroup_index_eq_prime`.
* `ValuationTheory.Ramification.RamificationTowerStep` :
  `ValuativeExtension.exists_tower_normal_finrank_eq_residueExpChar`.
* `ValuationTheory.Ramification.RamificationTowerArtinSchreier` :
  `ValuativeExtension.exists_artinSchreier_generator_of_finrank_eq_prime` and
  `ValuativeExtension.exists_tower_artinSchreier_or_purelyInseparable`.

`exists_tower_normal_finrank_eq_residueExpChar` produces a finite tower
`K₀ = F 0 ≤ F 1 ≤ ⋯ ≤ F m = K₁` above the ramification field in which each step has degree `p`
and is normal (Galois or purely inseparable). In equal characteristic `p`, every Galois step is
an Artin–Schreier extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Corollary 7.17.
-/
