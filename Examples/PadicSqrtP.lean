/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Examples.PadicSqrtP.Stage3
public import ValuationTheory.Henselian.Complete

/-!
# The defectless extension `ℚ_p(√p)`

This root module exports the Stage 2 contrast example: for every prime `p`,
the extension obtained by adjoining a root of `X² - p` to `ℚ_[p]` has degree
two, ramification index two, inertia degree one, and a unique compatible
valuative relation. Hence `e f = [L : K]`. The base field is also henselian by
the complete-discrete case of Kuhlmann’s Theorem 9.6.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 9.6,
  henselianity of complete rank-one fields.
-/

@[expose] public section

/-- The field of `p`-adic numbers is henselian for every prime `p`. -/
theorem PadicSqrtP.isHenselian (p : ℕ) [Fact p.Prime] : ValuativeRel.IsHenselian ℚ_[p] :=
  ValuativeRel.IsHenselian.of_completeSpace_of_isDiscrete ℚ_[p]
