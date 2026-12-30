/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ValuationBasis
public import ValuationTheory.Defect.OstrowskiInfinite
public import ValuationTheory.Defect.OstrowskiLemma

/-!
# Degree-`p` unique extensions and approximation of a generator

For a finite valuative extension `L/K` of prime degree `p = ringExpChar 𝓀[K]` with a unique
valuation extension, defectlessness is equivalent to `e f = p`, hence to the extension not
being immediate. When `z ∉ K`, immediacy is equivalent to
`{ valuation L (z - algebraMap c) | c ∈ K }` having no least element.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.2.
-/

@[expose] public section

open IsLocalRing ValuativeRel Valuation
open scoped ValuativeRel

universe u v

namespace ValuativeRel

open ValuativeExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [FiniteDimensional K L] [Subsingleton (extensions K L)]

/-- If `[L : K] = p = ringExpChar 𝓀[K]` is prime and the valuation extends uniquely, then
`e f` is `1` or `p`. (Kuhlmann, Theorem 14.2) -/
theorem ramificationIdx_mul_inertiaDeg_eq_one_or_eq_finrank_of_prime
    {p : ℕ} [Fact p.Prime] (hp : ringExpChar 𝓀[K] = p)
    (hdeg : Module.finrank K L = p) :
    ramificationIdx K L * inertiaDeg K L = 1 ∨
      ramificationIdx K L * inertiaDeg K L = p := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_mul_of_subsingleton (K := K) (L := L)
  rw [hp, hdeg] at hn
  have hpprime : p.Prime := Fact.out
  cases n with
  | zero =>
    right
    simpa using hn.symm
  | succ n =>
    left
    have hmul : p ^ n.succ * (ramificationIdx K L * inertiaDeg K L) = p := by
      simpa [mul_assoc] using hn.symm
    have hle : p ^ n.succ ≤ p :=
      Nat.le_of_dvd hpprime.pos ⟨_, hmul.symm⟩
    have hn1 : n.succ ≤ 1 :=
      (Nat.pow_le_pow_iff_right hpprime.one_lt).mp (by simpa using hle)
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.eq_of_mul_eq_mul_left hpprime.pos (by simpa using hmul)

/-- Under the same hypotheses, `L/K` is defectless iff it is not immediate.
(Kuhlmann, Theorem 14.2) -/
theorem isDefectlessIn_iff_not_isImmediate_of_prime_finrank
    {p : ℕ} [Fact p.Prime] (hp : ringExpChar 𝓀[K] = p)
    (hdeg : Module.finrank K L = p) :
    IsDefectlessIn K L ↔ ¬ IsImmediate K L := by
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank, hdeg]
  constructor
  · intro hef himm
    obtain ⟨he, hf⟩ :=
      (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one (K := K)
        (L := L)).mp himm
    rw [he, hf, mul_one] at hef
    exact (Fact.out : p.Prime).ne_one hef.symm
  · intro hnimm
    rcases ramificationIdx_mul_inertiaDeg_eq_one_or_eq_finrank_of_prime hp hdeg with
      h1 | hp_eq
    · refine (hnimm ?_).elim
      have he : ramificationIdx K L = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have hf : inertiaDeg K L = 1 := Nat.eq_one_of_mul_eq_one_left h1
      exact (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
        (K := K) (L := L)).mpr ⟨he, hf⟩
    · exact hp_eq

/-- Membership of an integer in the maximal ideal is equivalent to valuation `< 1`. -/
private theorem valuation_lt_one_of_not_isUnit {x : 𝒪[L]} (hx : ¬ IsUnit x) :
    valuation L (x : L) < 1 := by
  have hle : valuation L (x : L) ≤ 1 := x.2
  refine lt_of_le_of_ne hle ?_
  intro hval
  exact hx ((integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mpr hval)

omit [FiniteDimensional K L] [Subsingleton (extensions K L)] in
/-- If `L/K` is immediate and `z ∉ K`, then `{ valuation L (z - algebraMap c) | c ∈ K }`
has no least element. (Kuhlmann, Theorem 14.2) -/
theorem exists_valuation_sub_lt_of_isImmediate (himm : IsImmediate K L) {z : L}
    (hz : z ∉ (algebraMap K L).range) (c : K) :
    ∃ c' : K, valuation L (z - algebraMap K L c') <
      valuation L (z - algebraMap K L c) := by
  have hzne : z - algebraMap K L c ≠ 0 := fun h ↦
    hz ⟨c, (sub_eq_zero.mp h).symm⟩
  obtain ⟨γ, hγ⟩ := himm.1 (valuation L (z - algebraMap K L c))
  have hγ0 : γ ≠ 0 := by
    intro h0
    exact hzne ((valuation L).zero_iff.mp (by rw [← hγ, h0, map_zero]))
  obtain ⟨d, hd⟩ := valuation_surjective (K := K) γ⁻¹
  have hd0 : d ≠ 0 := by
    intro h0
    exact inv_ne_zero hγ0 (by rw [← hd, h0, map_zero])
  let w : L := algebraMap K L d * (z - algebraMap K L c)
  have hwval : valuation L w = 1 := by
    rw [map_mul, ← mapValueGroupWithZero_valuation, hd, map_inv₀, hγ,
      inv_mul_cancel₀ ((valuation L).ne_zero_iff.mpr hzne)]
  have hwO : w ∈ 𝒪[L] := (Valuation.mem_integer_iff (valuation L) w).mpr hwval.le
  let wO : 𝒪[L] := ⟨w, hwO⟩
  obtain ⟨r, hr⟩ := himm.2 (residue 𝒪[L] wO)
  obtain ⟨d0, hd0res⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) r
  have hres0 : residue 𝒪[L] (wO - algebraMap 𝒪[K] 𝒪[L] d0) = 0 := by
    rw [RingHom.map_sub, ← hr, ← hd0res, IsLocalRing.ResidueField.algebraMap_residue,
      sub_self]
  have hnotunit : ¬ IsUnit (wO - algebraMap 𝒪[K] 𝒪[L] d0) :=
    (IsLocalRing.mem_maximalIdeal _).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
  have hdiff : valuation L (w - algebraMap K L (d0 : K)) < 1 := by
    simpa using valuation_lt_one_of_not_isUnit hnotunit
  refine ⟨c + (d0 : K) / d, ?_⟩
  have hdL : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd0
  clear hd0
  have hrewrite : z - algebraMap K L (c + (d0 : K) / d) =
      (algebraMap K L d)⁻¹ * (w - algebraMap K L (d0 : K)) := by
    simp only [w, map_add, map_div₀]
    field_simp [hdL]
    ring
  rw [hrewrite, Valuation.map_mul, map_inv₀]
  have hvd : valuation L (algebraMap K L d) =
      (valuation L (z - algebraMap K L c))⁻¹ := by
    rw [← mapValueGroupWithZero_valuation, hd, map_inv₀, hγ]
  rw [hvd, inv_inv]
  have hvpos : 0 < valuation L (z - algebraMap K L c) :=
    lt_of_le_of_ne zero_le ((valuation L).ne_zero_iff.mpr hzne).symm
  simpa using mul_lt_mul_of_pos_left hdiff hvpos

end ValuativeRel
