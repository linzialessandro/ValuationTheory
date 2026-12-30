/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_12
public import ValuationTheory.Henselian.ExtensionCount
public import ValuationTheory.Ostrowski.MaximalCount

/-!
# Immediate non-defect Artin–Schreier extension of `𝔽_p(t)` (Kuhlmann, §14.2, Example 14.13)

Formalization of **Kuhlmann, *Valuation Theory*, §14.2, Example 14.13**: consider the
Artin–Schreier polynomial `X^p - X - t` over `(𝔽_p(t), v_t)` and over its perfect hull
`𝔽_p(t)^{1/p^∞}`, and fix an extension `w` of `v_t` to `K̃ = AlgebraicClosure (𝔽_p(t))`.
For any root `a ∈ K̃` of `X^p - X - t`:

* `not_mem_perfectClosure_ratFunc_of_artinSchreier_X`, `irreducible_artinSchreierPoly_ratFunc_X`,
  `finrank_adjoin_artinSchreier_ratFunc_X`, `finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X`:
  via `t ↦ s⁻¹` into `𝔽_p((s))` and Corollary 14.12, `a ∉ 𝔽_p(t)^{1/p^∞}`, so `X^p - X - t` is
  irreducible of degree `p` over both `𝔽_p(t)` and `𝔽_p(t)^{1/p^∞}`.
* `valuation_le_one_of_artinSchreier_ratFunc_X`,
  `existsUnique_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`,
  `exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X`: all roots `a + j` (`j : ZMod p`)
  satisfy `v_t(a + j) ≤ 1` (additive `≥ 0`), and a unique `j₀ : ZMod p` satisfies
  `v_t(a + j₀) < 1` (additive `> 0`, residue `0`).
* `adjoin_artinSchreier_ratFunc_X_le_henselization`: `𝔽_p(t, a)` lies in the henselization
  `henselization w` of `(𝔽_p(t), v_t)`.

The continuation (extension counts, immediacy, non-henselianity of `𝔽_p(t)^{1/p^∞}`, and
completion-type approximation / `distance a = LowerSet.Iic 0`) is in
`ValuationTheory/Tame/Example14_13Immediate.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Example 14.13 (p. 365).
-/

@[expose] public section

open scoped IntermediateField ValuativeRel WithZero RatFunc LaurentSeries

namespace ValuativeRel

/-! ### Embedding `𝔽_p(t) ↪ 𝔽_p((s))` via `t ↦ s⁻¹` and `a ∉ 𝔽_p(t)^{1/p^∞}` -/

private theorem hahnSeries_coeff_sum {ι Γ R : Type*} [PartialOrder Γ] [AddCommMonoid R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) (a : Γ) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, HahnSeries.coeff_add, ih]

private theorem single_zero_one_eq_one (p : ℕ) [Fact p.Prime] :
    (HahnSeries.single (0 : ℤ) (1 : ZMod p) : LaurentSeries (ZMod p)) = 1 := by
  ext n
  rw [HahnSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private theorem single_neg_one_eq_inv (p : ℕ) [Fact p.Prime] :
    (HahnSeries.single (-1 : ℤ) (1 : ZMod p) : LaurentSeries (ZMod p)) =
      (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
  exact single_zero_one_eq_one p

private theorem single_neg_one_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ZMod p) : LaurentSeries (ZMod p)) ^ k =
      HahnSeries.single (-(k : ℤ)) (1 : ZMod p) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero]
    exact (single_zero_one_eq_one p).symm
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
    congr 1
    simp [Nat.cast_succ, add_comm]

private theorem eval₂_inv_X_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (Polynomial.eval₂RingHom
      (algebraMap (ZMod p) (LaurentSeries (ZMod p)))
      (HahnSeries.single (-1 : ℤ) (1 : ZMod p))) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  change Polynomial.eval₂ (algebraMap (ZMod p) (LaurentSeries (ZMod p)))
    (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) P = 0 at hP
  rw [Polynomial.eval₂_eq_sum_range] at hP
  have hcoeff := congrArg (fun s : LaurentSeries (ZMod p) ↦ s.coeff (-(P.natDegree : ℤ))) hP
  rw [HahnSeries.coeff_zero, hahnSeries_coeff_sum] at hcoeff
  have halg (c : ZMod p) :
      algebraMap (ZMod p) (LaurentSeries (ZMod p)) c = HahnSeries.single (0 : ℤ) c := by
    rw [← ZMod.natCast_zmod_val c, map_natCast]
    induction c.val with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, ← single_zero_one_eq_one p, ← HahnSeries.single_add]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (algebraMap (ZMod p) (LaurentSeries (ZMod p)) (P.coeff k) *
        HahnSeries.single (-1 : ℤ) (1 : ZMod p) ^ k).coeff (-(P.natDegree : ℤ)) =
      if k = P.natDegree then P.coeff P.natDegree else 0 := fun k _ ↦ by
    rw [single_neg_one_pow, halg, HahnSeries.single_mul_single, zero_add, mul_one]
    by_cases hk : k = P.natDegree
    · subst hk; simp
    · simp [hk, HahnSeries.coeff_single_of_ne (by omega : -(P.natDegree : ℤ) ≠ -(k : ℤ))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hcoeff
  exact Polynomial.leadingCoeff_eq_zero.mp hcoeff

/-- Embedding `𝔽_p(t) ↪ 𝔽_p((s))` sending `t ↦ s⁻¹`. -/
private noncomputable def ratFuncInvToLaurent (p : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) →+* LaurentSeries (ZMod p) :=
  IsFractionRing.lift (A := Polynomial (ZMod p)) (K := RatFunc (ZMod p))
    (eval₂_inv_X_injective p)

private theorem ratFuncInvToLaurent_X (p : ℕ) [Fact p.Prime] :
    ratFuncInvToLaurent p RatFunc.X = (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ := by
  have hX : (RatFunc.X : RatFunc (ZMod p)) =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X := by simp
  rw [hX, ratFuncInvToLaurent, IsFractionRing.lift_algebraMap, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]
  exact single_neg_one_eq_inv p

/-- **Kuhlmann, §14.2, Example 14.13**: no root of `X^p - X - t` lies in the perfect hull
`𝔽_p(t)^{1/p^∞}`. -/
theorem not_mem_perfectClosure_ratFunc_of_artinSchreier_X (p : ℕ) [hp : Fact p.Prime]
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    a ∉ perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let LS := LaurentSeries (ZMod p); let LSbar := AlgebraicClosure LS
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  let f : K →+* LSbar := (algebraMap LS LSbar).comp (ratFuncInvToLaurent p)
  let : Algebra K LSbar := f.toAlgebra
  let φ : Kbar →ₐ[K] LSbar := IsAlgClosed.lift
  have hφ_comp (x : K) : φ (algebraMap K Kbar x) = algebraMap LS LSbar (ratFuncInvToLaurent p x) :=
    φ.commutes x
  have hφa : (φ a) ^ p - φ a =
      algebraMap LS LSbar (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ := by
    rw [← map_pow, ← map_sub, ha, hφ_comp, ratFuncInvToLaurent_X]
  let := laurentSeriesValuativeRel (ZMod p); have := isHenselian_laurentSeries (ZMod p)
  let := absoluteValuativeRel LS; have hLS_ext : ValuativeExtension LS LSbar :=
    absoluteValuativeExtension LS
  have : CharP LSbar p := charP_of_injective_algebraMap (algebraMap LS LSbar).injective p
  have : PerfectRing LSbar p := PerfectRing.ofSurjective LSbar p fun y ↦
    IsAlgClosed.exists_pow_nat_eq y hp.out.pos
  have : PerfectField LSbar := PerfectRing.toPerfectField LSbar p
  have hnot : φ a ∉ perfectClosure LS LSbar :=
    not_mem_perfectClosure_laurentSeries_of_artinSchreier_inv_X p hLS_ext hφa
  intro hmem
  obtain ⟨n, x, hx⟩ :=
    exists_mem_pthRootLevel_of_mem_perfectClosure (K := K) (Ω := Kbar) (p := p) hmem
  apply hnot
  refine pthRootLevel_le_perfectClosure (K := LS) (Ω := LSbar) (p := p) n
    ⟨ratFuncInvToLaurent p x, ?_⟩
  rw [← hφ_comp, hx, map_pow]

/-- **Kuhlmann, §14.2, Example 14.13**: `X^p - X - t` is irreducible over `𝔽_p(t)`. -/
theorem irreducible_artinSchreierPoly_ratFunc_X (p : ℕ) [hp : Fact p.Prime] :
    Irreducible (artinSchreierPoly p (RatFunc.X : RatFunc (ZMod p))) := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hdeg : ((artinSchreierPoly p (RatFunc.X : K)).map (algebraMap K Kbar)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K Kbar).injective,
      Polynomial.degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero,
      artinSchreierPoly_natDegree]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have ha' : a ^ p - a = algebraMap K Kbar RatFunc.X := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, artinSchreierPoly,
      map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at ha
    exact ha
  have hnot : a ∉ (⊥ : IntermediateField K Kbar) := fun h ↦
    not_mem_perfectClosure_ratFunc_of_artinSchreier_X p ha'
      ((bot_le : (⊥ : IntermediateField K Kbar) ≤ perfectClosure K Kbar) h)
  exact (finrank_adjoin_eq_prime_of_artinSchreier ha' hnot).2.2

/-- **Kuhlmann, §14.2, Example 14.13**: `[𝔽_p(t, a) : 𝔽_p(t)] = p` for any root `a` of
`X^p - X - t`. -/
theorem finrank_adjoin_artinSchreier_ratFunc_X (p : ℕ) [Fact p.Prime]
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    Module.finrank (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮a⟯ = p := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hnot : a ∉ (⊥ : IntermediateField K Kbar) := fun h ↦
    not_mem_perfectClosure_ratFunc_of_artinSchreier_X p ha
      ((bot_le : (⊥ : IntermediateField K Kbar) ≤ perfectClosure K Kbar) h)
  exact (finrank_adjoin_eq_prime_of_artinSchreier ha hnot).1

private theorem finrank_adjoin_artinSchreier_of_not_mem_intermediateField {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] (L : IntermediateField K (AlgebraicClosure K))
    {c : K} {a : AlgebraicClosure K}
    (ha : a ^ p - a = algebraMap K (AlgebraicClosure K) c) (hnot : a ∉ L) :
    Module.finrank L L⟮a⟯ = p := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have haL : a ^ p - a = algebraMap L (AlgebraicClosure K) (algebraMap K L c) := by
    rwa [← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
  have hnotL : a ∉ (⊥ : IntermediateField L (AlgebraicClosure K)) := by
    intro h; obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    exact hnot (hx ▸ x.2)
  exact (finrank_adjoin_eq_prime_of_artinSchreier haL hnotL).1

/-- **Kuhlmann, §14.2, Example 14.13**: `[𝔽_p(t)^{1/p^∞}(a) : 𝔽_p(t)^{1/p^∞}] = p` for any root
`a` of `X^p - X - t`. -/
theorem finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X (p : ℕ) [Fact p.Prime]
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    Module.finrank
      (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      ((perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))⟮a⟯) = p := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  exact finrank_adjoin_artinSchreier_of_not_mem_intermediateField
    (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) ha
    (not_mem_perfectClosure_ratFunc_of_artinSchreier_X p ha)

/-! ### Valuation and residue of the roots `a + j` (`j : ZMod p`) -/

private theorem valuation_ratFunc_X_lt_one (p : ℕ) [Fact p.Prime] :
    letI := ratFuncValuativeRel (ZMod p)
    valuation (RatFunc (ZMod p)) RatFunc.X < 1 := by
  let := ratFuncValuativeRel (ZMod p); have := ratFuncValuation_compatible (ZMod p)
  rw [← map_one (valuation (RatFunc (ZMod p))), ← not_le,
    ← Valuation.vle_iff_le (v := valuation (RatFunc (ZMod p))),
    Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰)),
    map_one (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰), valued_ratFunc_X,
    ← WithZero.exp_zero, not_le]
  exact WithZero.exp_lt_exp.mpr (by omega : (-1 : ℤ) < 0)

/-- The image of `t = RatFunc.X` in `AlgebraicClosure (𝔽_p(t))` has valuation `< 1` for any
extension `w` of `v_t`. (Kuhlmann, Example 14.13) -/
theorem valuation_ratFunc_X_lt_one_algClosure (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := w.1
    valuation (AlgebraicClosure (RatFunc (ZMod p)))
      (algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) < 1 := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := ratFuncValuativeRel (ZMod p); let := w.1
  have : ValuativeExtension K Kbar := w.2
  rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Kbar),
    ← map_one (ValuativeExtension.mapValueGroupWithZero K Kbar)]
  exact ValuativeExtension.mapValueGroupWithZero_strictMono (valuation_ratFunc_X_lt_one p)

/-- For nonzero `j : ZMod p`, the image of `RatFunc.C j` in `AlgebraicClosure (𝔽_p(t))` has
valuation `1` for any extension `w` of `v_t`. (Kuhlmann, Example 14.13) -/
theorem valuation_ratFunc_C_eq_one (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {j : ZMod p} (hj : j ≠ 0) :
    letI := w.1
    valuation (AlgebraicClosure (RatFunc (ZMod p)))
      (algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) (RatFunc.C j)) = 1 := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := ratFuncValuativeRel (ZMod p); let := w.1
  have : ValuativeExtension K Kbar := w.2
  rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Kbar),
    (valuation_ratFunc_eq_one_iff (ZMod p) _).mpr (valued_ratFunc_C (ZMod p) hj), map_one]

/-- **Kuhlmann, §14.2, Example 14.13**: every root `a` of `X^p - X - t` satisfies `v(a) ≤ 1`
(additive `v(a) ≥ 0`) for any extension `w` of `v_t` to `AlgebraicClosure (𝔽_p(t))`. -/
theorem valuation_le_one_of_artinSchreier_ratFunc_X (p : ℕ) [hp : Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := w.1
    valuation (AlgebraicClosure (RatFunc (ZMod p))) a ≤ 1 := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := w.1
  by_contra hlt; push Not at hlt
  have h1 : 1 < valuation Kbar (a ^ p - a) := by
    rw [Valuation.map_sub_eq_of_lt_left (valuation Kbar)
      (by rw [map_pow]; exact lt_self_pow₀ hlt hp.out.one_lt), map_pow]
    exact one_lt_pow₀ hlt hp.out.ne_zero
  rw [ha] at h1
  exact not_lt_of_ge h1.le (valuation_ratFunc_X_lt_one_algClosure p w)

/-- **Kuhlmann, §14.2, Example 14.13**: for any root `a` of `X^p - X - t`, there is a unique
`j₀ : ZMod p` such that `v(a + j₀) < 1` (additive `> 0`, residue `0`). -/
theorem existsUnique_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X
    (p : ℕ) [hp : Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := w.1
    ∃! j : ZMod p,
      valuation (AlgebraicClosure (RatFunc (ZMod p)))
        (a + algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))
          (RatFunc.C j)) < 1 := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := w.1
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have : IsHenselian Kbar := IsHenselian.of_isSepClosed Kbar
  have : CharP 𝓀[Kbar] p := charP_residueField
  have hle : valuation Kbar a ≤ 1 := valuation_le_one_of_artinSchreier_ratFunc_X p w ha
  have hvt : valuation Kbar (algebraMap K Kbar RatFunc.X) < 1 :=
    valuation_ratFunc_X_lt_one_algClosure p w
  let a₀ : 𝒪[Kbar] := ⟨a, mem_integer_iff_valuation_le_one.mpr hle⟩
  let t₀ : 𝒪[Kbar] := ⟨algebraMap K Kbar RatFunc.X, mem_integer_iff_valuation_le_one.mpr hvt.le⟩
  have ha₀ : a₀ ^ p - a₀ = t₀ := Subtype.ext ha
  have ht₀ : IsLocalRing.residue 𝒪[Kbar] t₀ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff_valuation_lt_one _).mpr hvt)
  have hres : (IsLocalRing.residue 𝒪[Kbar] a₀) ^ p - IsLocalRing.residue 𝒪[Kbar] a₀ =
      (0 : 𝓀[Kbar]) ^ p - 0 := by
    rw [← map_pow, ← map_sub, ha₀, ht₀, zero_pow hp.out.ne_zero, sub_self]
  obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod hres
  rw [zero_add] at hi
  let c₀ : 𝒪[Kbar] := ((-i).val : 𝒪[Kbar])
  have hc₀_val : (c₀ : Kbar) = algebraMap K Kbar (RatFunc.C (-i)) := by
    have h1 : (c₀ : Kbar) = (((-i).val : ℕ) : Kbar) :=
      map_natCast (algebraMap 𝒪[Kbar] Kbar) (-i).val
    rw [h1, ← map_natCast (algebraMap K Kbar), ← map_natCast RatFunc.C, ZMod.natCast_zmod_val]
  have hc₀_res : IsLocalRing.residue 𝒪[Kbar] c₀ = ZMod.castHom dvd_rfl 𝓀[Kbar] (-i) := by
    calc IsLocalRing.residue 𝒪[Kbar] c₀
        = ((-i).val : 𝓀[Kbar]) := map_natCast (IsLocalRing.residue 𝒪[Kbar]) (-i).val
      _ = ZMod.castHom dvd_rfl 𝓀[Kbar] ((-i).val : ZMod p) := (map_natCast _ _).symm
      _ = ZMod.castHom dvd_rfl 𝓀[Kbar] (-i) := by rw [ZMod.natCast_zmod_val]
  have hsum_res : IsLocalRing.residue 𝒪[Kbar] (a₀ + c₀) = 0 := by
    rw [map_add, hi, hc₀_res, map_neg, add_neg_cancel]
  have hlt_ni : valuation Kbar (a + algebraMap K Kbar (RatFunc.C (-i))) < 1 := by
    have hlt := (mem_maximalIdeal_iff_valuation_lt_one (a₀ + c₀)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hsum_res)
    change valuation Kbar (a + (c₀ : Kbar)) < 1 at hlt
    rwa [hc₀_val] at hlt
  refine ⟨-i, hlt_ni, fun j hj ↦ ?_⟩
  by_contra hne
  have h1 : valuation Kbar (algebraMap K Kbar (RatFunc.C (j - (-i)))) = 1 :=
    valuation_ratFunc_C_eq_one p w (sub_ne_zero.mpr hne)
  have hdiff : algebraMap K Kbar (RatFunc.C (j - (-i))) =
      (a + algebraMap K Kbar (RatFunc.C j)) - (a + algebraMap K Kbar (RatFunc.C (-i))) := by
    rw [map_sub, map_sub]; ring
  have hlt1 : valuation Kbar (algebraMap K Kbar (RatFunc.C (j - (-i)))) < 1 := by
    rw [hdiff]
    exact lt_of_le_of_lt ((valuation Kbar).map_sub _ _) (max_lt hj hlt_ni)
  exact hlt1.ne h1

/-- **Kuhlmann, §14.2, Example 14.13**: for any root `a` of `X^p - X - t`, there exists
`j : ZMod p` with `v(a + j) < 1` (additive `> 0`, residue `0`). -/
theorem exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := w.1
    ∃ j : ZMod p,
      valuation (AlgebraicClosure (RatFunc (ZMod p)))
        (a + algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))
          (RatFunc.C j)) < 1 :=
  (existsUnique_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha).exists

/-! ### Henselization membership -/

/-- **Kuhlmann, §14.2, Example 14.13**: `𝔽_p(t, a)` lies in the henselization `henselization w`
of `(𝔽_p(t), v_t)` for any extension `w` of `v_t` to `AlgebraicClosure (𝔽_p(t))`. -/
theorem adjoin_artinSchreier_ratFunc_X_le_henselization (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := ratFuncValuativeRel (ZMod p)
    (RatFunc (ZMod p))⟮a⟯ ≤ henselization w := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := ratFuncValuativeRel (ZMod p); let := w.1
  have : ValuativeExtension K Kbar := w.2
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  obtain ⟨j₀, hj₀⟩ := exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha
  let a' : Kbar := a + algebraMap K Kbar (RatFunc.C j₀)
  have ha' : a' ^ p - a' = algebraMap K Kbar RatFunc.X := by
    simp only [a', add_pow_char, ← map_pow, ZMod.pow_card]; linear_combination ha
  have ha'_sep : IsSeparable K a' :=
    (artinSchreierPoly_separable (RatFunc.X : K)).of_dvd
      (minpoly.dvd K a' (by simp [artinSchreierPoly, ha']))
  have ha'_mem : a' ∈ henselization w := by
    change a' ∈ (valuation Kbar).valuationSubring.decompositionField K
    rw [ValuationSubring.mem_decompositionField_iff]
    refine ⟨fun σ hσ ↦ ?_, ha'_sep⟩
    have hσ_as : (σ a') ^ p - σ a' = a' ^ p - a' := by
      rw [← map_pow, ← map_sub, ha', σ.commutes]
    obtain ⟨j, hj⟩ := artinSchreier_eq_add_zmod hσ_as
    have hj_eq : ZMod.castHom (dvd_refl p) Kbar j = algebraMap K Kbar (RatFunc.C j) := by
      rw [← ZMod.natCast_zmod_val j, map_natCast, map_natCast, map_natCast]
    rw [hj_eq] at hj
    rw [mem_decompositionSubgroup_iff] at hσ
    have hσ_lt : valuation Kbar (σ a') < 1 := by
      rw [← not_le, ← map_one (valuation Kbar), ← (valuation Kbar).vle_iff_le]
      intro hle
      have h1 : (ValuativeRel.comap (σ : Kbar →+* Kbar)).vle 1 a' := by
        rw [comap_vle_iff]; simpa using hle
      rw [hσ] at h1
      exact not_le_of_gt hj₀ (by simpa using (valuation Kbar).vle_iff_le.mp h1)
    by_cases hj0 : j = 0
    · simp [hj, hj0]
    · exfalso
      have h1 : valuation Kbar (algebraMap K Kbar (RatFunc.C j)) = 1 :=
        valuation_ratFunc_C_eq_one p w hj0
      have hsub : algebraMap K Kbar (RatFunc.C j) = σ a' - a' := by linear_combination -hj
      have hlt : valuation Kbar (algebraMap K Kbar (RatFunc.C j)) < 1 := by
        rw [hsub]
        exact lt_of_le_of_lt ((valuation Kbar).map_sub _ _) (max_lt hσ_lt hj₀)
      exact hlt.ne h1
  have ha_mem : a ∈ henselization w := by
    rw [show a = a' - algebraMap K Kbar (RatFunc.C j₀) by simp [a']]
    exact sub_mem ha'_mem ((henselization w).algebraMap_mem _)
  exact IntermediateField.adjoin_simple_le_iff.mpr ha_mem

end ValuativeRel
