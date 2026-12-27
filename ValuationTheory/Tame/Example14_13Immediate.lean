/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_13
public import ValuationTheory.Henselian.ExtensionCount
public import ValuationTheory.Ostrowski.MaximalCount

/-!
# Example 14.13 (continued): immediacy and non-henselianity

Continuation of **Kuhlmann, *Valuation Theory*, §14.2, Example 14.13** (from
`ValuationTheory/Tame/Example14_13.lean`): for any root `a ∈ AlgebraicClosure (𝔽_p(t))` of
`X^p - X - t` and any extension `w` of `v_t` to `AlgebraicClosure (𝔽_p(t))`:

* `natCard_extensions_adjoin_artinSchreier_ratFunc_X`,
  `natCard_extensions_adjoin_artinSchreier_perfectClosure_ratFunc_X`: `v_t` has `p` distinct
  extensions from `𝔽_p(t)` to `𝔽_p(t, a)` and from `𝔽_p(t)^{1/p^∞}` to `𝔽_p(t)^{1/p^∞}(a)`.
* `isImmediate_adjoin_artinSchreier_ratFunc_X`,
  `isImmediate_adjoin_artinSchreier_perfectClosure_ratFunc_X`: both `(𝔽_p(t, a) | 𝔽_p(t), v_t)`
  and `(𝔽_p(t)^{1/p^∞}(a) | 𝔽_p(t)^{1/p^∞}, v_t)` are immediate (non-defect Artin–Schreier)
  extensions.
* `isInseparablyDefectless_perfectClosure_ratFunc_zmod`,
  `not_isHenselian_perfectClosure_ratFunc_zmod`: `𝔽_p(t)^{1/p^∞}` is perfect (hence inseparably
  defectless), yet not henselian.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Example 14.13 (p. 365).
-/

@[expose] public section

open scoped IntermediateField ValuativeRel

namespace ValuativeRel

/-! ### Polymorphic extension count and immediacy for Artin–Schreier extensions -/

private theorem natCard_extensions_and_isImmediate_adjoin_artinSchreier
    {F M : Type*} [Field F] [Field M] [Algebra F M] [ValuativeRel F] [ValuativeRel M]
    [ValuativeExtension F M] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP M p]
    {a : M} {c : F} {j₀ : ZMod p}
    (ha : a ^ p - a = algebraMap F M c) (hfin : Module.finrank F F⟮a⟯ = p)
    (hva : valuation M (a + ZMod.castHom dvd_rfl M j₀) < 1)
    (hvj : ∀ j : ZMod p, j ≠ 0 → valuation M (ZMod.castHom dvd_rfl M j) = 1) :
    Nat.card (extensions F F⟮a⟯) = p ∧
      (letI := ValuativeRel.comap (algebraMap F⟮a⟯ M)
       haveI : ValuativeExtension F F⟮a⟯ :=
         ValuativeExtension.valuativeExtension_of_intermediateField F⟮a⟯
       ValuativeExtension.IsImmediate F F⟮a⟯) := by
  have : CharP F⟮a⟯ p := charP_of_injective_algebraMap (algebraMap F F⟮a⟯).injective p
  have haeval : Polynomial.aeval a (artinSchreierPoly p c) = 0 := by simp [artinSchreierPoly, ha]
  have hint : IsIntegral F a := ⟨artinSchreierPoly p c, artinSchreierPoly_monic c, haeval⟩
  have : FiniteDimensional F F⟮a⟯ := IntermediateField.adjoin.finiteDimensional hint
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpb_val : algebraMap F⟮a⟯ M pb.gen = a :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint)
  have ha' : pb.gen ^ p - pb.gen = algebraMap F F⟮a⟯ c := Subtype.ext (by
    change (algebraMap F⟮a⟯ M pb.gen) ^ p - algebraMap F⟮a⟯ M pb.gen = algebraMap F M c
    rw [hpb_val]; exact ha)
  have haeval' : Polynomial.aeval pb.gen (artinSchreierPoly p c) = 0 := by
    simp [artinSchreierPoly, ha']
  have hint' : IsIntegral F pb.gen := ⟨artinSchreierPoly p c, artinSchreierPoly_monic c, haeval'⟩
  have hmin_eval_a : Polynomial.aeval a (minpoly F pb.gen) = 0 := by
    have h0 := congrArg (IsScalarTower.toAlgHom F F⟮a⟯ M) (minpoly.aeval F pb.gen)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h0
    change Polynomial.aeval (algebraMap F⟮a⟯ M pb.gen) (minpoly F pb.gen) = 0 at h0
    rwa [hpb_val] at h0
  have hdvd_right : minpoly F pb.gen ∣ artinSchreierPoly p c := minpoly.dvd F pb.gen haeval'
  have hdeg_eq : (minpoly F pb.gen).natDegree = p := le_antisymm
    (by rw [← artinSchreierPoly_natDegree (R := F) (p := p) c]
        exact Polynomial.natDegree_le_of_dvd hdvd_right (artinSchreierPoly_monic c).ne_zero)
    (by rw [← hfin, IntermediateField.adjoin.finrank hint]
        exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F a hmin_eval_a) (minpoly.ne_zero hint'))
  have hmin : minpoly F pb.gen = artinSchreierPoly p c := by
    obtain ⟨q, hq⟩ := hdvd_right
    have hq0 : q ≠ 0 := fun h0 ↦ (artinSchreierPoly_monic c).ne_zero (by rw [hq, h0, mul_zero])
    have hqdeg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (minpoly.ne_zero hint') hq0, hdeg_eq,
        artinSchreierPoly_natDegree] at h1; omega
    have hqlc : q.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, (minpoly.monic hint').leadingCoeff, one_mul,
        (artinSchreierPoly_monic c).leadingCoeff] at h1; exact h1.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
      have hcoeff : q.coeff 0 = 1 := by
        have hlc : q.coeff q.natDegree = 1 := hqlc; rwa [hqdeg] at hlc
      rw [hcoeff, map_one]
    rw [hq, hq1, mul_one]
  let φ : ZMod p → (F⟮a⟯ →ₐ[F] F⟮a⟯) := fun j ↦
    pb.lift (pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ j) (by
      rw [hmin, artinSchreierPoly, map_sub, map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, add_pow_char, ← map_pow (ZMod.castHom dvd_rfl F⟮a⟯), ZMod.pow_card]
      linear_combination ha')
  let w_of : ZMod p → ValuativeRel F⟮a⟯ := fun j ↦
    ValuativeRel.comap ((algebraMap F⟮a⟯ M).comp (φ j).toRingHom)
  have hw_ext (j : ZMod p) : w_of j ∈ extensions F F⟮a⟯ := by
    rw [mem_extensions]; let := w_of j; refine ⟨fun x y ↦ ?_⟩
    rw [ValuativeRel.comap_vle_iff]
    change algebraMap F⟮a⟯ M ((φ j) (algebraMap F F⟮a⟯ x)) ≤ᵥ
      algebraMap F⟮a⟯ M ((φ j) (algebraMap F F⟮a⟯ y)) ↔ x ≤ᵥ y
    rw [(φ j).commutes, (φ j).commutes, ← IsScalarTower.algebraMap_apply F F⟮a⟯ M,
      ← IsScalarTower.algebraMap_apply F F⟮a⟯ M, ValuativeExtension.vle_iff_vle (A := F) (B := M)]
  let w_ext : ZMod p → extensions F F⟮a⟯ := fun j ↦ ⟨w_of j, hw_ext j⟩
  have hcast (f : F⟮a⟯ →+* M) (k : ZMod p) :
      f (ZMod.castHom dvd_rfl F⟮a⟯ k) = ZMod.castHom dvd_rfl M k := by
    rw [← ZMod.natCast_zmod_val k]; simp only [map_natCast]
  have hcast_φ (ℓ k : ZMod p) :
      φ ℓ (ZMod.castHom dvd_rfl F⟮a⟯ k) = ZMod.castHom dvd_rfl F⟮a⟯ k := by
    rw [← ZMod.natCast_zmod_val k]; simp only [map_natCast]
  have hφ_gen (ℓ : ZMod p) : φ ℓ pb.gen = pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ ℓ := pb.lift_gen _ _
  have hw_inj : Function.Injective w_ext := by
    intro j ℓ h; by_contra hne
    have hw : w_of j = w_of ℓ := congrArg Subtype.val h
    let x : F⟮a⟯ := pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ (j₀ - j)
    have hφj : algebraMap F⟮a⟯ M (φ j x) = a + ZMod.castHom dvd_rfl M j₀ := by
      have h1 : φ j x = pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ j₀ := by
        change φ j (pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ (j₀ - j)) = _
        rw [map_add, hφ_gen, hcast_φ, add_assoc, ← map_add, add_sub_cancel]
      rw [h1, map_add, hpb_val, hcast]
    have hφl : algebraMap F⟮a⟯ M (φ ℓ x) =
        (a + ZMod.castHom dvd_rfl M j₀) + ZMod.castHom dvd_rfl M (ℓ - j) := by
      have h1 : φ ℓ x = (pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ j₀) +
          ZMod.castHom dvd_rfl F⟮a⟯ (ℓ - j) := by
        change φ ℓ (pb.gen + ZMod.castHom dvd_rfl F⟮a⟯ (j₀ - j)) = _
        rw [map_add, hφ_gen, hcast_φ, add_assoc, add_assoc, ← map_add, ← map_add]; congr 2; ring
      rw [h1, map_add, map_add, hpb_val, hcast, hcast]
    have hv_diff : valuation M (ZMod.castHom dvd_rfl M (ℓ - j)) = 1 :=
      hvj (ℓ - j) (sub_ne_zero.mpr (Ne.symm hne))
    have hv_sum : valuation M ((a + ZMod.castHom dvd_rfl M j₀) +
        ZMod.castHom dvd_rfl M (ℓ - j)) = 1 := by
      rw [show (a + ZMod.castHom dvd_rfl M j₀) + ZMod.castHom dvd_rfl M (ℓ - j) =
          ZMod.castHom dvd_rfl M (ℓ - j) - (-(a + ZMod.castHom dvd_rfl M j₀)) by ring,
        Valuation.map_sub_eq_of_lt_left (valuation M)
          (by rw [Valuation.map_neg, hv_diff]; exact hva), hv_diff]
    have hle_l : (w_of ℓ).vle 1 x := (ValuativeRel.comap_vle_iff _).mpr (by
      change algebraMap F⟮a⟯ M ((φ ℓ) 1) ≤ᵥ algebraMap F⟮a⟯ M ((φ ℓ) x)
      rw [map_one, map_one, hφl, (valuation M).vle_iff_le, map_one, hv_sum])
    rw [← hw] at hle_l
    have hle_j : algebraMap F⟮a⟯ M ((φ j) 1) ≤ᵥ algebraMap F⟮a⟯ M ((φ j) x) :=
      (ValuativeRel.comap_vle_iff _).mp hle_l
    rw [map_one, map_one, hφj, (valuation M).vle_iff_le, map_one] at hle_j
    exact not_le_of_gt hva hle_j
  have hle : p ≤ Nat.card (extensions F F⟮a⟯) := by
    let : Fintype (extensions F F⟮a⟯) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← ZMod.card p]
    exact Fintype.card_le_of_injective w_ext hw_inj
  have hcard : Nat.card (extensions F F⟮a⟯) = p :=
    le_antisymm ((natCard_extensions_le_finrank F F⟮a⟯).trans_eq hfin) hle
  refine ⟨hcard, ?_⟩
  let := ValuativeRel.comap (algebraMap F⟮a⟯ M)
  have : ValuativeExtension F F⟮a⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField F⟮a⟯
  exact ValuativeExtension.isImmediate_of_natCard_extensions_eq_finrank (hcard.trans hfin.symm)

private theorem aux_base {K : Type*} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [CharP (AlgebraicClosure K) p]
    (w : extensions K (AlgebraicClosure K)) {c : K} {a : AlgebraicClosure K}
    (ha : a ^ p - a = algebraMap K (AlgebraicClosure K) c)
    (hfin : Module.finrank K K⟮a⟯ = p) {j₀ : ZMod p}
    (hva : letI := w.1
      valuation (AlgebraicClosure K) (a + ZMod.castHom dvd_rfl (AlgebraicClosure K) j₀) < 1)
    (hvj : ∀ j : ZMod p, j ≠ 0 →
      letI := w.1
      valuation (AlgebraicClosure K) (ZMod.castHom dvd_rfl (AlgebraicClosure K) j) = 1) :
    Nat.card (extensions K K⟮a⟯) = p ∧
      (letI := w.1
       haveI : ValuativeExtension K (AlgebraicClosure K) := w.2
       letI := ValuativeRel.comap (algebraMap K⟮a⟯ (AlgebraicClosure K))
       haveI : ValuativeExtension K K⟮a⟯ :=
         ValuativeExtension.valuativeExtension_of_intermediateField K⟮a⟯
       ValuativeExtension.IsImmediate K K⟮a⟯) := by
  let := w.1; have : ValuativeExtension K (AlgebraicClosure K) := w.2
  exact natCard_extensions_and_isImmediate_adjoin_artinSchreier ha hfin hva hvj

private theorem aux_perfectClosure {K : Type*} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [CharP (AlgebraicClosure K) p]
    (w : extensions K (AlgebraicClosure K)) {c : K} {a : AlgebraicClosure K}
    (ha : a ^ p - a = algebraMap K (AlgebraicClosure K) c)
    (hfin : Module.finrank (perfectClosure K (AlgebraicClosure K))
      ((perfectClosure K (AlgebraicClosure K))⟮a⟯) = p) {j₀ : ZMod p}
    (hva : letI := w.1
      valuation (AlgebraicClosure K) (a + ZMod.castHom dvd_rfl (AlgebraicClosure K) j₀) < 1)
    (hvj : ∀ j : ZMod p, j ≠ 0 →
      letI := w.1
      valuation (AlgebraicClosure K) (ZMod.castHom dvd_rfl (AlgebraicClosure K) j) = 1) :
    let L := perfectClosure K (AlgebraicClosure K)
    letI := w.1
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    Nat.card (extensions L L⟮a⟯) = p ∧
      (haveI : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap _ _
       letI := ValuativeRel.comap (algebraMap L⟮a⟯ (AlgebraicClosure K))
       haveI : ValuativeExtension L L⟮a⟯ :=
         ValuativeExtension.valuativeExtension_of_intermediateField _
       ValuativeExtension.IsImmediate L L⟮a⟯) := by
  let L := perfectClosure K (AlgebraicClosure K)
  let := w.1; let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have haL : a ^ p - a = algebraMap L (AlgebraicClosure K) (algebraMap K L c) := by
    rwa [← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
  exact natCard_extensions_and_isImmediate_adjoin_artinSchreier haL hfin hva hvj

private theorem isInseparablyDefectless_perfectClosure_aux
    {K : Type*} [Field K] [ValuativeRel K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (w : extensions K (AlgebraicClosure K)) :
    let L := perfectClosure K (AlgebraicClosure K)
    letI := w.1; letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    IsInseparablyDefectless L := by
  let L := perfectClosure K (AlgebraicClosure K)
  let := w.1; let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have : PerfectRing L p := PerfectRing.ofSurjective L p fun y ↦ by
    obtain ⟨n, x, hx⟩ := exists_mem_pthRootLevel_of_mem_perfectClosure
      (K := K) (Ω := AlgebraicClosure K) (p := p) y.2
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y.1 hp.out.pos
    exact ⟨⟨z, pthRootLevel_le_perfectClosure
      (K := K) (Ω := AlgebraicClosure K) (p := p) (n + 1)
      ⟨x, by rw [pow_succ', pow_mul, hz, hx]⟩⟩, Subtype.ext hz⟩
  have : PerfectField L := PerfectRing.toPerfectField L p
  exact PerfectField.isInseparablyDefectless

private theorem not_isHenselian_perfectClosure_aux
    {K : Type*} [Field K] [ValuativeRel K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {c : K} (w : extensions K (AlgebraicClosure K))
    (hcard : ∀ a : AlgebraicClosure K, a ^ p - a = algebraMap K (AlgebraicClosure K) c →
      let L := perfectClosure K (AlgebraicClosure K)
      letI := w.1; letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      Nat.card (extensions L L⟮a⟯) = p) :
    let L := perfectClosure K (AlgebraicClosure K)
    letI := w.1; letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    ¬ IsHenselian L := by
  let L := perfectClosure K (AlgebraicClosure K)
  let := w.1; let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have hdeg : ((artinSchreierPoly p c).map (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective,
      Polynomial.degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero,
      artinSchreierPoly_natDegree]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have ha' : a ^ p - a = algebraMap K (AlgebraicClosure K) c := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, artinSchreierPoly,
      map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at ha
    exact ha
  have haL : a ^ p - a = algebraMap L (AlgebraicClosure K) (algebraMap K L c) := by
    rwa [← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
  have hint : IsIntegral L a :=
    ⟨artinSchreierPoly p (algebraMap K L c), artinSchreierPoly_monic _, by
      simp [artinSchreierPoly, haL]⟩
  have : FiniteDimensional L L⟮a⟯ := IntermediateField.adjoin.finiteDimensional hint
  change ¬ IsHenselian L
  intro hH
  have : IsHenselian L := hH
  have : Subsingleton (extensions L L⟮a⟯) :=
    IsHenselian.subsingleton_extensions (K := L) (L := L⟮a⟯)
  have hle1 : Nat.card (extensions L L⟮a⟯) ≤ 1 := by
    let : Fintype (extensions L L⟮a⟯) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff.mpr fun x y ↦ Subsingleton.elim x y
  have hcard_a : Nat.card (extensions L L⟮a⟯) = p := hcard a ha'
  have hp2 : 2 ≤ p := hp.out.two_le; omega

/-! ### Extension counts, immediacy, and non-henselianity of `𝔽_p(t)^{1/p^∞}` -/

private theorem ratFunc_charP (p : ℕ) [Fact p.Prime] : CharP (RatFunc (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p

private theorem algClosure_ratFunc_charP (p : ℕ) [Fact p.Prime] :
    CharP (AlgebraicClosure (RatFunc (ZMod p))) p := by
  have := ratFunc_charP p
  exact charP_of_injective_algebraMap
    (algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))).injective p

private theorem zmod_castHom_eq_ratFunc_C (p : ℕ) [Fact p.Prime]
    [CharP (AlgebraicClosure (RatFunc (ZMod p))) p] (j : ZMod p) :
    ZMod.castHom dvd_rfl (AlgebraicClosure (RatFunc (ZMod p))) j =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) (RatFunc.C j) := by
  rw [← ZMod.natCast_zmod_val j]; simp only [map_natCast]

/-- **Kuhlmann, §14.2, Example 14.13**: `v_t` has `p` distinct extensions from `𝔽_p(t)` to
`𝔽_p(t, a)` for any root `a` of `X^p - X - t`. -/
theorem natCard_extensions_adjoin_artinSchreier_ratFunc_X (p : ℕ) [Fact p.Prime]
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := ratFuncValuativeRel (ZMod p)
    Nat.card (extensions (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮a⟯) = p := by
  let := ratFuncValuativeRel (ZMod p)
  have := ratFunc_charP p; have := algClosure_ratFunc_charP p
  obtain ⟨w⟩ :=
    (inferInstance : Nonempty (extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))))
  obtain ⟨j₀, hj₀⟩ := exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha
  exact (aux_base w ha (finrank_adjoin_artinSchreier_ratFunc_X p ha) (j₀ := j₀)
    (by rw [zmod_castHom_eq_ratFunc_C]; exact hj₀)
    (fun j hj ↦ by rw [zmod_castHom_eq_ratFunc_C]; exact valuation_ratFunc_C_eq_one p w hj)).1

/-- **Kuhlmann, §14.2, Example 14.13**: `(𝔽_p(t, a) | 𝔽_p(t), v_t)` is an immediate
(non-defect Artin–Schreier) extension for every extension `w` of `v_t`. -/
theorem isImmediate_adjoin_artinSchreier_ratFunc_X (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := ratFuncValuativeRel (ZMod p)
    letI := w.1
    haveI : ValuativeExtension (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) := w.2
    letI := ValuativeRel.comap
      (algebraMap (RatFunc (ZMod p))⟮a⟯ (AlgebraicClosure (RatFunc (ZMod p))))
    haveI : ValuativeExtension (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮a⟯ :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.IsImmediate (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮a⟯ := by
  let := ratFuncValuativeRel (ZMod p)
  have := ratFunc_charP p; have := algClosure_ratFunc_charP p
  obtain ⟨j₀, hj₀⟩ := exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha
  exact (aux_base w ha (finrank_adjoin_artinSchreier_ratFunc_X p ha) (j₀ := j₀)
    (by rw [zmod_castHom_eq_ratFunc_C]; exact hj₀)
    (fun j hj ↦ by rw [zmod_castHom_eq_ratFunc_C]; exact valuation_ratFunc_C_eq_one p w hj)).2

/-- **Kuhlmann, §14.2, Example 14.13**: `v_t` has `p` distinct extensions from `𝔽_p(t)^{1/p^∞}`
to `𝔽_p(t)^{1/p^∞}(a)` for any root `a` of `X^p - X - t`. -/
theorem natCard_extensions_adjoin_artinSchreier_perfectClosure_ratFunc_X (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := w.1
    letI := ValuativeRel.comap
      (algebraMap (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        (AlgebraicClosure (RatFunc (ZMod p))))
    Nat.card (extensions
      (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      ((perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))⟮a⟯)) = p := by
  let := ratFuncValuativeRel (ZMod p)
  have := ratFunc_charP p; have := algClosure_ratFunc_charP p
  obtain ⟨j₀, hj₀⟩ := exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha
  exact (aux_perfectClosure w ha (finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X p ha)
    (j₀ := j₀) (by rw [zmod_castHom_eq_ratFunc_C]; exact hj₀)
    (fun j hj ↦ by rw [zmod_castHom_eq_ratFunc_C]; exact valuation_ratFunc_C_eq_one p w hj)).1

/-- **Kuhlmann, §14.2, Example 14.13**: `(𝔽_p(t)^{1/p^∞}(a) | 𝔽_p(t)^{1/p^∞}, v_t)` is an
immediate (non-defect Artin–Schreier) extension for every extension `w` of `v_t`. -/
theorem isImmediate_adjoin_artinSchreier_perfectClosure_ratFunc_X (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X) :
    letI := w.1
    letI := ValuativeRel.comap
      (algebraMap (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        (AlgebraicClosure (RatFunc (ZMod p))))
    haveI : ValuativeExtension
        (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        (AlgebraicClosure (RatFunc (ZMod p))) := ValuativeExtension.of_comap _ _
    letI := ValuativeRel.comap
      (algebraMap ((perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))⟮a⟯)
        (AlgebraicClosure (RatFunc (ZMod p))))
    haveI : ValuativeExtension
        (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        ((perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))⟮a⟯) :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.IsImmediate
      (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      ((perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))⟮a⟯) := by
  let := ratFuncValuativeRel (ZMod p)
  have := ratFunc_charP p; have := algClosure_ratFunc_charP p
  obtain ⟨j₀, hj₀⟩ := exists_add_zmod_valuation_lt_one_of_artinSchreier_ratFunc_X p w ha
  exact (aux_perfectClosure w ha (finrank_adjoin_artinSchreier_perfectClosure_ratFunc_X p ha)
    (j₀ := j₀) (by rw [zmod_castHom_eq_ratFunc_C]; exact hj₀)
    (fun j hj ↦ by rw [zmod_castHom_eq_ratFunc_C]; exact valuation_ratFunc_C_eq_one p w hj)).2

/-- **Kuhlmann, §14.2, Example 14.13** (concluding remark): `𝔽_p(t)^{1/p^∞}` is perfect, hence
inseparably defectless for any extension `w` of `v_t`. -/
theorem isInseparablyDefectless_perfectClosure_ratFunc_zmod (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := w.1
    letI := ValuativeRel.comap
      (algebraMap (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        (AlgebraicClosure (RatFunc (ZMod p))))
    IsInseparablyDefectless
      (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) := by
  let := ratFuncValuativeRel (ZMod p); have := ratFunc_charP p
  exact isInseparablyDefectless_perfectClosure_aux (p := p) w

/-- **Kuhlmann, §14.2, Example 14.13** (concluding remark): `𝔽_p(t)^{1/p^∞}` is not henselian
for any extension `w` of `v_t`. -/
theorem not_isHenselian_perfectClosure_ratFunc_zmod (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := w.1
    letI := ValuativeRel.comap
      (algebraMap (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
        (AlgebraicClosure (RatFunc (ZMod p))))
    ¬ IsHenselian (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) := by
  let := ratFuncValuativeRel (ZMod p); have := ratFunc_charP p
  exact not_isHenselian_perfectClosure_aux (c := (RatFunc.X : RatFunc (ZMod p))) w
    (fun _ ha ↦ natCard_extensions_adjoin_artinSchreier_perfectClosure_ratFunc_X p w ha)

end ValuativeRel
