/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierCases

/-!
# Artin–Schreier extensions of henselian fields, case 3 (Kuhlmann, Lemma 13.18)

For a henselian valued field `(K, v)` of characteristic `p > 0` and an Artin–Schreier extension
`K(ϑ) | K` with `ϑ ^ p - ϑ = a`, we formalize case 3 of Kuhlmann's Lemma 13.18: if
`v(a - ℘(K))` has no maximal element, then `K(ϑ) | K` is immediate and purely wild.
Cases 1 and 2 are in `ValuationTheory/Tame/ArtinSchreierCases.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.4 (Lemma 13.18) and
  Lemma 11.72.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_18

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

private theorem valuation_prod_sub_lt {F : Type*} [Field F] [ValuativeRel F]
    {ϑ c : F} (s : Multiset F) (hs : ∀ β ∈ s, valuation F (ϑ - c) < valuation F (ϑ - β)) :
    valuation F ((s.map (ϑ - ·)).prod - (s.map (c - ·)).prod) <
      valuation F (s.map (ϑ - ·)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons β s ih =>
    have hβ := hs β (Multiset.mem_cons_self β s)
    have ih' := ih fun γ hγ ↦ hs γ (Multiset.mem_cons_of_mem hγ)
    have hB : valuation F (c - β) = valuation F (ϑ - β) := by
      rw [show c - β = (ϑ - β) - (ϑ - c) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation F) hβ
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [show (ϑ - β) * (s.map (ϑ - ·)).prod - (c - β) * (s.map (c - ·)).prod =
        (ϑ - c) * (s.map (ϑ - ·)).prod + (c - β) * ((s.map (ϑ - ·)).prod - (s.map (c - ·)).prod) by
      ring]
    refine lt_of_le_of_lt (Valuation.map_add_le_max' (valuation F) _ _) (max_lt ?_ ?_)
    · change valuation F _ < _; rw [map_mul, map_mul]
      exact mul_lt_mul_of_pos_right hβ (lt_of_le_of_lt zero_le ih')
    · change valuation F _ < _; rw [map_mul, map_mul, hB]
      exact mul_lt_mul_of_pos_left ih' (lt_of_le_of_lt zero_le hβ)

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 3)**: if `v(a - ℘(K))` has no multiplicative least
element (additive: no maximal element), then `K(ϑ) / K` is immediate and purely wild. -/
theorem artinSchreier_case3 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (hno : ¬ ∃ γ, IsLeast (artinSchreierValueSet p a) γ) :
    (letI := absoluteValuativeRel K
     haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
     letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
     haveI : ValuativeExtension K K⟮ϑ⟯ :=
       ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
     ValuativeExtension.IsImmediate K K⟮ϑ⟯) ∧ IsPurelyWild K K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have : ValuativeExtension K⟮ϑ⟯ K̃ := ValuativeExtension.of_comap K⟮ϑ⟯ _
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hgt1 : ∀ c : K, 1 < valuation K (a - (c ^ p - c)) := fun c ↦
    lt_of_le_of_ne (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨c, rfl⟩) fun h1 ↦
      hno ⟨1, ⟨c, h1.symm⟩, fun _ hγ ↦ one_le_of_mem_artinSchreierValueSet hϑ hmem hγ⟩
  have hvϑ_sub : ∀ c : K, 1 < valuation K̃ (ϑ - algebraMap K K̃ c) ∧
      valuation K̃ (ϑ - algebraMap K K̃ c) ^ p =
        ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (a - (c ^ p - c))) := fun c ↦ by
    have h1 : (ϑ - algebraMap K K̃ c) ^ p - (ϑ - algebraMap K K̃ c) =
        algebraMap K K̃ (a - (c ^ p - c)) := by
      rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ
    obtain ⟨h2, h3⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (by
      rw [h1, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K̃),
        ← map_one (ValuativeExtension.mapValueGroupWithZero K K̃)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono (hgt1 c))
    exact ⟨h2, h3.trans (by rw [h1, ← ValuativeExtension.mapValueGroupWithZero_valuation])⟩
  have hno_ϑ : ∀ c : K, ∃ c₁ : K,
      valuation K̃ (ϑ - algebraMap K K̃ c₁) < valuation K̃ (ϑ - algebraMap K K̃ c) := fun c ↦ by
    have hex : ∃ c₁ : K, valuation K (a - (c₁ ^ p - c₁)) < valuation K (a - (c ^ p - c)) := by
      by_contra hall; push Not at hall
      exact hno ⟨_, ⟨c, rfl⟩, by rintro _ ⟨c₁, rfl⟩; exact hall c₁⟩
    obtain ⟨c₁, hc₁⟩ := hex; refine ⟨c₁, ?_⟩; by_contra hge; push Not at hge
    have hpow := pow_le_pow_left₀ zero_le hge p
    rw [(hvϑ_sub c).2, (hvϑ_sub c₁).2] at hpow
    exact not_lt_of_ge hpow (ValuativeExtension.mapValueGroupWithZero_strictMono hc₁)
  have happrox_root : ∀ β : K̃, Module.finrank K K⟮β⟯ < p →
      ∃ c : K, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) := fun β hβdeg ↦ by
    by_contra hall; push Not at hall
    have hlt_all : ∀ c : K, valuation K̃ (ϑ - β) < valuation K̃ (ϑ - algebraMap K K̃ c) := fun c ↦
      let ⟨c₁, hc₁⟩ := hno_ϑ c; lt_of_le_of_lt (hall c₁) hc₁
    have : FiniteDimensional K K⟮β⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
    have hdvd : ¬ ringChar 𝓀[K] ∣ Module.finrank K K⟮β⟯ := by
      rw [ringChar_residueField]; exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hβdeg
    have hax := valuation_sub_inv_finrank_mul_trace_le_diameter β hdvd
    set c₀ : K := (Module.finrank K K⟮β⟯ : K)⁻¹ *
      Algebra.trace K K⟮β⟯ ⟨β, mem_adjoin_simple_self K β⟩
    have hdiam : diameter β ≤ max (valuation K̃ (ϑ - β)) 1 := by
      rw [diameter_le_iff]; intro σ
      have hσϑ : valuation K̃ (ϑ - σ ϑ) ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h0 : (ϑ - σ ϑ) ^ p = ϑ - σ ϑ := sub_eq_zero.mp (by
          rw [sub_pow_char]; have := congrArg σ hϑ
          rw [map_sub, map_pow, σ.commutes] at this; linear_combination hϑ - this)
        have hv0 := congrArg (valuation K̃) h0; rw [map_pow] at hv0
        exact (lt_self_pow₀ hgt hp.out.one_lt).ne' hv0
      have hσ_pres : valuation K̃ (σ (ϑ - β)) = valuation K̃ (ϑ - β) :=
        valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
          ((IntermediateField.topEquiv.trans σ).trans IntermediateField.topEquiv.symm)
          ⟨ϑ - β, trivial⟩
      rw [show β - σ β = (σ (ϑ - β) - (ϑ - β)) + (ϑ - σ ϑ) by rw [map_sub]; ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans (max_le
        ((Valuation.map_sub_le (valuation K̃) hσ_pres.le le_rfl).trans (le_max_left _ _))
        (hσϑ.trans (le_max_right _ _)))
    have hϑc₀ : valuation K̃ (ϑ - algebraMap K K̃ c₀) ≤ max (valuation K̃ (ϑ - β)) 1 := by
      rw [show ϑ - algebraMap K K̃ c₀ = (ϑ - β) + (β - algebraMap K K̃ c₀) by ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
        (max_le (le_max_left _ _) (hax.trans hdiam))
    rcases le_or_gt (valuation K̃ (ϑ - β)) 1 with hle | hgt
    · rw [max_eq_right hle] at hϑc₀; exact not_lt_of_ge hϑc₀ (hvϑ_sub c₀).1
    · rw [max_eq_left hgt.le] at hϑc₀; exact not_lt_of_ge hϑc₀ (hlt_all c₀)
  have happrox_poly : ∀ g : K[X], g ≠ 0 → g.natDegree < p →
      ∃ c : K, valuation K̃ (aeval ϑ g - algebraMap K K̃ (g.eval c)) <
        valuation K̃ (aeval ϑ g) := fun g hg0 hgdeg ↦ by
    have hsplit : (g.map (algebraMap K K̃)).Splits := IsAlgClosed.splits _
    set s : Multiset K̃ := (g.map (algebraMap K K̃)).roots
    have hroots :
        ∀ β ∈ s, ∃ c : K, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) :=
      fun β hβ ↦ happrox_root β (by
        rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic β).isIntegral]
        have haev : aeval β g = 0 := by
          rw [aeval_def, eval₂_eq_eval_map]
          exact (mem_roots (Polynomial.map_ne_zero hg0)).mp hβ
        exact lt_of_le_of_lt
          (Polynomial.natDegree_le_of_dvd (minpoly.dvd K β haev) hg0) hgdeg)
    obtain ⟨c, hc⟩ :
        ∃ c : K, ∀ β ∈ s, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) := by
      classical
      by_cases hs : s.toFinset.Nonempty
      · choose f hf using fun (β : s.toFinset) ↦ hroots β.1 (Multiset.mem_toFinset.mp β.2)
        obtain ⟨β₀, -, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hs)
          (fun β ↦ valuation K̃ (ϑ - algebraMap K K̃ (f β)))
        refine ⟨f β₀, fun β hβ ↦ lt_of_le_of_lt ?_ (hf ⟨β, Multiset.mem_toFinset.mpr hβ⟩)⟩
        rw [← hmin]; exact Finset.inf'_le _ (Finset.mem_attach _ _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨0, fun β hβ ↦ (by simpa [hs] using Multiset.mem_toFinset.mpr hβ)⟩
    refine ⟨c, ?_⟩
    have hval_eval (x : K̃) : (g.map (algebraMap K K̃)).eval x =
        algebraMap K K̃ g.leadingCoeff * (s.map (x - ·)).prod := by
      conv_lhs =>
        rw [hsplit.eq_prod_roots,
          Polynomial.leadingCoeff_map_of_injective (algebraMap K K̃).injective]
      simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, s]
    have hev1 : aeval ϑ g = algebraMap K K̃ g.leadingCoeff * (s.map (ϑ - ·)).prod := by
      rw [aeval_def, eval₂_eq_eval_map, hval_eval]
    have hev2 : algebraMap K K̃ (g.eval c) =
        algebraMap K K̃ g.leadingCoeff * (s.map (algebraMap K K̃ c - ·)).prod := by
      rw [← Polynomial.eval_map_apply, hval_eval]
    rw [hev1, hev2, ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (valuation_prod_sub_lt s hc)
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simp [hg0])))
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have hint : IsIntegral K ϑ := (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  have happrox_elem : ∀ x : K⟮ϑ⟯, x ≠ 0 →
      ∃ y : K, valuation K⟮ϑ⟯ (x - algebraMap K K⟮ϑ⟯ y) < valuation K⟮ϑ⟯ x := fun x hx0 ↦ by
    let pb := IntermediateField.adjoin.powerBasis hint
    let g : K[X] := ∑ i : Fin pb.dim, C (pb.basis.repr x i) * X ^ (i : ℕ)
    have hgx : aeval ϑ g = x.1 := by
      have hrepr := congrArg Subtype.val (pb.basis.sum_repr x)
      simpa [g, map_sum, PowerBasis.coe_basis, Algebra.smul_def, aeval_X, aeval_C,
        pb, IntermediateField.adjoin.powerBasis_gen] using hrepr
    have hg0 : g ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by rw [← hgx, h0, map_zero]; rfl))
    have hgdeg : g.natDegree < p := by
      have hdim : pb.dim = p := by rw [← pb.finrank, hdeg]
      have hle : g.natDegree ≤ p - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (hdim ▸ i.isLt))
      have := hp.out.pos; omega
    obtain ⟨c, hc⟩ := happrox_poly g hg0 hgdeg
    refine ⟨g.eval c, (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K⟮ϑ⟯) (B := K̃)).lt_iff_lt.mp ?_⟩
    simpa [ValuativeExtension.mapValueGroupWithZero_valuation, hgx] using hc
  have himm : ValuativeExtension.IsImmediate K K⟮ϑ⟯ := by
    refine ⟨fun γ ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := valuation_surjective (K := K⟮ϑ⟯) γ
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, by simp⟩
      · obtain ⟨y, hy⟩ := happrox_elem x hx0
        refine ⟨valuation K y, ?_⟩
        rw [ValuativeExtension.mapValueGroupWithZero_valuation,
          show algebraMap K K⟮ϑ⟯ y = x - (x - algebraMap K K⟮ϑ⟯ y) by ring]
        exact Valuation.map_sub_eq_of_lt_left (valuation K⟮ϑ⟯) hy
    · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · exact ⟨0, by rw [map_zero, show x = 0 from Subtype.ext hx0, map_zero]⟩
      · obtain ⟨z, hz⟩ := happrox_elem x.1 hx0
        have hzv : valuation K z ≤ 1 := by
          have heq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ z) = valuation K⟮ϑ⟯ x.1 := by
            rw [show algebraMap K K⟮ϑ⟯ z = x.1 - (x.1 - algebraMap K K⟮ϑ⟯ z) by ring]
            exact Valuation.map_sub_eq_of_lt_left (valuation K⟮ϑ⟯) hz
          rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯)] at heq
          exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
            (B := K⟮ϑ⟯)).le_iff_le.mp
              (by rw [map_one, heq]; exact mem_integer_iff_valuation_le_one.mp x.2)
        refine ⟨IsLocalRing.residue 𝒪[K] ⟨z, mem_integer_iff_valuation_le_one.mpr hzv⟩, ?_⟩
        rw [← sub_eq_zero]
        change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯])
          (IsLocalRing.residue 𝒪[K] ⟨z, mem_integer_iff_valuation_le_one.mpr hzv⟩) -
          IsLocalRing.residue 𝒪[K⟮ϑ⟯] x = 0
        rw [IsLocalRing.ResidueField.map_residue, ← map_sub, IsLocalRing.residue_eq_zero_iff,
          mem_maximalIdeal_iff_valuation_lt_one]
        change valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ z - x.1) < 1
        rw [Valuation.map_sub_swap]
        exact lt_of_lt_of_le hz (mem_integer_iff_valuation_le_one.mp x.2)
  exact ⟨himm, isPurelyWild_of_isImmediate K⟮ϑ⟯ himm⟩

end Lemma13_18

end ValuativeRel
