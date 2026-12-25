/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerMixedValuation

/-!
# Mixed characteristic Kummer extensions, case 3 (Kuhlmann, §13.5, Lemma 13.22)

We prove case 3 of Kuhlmann §13.5, Lemma 13.22: when `kummerMixedValueSet p a` has no least
element, `(K(ϑ) | K, v)` is immediate and purely wild.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.22).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_22

variable {p : ℕ} [hp : Fact p.Prime]

section Case2And3

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]

local notation "K̃" => AlgebraicClosure K

/-! ### Case 3: no least element (immediate purely wild) -/

omit [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p] hp in
private theorem valuation_prod_sub_lt' {F : Type*} [Field F] [ValuativeRel F]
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

/-- **Kuhlmann, §13.5, Lemma 13.22 (case 3)**: if `v(a - ℘̃(K))` has no multiplicative least
element (additive: no maximal element), then `(K(ϑ)|K, v)` is immediate and purely wild. -/
theorem kummerMixed_case3 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K))
    (hno : ¬ ∃ γ, IsLeast (kummerMixedValueSet p a) γ) :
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
  have : CharZero K̃ := charZero_of_injective_algebraMap (algebraMap K K̃).injective
  have : CharP 𝓀[K̃] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[K̃]).injective p
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_kummer (p := p) hϑ hnp).1
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hgtp : ∀ c : K, valuation K (p : K) ^ p <
      valuation K (a - c ^ p - (p : K) * c) ^ (p - 1) := fun c ↦
    lt_of_le_of_ne (kummerMixed_le_bound hϑ hnp ha c) fun h ↦
      hno ⟨_, ⟨c, rfl⟩, by
        rintro _ ⟨c₁, rfl⟩
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (kummerMixed_le_bound hϑ hnp ha c₁)
          (h ▸ pow_lt_pow_left₀ hlt zero_le hp1)⟩
  set z : K̃ := ϑ - 1
  have hvz_sub : ∀ c : K, valuation K̃ (z - algebraMap K K̃ c) ^ p =
      ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (a - c ^ p - (p : K) * c)) :=
    fun c ↦ valuation_mixed_sub_one_sub_pow_eq (p := p) hϑ ha (hgtp c)
  have hno_z : ∀ c : K, ∃ c₁ : K,
      valuation K̃ (z - algebraMap K K̃ c₁) < valuation K̃ (z - algebraMap K K̃ c) := fun c ↦ by
    have hex : ∃ c₁ : K,
        valuation K (a - c₁ ^ p - (p : K) * c₁) < valuation K (a - c ^ p - (p : K) * c) := by
      by_contra hall; push Not at hall
      exact hno ⟨_, ⟨c, rfl⟩, by rintro _ ⟨c₁, rfl⟩; exact hall c₁⟩
    obtain ⟨c₁, hc₁⟩ := hex; refine ⟨c₁, ?_⟩; by_contra hge; push Not at hge
    have hpow := pow_le_pow_left₀ zero_le hge p; rw [hvz_sub c, hvz_sub c₁] at hpow
    exact not_lt_of_ge hpow (ValuativeExtension.mapValueGroupWithZero_strictMono hc₁)
  have hσz : ∀ σ : K̃ ≃ₐ[K] K̃, valuation K̃ (z - σ z) ^ (p - 1) ≤
      ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (p : K)) := fun σ ↦ by
    have ha1 : valuation K a < 1 := ha.trans valuation_natCast_prime_lt_one
    have hvϑ : valuation K̃ ϑ = 1 := valuation_eq_of_pow_eq (p := p) (by
      have haL : valuation K̃ (algebraMap K K̃ a) < 1 := map_val_lt_one ha1
      rw [← map_pow, one_pow, hϑ, map_add, map_one, add_comm,
        Valuation.map_add_eq_of_lt_right (valuation K̃) (by simpa using haL), map_one])
    have hϑ0 : ϑ ≠ 0 := (Valuation.ne_zero_iff _).mp (hvϑ.symm ▸ one_ne_zero)
    set ζ : K̃ := σ ϑ / ϑ
    have hζp : ζ ^ p = 1 := by
      rw [div_pow, ← map_pow, hϑ, σ.commutes, ← hϑ, div_self (pow_ne_zero p hϑ0)]
    have hvζ : valuation K̃ ζ = 1 :=
      valuation_eq_of_pow_eq (p := p) (by rw [← map_pow, one_pow, hζp, map_one])
    set u : K̃ := ζ - 1
    have hvu1 : valuation K̃ u < 1 := by
      let ζO : 𝒪[K̃] := ⟨ζ, mem_integer_iff_valuation_le_one.mpr hvζ.le⟩
      have hres : (IsLocalRing.residue 𝒪[K̃] (ζO - 1)) ^ p = 0 := by
        rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow,
          ← map_one (IsLocalRing.residue 𝒪[K̃]), ← map_sub, IsLocalRing.residue_eq_zero_iff,
          mem_maximalIdeal_iff_valuation_lt_one]
        change valuation K̃ (ζ ^ p - 1) < 1; rw [hζp, sub_self, map_zero]; exact zero_lt_one
      exact (mem_maximalIdeal_iff_valuation_lt_one (ζO - 1)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hres))
    have hvu_le : valuation K̃ u ^ (p - 1) ≤ valuation K̃ (p : K̃) := by
      by_contra hgt; push Not at hgt
      have hupos : 0 < valuation K̃ u := by
        by_contra h0
        have h' : valuation K̃ u = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [h', zero_pow hp1] at hgt
        exact not_lt_of_ge zero_le ((valuation_natCast_prime_pos (K := K̃) (p := p)).trans hgt)
      have hpu : valuation K̃ ((p : K̃) * u) < valuation K̃ (u ^ p) := by
        rw [map_mul, map_pow, show valuation K̃ u ^ p = valuation K̃ u ^ (p - 1) * valuation K̃ u by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]]
        exact mul_lt_mul_of_pos_right hgt hupos
      have hg : valuation K̃ (∑ i ∈ Finset.Ioo 1 p, (p.choose i : K̃) * u ^ i) <
          valuation K̃ (u ^ p) := by
        refine Valuation.map_sum_lt (valuation K̃) (by rw [map_pow]; exact (pow_pos hupos p).ne')
          fun i hi ↦ ?_
        rw [Finset.mem_Ioo] at hi; rw [map_mul, map_pow]
        have hch := valuation_choose_mul_le (p := p) (F := K̃) (by omega) hi.2
        have hui : valuation K̃ u ^ i ≤ valuation K̃ u :=
          pow_le_of_le_one zero_le hvu1.le (by omega)
        exact (mul_le_mul hch hui zero_le zero_le).trans_lt (by rwa [← map_mul])
      have h0 : u ^ p + ((∑ i ∈ Finset.Ioo 1 p, (p.choose i : K̃) * u ^ i) + (p : K̃) * u) = 0 := by
        have h := add_one_pow_eq_kummer (p := p) u
        rw [show u + 1 = ζ by simp [u], hζp] at h
        linear_combination -h
      have hval : valuation K̃ (u ^ p) = 0 := by
        have := Valuation.map_add_eq_of_lt_left (valuation K̃)
          (Valuation.map_add_lt (valuation K̃) hg hpu)
        rw [h0, map_zero] at this
        exact this.symm
      rw [map_pow] at hval
      exact (pow_pos hupos p).ne' hval
    have hzσ : z - σ z = -(ϑ * u) := by
      have hσ1 : σ z = σ ϑ - 1 := by simp [z]
      rw [hσ1]; simp only [z, u, ζ]; field_simp [hϑ0]; ring
    rw [hzσ, Valuation.map_neg, map_mul, hvϑ, one_mul]
    exact hvu_le.trans_eq (by
      rw [show (p : K̃) = algebraMap K K̃ (p : K) by simp,
        ← ValuativeExtension.mapValueGroupWithZero_valuation])
  have happrox_root_z : ∀ β : K̃, Module.finrank K K⟮β⟯ < p →
      ∃ c : K, valuation K̃ (z - algebraMap K K̃ c) < valuation K̃ (z - β) := fun β hβdeg ↦ by
    by_contra hall; push Not at hall
    have hlt_all : ∀ c : K, valuation K̃ (z - β) < valuation K̃ (z - algebraMap K K̃ c) := fun c ↦
      let ⟨c₁, hc₁⟩ := hno_z c; lt_of_le_of_lt (hall c₁) hc₁
    have : FiniteDimensional K K⟮β⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
    have hdvd : ¬ ringChar 𝓀[K] ∣ Module.finrank K K⟮β⟯ := by
      rw [ringChar.eq 𝓀[K] p]; exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hβdeg
    have hax := valuation_sub_inv_finrank_mul_trace_le_diameter β hdvd
    set c₀ : K := (Module.finrank K K⟮β⟯ : K)⁻¹ *
      Algebra.trace K K⟮β⟯ ⟨β, mem_adjoin_simple_self K β⟩
    obtain ⟨c₁, hc₁⟩ := hno_z c₀
    have hdiam : diameter β ≤ valuation K̃ (z - algebraMap K K̃ c₁) := by
      rw [diameter_le_iff]; intro σ
      have hσ_pres : valuation K̃ (σ (z - β)) = valuation K̃ (z - β) :=
        valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
          ((IntermediateField.topEquiv.trans σ).trans IntermediateField.topEquiv.symm)
          ⟨z - β, trivial⟩
      have hσz_le : valuation K̃ (z - σ z) ≤ valuation K̃ (z - algebraMap K K̃ c₁) := by
        by_contra hgt; push Not at hgt
        have hpow1 := pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero
        have hpow2 := pow_lt_pow_left₀ hpow1 zero_le hp1
        rw [hvz_sub c₁, ← pow_mul, mul_comm p (p - 1), pow_mul] at hpow2
        have hle_p : (valuation K̃ (z - σ z) ^ (p - 1)) ^ p ≤
            ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (p : K) ^ p) := by
          rw [map_pow]; exact pow_le_pow_left₀ zero_le (hσz σ) p
        have hgt_p : ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (p : K) ^ p) <
            ValuativeExtension.mapValueGroupWithZero K K̃
              (valuation K (a - c₁ ^ p - (p : K) * c₁)) ^ (p - 1) := by
          have h := ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := K̃) (hgtp c₁)
          simpa only [map_pow] using h
        exact not_lt_of_ge hle_p (hgt_p.trans hpow2)
      rw [show β - σ β = (σ (z - β) - (z - β)) + (z - σ z) by rw [map_sub]; ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans (max_le
        ((Valuation.map_sub_le (valuation K̃) hσ_pres.le le_rfl).trans (hlt_all c₁).le) hσz_le)
    have hzc₀ : valuation K̃ (z - algebraMap K K̃ c₀) ≤ valuation K̃ (z - algebraMap K K̃ c₁) := by
      rw [show z - algebraMap K K̃ c₀ = (z - β) + (β - algebraMap K K̃ c₀) by ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
        (max_le (hlt_all c₁).le (hax.trans hdiam))
    exact not_lt_of_ge hzc₀ hc₁
  have happrox_root : ∀ β : K̃, Module.finrank K K⟮β⟯ < p →
      ∃ c : K, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) := fun β hβdeg ↦ by
    have heqF : K⟮β - 1⟯ = K⟮β⟯ := le_antisymm
      (adjoin_simple_le_iff.mpr (sub_mem (mem_adjoin_simple_self K β) (one_mem _)))
      (adjoin_simple_le_iff.mpr (by
        simpa using add_mem (mem_adjoin_simple_self K (β - 1)) (one_mem K⟮β - 1⟯)))
    obtain ⟨c, hc⟩ := happrox_root_z (β - 1) (heqF ▸ hβdeg)
    refine ⟨c + 1, ?_⟩
    simpa only [z, map_add, map_one, show ϑ - (algebraMap K K̃ c + 1) =
      ϑ - 1 - algebraMap K K̃ c by ring, show ϑ - 1 - (β - 1) = ϑ - β by ring] using hc
  have happrox_poly : ∀ g : K[X], g ≠ 0 → g.natDegree < p →
      ∃ c : K, valuation K̃ (aeval ϑ g - algebraMap K K̃ (g.eval c)) <
        valuation K̃ (aeval ϑ g) := fun g hg0 hgdeg ↦ by
    have hsplit : (g.map (algebraMap K K̃)).Splits := IsAlgClosed.splits _
    set s : Multiset K̃ := (g.map (algebraMap K K̃)).roots
    have hroots : ∀ β ∈ s, ∃ c : K, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) :=
      fun β hβ ↦ happrox_root β (by
        rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic β).isIntegral]
        have haev : aeval β g = 0 := by
          rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots (Polynomial.map_ne_zero hg0)).mp hβ
        exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd K β haev) hg0) hgdeg)
    obtain ⟨c, hc⟩ : ∃ c : K, ∀ β ∈ s,
        valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ (ϑ - β) := by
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
    exact mul_lt_mul_of_pos_left (valuation_prod_sub_lt' s hc)
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simp [hg0])))
  have hint : IsIntegral K ϑ := (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  have happrox_elem : ∀ x : K⟮ϑ⟯, x ≠ 0 →
      ∃ y : K, valuation K⟮ϑ⟯ (x - algebraMap K K⟮ϑ⟯ y) < valuation K⟮ϑ⟯ x := fun x hx0 ↦ by
    let pb := IntermediateField.adjoin.powerBasis hint
    let g : K[X] := ∑ i : Fin pb.dim, C (pb.basis.repr x i) * X ^ (i : ℕ)
    have hgx : aeval ϑ g = x.1 := by
      simpa [g, map_sum, PowerBasis.coe_basis, Algebra.smul_def, aeval_X, aeval_C, pb,
        IntermediateField.adjoin.powerBasis_gen] using congrArg Subtype.val (pb.basis.sum_repr x)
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
      · obtain ⟨w, hw⟩ := happrox_elem x.1 hx0
        have hwv : valuation K w ≤ 1 := by
          have heq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ w) = valuation K⟮ϑ⟯ x.1 := by
            rw [show algebraMap K K⟮ϑ⟯ w = x.1 - (x.1 - algebraMap K K⟮ϑ⟯ w) by ring]
            exact Valuation.map_sub_eq_of_lt_left (valuation K⟮ϑ⟯) hw
          rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯)] at heq
          exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
            (B := K⟮ϑ⟯)).le_iff_le.mp
              (by rw [map_one, heq]; exact mem_integer_iff_valuation_le_one.mp x.2)
        refine ⟨IsLocalRing.residue 𝒪[K] ⟨w, mem_integer_iff_valuation_le_one.mpr hwv⟩, ?_⟩
        rw [← sub_eq_zero]
        change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯])
          (IsLocalRing.residue 𝒪[K] ⟨w, mem_integer_iff_valuation_le_one.mpr hwv⟩) -
          IsLocalRing.residue 𝒪[K⟮ϑ⟯] x = 0
        rw [IsLocalRing.ResidueField.map_residue, ← map_sub, IsLocalRing.residue_eq_zero_iff,
          mem_maximalIdeal_iff_valuation_lt_one]
        change valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ w - x.1) < 1
        rw [Valuation.map_sub_swap]
        exact lt_of_lt_of_le hw (mem_integer_iff_valuation_le_one.mp x.2)
  exact ⟨himm, isPurelyWild_of_isImmediate K⟮ϑ⟯ himm⟩

end Case2And3

end Lemma13_22

end ValuativeRel

