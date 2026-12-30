/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningHenselian
public import ValuationTheory.Tame.FiniteRankConvex
public import ValuationTheory.Tame.Section14_11
public import ValuationTheory.Tame.Section14_12

/-!
# Helpers for Kuhlmann Proposition 14.41 (`K`-extremal half)
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial
universe u
namespace ValuativeRel

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_exists_irreducible_separable_witness {L : Type u} [Field L] [ValuativeRel L]
    (hnh : ¬ IsHenselian L) :
    ∃ (g : Polynomial 𝒪[L]) (c₀ : 𝒪[L]), g.Monic ∧ Irreducible (g.map (algebraMap 𝒪[L] L)) ∧
      (g.map (algebraMap 𝒪[L] L)).Separable ∧ g.eval c₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] ∧
      IsUnit (g.derivative.eval c₀) ∧ ∀ x : L, (g.map (algebraMap 𝒪[L] L)).eval x ≠ 0 := by
  by_contra hno
  apply hnh
  suffices ∀ n (f : Polynomial 𝒪[L]), f.natDegree = n → f.Monic →
      ∀ a₀ : 𝒪[L], f.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] →
        IsUnit (f.derivative.eval a₀) →
        ∃ a : 𝒪[L], f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] from
    ⟨{ is_henselian := fun f hf a₀ ha₀ hu ↦ this f.natDegree f rfl hf a₀ ha₀ hu }⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hdeg hf a₀ ha₀ hu
    have hdeg_pos : 0 < f.natDegree := by
      by_contra h0; have h0' : f.natDegree = 0 := by omega
      have hc1 : f.coeff 0 = 1 := by
        have := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, h0'] at this
      rw [eq_C_of_natDegree_eq_zero h0', hc1, map_one, eval_one] at ha₀
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[L]).ne_top ((Ideal.eq_top_iff_one _).mpr ha₀)
    let fL : Polynomial L := f.map (algebraMap 𝒪[L] L)
    have hfL_monic : fL.Monic := hf.map _
    have hfL_deg : fL.natDegree = n := by
      rw [natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[L] L), hdeg]
    by_cases hirr : Irreducible fL
    · have hfL'_ne : fL.derivative ≠ 0 := fun h0 ↦ by
        have h1 : algebraMap 𝒪[L] L (f.derivative.eval a₀) = 0 := by
          rw [← eval_map_apply (f := algebraMap 𝒪[L] L) (p := f.derivative) (x := a₀),
            ← derivative_map, h0, eval_zero]
        exact not_isUnit_zero ((IsFractionRing.injective 𝒪[L] L (h1.trans (map_zero _).symm)) ▸ hu)
      have hfL_sep : fL.Separable := hirr.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hfL'_ne)
          (Polynomial.natDegree_derivative_lt (by omega : fL.natDegree ≠ 0))
      by_cases hn1 : f.natDegree = 1
      · let c := f.coeff 0
        have hf_eq : f = X + C c := by
          ext i; rcases i with _ | _ | i
          · simp [c]
          · have := hf.leadingCoeff; rw [Polynomial.leadingCoeff, hn1] at this; simp [this]
          · simp [Polynomial.coeff_X,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i + 2)]
        refine ⟨-c, by rw [IsRoot.def, hf_eq, eval_add, eval_X, eval_C, neg_add_cancel], ?_⟩
        have ha₀' : a₀ + c ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
          rw [hf_eq, eval_add, eval_X, eval_C] at ha₀; exact ha₀
        simpa [sub_eq_add_neg, add_comm] using (IsLocalRing.maximalIdeal 𝒪[L]).neg_mem ha₀'
      · exfalso
        refine hno ⟨f, a₀, hf, hirr, hfL_sep, ha₀, hu, fun x hx ↦ ?_⟩
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
        rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
        · obtain ⟨r, hr⟩ := hu1.exists_right_inv
          have h0 : ((X - C x) * r).natDegree = 0 := by rw [hr, natDegree_one]
          rw [natDegree_mul (Polynomial.X_sub_C_ne_zero x)
            (right_ne_zero_of_mul (by rw [hr]; exact one_ne_zero)),
            Polynomial.natDegree_X_sub_C] at h0; omega
        · obtain ⟨r, hr⟩ := hu2.exists_right_inv
          have hq0 : q ≠ 0 := right_ne_zero_of_mul (by rw [← hq]; exact hfL_monic.ne_zero)
          have h0 : (q * r).natDegree = 0 := by rw [hr, natDegree_one]
          rw [natDegree_mul hq0 (right_ne_zero_of_mul (by rw [hr]; exact one_ne_zero))] at h0
          have hmul := congrArg Polynomial.natDegree hq
          rw [natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0,
            Polynomial.natDegree_X_sub_C, hfL_deg] at hmul; omega
    · have hnot_unit : ¬ IsUnit fL := fun huL ↦ by
        obtain ⟨g, hg⟩ := huL.exists_right_inv
        have h0 : (fL * g).natDegree = 0 := by rw [hg, natDegree_one]
        rw [natDegree_mul hfL_monic.ne_zero
          (right_ne_zero_of_mul (by rw [hg]; exact one_ne_zero))] at h0; omega
      have hfac : ∃ g₁ g₂ : Polynomial L, fL = g₁ * g₂ ∧ ¬ IsUnit g₁ ∧ ¬ IsUnit g₂ := by
        by_contra hno'; apply hirr; refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
        by_contra h; exact hno' ⟨a, b, hab, fun ha ↦ h (Or.inl ha), fun hb ↦ h (Or.inr hb)⟩
      obtain ⟨g₁, g₂, hfL_eq, hg₁_nu, hg₂_nu⟩ := hfac
      have hg₁_ne : g₁ ≠ 0 := left_ne_zero_of_mul (hfL_eq ▸ hfL_monic.ne_zero)
      have hg₂_ne : g₂ ≠ 0 := right_ne_zero_of_mul (hfL_eq ▸ hfL_monic.ne_zero)
      obtain ⟨G₁, hG₁⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd L hf ⟨g₂, hfL_eq⟩
      obtain ⟨G₂, hG₂⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd L hf ⟨g₁, mul_comm g₁ g₂ ▸ hfL_eq⟩
      have hlc : g₁.leadingCoeff * g₂.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hfL_eq, hfL_monic.leadingCoeff]
      have hprod : f = G₁ * G₂ := by
        apply Polynomial.map_injective (algebraMap 𝒪[L] L) (IsFractionRing.injective 𝒪[L] L)
        rw [Polynomial.map_mul]; change fL = _
        rw [hfL_eq, ← hG₁, ← hG₂, mul_assoc, mul_left_comm (C g₁.leadingCoeff), ← mul_assoc,
          ← C_mul, hlc, C_1, mul_one]
      have hmonic_of {G : Polynomial 𝒪[L]} {g : Polynomial L} (hg : g ≠ 0)
          (hG : G.map (algebraMap 𝒪[L] L) * C g.leadingCoeff = g) : G.Monic := by
        have h1 : (G.map (algebraMap 𝒪[L] L)).leadingCoeff * g.leadingCoeff = g.leadingCoeff := by
          conv_lhs => rw [← leadingCoeff_C g.leadingCoeff, ← leadingCoeff_mul, hG]
        have h2 := mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hg) (h1.trans (one_mul _).symm)
        rw [leadingCoeff_map_of_injective (IsFractionRing.injective 𝒪[L] L)] at h2
        exact (IsFractionRing.injective 𝒪[L] L) (h2.trans (map_one _).symm)
      have hG₁_monic : G₁.Monic := hmonic_of hg₁_ne hG₁
      have hG₂_monic : G₂.Monic := hmonic_of hg₂_ne hG₂
      have hdeg_pos_of {G : Polynomial 𝒪[L]} {g : Polynomial L} (hg : g ≠ 0) (hnu : ¬ IsUnit g)
          (hG : G.map (algebraMap 𝒪[L] L) * C g.leadingCoeff = g) : 0 < G.natDegree := by
        have hg_pos : 0 < g.natDegree := by
          by_contra h0; have hC := eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
          have hc0 : g.coeff 0 ≠ 0 := fun h0' ↦ hg (by rw [hC, h0', map_zero])
          exact hnu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hd : g.natDegree = G.natDegree := by
          rw [← hG, natDegree_mul (left_ne_zero_of_mul (hG ▸ hg))
            (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)), natDegree_C, add_zero,
            natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[L] L)]
        omega
      have hG₁_pos : 0 < G₁.natDegree := hdeg_pos_of hg₁_ne hg₁_nu hG₁
      have hG₂_pos : 0 < G₂.natDegree := hdeg_pos_of hg₂_ne hg₂_nu hG₂
      have hdeg_sum : G₁.natDegree + G₂.natDegree = n := by
        rw [← natDegree_mul hG₁_monic.ne_zero hG₂_monic.ne_zero, ← hprod, hdeg]
      have hstep : ∀ (P Q : Polynomial 𝒪[L]), f = P * Q → P.Monic → P.natDegree < n →
          P.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] →
          ∃ a : 𝒪[L], f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
        intro P Q hPQ hP_monic hP_lt hP_mem
        have hP'_unit : IsUnit (P.derivative.eval a₀) := by
          refine isUnit_of_mul_isUnit_left (y := Q.eval a₀)
            (IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
              IsLocalRing.notMem_maximalIdeal.mpr hu ?_)
          rw [hPQ, derivative_mul, eval_add, eval_mul, eval_mul]
          exact (IsLocalRing.maximalIdeal 𝒪[L]).add_mem hmem (Ideal.mul_mem_right _ _ hP_mem)
        obtain ⟨a, ha_root, ha_sub⟩ := ih P.natDegree hP_lt P rfl hP_monic a₀ hP_mem hP'_unit
        exact ⟨a, by rw [IsRoot.def, hPQ, eval_mul, IsRoot.def.mp ha_root, zero_mul], ha_sub⟩
      have hmul_mem : G₁.eval a₀ * G₂.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
        rw [← eval_mul, ← hprod]; exact ha₀
      rcases (IsLocalRing.maximalIdeal.isMaximal 𝒪[L]).isPrime.mem_or_mem hmul_mem with h1 | h2
      · exact hstep G₁ G₂ hprod hG₁_monic (by omega) h1
      · exact hstep G₂ G₁ (mul_comm G₁ G₂ ▸ hprod) hG₂_monic (by omega) h2

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_separable_of_residue_separable {L : Type u} [Field L] [ValuativeRel L]
    {g : Polynomial 𝒪[L]} (hg : g.Monic)
    (hsep : (g.map (IsLocalRing.residue 𝒪[L])).Separable) :
    (g.map (algebraMap 𝒪[L] L)).Separable := by
  classical
  let gL : Polynomial L := g.map (algebraMap 𝒪[L] L)
  by_contra hns
  let d : Polynomial L := EuclideanDomain.gcd gL gL.derivative
  have hd_nu : ¬ IsUnit d := fun hu ↦ hns <| by
    obtain ⟨u, hu⟩ := hu
    refine ⟨u⁻¹.val * EuclideanDomain.gcdA gL gL.derivative,
      u⁻¹.val * EuclideanDomain.gcdB gL gL.derivative, ?_⟩
    calc u⁻¹.val * EuclideanDomain.gcdA gL gL.derivative * gL +
          u⁻¹.val * EuclideanDomain.gcdB gL gL.derivative * gL.derivative
        = u⁻¹.val * (gL * EuclideanDomain.gcdA gL gL.derivative +
            gL.derivative * EuclideanDomain.gcdB gL gL.derivative) := by ring
      _ = 1 := by
        rw [← EuclideanDomain.gcd_eq_gcd_ab gL gL.derivative]
        change ↑u⁻¹ * d = 1; rw [← hu, Units.inv_mul]
  have hd_dvd_g : d ∣ gL := EuclideanDomain.gcd_dvd_left gL gL.derivative
  have hd_dvd_g' : d ∣ gL.derivative := EuclideanDomain.gcd_dvd_right gL gL.derivative
  have hd_ne : d ≠ 0 := fun h0 ↦ (hg.map _).ne_zero (zero_dvd_iff.mp (h0 ▸ hd_dvd_g))
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd L hg hd_dvd_g
  have hD_monic : D.Monic := by
    have h1 : (D.map (algebraMap 𝒪[L] L)).leadingCoeff * d.leadingCoeff = d.leadingCoeff := by
      conv_lhs => rw [← leadingCoeff_C d.leadingCoeff, ← leadingCoeff_mul, hD]
    have h2 := mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hd_ne) (h1.trans (one_mul _).symm)
    rw [leadingCoeff_map_of_injective (IsFractionRing.injective 𝒪[L] L)] at h2
    exact (IsFractionRing.injective 𝒪[L] L) (h2.trans (map_one _).symm)
  have hD_pos : 0 < D.natDegree := by
    have hd_pos : 0 < d.natDegree := by
      by_contra h0; have hC := eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)
      have hc0 : d.coeff 0 ≠ 0 := fun h0' ↦ hd_ne (by rw [hC, h0', map_zero])
      exact hd_nu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hd : d.natDegree = D.natDegree := by
      rw [← hD, natDegree_mul (left_ne_zero_of_mul (hD ▸ hd_ne))
        (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hd_ne)), natDegree_C, add_zero,
        natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[L] L)]
    omega
  have hd_dvd_D : d ∣ D.map (algebraMap 𝒪[L] L) := ⟨C d.leadingCoeff⁻¹, by
    have h1 : D.map (algebraMap 𝒪[L] L) =
        D.map (algebraMap 𝒪[L] L) * C d.leadingCoeff * C d.leadingCoeff⁻¹ := by
      rw [mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hd_ne), C_1, mul_one]
    exact h1.trans (congrArg (· * C d.leadingCoeff⁻¹) hD)⟩
  have hD_dvd : ∀ p : Polynomial 𝒪[L], d ∣ p.map (algebraMap 𝒪[L] L) → D ∣ p := by
    intro p
    induction h : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ m ih =>
      intro hdvd
      by_cases hp0 : p = 0
      · exact hp0 ▸ dvd_zero D
      · have hD_dvd_pL : D.map (algebraMap 𝒪[L] L) ∣ p.map (algebraMap 𝒪[L] L) :=
          dvd_trans ⟨C d.leadingCoeff, hD.symm⟩ hdvd
        have hpL0 : p.map (algebraMap 𝒪[L] L) ≠ 0 := fun h0 ↦
          hp0 (Polynomial.map_injective _ (IsFractionRing.injective 𝒪[L] L)
            (h0.trans (Polynomial.map_zero (algebraMap 𝒪[L] L)).symm))
        have hle : D.natDegree ≤ p.natDegree := by
          have := Polynomial.natDegree_le_of_dvd hD_dvd_pL hpL0
          rwa [natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[L] L),
            natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[L] L)] at this
        let k := p.natDegree - D.natDegree
        let p' : Polynomial 𝒪[L] := p - C p.leadingCoeff * (D * X ^ k)
        have hD_term : D ∣ C p.leadingCoeff * (D * X ^ k) := ⟨C p.leadingCoeff * X ^ k, by ring⟩
        by_cases hp'0 : p' = 0
        · rw [show p = C p.leadingCoeff * (D * X ^ k) from sub_eq_zero.mp hp'0]; exact hD_term
        · have hp'_lt : p'.natDegree < m := by
            by_contra hge; have hge' : p.natDegree ≤ p'.natDegree := by omega
            have hDX : (D * X ^ k).coeff p'.natDegree = D.coeff (p'.natDegree - k) := by
              conv_lhs => rw [show p'.natDegree = (p'.natDegree - k) + k by omega]
              rw [coeff_mul_X_pow]
            have hcoeff : p'.coeff p'.natDegree = 0 := by
              rw [show p' = p - C p.leadingCoeff * (D * X ^ k) from rfl,
                coeff_sub, coeff_C_mul, hDX]
              rcases eq_or_lt_of_le hge' with heq | hlt
              · have hsub : p'.natDegree - k = D.natDegree := by omega
                rw [hsub, ← Polynomial.leadingCoeff, hD_monic.leadingCoeff, mul_one, ← heq,
                  ← Polynomial.leadingCoeff, sub_self]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (by omega : D.natDegree < p'.natDegree - k),
                  mul_zero, sub_zero]
            exact Polynomial.leadingCoeff_ne_zero.mpr hp'0 hcoeff
          have hdvd' : d ∣ p'.map (algebraMap 𝒪[L] L) := by
            rw [show p' = p - C p.leadingCoeff * (D * X ^ k) from rfl, Polynomial.map_sub,
              Polynomial.map_mul, Polynomial.map_mul]
            exact dvd_sub hdvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd_dvd_D _) _)
          rw [show p = p' + C p.leadingCoeff * (D * X ^ k) by dsimp only [p']; ring]
          exact dvd_add (ih p'.natDegree hp'_lt p' rfl hdvd') hD_term
  let res := IsLocalRing.residue 𝒪[L]
  have hD_res_g : D.map res ∣ g.map res := by
    obtain ⟨q, hq⟩ := hD_dvd g hd_dvd_g; exact ⟨q.map res, by rw [hq, Polynomial.map_mul]⟩
  have hD_res_g' : D.map res ∣ (g.map res).derivative := by
    obtain ⟨q, hq⟩ := hD_dvd g.derivative (by rw [← Polynomial.derivative_map]; exact hd_dvd_g')
    exact ⟨q.map res, by rw [Polynomial.derivative_map, hq, Polynomial.map_mul]⟩
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨q, hq⟩ : D.map res ∣ 1 := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hD_res_g u) (dvd_mul_of_dvd_right hD_res_g' v)
  have h0 : (D.map res * q).natDegree = 0 := by rw [← hq, natDegree_one]
  rw [natDegree_mul (hD_monic.map res).ne_zero
    (right_ne_zero_of_mul (by rw [← hq]; exact one_ne_zero)), hD_monic.natDegree_map res] at h0
  omega

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_taylor_quad {R : Type*} [CommRing R] (f : Polynomial R) (a h : R) :
    ∃ r : R, f.eval (a + h) = f.eval a + f.derivative.eval a * h + h ^ 2 * r := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨rp, hrp⟩ := hp; obtain ⟨rq, hrq⟩ := hq
    exact ⟨rp + rq, by simp only [eval_add, derivative_add, hrp, hrq]; ring⟩
  | monomial n c =>
    have hpow : ∀ k : ℕ, ∃ r : R, (a + h) ^ k = a ^ k + (k : R) * a ^ (k - 1) * h + h ^ 2 * r := by
      intro k; induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨r, hr⟩ := ih; rcases k with _ | k
        · exact ⟨0, by simp⟩
        · refine ⟨a * r + (k + 1 : R) * a ^ k + h * r, ?_⟩
          simp only [Nat.add_sub_cancel] at hr ⊢; rw [pow_succ', hr]; push_cast; ring
    obtain ⟨r, hr⟩ := hpow n
    exact ⟨c * r, by simp only [eval_monomial, derivative_monomial, hr]; ring⟩

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_newton_step {L : Type u} [Field L] [ValuativeRel L]
    (g : Polynomial 𝒪[L]) (c : 𝒪[L]) (hlt : valuation L (g.eval c).1 < 1)
    (hu : IsUnit (g.derivative.eval c)) :
    ∃ c' : 𝒪[L], valuation L (g.eval c').1 ≤ valuation L (g.eval c).1 ^ 2 ∧
      c' - c ∈ IsLocalRing.maximalIdeal 𝒪[L] ∧ IsUnit (g.derivative.eval c') := by
  obtain ⟨u, hu_eq⟩ := hu
  let h : 𝒪[L] := -(g.eval c) * u⁻¹.val; let c' : 𝒪[L] := c + h
  obtain ⟨r, hr⟩ := p41_taylor_quad g c h
  have hlin : g.eval c + g.derivative.eval c * h = 0 := by
    rw [← hu_eq]; dsimp only [h]
    rw [show g.eval c + (u : 𝒪[L]) * (-(g.eval c) * u⁻¹.val) =
      g.eval c - g.eval c * ((u : 𝒪[L]) * u⁻¹.val) by ring, u.mul_inv, mul_one, sub_self]
  have hev : g.eval c' = h ^ 2 * r := by change g.eval (c + h) = _; rw [hr, hlin, zero_add]
  have hu1 : valuation L (u⁻¹.val : L) = 1 :=
    (Valuation.integer.integers (valuation L)).one_of_isUnit u⁻¹.isUnit
  have hh_val : valuation L (h : L) = valuation L (g.eval c).1 := by
    change valuation L (-(g.eval c).1 * (u⁻¹.val : L)) = _
    rw [map_mul, Valuation.map_neg, hu1, mul_one]
  have hval_le : valuation L (g.eval c').1 ≤ valuation L (g.eval c).1 ^ 2 := by
    rw [hev]; change valuation L ((h : L) ^ 2 * (r : L)) ≤ _
    rw [map_mul, map_pow, hh_val]; exact (mul_le_mul_right r.2 _).trans_eq (mul_one _)
  have hh_mem : h ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [show h = g.eval c * (-u⁻¹.val) by dsimp only [h]; ring]
    exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff_valuation_lt_one (g.eval c)).mpr hlt)
  have hu' : IsUnit (g.derivative.eval c') := by
    obtain ⟨r', hr'⟩ := p41_taylor_quad g.derivative c h
    have hd_sub : g.derivative.eval c' - g.derivative.eval c ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
      change g.derivative.eval (c + h) - g.derivative.eval c ∈ _
      rw [hr', show g.derivative.eval c + g.derivative.derivative.eval c * h + h ^ 2 * r' -
          g.derivative.eval c = h * (g.derivative.derivative.eval c + h * r') by ring]
      exact Ideal.mul_mem_right _ _ hh_mem
    refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
      IsLocalRing.notMem_maximalIdeal.mpr (hu_eq ▸ u.isUnit) ?_
    rw [show g.derivative.eval c =
      g.derivative.eval c' - (g.derivative.eval c' - g.derivative.eval c) by ring]
    exact (IsLocalRing.maximalIdeal 𝒪[L]).sub_mem hmem hd_sub
  exact ⟨c', hval_le, by rw [show c' - c = h from add_sub_cancel_left c h]; exact hh_mem, hu'⟩

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_newton_seq {L : Type u} [Field L] [ValuativeRel L]
    (g : Polynomial 𝒪[L]) (c₀ : 𝒪[L]) (hlt : valuation L (g.eval c₀).1 < 1)
    (hu : IsUnit (g.derivative.eval c₀)) :
    ∃ c : ℕ → 𝒪[L], ∀ n,
      valuation L (g.eval (c n)).1 ≤ valuation L (g.eval c₀).1 ^ (2 ^ n) := by
  let P : ℕ → Type u := fun n ↦
    { c : 𝒪[L] // valuation L (g.eval c).1 ≤ valuation L (g.eval c₀).1 ^ (2 ^ n) ∧
      IsUnit (g.derivative.eval c) }
  have hstep : ∀ n, P n → P (n + 1) := fun n ⟨c, hle, huc⟩ ↦ by
    have hlt_c : valuation L (g.eval c).1 < 1 := by
      have hpow_le : valuation L (g.eval c₀).1 ^ (2 ^ n) ≤ valuation L (g.eval c₀).1 := by
        simpa using pow_le_pow_of_le_one zero_le hlt.le (Nat.one_le_two_pow (n := n))
      exact hle.trans_lt (hpow_le.trans_lt hlt)
    have hex := p41_newton_step g c hlt_c huc
    refine ⟨Classical.choose hex, ?_, (Classical.choose_spec hex).2.2⟩
    calc valuation L (g.eval (Classical.choose hex)).1
        ≤ valuation L (g.eval c).1 ^ 2 := (Classical.choose_spec hex).1
      _ ≤ (valuation L (g.eval c₀).1 ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ zero_le hle 2
      _ = valuation L (g.eval c₀).1 ^ (2 ^ (n + 1)) := by rw [← pow_mul, ← pow_succ]
  let seq : ∀ n, P n := Nat.rec ⟨c₀, by simp, hu⟩ hstep
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1⟩

/-- Helper for Kuhlmann Proposition 14.41. -/
lemma p41_relAlgClosure_finite_convex_nonHenselian {K : Type u} [Field K] [ValuativeRel K]
    (hnh : ¬ IsHenselian K) :
    ∃ (K₁ : Subfield K), (∀ x : K, IsAlgebraic K₁ x → x ∈ K₁) ∧
      (letI := ValuativeRel.comap K₁.subtype;
        { H : Subgroup (ValueGroupWithZero K₁)ˣ | IsConvexSubgroup H }.Finite ∧
          ¬ IsHenselian K₁) := by
  have hex : ∃ (f : Polynomial 𝒪[K]) (a₀ : 𝒪[K]), f.Monic ∧
      f.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] ∧ IsUnit (f.derivative.eval a₀) ∧
      ∀ a : 𝒪[K], f.IsRoot a → a - a₀ ∉ IsLocalRing.maximalIdeal 𝒪[K] := by
    by_contra h; push Not at h
    exact hnh ⟨{ is_henselian := fun f hf a₀ ha₀ hu ↦ h f a₀ hf ha₀ hu }⟩
  obtain ⟨f, a₀, hf_monic, ha₀_mem, hu, hno_root⟩ := hex
  classical
  let S : Finset K :=
    insert (a₀ : K) ((Finset.range (f.natDegree + 1)).image fun i ↦ (f.coeff i : K))
  let K₀ : Subfield K := Subfield.closure (S : Set K)
  let K₁ : Subfield K :=
    { carrier := { x : K | IsAlgebraic K₀ x }
      zero_mem' := isAlgebraic_zero
      one_mem' := ⟨X - C 1, Polynomial.X_sub_C_ne_zero 1, by simp⟩
      add_mem' := fun a b ↦ let ⟨p, m, h⟩ := a.isIntegral.add b.isIntegral; ⟨p, m.ne_zero, h⟩
      neg_mem' := fun a ↦ let ⟨p, m, h⟩ := a.isIntegral.neg; ⟨p, m.ne_zero, h⟩
      mul_mem' := fun a b ↦ let ⟨p, m, h⟩ := a.isIntegral.mul b.isIntegral; ⟨p, m.ne_zero, h⟩
      inv_mem' := fun {x} hx ↦ by
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact isAlgebraic_zero
        · obtain ⟨p, hp0, hpx⟩ := hx
          refine ⟨∑ i ∈ Finset.range (p.natDegree + 1),
            C (p.coeff i) * X ^ (p.natDegree - i), fun h0 ↦ hp0 ?_, ?_⟩
          · ext i
            by_cases hi : i ≤ p.natDegree
            · have := congrArg (fun q : Polynomial K₀ ↦ q.coeff (p.natDegree - i)) h0
              rw [← Polynomial.lcoeff_apply, map_sum] at this
              simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, coeff_zero] at this
              rw [Finset.sum_eq_single i] at this
              · simpa using this
              · intro j hj hji
                have hjle : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                simp [show p.natDegree - i ≠ p.natDegree - j by omega]
              · intro hi'; exact (hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim
            · rw [Polynomial.coeff_zero]
              exact congrArg Subtype.val
                (Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega))
          · simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
            have h1 : x ^ p.natDegree * ∑ i ∈ Finset.range (p.natDegree + 1),
                algebraMap K₀ K (p.coeff i) * (x⁻¹) ^ (p.natDegree - i) = aeval x p := by
              rw [Finset.mul_sum, aeval_def, Polynomial.eval₂_eq_sum_range]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hile : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hpow : x ^ p.natDegree * (x ^ (p.natDegree - i))⁻¹ = x ^ i := by
                rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hx0), ← pow_add]
                exact congrArg (x ^ ·) (by omega)
              rw [inv_pow, mul_left_comm, hpow]
            exact mul_left_cancel₀ (pow_ne_zero p.natDegree hx0)
              (h1.trans (by rw [hpx, mul_zero])) }
  have hK₀K₁ : K₀ ≤ K₁ := fun x hx ↦
    ⟨X - C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, by
      simp only [map_sub, aeval_X, aeval_C]; exact sub_self x⟩
  let : Algebra K₀ K₁ := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨x.1, hK₀K₁ x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : Algebra.IsAlgebraic K₀ K₁ := ⟨fun y ↦ by
    obtain ⟨p, hp0, hpy⟩ := y.2
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hcomp : K₁.subtype.comp (algebraMap K₀ K₁) = algebraMap K₀ K := by ext; rfl
    change K₁.subtype (aeval y p) = 0; rw [aeval_def, Polynomial.hom_eval₂, hcomp]; exact hpy⟩
  have hrel : ∀ x : K, IsAlgebraic K₁ x → x ∈ K₁ := fun x hx ↦ by
    let M : Subalgebra K₁ K := Algebra.adjoin K₁ ({x} : Set K)
    have hMint : ∀ z ∈ M, IsIntegral K₁ z := fun z hz ↦
      Algebra.adjoin_induction (fun _ h ↦ h.symm ▸ hx.isIntegral)
        (fun c ↦ ⟨X - C c, Polynomial.monic_X_sub_C c, by simp⟩)
        (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ _ _ ha hb ↦ ha.mul hb) hz
    have : Algebra.IsAlgebraic K₁ M := ⟨fun z ↦ by
      obtain ⟨p, hm, hp⟩ := hMint z.1 z.2
      refine ⟨p, hm.ne_zero, Subtype.ext ?_⟩
      have hcomp : M.val.toRingHom.comp (algebraMap K₁ M) = algebraMap K₁ K := by ext; rfl
      change M.val.toRingHom (aeval z p) = 0; rw [aeval_def, Polynomial.hom_eval₂, hcomp]; exact hp⟩
    let : Algebra K₀ M := RingHom.toAlgebra ((algebraMap K₁ M).comp (algebraMap K₀ K₁))
    have : IsScalarTower K₀ K₁ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic K₀ M := Algebra.IsAlgebraic.trans K₀ K₁ M
    let xm : M := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₀) xm
    have hcomp : M.val.toRingHom.comp (algebraMap K₀ M) = algebraMap K₀ K := by ext; rfl
    have h0 := congrArg M.val.toRingHom hpx
    rw [aeval_def, Polynomial.hom_eval₂, hcomp, map_zero] at h0; exact ⟨p, hp0, h0⟩
  refine ⟨K₁, hrel, ?_⟩
  let := ValuativeRel.comap K₁.subtype
  refine ⟨?_, ?_⟩
  · let S₁ : Finset K₁ := S.attach.image fun s ↦ ⟨s.1, hK₀K₁ (Subfield.subset_closure s.2)⟩
    let L₁ : Subfield K₁ := Subfield.closure (S₁ : Set K₁)
    let E : Subfield K := L₁.map K₁.subtype
    have hK₀E : K₀ ≤ E := Subfield.closure_le.mpr fun s hs ↦
      Subfield.mem_map.mpr ⟨⟨s, hK₀K₁ (Subfield.subset_closure hs)⟩,
        Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
    let φ : K₀ →+* L₁ :=
      { toFun := fun y ↦ ⟨⟨y.1, hK₀K₁ y.2⟩, by
          obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp (hK₀E y.2)
          rwa [show (⟨y.1, hK₀K₁ y.2⟩ : K₁) = z from Subtype.ext hzy.symm]⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      Subtype.ext (congrArg (fun z : L₁ ↦ (z.1 : K)) hab)
    refine isFinite_convexSubgroups_of_algebraic_over_finset S₁ fun x ↦ ?_
    obtain ⟨p, hp0, hpx⟩ := x.2
    refine ⟨p.map φ, fun h0 ↦ hp0 (Polynomial.map_injective φ hφ_inj
      (h0.trans (Polynomial.map_zero φ).symm)), Subtype.ext ?_⟩
    have hcomp : K₁.subtype.comp ((algebraMap L₁ K₁).comp φ) = algebraMap K₀ K := by ext; rfl
    change K₁.subtype (aeval x (p.map φ)) = 0
    rw [aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp]; exact hpx
  · have hvle_iff (x y : K₁) : x ≤ᵥ y ↔ (x : K) ≤ᵥ (y : K) := ValuativeRel.comap_vle_iff K₁.subtype
    have hmem_O_iff (x : K₁) : x ∈ 𝒪[K₁] ↔ (x : K) ∈ 𝒪[K] := by
      rw [mem_integer_iff_valuation_le_one, mem_integer_iff_valuation_le_one,
        ← map_one (valuation K₁), ← (valuation K₁).vle_iff_le,
        ← map_one (valuation K), ← (valuation K).vle_iff_le]
      exact hvle_iff x 1
    have hmem_M_iff (x : 𝒪[K₁]) (y : 𝒪[K]) (hxy : (x.1 : K) = y.1) :
        x ∈ IsLocalRing.maximalIdeal 𝒪[K₁] ↔ y ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one,
        ← not_le, ← not_le, ← map_one (valuation K₁), ← (valuation K₁).vle_iff_le,
        ← map_one (valuation K), ← (valuation K).vle_iff_le]
      exact not_congr ((hvle_iff 1 x.1).trans (by rw [hxy]; rfl))
    let ιO : 𝒪[K₁] →+* 𝒪[K] :=
      { toFun := fun x ↦ ⟨(x.1 : K), (hmem_O_iff x.1).mp x.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hιO_inj : Function.Injective ιO := fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : 𝒪[K] ↦ (z : K)) h))
    have ha₀_K₁ : (a₀ : K) ∈ K₁ := hK₀K₁ (Subfield.subset_closure (Finset.mem_insert_self _ _))
    let a₁ : 𝒪[K₁] := ⟨⟨(a₀ : K), ha₀_K₁⟩, (hmem_O_iff _).mpr a₀.2⟩
    have hcoeff_K₁ (i : ℕ) : (f.coeff i : K) ∈ K₁ := by
      by_cases hi : i ≤ f.natDegree
      · exact hK₀K₁ (Subfield.subset_closure (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact K₁.zero_mem
    let f₁ : Polynomial 𝒪[K₁] := ∑ i ∈ Finset.range (f.natDegree + 1),
      monomial i ⟨⟨(f.coeff i : K), hcoeff_K₁ i⟩, (hmem_O_iff _).mpr (f.coeff i).2⟩
    have hf₁_map : f₁.map ιO = f := by
      ext i; rw [Polynomial.coeff_map]
      dsimp only [f₁]; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hi : i < f.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · simp; rfl
        · intro j _ hji; simp [hji]
        · intro hi'; exact (hi' (Finset.mem_range.mpr hi)).elim
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [show j ≠ i by have := Finset.mem_range.mp hj; omega], map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hf₁_monic : f₁.Monic := hιO_inj <| by
      rw [← leadingCoeff_map_of_injective hιO_inj, hf₁_map, hf_monic.leadingCoeff, map_one]
    have hev_a₁ : ιO (f₁.eval a₁) = f.eval a₀ := by rw [← eval_map_apply, hf₁_map]; rfl
    have ha₁_mem : f₁.eval a₁ ∈ IsLocalRing.maximalIdeal 𝒪[K₁] :=
      (hmem_M_iff (f₁.eval a₁) (f.eval a₀) (congrArg Subtype.val hev_a₁)).mpr ha₀_mem
    have hev'_a₁ : ιO (f₁.derivative.eval a₁) = f.derivative.eval a₀ := by
      rw [← eval_map_apply, ← derivative_map, hf₁_map]; rfl
    have hu₁ : IsUnit (f₁.derivative.eval a₁) := IsLocalRing.notMem_maximalIdeal.mp fun h ↦
      IsLocalRing.notMem_maximalIdeal.mpr hu ((hmem_M_iff _ _ (congrArg Subtype.val hev'_a₁)).mp h)
    intro hH₁
    obtain ⟨a, ha_root, ha_sub⟩ := hH₁.henselianLocalRing.is_henselian f₁ hf₁_monic a₁ ha₁_mem hu₁
    exact hno_root (ιO a)
      (by rw [IsRoot.def, ← hf₁_map, eval_map_apply, IsRoot.def.mp ha_root, map_zero])
      ((hmem_M_iff (a - a₁) (ιO a - a₀) rfl).mp ha_sub)

end ValuativeRel
