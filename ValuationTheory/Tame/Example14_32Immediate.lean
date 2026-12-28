/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Composite

/-!
# Example 14.32: immediacy, defect, and base-value-group cut (Kuhlmann, §14.9)

For the dependent Artin–Schreier extension `X^p - X - (η/x)^p` over `K = K₀(x)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377), proves:

* `isImmediate_example14_32_theta` : `K(ϑ)/K` is immediate for the composed valuation
  `v = v_x ∘ v_t`.
* `defect_example14_32_theta` : `defect K(ϑ) w = p`.
* `example14_32ThetaCut_iff_cutLower_on_base` : in `vK` itself, the shifted cut `(-vx + vK₀)⁺`
  coincides with `vK₀⁻`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section GeneralHelpers

private theorem example14_32_exists_approx_of_pow_mem {F E : Type*} [Field F] [Field E]
    [Algebra F E] [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hdiv : ∀ c : F, c ≠ 0 → ∃ d : F, valuation F d ^ p = valuation F c)
    (hres : ∀ u : 𝓀[F], ∃ v : 𝓀[F], v ^ p = u)
    (hpow : ∀ r : E, ∃ c : F, r ^ p = algebraMap F E c) :
    ∀ r : E, r ≠ 0 → ∃ d : F, valuation E (r - algebraMap F E d) < valuation E r := by
  intro r hr
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨c, hc⟩ := hpow r
  have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero p hr (by rw [hc, h0, map_zero])
  obtain ⟨d₁, hd₁⟩ := hdiv c hc0
  have hd₁0 : d₁ ≠ 0 := fun h0 ↦
    (Valuation.ne_zero_iff (valuation F)).mpr hc0
      (by rw [← hd₁, h0, map_zero, zero_pow hp.out.ne_zero])
  have hvr : valuation E r = valuation E (algebraMap F E d₁) := by
    apply (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp
    rw [← map_pow, hc, ← mapValueGroupWithZero_valuation (A := F) (B := E), ← hd₁,
      map_pow, mapValueGroupWithZero_valuation]
  let u : F := c / d₁ ^ p
  have hu1 : valuation F u = 1 := by
    rw [map_div₀, map_pow, hd₁, div_self ((Valuation.ne_zero_iff _).mpr hc0)]
  have huO : u ∈ 𝒪[F] := mem_integer_iff_valuation_le_one.mpr hu1.le
  obtain ⟨v, hv⟩ := hres (IsLocalRing.residue 𝒪[F] ⟨u, huO⟩)
  obtain ⟨d₂, hd₂⟩ := IsLocalRing.residue_surjective v
  have hres_sub : IsLocalRing.residue 𝒪[F] (⟨u, huO⟩ - d₂ ^ p) = 0 := by
    rw [map_sub, map_pow, hd₂, hv, sub_self]
  have hsub_lt : valuation F (u - d₂.1 ^ p) < 1 := by
    have hlt := (mem_maximalIdeal_iff_valuation_lt_one (⟨u, huO⟩ - d₂ ^ p)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hres_sub)
    simpa using hlt
  have hd₁E0 : algebraMap F E d₁ ≠ 0 := (_root_.map_ne_zero _).mpr hd₁0
  have hpow_sub : (r / algebraMap F E d₁ - algebraMap F E d₂.1) ^ p =
      algebraMap F E (u - d₂.1 ^ p) := by
    rw [sub_pow_char, div_pow, hc, ← map_pow, ← map_div₀, ← map_pow, ← map_sub]
  have hquot_pow_lt : valuation E (r / algebraMap F E d₁ - algebraMap F E d₂.1) ^ p < 1 := by
    rw [← map_pow, hpow_sub, ← mapValueGroupWithZero_valuation (A := F) (B := E),
      ← map_one (mapValueGroupWithZero F E)]
    exact mapValueGroupWithZero_strictMono hsub_lt
  have hquot_lt : valuation E (r / algebraMap F E d₁ - algebraMap F E d₂.1) < 1 := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hquot_pow_lt
  refine ⟨d₁ * d₂.1, ?_⟩
  have hdiff : r - algebraMap F E (d₁ * d₂.1) =
      algebraMap F E d₁ * (r / algebraMap F E d₁ - algebraMap F E d₂.1) := by
    rw [map_mul, mul_sub, mul_div_cancel₀ _ hd₁E0]
  rw [hdiff, map_mul, hvr]
  have hpos : 0 < valuation E (algebraMap F E d₁) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hd₁E0)
  simpa using mul_lt_mul_of_pos_left hquot_lt hpos

private theorem example14_32_residueValuativeRel_composeValuativeRel {F : Type u} [Field F]
    (v : ValuativeRel F) (vbar : letI := v; ValuativeRel 𝓀[F]) :
    example14_32_residueValuativeRel (composeValuativeRel v vbar) v
      (isCoarsening_composeValuativeRel v vbar) = vbar := by
  let := v
  let := vbar
  let A := example14_32_residueValuationSubring (composeValuativeRel v vbar) v
    (isCoarsening_composeValuativeRel v vbar)
  have hmem (r : 𝓀[F]) : r ∈ A ↔ r ∈ 𝒪[𝓀[F]] := by
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ((composeValuativeRel_vle_one_iff v vbar x.1).mp hx).2
    · intro hr
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨x, rfl, (composeValuativeRel_vle_one_iff v vbar x.1).mpr ⟨x.2, hr⟩⟩
  ext a b
  by_cases hb : b = 0
  · subst hb
    rw [@vle_zero_iff 𝓀[F] _ (ValuativeRel.ofValuation A.valuation), @vle_zero_iff 𝓀[F] _ vbar]
  · rw [← @div_vle_one_iff 𝓀[F] _ (ValuativeRel.ofValuation A.valuation) a b hb,
      ← @div_vle_one_iff 𝓀[F] _ vbar a b hb]
    change A.valuation (a / b) ≤ A.valuation 1 ↔ vbar.vle (a / b) 1
    rw [map_one, ValuationSubring.valuation_le_one_iff, hmem]
    rw [mem_integer_iff_valuation_le_one, ← map_one (valuation 𝓀[F]),
      ← (valuation 𝓀[F]).vle_iff_le]

private theorem example14_32_comap_divisible_and_res_pow {F K : Type*} [Field F] [Field K]
    [vK : ValuativeRel K] {p : ℕ} [hp : Fact p.Prime] (e : F ≃+* K)
    (hdiv : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ)
    [IsAlgClosed 𝓀[K]] :
    letI := ValuativeRel.comap e.toRingHom
    (∀ c : F, c ≠ 0 → ∃ d : F, valuation F d ^ p = valuation F c) ∧
      (∀ u : 𝓀[F], ∃ v : 𝓀[F], v ^ p = u) := by
  let := ValuativeRel.comap e.toRingHom
  refine ⟨fun c hc ↦ ?_, fun u ↦ ?_⟩
  · have hec : e c ≠ 0 := by simpa using hc
    obtain ⟨δ, hδ⟩ := hdiv (Units.mk0 (valuation K (e c)) ((Valuation.ne_zero_iff _).mpr hec))
    obtain ⟨y, hy⟩ := valuation_surjective (K := K) (δ : ValueGroupWithZero K)
    refine ⟨e.symm y, ?_⟩
    have hval : valuation K (e (e.symm y ^ p)) = valuation K (e c) := by
      rw [map_pow, e.apply_symm_apply, map_pow, hy, ← Units.val_pow_eq_pow_val, hδ, Units.val_mk0]
    have hle1 : (ValuativeRel.comap e.toRingHom).vle (e.symm y ^ p) c :=
      (@comap_vle_iff F K _ _ vK e.toRingHom _ _).mpr ((valuation K).vle_iff_le.mpr hval.le)
    have hle2 : (ValuativeRel.comap e.toRingHom).vle c (e.symm y ^ p) :=
      (@comap_vle_iff F K _ _ vK e.toRingHom _ _).mpr ((valuation K).vle_iff_le.mpr hval.ge)
    rw [← map_pow]
    exact le_antisymm ((valuation F).vle_iff_le.mp hle1) ((valuation F).vle_iff_le.mp hle2)
  · have hmem (x : F) : x ∈ 𝒪[F] ↔ e x ∈ 𝒪[K] := by
      rw [mem_integer_iff_valuation_le_one, mem_integer_iff_valuation_le_one,
        ← map_one (valuation F), ← map_one (valuation K),
        ← (valuation F).vle_iff_le, ← (valuation K).vle_iff_le]
      change (ValuativeRel.comap e.toRingHom).vle x 1 ↔ vK.vle (e x) 1
      rw [@comap_vle_iff F K _ _ vK e.toRingHom x 1, map_one]
      exact Iff.rfl
    let eO : 𝒪[F] ≃+* 𝒪[K] :=
      { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by simp)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
    have : IsLocalHom eO.toRingHom := ⟨fun a ⟨w, (hw : (w : 𝒪[K]) = eO a)⟩ ↦
      ⟨⟨a, eO.symm w.inv,
        eO.injective (by rw [map_mul, map_one, eO.apply_symm_apply, ← hw, w.val_inv]),
        eO.injective (by rw [map_mul, map_one, eO.apply_symm_apply, ← hw, w.inv_val])⟩, rfl⟩⟩
    have : IsLocalHom eO.symm.toRingHom := ⟨fun a ⟨w, (hw : (w : 𝒪[F]) = eO.symm a)⟩ ↦
      ⟨⟨a, eO w.inv,
        eO.symm.injective (by rw [map_mul, map_one, eO.symm_apply_apply, ← hw, w.val_inv]),
        eO.symm.injective (by rw [map_mul, map_one, eO.symm_apply_apply, ← hw, w.inv_val])⟩, rfl⟩⟩
    let φ : 𝓀[F] →+* 𝓀[K] := IsLocalRing.ResidueField.map eO.toRingHom
    let ψ : 𝓀[K] →+* 𝓀[F] := IsLocalRing.ResidueField.map eO.symm.toRingHom
    have hψφ (r : 𝓀[F]) : ψ (φ r) = r := by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.ResidueField.map eO.symm.toRingHom
          (IsLocalRing.ResidueField.map eO.toRingHom (IsLocalRing.residue 𝒪[F] x)) = _
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue 𝒪[F]) (eO.symm_apply_apply x)
    obtain ⟨vK_root, hvK⟩ := IsAlgClosed.exists_root (X ^ p - C (φ u)) (by
      rw [degree_eq_natDegree (monic_X_pow_sub_C (φ u) hp.out.ne_zero).ne_zero,
        natDegree_X_pow_sub_C]
      exact_mod_cast hp.out.ne_zero)
    have hvKp : vK_root ^ p = φ u := sub_eq_zero.mp (by simpa [IsRoot.def] using hvK)
    refine ⟨ψ vK_root, ?_⟩
    rw [← map_pow, hvKp, hψφ]

private theorem example14_32_compose_valuation_lt {F : Type u} [Field F]
    (v : ValuativeRel F) (vbar : letI := v; ValuativeRel 𝓀[F])
    {u u' : F} (hu1 : letI := v; valuation F u = 1) (hu' : letI := v; u' ∈ 𝒪[F])
    (hlt : letI := v; letI := vbar;
      valuation 𝓀[F] (IsLocalRing.residue 𝒪[F] ⟨u', hu'⟩) <
        valuation 𝓀[F] (IsLocalRing.residue 𝒪[F]
          ⟨u, mem_integer_iff_valuation_le_one.mpr hu1.le⟩)) :
    letI := composeValuativeRel v vbar
    valuation F u' < valuation F u := by
  have hnot : ¬ (composeValuativeRel v vbar).vle u u' := by
    intro hvle
    let := v
    have huO : u ∈ 𝒪[F] := mem_integer_iff_valuation_le_one.mpr hu1.le
    have hu0 : u ≠ 0 := (Valuation.ne_zero_iff _).mp (hu1 ▸ one_ne_zero)
    have hu'le : valuation F u' ≤ valuation F u :=
      (mem_integer_iff_valuation_le_one.mp hu').trans_eq hu1.symm
    rcases (composeValuativeRel_vle_iff v vbar u u').mp hvle with
      ⟨_, hn⟩ | ⟨h1, _, rfl | hbar⟩
    · exact hn ((valuation F).vle_iff_le.mpr hu'le)
    · exact hu0 (vle_zero_iff.mp h1)
    · have hu'1 : valuation F u' = 1 :=
        le_antisymm (mem_integer_iff_valuation_le_one.mp hu')
          (hu1 ▸ (valuation F).vle_iff_le.mp h1)
      have hu'0 : u' ≠ 0 := (Valuation.ne_zero_iff _).mp (hu'1 ▸ one_ne_zero)
      have hdiv : u / u' ∈ 𝒪[F] :=
        mem_integer_iff_valuation_le_one.mpr (by rw [map_div₀, hu1, hu'1, div_one])
      have hmul : (⟨u', hu'⟩ : 𝒪[F]) * ⟨u / u', hdiv⟩ = ⟨u, huO⟩ :=
        Subtype.ext (mul_div_cancel₀ u hu'0)
      let := vbar
      have hbar_le : valuation 𝓀[F] (IsLocalRing.residue 𝒪[F] ⟨u / u', hdiv⟩) ≤ 1 := by
        simpa [map_one] using (valuation 𝓀[F]).vle_iff_le.mp (hbar hdiv)
      have hval_le : valuation 𝓀[F] (IsLocalRing.residue 𝒪[F] ⟨u, huO⟩) ≤
          valuation 𝓀[F] (IsLocalRing.residue 𝒪[F] ⟨u', hu'⟩) := by
        rw [← hmul, map_mul, map_mul]
        simpa using mul_le_mul_of_nonneg_left hbar_le zero_le
      exact not_lt_of_ge hval_le hlt
  let := composeValuativeRel v vbar
  exact lt_of_not_ge fun hle ↦ hnot ((valuation F).vle_iff_le.mpr hle)

private theorem example14_32_isImmediate_composeValuativeRel {A B : Type u} [Field A] [Field B]
    [Algebra A B] (wA : ValuativeRel A) (wB : ValuativeRel B)
    (hw : letI := wA; letI := wB; ValuativeExtension A B)
    (vAbar : letI := wA; ValuativeRel 𝓀[A]) (vBbar : letI := wB; ValuativeRel 𝓀[B])
    (vB : ValuativeRel B) (hvB : vB = composeValuativeRel wB vBbar)
    (hv : letI := composeValuativeRel wA vAbar; letI := vB; ValuativeExtension A B)
    (hram : letI := wA; letI := wB; haveI := hw; ramificationIdx A B = 1)
    (happrox : letI := wA; letI := wB; haveI := hw; letI := vBbar;
      ∀ r : 𝓀[B], r ≠ 0 →
        ∃ d : 𝓀[A], valuation 𝓀[B] (r - algebraMap 𝓀[A] 𝓀[B] d) < valuation 𝓀[B] r) :
    letI := composeValuativeRel wA vAbar; letI := vB; haveI := hv
    ValuativeExtension.IsImmediate A B := by
  subst hvB
  let := composeValuativeRel wA vAbar; let := composeValuativeRel wB vBbar
  have : ValuativeExtension A B := hv
  refine isImmediate_iff_forall_exists_valuation_sub_lt.mpr fun z hz ↦ ?_
  have hex : ∃ a b : A, a ≠ 0 ∧
      @valuation B _ (composeValuativeRel wB vBbar) (z / algebraMap A B a - algebraMap A B b) <
      @valuation B _ (composeValuativeRel wB vBbar) (z / algebraMap A B a) := by
    let := wA; let := wB; have : ValuativeExtension A B := hw
    obtain ⟨γ, hγ⟩ := (ramificationIdx_eq_one_iff.mp hram) (valuation B z)
    obtain ⟨a, ha⟩ := valuation_surjective (K := A) γ
    have ha_val : valuation B (algebraMap A B a) = valuation B z := by
      rw [← mapValueGroupWithZero_valuation (A := A) (B := B), ha, hγ]
    have ha0 : a ≠ 0 := fun h0 ↦
      hz ((Valuation.zero_iff _).mp (by rw [← ha_val, h0, map_zero, map_zero]))
    let u : B := z / algebraMap A B a
    have hu1 : valuation B u = 1 := by
      rw [map_div₀, ha_val, div_self ((Valuation.ne_zero_iff _).mpr hz)]
    have huO : u ∈ 𝒪[B] := mem_integer_iff_valuation_le_one.mpr hu1.le
    let r : 𝓀[B] := IsLocalRing.residue 𝒪[B] ⟨u, huO⟩
    have hr0 : r ≠ 0 := fun h0 ↦ lt_irrefl (1 : ValueGroupWithZero B)
      (hu1 ▸ (mem_maximalIdeal_iff_valuation_lt_one ⟨u, huO⟩).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h0))
    obtain ⟨d, hd⟩ := happrox r hr0
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective d
    have hubO : u - algebraMap A B b.1 ∈ 𝒪[B] := 𝒪[B].sub_mem huO (algebraMap 𝒪[A] 𝒪[B] b).2
    have hres_eq : IsLocalRing.residue 𝒪[B] ⟨u - algebraMap A B b.1, hubO⟩ =
        r - algebraMap 𝓀[A] 𝓀[B] d := by
      have hsub : (⟨u - algebraMap A B b.1, hubO⟩ : 𝒪[B]) =
          ⟨u, huO⟩ - algebraMap 𝒪[A] 𝒪[B] b := Subtype.ext rfl
      rw [hsub, map_sub, ← hb,
        ← IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[A]) (S := 𝒪[B]) b]
    exact ⟨a, b.1, ha0, example14_32_compose_valuation_lt wB vBbar hu1 hubO (hres_eq.symm ▸ hd)⟩
  obtain ⟨a, b, ha0, hlt⟩ := hex
  refine ⟨a * b, ?_⟩
  have haB0 : algebraMap A B a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hmul := mul_lt_mul_of_pos_left hlt
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff (valuation B)).mpr haB0))
  rwa [← map_mul, ← map_mul, mul_sub, ← map_mul, mul_div_cancel₀ _ haB0] at hmul

private theorem example14_32_ratFunc_X_mul_ge_one {F : Type u} [Field F] {f : RatFunc F}
    (hgt : letI := ratFuncValuativeRel F; 1 < valuation (RatFunc F) f) :
    letI := ratFuncValuativeRel F
    1 ≤ valuation (RatFunc F) (RatFunc.X * f) := by
  let := ratFuncValuativeRel F
  have := ratFuncValuation_compatible F
  let v : Valuation (RatFunc F) ℤᵐ⁰ := Valued.v
  have hvf_gt : (1 : ℤᵐ⁰) < v f := by
    rw [← map_one v, ← not_le, ← v.vle_iff_le,
      (valuation (RatFunc F)).vle_iff_le, map_one, not_le]
    exact hgt
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v f = WithZero.exp m := by
    cases h : v f with
    | zero => exact (not_lt_of_ge zero_le (h ▸ hvf_gt)).elim
    | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
  have hm1 : 1 ≤ m := by
    have h0m : (0 : ℤ) < m := WithZero.exp_lt_exp.mp (by rwa [WithZero.exp_zero, ← hm])
    omega
  have hvXf : (1 : ℤᵐ⁰) ≤ v (RatFunc.X * f) := by
    rw [map_mul, valued_ratFunc_X F, hm, ← WithZero.exp_add, ← WithZero.exp_zero]
    rcases eq_or_lt_of_le (by omega : (0 : ℤ) ≤ -1 + m) with h0 | hpos
    · rw [← h0]
    · exact (WithZero.exp_lt_exp.mpr hpos).le
  rw [← map_one (valuation (RatFunc F)), ← (valuation (RatFunc F)).vle_iff_le, v.vle_iff_le,
    map_one]
  exact hvXf

end GeneralHelpers

section Example14_32Immediate

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

noncomputable local instance (E : IntermediateField K₁ Kbar) : Algebra K₁ E :=
  E.algebra' (R' := K₁)

private theorem example14_32_vbar_divisible_and_res_pow [IsAlgClosed k] :
    letI := ratFuncValuativeRel K₀
    letI := @ValuativeRel.comap 𝓀[K₁] K₀ _ _
      (example14_32BaseValuativeRel k) (residueEquivRatFunc K₀).symm.toRingHom
    (∀ c : 𝓀[K₁], c ≠ 0 → ∃ d : 𝓀[K₁], valuation 𝓀[K₁] d ^ p = valuation 𝓀[K₁] c) ∧
      (∀ u : 𝓀[𝓀[K₁]], ∃ v : 𝓀[𝓀[K₁]], v ^ p = u) := by
  let := ratFuncValuativeRel K₀
  let := example14_32BaseValuativeRel k
  have := isAlgClosed_residueField_example14_32Base k
  exact example14_32_comap_divisible_and_res_pow (p := p) (residueEquivRatFunc K₀).symm
    (valueGroup_example14_32Base_divisible k p p hp.out.ne_zero)

/-- For the composed valuation `v = v_x ∘ v_t`, the Artin–Schreier extension `K₁⟮ϑ⟯ / K₁` is
immediate (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem isImmediate_example14_32_theta [IsAlgClosed k] {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (w : letI := example14_32ValuativeRel k; extensions K₁ K₁⟮ϑ⟯) :
    letI := example14_32ValuativeRel k
    letI := w.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := w.2
    ValuativeExtension.IsImmediate K₁ K₁⟮ϑ⟯ := by
  let wxL := example14_32_coarsen_extension w
  have hc : IsCoarsening w.1 wxL.1 := example14_32_isCoarsening_coarsen_extension w
  let wbar := example14_32_residueValuativeRel w.1 wxL.1 hc
  have hw_eq : w.1 = composeValuativeRel wxL.1 wbar :=
    example14_32_eq_composeValuativeRel w.1 wxL.1 hc
  let := ratFuncValuativeRel K₀; let := wxL.1; have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  let vKbar := @ValuativeRel.comap 𝓀[K₁] K₀ _ _
    (example14_32BaseValuativeRel k) (residueEquivRatFunc K₀).symm.toRingHom
  have hvKbar_eq : example14_32_residueValuativeRel (example14_32ValuativeRel k)
      (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k) = vKbar :=
    example14_32_residueValuativeRel_composeValuativeRel (ratFuncValuativeRel K₀) vKbar
  have hve_res : @ValuativeExtension 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] _ _ vKbar wbar _ := by
    rw [← hvKbar_eq]
    exact example14_32_residueValuativeRel_valuativeExtension
      (example14_32ValuativeRel k) (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k)
      w.1 wxL.1 hc w.2 wxL.2
  have := charP_example14_32Base k p; have := charP_ratFunc K₀ p
  have : CharP 𝓀[K₁] p := charP_residueField_of_charP
  have hdiv_res := example14_32_vbar_divisible_and_res_pow (k := k) (p := p)
  have happrox : ∀ r : 𝓀[K₁⟮ϑ⟯], r ≠ 0 → ∃ d : 𝓀[K₁],
      @valuation 𝓀[K₁⟮ϑ⟯] _ wbar (r - algebraMap 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] d) <
        @valuation 𝓀[K₁⟮ϑ⟯] _ wbar r := by
    let := vKbar; let := wbar; have : ValuativeExtension 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] := hve_res
    exact example14_32_exists_approx_of_pow_mem hdiv_res.1 hdiv_res.2
      (example14_32_xadic_residue_pow_mem hη hϑ wxL)
  exact example14_32_isImmediate_composeValuativeRel (ratFuncValuativeRel K₀) wxL.1 wxL.2
    vKbar wbar w.1 hw_eq w.2 (example14_32_xadic_ramificationIdx_eq_one hη hϑ wxL) happrox

/-- For the composed valuation `v = v_x ∘ v_t`, the Artin–Schreier extension `K₁⟮ϑ⟯ / K₁` has
defect `p` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem defect_example14_32_theta [IsAlgClosed k] {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (w : letI := example14_32ValuativeRel k; extensions K₁ K₁⟮ϑ⟯) :
    letI := example14_32ValuativeRel k
    defect K₁⟮ϑ⟯ w = (p : ℚ) := by
  let := example14_32ValuativeRel k
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  have : Subsingleton (extensions K₁ K₁⟮ϑ⟯) :=
    subsingleton_extensions_example14_32_theta hη hϑ
  have hef : extensionRamificationIdx w = 1 ∧ extensionInertiaDeg w = 1 := by
    let := w.1
    have : ValuativeExtension K₁ K₁⟮ϑ⟯ := w.2
    exact isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
      (isImmediate_example14_32_theta hη hϑ w)
  rw [defect_eq_finrank_div_of_subsingleton K₁⟮ϑ⟯ w, finrank_example14_32_theta hη hϑ,
    hef.1, hef.2]
  simp

omit hp [CharP k p] in
/-- Closing remark of Example 14.32 (`vK` half): on `vK₁`, the shifted cut `(-vx + vK₀)⁺`
coincides with the lower cut `vK₀⁻` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32ThetaCut_iff_cutLower_on_base
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) (f : K₁) :
    letI := w.1
    valuation Kbar (algebraMap K₁ Kbar f) ∈ example14_32ThetaCut (k := k) w ↔
      valuation Kbar (algebraMap K₁ Kbar f) ∈
        convexSubgroupCutLower (example14_32BaseSubgroup (k := k) w) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  have hX0 : (RatFunc.X : K₁) ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (by rw [← valued_ratFunc_X K₀, h0, map_zero])
  by_cases hf : @valuation K₁ _ (ratFuncValuativeRel K₀) f ≤ 1
  · refine iff_of_true (fun β hβ ↦ ?_) ?_
    · obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w β).mp hβ
      rw [← ha, ← map_mul, ← map_mul,
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
      refine mapValueGroupWithZero_strictMono
        (valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) ?_)
      let := ratFuncValuativeRel K₀
      have hXpos : 0 < valuation K₁ RatFunc.X :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hX0)
      have hvXinv : 1 < valuation K₁ RatFunc.X⁻¹ := by
        rw [map_inv₀]
        simpa [mul_inv_cancel₀ hXpos.ne'] using
          mul_lt_mul_of_pos_right
            (example14_32_valuation_ratFunc_X_lt_one (F := K₀)) (inv_pos.mpr hXpos)
      have ha1 : valuation K₁ (algebraMap K₀ K₁ a) = 1 := by
        rw [valuation_ratFunc_eq_one_iff K₀, RatFunc.algebraMap_eq_C]
        exact valued_ratFunc_C K₀ ha0
      rw [map_mul, ha1, mul_one]
      exact hf.trans_lt hvXinv
    · rw [mem_convexSubgroupCutLower_iff]
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨1, Subgroup.one_mem _, by simp⟩
      · have hvle : (ratFuncValuativeRel K₀).vle f 1 := by
          let := ratFuncValuativeRel K₀
          exact (valuation K₁).vle_iff_le.mpr (by rwa [map_one])
        obtain ⟨u, hu_ker, hfu⟩ :=
          (w_vle_one_iff_exists_kernel (isCoarsening_example14_32 k) hf0).mp hvle
        obtain ⟨u₀, hu₀⟩ :=
          (Set.ext_iff.mp (coarseningKernel_example14_32_eq_range k) u).mp hu_ker
        refine ⟨Units.map
            ((mapValueGroupWithZero K₁ Kbar).comp (mapValueGroupWithZero K₀ K₁)).toMonoidHom u₀,
          ⟨u₀, rfl⟩, ?_⟩
        rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
        change mapValueGroupWithZero K₁ Kbar (valuation K₁ f) ≤
          mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ u₀.1)
        rw [show mapValueGroupWithZero K₀ K₁ u₀.1 = u.1 from congrArg Units.val hu₀]
        exact (mapValueGroupWithZero_strictMono (A := K₁) (B := Kbar)).monotone hfu
  · have hgt : 1 < @valuation K₁ _ (ratFuncValuativeRel K₀) f := not_le.mp hf
    refine iff_of_false ?_ ?_
    · intro hmem
      rcases eq_or_lt_of_le (example14_32_ratFunc_X_mul_ge_one hgt) with hXf1 | hXf_gt
      · have hXf0 : RatFunc.X * f ≠ 0 := by
          intro h0
          let := ratFuncValuativeRel K₀
          rw [h0, map_zero] at hXf1
          exact one_ne_zero hXf1
        let u : (ValueGroupWithZero K₁)ˣ :=
          Units.mk0 (valuation K₁ (RatFunc.X * f)) ((Valuation.ne_zero_iff _).mpr hXf0)
        have hu_ker : u ∈ coarseningKernel (example14_32ValuativeRel k)
            (ratFuncValuativeRel K₀) (isCoarsening_example14_32 k) := by
          refine ⟨RatFunc.X * f, rfl, ?_, ?_⟩ <;>
          · let := ratFuncValuativeRel K₀
            exact (valuation K₁).vle_iff_le.mpr (by rw [← hXf1, map_one])
        obtain ⟨u₀, hu₀⟩ :=
          (Set.ext_iff.mp (coarseningKernel_example14_32_eq_range k) u).mp hu_ker
        let β : (ValueGroupWithZero Kbar)ˣ :=
          Units.map
            ((mapValueGroupWithZero K₁ Kbar).comp (mapValueGroupWithZero K₀ K₁)).toMonoidHom u₀
        have hβ_val : (β : ValueGroupWithZero Kbar) =
            valuation Kbar (algebraMap K₁ Kbar (RatFunc.X * f)) := by
          change mapValueGroupWithZero K₁ Kbar (mapValueGroupWithZero K₀ K₁ u₀.1) = _
          rw [show mapValueGroupWithZero K₀ K₁ u₀.1 = u.1 from congrArg Units.val hu₀]
          simp only [u, Units.val_mk0, mapValueGroupWithZero_valuation]
        have hlt := hmem β ⟨u₀, rfl⟩
        rw [hβ_val, ← map_mul, ← map_mul, inv_mul_cancel_left₀ hX0] at hlt
        exact lt_irrefl _ hlt
      · have h1_lt : 1 < valuation Kbar (algebraMap K₁ Kbar (RatFunc.X * f)) := by
          rw [← map_one (mapValueGroupWithZero K₁ Kbar),
            ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
          refine mapValueGroupWithZero_strictMono ?_
          rw [← map_one (valuation K₁)]
          refine valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) ?_
          let := ratFuncValuativeRel K₀
          simpa only [map_one] using hXf_gt
        have hvXinv_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
            ((_root_.map_ne_zero _).mpr (inv_ne_zero hX0)))
        have hgt_f := mul_lt_mul_of_pos_left h1_lt hvXinv_pos
        rw [← map_mul, ← map_mul, inv_mul_cancel_left₀ hX0] at hgt_f
        exact lt_asymm (hmem 1 (Subgroup.one_mem _)) (by simpa using hgt_f)
    · rw [mem_convexSubgroupCutLower_iff]
      rintro ⟨β, hβ, hle⟩
      obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w β).mp hβ
      have hlt : valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ a)) <
          valuation Kbar (algebraMap K₁ Kbar f) := by
        rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
          ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
        refine mapValueGroupWithZero_strictMono
          (valuation_lt_of_coarsening_lt (isCoarsening_example14_32 k) ?_)
        let := ratFuncValuativeRel K₀
        have ha1 : valuation K₁ (algebraMap K₀ K₁ a) = 1 := by
          rw [valuation_ratFunc_eq_one_iff K₀, RatFunc.algebraMap_eq_C]
          exact valued_ratFunc_C K₀ ha0
        rwa [ha1]
      rw [ha] at hlt
      exact not_lt_of_ge hle hlt

end Example14_32Immediate

end ValuativeRel
