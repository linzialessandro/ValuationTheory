/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module
public import ValuationTheory.Tame.ArtinSchreierNoDependent
public import ValuationTheory.Henselian.Henselization
/-!
# Persistence of independent Artin–Schreier defect extensions (Kuhlmann, §14.6)

Kuhlmann's *Valuation Theory*, §14.6: Lemma 14.23, Corollary 14.24, and Lemma 14.25.
-/
@[expose] public section
open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel
universe u
namespace ValuativeRel
private theorem exists_artinSchreier_root {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime]
    (a : F) : ∃ ϑ : AlgebraicClosure F, ϑ ^ p - ϑ = algebraMap F (AlgebraicClosure F) a := by
  let b : AlgebraicClosure F := algebraMap F (AlgebraicClosure F) a
  obtain ⟨ϑ, hϑ⟩ := IsAlgClosed.exists_root (artinSchreierPoly p b) (by
    rw [degree_eq_natDegree (artinSchreierPoly_monic (R := AlgebraicClosure F) (p := p) b).ne_zero,
      artinSchreierPoly_natDegree (R := AlgebraicClosure F) (p := p) b]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨ϑ, sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hϑ)⟩
private theorem valuation_artinSchreier_of_one_lt {F : Type*} [Field F] [ValuativeRel F]
    {p : ℕ} [hp : Fact p.Prime] {z : F} (hz : 1 < valuation F z) :
    valuation F (z ^ p - z) = valuation F z ^ p := by
  rw [Valuation.map_sub_eq_of_lt_left (valuation F)
    (by rw [map_pow]; exact lt_self_pow₀ hz hp.out.one_lt), map_pow]
private theorem mul_le_mul_g {G : Type*} [LinearOrderedCommGroupWithZero G] {a b c d : G}
    (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_of_nonneg_right h1 zero_le).trans (mul_le_mul_of_nonneg_left h2 zero_le)
private theorem inv_le_one_of_one_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {h : Gˣ} (h1 : 1 ≤ h) : h⁻¹ ≤ 1 := by_contra fun hgt ↦ lt_irrefl (1 : G) <| by
  have hlt : (1 : G) * 1 < h.1 * (h⁻¹).1 := (mul_le_mul_of_nonneg_right
    (show (1 : G) ≤ h.1 from h1) zero_le).trans_lt (mul_lt_mul_of_pos_left
      (show (1 : G) < (h⁻¹).1 from not_le.mp hgt) (zero_lt_iff.mpr h.ne_zero))
  rwa [one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hlt
private theorem one_le_inv_of_le_one {G : Type*} [LinearOrderedCommGroupWithZero G]
    {h : Gˣ} (h1 : h ≤ 1) : 1 ≤ h⁻¹ := by_contra fun hlt ↦ lt_irrefl (1 : G) <| by
  have hgt : h.1 * (h⁻¹).1 < (1 : G) * 1 := (mul_lt_mul_of_pos_left
    (show (h⁻¹).1 < (1 : G) from not_le.mp hlt) (zero_lt_iff.mpr h.ne_zero)).trans_le
    (mul_le_mul_of_nonneg_right (show h.1 ≤ (1 : G) from h1) zero_le)
  rwa [one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hgt
private theorem isImmediateIn_artinSchreier_of_no_least {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : K} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K)))
    (hgt1 : letI := absoluteValuativeRel K;
      ∀ c : K, 1 < valuation (AlgebraicClosure K) (ϑ - algebraMap K (AlgebraicClosure K) c))
    (hno : letI := absoluteValuativeRel K; ∀ c : K, ∃ c₁ : K,
      valuation (AlgebraicClosure K) (ϑ - algebraMap K (AlgebraicClosure K) c₁) <
        valuation (AlgebraicClosure K) (ϑ - algebraMap K (AlgebraicClosure K) c)) :
    IsImmediateIn K K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hv_pow (c : K) : valuation (AlgebraicClosure K) (ϑ - algebraMap K _ c) ^ p =
      mapValueGroupWithZero K (AlgebraicClosure K) (valuation K (a - (c ^ p - c))) := by
    rw [mapValueGroupWithZero_valuation, ← show (ϑ - algebraMap K _ c) ^ p -
      (ϑ - algebraMap K _ c) = algebraMap K (AlgebraicClosure K) (a - (c ^ p - c)) by
      rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ,
      valuation_artinSchreier_of_one_lt (hgt1 c)]
  refine (artinSchreier_case3 hϑ hmem fun ⟨_, hleast⟩ ↦ ?_).1
  obtain ⟨c, rfl⟩ := hleast.1; obtain ⟨c₁, hc₁⟩ := hno c
  exact not_lt_of_ge (hleast.2 ⟨c₁, rfl⟩)
    ((mapValueGroupWithZero_strictMono (A := K) (B := AlgebraicClosure K)).lt_iff_lt.mp <| by
      rw [← hv_pow c₁, ← hv_pow c]; exact pow_lt_pow_left₀ hc₁ zero_le hp.out.ne_zero)
section Lemma14_23
variable {K M : Type u} [Field K] [Field M] [Algebra K M] [ValuativeRel K] [ValuativeRel M]
  [ValuativeExtension K M] [IsHenselian K] [IsHenselian M] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "K̃" => AlgebraicClosure K
local notation "M̃" => AlgebraicClosure M
/-- **Kuhlmann, §14.6, Lemma 14.23**: an immediate Artin–Schreier extension of distance `Iic 1`
persists with an approx. equivalent generator into any immediate alg. maximal henselian `M`. -/
theorem exists_independentArtinSchreierDefect_in_algebraicallyMaximal
    (himmM : ValuativeExtension.IsImmediate K M) (hmaxM : IsAlgebraicallyMaximal M)
    {a : K} {ϑ : K̃} (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) (himm : IsImmediateIn K K⟮ϑ⟯)
    (hdist : letI := absoluteValuativeRel K; distance ϑ = LowerSet.Iic 1) (φ : K̃ →ₐ[K] M̃) :
    ∃ (ϑM : M) (b : K) (ϑ₀ : K̃),
      ϑM ^ p - ϑM = algebraMap K M (a - b) ∧ φ ϑ₀ = algebraMap M M̃ ϑM ∧
      ϑ₀ ^ p - ϑ₀ = algebraMap K K̃ (a - b) ∧ ϑ₀ ∉ (⊥ : IntermediateField K K̃) ∧
      IsImmediateIn K K⟮ϑ₀⟯ ∧ IsIndependentArtinSchreierDefect p ϑ₀ ∧
      (letI := absoluteValuativeRel K; ApproxEquiv ϑ₀ ϑ ∧ distance ϑ₀ = LowerSet.Iic 1) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := absoluteValuativeRel M; have := absoluteValuativeExtension M
  let aK := algebraMap K K̃; let aM := algebraMap M M̃; let aKM := algebraMap K M
  have hmK := mapValueGroupWithZero_strictMono (A := K) (B := K̃)
  have hmM := mapValueGroupWithZero_strictMono (A := M) (B := M̃)
  have hmKM := mapValueGroupWithZero_strictMono (A := K) (B := M)
  have : CharP M p := charP_of_injective_algebraMap aKM.injective p
  have : CharP K̃ p := charP_of_injective_algebraMap aK.injective p
  have : CharP M̃ p := charP_of_injective_algebraMap aM.injective p
  have hgt1 (c : K) : 1 < valuation K̃ (ϑ - aK c) :=
    let ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm c
    lt_of_le_of_lt ((show (1 : ValueGroupWithZero K̃) ∈ distance ϑ by
      rw [hdist]; exact le_rfl (a := (1 : ValueGroupWithZero K̃))) c₁) hc₁
  by_cases hcase : φ ϑ ∈ (⊥ : IntermediateField M M̃)
  · obtain ⟨ϑM, hϑM⟩ := mem_bot.mp hcase
    refine ⟨ϑM, 0, ϑ, ?_, hϑM.symm, by rwa [sub_zero], hmem, himm,
      (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mpr
        fun γ hγ ↦ by rw [hdist] at hγ ⊢; exact pow_le_one₀ zero_le (show γ ≤ 1 from hγ),
      ⟨⟨by rw [sub_self, map_zero, hdist]; exact zero_le (a := (1 : ValueGroupWithZero K̃)),
        fun c ↦ by rw [sub_self, map_zero]; exact zero_lt_one.trans (hgt1 c)⟩, hdist⟩⟩
    rw [sub_zero]; apply aM.injective
    rw [map_sub, map_pow, hϑM, ← map_pow, ← map_sub, hϑ, φ.commutes a,
      IsScalarTower.algebraMap_apply K M M̃]
  · have hφϑ : (φ ϑ) ^ p - φ ϑ = aM (aKM a) := by
      rw [← map_pow, ← map_sub, hϑ, φ.commutes a, IsScalarTower.algebraMap_apply K M M̃]
    obtain ⟨_, ⟨u, rfl⟩, hu_min⟩ : ∃ γ, IsLeast (artinSchreierValueSet p (aKM a)) γ :=
      by_contra fun hno ↦ hcase ((hmaxM M⟮φ ϑ⟯ (artinSchreier_case3 hφϑ hcase hno).1) ▸
        mem_adjoin_simple_self M (φ ϑ))
    set z : M̃ := φ ϑ - aM u; set au : M := aKM a - (u ^ p - u)
    have hz : z ^ p - z = aM au := by
      simp only [z, au, sub_pow_char, map_sub, map_pow]; linear_combination hφϑ
    have hv_u : valuation M̃ z ≤ 1 := by
      by_contra hgt; push Not at hgt; obtain ⟨γ, hγ⟩ := himmM.1 (valuation M au)
      obtain ⟨x, hx⟩ := valuation_surjective (K := K) γ
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (aK x) hp.out.pos
      have hδp : valuation K̃ y ^ p = mapValueGroupWithZero K K̃ γ := by
        rw [← map_pow, hy, ← mapValueGroupWithZero_valuation (A := K) (B := K̃), hx]
      have hnm : valuation K̃ y ∉ distance ϑ := by
        rw [hdist]; exact not_le.mpr <| by_contra fun hle ↦
          not_lt_of_ge (hδp ▸ pow_le_one₀ zero_le (not_lt.mp hle)) <| by
            rw [← map_one (mapValueGroupWithZero K K̃)]
            exact hmK (hmKM.lt_iff_lt.mp <| by
              rw [map_one, hγ]; exact hmM.lt_iff_lt.mp <| by
                rw [map_one, mapValueGroupWithZero_valuation, ← hz,
                  valuation_artinSchreier_of_one_lt hgt]
                exact one_lt_pow₀ hgt hp.out.ne_zero)
      rw [mem_distance_iff, not_forall] at hnm; obtain ⟨c, hc⟩ := hnm; rw [not_le] at hc
      refine not_lt_of_ge (hu_min ⟨aKM c, rfl⟩) ?_
      change valuation M (aKM a - (aKM c ^ p - aKM c)) < valuation M au
      rw [← hγ, ← map_pow, ← map_sub, ← map_sub,
        ← mapValueGroupWithZero_valuation (A := K) (B := M)]
      refine hmKM (hmK.lt_iff_lt.mp ?_)
      rw [mapValueGroupWithZero_valuation, ← show (ϑ - aK c) ^ p - (ϑ - aK c) =
          aK (a - (c ^ p - c)) by
            rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ,
        valuation_artinSchreier_of_one_lt (hgt1 c), ← hδp]
      exact pow_lt_pow_left₀ hc zero_le hp.out.ne_zero
    have hau_le : valuation M au ≤ 1 := hmM.le_iff_le.mp <| by
      rw [map_one, mapValueGroupWithZero_valuation, ← hz, sub_eq_add_neg]
      refine (Valuation.map_add_le_max' (valuation M̃) _ _).trans (max_le ?_ ?_)
      · change valuation M̃ (z ^ p) ≤ 1; rw [map_pow]; exact pow_le_one₀ zero_le hv_u
      · change valuation M̃ (-z) ≤ 1; rwa [Valuation.map_neg]
    let auO : 𝒪[M] := ⟨au, mem_integer_iff_valuation_le_one.mpr hau_le⟩
    obtain ⟨rb, hrb⟩ := himmM.2 (IsLocalRing.residue 𝒪[M] auO)
    obtain ⟨bO, rfl⟩ := IsLocalRing.residue_surjective rb; let b : K := bO.1
    have hlt_ab : valuation M (au - aKM b) < 1 :=
      (mem_maximalIdeal_iff_valuation_lt_one (auO - algebraMap 𝒪[K] 𝒪[M] bO)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by
          rw [map_sub, ← IsLocalRing.ResidueField.map_residue]; exact sub_eq_zero.mpr hrb.symm))
    obtain ⟨u₀, hu₀_eq⟩ := mem_artinSchreierRange_of_valuation_lt_one (p := p) hlt_ab
    set ϑM : M := u₀ + u; have hϑM_eq : ϑM ^ p - ϑM = aKM (a - b) := by
      simp only [ϑM, add_pow_char, map_sub]; simp only [au] at hu₀_eq; linear_combination hu₀_eq
    obtain ⟨ϑ₀', hϑ₀'⟩ := exists_artinSchreier_root (p := p) (a - b)
    obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := aM ϑM) (y := φ ϑ₀') (by
      rw [← map_pow, ← map_sub, hϑM_eq, ← map_pow, ← map_sub, hϑ₀', φ.commutes,
        IsScalarTower.algebraMap_apply K M M̃])
    set ϑ₀ : K̃ := ϑ₀' + ZMod.castHom (dvd_refl p) K̃ i
    have hϑ₀_eq : ϑ₀ ^ p - ϑ₀ = aK (a - b) := by
      simp only [ϑ₀, add_pow_char]; rw [← map_pow, ZMod.pow_card]; linear_combination hϑ₀'
    have hdiff_le : valuation K̃ (ϑ - ϑ₀) ≤ 1 := by_contra fun hgt ↦ by
      have hgt := not_le.mp hgt
      have hvb : valuation K̃ (aK b) ≤ 1 := by
        rw [← mapValueGroupWithZero_valuation (A := K) (B := K̃),
          ← map_one (mapValueGroupWithZero K K̃)]
        exact hmK.monotone (mem_integer_iff_valuation_le_one.mp bO.2)
      rw [← show (ϑ - ϑ₀) ^ p - (ϑ - ϑ₀) = aK b by
          rw [sub_pow_char]; rw [map_sub] at hϑ₀_eq; linear_combination hϑ - hϑ₀_eq,
        valuation_artinSchreier_of_one_lt hgt] at hvb
      exact not_lt_of_ge hvb (one_lt_pow₀ hgt hp.out.ne_zero)
    have happrox : ApproxEquiv ϑ₀ ϑ := approxEquiv_symm
      ⟨fun c ↦ hdiff_le.trans (hgt1 c).le, fun c ↦ hdiff_le.trans_lt (hgt1 c)⟩
    have hdist₀ : distance ϑ₀ = LowerSet.Iic 1 := (approxEquiv_distance_eq happrox).trans hdist
    have hϑ₀_mem : ϑ₀ ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦
      let ⟨c, hc⟩ := mem_bot.mp hbot
      not_lt_of_ge (zero_le (a := valuation K̃ (ϑ₀ - ϑ))) (by simpa [hc] using happrox.2 c)
    have hϑ₀_imm := isImmediateIn_artinSchreier_of_no_least hϑ₀_eq hϑ₀_mem
      (fun c ↦ by rw [approxEquiv_valuation_sub_eq happrox c]; exact hgt1 c) fun c ↦
        let ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm c
        ⟨c₁, by rwa [approxEquiv_valuation_sub_eq happrox c₁,
          approxEquiv_valuation_sub_eq happrox c]⟩
    exact ⟨ϑM, b, ϑ₀, hϑM_eq, by
        rw [hi, show ϑ₀ = ϑ₀' + ZMod.castHom (dvd_refl p) K̃ i from rfl, map_add,
          ← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast],
      hϑ₀_eq, hϑ₀_mem, hϑ₀_imm,
      (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ₀_eq hϑ₀_mem hϑ₀_imm).mpr
        fun γ hγ ↦ by rw [hdist₀] at hγ ⊢; exact pow_le_one₀ zero_le (show γ ≤ 1 from hγ),
      happrox, hdist₀⟩
/-- **Kuhlmann, §14.6, Corollary 14.24**: if `K` is separably closed in an immediate algebraically
maximal henselian `M`, then `K` has no independent Artin–Schreier defect of distance `Iic 1`. -/
theorem not_independentArtinSchreierDefect_distance_one_of_exists_sepAlgClosed
    (himmM : ValuativeExtension.IsImmediate K M) (hmaxM : IsAlgebraicallyMaximal M)
    (hsepM : ∀ x : M, IsSeparable K x → x ∈ Set.range (algebraMap K M))
    {a : K} {ϑ : K̃} (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) (himm : IsImmediateIn K K⟮ϑ⟯)
    (hdist : letI := absoluteValuativeRel K; distance ϑ = LowerSet.Iic 1) : False := by
  let φ : K̃ →ₐ[K] M̃ := IsAlgClosed.lift
  obtain ⟨ϑM, b, ϑ₀, hϑM, hφϑ₀, _, hϑ₀_mem, -, -, -⟩ :=
    exists_independentArtinSchreierDefect_in_algebraicallyMaximal himmM hmaxM hϑ hmem himm hdist φ
  obtain ⟨c, hc⟩ := hsepM ϑM ((artinSchreierPoly_separable (p := p) (a - b)).of_dvd
    (minpoly.dvd K ϑM (by simp [artinSchreierPoly, hϑM])))
  refine hϑ₀_mem (mem_bot.mpr ⟨c, φ.injective ?_⟩); change φ (algebraMap K K̃ c) = φ ϑ₀
  rw [φ.commutes c, IsScalarTower.algebraMap_apply K M M̃, hc, hφϑ₀]
end Lemma14_23
/-- `w` is a **coarsening** of `v` if `x ≤_v y → x ≤_w y` (Kuhlmann, §14.6). -/
def IsCoarsening {K : Type u} [Field K] (v w : ValuativeRel K) : Prop :=
  ∀ x y : K, v.vle x y → w.vle x y
/-- `H ≤ (ValueGroupWithZero K)ˣ` is **convex** if `1 ≤ x ≤ g ∈ H → x ∈ H` (Kuhlmann, §14.6). -/
def IsConvexSubgroup {K : Type u} [Field K] [ValuativeRel K]
    (H : Subgroup (ValueGroupWithZero K)ˣ) : Prop :=
  ∀ g ∈ H, ∀ x : (ValueGroupWithZero K)ˣ, 1 ≤ x → x ≤ g → x ∈ H
/-- Coarsening of `v` by `H ≤ (ValueGroupWithZero K)ˣ` (Kuhlmann, §14.6). -/
@[instance_reducible]
def coarseningByConvexSubgroup {K : Type u} [Field K] [v : ValuativeRel K]
    (H : Subgroup (ValueGroupWithZero K)ˣ) : ValuativeRel K where
  vle x y := x = 0 ∨ (y ≠ 0 ∧ ∃ h ∈ H, valuation K x ≤ valuation K y * (h : ValueGroupWithZero K))
  vle_total x y := by
    by_cases hx : x = 0; · exact Or.inl (Or.inl hx)
    by_cases hy : y = 0; · exact Or.inr (Or.inl hy)
    exact (le_total (valuation K x) (valuation K y)).elim
      (fun h ↦ Or.inl (Or.inr ⟨hy, 1, H.one_mem, by simpa using h⟩))
      (fun h ↦ Or.inr (Or.inr ⟨hx, 1, H.one_mem, by simpa using h⟩))
  vle_trans := by
    rintro z y x (rfl | ⟨hy0, h₁, hh₁, hle₁⟩) (rfl | ⟨hz0, h₂, hh₂, hle₂⟩)
    exacts [Or.inl rfl, Or.inl rfl, (hy0 rfl).elim, Or.inr ⟨hz0, h₂ * h₁, H.mul_mem hh₂ hh₁,
      hle₁.trans (by
        rw [Units.val_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hle₂ zero_le)⟩]
  vle_add := by
    rintro x y z (rfl | ⟨hz0, h₁, hh₁, hle₁⟩) (rfl | ⟨hz0', h₂, hh₂, hle₂⟩)
    exacts [Or.inl (add_zero 0), by simpa using Or.inr ⟨hz0', h₂, hh₂, hle₂⟩,
      by simpa using Or.inr ⟨hz0, h₁, hh₁, hle₁⟩, (le_total h₁ h₂).elim
        (fun h ↦ Or.inr ⟨hz0, h₂, hh₂, (Valuation.map_add_le_max' (valuation K) x y).trans (max_le
          (hle₁.trans (mul_le_mul_of_nonneg_left (show (h₁ : ValueGroupWithZero K) ≤ h₂ from h)
            zero_le)) hle₂)⟩)
        (fun h ↦ Or.inr ⟨hz0, h₁, hh₁, (Valuation.map_add_le_max' (valuation K) x y).trans (max_le
          hle₁ (hle₂.trans (mul_le_mul_of_nonneg_left (show (h₂ : ValueGroupWithZero K) ≤ h₁ from h)
            zero_le)))⟩)]
  mul_vle_mul_left := fun h z ↦ by
    rcases eq_or_ne z 0 with rfl | hz0; · exact Or.inl (mul_zero _)
    rcases h with rfl | ⟨hy0, h₁, hh₁, hle⟩; · exact Or.inl (zero_mul z)
    exact Or.inr ⟨mul_ne_zero hy0 hz0, h₁, hh₁, by
      rw [map_mul, map_mul, mul_right_comm]; exact mul_le_mul_of_nonneg_right hle zero_le⟩
  vle_mul_cancel := fun hz h ↦ by
    rcases h with hxz0 | ⟨hyz0, h₁, hh₁, hle⟩
    · exact Or.inl ((mul_eq_zero.mp hxz0).resolve_right fun h0 ↦ hz (Or.inl h0))
    · refine Or.inr ⟨left_ne_zero_of_mul hyz0, h₁, hh₁, by_contra fun hgt ↦ ?_⟩
      rw [map_mul, map_mul, mul_right_comm] at hle
      exact not_lt_of_ge hle (mul_lt_mul_of_pos_right (not_le.mp hgt)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 ↦ hz (Or.inl h0))))
  not_vle_one_zero := by rintro (h1 | ⟨h0, -⟩); exacts [one_ne_zero h1, h0 rfl]
  vle_mul_comm := fun {x y} ↦ by
    rw [mul_comm]; exact (eq_or_ne (y * x) 0).elim Or.inl fun h ↦ Or.inr ⟨h, 1, H.one_mem, by simp⟩
/-- `coarseningByConvexSubgroup H` is a coarsening of `v`. (Kuhlmann, Lemma 14.23) -/
theorem isCoarsening_coarseningByConvexSubgroup {K : Type u} [Field K] [v : ValuativeRel K]
    (H : Subgroup (ValueGroupWithZero K)ˣ) : IsCoarsening v (coarseningByConvexSubgroup H) := by
  intro x y hxy; by_cases hy : y = 0
  · subst hy; exact Or.inl ((Valuation.zero_iff (valuation K)).mp
      (le_antisymm (by simpa using (valuation K).vle_iff_le.mp hxy) zero_le))
  · exact Or.inr ⟨hy, 1, H.one_mem, by simpa using (valuation K).vle_iff_le.mp hxy⟩
section CoarseningHenselian
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
local notation "K̃" => AlgebraicClosure K
private noncomputable def convexHullSubgroup (H : Subgroup (ValueGroupWithZero K)ˣ) :
    letI := absoluteValuativeRel K; Subgroup (ValueGroupWithZero K̃)ˣ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let m := mapValueGroupWithZero K K̃
  exact {
    carrier := {g | ∃ h ∈ H, m (h⁻¹).1 ≤ g.1 ∧ g.1 ≤ m h.1}
    one_mem' := ⟨1, H.one_mem, by simp, by simp⟩
    mul_mem' := fun {g₁ g₂} ⟨h₁, hh₁, hlo₁, hhi₁⟩ ⟨h₂, hh₂, hlo₂, hhi₂⟩ ↦
      ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by
        rw [mul_inv_rev, Units.val_mul, map_mul, Units.val_mul, mul_comm g₁.1]
        exact mul_le_mul_g hlo₂ hlo₁, by
        rw [Units.val_mul, Units.val_mul, map_mul]; exact mul_le_mul_g hhi₁ hhi₂⟩
    inv_mem' := by
      rintro g ⟨h, hh, hlo, hhi⟩; refine ⟨h, hh, by_contra fun hlt ↦ ?_, by_contra fun hlt ↦ ?_⟩
      · have h2 := mul_le_mul_of_nonneg_right hhi (zero_le (a := m (h⁻¹).1))
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at h2
        have h3 := mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr g.ne_zero)
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3; exact not_lt_of_ge h2 h3
      · have h2 := mul_le_mul_of_nonneg_right hlo (zero_le (a := (g⁻¹).1))
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
        have hpos : 0 < m (h⁻¹).1 := by
          rw [← map_zero m]; exact mapValueGroupWithZero_strictMono (zero_lt_iff.mpr h⁻¹.ne_zero)
        have h3 := mul_lt_mul_of_pos_left (not_le.mp hlt) hpos
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one] at h3
        exact not_lt_of_ge h2 h3 }
private theorem coarseningByConvexSubgroup_valuativeExtension
    (H : Subgroup (ValueGroupWithZero K)ˣ) :
    @ValuativeExtension K K̃ _ _ (coarseningByConvexSubgroup H)
      (@coarseningByConvexSubgroup K̃ _ (absoluteValuativeRel K) (convexHullSubgroup H)) _ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let m := mapValueGroupWithZero K K̃
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := K̃)
  refine @ValuativeExtension.mk K K̃ _ _ (coarseningByConvexSubgroup H)
    (@coarseningByConvexSubgroup K̃ _ (absoluteValuativeRel K) (convexHullSubgroup H)) _
    fun x y ↦ ⟨?_, ?_⟩
  · rintro (hx | ⟨hy, g, ⟨h, hh, _, hhi⟩, hle⟩)
    · exact Or.inl ((map_eq_zero_iff (algebraMap K K̃) (algebraMap K K̃).injective).mp hx)
    · refine Or.inr ⟨fun h0 ↦ hy (by rw [h0, map_zero]), h, hh, hm.le_iff_le.mp ?_⟩
      rw [mapValueGroupWithZero_valuation, map_mul, mapValueGroupWithZero_valuation]
      exact hle.trans (mul_le_mul_of_nonneg_left hhi zero_le)
  · rintro (rfl | ⟨hy, h, hh, hle⟩); · exact Or.inl (map_zero _)
    refine Or.inr ⟨(map_ne_zero (algebraMap K K̃)).mpr hy, Units.map m.toMonoidHom h, ?_, ?_⟩
    · exact (le_total 1 h).elim (fun h1 ↦ ⟨h, hh, hm.monotone ((inv_le_one_of_one_le h1).trans h1),
        le_rfl⟩) fun h1 ↦ ⟨h⁻¹, H.inv_mem hh, by change m ((h⁻¹)⁻¹).1 ≤ m h.1; rw [inv_inv],
        hm.monotone (h1.trans (one_le_inv_of_le_one h1))⟩
    · rw [← mapValueGroupWithZero_valuation (A := K), ← mapValueGroupWithZero_valuation (A := K)]
      change m (valuation K x) ≤ m (valuation K y) * m h.1; rw [← map_mul]; exact hm.monotone hle
/-- Any coarsening `coarseningByConvexSubgroup H` of henselian `(K, v)` is henselian (§14.6). -/
theorem isHenselian_coarseningByConvexSubgroup (H : Subgroup (ValueGroupWithZero K)ˣ) :
    @IsHenselian K _ (coarseningByConvexSubgroup H) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have hσ (σ : K̃ ≃ₐ[K] K̃) (z : K̃) : valuation K̃ (σ z) = valuation K̃ z :=
    valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
      ((topEquiv.trans σ).trans topEquiv.symm) ⟨z, trivial⟩
  rw [@isHenselian_iff_subsingleton_extensions_algebraicClosure K _ (coarseningByConvexSubgroup H)]
  refine (@subsingleton_extensions_iff_forall_comap_eq K K̃ _ _ _ _ (coarseningByConvexSubgroup H)
    (@coarseningByConvexSubgroup K̃ _ (absoluteValuativeRel K) (convexHullSubgroup H))
    (coarseningByConvexSubgroup_valuativeExtension H)).mpr fun σ ↦ ?_
  ext x y; rw [@ValuativeRel.comap_vle_iff K̃ K̃ _ _
    (@coarseningByConvexSubgroup K̃ _ (absoluteValuativeRel K) (convexHullSubgroup H))]
  change (σ x = 0 ∨ (σ y ≠ 0 ∧ ∃ g ∈ convexHullSubgroup H,
      valuation K̃ (σ x) ≤ valuation K̃ (σ y) * g.1)) ↔
    (x = 0 ∨ (y ≠ 0 ∧ ∃ g ∈ convexHullSubgroup H, valuation K̃ x ≤ valuation K̃ y * g.1))
  simp only [ne_eq, map_eq_zero_iff σ σ.injective, hσ]
private theorem absoluteValuativeRel_coarseningByConvexSubgroup
    (H : Subgroup (ValueGroupWithZero K)ˣ) :
    @absoluteValuativeRel K _ (coarseningByConvexSubgroup H)
      (isHenselian_coarseningByConvexSubgroup H) =
      @coarseningByConvexSubgroup K̃ _ (absoluteValuativeRel K) (convexHullSubgroup H) :=
  congrArg Subtype.val (@defaultExtension_eq_of_isHenselian K _ (coarseningByConvexSubgroup H)
    (isHenselian_coarseningByConvexSubgroup H) ⟨_, coarseningByConvexSubgroup_valuativeExtension H⟩)
end CoarseningHenselian
section Lemma14_25
variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K
private theorem exists_pow_valuation_mem_range [ValuativeRel K] [IsHenselian K] {x : K̃}
    (hx0 : x ≠ 0) :
    letI := absoluteValuativeRel K; haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∃ n : ℕ, 0 < n ∧ ∃ g : (ValueGroupWithZero K)ˣ,
      mapValueGroupWithZero K K̃ g.1 = valuation K̃ x ^ n := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K; let aK := algebraMap K K̃
  set f := minpoly K x; let t (i : ℕ) : K̃ := aK (f.coeff i) * x ^ i
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr
    (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral))
    (fun i ↦ valuation K̃ (t i))
  obtain ⟨j₀, hj₀, hne, hveq⟩ :
      ∃ j₀ ∈ f.support, j₀ ≠ i₀ ∧ valuation K̃ (t j₀) = valuation K̃ (t i₀) := by
    by_contra hall; push Not at hall
    have hlt_s : ∀ s : Finset ℕ, (∀ j ∈ s, valuation K̃ (t j) < valuation K̃ (t i₀)) →
        valuation K̃ (∑ j ∈ s, t j) < valuation K̃ (t i₀) := fun s ↦ by
      induction s using Finset.induction with
      | empty => intro _; simpa using zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero
          ((map_ne_zero aK).mpr (Polynomial.mem_support_iff.mp hi₀)) (pow_ne_zero _ hx0)))
      | @insert a s ha ih =>
        intro hs; rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K̃) _ _) (max_lt
          (hs a (Finset.mem_insert_self a s)) (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)))
    have hlt_er := hlt_s (f.support.erase i₀) fun j hj ↦ let ⟨hne, hm⟩ := Finset.mem_erase.mp hj
      lt_of_le_of_ne (hmax ▸ Finset.le_sup' (fun i ↦ valuation K̃ (t i)) hm) (hall j hm hne)
    rw [eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase f.support t hi₀).trans (by
      have h0 := minpoly.aeval K x; rwa [aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        at h0)), Valuation.map_neg] at hlt_er; exact lt_irrefl _ hlt_er
  obtain ⟨i, hi, j, hj, hij, hij_eq⟩ : ∃ i ∈ f.support, ∃ j ∈ f.support, i < j ∧
      valuation K̃ (t i) = valuation K̃ (t j) := (lt_or_gt_of_ne hne).elim
    (fun h ↦ ⟨j₀, hj₀, i₀, hi₀, h, hveq⟩) (fun h ↦ ⟨i₀, hi₀, j₀, hj₀, h, hveq.symm⟩)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, Units.mk0 (valuation K (f.coeff i / f.coeff j))
    ((Valuation.ne_zero_iff _).mpr (div_ne_zero (Polynomial.mem_support_iff.mp hi)
      (Polynomial.mem_support_iff.mp hj))), ?_⟩
  rw [Units.val_mk0, mapValueGroupWithZero_valuation]; simp only [t, map_mul, map_pow] at hij_eq
  rw [show valuation K̃ x ^ j = valuation K̃ x ^ i * valuation K̃ x ^ (j - i) by
    rw [← pow_add, Nat.add_sub_cancel' hij.le]] at hij_eq
  rw [map_div₀, map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).mpr
    ((map_ne_zero aK).mpr (Polynomial.mem_support_iff.mp hj)))]
  exact mul_right_cancel₀ (pow_ne_zero i ((Valuation.ne_zero_iff _).mpr hx0))
    (by rw [hij_eq]; ac_rfl)
private theorem false_of_coarsening_properties [ValuativeRel K] [IsHenselian K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] {a : K} {ϑ : K̃} (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (h1 : ∀ c : K, ¬ (absoluteValuativeRel K).vle (ϑ - algebraMap K K̃ c) 1)
    (h2 : ∀ x : K̃, ¬ (absoluteValuativeRel K).vle x 1 →
      ∃ c : K, ¬ (absoluteValuativeRel K).vle x (ϑ - algebraMap K K̃ c))
    {M : Type u} [Field M] [Algebra K M] [ValuativeRel M] [ValuativeExtension K M]
    [IsHenselian M] (himmM : ValuativeExtension.IsImmediate K M) (hmaxM : IsAlgebraicallyMaximal M)
    (hsepM : ∀ x : M, IsSeparable K x → x ∈ Set.range (algebraMap K M)) : False := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have hgt1 (c : K) : 1 < valuation K̃ (ϑ - algebraMap K K̃ c) :=
    not_le.mp fun hle ↦ h1 c ((valuation K̃).vle_iff_le.mpr (by rwa [map_one]))
  have hlt_ex (x : K̃) (hx : 1 < valuation K̃ x) :
      ∃ c : K, valuation K̃ (ϑ - algebraMap K K̃ c) < valuation K̃ x :=
    let ⟨c, hc⟩ := h2 x fun hle ↦ not_lt_of_ge (by simpa using (valuation K̃).vle_iff_le.mp hle) hx
    ⟨c, not_le.mp fun hle ↦ hc ((valuation K̃).vle_iff_le.mpr hle)⟩
  exact not_independentArtinSchreierDefect_distance_one_of_exists_sepAlgClosed himmM hmaxM hsepM
    hϑ hmem (isImmediateIn_artinSchreier_of_no_least hϑ hmem hgt1 fun c ↦ hlt_ex _ (hgt1 c)) <| by
      ext γ; change γ ∈ distance ϑ ↔ γ ≤ 1; rw [mem_distance_iff]
      refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun h c ↦ h.trans (hgt1 c).le⟩
      obtain ⟨x, rfl⟩ := valuation_surjective (K := K̃) γ
      obtain ⟨c, hc⟩ := hlt_ex x (not_le.mp hgt); exact not_lt_of_ge (h c) hc
/-- **Kuhlmann, §14.6, Lemma 14.25**: if every henselian coarsening `w` of `(K, v)` admits an
immediate alg. maximal henselian `M` with `K` sep. closed in `M`, `K` has no indep. A–S defect. -/
theorem hasNoIndependentArtinSchreierDefect_of_forall_coarsening
    [v : ValuativeRel K] [IsHenselian K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hM : ∀ (w : ValuativeRel K), IsCoarsening v w → (letI := w; IsHenselian K) →
      ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (wM : ValuativeRel M),
        letI := w; letI := wM; ∃ (_ : ValuativeExtension K M) (_ : IsHenselian M),
          ValuativeExtension.IsImmediate K M ∧ IsAlgebraicallyMaximal M ∧
          ∀ x : M, IsSeparable K x → x ∈ Set.range (algebraMap K M)) :
    HasNoIndependentArtinSchreierDefect K p := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K; let aK := algebraMap K K̃
  let m := mapValueGroupWithZero K K̃; intro a ϑ hϑ hmem himm hind
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := K̃)
  have : CharP K̃ p := charP_of_injective_algebraMap aK.injective p
  have hidem := (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mp hind
  have h1_dist : (1 : ValueGroupWithZero K̃) ∈ distance ϑ := fun c ↦ by_contra fun hlt ↦
    not_lt_of_ge (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨c, rfl⟩) <| hm.lt_iff_lt.mp <| by
      rw [mapValueGroupWithZero_valuation, map_one, ← show (ϑ - aK c) ^ p - (ϑ - aK c) =
        aK (a - (c ^ p - c)) by rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ,
        sub_eq_add_neg]
      refine lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K̃) _ _) (max_lt ?_ ?_)
      · change valuation K̃ _ < 1; rw [map_pow]
        exact pow_lt_one₀ zero_le (not_le.mp hlt) hp.out.ne_zero
      · change valuation K̃ _ < 1; rw [Valuation.map_neg]; exact not_le.mp hlt
  have hmax {x y : ValueGroupWithZero K̃} (hx : x ∈ distance ϑ) (hy : y ∈ distance ϑ) :
      max x y ∈ distance ϑ := (le_total x y).elim (fun h ↦ by rwa [max_eq_right h])
        (fun h ↦ by rwa [max_eq_left h])
  let H : Subgroup (ValueGroupWithZero K)ˣ := {
    carrier := {g | m g.1 ∈ distance ϑ ∧ m (g⁻¹).1 ∈ distance ϑ}
    one_mem' := ⟨by simpa using h1_dist, by simpa using h1_dist⟩
    inv_mem' := fun h ↦ ⟨h.2, by simpa using h.1⟩
    mul_mem' := fun {g₁ g₂} ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ↦ by
      let μ := max 1 (max (max (m g₁.1) (m (g₁⁻¹).1)) (max (m g₂.1) (m (g₂⁻¹).1)))
      have hle {x y : ValueGroupWithZero K̃} (hx : x ≤ μ) (hy : y ≤ μ) : x * y ∈ distance ϑ :=
        (distance ϑ).lower ((mul_le_mul_g hx hy).trans (by
          rw [← sq]; exact pow_le_pow_right₀ (le_max_left _ _) hp.out.two_le))
          (hidem μ (hmax h1_dist (hmax (hmax h1a h1b) (hmax h2a h2b))))
      exact ⟨by
          rw [Units.val_mul, map_mul]
          exact hle ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), by
          rw [mul_inv_rev, Units.val_mul, map_mul]
          exact hle ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩ }
  have hw := isHenselian_coarseningByConvexSubgroup H
  have hw_abs := absoluteValuativeRel_coarseningByConvexSubgroup H
  have h1 : ∀ c : K,
      ¬ (@absoluteValuativeRel K _ (coarseningByConvexSubgroup H) hw).vle (ϑ - aK c) 1 := by
    rw [hw_abs]; intro c hle; rcases hle with h0 | ⟨_, g, ⟨h, hh, _, hhi⟩, hvle⟩
    · exact hmem (mem_bot.mpr ⟨c, (sub_eq_zero.mp h0).symm⟩)
    · rw [map_one, one_mul] at hvle
      obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm c
      exact not_lt_of_ge ((distance ϑ).lower (hvle.trans hhi) hh.1 c₁) hc₁
  have h2 : ∀ x : K̃, ¬ (@absoluteValuativeRel K _ (coarseningByConvexSubgroup H) hw).vle x 1 →
    ∃ c : K, ¬ (@absoluteValuativeRel K _ (coarseningByConvexSubgroup H) hw).vle x (ϑ - aK c) := by
    rw [hw_abs]; intro x hx_gt; have hx0 : x ≠ 0 := fun h0 ↦ hx_gt (Or.inl h0)
    have hmh_lt : ∀ h ∈ H, 1 ≤ h → m h.1 < valuation K̃ x := fun h hh h1 ↦
      not_le.mp fun hle ↦ hx_gt (Or.inr ⟨one_ne_zero, Units.map m.toMonoidHom h,
        ⟨h, hh, hm.monotone ((inv_le_one_of_one_le h1).trans h1), le_rfl⟩, by simpa using hle⟩)
    have hx1 : 1 < valuation K̃ x := by simpa using hmh_lt 1 H.one_mem le_rfl
    have hx_ndist : valuation K̃ x ∉ distance ϑ := fun hxd ↦ by
      have hpow_d : ∀ k, valuation K̃ x ^ (p ^ k) ∈ distance ϑ := fun k ↦ Nat.rec (by simpa)
        (fun _ ih ↦ by rw [pow_succ, pow_mul]; exact hidem _ ih) k
      obtain ⟨n, hn, g, hg⟩ := exists_pow_valuation_mem_range hx0
      have hg1 : 1 < g := Units.val_lt_val.mp (hm.lt_iff_lt.mp
        (by rw [Units.val_one, map_one, hg]; exact one_lt_pow₀ hx1 hn.ne'))
      exact not_lt_of_ge (hg.symm ▸ le_self_pow₀ hx1.le hn.ne') (hmh_lt g
        ⟨(distance ϑ).lower (hg.symm ▸ pow_le_pow_right₀ hx1.le (Nat.lt_pow_self hp.out.one_lt).le)
          (hpow_d n), (distance ϑ).lower
          ((hm.monotone (inv_le_one_of_one_le hg1.le)).trans_eq (map_one m)) h1_dist⟩ hg1.le)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
    have hy1 : 1 < valuation K̃ y := by_contra fun hle ↦
      not_lt_of_ge (pow_le_one₀ zero_le (not_lt.mp hle) : valuation K̃ y ^ p ≤ 1)
        (by rwa [← map_pow, hy])
    obtain ⟨c, hc⟩ : ∃ c : K, valuation K̃ (ϑ - aK c) < valuation K̃ y := by
      by_contra h; push Not at h; exact hx_ndist (by rw [← hy, map_pow]; exact hidem _ h)
    refine ⟨c, ?_⟩; rintro (h0 | ⟨_, g, ⟨h, hh, _, hhi⟩, hvle⟩); · exact hx0 h0
    have hmh_lt_y : m h.1 < valuation K̃ y := (le_total 1 h).elim (fun h1h ↦ by_contra fun hge ↦ by
      have hpow := pow_le_pow_left₀ zero_le (not_lt.mp hge) p
      rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy] at hpow
      exact not_lt_of_ge hpow (hmh_lt (h ^ p) (H.pow_mem hh p) (by
        change (1 : ValueGroupWithZero K) ≤ (h ^ p).1; rw [Units.val_pow_eq_pow_val]
        exact one_le_pow₀ (show (1 : ValueGroupWithZero K) ≤ h.1 from h1h))))
      (fun h1h ↦ (hm.monotone h1h).trans_lt (by simpa using hy1))
    have hpos : 0 < m h.1 := by rw [← map_zero m]; exact hm (zero_lt_iff.mpr h.ne_zero)
    exact lt_irrefl _ ((hvle.trans_lt ((mul_le_mul_of_nonneg_left hhi zero_le).trans_lt
      ((mul_lt_mul_of_pos_right hc hpos).trans
        (mul_lt_mul_of_pos_left hmh_lt_y (zero_lt_one.trans hy1))))).trans_le (by
      rw [← sq, ← hy, map_pow]; exact pow_le_pow_right₀ hy1.le hp.out.two_le))
  obtain ⟨M, _, _, wM, hwExt, hwM, himmM, hmaxM, hsepM⟩ :=
    hM (coarseningByConvexSubgroup H) (isCoarsening_coarseningByConvexSubgroup H) hw
  exact @false_of_coarsening_properties K _ (coarseningByConvexSubgroup H) hw p hp _ a ϑ hϑ hmem
    h1 h2 M _ _ wM hwExt hwM himmM hmaxM hsepM
end Lemma14_25
end ValuativeRel
