/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module
public import ValuationTheory.Tame.Theorem14_37
public import ValuationTheory.Tame.InseparablyDefectlessFinite
public import Mathlib.FieldTheory.TranscendentalSeparable
/-!
# Helper lemmas for Kuhlmann, §14.10, Theorem 14.36
-/
@[expose] public section
open IntermediateField Polynomial ValuativeExtension UniformSpace
open scoped IntermediateField Polynomial Topology Uniformity ValuativeRel
universe u
namespace ValuativeRel

/-- Helper for Kuhlmann Theorem 14.36. -/
def extendScalarsEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E L : IntermediateField K F} (hEL : E ≤ L) : extendScalars hEL ≃ₐ[K] L :=
  ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Helper for Kuhlmann Theorem 14.36. -/
noncomputable def algClosureEquiv {K : Type u} [Field K]
    (L : IntermediateField K (AlgebraicClosure K)) :
    AlgebraicClosure K ≃ₐ[L] AlgebraicClosure L :=
  let φ : AlgebraicClosure K →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  let ψ : AlgebraicClosure L →ₐ[L] AlgebraicClosure K := IsAlgClosed.lift
  AlgEquiv.ofBijective φ
    ⟨φ.injective, Function.Surjective.of_comp ((φ.comp ψ).normal_bijective L _ _).2⟩

section SeparableCompletionHelpers

private theorem exists_pthRoot_of_coeff_pow_sum_eq
    {F L : Type*} [Field F] [Field L] [Algebra F L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]
    {n : ℕ} (B : Module.Basis (Fin n) F L) (b : Fin n → L) (hBi : ∀ i, B i = b i)
    (d : L) (y : Fin n → F)
    (hrel : ∀ j : Fin n, ∑ i : Fin n, y i ^ p * B.repr (b i ^ p) j = B.repr d j) :
    ∃ w : L, w ^ p = d := by
  have : ExpChar L p := .prime hp.out
  have hsm (j : Fin n) (c : F) : c • B j = algebraMap F L c * b j := by
    rw [Algebra.smul_def, hBi]
  let a (i j : Fin n) : F := B.repr (b i ^ p) j
  let dc (j : Fin n) : F := B.repr d j
  let w : L := ∑ i : Fin n, algebraMap F L (y i) * b i
  have hbp (i : Fin n) : b i ^ p = ∑ j : Fin n, algebraMap F L (a i j) * b j :=
    (B.sum_repr (b i ^ p)).symm.trans (Finset.sum_congr rfl fun j _ ↦ hsm j (a i j))
  have hd_eq : d = ∑ j : Fin n, algebraMap F L (dc j) * b j :=
    (B.sum_repr d).symm.trans (Finset.sum_congr rfl fun j _ ↦ hsm j (dc j))
  have hwp₁ : w ^ p = ∑ i : Fin n, ∑ j : Fin n, algebraMap F L (y i ^ p * a i j) * b j :=
    (sum_pow_char p Finset.univ (fun i ↦ algebraMap F L (y i) * b i)).trans <|
    Finset.sum_congr rfl fun i _ ↦ (mul_pow (algebraMap F L (y i)) (b i) p).trans <|
    (congrArg (· * b i ^ p) (map_pow (algebraMap F L) (y i) p).symm).trans <|
    (congrArg (algebraMap F L (y i ^ p) * ·) (hbp i)).trans <|
    (Finset.mul_sum Finset.univ (fun j ↦ algebraMap F L (a i j) * b j)
      (algebraMap F L (y i ^ p))).trans <| Finset.sum_congr rfl fun j _ ↦
      (mul_assoc (algebraMap F L (y i ^ p)) (algebraMap F L (a i j)) (b j)).symm.trans
        (congrArg (· * b j) (map_mul (algebraMap F L) (y i ^ p) (a i j)).symm)
  exact ⟨w, hwp₁.trans <| Finset.sum_comm.trans <| (Finset.sum_congr rfl fun j _ ↦
    (Finset.sum_mul Finset.univ (fun i ↦ algebraMap F L (y i ^ p * a i j)) (b j)).symm.trans <|
    Eq.trans (congrArg (· * b j)
      (map_sum (algebraMap F L) (fun i ↦ y i ^ p * a i j) Finset.univ).symm)
      (congrArg (algebraMap F L · * b j) (hrel j))).trans hd_eq.symm⟩

private theorem coeff_pow_sum_eq_of_tendsto
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [hp : Fact p.Prime]
    {L : Type u} [Field L] [ValuativeRel L] [Algebra (Completion K) L]
    [ValuativeExtension (Completion K) L] [FiniteDimensional (Completion K) L] [CharP L p]
    {M : Type u} [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M] [CharP M p]
    {n : ℕ} (B : Module.Basis (Fin n) (Completion K) L) (b : Fin n → L) (hBi : ∀ i, B i = b i)
    (m_b : ValueGroupWithZero L) (hm_b_pos : 0 < m_b) (F_L : Filter L) [F_L.NeBot]
    (d : L) (η₀ : M) (hη₀p : η₀ ^ p = algebraMap L M d)
    (hF_mem : ∀ γ : (ValueGroupWithZero (Completion K))ˣ,
      { x : L | valuation M (η₀ - algebraMap L M x) <
        mapValueGroupWithZero L M (mapValueGroupWithZero (Completion K) L γ.1 * m_b) } ∈ F_L)
    (hcoord_lt : ∀ (γ : (ValueGroupWithZero (Completion K))ˣ) {z : L},
      valuation L z < mapValueGroupWithZero (Completion K) L γ.1 * m_b →
      ∀ i : Fin n, valuation (Completion K) (B.repr z i) < γ)
    (y : Fin n → Completion K)
    (hy : ∀ i : Fin n, Filter.Tendsto (fun x : L ↦ B.repr x i) F_L (𝓝 (y i))) :
    ∀ j : Fin n, ∑ i : Fin n, y i ^ p * B.repr (b i ^ p) j = B.repr d j := by
  have : ExpChar L p := .prime hp.out
  have : ExpChar M p := .prime hp.out
  have hsm (j : Fin n) (c : Completion K) : c • B j = algebraMap (Completion K) L c * b j := by
    rw [Algebra.smul_def, hBi]
  let a (i j : Fin n) : Completion K := B.repr (b i ^ p) j
  let dc (j : Fin n) : Completion K := B.repr d j
  intro j
  have hsum : Filter.Tendsto (fun x : L ↦ ∑ i : Fin n, B.repr x i ^ p * a i j) F_L
      (𝓝 (∑ i : Fin n, y i ^ p * a i j)) := by
    suffices ∀ s : Finset (Fin n), Filter.Tendsto (fun x : L ↦ ∑ i ∈ s, B.repr x i ^ p * a i j)
        F_L (𝓝 (∑ i ∈ s, y i ^ p * a i j)) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using (((hy i).pow p).mul tendsto_const_nhds).add ih
  refine tendsto_nhds_unique hsum ?_
  rw [Filter.tendsto_def]; intro U hU; obtain ⟨γ, hγU⟩ := IsValuativeTopology.mem_nhds_iff'.mp hU
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : (ValueGroupWithZero (Completion K))ˣ,
      mapValueGroupWithZero (Completion K) L γ₁.1 * m_b ≤ 1 := by
    rcases le_or_gt m_b 1 with hm1 | hm1
    · exact ⟨1, by simpa using hm1⟩
    · obtain ⟨k, hk_pos, hk⟩ := (isMulTorsion_valueGroupQuotient (K := Completion K) (L := L)
        (QuotientGroup.mk (Units.mk0 m_b hm_b_pos.ne'))).exists_pow_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk; obtain ⟨c, hc⟩ := hk
      have hc' : mapValueGroupWithZero (Completion K) L c.1 = m_b ^ k := congrArg Units.val hc
      refine ⟨c⁻¹, ?_⟩; rw [Units.val_inv_eq_inv_val, map_inv₀, hc']
      exact inv_mul_le_one_of_le₀ (le_self_pow₀ hm1.le hk_pos.ne') (pow_pos hm_b_pos k).le
  obtain ⟨γ', hγ'_le1, hγ'_leγ⟩ : ∃ γ' : (ValueGroupWithZero (Completion K))ˣ,
      mapValueGroupWithZero (Completion K) L γ'.1 * m_b ≤ 1 ∧
      (γ' : ValueGroupWithZero (Completion K)) ≤ γ := by
    let γ' : (ValueGroupWithZero (Completion K))ˣ :=
      if (γ₁ : ValueGroupWithZero (Completion K)) ≤ γ then γ₁ else γ
    exact ⟨γ', (mul_le_mul_of_nonneg_right
      ((mapValueGroupWithZero_strictMono (A := Completion K) (B := L)).monotone
        (by dsimp [γ']; split_ifs with h
            · exact le_rfl
            · exact le_of_not_ge h)) zero_le).trans hγ₁,
      by dsimp [γ']; split_ifs with h <;> simp [h]⟩
  refine Filter.mem_of_superset (hF_mem γ') fun x hx ↦ hγU ?_; simp only [Set.mem_ofPred_eq]
  have hx_sum : x = ∑ i : Fin n, algebraMap (Completion K) L (B.repr x i) * b i :=
    (B.sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ ↦ hsm i _)
  have hxp : x ^ p = ∑ i : Fin n, (B.repr x i ^ p) • (b i ^ p) :=
    (congrArg (· ^ p) hx_sum).trans ((sum_pow_char p _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← map_pow, Algebra.smul_def]))
  have hxp_repr : B.repr (x ^ p) j = ∑ i : Fin n, B.repr x i ^ p * a i j := by
    rw [hxp, map_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrepr : B.repr (x ^ p - d) j = (∑ i : Fin n, B.repr x i ^ p * a i j) - dc j := by
    rw [map_sub, Finsupp.sub_apply, hxp_repr]
  refine (congrArg (valuation (Completion K)) hrepr.symm).le.trans_lt (hcoord_lt γ ?_ j)
  have hsub_xp : algebraMap L M (x ^ p - d) = -((η₀ - algebraMap L M x) ^ p) := by
    rw [map_sub, map_pow, sub_pow_char, hη₀p, neg_sub]
  have hpow_le : (mapValueGroupWithZero (Completion K) L γ'.1 * m_b) ^ p ≤
      mapValueGroupWithZero (Completion K) L γ.1 * m_b :=
    (pow_le_of_le_one zero_le hγ'_le1 hp.out.ne_zero).trans (mul_le_mul_of_nonneg_right
      ((mapValueGroupWithZero_strictMono (A := Completion K) (B := L)).monotone hγ'_leγ) zero_le)
  refine (mapValueGroupWithZero_strictMono (A := L) (B := M)).lt_iff_lt.mp ?_
  rw [mapValueGroupWithZero_valuation, hsub_xp, Valuation.map_neg, map_pow]
  exact (pow_lt_pow_left₀ hx zero_le hp.out.ne_zero).trans_le
    ((map_pow (mapValueGroupWithZero L M) _ p).symm.le.trans
      ((mapValueGroupWithZero_strictMono (A := L) (B := M)).monotone hpow_le))

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem exists_pthRoot_of_approx_of_isDefectlessIn
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [hp : Fact p.Prime]
    {L : Type u} [Field L] [ValuativeRel L] [Algebra (Completion K) L]
    [ValuativeExtension (Completion K) L] [FiniteDimensional (Completion K) L] [CharP L p]
    {M : Type u} [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M] [CharP M p]
    (hdefL : IsDefectlessIn (Completion K) L) (d : L) (η₀ : M)
    (hη₀p : η₀ ^ p = algebraMap L M d)
    (happrox : ∀ δ : (ValueGroupWithZero L)ˣ, ∃ x : L,
      valuation M (η₀ - algebraMap L M x) < mapValueGroupWithZero L M δ.1) :
    ∃ w : L, w ^ p = d := by
  have : Subsingleton (extensions (Completion K) L) := IsHenselian.subsingleton_extensions
  obtain ⟨b, hb⟩ :=
    exists_isValuationBasis_of_isDefectlessIn (K := Completion K) (L := L) hdefL
  let n := Module.finrank (Completion K) L
  obtain ⟨B, hBi⟩ : ∃ B : Module.Basis (Fin n) (Completion K) L, ∀ i, B i = b i :=
    ⟨Module.Basis.mk (linearIndependent_of_isValuationBasis hb) hb.2.1.ge, fun _ ↦ by simp⟩
  have hsm (j) (c : Completion K) : c • B j = algebraMap (Completion K) L c * b j := by
    rw [Algebra.smul_def, hBi]
  obtain ⟨m_b, hm_b_pos, hm_b_le⟩ : ∃ m_b, 0 < m_b ∧ ∀ i, m_b ≤ valuation L (b i) := by
    have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Module.finrank_pos⟩, by simp⟩
    exact ⟨Finset.univ.inf' hu fun i ↦ valuation L (b i), (Finset.lt_inf'_iff hu).mpr fun i _ ↦
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb.1 i)),
      fun i ↦ Finset.inf'_le (f := fun j ↦ valuation L (b j)) (Finset.mem_univ i)⟩
  let S : (ValueGroupWithZero (Completion K))ˣ → Set L := fun γ ↦
    { x : L | valuation M (η₀ - algebraMap L M x) <
      mapValueGroupWithZero L M (mapValueGroupWithZero (Completion K) L γ.1 * m_b) }
  obtain ⟨F_L, hF_mem, hF_neBot⟩ : ∃ F_L : Filter L, (∀ γ, S γ ∈ F_L) ∧ F_L.NeBot := by
    let F_L : Filter L := ⨅ γ : (ValueGroupWithZero (Completion K))ˣ, Filter.principal (S γ)
    have hF_basis : F_L.HasBasis (fun _ ↦ True) S := Filter.hasBasis_iInf_principal fun γ₁ γ₂ ↦ by
      let γ₃ : (ValueGroupWithZero (Completion K))ˣ :=
        if (γ₁ : ValueGroupWithZero (Completion K)) ≤ γ₂ then γ₁ else γ₂
      have hmo := (mapValueGroupWithZero_strictMono (A := L) (B := M)).monotone
      have hmoK := (mapValueGroupWithZero_strictMono (A := Completion K) (B := L)).monotone
      exact ⟨γ₃, fun _ hx ↦ hx.trans_le (hmo (mul_le_mul_of_nonneg_right (hmoK (by
          dsimp [γ₃]; split_ifs with h
          · exact le_rfl
          · exact le_of_not_ge h)) zero_le)),
        fun _ hx ↦ hx.trans_le (hmo (mul_le_mul_of_nonneg_right (hmoK (by
          dsimp [γ₃]; split_ifs with h <;> simp [h])) zero_le))⟩
    refine ⟨F_L, fun γ ↦ hF_basis.mem_iff.mpr ⟨γ, trivial, Set.Subset.rfl⟩,
      Filter.neBot_iff.mpr fun hbot ↦ ?_⟩
    obtain ⟨γ, -, hγ⟩ := hF_basis.mem_iff.mp (hbot ▸ (Filter.mem_bot : (∅ : Set _) ∈ ⊥))
    let δ : (ValueGroupWithZero L)ˣ := Units.mk0
      (mapValueGroupWithZero (Completion K) L (γ : ValueGroupWithZero (Completion K)) * m_b)
      (mul_ne_zero (by simp) hm_b_pos.ne')
    obtain ⟨x, hx⟩ := happrox δ
    exact Set.notMem_empty x (hγ hx)
  have hcoord_lt (γ : (ValueGroupWithZero (Completion K))ˣ) {z : L}
      (hz : valuation L z < mapValueGroupWithZero (Completion K) L γ.1 * m_b) (i : Fin n) :
      valuation (Completion K) (B.repr z i) < γ := by
    have hz_sum : z = ∑ j : Fin n, algebraMap (Completion K) L (B.repr z j) * b j :=
      (B.sum_repr z).symm.trans (Finset.sum_congr rfl fun j _ ↦ hsm j _)
    have hle1 : valuation L (algebraMap (Completion K) L (B.repr z i) * b i) ≤ valuation L z :=
      (Finset.le_sup (f := fun j ↦ valuation L (algebraMap (Completion K) L (B.repr z j) * b j))
        (Finset.mem_univ i)).trans_eq ((hb.2.2 _).symm.trans (congrArg (valuation L) hz_sum.symm))
    have hlt1 : valuation L (algebraMap (Completion K) L (B.repr z i)) * valuation L (b i) <
        mapValueGroupWithZero (Completion K) L γ.1 * valuation L (b i) := by
      rw [← map_mul]; exact (hle1.trans_lt hz).trans_le
        (mul_le_mul_of_nonneg_left (hm_b_le i) zero_le)
    refine (mapValueGroupWithZero_strictMono (A := Completion K) (B := L)).lt_iff_lt.mp ?_
    rw [mapValueGroupWithZero_valuation]
    exact lt_of_not_ge fun hge ↦ not_lt_of_ge (mul_le_mul_of_nonneg_right hge zero_le) hlt1
  have : F_L.NeBot := hF_neBot
  have hy_ex : ∀ i : Fin n,
      ∃ yi : Completion K, Filter.Tendsto (fun x : L ↦ B.repr x i) F_L (𝓝 yi) :=
    fun i ↦ CompleteSpace.complete ⟨hF_neBot.map _, fun U hU ↦ by
      rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨γ, hγV⟩ := IsValuativeTopology.mem_nhds_iff'.mp hV
      rw [Filter.prod_map_map_eq, Filter.mem_map]
      refine Filter.mem_of_superset (Filter.prod_mem_prod (hF_mem γ) (hF_mem γ)) ?_
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩; apply hVU; apply hγV; simp only [Set.mem_ofPred_eq, sub_zero]
      rw [← Finsupp.sub_apply, ← map_sub]; refine hcoord_lt γ ?_ i
      refine (mapValueGroupWithZero_strictMono (A := L) (B := M)).lt_iff_lt.mp ?_
      have hsub : algebraMap L M x₂ - algebraMap L M x₁ =
          (η₀ - algebraMap L M x₁) + -(η₀ - algebraMap L M x₂) := by ring
      rw [mapValueGroupWithZero_valuation, map_sub, hsub]
      exact ((valuation M).map_add_le_max' _ _).trans_lt
        (max_lt hx₁ (((valuation M).map_neg _).le.trans_lt hx₂))⟩
  choose y hy using hy_ex
  exact exists_pthRoot_of_coeff_pow_sum_eq B b hBi d y
    (coeff_pow_sum_eq_of_tendsto B b hBi m_b hm_b_pos F_L d η₀ hη₀p hF_mem hcoord_lt y hy)

end SeparableCompletionHelpers

section Theorem14_36Helpers

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [hp : Fact p.Prime]
  [CharP K p]
local notation "K̃" => AlgebraicClosure K

/-- Helper for Kuhlmann Theorem 14.36. -/
def NotDefectlessExtend {F E : IntermediateField K K̃} (hEF : E ≤ F) : Prop :=
  letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap E K̃)
  ¬ IsDefectlessIn E (extendScalars hEF)

/-- Helper for Kuhlmann Theorem 14.36. -/
def IsImmediateInAlgClosure (L : IntermediateField K K̃) (η : K̃) : Prop :=
  letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap L K̃)
  letI := ValuativeRel.comap (algebraMap L⟮η⟯ K̃)
  haveI : ValuativeExtension L L⟮η⟯ := ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
  ValuativeExtension.IsImmediate L L⟮η⟯

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem isImmediateIn_of_algClosureEquiv (L : IntermediateField K K̃) (η : K̃)
    (himm : IsImmediateInAlgClosure L η) :
    letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := .of_algebraic (K := K) (L := L)
    IsImmediateIn L L⟮algClosureEquiv L η⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃); have := valuativeExtension_of_intermediateField L
  have : IsHenselian L := .of_algebraic (K := K) (L := L); let eL := algClosureEquiv L
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  let := ValuativeRel.comap (algebraMap L⟮η⟯ K̃)
  let := ValuativeRel.comap (algebraMap L⟮eL η⟯ (AlgebraicClosure L))
  have : ValuativeExtension L L⟮η⟯ := ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
  have : ValuativeExtension L L⟮eL η⟯ := valuativeExtension_of_intermediateField L⟮eL η⟯
  have : FiniteDimensional L L⟮eL η⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := L) (eL η)).isIntegral
  have : Algebra.IsAlgebraic L L⟮eL η⟯ := Algebra.IsAlgebraic.of_finite L L⟮eL η⟯
  let eη : L⟮η⟯ ≃ₐ[L] L⟮eL η⟯ := (L⟮η⟯.equivMap eL.toAlgHom).trans (IntermediateField.equivOfEq
    (by rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl))
  have ⟨he, hf⟩ := ramIdx_inertiaDeg_eq_of_isHenselian (F := L) eη
  have himm' : ValuativeExtension.IsImmediate L L⟮η⟯ := himm
  change IsImmediate L L⟮eL η⟯; rw [isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
    ← he, ← hf, ← isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one]; exact himm'

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem exists_immediate_pthRoot_of_not_isDefectlessIn
    {F : IntermediateField K K̃} [FiniteDimensional K F] {E : IntermediateField K K̃} (hEF : E ≤ F)
    (hpi : IsPurelyInseparable E (extendScalars hEF)) (hnd : NotDefectlessExtend hEF) :
    ∃ (L : IntermediateField K K̃) (η : K̃), E ≤ L ∧ L ≤ F ∧ η ∈ F ∧ η ∉ L ∧ η ^ p ∈ L ∧
      IsImmediateInAlgClosure L η := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  generalize hn : Module.finrank E (extendScalars hEF) = n
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    have : FiniteDimensional K E := FiniteDimensional.of_injective
      (IntermediateField.inclusion hEF).toLinearMap (IntermediateField.inclusion hEF).injective
    let := ValuativeRel.comap (algebraMap E K̃); have := valuativeExtension_of_intermediateField E
    have : IsHenselian E := .of_algebraic (K := K) (L := E); have : ExpChar E p := .prime hp.out
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have := (extendScalarsEquiv hEF).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional E (extendScalars hEF) := FiniteDimensional.right K E _
    obtain ⟨x, hxF, hxE⟩ : ∃ x ∈ F, x ∉ E := by_contra fun hall ↦ by
      push Not at hall
      let e1 : E ≃ₐ[E] extendScalars hEF :=
        ⟨⟨fun z ↦ ⟨z.1, hEF z.2⟩, fun z ↦ ⟨z.1, hall z.1 z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      exact hnd ((isDefectlessIn_congr e1).mp (isDefectlessIn_self E))
    have hexk : ∃ k : ℕ, x ^ (p ^ k) ∈ E :=
      let ⟨k, c, hc⟩ := (isPurelyInseparable_iff_pow_mem E p).mp hpi ⟨x, hxF⟩
      ⟨k, (show (c : K̃) = x ^ p ^ k from ((extendScalars hEF).val.commutes c).symm.trans
        ((congrArg (extendScalars hEF).val hc).trans (map_pow (extendScalars hEF).val _ _))) ▸ c.2⟩
    classical
    let m := Nat.find hexk
    have hm0 : m ≠ 0 := fun h0 ↦ hxE (by
      have hm : x ^ (p ^ m) ∈ E := Nat.find_spec hexk; rw [h0, pow_zero, pow_one] at hm; exact hm)
    let y : K̃ := x ^ (p ^ (m - 1)); have hyF : y ∈ F := pow_mem hxF _
    have hyE : y ∉ E := Nat.find_min hexk (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
    have hypE : y ^ p ∈ E := by
      change (x ^ (p ^ (m - 1))) ^ p ∈ E; rw [← pow_mul, ← pow_succ,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]; exact Nat.find_spec hexk
    let M : IntermediateField E K̃ := E⟮y⟯; have : IsPurelyInseparable E (extendScalars hEF) := hpi
    have hy_int : IsIntegral E y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    have : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional hy_int
    have hdegM : Module.finrank E M = p := by
      let yF : extendScalars hEF := ⟨y, hyF⟩
      obtain ⟨r, c, hr⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C E p yF
      have hmin : minpoly E y = X ^ p ^ r - C c :=
        (minpoly.algHom_eq (extendScalars hEF).val Subtype.val_injective yF).trans hr
      have hr0 : r ≠ 0 := fun h0 ↦ hyE (by
        have haev : aeval y (X - C c) = 0 := by simpa [hmin, h0] using minpoly.aeval E y
        exact (show y = algebraMap E _ c by simpa [sub_eq_zero] using haev) ▸ c.2)
      have hle : p ^ r ≤ p := by
        have h1 := Polynomial.natDegree_le_of_dvd
          (minpoly.dvd E y (by rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _))
          (monic_X_pow_sub_C (⟨y ^ p, hypE⟩ : E) hp.out.ne_zero).ne_zero
        rwa [hmin, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C] at h1
      rw [IntermediateField.adjoin.finrank hy_int, hmin, Polynomial.natDegree_X_pow_sub_C]
      exact le_antisymm hle
        (by simpa using Nat.pow_le_pow_right hp.out.pos (Nat.one_le_iff_ne_zero.mpr hr0))
    let := ValuativeRel.comap (algebraMap M K̃)
    have : ValuativeExtension E M := ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
    have : Subsingleton (extensions E M) := IsHenselian.subsingleton_extensions
    by_cases hdefM : IsDefectlessIn E M
    · let L₁ : IntermediateField K K̃ := M.restrictScalars K
      have hEL₁ : E ≤ L₁ := fun z hz ↦ M.algebraMap_mem ⟨z, hz⟩
      have hL₁F : L₁ ≤ F := fun _ hz ↦ (adjoin_simple_le_iff.mpr hyF : M ≤ extendScalars hEF) hz
      let : Algebra E L₁ := (IntermediateField.inclusion hEL₁).toRingHom.toAlgebra
      have : IsScalarTower E L₁ K̃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower E L₁ (extendScalars hL₁F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let eML₁ : M ≃ₐ[E] L₁ := ⟨⟨fun z ↦ ⟨z.1, z.2⟩, fun z ↦ ⟨z.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      let eFF : extendScalars hL₁F ≃ₐ[E] extendScalars hEF := ⟨⟨fun z ↦ ⟨z.1, z.2⟩,
        fun z ↦ ⟨z.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      have : FiniteDimensional E L₁ := eML₁.toLinearEquiv.finiteDimensional
      have : FiniteDimensional E (extendScalars hL₁F) := eFF.symm.toLinearEquiv.finiteDimensional
      have : FiniteDimensional L₁ (extendScalars hL₁F) := FiniteDimensional.right E L₁ _
      let := ValuativeRel.comap (algebraMap L₁ K̃)
      have hEL₁_ext : ValuativeExtension E L₁ :=
        ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
      have : Subsingleton (extensions E L₁) := IsHenselian.subsingleton_extensions
      have hndL₁F : NotDefectlessExtend hL₁F := fun h ↦
        hnd ((isDefectlessIn_congr eFF).mp (IsDefectlessIn.trans E L₁ (extendScalars hL₁F)
          ((isDefectlessIn_congr eML₁).mp hdefM) fun w ↦ by
            rw [Subsingleton.elim w ⟨_, hEL₁_ext⟩]; exact h))
      have hlt : Module.finrank L₁ (extendScalars hL₁F) < n := by
        have : Module.Free E L₁ := Module.Free.of_divisionRing E L₁
        have : Module.Free L₁ (extendScalars hL₁F) := Module.Free.of_divisionRing L₁ _
        have : Module.Free E (extendScalars hL₁F) := Module.Free.of_divisionRing E _
        have hmul := Module.finrank_mul_finrank E L₁ (extendScalars hL₁F)
        rw [eFF.toLinearEquiv.finrank_eq, hn, ← eML₁.toLinearEquiv.finrank_eq, hdegM] at hmul
        rw [← hmul]; exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
      have : CharP L₁ p := charP_of_injective_algebraMap (algebraMap K L₁).injective p
      have : ExpChar L₁ p := .prime hp.out
      have hpiL₁ := (isPurelyInseparable_iff_pow_mem L₁ p).mpr fun z : extendScalars hL₁F ↦
        let ⟨k, c, hc⟩ := (isPurelyInseparable_iff_pow_mem E p).mp hpi (eFF z)
        ⟨k, algebraMap E L₁ c, eFF.injective (by
          rw [← IsScalarTower.algebraMap_apply E L₁ _, eFF.commutes, map_pow]; exact hc)⟩
      obtain ⟨L, η, hL₁L, hLF, hηF, hηL, hηp, himm⟩ := ih _ hlt hL₁F hpiL₁ hndL₁F rfl
      exact ⟨L, η, hEL₁.trans hL₁L, hLF, hηF, hηL, hηp, himm⟩
    · exact ⟨E, y, le_rfl, hEF, hyF, hyE, hypE, not_not.mp
        ((isDefectlessIn_iff_not_isImmediate_of_prime_finrank (p := p)
          (ringExpChar_residueField (K := E) (p := p)) hdegM).not.mp hdefM)⟩

omit [ValuativeRel K] [IsHenselian K] hp [CharP K p] in

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem finInsepDegree_lt_of_sub {F E L : IntermediateField K K̃} [FiniteDimensional K F]
    [FiniteDimensional K E] [FiniteDimensional K L] [CharP E p] [ExpChar E p] (hEF : E ≤ F)
    (hEL : E ≤ L) (hLF : L ≤ F) (hEsep : E ≤ separableClosure K K̃)
    [FiniteDimensional K (extendScalars hEF)] (hpiEF : IsPurelyInseparable E (extendScalars hEF))
    (hfinEF : Module.finrank E (extendScalars hEF) = Field.finInsepDegree K F)
    {η : K̃} (hηF : η ∈ F) (hηL : η ∉ L) : Field.finInsepDegree K L < Field.finInsepDegree K F := by
  have := (extendScalarsEquiv hEL).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional E (extendScalars hEL) := FiniteDimensional.right K E _
  have : FiniteDimensional E (extendScalars hEF) := FiniteDimensional.right K E _
  have hpiEL := (isPurelyInseparable_iff_pow_mem E p).mpr fun x : extendScalars hEL ↦
    let ι : extendScalars hEL →ₐ[E] extendScalars hEF := inclusion fun _ hx ↦ hLF hx
    let ⟨k, c, hc⟩ := (isPurelyInseparable_iff_pow_mem E p).mp hpiEF (ι x)
    ⟨k, c, ι.injective (((ι.commutes c).trans hc).trans (map_pow ι x (p ^ k)).symm)⟩
  have : Algebra.IsSeparable K E := ⟨fun x ↦ by
    have hx := mem_separableClosure_iff.mp (hEsep x.2)
    rwa [IsSeparable, ← minpoly.algHom_eq E.val Subtype.val_injective x]⟩
  have hsepL : Field.finSepDegree K (extendScalars hEL) = Module.finrank K E := by
    rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K E _,
      Field.finSepDegree_eq_finrank_of_isSeparable K E,
      IsPurelyInseparable.finSepDegree_eq_one E _, mul_one]
  rw [(Field.finInsepDegree_eq_of_equiv K _ _ (extendScalarsEquiv hEL).symm).trans
    (show Field.finInsepDegree K (extendScalars hEL) = Module.finrank E (extendScalars hEL) from
      Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := E)) (by
        rw [Module.finrank_mul_finrank, ← hsepL, Field.finSepDegree_mul_finInsepDegree])), ← hfinEF]
  have hlt_K : Module.finrank K L < Module.finrank K F := by
    let f := (inclusion hLF).toLinearMap
    have hfin := LinearMap.finrank_range_of_inj (f := f) (inclusion hLF).injective
    refine lt_of_le_of_ne (hfin ▸ Submodule.finrank_le _) fun heq ↦ ?_
    obtain ⟨z, hz⟩ : (⟨η, hηF⟩ : F) ∈ LinearMap.range f := by
      rw [Submodule.eq_top_of_finrank_eq (hfin.trans heq)]; trivial
    have hz' : (z : K̃) = η := congrArg (Subtype.val : F → K̃) hz; exact hηL (hz' ▸ z.2)
  exact Nat.lt_of_mul_lt_mul_left (show Module.finrank K E * _ < Module.finrank K E * _ by
    rw [Module.finrank_mul_finrank, (extendScalarsEquiv hEL).toLinearEquiv.finrank_eq,
      Module.finrank_mul_finrank, (extendScalarsEquiv hEF).toLinearEquiv.finrank_eq]; exact hlt_K)

omit [ValuativeRel K] [IsHenselian K] hp [CharP K p] in

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem finInsepDegree_lt_of_lift_separableClosure {F L : IntermediateField K K̃}
    [FiniteDimensional K F] [FiniteDimensional K L]
    [FiniteDimensional K (lift (separableClosure K F))]
    [CharP (lift (separableClosure K F)) p] [ExpChar (lift (separableClosure K F)) p]
    (hEF : lift (separableClosure K F) ≤ F)
    (hEL : lift (separableClosure K F) ≤ L) (hLF : L ≤ F)
    (hEsep : lift (separableClosure K F) ≤ separableClosure K K̃)
    [FiniteDimensional K (extendScalars hEF)]
    (hpiEF : IsPurelyInseparable (lift (separableClosure K F)) (extendScalars hEF))
    {η : K̃} (hηF : η ∈ F) (hηL : η ∉ L) :
    Field.finInsepDegree K L < Field.finInsepDegree K F := by
  let EF : IntermediateField K F := separableClosure K F
  let E : IntermediateField K K̃ := lift EF
  let eE : EF ≃ₐ[K] E := ⟨⟨fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩,
    fun y ↦ ⟨⟨y.1, hEF y.2⟩, (IntermediateField.mem_lift ⟨y.1, hEF y.2⟩).mp y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hfinEF : Module.finrank E (extendScalars hEF) = Field.finInsepDegree K F := by
    have h1 := Module.finrank_mul_finrank K E (extendScalars hEF)
    rw [(extendScalarsEquiv hEF).toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank K EF F, eE.toLinearEquiv.finrank_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := E)) h1
  exact finInsepDegree_lt_of_sub (p := p) hEF hEL hLF hEsep hpiEF hfinEF hηF hηL

omit [ValuativeRel K] [IsHenselian K] in

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem finInsepDegree_eq_of_isSeparable {L F' : IntermediateField K K̃}
    [FiniteDimensional K L] [FiniteDimensional K F'] (hLF' : L ≤ F')
    [FiniteDimensional K (extendScalars hLF')] [FiniteDimensional L (extendScalars hLF')]
    [Algebra.IsSeparable L (extendScalars hLF')] :
    Field.finInsepDegree K F' = Field.finInsepDegree K L := by
  have hsepF' := (Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K L (extendScalars hLF')).symm
  rw [Field.finSepDegree_eq_finrank_of_isSeparable L _] at hsepF'
  have hposL : 0 < Field.finSepDegree K L := Nat.pos_of_ne_zero fun h0 ↦ by
    have := Field.finSepDegree_mul_finInsepDegree K L
    rw [h0, zero_mul] at this; exact (Module.finrank_pos (R := K) (M := L)).ne' this.symm
  rw [Field.finInsepDegree_eq_of_equiv K _ _ (extendScalarsEquiv hLF').symm]
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos hposL (Module.finrank_pos (R := L) (M := extendScalars hLF')))
    (((congrArg (· * _) hsepF'.symm).trans (Field.finSepDegree_mul_finInsepDegree K _)).trans (by
      rw [← Module.finrank_mul_finrank K L (extendScalars hLF'),
        ← Field.finSepDegree_mul_finInsepDegree K L, mul_right_comm]))

/-- Helper for Kuhlmann Theorem 14.36. -/
theorem false_of_immediate_pthRoot_of_minimal
    (L : IntermediateField K K̃) [FiniteDimensional K L]
    (η : K̃) (hηL : η ∉ L) (hηp : η ^ p ∈ L) (himmLη : IsImmediateInAlgClosure L η)
    (n : ℕ)
    (hmin : letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
      ∀ (M : IntermediateField K K̃) [FiniteDimensional K M],
        Field.finInsepDegree K M < n → IsDefectlessIn K M)
    (hL_insep_lt : Field.finInsepDegree K L < n)
    (hsepL : letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap L K̃)
      haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
      haveI : IsHenselian L := .of_algebraic (K := K) (L := L)
      ∀ (d : L) (η' : AlgebraicClosure L), η' ^ p = algebraMap L (AlgebraicClosure L) d →
        η' ∉ (⊥ : IntermediateField L (AlgebraicClosure L)) → ¬ InCompletion L η') :
    False := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃); have := valuativeExtension_of_intermediateField L
  have : IsHenselian L := .of_algebraic (K := K) (L := L)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let eL := algClosureEquiv L; let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  let ηL := eL η; have hηL_imm := isImmediateIn_of_algClosureEquiv L η himmLη
  have hηL_p : ηL ^ p = algebraMap L (AlgebraicClosure L) ⟨η ^ p, hηp⟩ :=
    (map_pow eL η p).symm.trans (eL.commutes ⟨η ^ p, hηp⟩)
  have hηL_mem : ηL ∉ (⊥ : IntermediateField L (AlgebraicClosure L)) := fun hbot ↦
    let ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    hηL (eL.injective (hc.symm.trans (eL.commutes c).symm) ▸ c.2)
  obtain ⟨a, ϑL, hϑL, hϑL_mem, hϑL_imm, -⟩ :=
    exists_dependentArtinSchreierDefect_of_not_inCompletion
      hηL_p hηL_mem hηL_imm (hsepL ⟨η ^ p, hηp⟩ ηL hηL_p hηL_mem)
  let F' : IntermediateField K K̃ := L⟮eL.symm ϑL⟯.restrictScalars K
  have hLF' : L ≤ F' := fun z hz ↦ L⟮eL.symm ϑL⟯.algebraMap_mem ⟨z, hz⟩
  let eF' : L⟮ϑL⟯ ≃ₐ[L] extendScalars hLF' := (L⟮ϑL⟯.equivMap eL.symm.toAlgHom).trans
    (equivOfEq (by rw [adjoin_map, Set.image_singleton]; ext x; exact Iff.rfl))
  have : FiniteDimensional L L⟮ϑL⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := L) ϑL).isIntegral
  have : Algebra.IsAlgebraic L L⟮ϑL⟯ := Algebra.IsAlgebraic.of_finite L L⟮ϑL⟯
  have : FiniteDimensional L (extendScalars hLF') := eF'.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K (extendScalars hLF') := FiniteDimensional.trans K L _
  have : FiniteDimensional K F' := (extendScalarsEquiv hLF').toLinearEquiv.finiteDimensional
  have hdegϑ := (finrank_adjoin_eq_prime_of_artinSchreier hϑL hϑL_mem).1
  have hndF' : ¬ IsDefectlessIn K F' := fun hdef ↦ by
    let := ValuativeRel.comap (algebraMap L⟮ϑL⟯ (AlgebraicClosure L))
    have := valuativeExtension_of_intermediateField L⟮ϑL⟯
    have : Subsingleton (extensions L L⟮ϑL⟯) := IsHenselian.subsingleton_extensions
    exact hp.out.ne_one (hdegϑ.symm.trans (finrank_eq_one_of_isImmediate_of_isDefectlessIn L L⟮ϑL⟯
      hϑL_imm ((isDefectlessIn_congr eF').mpr (IsDefectlessIn.tower_top K L (extendScalars hLF')
        ((isDefectlessIn_congr (extendScalarsEquiv hLF')).mpr hdef)
        ⟨ValuativeRel.comap (algebraMap L K̃), valuativeExtension_of_intermediateField L⟩))))
  have : IsGalois L L⟮ϑL⟯ := isGalois_adjoin_artinSchreier hϑL
  have : Algebra.IsSeparable L (extendScalars hLF') := AlgEquiv.Algebra.isSeparable eF'
  exact hndF' (hmin F' ((finInsepDegree_eq_of_isSeparable hLF').le.trans_lt hL_insep_lt))

end Theorem14_36Helpers

end ValuativeRel
