/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Trace.Basic
public import ValuationTheory.Henselian.Lemma9_26
public import ValuationTheory.Tame.TameCharacterization

/-!
# Field-theoretic helpers for Kuhlmann Lemma 13.40

This file formalizes **Kuhlmann, Lemma 13.40** (§13.9): if `(L, v)` is a tame field,
`K ⊂ L` is relatively algebraically closed in `L`, and the residue field extension `𝓀[L] / 𝓀[K]`
is algebraic, then `(K, v)` is a tame field, `𝓀[K] = 𝓀[L]` (the residue field map is surjective),
and `vK` is pure in `vL`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Lemma 13.40.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-! ### Relatively algebraically closed subfields: basic consequences -/

/-- A subfield `K` that is relatively algebraically closed in `L` is relatively separably
algebraically closed in `L`. (Kuhlmann, Lemma 13.40) -/
theorem separableClosure_eq_bot_of_relativelyAlgClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)) :
    separableClosure K L = ⊥ :=
  bot_unique fun x hx ↦
    mem_bot.mpr (hrel x (mem_separableClosure_iff.mp hx).isIntegral.isAlgebraic)

/-- A relatively algebraically closed subfield of a perfect field is perfect.
(Kuhlmann, Lemma 13.40) -/
theorem perfectField_of_relativelyAlgClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [PerfectField L] (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)) :
    PerfectField K := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize ringExpChar K = q at hExpK
  cases hExpK with
  | zero => exact inferInstance
  | prime hq =>
    have : Fact q.Prime := ⟨hq⟩; have : ExpChar K q := .prime hq
    have : ExpChar L q := expChar_of_injective_ringHom (algebraMap K L).injective q
    have : PerfectRing L q := PerfectField.toPerfectRing q
    have : PerfectRing K q := PerfectRing.ofSurjective K q fun a ↦ by
      obtain ⟨b, hb⟩ := surjective_frobenius L q (algebraMap K L a); rw [frobenius_def] at hb
      obtain ⟨c, hc⟩ := hrel b
        ⟨Polynomial.X ^ q - Polynomial.C a, Polynomial.X_pow_sub_C_ne_zero hq.pos a, by simp [hb]⟩
      exact ⟨c, (algebraMap K L).injective (by rw [frobenius_def, map_pow, hc, hb])⟩
    exact PerfectRing.toPerfectField K q

/-! ### Private helpers -/

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_isIntegral_coeff_prod_X_sub_C {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (s : Multiset Ω) (hs : ∀ r ∈ s, IsIntegral K r) :
    ∀ n : ℕ, IsIntegral K ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff n) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro n; simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  | cons a t ih =>
    intro n
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, IsIntegral K r := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    cases n with
    | zero => rw [Polynomial.coeff_X_mul_zero, zero_sub]; exact (ha.mul (ih ht 0)).neg
    | succ n => rw [Polynomial.coeff_X_mul]; exact (ih ht n).sub (ha.mul (ih ht (n + 1)))

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_isIntegral_coeff_of_dvd_map {K L : Type*} [Field K] [Field L]
    [Algebra K L] {P : K[X]} (hP : P ≠ 0) {g : L[X]} (hg : g.Monic)
    (hdvd : g ∣ P.map (algebraMap K L)) (n : ℕ) : IsIntegral K (g.coeff n) := by
  let Lbar := AlgebraicClosure L
  let g' : Lbar[X] := g.map (algebraMap L Lbar)
  have hg'_monic : g'.Monic := hg.map (algebraMap L Lbar)
  have hg'_prod : g' = (g'.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have h := (IsAlgClosed.splits g').eq_prod_roots
    rwa [hg'_monic.leadingCoeff, map_one, one_mul] at h
  have hroots : ∀ r ∈ g'.roots, IsIntegral K r := fun r hr ↦ by
    have hroot_g : g'.IsRoot r := (Polynomial.mem_roots hg'_monic.ne_zero).mp hr
    obtain ⟨q, hq⟩ : g' ∣ P.map (algebraMap K Lbar) := by
      have h1 := Polynomial.map_dvd (algebraMap L Lbar) hdvd; rwa [Polynomial.map_map] at h1
    exact IsAlgebraic.isIntegral (⟨P, hP, by rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_mul, hroot_g, zero_mul]⟩ : IsAlgebraic K r)
  have hint : IsIntegral K (g'.coeff n) :=
    hg'_prod ▸ lem13_40_isIntegral_coeff_prod_X_sub_C g'.roots hroots n
  rw [Polynomial.coeff_map] at hint
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom K L Lbar)
    (algebraMap L Lbar).injective).mp hint

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_exists_map_eq_of_coeff_mem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] (g : L[X]) (hg : ∀ n : ℕ, g.coeff n ∈ Set.range (algebraMap K L)) :
    ∃ g₀ : K[X], g₀.map (algebraMap K L) = g := by
  classical
  let c : ℕ → K := fun n ↦ (hg n).choose
  have hc (n : ℕ) : algebraMap K L (c n) = g.coeff n := (hg n).choose_spec
  refine ⟨∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.C (c k) * Polynomial.X ^ k,
    Polynomial.ext fun n ↦ ?_⟩
  have hsum :
      (∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.C (c k) * Polynomial.X ^ k).coeff n =
        ∑ k ∈ Finset.range (g.natDegree + 1), (Polynomial.C (c k) * Polynomial.X ^ k).coeff n :=
    map_sum (Polynomial.lcoeff K n) _ _
  rw [Polynomial.coeff_map, hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < g.natDegree + 1
  · simp [hn, hc]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      simp [(lt_of_lt_of_le (Finset.mem_range.mp hk) (not_lt.mp hn)).ne'], map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hn))).symm

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_irreducible_map_of_relativelyAlgClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    {f : K[X]} (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    Irreducible (f.map (algebraMap K L)) := by
  refine ⟨fun hu ↦ hf_irred.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [Polynomial.isUnit_iff_degree_eq_zero] at hu ⊢
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap K L).injective] at hu
  · have hab_ne : a * b ≠ 0 := hab ▸ (hf_monic.map (algebraMap K L)).ne_zero
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab_ne; have hb0 : b ≠ 0 := right_ne_zero_of_mul hab_ne
    let a' : L[X] := Polynomial.C a.leadingCoeff⁻¹ * a
    let b' : L[X] := Polynomial.C b.leadingCoeff⁻¹ * b
    have hmonic : ∀ {x : L[X]}, x ≠ 0 → (Polynomial.C x.leadingCoeff⁻¹ * x).Monic := fun hx ↦ by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hx)]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, (hf_monic.map (algebraMap K L)).leadingCoeff]
    have hab' : f.map (algebraMap K L) = a' * b' := by
      calc f.map (algebraMap K L) = Polynomial.C (a.leadingCoeff * b.leadingCoeff)⁻¹ * (a * b) := by
            rw [hlead, inv_one, map_one, one_mul, hab]
        _ = a' * b' := by simp only [a', b', mul_inv, map_mul]; ring
    obtain ⟨a₀, ha₀⟩ := lem13_40_exists_map_eq_of_coeff_mem_range a' fun n ↦
      hrel _ (lem13_40_isIntegral_coeff_of_dvd_map hf_monic.ne_zero (hmonic ha0)
        ⟨b', hab'⟩ n).isAlgebraic
    obtain ⟨b₀, hb₀⟩ := lem13_40_exists_map_eq_of_coeff_mem_range b' fun n ↦
      hrel _ (lem13_40_isIntegral_coeff_of_dvd_map hf_monic.ne_zero (hmonic hb0)
        ⟨a', by rw [hab', mul_comm]⟩ n).isAlgebraic
    have hfab : f = a₀ * b₀ := Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
      (by rw [Polynomial.map_mul, ha₀, hb₀, hab'])
    have hunit : ∀ {x : L[X]} {x₀ : K[X]}, x ≠ 0 →
        x₀.map (algebraMap K L) = Polynomial.C x.leadingCoeff⁻¹ * x → IsUnit x₀ → IsUnit x :=
      fun {x x₀} hx0 hx hu ↦ by
        rw [show x = Polynomial.C x.leadingCoeff * (x₀.map (algebraMap K L)) by
          rw [hx, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hx0), map_one, one_mul]]
        exact (Polynomial.isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hx0))).mul
          (hu.map (Polynomial.mapRingHom (algebraMap K L)))
    exact (hf_irred.isUnit_or_isUnit hfab).imp (hunit ha0 ha₀) (hunit hb0 hb₀)

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_residue_algebraMap_comp {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [ValuativeExtension A B] [ValuativeExtension B C] [ValuativeExtension A C] :
    algebraMap 𝓀[A] 𝓀[C] = (algebraMap 𝓀[B] 𝓀[C]).comp (algebraMap 𝓀[A] 𝓀[B]) := by
  ext x; obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[C]) (IsLocalRing.residue 𝒪[A] a) =
    IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C])
      (IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B]) (IsLocalRing.residue 𝒪[A] a))
  simp [IsLocalRing.ResidueField.map_residue, ← IsScalarTower.algebraMap_apply 𝒪[A] 𝒪[B] 𝒪[C]]

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_exists_finrank_eq_pow_of_isPurelyInseparable {F E : Type*} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] [IsPurelyInseparable F E] (p : ℕ)
    [ExpChar F p] : ∃ n : ℕ, Module.finrank F E = p ^ n := by
  suffices h : ∀ d : ℕ, ∀ M : IntermediateField F E,
      Module.finrank M E = d → ∃ n : ℕ, d = p ^ n from
    h (Module.finrank F E) ⊥ <| Algebra.finrank_eq_of_equiv_equiv (botEquiv F E).toRingEquiv
      (RingEquiv.refl E) (by
        ext ⟨_, hy⟩; obtain ⟨c, rfl⟩ := mem_bot.mp hy
        change algebraMap F E ((botEquiv F E) (algebraMap F _ c)) = _
        rw [(botEquiv F E).commutes c]; rfl)
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd; by_cases hd1 : d ≤ 1
    · have : 0 < d := hd ▸ Module.finrank_pos; exact ⟨0, by rw [pow_zero]; omega⟩
    · have hne_top : M ≠ ⊤ := fun htop ↦ by
        subst htop
        have h1 : Module.finrank (⊤ : IntermediateField F E) E = 1 :=
          (Algebra.finrank_eq_of_equiv_equiv (topEquiv (F := F) (E := E)).toRingEquiv
            (RingEquiv.refl E) (by ext; rfl)).trans (Module.finrank_self E)
        omega
      obtain ⟨x, hx⟩ : ∃ x : E, x ∉ M := by
        by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have : ExpChar M p := expChar_of_injective_ringHom (algebraMap F M).injective p
      have : IsPurelyInseparable M E := (isPurelyInseparable_iff_pow_mem M p).mpr fun y ↦ by
        obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem F p y; exact ⟨m, algebraMap F M a, ha⟩
      let M' : IntermediateField M E := M⟮x⟯
      obtain ⟨k, _, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C M p x
      have hdegM' : Module.finrank M M' = p ^ k := by
        rw [adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral, hmin,
          Polynomial.natDegree_X_pow_sub_C]
      have hM'_gt : 1 < Module.finrank M M' := by
        by_contra hle
        have hbot := finrank_eq_one_iff.mp (le_antisymm (not_lt.mp hle) Module.finrank_pos)
        have hx_bot : x ∈ (⊥ : IntermediateField M E) := by
          rw [← hbot]
          exact mem_adjoin_simple_self M x
        obtain ⟨y, hy⟩ := mem_bot.mp hx_bot
        exact hx (by rw [← hy]; exact y.2)
      have hmul : Module.finrank M M' * Module.finrank M' E = d :=
        (Module.finrank_mul_finrank M M' E).trans hd
      have hlt : Module.finrank M' E < d := by nlinarith [Module.finrank_pos (R := M') (M := E)]
      obtain ⟨m, hm⟩ := ih (Module.finrank M' E) hlt (M'.restrictScalars F)
        (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl E) rfl)
      exact ⟨k + m, by rw [← hmul, hdegM', hm, pow_add]⟩

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_relativelyAlgClosed_of_common_basis
    {K L K₁' M : Type*} [Field K] [Field L] [Field K₁'] [Field M]
    [Algebra K L] [Algebra K K₁'] [Algebra K₁' M] [Algebra K M] [Algebra L M]
    [IsScalarTower K K₁' M] [IsScalarTower K L M]
    [FiniteDimensional K K₁'] [Algebra.IsSeparable K K₁'] [FiniteDimensional L M]
    (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    {d : ℕ} (b : Module.Basis (Fin d) K K₁') (bM : Module.Basis (Fin d) L M)
    (hb : ∀ i : Fin d, bM i = algebraMap K₁' M (b i)) :
    ∀ β : M, IsAlgebraic K₁' β → β ∈ Set.range (algebraMap K₁' M) := by
  have htrace (x : K₁') :
      Algebra.trace L M (algebraMap K₁' M x) = algebraMap K L (Algebra.trace K K₁' x) := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L bM,
      Algebra.trace_apply, LinearMap.trace_eq_matrix_trace K b,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply]
    change bM.repr (algebraMap K₁' M x * bM i) i = algebraMap K L (b.repr (x * b i) i)
    have hmul : algebraMap K₁' M x * bM i =
        ∑ k : Fin d, algebraMap K L (b.repr (x * b i) k) • bM k := by
      rw [hb i, ← map_mul]; conv_lhs => rw [← b.sum_repr (x * b i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K K₁' M,
        IsScalarTower.algebraMap_apply K L M, ← Algebra.smul_def, hb k]
    rw [hmul, map_sum, Finset.sum_apply']
    simp only [map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let bStar := b.traceDual
  intro β hβ
  have hβ_int : IsIntegral K β := by
    let E : IntermediateField K₁' M := K₁'⟮β⟯
    have : FiniteDimensional K₁' E := adjoin.finiteDimensional hβ.isIntegral
    have : FiniteDimensional K E := Module.Finite.trans K₁' E
    exact (IsIntegral.of_finite K (⟨β, mem_adjoin_simple_self K₁' β⟩ : E)).map
      (E.val.restrictScalars K)
  have hrepr_mem (i : Fin d) : bM.repr β i ∈ Set.range (algebraMap K L) := by
    let y : M := β * algebraMap K₁' M (bStar i)
    have hy_int : IsIntegral K y :=
      hβ_int.mul ((IsIntegral.of_finite K (bStar i)).map (IsScalarTower.toAlgHom K K₁' M))
    have hnext_int : IsIntegral K (minpoly L y).nextCoeff := by
      rw [Polynomial.nextCoeff]; split_ifs
      · exact isIntegral_zero
      · exact lem13_40_isIntegral_coeff_of_dvd_map (minpoly.ne_zero hy_int)
          (minpoly.monic (IsIntegral.of_finite L y))
          (minpoly.dvd L y (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])) _
    have htrace_int : IsIntegral K (Algebra.trace L M y) := by
      rw [trace_eq_finrank_mul_minpoly_nextCoeff L y, ← map_natCast (algebraMap K L)]
      exact isIntegral_algebraMap.mul hnext_int.neg
    have hcoeff : bM.repr β i = Algebra.trace L M y := by
      conv_rhs =>
        rw [show y = (∑ j : Fin d, bM.repr β j • bM j) * algebraMap K₁' M (bStar i) by
          rw [bM.sum_repr β]]
      rw [Finset.sum_mul, map_sum]
      have hterm (j : Fin d) :
          Algebra.trace L M ((bM.repr β j • bM j) * algebraMap K₁' M (bStar i)) =
            if j = i then bM.repr β j else 0 := by
        rw [smul_mul_assoc, map_smul, hb j, ← map_mul, htrace,
          Module.Basis.trace_mul_traceDual b j i, smul_eq_mul]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      simp
    exact hrel _ (hcoeff ▸ htrace_int.isAlgebraic)
  choose k hk using hrepr_mem
  refine ⟨∑ j : Fin d, k j • b j, ?_⟩
  rw [map_sum, ← bM.sum_repr β]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K K₁' M,
    IsScalarTower.algebraMap_apply K L M, hk j, ← Algebra.smul_def, hb j]

/-- Helper for Kuhlmann Lemma 13.40. -/
lemma lem13_40_mem_adjoin_of_isSeparable_of_pow_mem {k E : Type*} [Field k] [Field E]
    [Algebra k E] (p : ℕ) [ExpChar E p] {F : IntermediateField k E} {γ : E}
    (hsep : IsSeparable k γ) {r : ℕ} (hpow : γ ^ (p ^ r) ∈ F) : γ ∈ F := by
  have : ExpChar F p := by
    cases ‹ExpChar E p› with
    | zero =>
      have : CharZero F := ⟨fun a b h ↦ by
        have hE : (a : E) = (b : E) := by
          simpa only [map_natCast] using congrArg (algebraMap F E) h
        exact CharZero.cast_injective hE⟩
      exact .zero
    | prime hp =>
      have : CharP F p := ⟨fun x ↦ by
        rw [← (algebraMap F E).injective.eq_iff, map_natCast, map_zero,
          CharP.cast_eq_zero_iff E p]⟩
      exact .prime hp
  have hpc : F⟮γ⟯ ≤ perfectClosure F E := adjoin_simple_le_iff.mpr <|
    (mem_perfectClosure_iff_pow_mem p).mpr ⟨r, ⟨γ ^ (p ^ r), hpow⟩, rfl⟩
  have : IsPurelyInseparable F F⟮γ⟯ := (isPurelyInseparable_iff_pow_mem F p).mpr fun x ↦ by
    obtain ⟨n, c, hc⟩ := (mem_perfectClosure_iff_pow_mem p).mp (hpc x.2)
    exact ⟨n, c, Subtype.ext hc⟩
  have hsep' : IsSeparable F (⟨γ, mem_adjoin_simple_self F γ⟩ : F⟮γ⟯) := by
    rw [IsSeparable, ← minpoly.algHom_eq F⟮γ⟯.val F⟮γ⟯.val.injective]
    exact IsSeparable.tower_top F hsep
  obtain ⟨c, hc⟩ :=
    IsPurelyInseparable.inseparable F (⟨γ, mem_adjoin_simple_self F γ⟩ : F⟮γ⟯) hsep'
  have hval : (c : E) = γ := congrArg Subtype.val hc
  exact by rw [← hval]; exact c.2


/-- Residue-field diamond step for Kuhlmann Lemma 13.40: if `kM / kL` is finite separable of
degree `p^m`, `kM / kK₁'` is algebraic with `separableClosure kK₁' kM = ⊥`, and
`[kK₁' : kK] ≤ p^m`, then `[kK₁' : kK] = p^m` and `kK₁' / kK` is separable. -/
theorem lem13_40_residue_separable_and_finrank
    {kK kL kK₁' kM : Type*} [Field kK] [Field kL] [Field kK₁'] [Field kM]
    [Algebra kK kL] [Algebra kK kK₁'] [Algebra kL kM] [Algebra kK₁' kM] [Algebra kK kM]
    [IsScalarTower kK kL kM] [IsScalarTower kK kK₁' kM]
    [FiniteDimensional kL kM] [FiniteDimensional kK kK₁']
    [Algebra.IsAlgebraic kK kL] [Algebra.IsSeparable kL kM]
    (p : ℕ) [Fact p.Prime] [ExpChar kK p] (m : ℕ)
    (hsep_res : separableClosure kK₁' kM = ⊥)
    (hfin_LM : Module.finrank kL kM = p ^ m)
    (hfin_le : Module.finrank kK kK₁' ≤ p ^ m) :
    Module.finrank kK kK₁' = p ^ m ∧ Algebra.IsSeparable kK kK₁' := by
  have : Algebra.IsAlgebraic kK kM := Algebra.IsAlgebraic.trans kK kL kM
  have : Algebra.IsAlgebraic kK₁' kM := Algebra.IsAlgebraic.tower_top (K := kK) kK₁'
  have : ExpChar kM p := expChar_of_injective_ringHom (algebraMap kK kM).injective p
  have : ExpChar kK₁' p := expChar_of_injective_ringHom (algebraMap kK kK₁').injective p
  have : ExpChar (separableClosure kK₁' kM) p :=
    expChar_of_injective_ringHom (algebraMap kK₁' _).injective p
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element kL kM
  obtain ⟨r, a, ha⟩ := IsPurelyInseparable.pow_mem (separableClosure kK₁' kM) p γ
  have ha_bot : (a : kM) ∈ (⊥ : IntermediateField kK₁' kM) := by rw [← hsep_res]; exact a.2
  obtain ⟨γ₀, hγ₀⟩ := mem_bot.mp ha_bot
  let γ' : kM := γ ^ (p ^ r)
  have hγ₀_eq : algebraMap kK₁' kM γ₀ = γ' := hγ₀.trans ha
  have hγ'_top : kL⟮γ'⟯ = ⊤ := eq_top_iff.mpr <| hγ ▸ adjoin_simple_le_iff.mpr
    (lem13_40_mem_adjoin_of_isSeparable_of_pow_mem p (Algebra.IsSeparable.isSeparable kL γ)
      (mem_adjoin_simple_self kL γ'))
  have hγ'_int : IsIntegral kL γ' := IsIntegral.of_finite kL γ'
  have hdeg_γ' : (minpoly kL γ').natDegree = p ^ m := by
    rw [← adjoin.finrank hγ'_int, hγ'_top, topEquiv.toLinearEquiv.finrank_eq, hfin_LM]
  have hγ₀_int : IsIntegral kK γ₀ := IsIntegral.of_finite kK γ₀
  let g₀ : kK[X] := minpoly kK γ₀
  have hg₀_dvd : minpoly kL γ' ∣ g₀.map (algebraMap kK kL) := minpoly.dvd kL γ' <| by
    rw [Polynomial.aeval_map_algebraMap, ← hγ₀_eq, Polynomial.aeval_algebraMap_apply,
      minpoly.aeval, map_zero]
  have hg₀_map_monic := (minpoly.monic hγ₀_int).map (algebraMap kK kL)
  have hdeg_le₁ : p ^ m ≤ g₀.natDegree := by
    rw [← hdeg_γ', ← Polynomial.natDegree_map_eq_of_injective (algebraMap kK kL).injective]
    exact Polynomial.natDegree_le_of_dvd hg₀_dvd hg₀_map_monic.ne_zero
  have hdeg_le₂ : g₀.natDegree ≤ Module.finrank kK kK₁' := by
    rw [← adjoin.finrank hγ₀_int]; exact Submodule.finrank_le (kK⟮γ₀⟯).toSubmodule
  have hg₀_deg : g₀.natDegree = p ^ m := by omega
  have hfin_K₁' : Module.finrank kK kK₁' = p ^ m := by omega
  have hγ₀_top : kK⟮γ₀⟯ = ⊤ := eq_top_iff.mpr fun y _ ↦ show y ∈ (kK⟮γ₀⟯).toSubmodule by
    rw [Submodule.eq_top_of_finrank_eq (show Module.finrank kK (kK⟮γ₀⟯).toSubmodule =
      Module.finrank kK kK₁' by
        change Module.finrank kK kK⟮γ₀⟯ = _
        rw [adjoin.finrank hγ₀_int, hg₀_deg, ← hfin_K₁'])]; trivial
  have hg₀_eq : g₀.map (algebraMap kK kL) = minpoly kL γ' := by
    obtain ⟨q, hq⟩ := hg₀_dvd
    have hq0 : q ≠ 0 := fun h0 ↦ hg₀_map_monic.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap kK kL).injective,
        Polynomial.natDegree_mul (minpoly.monic hγ'_int).ne_zero hq0, hg₀_deg, hdeg_γ'] at h1
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hq
      rw [hg₀_map_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic hγ'_int).leadingCoeff, one_mul] at h1; exact h1.symm
    rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
      show q.coeff 0 = q.leadingCoeff by rw [Polynomial.leadingCoeff, hq_deg], hq_lc, map_one,
      mul_one]
  refine ⟨hfin_K₁', (separableClosure.eq_top_iff kK kK₁').mp <|
    eq_top_iff.mpr (hγ₀_top ▸ adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr <|
      (Polynomial.separable_map (algebraMap kK kL)).mp
        (hg₀_eq.symm ▸ Algebra.IsSeparable.isSeparable kL γ')))⟩

end ValuativeRel

end
