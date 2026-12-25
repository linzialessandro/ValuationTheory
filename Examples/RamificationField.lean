/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import ValuationTheory.Defect.ResidueCharZero
import ValuationTheory.Ramification.AbsoluteImmediate
import ValuationTheory.Ramification.AbsoluteIntersectionRamification
import ValuationTheory.Ramification.Characters
import ValuationTheory.Ramification.RamificationSynopsis
import ValuationTheory.Ramification.RamificationTower
import ValuationTheory.Ramification.RestrictNormal

/-!
# Examples of the ramification field (Stage 7B, Kuhlmann §7.5)

Worked checks exercising Stage 7B (`ValuationTheory.Ramification.*`):

* Trivial extension `K / K`: `G^r = ⊥` and `V = ⊤`.
* Residue characteristic zero (`[CharZero 𝓀[K]]`): `G^r = ⊥` and `V = separableClosure K L`.
* Generic instantiations of every landed §7.5 theorem:
  Lemma 7.15, Theorem 7.16, Corollary 7.17, Lemma 7.18, Theorem 7.19, Lemma 7.20,
  Corollaries 7.21–7.22, Lemma 7.24, Corollary 7.25, and Lemma 7.26.
-/

open scoped ValuativeRel

-- Trivial extension `K / K`: `G^r = ⊥` and `V = ⊤`.
example (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeRel.ramificationGroup K (L := K) = ⊥ ∧
      ValuativeRel.ramificationField K (L := K) = ⊤ := by
  have htriv : ∀ σ : K ≃ₐ[K] K, σ = 1 := fun σ ↦ by
    ext x
    simpa using σ.commutes x
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro σ _
    exact Subgroup.mem_bot.mpr (htriv σ)
  · rw [eq_top_iff]
    intro x _
    rw [ValuativeRel.ramificationField, ValuationSubring.mem_ramificationField_iff]
    refine ⟨fun σ _ ↦ by rw [htriv σ]; rfl, Algebra.IsSeparable.isSeparable K x⟩

-- Residue characteristic zero: `G^r = ⊥` and `V = ⊤` (Theorem 7.16, p = 1).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero 𝓀[K]] :
    ValuativeRel.ramificationGroup K (L := L) = ⊥ ∧
      ValuativeRel.ramificationField K (L := L) = ⊤ :=
  ⟨ValuativeExtension.ramificationGroup_eq_bot_of_charZero (K := K) (L := L),
    ValuativeExtension.ramificationField_eq_top_of_charZero (K := K) (L := L)⟩

-- Lemma 7.15: value group quotient of a pro-`p` Galois or purely inseparable extension is a
-- `p`-group.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {p : ℕ} (hp : ValuativeRel.IsProPGroup p (L ≃ₐ[K] L)) :
    IsPGroup p ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K L) :=
  ValuativeExtension.isPGroup_valueGroupQuotient_of_isProPGroup hp

example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsPGroup (ringExpChar 𝓀[K]) ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K L) :=
  ValuativeExtension.isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar

-- Theorem 7.16: `G^r` is a pro-`p`-group, `vL / vV` is a `p`-group, `𝓀[L] / 𝓀[V]` is purely
-- inseparable, and in the finite case `[L : V]` is a power of `p`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ValuativeRel.IsProPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) :=
  ValuativeExtension.isProPGroup_ramificationGroup (K := K) (L := L)

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) ∧
      ∃ n : ℕ, Module.finrank (ValuativeRel.ramificationField K (L := L)) L =
        (ringExpChar 𝓀[K]) ^ n :=
  ⟨ValuativeExtension.isPGroup_ramificationGroup (K := K) (L := L),
    ValuativeExtension.exists_finrank_ramificationField_eq_pow (K := K) (L := L)⟩

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ _
    IsPGroup (ringExpChar 𝓀[K])
        ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
          ValuativeExtension.valueGroupSubgroup
            (ValuativeRel.ramificationField K (L := L)) L) ∧
      IsPurelyInseparable 𝓀[ValuativeRel.ramificationField K (L := L)] 𝓀[L] :=
  ⟨ValuativeExtension.isPGroup_valueGroupQuotient_ramificationField (K := K) (L := L),
    ValuativeExtension.isPurelyInseparable_residueField_ramificationField (K := K) (L := L)⟩

-- Corollary 7.17: finite subextension `K₁ / K₀` above `V` decomposes into degree-`p` steps.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [Fact (ringExpChar 𝓀[K]).Prime]
    (K₀ K₁ : IntermediateField K L)
    (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀) (h01 : K₀ ≤ K₁)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    ∃ (n : ℕ) (F : Fin (n + 1) → IntermediateField K L),
      (∀ i : Fin n, F i.castSucc ≤ F i.succ) ∧ F 0 = K₀ ∧ F (Fin.last n) = K₁ := by
  obtain ⟨n, F, hle, h0, hn, _⟩ :=
    ValuativeExtension.exists_tower_normal_finrank_eq_residueExpChar K₀ K₁ hVK₀ h01
  exact ⟨n, F, hle, h0, hn⟩

-- Lemma 7.18: `G^r` is the unique `p`-Sylow subgroup of `G^i` (finite case) and contains every
-- closed pro-`p` subgroup of `G^i` (general case).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [Fact (ringExpChar 𝓀[K]).Prime]
    (P : Sylow (ringExpChar 𝓀[K]) (ValuativeRel.inertiaGroup K (L := L))) :
    (P : Subgroup (ValuativeRel.inertiaGroup K (L := L))) =
      (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
        (ValuativeRel.inertiaGroup K (L := L)) :=
  ValuativeExtension.sylow_eq_ramificationGroup_of_finite (K := K) (L := L) P

-- Theorem 7.19: `V / T` is an abelian pro-`p'` Galois extension, `𝓀[V] = 𝓀[T]`,
-- `Gal(V/T) ≃* Hom(vV / vT, 𝓀[T]ˣ)`, and `vV` is the `p'`-divisible closure of `vK` in `vL`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsMulCommutative
        (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
          ≃ₐ[ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) ∧
      ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
        (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
          ≃ₐ[ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
  ⟨ValuativeExtension.isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L),
    ValuativeExtension.isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)⟩

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      ValuativeExtension.valuativeExtension_extendScalars _
    Function.Surjective (algebraMap 𝓀[ValuativeRel.inertiaField K (L := L)]
        𝓀[IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))]) ∧
      ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K])
        (ValuativeExtension.valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
          (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) :=
  ⟨ValuativeExtension.residueField_ramificationField_surjective (K := K) (L := L),
    ValuativeExtension.isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField
      (K := K) (L := L)⟩

-- Lemma 7.20: restriction of `G^r` and `V` to a normal intermediate field `E`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]
    (E : IntermediateField K L) [Normal K E] :
    ValuativeRel.ramificationField K (L := L) ⊓ E =
      IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); ValuativeRel.ramificationField K (L := E)) :=
  ValuativeRel.ramificationField_inf_eq_lift E

-- Corollaries 7.21–7.22: every finite subextension `K₁ / K₀` inside `V` is defectless.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (K₀ K₁ : IntermediateField K L) (h01 : K₀ ≤ K₁)
    (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)]
    [Normal K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) :=
  ValuativeExtension.isDefectlessIn_of_le_ramificationField h01 hK₁V

-- Lemma 7.24 and Corollary 7.25: injectivity of `(7.15)` and faithfulness of the pairing.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    Function.Injective (ValuativeExtension.ramificationPairingLeftHom (K := K) (L := L)) :=
  ValuativeExtension.ramificationPairingLeftHom_injective (K := K) (L := L)

-- Lemma 7.26: base-change inclusions for `G^d`, `G^i`, `G^r` and `Z`, `T`, `V`.
example (K L' : Type*) [Field K] [Field L'] [Algebra K L'] [ValuativeRel L']
    (K' L : IntermediateField K L') [Normal K L] [Normal K' L'] :
    let L_over := IntermediateField.extendScalars
      (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
    (IntermediateField.lift (letI := ValuativeRel.comap (algebraMap L_over L')
      ValuativeRel.ramificationField (L ⊓ K' : IntermediateField K L')
        (L := L_over))).restrictScalars K ≤
      (ValuativeRel.ramificationField K' (L := L')).restrictScalars K ⊓ L :=
  ValuativeRel.lift_ramificationField_le_restrictScalars_inf K' L

-- §7.7 Theorem 7.27: `K^i / K` and `K^r / K` are Galois, `vK^i = vK`, `𝓀[K^i]` is separably
-- closed, `vK^r` is the `p'`-divisible hull of `vK`, and `K^sep / K^r` is a `p`-extension.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K] :
    IsGalois K (ValuativeRel.absoluteInertiaField K) ∧
      IsGalois K (ValuativeRel.absoluteRamificationField K) ∧
      ValuativeRel.IsProPGroup (ringExpChar 𝓀[K])
        (separableClosure (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) ≃ₐ[
            ValuativeRel.absoluteRamificationField K]
          separableClosure (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K)) :=
  ⟨inferInstance, inferInstance,
    ValuativeExtension.isProPGroup_gal_separableClosure_over_absoluteRamificationField K⟩

-- §7.7 Lemma 7.28: `L^i = L ⊔ K^i` and `L^r = L ⊔ K^r` for algebraic `L / K`.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    (ValuativeRel.inertiaField L (L := AlgebraicClosure K)).restrictScalars K =
      L ⊔ ValuativeRel.absoluteInertiaField K ∧
    (ValuativeRel.ramificationField L (L := AlgebraicClosure K)).restrictScalars K =
      L ⊔ ValuativeRel.absoluteRamificationField K :=
  ⟨ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L,
    ValuativeRel.ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L⟩

-- §7.7 Lemma 7.29: finite subextensions `K₀ ≤ K₁ ≤ K^r` are defectless with `[K₁ : K₀] = e * f`
-- and `Nat.Coprime e p`.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]
    (K₀ K₁ : IntermediateField K (AlgebraicClosure K))
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars h01) (AlgebraicClosure K))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      ValuativeExtension.valuativeExtension_extendScalars h01
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) ∧
      Nat.Coprime (ValuativeExtension.ramificationIdx K₀ (IntermediateField.extendScalars h01))
        (ringExpChar 𝓀[K]) :=
  ⟨ValuativeExtension.isDefectlessIn_of_le_absoluteRamificationField h01 hK₁,
    ValuativeExtension.coprime_ramificationIdx_of_le_absoluteRamificationField h01 hK₁⟩

-- §7.7 Lemma 7.30: for an immediate extension `L / K` of henselian fields, `L^i = L.K^i` and
-- `L^r = L.K^r`.
example (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [ValuativeRel.IsHenselian K] [ValuativeRel.IsHenselian L]
    (himm : ValuativeExtension.IsImmediate K L)
    (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    ValuativeRel.absoluteInertiaField L =
      IntermediateField.adjoin L
        (φ '' (ValuativeRel.absoluteInertiaField K : Set (AlgebraicClosure K))) ∧
    ValuativeRel.absoluteRamificationField L =
      IntermediateField.adjoin L
        (φ '' (ValuativeRel.absoluteRamificationField K : Set (AlgebraicClosure K))) :=
  ⟨ValuativeExtension.absoluteInertiaField_eq_adjoin_of_isImmediate himm φ hφ,
    ValuativeExtension.absoluteRamificationField_eq_adjoin_of_isImmediate himm φ hφ⟩

-- §7.7 Lemma 7.31: for normal `L / K`, `(L / K)^i = L ∩ K^i` and `(L / K)^r = L ∩ K^r`.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    ValuativeRel.absoluteInertiaField K ⊓ L =
        IntermediateField.lift (ValuativeRel.inertiaField K (L := L)) ∧
      ValuativeRel.absoluteRamificationField K ⊓ L =
        IntermediateField.lift (ValuativeRel.ramificationField K (L := L)) :=
  ⟨ValuativeRel.absoluteInertiaField_inf_eq_lift L,
    ValuativeRel.absoluteRamificationField_inf_eq_lift L⟩

-- §7.7 Lemma 7.32(a): `v(L ∩ K^i) = vK`, `𝓀[L ∩ K^i] = (𝓀[L] / 𝓀[K])^sep`, and in the finite
-- case `[L ∩ K^i : K] = Field.finSepDegree 𝓀[K] 𝓀[L]`.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    haveI : ValuativeExtension K L := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact ValuativeExtension.valuativeExtension_of_intermediateField L
    Module.finrank K
        (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K)) =
      Field.finSepDegree 𝓀[K] 𝓀[L] :=
  ValuativeExtension.finrank_inf_absoluteInertiaField_eq_finSepDegree L

-- §7.7 Lemma 7.32(b): `𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]`, `v(L ∩ K^r)` is the `p'`-divisible hull of `vK`
-- in `vL`, and in the finite case `[L ∩ K^r : L ∩ K^i] = e₀`.
example (K : Type*) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    {μ e₀ : ℕ}
    (he :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      haveI : ValuativeExtension K L := by
        have := ValuativeRel.absoluteValuativeExtension K
        exact ValuativeExtension.valuativeExtension_of_intermediateField L
      ValuativeExtension.ramificationIdx K L = (ringExpChar 𝓀[K]) ^ μ * e₀)
    (hcop : Nat.Coprime e₀ (ringExpChar 𝓀[K])) :
    Module.finrank
        (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars
          (inf_le_inf_left L
            (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))) = e₀ :=
  ValuativeExtension.finrank_inf_absoluteRamificationField_over_inertia_eq L he hcop

-- Stage 6B (Kuhlmann, Lemma 11.17): Lemma of Ostrowski (henselian Type-level and general defect
-- forms, plus integrality of the defect).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [ValuativeRel.IsHenselian K] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ValuativeExtension.ramificationIdx K L *
        ValuativeExtension.inertiaDeg K L :=
  ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian

example (K : Type*) [Field K] [ValuativeRel K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : ValuativeRel.extensions K L) :
    (∃ n : ℕ, ValuativeRel.defect L v = (ringExpChar 𝓀[K] : ℚ) ^ n) ∧
      (∃ d : ℕ, ValuativeRel.defect L v = d) :=
  ⟨ValuativeRel.exists_defect_eq_pow L v, ValuativeRel.exists_defect_eq_natCast L v⟩

-- Stage 6B (Kuhlmann, Corollaries 11.18–11.20).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ValuativeExtension.ramificationIdx K L *
        ValuativeExtension.inertiaDeg K L * Nat.card (ValuativeRel.extensions K L) :=
  ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal

example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [ValuativeRel.IsHenselian K]
    (himm : ValuativeExtension.IsImmediate K L) :
    ∃ n : ℕ, Module.finrank K L = ringExpChar 𝓀[K] ^ n :=
  ValuativeExtension.exists_finrank_eq_pow_of_isImmediate_of_isHenselian himm

example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (hp : (Module.finrank K L).Prime) (hni : ¬ ValuativeExtension.IsImmediate K L) :
    ValuativeRel.IsDefectlessIn K L ∧ Subsingleton (ValuativeRel.extensions K L) :=
  ValuativeRel.isDefectlessIn_and_subsingleton_of_prime_finrank_of_not_isImmediate_of_normal hp hni

-- Stage 6B (Kuhlmann, Theorem 11.23): residue characteristic zero implies defectless.
example (K : Type*) [Field K] [ValuativeRel K] [CharZero 𝓀[K]] :
    ValuativeRel.IsDefectless K :=
  ValuativeRel.IsDefectless.of_charZero_residueField K

example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [ValuativeRel.IsHenselian K]
    [CharZero 𝓀[K]] :
    ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L =
      Module.finrank K L :=
  ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian
