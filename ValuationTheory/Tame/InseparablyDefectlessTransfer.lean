/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.HenselizationDefectless
public import ValuationTheory.Defect.ShiftingDefectless
public import ValuationTheory.Ramification.AbsoluteProps
public import ValuationTheory.Tame.AlgebraicClosureFrobenius
public import ValuationTheory.Tame.FieldComplements
public import ValuationTheory.Tame.InseparablyDefectless

/-!
# Transfer lemmas for inseparably defectless fields (Kuhlmann, §11 & §13)

Formalizes the inseparably defectless variants of **Kuhlmann, Corollary 11.9**,
**Theorem 11.12**, and **Theorem 11.79 / Lemma 13.4**, together with valuation-preserving
ring equivalence invariance and perfect-hull splitting over separable extensions.
-/

@[expose] public section

open IntermediateField ValuativeExtension ValuativeRel
open scoped ValuativeRel

universe u v

namespace ValuativeRel

/-- Helper for Kuhlmann Corollary 11.9. -/
def subRingEquiv {Ω A B : Type*} [Ring Ω] [SetLike A Ω] [SetLike B Ω]
    [SubringClass A Ω] [SubringClass B Ω] {S : A} {T : B}
    (h1 : ∀ x ∈ S, x ∈ T) (h2 : ∀ x ∈ T, x ∈ S) : S ≃+* T :=
  ⟨⟨fun x ↦ ⟨x.1, h1 x.1 x.2⟩, fun y ↦ ⟨y.1, h2 y.1 y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Helper for Kuhlmann Corollary 11.9. -/
theorem exists_algEquiv_pi {F M Ω : Type*} [Field F] [Field M] [Field Ω]
    [Algebra F M] [Algebra F Ω] [IsAlgClosed Ω] [FiniteDimensional F M]
    [IsPurelyInseparable F M] :
    ∃ M' : IntermediateField F Ω,
      FiniteDimensional F M' ∧ IsPurelyInseparable F M' ∧ Nonempty (M ≃ₐ[F] M') := by
  have : Module.IsTorsionFree F M := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  let φ : M →ₐ[F] Ω := IsAlgClosed.lift
  let E : IntermediateField F Ω := φ.fieldRange
  let e : M ≃ₐ[F] E := AlgEquiv.ofInjectiveField φ
  exact ⟨E, e.toLinearEquiv.finiteDimensional,
    (isPurelyInseparable_iff_pow_mem F (ringExpChar F)).mpr fun x ↦
      let ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem F (ringExpChar F) (e.symm x)
      ⟨n, y, e.symm.injective (by rw [e.symm.commutes, map_pow]; exact hy)⟩, ⟨e⟩⟩

/-- Helper for Kuhlmann Corollary 11.9. -/
theorem comap_algEquiv_eq_of_isHenselian {F A B : Type*} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B] [Algebra.IsAlgebraic F A] [ValuativeRel F] [IsHenselian F]
    [wA : ValuativeRel A] [ValuativeRel B] [hFA : ValuativeExtension F A] [ValuativeExtension F B]
    (e : A ≃ₐ[F] B) : ValuativeRel.comap e.toRingHom = wA := by
  have : Subsingleton (extensions F A) := IsHenselian.subsingleton_extensions
  let v : extensions F A := ⟨ValuativeRel.comap e.toRingHom,
    @ValuativeExtension.mk F A _ _ _ (ValuativeRel.comap e.toRingHom) _ fun a b ↦ by
      rw [@comap_vle_iff A B _ _ _ e.toRingHom]
      change e (algebraMap F A a) ≤ᵥ e (algebraMap F A b) ↔ a ≤ᵥ b
      rw [e.commutes, e.commutes, vle_iff_vle]⟩
  exact congrArg Subtype.val (Subsingleton.elim v ⟨wA, hFA⟩)

/-- Helper for Kuhlmann Corollary 11.9. -/
theorem ramIdx_inertiaDeg_eq_of_isHenselian {F A B : Type*} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B] [Algebra.IsAlgebraic F B] [ValuativeRel F] [IsHenselian F]
    [wA : ValuativeRel A] [wB : ValuativeRel B] [hFA : ValuativeExtension F A]
    [hFB : ValuativeExtension F B] (e : A ≃ₐ[F] B) :
    ramificationIdx F A = ramificationIdx F B ∧ inertiaDeg F A = inertiaDeg F B :=
  have he := comap_algEquiv_eq_of_isHenselian (F := F) e.symm
  ⟨(ramificationIdx_eq_of_algEquiv e.symm he).symm, (inertiaDeg_eq_of_algEquiv e.symm he).symm⟩

private noncomputable def invFrobPow {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ℕ → AlgebraicClosure K ≃+* AlgebraicClosure K
  | 0 => RingEquiv.refl _
  | n + 1 => (invFrobPow n).trans (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm

private theorem invFrobPow_pow {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∀ (n : ℕ) (z : AlgebraicClosure K), invFrobPow (K := K) (p := p) n (z ^ p ^ n) = z
  | 0, z => by simp [invFrobPow]
  | n + 1, z => by
    change (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm (invFrobPow n _) = z
    rw [pow_succ', pow_mul, invFrobPow_pow n (z ^ p)]
    exact (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm_apply_apply z

private theorem isPI_iff_le_bot {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (E : IntermediateField K (AlgebraicClosure K)) :
    IsPurelyInseparable K E ↔
      E ≤ perfectHull (⊥ : IntermediateField K (AlgebraicClosure K)) := by
  have : ExpChar K p := .prime hp.out
  have hq : ringExpChar K = p := ringExpChar.eq K p
  exact ⟨fun hE x hx ↦
      let ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p (⟨x, hx⟩ : E)
      mem_perfectHull_iff.mpr
        ⟨n, hq ▸ IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩⟩,
    fun hE ↦ (isPurelyInseparable_iff_pow_mem K p).mpr fun x ↦
      let ⟨n, hxn⟩ := mem_perfectHull_iff.mp (hE x.2)
      let ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hq ▸ hxn)
      ⟨n, c, Subtype.ext hc⟩⟩

private theorem isPI_iff_le_hull {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (F : IntermediateField K (AlgebraicClosure K)) (M : IntermediateField F (AlgebraicClosure K)) :
    IsPurelyInseparable F M ↔ M.restrictScalars K ≤ perfectHull F := by
  have : ExpChar K p := .prime hp.out
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  refine ⟨fun hM x hx ↦ ?_, fun hM ↦ (isPurelyInseparable_iff_pow_mem F p).mpr fun x ↦
      let ⟨n, hxn⟩ := mem_perfectHull_iff.mp (hM x.2)
      ⟨n, ⟨x.1 ^ p ^ n, hq ▸ hxn⟩, Subtype.ext rfl⟩⟩
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem F p (⟨x, hx⟩ : M)
  refine mem_perfectHull_iff.mpr ⟨n, ?_⟩
  rw [hq]
  have h : (y : AlgebraicClosure K) = x ^ p ^ n := congrArg Subtype.val hy
  rw [← h]
  exact y.2

private theorem isDefectlessIn_of_isPurelyInseparable_tower {K : Type u} {L : Type v} {M : Type*}
    [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M] [ValuativeRel K]
    [wL : ValuativeRel L] [hKL : ValuativeExtension K L] [FiniteDimensional K L]
    [IsPurelyInseparable K L] [FiniteDimensional L M] [IsPurelyInseparable L M]
    (hK : IsInseparablyDefectless K) : IsDefectlessIn L M := by
  have : ExpChar L (ringExpChar K) := expChar_of_injective_algebraMap (algebraMap K L).injective _
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K M := .trans K L M
  have : IsPurelyInseparable K M :=
    (isPurelyInseparable_iff_pow_mem K (ringExpChar K)).mpr fun x ↦
      let ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem L (ringExpChar K) x
      let ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) y
      ⟨m + n, z, by rw [pow_add, pow_mul, ← hy, ← map_pow, ← hz]; rfl⟩
  exact IsDefectlessIn.tower_top K L M hK.isDefectlessIn ⟨wL, hKL⟩

/-- **Kuhlmann, Corollary 11.9** (inseparably defectless variant): every finite purely inseparable
extension of an inseparably defectless valued field is inseparably defectless. -/
theorem IsInseparablyDefectless.of_isPurelyInseparable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [ValuativeRel K] [wL : ValuativeRel L]
    [hKL : ValuativeExtension K L] [FiniteDimensional K L] [IsPurelyInseparable K L]
    (hK : IsInseparablyDefectless K) : IsInseparablyDefectless L := fun M _ _ ↦
  isDefectlessIn_of_isPurelyInseparable_tower (K := K) (L := L) (M := M) hK

/-- Backward transfer of `IsInseparablyDefectless` along a valuation-preserving ring equivalence
(Kuhlmann, §11.2, §14.2). -/
theorem IsInseparablyDefectless.of_ringEquiv {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [wL : ValuativeRel L] (hL : IsInseparablyDefectless L) (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) : IsInseparablyDefectless K := by
  let : Algebra L K := e.symm.toRingHom.toAlgebra
  have : ValuativeExtension L K := ⟨fun a b ↦ by
    change e.symm a ≤ᵥ e.symm b ↔ a ≤ᵥ b
    rw [← he, @comap_vle_iff K L _ _ wL, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      e.apply_symm_apply, e.apply_symm_apply]⟩
  let eLin : L ≃ₗ[L] K :=
    { toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := map_add e.symm
      map_smul' := fun c x ↦ map_mul e.symm c x }
  have : FiniteDimensional L K := eLin.finiteDimensional
  have : IsPurelyInseparable L K := (isPurelyInseparable_iff_pow_mem L (ringExpChar L)).mpr
    fun x ↦ ⟨0, e x, by rw [pow_zero, pow_one]; exact e.symm_apply_apply x⟩
  exact hL.of_isPurelyInseparable

/-- Valuation-preserving ring equivalences preserve `IsInseparablyDefectless` (Kuhlmann, §11.2). -/
theorem isInseparablyDefectless_congr_ringEquiv {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [wL : ValuativeRel L] (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) :
    IsInseparablyDefectless K ↔ IsInseparablyDefectless L :=
  ⟨fun hK ↦ hK.of_ringEquiv e.symm (by
    ext x y
    rw [@comap_vle_iff L K _ _ wK, ← he, @comap_vle_iff K L _ _ wL]
    change wL.vle (e (e.symm x)) (e (e.symm y)) ↔ _
    rw [e.apply_symm_apply, e.apply_symm_apply]),
   fun hL ↦ hL.of_ringEquiv e he⟩

/-- Helper for Kuhlmann Corollary 11.9. -/
theorem isInsep_comap_congr {Ω A B : Type*} [Field Ω] [ValuativeRel Ω] [Field A] [Field B]
    (f : A →+* Ω) (g : B →+* Ω) (e : A ≃+* B) (he : ∀ x, g (e x) = f x) :
    (letI := ValuativeRel.comap f; IsInseparablyDefectless A) ↔
      (letI := ValuativeRel.comap g; IsInseparablyDefectless B) := by
  let := ValuativeRel.comap f
  let := ValuativeRel.comap g
  exact isInseparablyDefectless_congr_ringEquiv e (by
    ext x y
    rw [@comap_vle_iff A B _ _ (ValuativeRel.comap g), comap_vle_iff, comap_vle_iff]
    change g (e x) ≤ᵥ g (e y) ↔ f x ≤ᵥ f y
    rw [he, he])

section OverAlgClosure

variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K

/-- For separable `F / K` in char `p > 0`, `perfectHull F = perfectHull ⊥ ⊔ F`.
(Kuhlmann, Corollary 11.9) -/
theorem perfectHull_eq_perfectHull_bot_sup_of_isSeparable {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (F : IntermediateField K K̃) [Algebra.IsSeparable K F] :
    perfectHull F = perfectHull (⊥ : IntermediateField K K̃) ⊔ F := by
  have : ExpChar K p := .prime hp.out
  have hq : ringExpChar K = p := ringExpChar.eq K p
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (perfectHull_mono bot_le) (le_perfectHull F))
  obtain ⟨n, hxn⟩ := mem_perfectHull_iff.mp hx
  rw [hq] at hxn
  set y : K̃ := x ^ p ^ n
  let S : IntermediateField K K̃ := K⟮y ^ p ^ n⟯
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  have hy_sepK : IsSeparable K y := by
    change (minpoly K (F.val ⟨y, hxn⟩)).Separable
    rw [minpoly.algHom_eq F.val Subtype.val_injective ⟨y, hxn⟩]
    exact Algebra.IsSeparable.isSeparable K (⟨y, hxn⟩ : F)
  have hy_bot : y ∈ (⊥ : IntermediateField S K̃) :=
    separableClosure_inf_perfectClosure S K̃ ▸
      ⟨mem_separableClosure_iff.mpr (hy_sepK.tower_top S),
        (mem_perfectClosure_iff_pow_mem p).mpr
          ⟨n, ⟨y ^ p ^ n, mem_adjoin_simple_self K _⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hy_bot
  let f := invFrobPow (K := K) (p := p) n
  let T : IntermediateField K K̃ := perfectHull ⊥ ⊔ F
  let P : IntermediateField K K̃ :=
    { T.toSubfield.comap f.toRingHom with
      algebraMap_mem' := fun c ↦ (le_sup_left : perfectHull ⊥ ≤ T) <| mem_perfectHull_iff.mpr
        ⟨n, by
          rw [hq]
          change f (algebraMap K K̃ c) ^ p ^ n ∈ (⊥ : IntermediateField K K̃)
          rw [f.injective (invFrobPow_pow n (f (algebraMap K K̃ c)))]
          exact IntermediateField.mem_bot.mpr ⟨c, rfl⟩⟩ }
  have hyS : y ∈ S := by
    have hz' : (z : K̃) = y := hz
    rw [← hz']
    exact z.2
  have hSP : S ≤ P := adjoin_simple_le_iff.mpr ((le_sup_right : F ≤ T)
    (by change f (y ^ p ^ n) ∈ F; rwa [invFrobPow_pow]))
  have hxT : f y ∈ T := hSP hyS
  rwa [show f y = x from invFrobPow_pow n x] at hxT

/-- Every finite purely inseparable `M / F` (`F / K` separable, char `p > 0`) lies in `E ⊔ F` for
some finite purely inseparable `E / K`. (Kuhlmann, Corollary 11.9) -/
theorem exists_finiteDimensional_isPurelyInseparable_le_sup {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] (F : IntermediateField K K̃) [Algebra.IsSeparable K F]
    (M : IntermediateField F K̃) [FiniteDimensional F M] [IsPurelyInseparable F M] :
    ∃ E : IntermediateField K K̃,
      FiniteDimensional K E ∧ IsPurelyInseparable K E ∧ M.restrictScalars K ≤ E ⊔ F :=
  let ⟨E, hE_le, hE_fin, hM_E⟩ := exists_finiteDimensional_le_and_le_sup
    (perfectHull (⊥ : IntermediateField K K̃)) F M
    (perfectHull_eq_perfectHull_bot_sup_of_isSeparable (p := p) F ▸
      (isPI_iff_le_hull (p := p) F M).mp inferInstance)
  ⟨E, hE_fin, (isPI_iff_le_bot (p := p) E).mpr hE_le, hM_E⟩

/-- **Kuhlmann, Theorem 11.12** (inseparably defectless variant): `(K, v)` of char `p > 0` is
inseparably defectless iff `henselization w` is. -/
theorem isInseparablyDefectless_iff_isInseparablyDefectless_henselization [ValuativeRel K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (w : extensions K K̃) :
    IsInseparablyDefectless K ↔
      (letI := henselizationValuativeRel w; IsInseparablyDefectless (henselization w)) := by
  let Kh := henselization w; let := henselizationValuativeRel w
  let P := perfectHull (⊥ : IntermediateField K K̃)
  have : IsPurelyInseparable K P := (isPI_iff_le_bot (p := p) P).mpr le_rfl
  have : Normal K P := inferInstance
  have h11 := forall_isDefectlessIn_iff_henselization_sup_of_normal w P
  have hsup := (perfectHull_eq_perfectHull_bot_sup_of_isSeparable (p := p) Kh).symm
  refine ⟨fun hK M _ hM ↦ ?_, fun hKh E _ hE ↦ ?_⟩
  · obtain ⟨E', _, _, ⟨e⟩⟩ := exists_algEquiv_pi (F := Kh) (M := M) (Ω := K̃)
    exact (isDefectlessIn_congr e).mpr ((h11.mp fun E hEP _ ↦
      hK E ((isPI_iff_le_bot (p := p) E).mpr hEP)) E'
        (hsup.symm ▸ (isPI_iff_le_hull (p := p) Kh E').mp inferInstance))
  · refine (h11.mpr fun E' hE' _ ↦ ?_) E ((isPI_iff_le_bot (p := p) E).mp hE)
    have : IsPurelyInseparable Kh E' := (isPI_iff_le_hull (p := p) Kh E').mpr (hsup ▸ hE')
    exact hKh.isDefectlessIn

/-- **Kuhlmann, Theorem 11.79 / Lemma 13.4** (inseparably defectless variant): for henselian
`(K, v)` of char `p > 0` and `F ≤ absoluteRamificationField K`, `F` is inseparably defectless
iff `K` is. -/
theorem isInseparablyDefectless_iff_of_le_absoluteRamificationField [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (F : IntermediateField K K̃)
    (hF : F ≤ absoluteRamificationField K) :
    (letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap F K̃)
     IsInseparablyDefectless F) ↔ IsInseparablyDefectless K := by
  let := absoluteValuativeRel K; let := ValuativeRel.comap (algebraMap F K̃)
  have : Algebra.IsSeparable K F :=
    (le_separableClosure_iff K _ F).mp (hF.trans (absoluteRamificationField_le_separableClosure K))
  refine ⟨fun hFid E _ hE ↦ ?_, fun hK M _ hM ↦ ?_⟩
  · let EF := extendScalars (le_sup_right : F ≤ E ⊔ F)
    have : FiniteDimensional F EF := finiteDimensional_extendScalars_sup F E
    have : IsPurelyInseparable F EF := (isPI_iff_le_hull (p := p) F EF).mpr (sup_le
      (((isPI_iff_le_bot (p := p) E).mp hE).trans (perfectHull_mono bot_le)) (le_perfectHull F))
    exact (isDefectlessIn_sup_iff F E hF).mp hFid.isDefectlessIn
  · obtain ⟨M', _, _, ⟨e⟩⟩ := exists_algEquiv_pi (F := F) (M := M) (Ω := K̃)
    obtain ⟨E, _, hEpi, hM'le⟩ :=
      exists_finiteDimensional_isPurelyInseparable_le_sup (p := p) F M'
    let EF := extendScalars (le_sup_right : F ≤ E ⊔ F)
    have : FiniteDimensional F EF := finiteDimensional_extendScalars_sup F E
    let : Algebra M' EF := RingHom.toAlgebra (IntermediateField.inclusion hM'le).toRingHom
    have : IsScalarTower F M' EF := .of_algebraMap_eq fun _ ↦ rfl
    exact (isDefectlessIn_congr e).mpr
      (IsDefectlessIn.of_tower F M' EF ((isDefectlessIn_sup_iff F E hF).mpr (hK E hEpi)))


end OverAlgClosure

end ValuativeRel
