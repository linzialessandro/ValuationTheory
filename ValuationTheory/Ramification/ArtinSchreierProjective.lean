/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteProjective
public import ValuationTheory.Ramification.RamificationGroupP
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Projectivity of pro-`p` subgroups of Galois groups in characteristic `p` (Artin–Schreier)

Proves via Artin–Schreier theory that for any field `k` of prime characteristic `p`, every closed
pro-`p`-subgroup of `Gal(k^sep / k)` (and of `Gal(k^alg / k)`) is a projective (`p`-free)
pro-`p`-group (`cd_p(Gal(k)) ≤ 1`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29 (p. 338).
* [J.-P. Serre, *Galois Cohomology*], II.§2.2, Corollary 1.
-/

@[expose] public section

open scoped Polynomial

namespace ValuativeRel

section ArtinSchreierMap

private theorem zmod_pow_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) : a ^ p = a := ZMod.pow_card a

/-- Over a separably closed field `Ω` of prime characteristic `p`, the Artin–Schreier map
`z ↦ z ^ p - z` is surjective. -/
private theorem exists_artinSchreier_root {p : ℕ} [hp : Fact p.Prime]
    {Ω : Type*} [Field Ω] [CharP Ω p] [IsSepClosed Ω] (a : Ω) :
    ∃ z : Ω, z ^ p - z = a := by
  obtain ⟨z, hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : Ω) (-1) (-a) dvd_rfl hp.out.two_le (neg_ne_zero.mpr one_ne_zero)
  exact ⟨z, by rwa [one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at hz⟩

/-- Over any field `Ω` of prime characteristic `p`, the kernel of `u ↦ u ^ p - u` is the prime
subfield `range (ZMod.castHom (dvd_refl p) Ω)`. -/
private theorem artinSchreier_eq_zero_iff {p : ℕ} [hp : Fact p.Prime]
    {Ω : Type*} [Field Ω] [CharP Ω p] (u : Ω) :
    u ^ p - u = 0 ↔ ∃ a : ZMod p, ZMod.castHom (dvd_refl p) Ω a = u := by
  classical
  let j : ZMod p →+* Ω := ZMod.castHom (dvd_refl p) Ω
  constructor
  · intro hu
    let P : Ω[X] := Polynomial.X ^ p - Polynomial.X
    have hdeg_lt : (Polynomial.X : Ω[X]).natDegree < (Polynomial.X ^ p : Ω[X]).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
    have hP_ndeg : P.natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hP_ndeg; exact hp.out.ne_zero hP_ndeg.symm
    let S : Finset Ω := Finset.univ.image j
    have hS_sub : S ⊆ P.roots.toFinset := fun y hy ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        zmod_pow_prime, sub_self]
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ j.injective, Finset.card_univ, ZMod.card]
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub <|
      (Multiset.toFinset_card_le _).trans <|
        (Polynomial.card_roots' P).trans (by rw [hP_ndeg, hS_card])
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp <| show u ∈ S by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P] using hu
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, zmod_pow_prime, sub_self]

end ArtinSchreierMap

section CentralLift

private theorem pow_mod_of_pow_eq_one {A : Type*} [Group A] {x : A} {p : ℕ}
    (hx : x ^ p = 1) (n : ℕ) : x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private theorem zpow_emod_of_pow_eq_one {A : Type*} [Group A] {x : A} {p : ℕ}
    (hx : x ^ p = 1) (n : ℤ) : x ^ (n % (p : ℤ)) = x ^ n := by
  conv_rhs => rw [← Int.mul_ediv_add_emod n (p : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, one_mul]

/-- Central `ZMod p` lifting step for `Gal(Ω / k)` when `CharP k p` and `IsSepClosed Ω`. -/
private theorem exists_continuous_lift_of_central_ker_card_prime {p : ℕ} [hp : Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsSepClosed Ω]
    {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (f : A →* B) (hf : Function.Surjective f)
    (hcent : f.ker ≤ Subgroup.center A) (hcard : Nat.card f.ker = p)
    (φ : (Ω ≃ₐ[k] Ω) →* B) (hφ : Continuous φ) :
    ∃ ψ : (Ω ≃ₐ[k] Ω) →* A, Continuous ψ ∧ f.comp ψ = φ := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  -- Step 1: Parametrize the central kernel `f.ker` of prime order `p` by `ζ : ZMod p → A`.
  obtain ⟨x₀, hx₀⟩ := (isCyclic_of_prime_card hcard).exists_generator
  have hx₀_ord : orderOf x₀.1 = p := by
    have htop : Subgroup.zpowers x₀ = ⊤ := eq_top_iff.mpr fun y _ ↦ hx₀ y
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, htop, Subgroup.card_top, hcard]
  have hx₀_pow : x₀.1 ^ p = 1 := by rw [← hx₀_ord, pow_orderOf_eq_one]
  let ζ : ZMod p → A := fun a ↦ x₀.1 ^ a.val
  have hζ_zero : ζ 0 = 1 := by simp [ζ]
  have hζ_mem : ∀ a, ζ a ∈ f.ker := fun a ↦ f.ker.pow_mem x₀.2 a.val
  have hζ_cent : ∀ a, ζ a ∈ Subgroup.center A := fun a ↦ hcent (hζ_mem a)
  have hζ_add : ∀ a b, ζ (a + b) = ζ a * ζ b := fun a b ↦ by
    simp only [ζ, ZMod.val_add, pow_mod_of_pow_eq_one hx₀_pow, pow_add]
  have hζ_inj : Function.Injective ζ := fun a b hab ↦ by
    have hsub : ∀ u v : ZMod p, u.val ≤ v.val → ζ u = ζ v → u.val = v.val := fun u v hle huv ↦ by
      have h1 : x₀.1 ^ (v.val - u.val) = 1 := mul_right_cancel (b := x₀.1 ^ u.val) <| by
        change x₀.1 ^ u.val = x₀.1 ^ v.val at huv
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, ← huv]
      have hdvd : p ∣ v.val - u.val := by have h := orderOf_dvd_of_pow_eq_one h1; rwa [hx₀_ord] at h
      have h0 : v.val - u.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) v.val_lt)
      omega
    exact ZMod.val_injective p <| (le_total a.val b.val).elim
      (fun h ↦ hsub a b h hab) (fun h ↦ (hsub b a h hab.symm).symm)
  have hζ_surj : ∀ y ∈ f.ker, ∃ a : ZMod p, ζ a = y := fun y hy ↦ by
    obtain ⟨n, hn⟩ := hx₀ ⟨y, hy⟩
    refine ⟨(n : ZMod p), ?_⟩
    change x₀.1 ^ (n : ZMod p).val = y
    rw [← zpow_natCast, ZMod.val_intCast, zpow_emod_of_pow_eq_one hx₀_pow]
    exact congrArg Subtype.val hn
  -- Step 2: Factor `φ` through `L = fixedField φ.ker`.
  have hUopen : IsOpen (φ.ker : Set (Ω ≃ₐ[k] Ω)) := (isOpen_discrete ({1} : Set B)).preimage hφ
  let Uc : ClosedSubgroup (Ω ≃ₐ[k] Ω) := ⟨φ.ker, (⟨φ.ker, hUopen⟩ : OpenSubgroup _).isClosed⟩
  let L : IntermediateField k Ω := IntermediateField.fixedField φ.ker
  have hLfix : L.fixingSubgroup = φ.ker := InfiniteGalois.fixingSubgroup_fixedField Uc
  have hLfin : FiniteDimensional k L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (hLfix.symm ▸ hUopen)
  have hLgal : IsGalois k L :=
    (InfiniteGalois.normal_iff_isGalois L).mp (hLfix.symm ▸ inferInstance)
  let r : (Ω ≃ₐ[k] Ω) →* (L ≃ₐ[k] L) := AlgEquiv.restrictNormalHom L
  have hr_ker : r.ker = φ.ker := by rw [IntermediateField.restrictNormalHom_ker L, hLfix]
  let eGL : ((Ω ≃ₐ[k] Ω) ⧸ φ.ker) ≃* (L ≃ₐ[k] L) :=
    (QuotientGroup.quotientMulEquivOfEq hr_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective r (AlgEquiv.restrictNormalHom_surjective Ω))
  let φL : (L ≃ₐ[k] L) →* B := (QuotientGroup.lift φ.ker φ fun _ h ↦ h).comp eGL.symm.toMonoidHom
  have hφL_comp : ∀ σ : Ω ≃ₐ[k] Ω, φL (r σ) = φ σ := fun σ ↦ by
    have he : eGL (QuotientGroup.mk σ) = r σ := rfl
    simp only [φL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← he, eGL.symm_apply_apply,
      QuotientGroup.lift_mk]
  -- Step 3: Normalized section `s : Gal(L/k) → A` and its 2-cocycle `c`.
  let s : (L ≃ₐ[k] L) → A := fun g ↦ if g = 1 then 1 else (hf (φL g)).choose
  have hs_one : s 1 = 1 := by simp [s]
  have hfs : ∀ g : L ≃ₐ[k] L, f (s g) = φL g := fun g ↦ by
    dsimp only [s]; split_ifs with hg
    · rw [hg, map_one, map_one]
    · exact (hf (φL g)).choose_spec
  have hc_mem : ∀ g₁ g₂ : L ≃ₐ[k] L, s g₁ * s g₂ * (s (g₁ * g₂))⁻¹ ∈ f.ker := fun g₁ g₂ ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hfs, hfs, hfs, map_mul, mul_inv_cancel]
  let c : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → ZMod p := fun g₁ g₂ ↦ (hζ_surj _ (hc_mem g₁ g₂)).choose
  have hc_spec : ∀ g₁ g₂, ζ (c g₁ g₂) = s g₁ * s g₂ * (s (g₁ * g₂))⁻¹ :=
    fun g₁ g₂ ↦ (hζ_surj _ (hc_mem g₁ g₂)).choose_spec
  have hs_mul : ∀ g₁ g₂, s g₁ * s g₂ = ζ (c g₁ g₂) * s (g₁ * g₂) := fun g₁ g₂ ↦ by
    rw [hc_spec, inv_mul_cancel_right]
  have hc_one : ∀ h, c 1 h = 0 := fun h ↦ hζ_inj <| by
    rw [hc_spec, hs_one, one_mul, one_mul, mul_inv_cancel, hζ_zero]
  have hc_cocycle : ∀ g₁ g₂ g₃, c g₁ g₂ + c (g₁ * g₂) g₃ = c g₂ g₃ + c g₁ (g₂ * g₃) :=
    fun g₁ g₂ g₃ ↦ hζ_inj <| mul_right_cancel (b := s (g₁ * g₂ * g₃)) <| by
      calc ζ (c g₁ g₂ + c (g₁ * g₂) g₃) * s (g₁ * g₂ * g₃)
          = ζ (c g₁ g₂) * (ζ (c (g₁ * g₂) g₃) * s ((g₁ * g₂) * g₃)) := by rw [hζ_add, mul_assoc]
        _ = s g₁ * (s g₂ * s g₃) := by rw [← hs_mul, ← mul_assoc, ← hs_mul, mul_assoc]
        _ = ζ (c g₂ g₃) * (s g₁ * s (g₂ * g₃)) := by
              rw [hs_mul, ← mul_assoc, Subgroup.mem_center_iff.mp (hζ_cent (c g₂ g₃)) (s g₁),
                mul_assoc]
        _ = ζ (c g₂ g₃ + c g₁ (g₂ * g₃)) * s (g₁ * g₂ * g₃) := by
              rw [hs_mul, ← mul_assoc, ← hζ_add, mul_assoc]
  -- Step 4: Solve the additive 2-cocycle and Artin–Schreier equations in `L` and `Ω`.
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar L p := ExpChar.prime hp.out
  have : ExpChar Ω p := ExpChar.prime hp.out
  let : Fintype (L ≃ₐ[k] L) := AlgEquiv.fintype k L
  obtain ⟨x, hx⟩ := Algebra.trace_surjective k L 1
  have hxsum : ∑ h : (L ≃ₐ[k] L), h x = 1 := by
    simpa [hx] using (trace_eq_sum_automorphisms (K := k) (L := L) x).symm
  let jL : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
  let jΩ : ZMod p →+* Ω := ZMod.castHom (dvd_refl p) Ω
  have hjL_fix : ∀ (g : L ≃ₐ[k] L) (a : ZMod p), g (jL a) = jL a := fun g a ↦ by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
  have hjΩ_fix : ∀ (σ : Ω ≃ₐ[k] Ω) (a : ZMod p), σ (jΩ a) = jΩ a := fun σ a ↦ by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
  have hj_alg : ∀ a : ZMod p, algebraMap L Ω (jL a) = jΩ a := fun a ↦ by
    rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_val,
      map_natCast]
  let f₁ : (L ≃ₐ[k] L) → L := fun g ↦ ∑ h : (L ≃ₐ[k] L), jL (c g h) * (g * h) x
  have hf₁_one : f₁ 1 = 0 := by simp [f₁, hc_one]
  have hf₁_cob : ∀ g₁ g₂, g₁ (f₁ g₂) - f₁ (g₁ * g₂) + f₁ g₁ = jL (c g₁ g₂) := fun g₁ g₂ ↦ by
    have h1 : g₁ (f₁ g₂) = ∑ h : (L ≃ₐ[k] L), jL (c g₂ h) * ((g₁ * g₂) * h) x := by
      simp only [f₁, map_sum, map_mul, hjL_fix]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [mul_assoc]; rfl
    have h3 : f₁ g₁ = ∑ h : (L ≃ₐ[k] L), jL (c g₁ (g₂ * h)) * ((g₁ * g₂) * h) x := by
      dsimp only [f₁]
      rw [← Equiv.sum_comp (Equiv.mulLeft g₂)]
      exact Finset.sum_congr rfl fun h _ ↦ by simp [mul_assoc]
    rw [h1, h3]
    dsimp only [f₁]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ h : (L ≃ₐ[k] L),
        jL (c g₂ h) * ((g₁ * g₂) * h) x - jL (c (g₁ * g₂) h) * ((g₁ * g₂) * h) x +
          jL (c g₁ (g₂ * h)) * ((g₁ * g₂) * h) x = jL (c g₁ g₂) * ((g₁ * g₂) * h) x := fun h ↦ by
      rw [← sub_mul, ← add_mul, ← map_sub, ← map_add]
      congr 2; rw [eq_sub_of_add_eq (hc_cocycle g₁ g₂ h)]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum1 : ∑ h : (L ≃ₐ[k] L), ((g₁ * g₂) * h) x = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft (g₁ * g₂)) fun h : (L ≃ₐ[k] L) ↦ h x).trans hxsum
    rw [hsum1, mul_one]
  let d : (L ≃ₐ[k] L) → L := fun g ↦ (f₁ g) ^ p - f₁ g
  have hd_coc : ∀ g₁ g₂, g₁ (d g₂) = d (g₁ * g₂) - d g₁ := fun g₁ g₂ ↦ by
    have hWP : (g₁ (f₁ g₂) - f₁ (g₁ * g₂) + f₁ g₁) ^ p -
        (g₁ (f₁ g₂) - f₁ (g₁ * g₂) + f₁ g₁) = 0 := by
      rw [hf₁_cob, ← map_pow, zmod_pow_prime, sub_self]
    have hpow : (g₁ (f₁ g₂) - f₁ (g₁ * g₂) + f₁ g₁) ^ p =
        (g₁ (f₁ g₂)) ^ p - (f₁ (g₁ * g₂)) ^ p + (f₁ g₁) ^ p := by
      change frobenius L p _ = _; rw [map_add, map_sub]; rfl
    rw [hpow] at hWP
    have hgd : g₁ (d g₂) = (g₁ (f₁ g₂)) ^ p - g₁ (f₁ g₂) := by simp [d]
    rw [hgd]; dsimp only [d]
    exact sub_eq_zero.mp (by rw [← hWP]; ring)
  let u : L := - ∑ h : (L ≃ₐ[k] L), d h * h x
  have hu_cob : ∀ g : L ≃ₐ[k] L, g u - u = d g := fun g ↦ by
    have hgu : g u = u + d g := by
      have h1 : g u = - ∑ h : (L ≃ₐ[k] L), (d (g * h) - d g) * (g * h) x := by
        simp only [u, map_neg, map_sum, map_mul, hd_coc]; rfl
      rw [h1]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, neg_sub, ← Finset.mul_sum]
      have hsum1 : ∑ h : (L ≃ₐ[k] L), (g * h) x = 1 :=
        (Equiv.sum_comp (Equiv.mulLeft g) fun h : (L ≃ₐ[k] L) ↦ h x).trans hxsum
      have hsum2 : ∑ h : (L ≃ₐ[k] L), d (g * h) * (g * h) x = ∑ h : (L ≃ₐ[k] L), d h * h x :=
        Equiv.sum_comp (Equiv.mulLeft g) fun h : (L ≃ₐ[k] L) ↦ d h * h x
      rw [hsum1, mul_one, hsum2, sub_eq_add_neg, add_comm]
    rw [hgu, add_sub_cancel_left]
  obtain ⟨z, hz⟩ := exists_artinSchreier_root (p := p) (algebraMap L Ω u)
  have hb_ex : ∀ σ : Ω ≃ₐ[k] Ω,
      ∃ a : ZMod p, jΩ a = algebraMap L Ω (f₁ (r σ)) - (σ z - z) := fun σ ↦ by
    rw [← artinSchreier_eq_zero_iff]
    have hpow : (algebraMap L Ω (f₁ (r σ)) - (σ z - z)) ^ p =
        (algebraMap L Ω (f₁ (r σ))) ^ p - ((σ z) ^ p - z ^ p) := by
      change frobenius Ω p _ = _; rw [map_sub, map_sub]; rfl
    have hσz : (σ z) ^ p - σ z = algebraMap L Ω ((r σ) u) := by
      rw [← map_pow, ← map_sub, hz]; exact (AlgEquiv.restrictNormal_commutes σ L u).symm
    have h1 : (algebraMap L Ω (f₁ (r σ))) ^ p - algebraMap L Ω (f₁ (r σ)) =
        algebraMap L Ω (d (r σ)) := by simp [d]
    have h2 : algebraMap L Ω ((r σ) u) - algebraMap L Ω u = algebraMap L Ω (d (r σ)) := by
      rw [← map_sub, hu_cob]
    rw [hpow]
    calc (algebraMap L Ω (f₁ (r σ))) ^ p - ((σ z) ^ p - z ^ p) -
            (algebraMap L Ω (f₁ (r σ)) - (σ z - z))
        = ((algebraMap L Ω (f₁ (r σ))) ^ p - algebraMap L Ω (f₁ (r σ))) -
            (((σ z) ^ p - σ z) - (z ^ p - z)) := by ring
      _ = algebraMap L Ω (d (r σ)) - (algebraMap L Ω ((r σ) u) - algebraMap L Ω u) := by
            rw [h1, hσz, hz]
      _ = 0 := by rw [h2, sub_self]
  let b : (Ω ≃ₐ[k] Ω) → ZMod p := fun σ ↦ (hb_ex σ).choose
  have hb_spec : ∀ σ, jΩ (b σ) = algebraMap L Ω (f₁ (r σ)) - (σ z - z) :=
    fun σ ↦ (hb_ex σ).choose_spec
  have hb_one : b 1 = 0 := jΩ.injective <| by
    rw [hb_spec, map_one, hf₁_one, map_zero, AlgEquiv.one_apply, sub_self, sub_self, map_zero]
  have hb_cob : ∀ σ τ : Ω ≃ₐ[k] Ω, b σ + b τ - b (σ * τ) = c (r σ) (r τ) := fun σ τ ↦
    jΩ.injective <| by
      rw [map_sub, map_add, hb_spec σ, ← hjΩ_fix σ (b τ), hb_spec τ, hb_spec (σ * τ),
        map_sub, map_sub, map_mul r σ τ]
      have hcomm : σ (algebraMap L Ω (f₁ (r τ))) = algebraMap L Ω ((r σ) (f₁ (r τ))) :=
        (AlgEquiv.restrictNormal_commutes σ L (f₁ (r τ))).symm
      rw [hcomm, ← hj_alg, ← hf₁_cob (r σ) (r τ), map_add, map_sub]
      have hmulz : σ (τ z) = (σ * τ) z := rfl
      rw [hmulz]; ring
  -- Step 5: Construct the continuous lift `ψ : Gal(Ω/k) →* A`.
  let ψ : (Ω ≃ₐ[k] Ω) →* A :=
    { toFun := fun σ ↦ s (r σ) * ζ (-b σ)
      map_one' := by rw [map_one, hs_one, hb_one, neg_zero, hζ_zero, mul_one]
      map_mul' := fun σ τ ↦ by
        have hcomm : ζ (-b σ) * s (r τ) = s (r τ) * ζ (-b σ) :=
          (Subgroup.mem_center_iff.mp (hζ_cent (-b σ)) (s (r τ))).symm
        symm
        calc s (r σ) * ζ (-b σ) * (s (r τ) * ζ (-b τ))
            = (s (r σ) * s (r τ)) * (ζ (-b σ) * ζ (-b τ)) := by
                rw [mul_assoc, ← mul_assoc (ζ (-b σ)), hcomm, mul_assoc, mul_assoc]
          _ = (s (r σ * r τ) * ζ (c (r σ) (r τ))) * ζ (-b σ + -b τ) := by
                rw [hs_mul, (Subgroup.mem_center_iff.mp (hζ_cent _) _).symm, ← hζ_add]
          _ = s (r (σ * τ)) * ζ (c (r σ) (r τ) + (-b σ + -b τ)) := by
                rw [map_mul, mul_assoc, ← hζ_add]
          _ = s (r (σ * τ)) * ζ (-b (σ * τ)) := by congr 2; rw [← hb_cob σ τ]; ring }
  have hψ_comp : f.comp ψ = φ := by
    ext σ
    change f (s (r σ) * ζ (-b σ)) = φ σ
    rw [map_mul, hfs, MonoidHom.mem_ker.mp (hζ_mem (-b σ)), mul_one, hφL_comp]
  have hψ_cont : Continuous ψ := by
    let Lz : IntermediateField k Ω := IntermediateField.adjoin k ({z} : Set Ω)
    have hLz_fin : FiniteDimensional k Lz :=
      IntermediateField.adjoin.finiteDimensional (IsGalois.integral k z)
    let W : Subgroup (Ω ≃ₐ[k] Ω) := L.fixingSubgroup ⊓ Lz.fixingSubgroup
    have hW_open : IsOpen (W : Set (Ω ≃ₐ[k] Ω)) :=
      ((InfiniteGalois.isOpen_iff_finite L).mpr hLfin).inter
        ((InfiniteGalois.isOpen_iff_finite Lz).mpr hLz_fin)
    have hW_le : W ≤ ψ.ker := fun σ ⟨hσL, hσLz⟩ ↦ by
      rw [MonoidHom.mem_ker]
      have hr1 : r σ = 1 := by
        rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker L]; exact hσL
      have hσz : σ z = z := (IntermediateField.mem_fixingSubgroup_iff Lz σ).mp hσLz z
        (IntermediateField.mem_adjoin_simple_self k z)
      have hb0 : b σ = 0 := jΩ.injective <| by
        rw [hb_spec, hr1, hf₁_one, map_zero, hσz, sub_self, sub_self, map_zero]
      change s (r σ) * ζ (-b σ) = 1
      rw [hr1, hs_one, hb0, neg_zero, hζ_zero, mul_one]
    apply continuous_of_continuousAt_one ψ (continuousAt_def.mpr fun V hV ↦
      mem_nhds_iff.mpr ⟨(W : Set (Ω ≃ₐ[k] Ω)), fun σ hσ ↦ by
        change ψ σ ∈ V; rw [show ψ σ = 1 from hW_le hσ, ← map_one ψ]; exact mem_of_mem_nhds hV,
        hW_open, W.one_mem⟩)
  exact ⟨ψ, hψ_cont, hψ_comp⟩

end CentralLift

section GeneralLift

private theorem exists_central_prime_order_of_normal {p : ℕ} [hp : Fact p.Prime]
    {A : Type*} [Group A] [Finite A] (hA : IsPGroup p A)
    {K : Subgroup A} [hK_norm : K.Normal] [Nontrivial K] :
    ∃ z : A, z ∈ K ∧ z ∈ Subgroup.center A ∧ orderOf z = p := by
  let : MulAction A K :=
    { smul := fun g x ↦ ⟨g * x.1 * g⁻¹, hK_norm.conj_mem x.1 x.2 g⟩
      one_smul := fun x ↦ Subtype.ext (by change 1 * x.1 * 1⁻¹ = x.1; simp)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  have hp_dvd_K : p ∣ Nat.card K :=
    let ⟨m, hm_pos, hm⟩ := (hA.to_subgroup K).nontrivial_iff_card.mp inferInstance
    hm ▸ dvd_pow_self p hm_pos.ne'
  obtain ⟨y, hy_fix, h1ne⟩ := hA.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hp_dvd_K
    (show (1 : K) ∈ MulAction.fixedPoints A K from fun g ↦ Subtype.ext (by
      change g * 1 * g⁻¹ = 1; simp))
  have hy_cent : y.1 ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun g ↦ by
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hy_fix g))
  let Z : Subgroup A := K ⊓ Subgroup.center A
  have : Nontrivial Z := ⟨⟨1, ⟨y.1, y.2, hy_cent⟩, fun h ↦
    h1ne (Subtype.ext (congrArg (Subtype.val : Z → A) h))⟩⟩
  have hp_dvd_Z : p ∣ Nat.card Z :=
    let ⟨m, hm_pos, hm⟩ := (hA.to_subgroup Z).nontrivial_iff_card.mp inferInstance
    hm ▸ dvd_pow_self p hm_pos.ne'
  have : Fintype Z := Fintype.ofFinite Z
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card (G := Z) p
    (by rwa [← Nat.card_eq_fintype_card])
  exact ⟨z.1, z.2.1, z.2.2, by rw [Subgroup.orderOf_coe, hz_ord]⟩

private theorem exists_continuous_lift_of_isPGroup_aux {p : ℕ} [hp : Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsSepClosed Ω] :
    ∀ (n : ℕ) {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
      [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B],
      IsPGroup p A → ∀ (f : A →* B), Function.Surjective f → Nat.card f.ker = n →
        ∀ (φ : (Ω ≃ₐ[k] Ω) →* B), Continuous φ →
          ∃ ψ : (Ω ≃ₐ[k] Ω) →* A, Continuous ψ ∧ f.comp ψ = φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B _ _ _ _ _ _ _ _ hA f hf hcard φ hφ
    by_cases hle : n ≤ 1
    · have hsub : Subsingleton f.ker :=
        Finite.card_le_one_iff_subsingleton.mp (hcard.trans_le hle)
      have hker_bot : f.ker = ⊥ := eq_bot_iff.mpr fun a ha ↦
        congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : f.ker) 1)
      let e : A ≃* B := MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hker_bot, hf⟩
      refine ⟨e.symm.toMonoidHom.comp φ,
        (continuous_of_discreteTopology (f := e.symm)).comp hφ, ?_⟩
      ext σ; exact e.apply_symm_apply (φ σ)
    · have : Nontrivial f.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z, hz_ker, hz_cent, hz_ord⟩ := exists_central_prime_order_of_normal hA (K := f.ker)
      let Z : Subgroup A := Subgroup.zpowers z
      have hZ_le_ker : Z ≤ f.ker := Subgroup.zpowers_le.mpr hz_ker
      have hZ_le_cent : Z ≤ Subgroup.center A := Subgroup.zpowers_le.mpr hz_cent
      have hZ_norm : Z.Normal := ⟨fun a ha g ↦ by
        rw [Subgroup.mem_center_iff.mp (hZ_le_cent ha) g, mul_inv_cancel_right]; exact ha⟩
      have hZ_card : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
      let qZ : A →* A ⧸ Z := QuotientGroup.mk' Z
      have : DiscreteTopology (A ⧸ Z) :=
        (QuotientGroup.discreteTopology_iff (N := Z)).mpr (isOpen_discrete _)
      let fbar : A ⧸ Z →* B := QuotientGroup.lift Z f fun a ha ↦ hZ_le_ker ha
      have hfbar_surj : Function.Surjective fbar := fun b ↦
        let ⟨a, ha⟩ := hf b; ⟨qZ a, ha⟩
      let qker : f.ker →* fbar.ker := (qZ.comp f.ker.subtype).codRestrict fbar.ker fun x ↦ x.2
      have hqker_surj : Function.Surjective qker := fun ⟨y, hy⟩ ↦
        let ⟨a, ha⟩ := QuotientGroup.mk'_surjective Z y
        ⟨⟨a, by rw [MonoidHom.mem_ker]; simpa [fbar, qZ, ← ha] using hy⟩, Subtype.ext ha⟩
      have hqker_ker : qker.ker = Z.subgroupOf f.ker := by
        ext ⟨a, ha⟩; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff a
      let eZ : Z.subgroupOf f.ker ≃* Z :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hZ_le_ker x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      have hmul : Nat.card f.ker = Nat.card Z * Nat.card fbar.ker := by
        have h1 := Subgroup.card_mul_index qker.ker
        rw [hqker_ker, Nat.card_congr eZ.toEquiv, Subgroup.index_eq_card,
          Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hqker_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective qker hqker_surj)).toEquiv] at h1
        exact h1.symm
      have hcard_lt : Nat.card fbar.ker < n := by
        rw [hcard, hZ_card] at hmul
        have := Nat.card_pos (α := fbar.ker); have := hp.out.two_le; nlinarith
      obtain ⟨ψbar, hψbar_cont, hψbar_eq⟩ :=
        ih (Nat.card fbar.ker) hcard_lt (hA.to_quotient Z) fbar hfbar_surj rfl φ hφ
      have hqZ_ker : qZ.ker = Z := QuotientGroup.ker_mk' Z
      obtain ⟨ψ, hψ_cont, hψ_eq⟩ := exists_continuous_lift_of_central_ker_card_prime
        qZ (QuotientGroup.mk'_surjective Z) (hqZ_ker.symm ▸ hZ_le_cent)
        (hqZ_ker.symm ▸ hZ_card) ψbar hψbar_cont
      refine ⟨ψ, hψ_cont, ?_⟩
      ext σ
      rw [MonoidHom.comp_apply, show f (ψ σ) = fbar (qZ (ψ σ)) from rfl,
        show qZ (ψ σ) = ψbar σ from DFunLike.congr_fun hψ_eq σ]
      exact DFunLike.congr_fun hψbar_eq σ

/-- **Artin–Schreier lifting property (`cd_p(Gal(k)) ≤ 1`)**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29;
[J.-P. Serre, *Galois Cohomology*], II.§2.2, Corollary 1):
If `k` has prime characteristic `p` and `Ω / k` is a separably closed Galois extension, then
every continuous homomorphism `Gal(Ω / k) →* B` lifts across any surjective homomorphism
`f : A →* B` of finite `p`-groups. -/
theorem exists_continuous_lift_of_isPGroup_gal {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsSepClosed Ω]
    {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (hA : IsPGroup p A) (f : A →* B) (hf : Function.Surjective f)
    (φ : (Ω ≃ₐ[k] Ω) →* B) (hφ : Continuous φ) :
    ∃ ψ : (Ω ≃ₐ[k] Ω) →* A, Continuous ψ ∧ f.comp ψ = φ :=
  exists_continuous_lift_of_isPGroup_aux (Nat.card f.ker) hA f hf rfl φ hφ

/-- If `k` has prime characteristic `p`, `Ω / k` is a separably closed Galois extension, and
`Gal(Ω / k)` is a pro-`p`-group, then `Gal(Ω / k)` is a projective (`p`-free) pro-`p`-group
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29). -/
theorem isProjectiveProP_gal_of_isProPGroup {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsSepClosed Ω]
    (hG : IsProPGroup p (Ω ≃ₐ[k] Ω)) :
    IsProjectiveProP p (Ω ≃ₐ[k] Ω) :=
  ⟨hG, fun _ _ _ _ _ _ _ _ _ _ hA f hf φ hφ ↦
    exists_continuous_lift_of_isPGroup_gal hA f hf φ hφ⟩

/-- **Artin–Schreier (`cd_p(Gal(k)) ≤ 1`) for closed pro-`p`-subgroups of `Gal(Ω / k)`**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29):
For any field `k` of prime characteristic `p` and any separably closed Galois extension `Ω / k`,
every closed pro-`p`-subgroup `P` of `Gal(Ω / k)` is a projective (`p`-free) pro-`p`-group. -/
theorem isProjectiveProP_of_closedSubgroup_gal {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsSepClosed Ω]
    (P : ClosedSubgroup (Ω ≃ₐ[k] Ω)) (hP : IsProPGroup p P) :
    IsProjectiveProP p P := by
  let F : IntermediateField k Ω := IntermediateField.fixedField P.toSubgroup
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : IsGalois F Ω := IsGalois.tower_top_of_isGalois k F Ω
  have hfix : F.fixingSubgroup = P.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField P
  let e₁ : P ≃ₜ* F.fixingSubgroup :=
    { toMulEquiv := MulEquiv.subgroupCongr hfix.symm
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e : P ≃ₜ* (Ω ≃ₐ[F] Ω) := e₁.trans (fixingSubgroupEquivContinuous F)
  exact (isProjectiveProP_gal_of_isProPGroup (hP.of_continuousMulEquiv e)).of_continuousMulEquiv
    e.symm

/-- **Artin–Schreier (`cd_p(Gal(k)) ≤ 1`) for closed pro-`p`-subgroups of `Gal(Ω / k)` when
`Ω / k` is algebraically closed and algebraic**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29):
For any field `k` of prime characteristic `p` and any algebraically closed algebraic extension
`Ω / k`, every closed pro-`p`-subgroup `P` of `Gal(Ω / k)` is a projective (`p`-free)
pro-`p`-group. -/
theorem isProjectiveProP_of_closedSubgroup_gal_algClosed {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [CharP k p] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    (P : ClosedSubgroup (Ω ≃ₐ[k] Ω)) (hP : IsProPGroup p P) :
    IsProjectiveProP p P := by
  have : Normal k Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  let S := separableClosure k Ω
  have : IsSepClosed S := IsSepClosure.sep_closed k
  have : IsGalois k S := inferInstance
  let e : (Ω ≃ₐ[k] Ω) ≃ₜ* (S ≃ₐ[k] S) := restrictNormalHomSeparableClosureContinuous
  let Q : ClosedSubgroup (S ≃ₐ[k] S) :=
    ⟨P.toSubgroup.map e.toMonoidHom, e.toHomeomorph.isClosedMap _ P.isClosed'⟩
  have hmem : ∀ y : Q, e.symm y.1 ∈ P := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; change e.symm (e x) ∈ P; rwa [e.symm_apply_apply]
  let ePQ : P ≃ₜ* Q :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, hmem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      continuous_toFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨_, x.2, rfl⟩
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
  exact (isProjectiveProP_of_closedSubgroup_gal Q
    (hP.of_continuousMulEquiv ePQ)).of_continuousMulEquiv ePQ.symm

end GeneralLift

end ValuativeRel
