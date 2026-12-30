/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Theorem9_44
public import ValuationTheory.Henselian.Henselization
public import ValuationTheory.Ostrowski.Finite

/-!
# Unique-extension coarsenings and the henselian part (Kuhlmann, §9.14)

Formalizes **Kuhlmann, §9.14, Lemma 9.49** (`uniqExtFamily`, `uniqExtSup`, `lemma9_49_unique`,
`lemma9_49_finestCommonCoarsening`, `lemma9_49_independent`) and the **henselian part** of a
valuation (`henselianPart`, `isHenselian_henselianPart`,
`henselianPart_isCoarsening_of_isHenselian`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemma 9.49 and the henselian part.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

/-! ### Induced residue valuation of a coarsening -/

/-- The valuation subring of the residue field `𝓀[K]` of `w` induced by a refinement `v` of `w`.
(Kuhlmann, Lemma 9.49) -/
def residueValuationSubringOfIsCoarsening {K : Type u} [Field K]
    (v w : ValuativeRel K) : letI := w; ValuationSubring 𝓀[K] :=
  letI := w
  { carrier := { r : 𝓀[K] | ∃ x : 𝒪[K], (letI := v; x.1 ∈ 𝒪[K]) ∧
      IsLocalRing.residue 𝒪[K] x = r }
    zero_mem' := ⟨0, (letI := v; 𝒪[K].zero_mem), map_zero _⟩
    one_mem' := ⟨1, (letI := v; 𝒪[K].one_mem), map_one _⟩
    neg_mem' := fun ⟨x, hx, hr⟩ ↦ ⟨-x, (letI := v; 𝒪[K].neg_mem hx), by rw [map_neg, hr]⟩
    add_mem' := fun ⟨x, hx, hrx⟩ ⟨y, hy, hry⟩ ↦
      ⟨x + y, (letI := v; 𝒪[K].add_mem hx hy), by rw [map_add, hrx, hry]⟩
    mul_mem' := fun ⟨x, hx, hrx⟩ ⟨y, hy, hry⟩ ↦
      ⟨x * y, (letI := v; 𝒪[K].mul_mem hx hy), by rw [map_mul, hrx, hry]⟩
    mem_or_inv_mem' := fun r ↦ by
      by_cases hr : r = 0
      · exact Or.inl ⟨0, (letI := v; 𝒪[K].zero_mem), by rw [map_zero, hr]⟩
      · obtain ⟨x, hxres⟩ := IsLocalRing.residue_surjective r
        have hx1 : valuation K x.1 = 1 :=
          le_antisymm (mem_integer_iff_valuation_le_one.mp x.2) (le_of_not_gt fun hlt ↦
            hr (hxres ▸ (IsLocalRing.residue_eq_zero_iff _).mpr
              ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt)))
        have hx0 : x.1 ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
        let xinv : 𝒪[K] := ⟨x.1⁻¹, mem_integer_iff_valuation_le_one.mpr
          (by rw [map_inv₀, hx1, inv_one])⟩
        have hres_inv : IsLocalRing.residue 𝒪[K] xinv = r⁻¹ :=
          eq_inv_of_mul_eq_one_right (by
            rw [← hxres, ← map_mul, show x * xinv = 1 from Subtype.ext (mul_inv_cancel₀ hx0),
              map_one])
        have htot : (letI := v; x.1 ∈ 𝒪[K]) ∨ (letI := v; x.1⁻¹ ∈ 𝒪[K]) := by
          let := v
          exact (Valuation.val_le_one_or_val_inv_le_one (valuation K) x.1).imp
            mem_integer_iff_valuation_le_one.mpr mem_integer_iff_valuation_le_one.mpr
        exact htot.imp (fun hv ↦ ⟨x, hv, hxres⟩) (fun hv ↦ ⟨xinv, hv, hres_inv⟩) }

/-- The valuative relation on the residue field `𝓀[K]` of `w` induced by a refinement `v` of `w`.
(Kuhlmann, Lemma 9.49) -/
@[instance_reducible]
def residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    (v w : ValuativeRel K) (_h : v.IsCoarsening w) : letI := w; ValuativeRel 𝓀[K] :=
  letI := w; ofValuationSubring (residueValuationSubringOfIsCoarsening v w)

private lemma mem_residueValuationSubring_iff {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) (x : letI := w; 𝒪[K]) :
    (letI := w; IsLocalRing.residue 𝒪[K] x ∈ residueValuationSubringOfIsCoarsening v w) ↔
      (letI := v; x.1 ∈ 𝒪[K]) := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hsub_w : (letI := w; valuation K (x.1 - y.1) < 1) := by
    let := w
    exact (mem_maximalIdeal_iff_valuation_lt_one (x - y)).mp
      ((IsLocalRing.residue_eq_zero_iff (x - y)).mp (by rw [map_sub, hyx, sub_self]))
  have hsub_v : (letI := v; valuation K (x.1 - y.1) < 1) := by
    let := v
    rw [← map_one (valuation K)]
    exact valuation_lt_of_coarsening_lt h (by let := w; rwa [map_one])
  let := v
  exact (show y.1 + (x.1 - y.1) = x.1 by ring) ▸
    𝒪[K].add_mem hy (mem_integer_iff_valuation_le_one.mpr hsub_v.le)

private lemma composeValuativeRel_residueValuativeRel {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) :
    composeValuativeRel w (residueValuativeRelOfIsCoarsening v w h) = v := by
  refine isCoarsening_antisymm ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
    ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
  · obtain ⟨hxw, hres⟩ := (composeValuativeRel_vle_one_iff w _ x).mp hx
    exact (mem_integer_iff_vle_one v x).mp ((mem_residueValuationSubring_iff h ⟨x, hxw⟩).mp
      ((mem_integer_ofValuationSubring_iff _ _).mp hres))
  · have hxv : (letI := v; x ∈ 𝒪[K]) := (mem_integer_iff_vle_one v x).mpr hx
    have hxw : (letI := w; x ∈ 𝒪[K]) := (isCoarsening_iff_integer_le v w).mp h hxv
    exact (composeValuativeRel_vle_one_iff w _ x).mpr
      ⟨hxw, (mem_integer_ofValuationSubring_iff _ _).mpr ⟨⟨x, hxw⟩, hxv, rfl⟩⟩

private lemma isIndependent_residueValuativeRel_finestCommonCoarsening {K : Type u} [Field K]
    (v₁ v₂ : ValuativeRel K) :
    letI := finestCommonCoarsening v₁ v₂
    IsIndependent
      (residueValuativeRelOfIsCoarsening v₁ (finestCommonCoarsening v₁ v₂)
        (isCoarsening_finestCommonCoarsening_left v₁ v₂))
      (residueValuativeRelOfIsCoarsening v₂ (finestCommonCoarsening v₁ v₂)
        (isCoarsening_finestCommonCoarsening_right v₁ v₂)) := by
  let w := finestCommonCoarsening v₁ v₂
  let := w
  intro wbar h₁ h₂
  let u : ValuativeRel K := composeValuativeRel w wbar
  have hcoars (v : ValuativeRel K) (hw : v.IsCoarsening w)
      (hvb : (residueValuativeRelOfIsCoarsening v w hw).IsCoarsening wbar) : v.IsCoarsening u :=
    (isCoarsening_iff_integer_le v u).mpr fun x hx ↦ by
      let : ValuativeRel K := w
      let : ValuativeRel 𝓀[K] := wbar
      have hxw : x ∈ (@valuation K _ w).integer :=
        (isCoarsening_iff_integer_le v w).mp hw hx
      have hres_vb : IsLocalRing.residue (@valuation K _ w).integer ⟨x, hxw⟩ ∈
          (@valuation 𝓀[K] _ (residueValuativeRelOfIsCoarsening v w hw)).integer :=
        (mem_integer_ofValuationSubring_iff (residueValuationSubringOfIsCoarsening v w) _).mpr
          ⟨⟨x, hxw⟩, hx, rfl⟩
      exact (mem_integer_iff_vle_one u x).mpr ((composeValuativeRel_vle_one_iff w wbar x).mpr
        ⟨hxw, (isCoarsening_iff_integer_le _ wbar).mp hvb hres_vb⟩)
  have hwu : w.IsCoarsening u := finestCommonCoarsening_isCoarsening
    (hcoars v₁ (isCoarsening_finestCommonCoarsening_left v₁ v₂) h₁)
    (hcoars v₂ (isCoarsening_finestCommonCoarsening_right v₁ v₂) h₂)
  refine (isTrivial_iff_integer_eq_top wbar).mpr (eq_top_iff.mpr fun r _ ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  exact ((composeValuativeRel_vle_one_iff w wbar x.1).mp
    ((mem_integer_iff_vle_one u x.1).mp ((isCoarsening_iff_integer_le w u).mp hwu x.2))).2

/-! ### Definitions for Kuhlmann, §9.14, Lemma 9.49 -/

/-- The family of coarsenings `w` of `v` on `K` that admit a unique extension to `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemma 9.49). -/
def uniqExtFamily (K L : Type u) [Field K] [Field L] [Algebra K L] (v : ValuativeRel K) :
    Set (ValuativeRel K) :=
  {w | v.IsCoarsening w ∧ Subsingleton (@extensions K L _ _ _ w)}

/-- For an algebraic extension `L/K`, the trivial valuation on `K` belongs to `uniqExtFamily K L v`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemma 9.49). -/
lemma trivialValuativeRel_mem_uniqExtFamily (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : ValuativeRel K) :
    ofValuationSubring (⊤ : ValuationSubring K) ∈ uniqExtFamily K L v := by
  let w₀ := ofValuationSubring (⊤ : ValuationSubring K)
  refine ⟨(isCoarsening_iff_integer_le v w₀).mpr fun x _ ↦
    (mem_integer_ofValuationSubring_iff (⊤ : ValuationSubring K) x).mpr trivial, ?_⟩
  have htop : ∀ w' : @extensions K L _ _ _ w₀, valuationSubringEquiv L w'.1 = ⊤ := fun w' ↦ by
    have hB : (valuationSubringEquiv L w'.1).comap (algebraMap K L) = ⊤ :=
      (ValuationSubring.mem_lyingOver.mp
        ((@mem_extensions_iff_mem_lyingOver K L _ _ _ w₀ w'.1).mp w'.2)).trans
        (valuationSubring_ofValuation (⊤ : ValuationSubring K))
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨p, hp_monic, hp_eval⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
    let e : K →+* (⊤ : ValuationSubring K) :=
      { toFun := fun k ↦ ⟨k, trivial⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hcomp : (algebraMap (⊤ : ValuationSubring K) L).comp e = algebraMap K L :=
      RingHom.ext fun k ↦ IsScalarTower.algebraMap_apply (⊤ : ValuationSubring K) K L (e k)
    exact ValuationSubring.mem_of_isIntegral hB.ge
      ⟨p.map e, hp_monic.map e, by rw [Polynomial.eval₂_map, hcomp]; exact hp_eval⟩
  exact ⟨fun w₁ w₂ ↦ Subtype.ext ((valuationSubringEquiv L).injective
    ((htop w₁).trans (htop w₂).symm))⟩

/-- The coarsest common refinement (chain supremum) of all coarsenings of `v` admitting a unique
extension to `L` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemma 9.49). -/
@[instance_reducible]
def uniqExtSup (K L : Type u) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (v : ValuativeRel K) : ValuativeRel K :=
  coarseningSup v (uniqExtFamily K L v) (fun _ h ↦ h.1)
    ⟨_, trivialValuativeRel_mem_uniqExtFamily K L v⟩

/-- `uniqExtSup K L v` is a coarsening of `v`. (Kuhlmann, Lemma 9.49) -/
lemma isCoarsening_uniqExtSup (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : ValuativeRel K) :
    v.IsCoarsening (uniqExtSup K L v) :=
  isCoarsening_coarseningSup v (uniqExtFamily K L v) (fun _ h ↦ h.1)
    ⟨_, trivialValuativeRel_mem_uniqExtFamily K L v⟩

/-! ### Elementary coarsening-lifting lemma -/

/-- Given a coarsening `w` of `u` on `K` and an extension `u'` of `u` to `L`, there exists an
extension `w'` of `w` to `L` that is a coarsening of `u'`. (Kuhlmann, Lemma 9.49) -/
lemma exists_isCoarsening_mem_extensions {K L : Type u} [Field K] [Field L] [Algebra K L]
    {u w : ValuativeRel K} (huw : u.IsCoarsening w)
    {u' : ValuativeRel L} (hu' : u' ∈ @extensions K L _ _ _ u) :
    ∃ w' : ValuativeRel L, u'.IsCoarsening w' ∧ w' ∈ @extensions K L _ _ _ w := by
  have hvle (a b : K) : u'.vle (algebraMap K L a) (algebraMap K L b) ↔ u.vle a b := by
    let := u; let := u'; exact (hu' : ValuativeExtension K L).vle_iff_vle a b
  let S : Set K := {s : K | u.vle s 1 ∧ w.vle 1 s}
  have h1S : (1 : K) ∈ S := ⟨u.vle_refl 1, w.vle_refl 1⟩
  have hmulS {s t : K} (hs : s ∈ S) (ht : t ∈ S) : s * t ∈ S :=
    ⟨u.vle_trans (u.mul_vle_mul_left hs.1 t) (by simpa using u.mul_vle_mul_left ht.1 1),
      w.vle_trans (by simpa using w.mul_vle_mul_left ht.2 1) (w.mul_vle_mul_left hs.2 t)⟩
  have hS_mem {s : K} (hs : s ∈ S) : (letI := u'; algebraMap K L s ∈ 𝒪[L]) :=
    (mem_integer_iff_vle_one u' _).mpr (by rw [← map_one (algebraMap K L), hvle]; exact hs.1)
  let B : ValuationSubring L :=
    { carrier := {x : L | ∃ s ∈ S, (letI := u'; algebraMap K L s * x ∈ 𝒪[L])}
      zero_mem' := ⟨1, h1S, by rw [mul_zero]; let := u'; exact 𝒪[L].zero_mem⟩
      one_mem' := ⟨1, h1S, by rw [map_one, one_mul]; let := u'; exact 𝒪[L].one_mem⟩
      neg_mem' := fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, by rw [mul_neg]; let := u'; exact 𝒪[L].neg_mem hx⟩
      add_mem' := fun {a b} ⟨s, hs, hx⟩ ⟨t, ht, hy⟩ ↦ ⟨s * t, hmulS hs ht, by
        rw [map_mul, show algebraMap K L s * algebraMap K L t * (a + b) =
          algebraMap K L t * (algebraMap K L s * a) +
          algebraMap K L s * (algebraMap K L t * b) by ring]
        let := u'
        exact 𝒪[L].add_mem (𝒪[L].mul_mem (hS_mem ht) hx) (𝒪[L].mul_mem (hS_mem hs) hy)⟩
      mul_mem' := fun {a b} ⟨s, hs, hx⟩ ⟨t, ht, hy⟩ ↦ ⟨s * t, hmulS hs ht, by
        rw [map_mul, show algebraMap K L s * algebraMap K L t * (a * b) =
          (algebraMap K L s * a) * (algebraMap K L t * b) by ring]
        let := u'; exact 𝒪[L].mul_mem hx hy⟩
      mem_or_inv_mem' := fun x ↦ by
        have htot : (letI := u'; x ∈ 𝒪[L]) ∨ (letI := u'; x⁻¹ ∈ 𝒪[L]) := by
          let := u'
          exact (Valuation.val_le_one_or_val_inv_le_one (valuation L) x).imp
            mem_integer_iff_valuation_le_one.mpr mem_integer_iff_valuation_le_one.mpr
        exact htot.imp (fun hx ↦ ⟨1, h1S, by rwa [map_one, one_mul]⟩)
          (fun hx ↦ ⟨1, h1S, by rwa [map_one, one_mul]⟩) }
  let w' := ofValuationSubring B
  refine ⟨w', (isCoarsening_iff_integer_le u' w').mpr fun x hx ↦
    (mem_integer_ofValuationSubring_iff B x).mpr ⟨1, h1S, by rwa [map_one, one_mul]⟩, ?_⟩
  have hB_eq : valuationSubringEquiv L w' = B := valuationSubring_ofValuation B
  rw [@mem_extensions_iff_mem_lyingOver K L _ _ _ w w', ValuationSubring.mem_lyingOver, hB_eq]
  ext x
  rw [ValuationSubring.mem_comap, ← valuationSubringEquiv_apply, mem_valuationSubringEquiv_iff]
  refine ⟨fun ⟨s, hs, hsx⟩ ↦ ?_, fun hwx ↦ ?_⟩
  · have hu_sx : u.vle (s * x) 1 := by
      rw [← hvle, map_mul, map_one]; exact (mem_integer_iff_vle_one u' _).mp hsx
    exact w.vle_trans (by simpa using w.mul_vle_mul_left hs.2 x) (huw (s * x) 1 hu_sx)
  · by_cases hux : u.vle x 1
    · exact ⟨1, h1S, (mem_integer_iff_vle_one u' _).mpr
        (by rw [map_one, one_mul, ← map_one (algebraMap K L), hvle]; exact hux)⟩
    · have hx0 : x ≠ 0 := fun h0 ↦ hux (h0 ▸ @zero_vle K _ u 1)
      have h1x : u.vle 1 x := (u.vle_total x 1).resolve_left hux
      refine ⟨x⁻¹, ⟨by simpa [mul_inv_cancel₀ hx0] using u.mul_vle_mul_left h1x x⁻¹,
        by simpa [mul_inv_cancel₀ hx0] using w.mul_vle_mul_left hwx x⁻¹⟩, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]; let := u'; exact 𝒪[L].one_mem

/-! ### Kuhlmann, §9.14, Lemma 9.49 -/

/-- **Kuhlmann, §9.14, Lemma 9.49** (Part 1): for an algebraic extension `L/K`, the coarsest
common refinement `uniqExtSup K L v` of all coarsenings of `v` admitting a unique extension to `L`
itself admits a unique extension to `L`. -/
theorem lemma9_49_unique (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : ValuativeRel K) :
    Subsingleton (@extensions K L _ _ _ (uniqExtSup K L v)) := by
  let V := uniqExtFamily K L v
  have hV : ∀ w ∈ V, v.IsCoarsening w := fun _ h ↦ h.1
  have hne : V.Nonempty := ⟨_, trivialValuativeRel_mem_uniqExtFamily K L v⟩
  let uK := uniqExtSup K L v
  let extL (w : ValuativeRel K) : ValuativeRel L :=
    (Classical.arbitrary (@extensions K L _ _ _ w)).1
  have hextL_mem (w : ValuativeRel K) : extL w ∈ @extensions K L _ _ _ w :=
    (Classical.arbitrary (@extensions K L _ _ _ w)).2
  have hle_extL (v' : @extensions K L _ _ _ uK) (w : ValuativeRel K) (hw : w ∈ V) :
      (letI := v'.1; 𝒪[L]) ≤ (letI := extL w; 𝒪[L]) := by
    obtain ⟨w', hv'w', hw'_mem⟩ :=
      exists_isCoarsening_mem_extensions (coarseningSup_isCoarsening v V hV hne w hw) v'.2
    have hw'_eq : w' = extL w :=
      congrArg Subtype.val (@Subsingleton.elim _ hw.2 ⟨w', hw'_mem⟩ ⟨extL w, hextL_mem w⟩)
    exact (isCoarsening_iff_integer_le v'.1 (extL w)).mp (hw'_eq ▸ hv'w')
  refine ⟨fun v₁ v₂ ↦ Subtype.ext ?_⟩
  let A : ValuationSubring L :=
    { carrier := ⋂ w ∈ V, (letI := extL w; (𝒪[L] : Set L))
      zero_mem' := Set.mem_iInter₂.mpr fun w _ ↦ (letI := extL w; 𝒪[L].zero_mem)
      one_mem' := Set.mem_iInter₂.mpr fun w _ ↦ (letI := extL w; 𝒪[L].one_mem)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun w hw ↦
        (letI := extL w; 𝒪[L].neg_mem (Set.mem_iInter₂.mp hx w hw))
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun w hw ↦
        (letI := extL w; 𝒪[L].add_mem (Set.mem_iInter₂.mp hx w hw) (Set.mem_iInter₂.mp hy w hw))
      mul_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun w hw ↦
        (letI := extL w; 𝒪[L].mul_mem (Set.mem_iInter₂.mp hx w hw) (Set.mem_iInter₂.mp hy w hw))
      mem_or_inv_mem' := fun x ↦ by
        have htot : (letI := v₁.1; x ∈ 𝒪[L]) ∨ (letI := v₁.1; x⁻¹ ∈ 𝒪[L]) := by
          let := v₁.1
          exact (Valuation.val_le_one_or_val_inv_le_one (valuation L) x).imp
            mem_integer_iff_valuation_le_one.mpr mem_integer_iff_valuation_le_one.mpr
        exact htot.imp (fun hx ↦ Set.mem_iInter₂.mpr fun w hw ↦ hle_extL v₁ w hw hx)
          (fun hx ↦ Set.mem_iInter₂.mpr fun w hw ↦ hle_extL v₁ w hw hx) }
  have hA_lo : A ∈ (valuationSubringEquiv K uK).lyingOver L := by
    rw [ValuationSubring.mem_lyingOver]
    ext x
    rw [ValuationSubring.mem_comap, mem_valuationSubringEquiv_iff, ← mem_integer_iff_vle_one uK x,
      mem_integer_coarseningSup_iff v V hV hne x]
    change algebraMap K L x ∈ (⋂ w ∈ V, _) ↔ _
    refine Set.mem_iInter₂.trans (forall₂_congr fun w _ ↦ ?_)
    rw [SetLike.mem_coe, mem_integer_iff_vle_one (extL w), mem_integer_iff_vle_one w,
      ← map_one (algebraMap K L)]
    let := w; let := extL w; exact (hextL_mem w : ValuativeExtension K L).vle_iff_vle x 1
  have heqA (v' : @extensions K L _ _ _ uK) : valuationSubringEquiv L v'.1 = A :=
    ValuationSubring.eq_of_le_of_mem_lyingOver
      ((@mem_extensions_iff_mem_lyingOver K L _ _ _ uK v'.1).mp v'.2) hA_lo fun x hx ↦
        Set.mem_iInter₂.mpr fun w hw ↦ hle_extL v' w hw ((mem_integer_iff_vle_one v'.1 x).mpr
          ((mem_valuationSubringEquiv_iff v'.1).mp hx))
  exact (valuationSubringEquiv L).injective ((heqA v₁).trans (heqA v₂).symm)

private lemma exists_coarsest_finestCommonCoarsening {L : Type u} [Field L]
    (v : ValuativeRel L) (s : Finset (ValuativeRel L)) (hs : s.Nonempty) :
    ∃ v' ∈ s, ∀ u ∈ s,
      (finestCommonCoarsening v u).IsCoarsening (finestCommonCoarsening v v') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun u hu ↦
        (Finset.mem_singleton.mp hu) ▸ fun _ _ h ↦ h⟩
    · obtain ⟨v', hv't, hv'max⟩ := ih ht
      rcases isCoarsening_total (isCoarsening_finestCommonCoarsening_left v a)
          (isCoarsening_finestCommonCoarsening_left v v') with hle | hle
      · exact ⟨v', Finset.mem_insert_of_mem hv't, fun u hu ↦
          (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hle) (hv'max u)⟩
      · exact ⟨a, Finset.mem_insert_self a t, fun u hu ↦
          (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ fun _ _ h' ↦ h')
            (fun hut ↦ isCoarsening_trans (hv'max u hut) hle)⟩

/-- **Kuhlmann, §9.14, Lemma 9.49** (Part 2, coarsening form): for finite `L/K` and `v` on `L`
restricting to `vK`, the unique extension `uL` of `uniqExtSup K L vK` equals
`finestCommonCoarsening v v'` for some extension `v'` of `vK`. -/
theorem lemma9_49_finestCommonCoarsening {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : ValuativeRel L) (uL : ValuativeRel L)
    (huL : uL ∈ @extensions K L _ _ _
      (uniqExtSup K L (@ValuativeRel.comap K L _ _ v (algebraMap K L)))) :
    ∃ v' ∈ @extensions K L _ _ _ (@ValuativeRel.comap K L _ _ v (algebraMap K L)),
      finestCommonCoarsening v v' = uL := by
  let vK := @ValuativeRel.comap K L _ _ v (algebraMap K L)
  have hv_ext : v ∈ @extensions K L _ _ _ vK := @ValuativeExtension.of_comap K L _ _ _ v
  have hfin : (@extensions K L _ _ _ vK).Finite :=
    @Set.toFinite _ (@extensions K L _ _ _ vK) (@instFiniteExtensions K L _ _ _ vK _)
  obtain ⟨v', hv'_mem, hv'_max⟩ := exists_coarsest_finestCommonCoarsening v hfin.toFinset
    ⟨v, hfin.mem_toFinset.mpr hv_ext⟩
  have hv'_ext : v' ∈ @extensions K L _ _ _ vK := hfin.mem_toFinset.mp hv'_mem
  let w := finestCommonCoarsening v v'
  have hw_all (u : ValuativeRel L) (hu : u ∈ @extensions K L _ _ _ vK) : u.IsCoarsening w :=
    isCoarsening_trans (isCoarsening_finestCommonCoarsening_right v u)
      (hv'_max u (hfin.mem_toFinset.mpr hu))
  let wK := @ValuativeRel.comap K L _ _ w (algebraMap K L)
  have hw_ext : w ∈ @extensions K L _ _ _ wK := @ValuativeExtension.of_comap K L _ _ _ w
  have hvK_wK : vK.IsCoarsening wK := fun x y hxy ↦
    (@comap_vle_iff K L _ _ w (algebraMap K L) x y).mpr
      (isCoarsening_finestCommonCoarsening_left v v' _ _
        ((@comap_vle_iff K L _ _ v (algebraMap K L) x y).mp hxy))
  have hw_lo : valuationSubringEquiv L w ∈ (valuationSubringEquiv K wK).lyingOver L :=
    (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK w).mp hw_ext
  have hsub_wK : Subsingleton (@extensions K L _ _ _ wK) := by
    have heq_w (w' : ValuativeRel L) (hw' : w' ∈ @extensions K L _ _ _ wK) : w' = w := by
      have hex_u : ∃ u : ValuativeRel L, u.IsCoarsening w' ∧ u ∈ @extensions K L _ _ _ vK := by
        let := wK; let := w'; have : ValuativeExtension K L := hw'
        let rK : ValuativeRel 𝓀[K] := residueValuativeRelOfIsCoarsening vK wK hvK_wK
        obtain ⟨⟨rL, hrL⟩⟩ := (inferInstance : Nonempty (@extensions 𝓀[K] 𝓀[L] _ _ _ rK))
        have hcomp : letI := composeValuativeRel wK rK; letI := composeValuativeRel w' rL
            ValuativeExtension K L := valuativeExtension_composeValuativeRel rK rL hrL
        rw [composeValuativeRel_residueValuativeRel hvK_wK] at hcomp
        exact ⟨composeValuativeRel w' rL, isCoarsening_composeValuativeRel w' rL, hcomp⟩
      obtain ⟨u, huw', hu_ext⟩ := hex_u
      have hw'_lo : valuationSubringEquiv L w' ∈ (valuationSubringEquiv K wK).lyingOver L :=
        (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK w').mp hw'
      rcases isCoarsening_total (hw_all u hu_ext) huw' with hle | hle
      · exact ((valuationSubringEquiv L).injective (ValuationSubring.eq_of_le_of_mem_lyingOver
          hw_lo hw'_lo fun x hx ↦ (mem_valuationSubringEquiv_iff w').mpr
            (hle x 1 ((mem_valuationSubringEquiv_iff w).mp hx)))).symm
      · exact (valuationSubringEquiv L).injective (ValuationSubring.eq_of_le_of_mem_lyingOver
          hw'_lo hw_lo fun x hx ↦ (mem_valuationSubringEquiv_iff w).mpr
            (hle x 1 ((mem_valuationSubringEquiv_iff w').mp hx)))
    exact ⟨fun a b ↦ Subtype.ext ((heq_w a.1 a.2).trans (heq_w b.1 b.2).symm)⟩
  let uK := uniqExtSup K L vK
  have hsub_uK : Subsingleton (@extensions K L _ _ _ uK) := lemma9_49_unique K L vK
  have huK_wK : uK.IsCoarsening wK :=
    coarseningSup_isCoarsening vK (uniqExtFamily K L vK) (fun _ h ↦ h.1)
      ⟨_, trivialValuativeRel_mem_uniqExtFamily K L vK⟩ wK ⟨hvK_wK, hsub_wK⟩
  obtain ⟨w₁, huL_w₁, hw₁_ext⟩ := exists_isCoarsening_mem_extensions huK_wK huL
  have huL_w : uL.IsCoarsening w := by
    have heq : w₁ = w := congrArg (fun u : @extensions K L _ _ _ wK ↦ u.1)
      (@Subsingleton.elim _ hsub_wK ⟨w₁, hw₁_ext⟩ ⟨w, hw_ext⟩)
    rwa [heq] at huL_w₁
  have hcoars_uL {z : ValuativeRel L} (hz : z ∈ @extensions K L _ _ _ vK) : z.IsCoarsening uL := by
    obtain ⟨u₁, hzu₁, hu₁_ext⟩ :=
      exists_isCoarsening_mem_extensions (isCoarsening_uniqExtSup K L vK) hz
    have heq : u₁ = uL := congrArg (fun u : @extensions K L _ _ _ uK ↦ u.1)
      (@Subsingleton.elim _ hsub_uK ⟨u₁, hu₁_ext⟩ ⟨uL, huL⟩)
    rwa [heq] at hzu₁
  exact ⟨v', hv'_ext, isCoarsening_antisymm
    (finestCommonCoarsening_isCoarsening (hcoars_uL hv_ext) (hcoars_uL hv'_ext)) huL_w⟩

/-- **Kuhlmann, §9.14, Lemma 9.49** (Part 2): for finite `L/K` and `v` on `L` restricting to `vK`,
the unique extension `uL` of `uniqExtSup K L vK` equals `finestCommonCoarsening v v'` for some
extension `v'` of `vK`, and the induced residue valuations of `v` and `v'` on `𝓀[L]` are
independent. -/
theorem lemma9_49_independent {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : ValuativeRel L) (uL : ValuativeRel L)
    (huL : uL ∈ @extensions K L _ _ _
      (uniqExtSup K L (@ValuativeRel.comap K L _ _ v (algebraMap K L)))) :
    ∃ v' ∈ @extensions K L _ _ _ (@ValuativeRel.comap K L _ _ v (algebraMap K L)),
      finestCommonCoarsening v v' = uL ∧
      ∃ (hv : v.IsCoarsening uL) (hv' : v'.IsCoarsening uL), letI := uL
        IsIndependent (residueValuativeRelOfIsCoarsening v uL hv)
          (residueValuativeRelOfIsCoarsening v' uL hv') := by
  obtain ⟨v', hv'_ext, hfcc⟩ := lemma9_49_finestCommonCoarsening v uL huL
  subst hfcc
  exact ⟨v', hv'_ext, rfl, isCoarsening_finestCommonCoarsening_left v v',
    isCoarsening_finestCommonCoarsening_right v v',
    isIndependent_residueValuativeRel_finestCommonCoarsening v v'⟩

/-! ### Henselian part of a valuation (Kuhlmann, §9.14) -/

/-- The **henselian part** of `v` on `K`: the coarsest common refinement of all coarsenings of `v`
with a unique extension to `Henselization K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14). -/
@[instance_reducible]
def henselianPart {K : Type u} [Field K] (v : ValuativeRel K) : ValuativeRel K :=
  letI := v; uniqExtSup K (Henselization K) v

/-- The henselian part of `v` is a coarsening of `v` (Kuhlmann, §9.14). -/
lemma isCoarsening_henselianPart {K : Type u} [Field K] (v : ValuativeRel K) :
    v.IsCoarsening (henselianPart v) :=
  letI := v; isCoarsening_uniqExtSup K (Henselization K) v

/-- The henselian part of `v` is henselian
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14). -/
theorem isHenselian_henselianPart {K : Type u} [Field K] (v : ValuativeRel K) :
    @IsHenselian K _ (henselianPart v) := by
  let := v
  let Kh := Henselization K
  let vH : ValuativeRel Kh := inferInstance
  have hvH_ext : vH ∈ @extensions K Kh _ _ _ v :=
    (@mem_extensions K Kh _ _ _ v vH).mpr inferInstance
  let uK := henselianPart v
  obtain ⟨wH, hvH_wH, hwH_ext⟩ :=
    exists_isCoarsening_mem_extensions (isCoarsening_henselianPart v) hvH_ext
  have hsub_Kh : Subsingleton (@extensions K Kh _ _ _ uK) := lemma9_49_unique K Kh v
  have hwH_hens : @IsHenselian Kh _ wH :=
    @isHenselian_of_isCoarsening Kh _ vH inferInstance wH hvH_wH
  rw [@isHenselian_iff_subsingleton_extensions_algebraicClosure K _ uK]
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  let φ : Kh →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra Kh (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower K Kh (AlgebraicClosure K) := .of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  have : Algebra.IsAlgebraic Kh (AlgebraicClosure K) := ⟨fun x ↦ isAlgebraic_iff_isIntegral.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.tower_top)⟩
  have hmem_wH (w : @extensions K (AlgebraicClosure K) _ _ _ uK) :
      w.1 ∈ @extensions Kh (AlgebraicClosure K) _ _ _ wH := by
    let r : ValuativeRel Kh :=
      @ValuativeRel.comap Kh (AlgebraicClosure K) _ _ w.1 (algebraMap Kh (AlgebraicClosure K))
    have hr_ext : r ∈ @extensions K Kh _ _ _ uK := ⟨fun x y ↦ by
      rw [@comap_vle_iff Kh (AlgebraicClosure K) _ _ w.1 (algebraMap Kh (AlgebraicClosure K)),
        ← IsScalarTower.algebraMap_apply K Kh (AlgebraicClosure K),
        ← IsScalarTower.algebraMap_apply K Kh (AlgebraicClosure K)]
      let := uK; let := w.1
      exact (w.2 : ValuativeExtension K (AlgebraicClosure K)).vle_iff_vle x y⟩
    have hr_eq : r = wH := congrArg (fun u : @extensions K Kh _ _ _ uK ↦ u.1)
      (@Subsingleton.elim _ hsub_Kh ⟨r, hr_ext⟩ ⟨wH, hwH_ext⟩)
    rw [← hr_eq]
    let := r; let := w.1
    exact ⟨fun a b ↦ (@comap_vle_iff Kh (AlgebraicClosure K) _ _ w.1
      (algebraMap Kh (AlgebraicClosure K)) a b).symm⟩
  have hsub_alg : Subsingleton (@extensions Kh (AlgebraicClosure K) _ _ _ wH) :=
    @IsHenselian.subsingleton_extensions Kh (AlgebraicClosure K) _ _ _ _ wH hwH_hens
  exact congrArg (fun u : @extensions Kh (AlgebraicClosure K) _ _ _ wH ↦ u.1)
    (@Subsingleton.elim _ hsub_alg
      (⟨w₁.1, hmem_wH w₁⟩ : @extensions Kh (AlgebraicClosure K) _ _ _ wH) ⟨w₂.1, hmem_wH w₂⟩)

/-- Every henselian coarsening `w` of `v` is a coarsening of `henselianPart v` (Kuhlmann, §9.14). -/
theorem henselianPart_isCoarsening_of_isHenselian {K : Type u} [Field K]
    (v w : ValuativeRel K) (hvw : v.IsCoarsening w) (hw : @IsHenselian K _ w) :
    (henselianPart v).IsCoarsening w := by
  let := v
  exact coarseningSup_isCoarsening v (uniqExtFamily K (Henselization K) v) (fun _ h ↦ h.1)
    ⟨_, trivialValuativeRel_mem_uniqExtFamily K (Henselization K) v⟩ w
    ⟨hvw, @IsHenselian.subsingleton_extensions K (Henselization K) _ _ _ _ w hw⟩

end ValuativeRel

end
