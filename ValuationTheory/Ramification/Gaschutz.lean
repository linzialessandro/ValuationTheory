/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProPGroup
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Gaschütz's Theorem for finite and profinite groups (Kuhlmann, §13.7)

Formalizes Gaschütz's Theorem (Theorem 13.25, finite and profinite cases) together with shared
complement helpers used for Schur–Zassenhaus in `FiniteSchurZassenhaus.lean` and
`ProfiniteComplements.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, Theorem 13.25 (pp. 334–335).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative commutatorElement

namespace ValuativeRel

section Helpers

theorem isComplement'_of_inf_mul {G : Type*} [Group G] {A B : Subgroup G}
    (hinf : A ⊓ B = ⊥) (hmul : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g) :
    Subgroup.IsComplement' A B := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h ↦ ?_, fun g ↦
    let ⟨a, ha, b, hb, hab⟩ := hmul g; ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩
  dsimp only at h
  have hmem : a₂⁻¹ * a₁ ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem ha₂) ha₁, by
    rw [show a₂⁻¹ * a₁ = b₂ * b₁⁻¹ by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]]
    exact B.mul_mem hb₂ (B.inv_mem hb₁)⟩
  rw [hinf, Subgroup.mem_bot, inv_mul_eq_one] at hmem; subst hmem
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))

theorem eq_one_of_isComplement' {G : Type*} [Group G] {A B : Subgroup G}
    (h : Subgroup.IsComplement' A B) {x : G} (ha : x ∈ A) (hb : x ∈ B) : x = 1 :=
  congrArg (fun p : A × B ↦ (p.1 : G)) (h.1 (show (⟨⟨x, ha⟩, ⟨1, B.one_mem⟩⟩ : A × B).1.1 * _ =
    (⟨⟨1, A.one_mem⟩, ⟨x, hb⟩⟩ : A × B).1.1 * _ by simp))

def conjSub {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] (g : G) : N →* N :=
  ⟨⟨fun n ↦ ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩, by ext; simp⟩,
    fun _ _ ↦ by ext; simp [mul_assoc]⟩

theorem conjSub_mul {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (g₁ g₂ : G) (n : N) : conjSub (g₁ * g₂) n = conjSub g₁ (conjSub g₂ n) := by
  ext; simp [conjSub, mul_assoc]

theorem conjSub_of_comm {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative N] (m n : N) : conjSub m.1 n = n := by
  ext; change m.1 * n.1 * m.1⁻¹ = n.1
  have hval : m.1 * n.1 = n.1 * m.1 := congrArg Subtype.val (mul_comm m n)
  rw [hval, mul_inv_cancel_right]

theorem mul_inv_mem_of_mk'_eq {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    {x y : G} (h : QuotientGroup.mk' K x = QuotientGroup.mk' K y) : x * y⁻¹ ∈ K :=
  (QuotientGroup.eq_one_iff _).mp
    (by change QuotientGroup.mk' K (x * y⁻¹) = 1; rw [map_mul, map_inv, h, mul_inv_cancel])

theorem mem_map_mk'_of_le {G : Type*} [Group G] {K H : Subgroup G} [K.Normal]
    (hKH : K ≤ H) (g : G) : QuotientGroup.mk' K g ∈ H.map (QuotientGroup.mk' K) ↔ g ∈ H :=
  ⟨fun ⟨h, hh, hqh⟩ ↦ by simpa using H.mul_mem (hKH (mul_inv_mem_of_mk'_eq hqh.symm)) hh,
   fun hg ↦ ⟨g, hg, rfl⟩⟩

theorem finite_quotient_open {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {U : Subgroup G} [U.Normal]
    (hU : IsOpen (U : Set G)) : Finite (G ⧸ U) :=
  have : DiscreteTopology (G ⧸ U) := (QuotientGroup.discreteTopology_iff (N := U)).mpr hU
  Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete

theorem isOpen_of_isComplement'_finite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} [Finite N] (H : ClosedSubgroup G)
    (hH : Subgroup.IsComplement' N H.toSubgroup) : IsOpen (H : Set G) :=
  have : H.toSubgroup.FiniteIndex := ⟨by rw [← hH.card_left]; exact Nat.card_pos.ne'⟩
  H.toSubgroup.isOpen_of_isClosed_of_finiteIndex H.isClosed'

theorem isOpen_comap_mk' {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Subgroup G} [U.Normal] (hU : IsOpen (U : Set G)) (H' : Subgroup (G ⧸ U)) :
    IsOpen ((H'.comap (QuotientGroup.mk' U) : Subgroup G) : Set G) :=
  Subgroup.isOpen_mono (fun u hu ↦ by
    change QuotientGroup.mk' U u ∈ H'
    have h1 : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    rw [h1]; exact H'.one_mem) hU

noncomputable def mulEquivMapOfInfBot {G : Type*} [Group G] {N U : Subgroup G}
    [U.Normal] (hUN : U ⊓ N = ⊥) : N ≃* N.map (QuotientGroup.mk' U) :=
  MulEquiv.ofBijective
    (((QuotientGroup.mk' U).comp N.subtype).codRestrict (N.map (QuotientGroup.mk' U))
      fun n ↦ ⟨n.1, n.2, rfl⟩)
    ⟨fun a b h ↦ Subtype.ext <| inv_mul_eq_one.mp <| Subgroup.mem_bot.mp <| hUN ▸
      ⟨(QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' U (a.1⁻¹ * b.1) = 1
        rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val h),
       N.mul_mem (N.inv_mem a.2) b.2⟩,
    fun ⟨_, n, hn, rfl⟩ ↦ ⟨⟨n, hn⟩, rfl⟩⟩

theorem isComplement'_comap_quotient {G : Type*} [Group G] {N U : Subgroup G} [U.Normal]
    (hUN : U ⊓ N = ⊥) {H' : Subgroup (G ⧸ U)}
    (hH' : Subgroup.IsComplement' (N.map (QuotientGroup.mk' U)) H') :
    Subgroup.IsComplement' N (H'.comap (QuotientGroup.mk' U)) :=
  isComplement'_of_inf_mul (eq_bot_iff.mpr fun g ⟨hgN, hgH⟩ ↦
    hUN ▸ ⟨(QuotientGroup.eq_one_iff g).mp (eq_one_of_isComplement' hH' ⟨g, hgN, rfl⟩ hgH), hgN⟩)
    fun g ↦ by
      obtain ⟨⟨⟨_, n, hn, rfl⟩, ⟨h', hh'⟩⟩, hmul⟩ := hH'.2 (QuotientGroup.mk' U g)
      dsimp only at hmul
      refine ⟨n, hn, n⁻¹ * g, ?_, mul_inv_cancel_left n g⟩
      change QuotientGroup.mk' U (n⁻¹ * g) ∈ H'
      rwa [map_mul, map_inv, ← hmul, inv_mul_cancel_left]

theorem isComplement'_map_quotient {G : Type*} [Group G] {N K H : Subgroup G} [K.Normal]
    (hKN : K ≤ N) (hH : Subgroup.IsComplement' N H) :
    Subgroup.IsComplement' (N.map (QuotientGroup.mk' K)) (H.map (QuotientGroup.mk' K)) :=
  isComplement'_of_inf_mul (eq_bot_iff.mpr fun _ ⟨⟨n, hn, hqn⟩, ⟨h, hh, hqh⟩⟩ ↦ by
    subst hqn
    have hh1 := eq_one_of_isComplement' hH
      (by simpa using N.mul_mem (hKN (mul_inv_mem_of_mk'_eq hqh)) hn) hh
    rw [← hqh, hh1, map_one]; rfl) fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hnh⟩ := hH.2 g
    exact ⟨_, ⟨n, hn, rfl⟩, _, ⟨h, hh, rfl⟩, by rw [← map_mul]; exact congrArg _ hnh⟩

theorem isComplement'_conj {G : Type*} [Group G] {N H : Subgroup G} [hN : N.Normal]
    (hH : Subgroup.IsComplement' N H) (x : G) :
    Subgroup.IsComplement' N (H.map (MulAut.conj x).toMonoidHom) :=
  isComplement'_of_inf_mul (eq_bot_iff.mpr fun _ ⟨hyN, ⟨h, hh, hmul⟩⟩ ↦ by
    subst hmul
    have h1 := eq_one_of_isComplement' hH (by simpa using hN.conj_mem _ hyN x⁻¹)
      (by simpa [mul_assoc] using hh)
    have hh1 : h = 1 := by simpa [mul_assoc] using h1
    change x * h * x⁻¹ = 1; rw [hh1]; group) fun y ↦ by
    obtain ⟨⟨⟨m, hm⟩, ⟨h, hh⟩⟩, hmh⟩ := hH.2 (x⁻¹ * y * x); dsimp only at hmh
    refine ⟨x * m * x⁻¹, hN.conj_mem m hm x, x * h * x⁻¹, ⟨h, hh, rfl⟩, ?_⟩
    calc x * m * x⁻¹ * (x * h * x⁻¹) = x * (m * h) * x⁻¹ := by group
      _ = x * (x⁻¹ * y * x) * x⁻¹ := by rw [hmh]
      _ = y := by group

end Helpers

section Gaschutz

/-- **Kuhlmann, §13.7, Theorem 13.25 (Gaschütz's Theorem, finite case)**:
Let `G` be a finite group, `N ≤ G₀ ≤ G` with `N` normal in `G` and abelian, and
`Nat.Coprime G₀.index (Nat.card N)`. If `N` has a complement in `G₀`, then `N` has a
complement in `G`. -/
theorem exists_complement_of_finite_abelian_normal_of_coprime_index
    {G : Type*} [Group G] [Finite G]
    {G₀ N : Subgroup G} [hN : N.Normal] (hNG₀ : N ≤ G₀) [IsMulCommutative N]
    (hcop : Nat.Coprime G₀.index (Nat.card N))
    (h₀ : ∃ H₀ : Subgroup G₀, Subgroup.IsComplement' (N.subgroupOf G₀) H₀) :
    ∃ H : Subgroup G, Subgroup.IsComplement' N H := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨H₀, hH₀⟩ := h₀; have hH₀' := hH₀.symm
  let π : G₀ → N := fun x ↦ ⟨((hH₀'.equiv x).2 : G₀).1, (hH₀'.equiv x).2.2⟩
  have hπ_H₀ : ∀ x : G₀, x * ⟨(π x : G), hNG₀ (π x).2⟩⁻¹ ∈ H₀ := fun x ↦ by
    rw [show x * ⟨(π x : G), hNG₀ (π x).2⟩⁻¹ = ((hH₀'.equiv x).1 : G₀) from
      (eq_mul_inv_of_mul_eq (hH₀'.equiv_fst_mul_equiv_snd x)).symm]
    exact (hH₀'.equiv x).1.2
  have hπ_uniq : ∀ (h : H₀) (n : N), π (h * ⟨n.1, hNG₀ n.2⟩) = n := fun h n ↦
    Subtype.ext (congrArg (fun p : H₀ × N.subgroupOf G₀ ↦ (p.2 : G₀).1)
      (hH₀'.equiv.apply_symm_apply (h, ⟨⟨n.1, hNG₀ n.2⟩, n.2⟩)))
  have hπ_mul : ∀ a b : G₀, π (a * b) = conjSub b.1⁻¹ (π a) * π b := fun a b ↦ by
    let h₁ : H₀ := ⟨a * ⟨(π a : G), hNG₀ (π a).2⟩⁻¹, hπ_H₀ a⟩
    let h₂ : H₀ := ⟨b * ⟨(π b : G), hNG₀ (π b).2⟩⁻¹, hπ_H₀ b⟩
    have ha : a.1 = h₁.1.1 * (π a).1 := by simp [h₁]
    have hb : b.1 = h₂.1.1 * (π b).1 := by simp [h₂]
    have hconj : conjSub h₂.1.1⁻¹ (π a) = conjSub b.1⁻¹ (π a) := by
      rw [show b.1⁻¹ = ((π b)⁻¹ : N).1 * h₂.1.1⁻¹ by rw [hb, mul_inv_rev]; rfl,
        conjSub_mul, conjSub_of_comm (π b)⁻¹]
    have hab : a * b = (h₁ * h₂ : H₀) *
        ⟨(conjSub b.1⁻¹ (π a) * π b : N).1, hNG₀ (conjSub b.1⁻¹ (π a) * π b).2⟩ := by
      rw [← hconj]; ext; simp [ha, hb, conjSub, mul_assoc]
    rw [hab, hπ_uniq]
  let Q := Quotient (QuotientGroup.rightRel G₀); have : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = G₀.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel G₀)
  let mulR : G → Q → Q := fun g ↦ Quotient.lift (fun x ↦ Quotient.mk'' (x * g))
    fun x y hxy ↦ Quotient.sound <| by
      change QuotientGroup.rightRel G₀ x y at hxy; change QuotientGroup.rightRel G₀ (x * g) (y * g)
      rw [QuotientGroup.rightRel_apply] at hxy ⊢; simpa [mul_assoc] using hxy
  let act : G → Q ≃ Q := fun g ↦ ⟨mulR g, mulR g⁻¹,
    fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [mulR],
    fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [mulR]⟩
  have hact_mul : ∀ (g h : G) (q : Q), act (g * h) q = act h (act g q) := fun g h q ↦
    Quotient.inductionOn' q fun _ ↦ by simp [act, mulR, mul_assoc]
  let c : Q → G → G₀ := fun q g ↦
    ⟨q.out * g * (act g q).out⁻¹, (QuotientGroup.rightRel_apply.mp <| Quotient.eq''.mp <| by
      change Quotient.mk'' (act g q).out = act g (Quotient.mk'' q.out)
      rw [Quotient.out_eq', Quotient.out_eq'])⟩
  have hc_mul : ∀ (q : Q) (g h : G), c q (g * h) = c q g * c (act g q) h := fun q g h ↦ by
    ext; simp [c, hact_mul, mul_assoc]
  let φ : G → N := fun g ↦ ∏ q : Q, conjSub (act g q).out⁻¹ (π (c q g))
  have hφ_mul : ∀ g h : G, φ (g * h) = conjSub h⁻¹ (φ g) * φ h := fun g h ↦ by
    dsimp only [φ]
    calc ∏ q : Q, conjSub (act (g * h) q).out⁻¹ (π (c q (g * h)))
        = (∏ q : Q, conjSub ((act (g * h) q).out⁻¹ * (c (act g q) h).1⁻¹) (π (c q g))) *
            (∏ q : Q, conjSub (act (g * h) q).out⁻¹ (π (c (act g q) h))) := by
          simp_rw [hc_mul, hπ_mul, map_mul, ← conjSub_mul, Finset.prod_mul_distrib]
      _ = conjSub h⁻¹ (∏ q : Q, conjSub (act g q).out⁻¹ (π (c q g))) *
            (∏ q : Q, conjSub (act h q).out⁻¹ (π (c q h))) := by
          congr 1
          · rw [map_prod]; refine Finset.prod_congr rfl fun q _ ↦ ?_
            rw [← conjSub_mul, show (act (g * h) q).out⁻¹ * (c (act g q) h).1⁻¹ =
              h⁻¹ * (act g q).out⁻¹ by simp [c, hact_mul, mul_assoc]]
          · exact Fintype.prod_equiv (act g) _ _ fun q ↦ by rw [hact_mul]
  have hφ_N : ∀ n : N, φ n.1 = n ^ G₀.index := fun n ↦ by
    have hact_n : ∀ q : Q, act n.1 q = q := fun q ↦ by
      rw [← Quotient.out_eq' q]; exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
        simpa [mul_assoc] using hNG₀ (hN.conj_mem n.1⁻¹ (N.inv_mem n.2) q.out)
    have hc_n : ∀ q : Q, c q n.1 = ⟨(conjSub q.out n).1, hNG₀ (conjSub q.out n).2⟩ := fun q ↦ by
      ext; simp [c, hact_n, conjSub]
    calc φ n.1 = ∏ _q : Q, n := Finset.prod_congr rfl fun q _ ↦ by
          rw [hact_n, hc_n, show π ⟨(conjSub q.out n).1, _⟩ = conjSub q.out n by
            simpa using hπ_uniq 1 (conjSub q.out n), ← conjSub_mul, inv_mul_cancel]
          ext; simp [conjSub]
      _ = n ^ G₀.index := by rw [Finset.prod_const, Finset.card_univ, hcardQ]
  have hφ1 : φ 1 = 1 := by change φ (1 : N).1 = 1; rw [hφ_N, one_pow]
  let H : Subgroup G :=
    { carrier := {g : G | φ g = 1}, one_mem' := hφ1
      mul_mem' := fun {g h} hg hh ↦ by change φ (g * h) = 1; rw [hφ_mul, hg, hh, map_one, one_mul]
      inv_mem' := fun {g} hg ↦ by
        have h1 : φ (g⁻¹ * g) = 1 := by rw [inv_mul_cancel]; exact hφ1
        rw [hφ_mul, hg, mul_one] at h1
        have h2 := congrArg (conjSub g) h1
        rw [← conjSub_mul, mul_inv_cancel, map_one] at h2; simpa [conjSub] using h2 }
  have hpow : Function.Bijective (fun n : N ↦ n ^ G₀.index) := (powCoprime hcop.symm).bijective
  refine ⟨H, (isComplement'_of_inf_mul (eq_bot_iff.mpr fun x ⟨hxH, hxN⟩ ↦ Subgroup.mem_bot.mpr <|
    congrArg (Subtype.val : N → G) (hpow.1 (show (⟨x, hxN⟩ : N) ^ G₀.index = (1 : N) ^ G₀.index by
      rw [← hφ_N ⟨x, hxN⟩, one_pow]; exact hxH))) fun g ↦ ?_).symm⟩
  obtain ⟨n, hn⟩ := hpow.2 (φ g); dsimp only at hn
  refine ⟨g * n.1⁻¹, ?_, n.1, n.2, inv_mul_cancel_right g n.1⟩
  change φ (g * n.1⁻¹) = 1
  rw [hφ_mul, inv_inv, conjSub_of_comm n (φ g),
    show φ n.1⁻¹ = (n ^ G₀.index)⁻¹ by change φ (n⁻¹ : N).1 = _; rw [hφ_N, inv_pow],
    hn, mul_inv_cancel]

/-- **Kuhlmann, §13.7, Theorem 13.25 (Gaschütz's Theorem, profinite case)**:
Let `G` be a profinite group, `G₀` a closed subgroup of `G`, and `N ≤ G₀` a finite abelian normal
subgroup of `G` whose order is coprime to the index `(G : G₀)` (i.e. coprime to the index of the
image of `G₀` in every finite quotient `G ⧸ U`). If `N` has a closed complement in `G₀`, then `N`
has an open (hence closed) complement in `G`. -/
theorem exists_open_complement_of_profinite_finite_abelian_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {G₀ : ClosedSubgroup G} {N : Subgroup G} [hN : N.Normal] [Finite N]
    [IsMulCommutative N] (hNG₀ : N ≤ G₀.toSubgroup)
    (hcop : ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
      Nat.Coprime (G₀.toSubgroup.map (QuotientGroup.mk' U)).index (Nat.card N))
    (h₀ : ∃ H₀ : ClosedSubgroup G₀,
      Subgroup.IsComplement' (N.subgroupOf G₀.toSubgroup) H₀.toSubgroup) :
    ∃ H : ClosedSubgroup G, Subgroup.IsComplement' N H.toSubgroup ∧ IsOpen (H : Set G) := by
  obtain ⟨H₀, hH₀⟩ := h₀
  have : Finite (N.subgroupOf G₀.toSubgroup) :=
    Finite.of_injective (fun x : N.subgroupOf G₀.toSubgroup ↦ (⟨x.1.1, x.2⟩ : N))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : N → G) h))
  have : IsTopologicalGroup G₀ := inferInstanceAs (IsTopologicalGroup G₀.toSubgroup)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_of_isComplement'_finite H₀ hH₀)
  obtain ⟨U, hUV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV_open
    (show (1 : G₀) ∈ Subtype.val ⁻¹' V by rw [hV_eq]; exact H₀.one_mem)
  have hUG₀ : ∀ g : G₀, (g : G) ∈ U.toSubgroup → g ∈ H₀ := fun g hg ↦ by
    have : g ∈ Subtype.val ⁻¹' V := hUV hg; rwa [hV_eq] at this
  have hUN : U.toSubgroup ⊓ N = ⊥ := eq_bot_iff.mpr fun g ⟨hgU, hgN⟩ ↦ Subgroup.mem_bot.mpr <|
    congrArg (Subtype.val : G₀ → G) (eq_one_of_isComplement' hH₀ hgN (hUG₀ ⟨g, hNG₀ hgN⟩ hgU))
  let q := QuotientGroup.mk' U.toSubgroup
  have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
  let G₀' := G₀.toSubgroup.map q; let N' := N.map q
  have : N'.Normal := hN.map q (QuotientGroup.mk'_surjective _)
  let eN := mulEquivMapOfInfBot hUN
  have : IsMulCommutative N' := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := eN.surjective x; obtain ⟨b, rfl⟩ := eN.surjective y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hcop' : Nat.Coprime G₀'.index (Nat.card N') := by
    rw [← Nat.card_congr eN.toEquiv]; exact hcop U.toSubgroup U.isOpen'
  let H₀' : Subgroup G₀' := ((H₀.toSubgroup.map G₀.toSubgroup.subtype).map q).subgroupOf G₀'
  have hcomp' : Subgroup.IsComplement' (N'.subgroupOf G₀') H₀' :=
    isComplement'_of_inf_mul (eq_bot_iff.mpr fun ⟨_, _⟩
      ⟨⟨n, hnN, hqn⟩, ⟨_, ⟨h, hhH₀, rfl⟩, hqh⟩⟩ ↦ by
      subst hqn
      have hdiff : h.1 * n⁻¹ ∈ U.toSubgroup := mul_inv_mem_of_mk'_eq hqh
      have hnH₀ : (⟨n, hNG₀ hnN⟩ : G₀) ∈ H₀.toSubgroup := by
        have h1 := H₀.toSubgroup.mul_mem (H₀.toSubgroup.inv_mem hhH₀)
          (hUG₀ (h * ⟨n⁻¹, hNG₀ (N.inv_mem hnN)⟩) hdiff)
        rw [inv_mul_cancel_left] at h1
        have h2 := H₀.toSubgroup.inv_mem h1
        rwa [show (⟨n⁻¹, hNG₀ (N.inv_mem hnN)⟩ : G₀)⁻¹ = ⟨n, hNG₀ hnN⟩ by ext; simp] at h2
      have hn1 : n = 1 := congrArg (Subtype.val : G₀ → G) (eq_one_of_isComplement' hH₀ hnN hnH₀)
      ext; simp [hn1]) fun ⟨_, g, hgG₀, rfl⟩ ↦ by
      obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hnh⟩ := hH₀.2 ⟨g, hgG₀⟩
      exact ⟨⟨q n.1, ⟨n.1, n.2, rfl⟩⟩, ⟨n.1, hn, rfl⟩, ⟨q h.1, ⟨h.1, h.2, rfl⟩⟩,
        ⟨h.1, ⟨h, hh, rfl⟩, rfl⟩, Subtype.ext <| by
          change q n.1 * q h.1 = q g; rw [← map_mul]; exact congrArg q (congrArg Subtype.val hnh)⟩
  obtain ⟨H', hH'⟩ := exists_complement_of_finite_abelian_normal_of_coprime_index
    (Subgroup.map_mono hNG₀) hcop' ⟨H₀', hcomp'⟩
  have hH_open := isOpen_comap_mk' U.isOpen' H'
  exact ⟨⟨H'.comap q, (⟨H'.comap q, hH_open⟩ : OpenSubgroup G).isClosed⟩,
    isComplement'_comap_quotient hUN hH', hH_open⟩

end Gaschutz

end ValuativeRel
