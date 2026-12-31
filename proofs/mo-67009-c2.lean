import OMAStatements.S_mo_67009_c2

namespace OMA.S_mo_67009_c2

open Coalgebra HopfAlgebra
open scoped TensorProduct

/- 把 1 分解到两个互补理想中。反过来，取同时从左右零化 J 的所有元素。 -/
private theorem complement_iff {R : Type} [Ring R] (J : TwoSidedIdeal R) :
    (∃ L : TwoSidedIdeal R, IsCompl L J) ↔
      ∃ e : R, 1 - e ∈ J ∧ ∀ a ∈ J, a * e = 0 ∧ e * a = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    have h1 : (1 : R) ∈ L ⊔ J := (TwoSidedIdeal.one_mem_iff _).mpr hL.sup_eq_top
    obtain ⟨e, he, b, hb, hsum⟩ := TwoSidedIdeal.mem_sup.mp h1
    have hz (x : R) (hx : x ∈ L) (hy : x ∈ J) : x = 0 := by
      have h : x ∈ L ⊓ J := ⟨hx, hy⟩
      rw [hL.inf_eq_bot, TwoSidedIdeal.mem_bot] at h
      exact h
    refine ⟨e, ?_, fun a ha => ⟨hz _ (L.mul_mem_left a e he) (J.mul_mem_right a e ha),
      hz _ (L.mul_mem_right e a he) (J.mul_mem_left e a ha)⟩⟩
    rwa [← hsum, add_sub_cancel_left]
  · rintro ⟨e, he, hzero⟩
    let L : TwoSidedIdeal R := TwoSidedIdeal.mk'
      {x : R | ∀ a ∈ J, a * x = 0 ∧ x * a = 0}
      (fun _ _ => ⟨mul_zero _, zero_mul _⟩)
      (by
        intro x y hx hy a ha
        simp only [mul_add, add_mul, (hx a ha).1, (hx a ha).2, (hy a ha).1, (hy a ha).2,
          add_zero, and_self])
      (by
        intro x hx a ha
        simp only [mul_neg, neg_mul, (hx a ha).1, (hx a ha).2, neg_zero, and_self])
      (by
        intro x y hy a ha
        exact ⟨(mul_assoc a x y).symm.trans (hy _ (J.mul_mem_right a x ha)).1,
          by rw [mul_assoc, (hy a ha).2, mul_zero]⟩)
      (by
        intro x y hx a ha
        exact ⟨by rw [← mul_assoc, (hx a ha).1, zero_mul],
          (mul_assoc x y a).trans (hx _ (J.mul_mem_left y a ha)).2⟩)
    have hmem (x : R) : x ∈ L ↔ ∀ a ∈ J, a * x = 0 ∧ x * a = 0 :=
      TwoSidedIdeal.mem_mk' ..
    refine ⟨L, disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr ?_⟩
    · intro x hx
      obtain ⟨hxL, hxJ⟩ : x ∈ L ∧ x ∈ J := hx
      have h := ((hmem x).mp hxL (1 - e) he).2
      rw [mul_sub, mul_one, (hzero x hxJ).1, sub_zero] at h
      exact h
    · apply (TwoSidedIdeal.one_mem_iff _).mp
      exact TwoSidedIdeal.mem_sup.mpr ⟨e, (hmem e).mpr hzero, 1 - e, he, add_sub_cancel ..⟩

variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V)

private theorem act_mul (a b : H) :
    act ρ (a * b) = act ρ b * act ρ a :=
  congrArg MulOpposite.unop ((actionHom ρ).map_mul a b)

private theorem act_id (a : H) :
    act ρ a LinearMap.id = counit (R := k) a • (LinearMap.id : Module.End k V) := by
  have ht (t : H ⊗[k] H) : tensorAct ρ t LinearMap.id =
      ρ (LinearMap.mul' k H ((antipode k).rTensor H t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add, map_add]
    | tmul x y =>
      change ρ (antipode k x) * (1 * ρ y) = ρ (antipode k x * y)
      rw [one_mul, map_mul]
  rw [act, LinearMap.comp_apply, ht, mul_antipode_rTensor_comul_apply, ρ.commutes]
  exact Algebra.algebraMap_eq_smul_one _

private theorem quotient_zero (a : H) :
    (annEnd ρ).ringCon.mk' a = 0 ↔ act ρ a = 0 := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk', annEnd, TwoSidedIdeal.mem_ker]
  change MulOpposite.op (act ρ a) = MulOpposite.op 0 ↔ _
  exact MulOpposite.op_injective.eq_iff

/- 由恒等映射上的作用将余单位降到商代数，核正是题中的 Ann(I)。 -/
private theorem splitting_iff [Nontrivial V] :
    Splits ρ ↔ ∃ e : H, counit (R := k) e = 1 ∧
      ∀ a : H, counit (R := k) a = 0 → act ρ (a * e) = 0 ∧ act ρ (e * a) = 0 := by
  let q := (annEnd ρ).ringCon.mk'
  have hid (a : H) : act ρ a LinearMap.id = 0 ↔ counit (R := k) a = 0 := by
    rw [act_id, smul_eq_zero, or_iff_left]
    exact (one_ne_zero : (1 : Module.End k V) ≠ 0)
  let ε := (Bialgebra.counitAlgHom k H).toRingHom
  have hd : (annEnd ρ).ringCon ≤ RingCon.ker ε := by
    intro x y h
    have hz : q (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact Quotient.sound h
    change counit (R := k) x = counit (R := k) y
    rw [← sub_eq_zero, ← map_sub, ← hid, (quotient_zero ρ _).mp hz]
    rfl
  let J : TwoSidedIdeal (QuotAlg ρ) := TwoSidedIdeal.ker ((annEnd ρ).ringCon.lift ε hd)
  have hJ (a : H) : q a ∈ J ↔ counit (R := k) a = 0 :=
    TwoSidedIdeal.mem_ker ((annEnd ρ).ringCon.lift ε hd)
  have hpre (a : H) : q a ∈ J ↔ act ρ a LinearMap.id = 0 := (hJ a).trans (hid a).symm
  have hs : Splits ρ ↔ ∃ L, IsCompl L J := by
    constructor
    · rintro ⟨L, K, hK, hL⟩
      have heq : K = J := by
        apply TwoSidedIdeal.ext
        intro x
        obtain ⟨a, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
        exact (hK a).trans (hpre a).symm
      exact ⟨L, heq ▸ hL⟩
    · rintro ⟨L, hL⟩
      exact ⟨L, J, hpre, hL⟩
  have hunit (e : H) : 1 - q e ∈ J ↔ counit (R := k) e = 1 := by
    rw [← map_one q, ← map_sub, hJ, map_sub, Bialgebra.counit_one, sub_eq_zero, eq_comm]
  have hprod (a b : H) : q a * q b = 0 ↔ act ρ (a * b) = 0 := by
    rw [← map_mul]
    exact quotient_zero ρ _
  rw [hs, complement_iff]
  constructor
  · rintro ⟨x, hx, hxJ⟩
    obtain ⟨e, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    refine ⟨e, (hunit e).mp hx, fun a ha => ?_⟩
    obtain ⟨h₁, h₂⟩ := hxJ (q a) ((hJ a).mpr ha)
    exact ⟨(hprod a e).mp h₁, (hprod e a).mp h₂⟩
  · rintro ⟨e, he, heJ⟩
    refine ⟨q e, (hunit e).mpr he, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    obtain ⟨h₁, h₂⟩ := heJ a ((hJ a).mp hx)
    exact ⟨(hprod a e).mpr h₁, (hprod e a).mpr h₂⟩

/- 已经固定的算子在后续余单位为 1 的作用下保持不变，因而可以依次处理
有限生成集的每个元素。这里只需要轨道条件中的存在性。 -/
private theorem common_projection [Module.Finite k V] (hc : OrbitCriterion ρ) :
    ∃ e : H, counit (R := k) e = 1 ∧ ∀ f, IsFixed ρ (act ρ e f) := by
  classical
  have step (s : Finset (Module.End k V)) :
      ∃ e : H, counit (R := k) e = 1 ∧ ∀ f ∈ s, IsFixed ρ (act ρ e f) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Bialgebra.counit_one, by simp⟩
    | @insert f s _ ih =>
      obtain ⟨e, he, hs⟩ := ih
      obtain ⟨p, ⟨hp, a, ha, hpa⟩, _⟩ := hc (act ρ e f)
      refine ⟨e * a, by rw [Bialgebra.counit_mul, he, ha, one_mul], ?_⟩
      intro g hg
      rw [act_mul, Module.End.mul_apply]
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · rwa [hpa]
      · rw [hs g hgs a, ha, one_smul]
        exact hs g hgs
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := k) (M := Module.End k V))
  obtain ⟨e, he, hfix⟩ := step s
  refine ⟨e, he, fun f a => ?_⟩
  have hf : f ∈ Submodule.span k (s : Set (Module.End k V)) := by rw [hs]; trivial
  induction hf using Submodule.span_induction with
  | mem g hg => exact hfix g hg a
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm c]

private theorem hopf_iff [Module.Finite k V] : Splits ρ ↔ OrbitCriterion ρ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · apply iff_of_true
    · exact ⟨⊥, ⊤, fun _ => iff_of_true (TwoSidedIdeal.mem_top _) (Subsingleton.elim _ _),
        isCompl_bot_top⟩
    · intro f
      exact ⟨f, ⟨fun _ => Subsingleton.elim _ _, 1, Bialgebra.counit_one,
        Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  rw [splitting_iff]
  constructor
  · rintro ⟨e, he, hz⟩ f
    refine ⟨act ρ e f, ⟨?_, e, he, rfl⟩, ?_⟩
    · intro a
      have h := (hz (a - counit (R := k) a • (1 : H)) (by simp)).2
      rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, sub_eq_zero, act_mul] at h
      exact DFunLike.congr_fun h f
    · rintro p ⟨hp, a, ha, rfl⟩
      have h := (hz (a - 1) (by simp [ha])).1
      rw [sub_mul, one_mul, map_sub, sub_eq_zero, act_mul] at h
      have hfixed := hp e
      rw [he, one_smul] at hfixed
      exact hfixed.symm.trans (DFunLike.congr_fun h f)
  · intro hc
    obtain ⟨e, he, hfix⟩ := common_projection ρ hc
    refine ⟨e, he, fun a ha => ⟨?_, ?_⟩⟩
    · apply LinearMap.ext
      intro f
      -- 两个归一化元素 e 与 (1 + a)e 都把 f 送到同一轨道中的不动点。
      have h : act ρ ((1 + a) * e) f = act ρ e f := by
        apply (hc f).unique
        · refine ⟨?_, (1 + a) * e, by simp [ha, he], rfl⟩
          rw [act_mul, Module.End.mul_apply]
          exact hfix _
        · exact ⟨hfix f, e, he, rfl⟩
      rw [add_mul, one_mul, map_add, LinearMap.add_apply, add_eq_left] at h
      exact h
    · apply LinearMap.ext
      intro f
      rw [act_mul, Module.End.mul_apply, hfix f a, ha, zero_smul]
      rfl

variable {G : Type} [Group G] (σ : Representation k G V)

/- 在群代数上逐项计算作用，保留任意域上的系数。 -/
private theorem act_single (g : G) (c : k) (f : Module.End k V) :
    act σ.asAlgebraHom (MonoidAlgebra.single g c) f = c • conjugate σ f g := by
  rw [act, LinearMap.comp_apply, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul]
  change σ.asAlgebraHom (antipode k (MonoidAlgebra.single g 1)) *
    (f * σ.asAlgebraHom (MonoidAlgebra.single g c)) = _
  simp [conjugate, mul_assoc]

private theorem fixed_iff_commute (p : Module.End k V) :
    IsFixed σ.asAlgebraHom p ↔ ∀ g : G, Commute p (σ g) := by
  constructor
  · intro hp g
    have h : conjugate σ p g = p := by
      simpa only [act_single, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
        using hp (MonoidAlgebra.single g 1)
    have h' := congrArg (fun x => σ g * x) h
    simp only [conjugate, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h'
    exact h'
  · intro hp a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
    | single g c =>
      rw [act_single, MonoidAlgebra.counit_single, CommSemiring.counit_apply, conjugate,
        mul_assoc, (hp g).eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem orbit_iff_affineSpan (f p : Module.End k V) :
    (∃ h : MonoidAlgebra k G, counit (R := k) h = 1 ∧ act σ.asAlgebraHom h f = p) ↔
      p ∈ affineSpan k (Set.range (conjugate σ f)) := by
  rw [mem_affineSpan_iff_eq_affineCombination]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hsum : ∑ g ∈ h.coeff.support, MonoidAlgebra.single g (h.coeff g) = h :=
      h.sum_coeff_single
    have hw : ∑ g ∈ h.coeff.support, h.coeff g = 1 := by
      have heq := congrArg (counit (R := k)) hsum
      simpa only [map_sum, MonoidAlgebra.counit_single, CommSemiring.counit_apply, hh] using heq
    refine ⟨h.coeff.support, h.coeff, hw, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    conv_lhs => rw [← hsum]
    simp only [map_sum, LinearMap.sum_apply, act_single]
  · rintro ⟨s, w, hw, rfl⟩
    refine ⟨∑ g ∈ s, MonoidAlgebra.single g (w g), ?_, ?_⟩
    · simpa only [map_sum, MonoidAlgebra.counit_single, CommSemiring.counit_apply] using hw
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      simp only [map_sum, LinearMap.sum_apply, act_single]

end OMA.S_mo_67009_c2

open OMA.S_mo_67009_c2

theorem OMA.solution : type_of% @OMA.S_mo_67009_c2.main := by
  constructor
  · intro k H V _ _ _ _ _ _ ρ
    exact hopf_iff ρ
  · intro k G V _ _ _ _ _ σ
    rw [hopf_iff]
    simp only [OrbitCriterion, fixed_iff_commute, orbit_iff_affineSpan]
