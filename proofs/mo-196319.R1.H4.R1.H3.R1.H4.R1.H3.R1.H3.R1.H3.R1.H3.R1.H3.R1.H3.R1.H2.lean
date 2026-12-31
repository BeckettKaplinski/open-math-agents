import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

private noncomputable def liftVec {d : ℕ} (r2 : ℝ) (x : Space d) : Space (d + 1) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (fun i => if h : i.1 < d then Real.sqrt 2 * x ⟨i.1, h⟩ else Real.sqrt (1 - 2 * r2))

private noncomputable def eLast (d : ℕ) : Space (d + 1) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

private lemma liftVec_inner {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) (x y : Space d) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsplit :
      (∑ i : Fin (d + 1), liftVec r2 y i * liftVec r2 x i) =
      (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) +
      Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta]
    · simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
        not_false_eq_true]
  have hR : (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
      2 * ∑ i : Fin d, y i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
      _ = 2 * (y i * x i) := by rw [h2]
  have htt : Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) = 1 - 2 * r2 := by
    rw [← sq]; exact ht_sq
  simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]

private lemma liftVec_norm_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) {x : Space d}
    (hx : ‖x‖ ^ 2 = r2) : ‖liftVec r2 x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, liftVec_inner hr2, real_inner_self_eq_norm_sq, hx]; ring

private lemma liftVec_inner_eq_one_sub_dist_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y : Space d} (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 1 - dist x y ^ 2 := by
  rw [liftVec_inner hr2, dist_eq_norm, norm_sub_sq_real, hx, hy]; ring

private lemma liftVec_inner_eLast {d : ℕ} (r2 : ℝ) (x : Space d) :
    ⟪liftVec r2 x, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
  rw [real_inner_comm, eLast, EuclideanSpace.inner_single_left]
  simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
    not_false_eq_true, one_mul, RCLike.conj_to_real]

private def IsConePolar {d : ℕ} (r2 : ℝ) (S : Finset (Space d)) : Prop :=
  ∀ w ∈ Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d))),
    (∀ s ∈ S, 0 ≤ ⟪w, liftVec r2 s⟫) →
    0 ≤ ⟪w, eLast d⟫ ∧ (1 - 2 * r2) * ‖w‖ ^ 2 ≤ ⟪w, eLast d⟫ ^ 2

private lemma cone_polar_join_saturation {d : ℕ} {r2 : ℝ} {X A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1)
    (hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))) +
            Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))) = d + 1)
    (hpolA : IsConePolar r2 A) (hpolB : IsConePolar r2 B) :
    ∃ XA XB : Finset (Space d),
      XA.Nonempty ∧ XB.Nonempty ∧ Disjoint XA XB ∧ XA ∪ XB = X ∧
      ∀ a ∈ XA, ∀ b ∈ XB, dist a b = 1 := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have h12r2_pos : 0 < 1 - 2 * r2 := by linarith
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hAX ha)) (hnorm b (hBX hb)),
          hjoin a ha b hb]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UA UB := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB; exact inner_self_eq_zero.mp (hUA_UB_orth z hzA z hzB)
  have hsup_top : UA ⊔ UB = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    rw [h, hdim, finrank_euclideanSpace_fin]
  have hdecomp : ∀ z : Space (d + 1), ∃ uA ∈ UA, ∃ uB ∈ UB, z = uA + uB := by
    intro z
    have hz : z ∈ UA ⊔ UB := hsup_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hz with ⟨uA, huA, uB, huB, hEq⟩
    exact ⟨uA, huA, uB, huB, hEq.symm⟩
  have hsplit_pt : ∀ p ∈ X, liftVec r2 p ∈ UA ∨ liftVec r2 p ∈ UB := by
    intro p hp
    obtain ⟨uA, huA, uB, huB, hpEq⟩ := hdecomp (liftVec r2 p)
    have hA_ge : ∀ a ∈ A, 0 ≤ ⟪uA, liftVec r2 a⟫ := by
      intro a ha
      have h0 : ⟪uB, liftVec r2 a⟫ = 0 := by
        rw [real_inner_comm]; exact hUA_UB_orth (liftVec r2 a) (Submodule.subset_span ⟨a, ha, rfl⟩) uB huB
      have hEq : ⟪uA, liftVec r2 a⟫ = ⟪liftVec r2 p, liftVec r2 a⟫ := by
        rw [hpEq, inner_add_left, h0, add_zero]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm a (hAX ha))]
      have hd := hdiam p hp a (hAX ha)
      nlinarith [dist_nonneg (x := p) (y := a)]
    have hB_ge : ∀ b ∈ B, 0 ≤ ⟪uB, liftVec r2 b⟫ := by
      intro b hb
      have h0 : ⟪uA, liftVec r2 b⟫ = 0 :=
        hUA_UB_orth uA huA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hEq : ⟪uB, liftVec r2 b⟫ = ⟪liftVec r2 p, liftVec r2 b⟫ := by
        rw [hpEq, inner_add_left, h0, zero_add]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm b (hBX hb))]
      have hd := hdiam p hp b (hBX hb)
      nlinarith [dist_nonneg (x := p) (y := b)]
    obtain ⟨hxA_nn, hnormA_le⟩ := hpolA uA huA hA_ge
    obtain ⟨hxB_nn, hnormB_le⟩ := hpolB uB huB hB_ge
    have hsum_e : ⟪uA, eLast d⟫ + ⟪uB, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
      rw [← inner_add_left, ← hpEq, liftVec_inner_eLast]
    have hnorm_sum : ‖uA‖ ^ 2 + ‖uB‖ ^ 2 = 1 := by
      have h1 : ‖liftVec r2 p‖ ^ 2 = 1 := liftVec_norm_sq hr2 (hnorm p hp)
      rw [hpEq, norm_add_sq_real, hUA_UB_orth uA huA uB huB] at h1
      linarith
    have hprod : ⟪uA, eLast d⟫ * ⟪uB, eLast d⟫ = 0 := by
      have hsq : (⟪uA, eLast d⟫ + ⟪uB, eLast d⟫) ^ 2 = 1 - 2 * r2 := by rw [hsum_e, ht_sq]
      nlinarith
    rcases mul_eq_zero.mp hprod with hA0 | hB0
    · rw [hA0] at hnormA_le
      have huA0 : uA = 0 := by
        have hle0 : ‖uA‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uA‖]
        have h0 : ‖uA‖ = 0 := by nlinarith [norm_nonneg uA]
        exact norm_eq_zero.mp h0
      right
      rw [hpEq, huA0, zero_add]; exact huB
    · rw [hB0] at hnormB_le
      have huB0 : uB = 0 := by
        have hle0 : ‖uB‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uB‖]
        have h0 : ‖uB‖ = 0 := by nlinarith [norm_nonneg uB]
        exact norm_eq_zero.mp h0
      left
      rw [hpEq, huB0, add_zero]; exact huA
  let XA : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UA)
  let XB : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UB)
  refine ⟨XA, XB, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨a, Finset.mem_filter.mpr ⟨hAX ha, Submodule.subset_span ⟨a, ha, rfl⟩⟩⟩
  · obtain ⟨b, hb⟩ := hBne
    exact ⟨b, Finset.mem_filter.mpr ⟨hBX hb, Submodule.subset_span ⟨b, hb, rfl⟩⟩⟩
  · rw [Finset.disjoint_left]
    intro p hpA hpB
    have hpX : p ∈ X := (Finset.mem_filter.mp hpA).1
    have h0 : liftVec r2 p = 0 :=
      (Submodule.disjoint_def.mp hdisj_U) (liftVec r2 p) (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
    have h1 := liftVec_norm_sq hr2 (hnorm p hpX)
    rw [h0, norm_zero] at h1; norm_num at h1
  · ext p
    simp only [Finset.mem_union, XA, XB, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hsplit_pt p hp with hA | hB
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, hB⟩
  · intro a ha b hb
    have haX := (Finset.mem_filter.mp ha).1
    have hbX := (Finset.mem_filter.mp hb).1
    have horth := hUA_UB_orth (liftVec r2 a) (Finset.mem_filter.mp ha).2 (liftVec r2 b) (Finset.mem_filter.mp hb).2
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a haX) (hnorm b hbX)] at horth
    nlinarith [dist_nonneg (x := a) (y := b)]

private lemma clique_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {K : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ K, ‖x‖ ^ 2 = r2)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card ∧
    IsConePolar r2 K := by
  have horth : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ⟪liftVec r2 x, liftVec r2 y⟫ = 0 := by
    intro x hx y hy hne
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy), hclique x hx y hy hne]
    norm_num
  have hli : LinearIndependent ℝ (fun x : K => liftVec r2 x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα x
    have h0 : ⟪∑ y : K, α y • liftVec r2 y.1, liftVec r2 x.1⟫ = 0 := by rw [hα, inner_zero_left]
    rw [sum_inner] at h0
    rw [Finset.sum_eq_single x] at h0
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2),
        mul_one] at h0
      exact h0
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hrange : Set.range (fun x : K => liftVec r2 x.1) = (liftVec r2) '' (K : Set (Space d)) := by
    ext z; simp [Set.mem_range, Set.mem_image]
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨hdim, ?_⟩
  intro w hw hge
  have hw_span : w ∈ Submodule.span ℝ (Set.range (fun x : K => liftVec r2 x.1)) := hrange ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
  rcases hw_span with ⟨α, hα⟩
  have hα_eq : ∀ x : K, α x = ⟪w, liftVec r2 x.1⟫ := by
    intro x
    rw [← hα, sum_inner, Finset.sum_eq_single x]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2), mul_one]
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hα_nn : ∀ x : K, 0 ≤ α x := fun x => by rw [hα_eq x]; exact hge x.1 x.2
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (∑ x : K, α x) * Real.sqrt (1 - 2 * r2) := by
    rw [← hα, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, liftVec_inner_eLast]
  have hwnorm : ‖w‖ ^ 2 = ∑ x : K, (α x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hα, sum_inner]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single x]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2)]
      ring
    · intro y _ hyx
      rw [real_inner_smul_right, horth x.1 x.2 y.1 y.2 (fun h => hyx (Subtype.ext h.symm)),
        mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hsum_sq_le : (∑ x : K, (α x) ^ 2) ≤ (∑ x : K, α x) ^ 2 := by
    have hsub : (∑ x : K, α x) ^ 2 - (∑ x : K, (α x) ^ 2) =
        ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y := by
      rw [sq, Finset.sum_mul]
      have h1 : (∑ x : K, α x * ∑ y : K, α y) =
          ∑ x : K, ((α x) ^ 2 + ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun y => α x * α y) (Finset.mem_univ x), sq]
      rw [h1, Finset.sum_add_distrib]; ring
    have hnn : 0 ≤ ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y :=
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => mul_nonneg (hα_nn x) (hα_nn y)))
    linarith
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (Finset.sum_nonneg (fun x _ => hα_nn x)) ht_nn
  · rw [hwe, hwnorm, mul_pow, ht_sq]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]

private lemma mk4_sym_alg {a0 sc x y z ac ax ay az : ℝ}
    (hsc : 0 < sc)
    (hax : ax + a0 * x = 0) (hay : ay + a0 * y = 0) (haz : az + a0 * z = 0)
    (hd0 : ac * sc + ax * x + ay * y + az * z + a0 = 0)
    (hsum1 : ac + ax + ay + az + a0 = 1)
    (hnorm1 : ac * ac + ax * ax + ay * ay + az * az + a0 * a0 +
      2 * a0 * (ac * sc + ax * x + ay * y + az * z) = 1) :
    let Ssum := sc + x + y + z
    let Qsum := sc ^ 2 + x ^ 2 + y ^ 2 + z ^ 2
    ((1 - Qsum) - (Ssum - 1) ^ 2) * sc = 2 * (Ssum - 1) * (1 - Qsum) := by
  intro Ssum Qsum
  have hsc_ne : sc ≠ 0 := hsc.ne'
  have hax' : ax = -(a0 * x) := by linarith only [hax]
  have hay' : ay = -(a0 * y) := by linarith only [hay]
  have haz' : az = -(a0 * z) := by linarith only [haz]
  have hac_mul : ac * sc = -a0 * (1 - x ^ 2 - y ^ 2 - z ^ 2) := by
    rw [hax', hay', haz'] at hd0; linarith only [hd0]
  have hac : ac = -a0 * ((1 - Qsum) / sc + sc) := by
    have h1 : (ac - (-a0 * ((1 - Qsum) / sc + sc))) * sc = 0 := by
      have h2 : (-a0 * ((1 - Qsum) / sc + sc)) * sc = -a0 * (1 - x ^ 2 - y ^ 2 - z ^ 2) := by
        dsimp only [Qsum]; field_simp [hsc_ne]; ring
      linarith only [hac_mul, h2]
    linarith only [(mul_eq_zero.mp h1).resolve_right hsc_ne]
  have hnorm_a : a0 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) = 1 := by
    have hmul : (ac * ac + ax * ax + ay * ay + az * az + a0 * a0 +
        2 * a0 * (ac * sc + ax * x + ay * y + az * z) -
        a0 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc))) * sc ^ 2 = 0 := by
      rw [hac, hax', hay', haz']
      dsimp only [Qsum]; field_simp [hsc_ne]; ring
    have hEq := (mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hsc).ne'
    linarith only [hnorm1, hEq]
  have ha0_ne : a0 ≠ 0 := by
    intro h0; rw [h0] at hnorm_a; norm_num at hnorm_a
  have hsum_simp : -a0 * ((Ssum - 1) + (1 - Qsum) / sc) = 1 := by
    rw [hac, hax', hay', haz'] at hsum1
    dsimp only [Ssum]; linarith only [hsum1]
  have hsq_eq : a0 ^ 2 * ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 =
      a0 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) := by
    have h1 : (-a0 * ((Ssum - 1) + (1 - Qsum) / sc)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsum_simp
    nlinarith only [h1, hnorm_a]
  have hcancel : ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 = (1 - Qsum) / sc * ((1 - Qsum) / sc + sc) :=
    mul_left_cancel₀ (sq_pos_of_ne_zero ha0_ne).ne' hsq_eq
  have hmul2 : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 =
      ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 := congrArg (· * sc ^ 2) hcancel
  have h1 : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 = ((Ssum - 1) * sc + (1 - Qsum)) ^ 2 := by
    field_simp [hsc_ne]
  have h2 : ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 = (1 - Qsum) * ((1 - Qsum) + sc ^ 2) := by
    field_simp [hsc_ne]
  rw [h1, h2] at hmul2
  have h3 : sc * (((1 - Qsum) - (Ssum - 1) ^ 2) * sc - 2 * (Ssum - 1) * (1 - Qsum)) = 0 := by
    linarith only [hmul2]
  linarith only [(mul_eq_zero.mp h3).resolve_left hsc_ne]

private lemma mk4_cone_neg_alg {s a1 a2 a3 a4 β : ℝ}
    (hs_pos : 0 < s) (hcubic : 6 * s ^ 3 - 4 * s + 1 = 0)
    (hβ_pos : 0 < β)
    (hw1 : 0 ≤ a1 - β * s) (hw2 : 0 ≤ a2 - β * s)
    (hw3 : 0 ≤ a3 - β * s) (hw4 : 0 ≤ a4 - β * s)
    (hw0 : 0 ≤ (a1 + a2 + a3 + a4) * s - β) :
    0 ≤ a1 + a2 + a3 + a4 - β ∧
    a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + β ^ 2 - 2 * β * s * (a1 + a2 + a3 + a4) ≤
      (a1 + a2 + a3 + a4 - β) ^ 2 := by
  have hs_gt : (1 : ℝ) / 4 < s := by
    have hpos3 : 0 < s ^ 3 := pow_pos hs_pos 3; linarith only [hcubic, hpos3]
  let d1 : ℝ := a1 - β * s
  let d2 : ℝ := a2 - β * s
  let d3 : ℝ := a3 - β * s
  let d4 : ℝ := a4 - β * s
  have hdsum : β * (1 - 4 * s ^ 2) ≤ s * (d1 + d2 + d3 + d4) := by
    have hid : s * (d1 + d2 + d3 + d4) - β * (1 - 4 * s ^ 2) = (a1 + a2 + a3 + a4) * s - β := by
      dsimp only [d1, d2, d3, d4]; ring
    linarith only [hw0, hid]
  have hsum_nn : 0 ≤ a1 + a2 + a3 + a4 - β := by
    have hid : a1 + a2 + a3 + a4 - β = d1 + d2 + d3 + d4 + β * (4 * s - 1) := by
      dsimp only [d1, d2, d3, d4]; ring
    rw [hid]; nlinarith only [hw1, hw2, hw3, hw4, hβ_pos, hs_gt]
  refine ⟨hsum_nn, ?_⟩
  have hdiff : (a1 + a2 + a3 + a4 - β) ^ 2 -
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + β ^ 2 - 2 * β * s * (a1 + a2 + a3 + a4)) =
      2 * (d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4 +
        β * (4 * s - 1) * (d1 + d2 + d3 + d4) + 2 * β ^ 2 * s * (5 * s - 2)) := by
    dsimp only [d1, d2, d3, d4]; ring
  have hnonneg_s : 0 ≤ s * (β * (4 * s - 1) * (d1 + d2 + d3 + d4) + 2 * β ^ 2 * s * (5 * s - 2)) := by
    have h1 : β * (4 * s - 1) * (β * (1 - 4 * s ^ 2)) ≤
        β * (4 * s - 1) * (s * (d1 + d2 + d3 + d4)) :=
      mul_le_mul_of_nonneg_left hdsum (by nlinarith only [hβ_pos, hs_gt])
    have h2 : β * (4 * s - 1) * (β * (1 - 4 * s ^ 2)) + s * (2 * β ^ 2 * s * (5 * s - 2)) =
        -(β ^ 2 * (6 * s ^ 3 - 4 * s + 1)) := by ring
    rw [hcubic, mul_zero, neg_zero] at h2
    linarith only [h1, h2]
  have hnonneg2 : 0 ≤ β * (4 * s - 1) * (d1 + d2 + d3 + d4) + 2 * β ^ 2 * s * (5 * s - 2) := by
    nlinarith only [hnonneg_s, hs_pos]
  have hdd : 0 ≤ d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4 := by
    nlinarith only [hw1, hw2, hw3, hw4]
  linarith only [hdiff, hnonneg2, hdd]

private lemma mk4_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {v : Fin 9 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ i : Fin 9, ‖v i‖ ^ 2 = r2)
    (hcl : ∀ i j : Fin 4, i ≠ j → dist (v ⟨i.1 + 1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1)
    (h0 : ∀ i : Fin 4, dist (v 0) (v ⟨i.1 + 5, by omega⟩) = 1 ∧ dist (v 0) (v ⟨i.1 + 1, by omega⟩) < 1)
    (hsh : ∀ i j : Fin 4, if i = j then dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) < 1
      else dist (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) ≤ 5) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) = 5 ∧
    IsConePolar r2 (Finset.univ.image v) := by
  let S : Finset (Space d) := Finset.univ.image v
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 9 → Space (d + 1) := fun i => liftVec r2 (v i)
  have hu_mem : ∀ i : Fin 9, u i ∈ U := fun i =>
    Submodule.subset_span ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), rfl⟩
  have hu_sq : ∀ i : Fin 9, ⟪u i, u i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm i)]
  have hu_norm : ∀ i : Fin 9, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i)
    nlinarith only [h1, norm_nonneg (u i)]
  have horth : ∀ i j : Fin 9, dist (v i) (v j) = 1 → ⟪u i, u j⟫ = 0 := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j), hd]; norm_num
  have hpos : ∀ i j : Fin 9, dist (v i) (v j) < 1 → 0 < ⟪u i, u j⟫ := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]
  have o12 : ⟪u 1, u 2⟫ = 0 := horth 1 2 (hcl 0 1 (by decide))
  have o13 : ⟪u 1, u 3⟫ = 0 := horth 1 3 (hcl 0 2 (by decide))
  have o14 : ⟪u 1, u 4⟫ = 0 := horth 1 4 (hcl 0 3 (by decide))
  have o23 : ⟪u 2, u 3⟫ = 0 := horth 2 3 (hcl 1 2 (by decide))
  have o24 : ⟪u 2, u 4⟫ = 0 := horth 2 4 (hcl 1 3 (by decide))
  have o34 : ⟪u 3, u 4⟫ = 0 := horth 3 4 (hcl 2 3 (by decide))
  have h21 : ⟪u 2, u 1⟫ = 0 := by rw [real_inner_comm]; exact o12
  have h31 : ⟪u 3, u 1⟫ = 0 := by rw [real_inner_comm]; exact o13
  have h41 : ⟪u 4, u 1⟫ = 0 := by rw [real_inner_comm]; exact o14
  have h32 : ⟪u 3, u 2⟫ = 0 := by rw [real_inner_comm]; exact o23
  have h42 : ⟪u 4, u 2⟫ = 0 := by rw [real_inner_comm]; exact o24
  have h43 : ⟪u 4, u 3⟫ = 0 := by rw [real_inner_comm]; exact o34
  have o50 : ⟪u 5, u 0⟫ = 0 := by rw [real_inner_comm]; exact horth 0 5 (h0 0).1
  have o60 : ⟪u 6, u 0⟫ = 0 := by rw [real_inner_comm]; exact horth 0 6 (h0 1).1
  have o70 : ⟪u 7, u 0⟫ = 0 := by rw [real_inner_comm]; exact horth 0 7 (h0 2).1
  have o80 : ⟪u 8, u 0⟫ = 0 := by rw [real_inner_comm]; exact horth 0 8 (h0 3).1
  have o52 : ⟪u 5, u 2⟫ = 0 := horth 5 2 (by simpa using hsh 0 1)
  have o53 : ⟪u 5, u 3⟫ = 0 := horth 5 3 (by simpa using hsh 0 2)
  have o54 : ⟪u 5, u 4⟫ = 0 := horth 5 4 (by simpa using hsh 0 3)
  have p51 : 0 < ⟪u 5, u 1⟫ := hpos 5 1 (by simpa using hsh 0 0)
  have o61 : ⟪u 6, u 1⟫ = 0 := horth 6 1 (by simpa using hsh 1 0)
  have o63 : ⟪u 6, u 3⟫ = 0 := horth 6 3 (by simpa using hsh 1 2)
  have o64 : ⟪u 6, u 4⟫ = 0 := horth 6 4 (by simpa using hsh 1 3)
  have p62 : 0 < ⟪u 6, u 2⟫ := hpos 6 2 (by simpa using hsh 1 1)
  have o71 : ⟪u 7, u 1⟫ = 0 := horth 7 1 (by simpa using hsh 2 0)
  have o72 : ⟪u 7, u 2⟫ = 0 := horth 7 2 (by simpa using hsh 2 1)
  have o74 : ⟪u 7, u 4⟫ = 0 := horth 7 4 (by simpa using hsh 2 3)
  have p73 : 0 < ⟪u 7, u 3⟫ := hpos 7 3 (by simpa using hsh 2 2)
  have o81 : ⟪u 8, u 1⟫ = 0 := horth 8 1 (by simpa using hsh 3 0)
  have o82 : ⟪u 8, u 2⟫ = 0 := horth 8 2 (by simpa using hsh 3 1)
  have o83 : ⟪u 8, u 3⟫ = 0 := horth 8 3 (by simpa using hsh 3 2)
  have p84 : 0 < ⟪u 8, u 4⟫ := hpos 8 4 (by simpa using hsh 3 3)
  let s1 : ℝ := ⟪u 0, u 1⟫
  let s2 : ℝ := ⟪u 0, u 2⟫
  let s3 : ℝ := ⟪u 0, u 3⟫
  let s4 : ℝ := ⟪u 0, u 4⟫
  have hs1_pos : 0 < s1 := hpos 0 1 (h0 0).2
  have hs2_pos : 0 < s2 := hpos 0 2 (h0 1).2
  have hs3_pos : 0 < s3 := hpos 0 3 (h0 2).2
  have hs4_pos : 0 < s4 := hpos 0 4 (h0 3).2
  have h10 : ⟪u 1, u 0⟫ = s1 := real_inner_comm _ _
  have h20 : ⟪u 2, u 0⟫ = s2 := real_inner_comm _ _
  have h30 : ⟪u 3, u 0⟫ = s3 := real_inner_comm _ _
  have h40 : ⟪u 4, u 0⟫ = s4 := real_inner_comm _ _
  let r0 : Space (d + 1) := u 0 - (s1 • u 1 + s2 • u 2 + s3 • u 3 + s4 • u 4)
  have hr0_sq : ‖r0‖ ^ 2 = 1 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r0, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hu_sq, o12, o13, o14, o23, o24, o34,
      h21, h31, h41, h32, h42, h43, h10, h20, h30, h40]
    dsimp only [s1, s2, s3, s4]
    ring
  have hr0_ne : r0 ≠ 0 := by
    intro hzero
    have hdot : ⟪u 5, r0⟫ = 0 := by rw [hzero, inner_zero_right]
    simp only [r0, inner_sub_right, inner_add_right, real_inner_smul_right, o50, o52, o53, o54] at hdot
    nlinarith only [hdot, p51, hs1_pos]
  have hQ_lt : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2 < 1 := by
    have hpos_r : 0 < ‖r0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr0_ne)
    linarith only [hr0_sq, hpos_r]
  have hli : LinearIndependent ℝ ![u 1, u 2, u 3, u 4, u 0] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0 = 0 := by
      simpa [Fin.sum_univ_five] using hα
    have d1 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0, u 1⟫ = 0 := by rw [hsum, inner_zero_left]
    have d2 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0, u 2⟫ = 0 := by rw [hsum, inner_zero_left]
    have d3 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0, u 3⟫ = 0 := by rw [hsum, inner_zero_left]
    have d4 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0, u 4⟫ = 0 := by rw [hsum, inner_zero_left]
    have d0 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 4 + α 4 • u 0, u 0⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, o13, o14, o23, o24, o34,
      h21, h31, h41, h32, h42, h43, h10, h20, h30, h40] at d1 d2 d3 d4 d0
    have ha0 : α 0 = -(α 4 * s1) := by
      change α 0 * 1 + α 1 * 0 + α 2 * 0 + α 3 * 0 + α 4 * s1 = 0 at d1; linarith only [d1]
    have ha1 : α 1 = -(α 4 * s2) := by
      change α 0 * 0 + α 1 * 1 + α 2 * 0 + α 3 * 0 + α 4 * s2 = 0 at d2; linarith only [d2]
    have ha2 : α 2 = -(α 4 * s3) := by
      change α 0 * 0 + α 1 * 0 + α 2 * 1 + α 3 * 0 + α 4 * s3 = 0 at d3; linarith only [d3]
    have ha3 : α 3 = -(α 4 * s4) := by
      change α 0 * 0 + α 1 * 0 + α 2 * 0 + α 3 * 1 + α 4 * s4 = 0 at d4; linarith only [d4]
    have ha4 : α 4 = 0 := by
      have h' : α 4 * (1 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2)) = 0 := by
        rw [ha0, ha1, ha2, ha3] at d0; linarith only [d0]
      exact (mul_eq_zero.mp h').resolve_right (by linarith only [hQ_lt])
    intro i; fin_cases i <;> simp [ha0, ha1, ha2, ha3, ha4]
  let V5 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 1, u 2, u 3, u 4, u 0])
  have hV5_le : V5 ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hfinV5 : Module.finrank ℝ V5 = 5 := by rw [finrank_span_eq_card hli]; simp
  have hdim_ge : 5 ≤ Module.finrank ℝ U := hfinV5 ▸ Submodule.finrank_mono hV5_le
  have hdim_eq : Module.finrank ℝ U = 5 := by dsimp only [U, S] at hdim_ge ⊢; omega
  have hV5_eq : V5 = U := Submodule.eq_of_le_of_finrank_eq hV5_le (by rw [hfinV5, hdim_eq])
  have hexpand : ∀ z ∈ U, ∃ a1 a2 a3 a4 a0 : ℝ,
      z = a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4 + a0 • u 0 := by
    intro z hz
    have hz' : z ∈ V5 := hV5_eq.symm ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    rcases hz' with ⟨α, hα⟩
    refine ⟨α 0, α 1, α 2, α 3, α 4, ?_⟩
    simpa [Fin.sum_univ_five] using hα.symm
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith only [hr2])
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith only [hr2])
  have hcoords_e : ∀ (z : Space (d + 1)) (a1 a2 a3 a4 a0 : ℝ),
      z = a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4 + a0 • u 0 →
      ⟪z, eLast d⟫ = (a1 + a2 + a3 + a4 + a0) * Real.sqrt (1 - 2 * r2) := by
    intro z a1 a2 a3 a4 a0 hzeq
    rw [hzeq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast,
      liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  have hcoords_norm : ∀ (z : Space (d + 1)) (a1 a2 a3 a4 a0 : ℝ),
      z = a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4 + a0 • u 0 →
      ⟪z, z⟫ = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a0 * a0 +
        2 * a0 * (a1 * s1 + a2 * s2 + a3 * s3 + a4 * s4) := by
    intro z a1 a2 a3 a4 a0 hzeq
    rw [hzeq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu_sq, o12, o13, o14, o23, o24, o34, h21, h31, h41, h32, h42, h43, h10, h20, h30, h40]
    dsimp only [s1, s2, s3, s4]
    ring
  have hcoords_sum1 : ∀ (i : Fin 9) (a1 a2 a3 a4 a0 : ℝ),
      u i = a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4 + a0 • u 0 →
      a1 + a2 + a3 + a4 + a0 = 1 := by
    intro i a1 a2 a3 a4 a0 hieq
    have h1 := hcoords_e (u i) a1 a2 a3 a4 a0 hieq
    rw [liftVec_inner_eLast] at h1
    exact mul_right_cancel₀ ht_pos.ne' (by linarith only [h1])
  let Ssum : ℝ := s1 + s2 + s3 + s4
  let Qsum : ℝ := s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2
  have heq_s1 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s1 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a1, a2, a3, a4, a0, h5eq⟩ := hexpand (u 5) (hu_mem 5)
    have d2 : a2 + a0 * s2 = 0 := by
      have h := o52; rw [h5eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, h42] at h
      change a1 * 0 + a2 * 1 + a3 * 0 + a4 * 0 + a0 * s2 = 0 at h; linarith only [h]
    have d3 : a3 + a0 * s3 = 0 := by
      have h := o53; rw [h5eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, h43] at h
      change a1 * 0 + a2 * 0 + a3 * 1 + a4 * 0 + a0 * s3 = 0 at h; linarith only [h]
    have d4 : a4 + a0 * s4 = 0 := by
      have h := o54; rw [h5eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o14, o24, o34] at h
      change a1 * 0 + a2 * 0 + a3 * 0 + a4 * 1 + a0 * s4 = 0 at h; linarith only [h]
    have d0 : a1 * s1 + a2 * s2 + a3 * s3 + a4 * s4 + a0 = 0 := by
      have h := o50; rw [h5eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h10, h20, h30, h40] at h; linarith only [h]
    have hsum1 := hcoords_sum1 5 a1 a2 a3 a4 a0 h5eq
    have hnorm1 : a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a0 * a0 +
        2 * a0 * (a1 * s1 + a2 * s2 + a3 * s3 + a4 * s4) = 1 := by
      rw [← hcoords_norm (u 5) a1 a2 a3 a4 a0 h5eq, hu_sq 5]
    exact mk4_sym_alg hs1_pos d2 d3 d4 d0 hsum1 hnorm1
  have heq_s2 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s2 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a1, a2, a3, a4, a0, h6eq⟩ := hexpand (u 6) (hu_mem 6)
    have d1 : a1 + a0 * s1 = 0 := by
      have h := o61; rw [h6eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, h41] at h
      change a1 * 1 + a2 * 0 + a3 * 0 + a4 * 0 + a0 * s1 = 0 at h; linarith only [h]
    have d3 : a3 + a0 * s3 = 0 := by
      have h := o63; rw [h6eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, h43] at h
      change a1 * 0 + a2 * 0 + a3 * 1 + a4 * 0 + a0 * s3 = 0 at h; linarith only [h]
    have d4 : a4 + a0 * s4 = 0 := by
      have h := o64; rw [h6eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o14, o24, o34] at h
      change a1 * 0 + a2 * 0 + a3 * 0 + a4 * 1 + a0 * s4 = 0 at h; linarith only [h]
    have d0 : a2 * s2 + a1 * s1 + a3 * s3 + a4 * s4 + a0 = 0 := by
      have h := o60; rw [h6eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h10, h20, h30, h40] at h; linarith only [h]
    have hsum1 : a2 + a1 + a3 + a4 + a0 = 1 := by
      have h := hcoords_sum1 6 a1 a2 a3 a4 a0 h6eq; linarith only [h]
    have hnorm1 : a2 * a2 + a1 * a1 + a3 * a3 + a4 * a4 + a0 * a0 +
        2 * a0 * (a2 * s2 + a1 * s1 + a3 * s3 + a4 * s4) = 1 := by
      have h := hcoords_norm (u 6) a1 a2 a3 a4 a0 h6eq; rw [hu_sq 6] at h; linarith only [h]
    have hres := mk4_sym_alg hs2_pos d1 d3 d4 d0 hsum1 hnorm1
    have hS : s2 + s1 + s3 + s4 = Ssum := by dsimp only [Ssum]; ring
    have hQ : s2 ^ 2 + s1 ^ 2 + s3 ^ 2 + s4 ^ 2 = Qsum := by dsimp only [Qsum]; ring
    simpa only [hS, hQ] using hres
  have heq_s3 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s3 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a1, a2, a3, a4, a0, h7eq⟩ := hexpand (u 7) (hu_mem 7)
    have d1 : a1 + a0 * s1 = 0 := by
      have h := o71; rw [h7eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, h41] at h
      change a1 * 1 + a2 * 0 + a3 * 0 + a4 * 0 + a0 * s1 = 0 at h; linarith only [h]
    have d2 : a2 + a0 * s2 = 0 := by
      have h := o72; rw [h7eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, h42] at h
      change a1 * 0 + a2 * 1 + a3 * 0 + a4 * 0 + a0 * s2 = 0 at h; linarith only [h]
    have d4 : a4 + a0 * s4 = 0 := by
      have h := o74; rw [h7eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o14, o24, o34] at h
      change a1 * 0 + a2 * 0 + a3 * 0 + a4 * 1 + a0 * s4 = 0 at h; linarith only [h]
    have d0 : a3 * s3 + a1 * s1 + a2 * s2 + a4 * s4 + a0 = 0 := by
      have h := o70; rw [h7eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h10, h20, h30, h40] at h; linarith only [h]
    have hsum1 : a3 + a1 + a2 + a4 + a0 = 1 := by
      have h := hcoords_sum1 7 a1 a2 a3 a4 a0 h7eq; linarith only [h]
    have hnorm1 : a3 * a3 + a1 * a1 + a2 * a2 + a4 * a4 + a0 * a0 +
        2 * a0 * (a3 * s3 + a1 * s1 + a2 * s2 + a4 * s4) = 1 := by
      have h := hcoords_norm (u 7) a1 a2 a3 a4 a0 h7eq; rw [hu_sq 7] at h; linarith only [h]
    have hres := mk4_sym_alg hs3_pos d1 d2 d4 d0 hsum1 hnorm1
    have hS : s3 + s1 + s2 + s4 = Ssum := by dsimp only [Ssum]; ring
    have hQ : s3 ^ 2 + s1 ^ 2 + s2 ^ 2 + s4 ^ 2 = Qsum := by dsimp only [Qsum]; ring
    simpa only [hS, hQ] using hres
  have heq_s4 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s4 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a1, a2, a3, a4, a0, h8eq⟩ := hexpand (u 8) (hu_mem 8)
    have d1 : a1 + a0 * s1 = 0 := by
      have h := o81; rw [h8eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, h41] at h
      change a1 * 1 + a2 * 0 + a3 * 0 + a4 * 0 + a0 * s1 = 0 at h; linarith only [h]
    have d2 : a2 + a0 * s2 = 0 := by
      have h := o82; rw [h8eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, h42] at h
      change a1 * 0 + a2 * 1 + a3 * 0 + a4 * 0 + a0 * s2 = 0 at h; linarith only [h]
    have d3 : a3 + a0 * s3 = 0 := by
      have h := o83; rw [h8eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, h43] at h
      change a1 * 0 + a2 * 0 + a3 * 1 + a4 * 0 + a0 * s3 = 0 at h; linarith only [h]
    have d0 : a4 * s4 + a1 * s1 + a2 * s2 + a3 * s3 + a0 = 0 := by
      have h := o80; rw [h8eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h10, h20, h30, h40] at h; linarith only [h]
    have hsum1 : a4 + a1 + a2 + a3 + a0 = 1 := by
      have h := hcoords_sum1 8 a1 a2 a3 a4 a0 h8eq; linarith only [h]
    have hnorm1 : a4 * a4 + a1 * a1 + a2 * a2 + a3 * a3 + a0 * a0 +
        2 * a0 * (a4 * s4 + a1 * s1 + a2 * s2 + a3 * s3) = 1 := by
      have h := hcoords_norm (u 8) a1 a2 a3 a4 a0 h8eq; rw [hu_sq 8] at h; linarith only [h]
    have hres := mk4_sym_alg hs4_pos d1 d2 d3 d0 hsum1 hnorm1
    have hS : s4 + s1 + s2 + s3 = Ssum := by dsimp only [Ssum]; ring
    have hQ : s4 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = Qsum := by dsimp only [Qsum]; ring
    simpa only [hS, hQ] using hres
  have hS_ne1 : Ssum - 1 ≠ 0 := by
    intro hzero; rw [hzero] at heq_s1; nlinarith only [heq_s1, hQ_lt, hs1_pos]
  have hcoeff_ne0 : (1 - Qsum) - (Ssum - 1) ^ 2 ≠ 0 := by
    intro hzero; rw [hzero, zero_mul] at heq_s1
    have h1 : (Ssum - 1) * (1 - Qsum) ≠ 0 := mul_ne_zero hS_ne1 (by linarith only [hQ_lt])
    apply h1; linarith only [heq_s1]
  have hs12 : s1 = s2 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s1 - s2) = 0 := by linarith only [heq_s1, heq_s2]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hs13 : s1 = s3 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s1 - s3) = 0 := by linarith only [heq_s1, heq_s3]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hs14 : s1 = s4 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s1 - s4) = 0 := by linarith only [heq_s1, heq_s4]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hcubic : 6 * s1 ^ 3 - 4 * s1 + 1 = 0 := by
    have hS : Ssum = 4 * s1 := by dsimp only [Ssum]; linarith only [hs12, hs13, hs14]
    have hQ : Qsum = 4 * s1 ^ 2 := by dsimp only [Qsum]; rw [← hs12, ← hs13, ← hs14]; ring
    rw [hS, hQ] at heq_s1; nlinarith only [heq_s1]
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 9, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  obtain ⟨a1, a2, a3, a4, a0, hweq⟩ := hexpand w hw
  have h2_5 : ⟪u 2, u 5⟫ = 0 := by rw [real_inner_comm]; exact o52
  have h3_5 : ⟪u 3, u 5⟫ = 0 := by rw [real_inner_comm]; exact o53
  have h4_5 : ⟪u 4, u 5⟫ = 0 := by rw [real_inner_comm]; exact o54
  have h0_5 : ⟪u 0, u 5⟫ = 0 := by rw [real_inner_comm]; exact o50
  have h1_5 : 0 < ⟪u 1, u 5⟫ := by rw [real_inner_comm]; exact p51
  have h1_6 : ⟪u 1, u 6⟫ = 0 := by rw [real_inner_comm]; exact o61
  have h3_6 : ⟪u 3, u 6⟫ = 0 := by rw [real_inner_comm]; exact o63
  have h4_6 : ⟪u 4, u 6⟫ = 0 := by rw [real_inner_comm]; exact o64
  have h0_6 : ⟪u 0, u 6⟫ = 0 := by rw [real_inner_comm]; exact o60
  have h2_6 : 0 < ⟪u 2, u 6⟫ := by rw [real_inner_comm]; exact p62
  have h1_7 : ⟪u 1, u 7⟫ = 0 := by rw [real_inner_comm]; exact o71
  have h2_7 : ⟪u 2, u 7⟫ = 0 := by rw [real_inner_comm]; exact o72
  have h4_7 : ⟪u 4, u 7⟫ = 0 := by rw [real_inner_comm]; exact o74
  have h0_7 : ⟪u 0, u 7⟫ = 0 := by rw [real_inner_comm]; exact o70
  have h3_7 : 0 < ⟪u 3, u 7⟫ := by rw [real_inner_comm]; exact p73
  have h1_8 : ⟪u 1, u 8⟫ = 0 := by rw [real_inner_comm]; exact o81
  have h2_8 : ⟪u 2, u 8⟫ = 0 := by rw [real_inner_comm]; exact o82
  have h3_8 : ⟪u 3, u 8⟫ = 0 := by rw [real_inner_comm]; exact o83
  have h0_8 : ⟪u 0, u 8⟫ = 0 := by rw [real_inner_comm]; exact o80
  have h4_8 : 0 < ⟪u 4, u 8⟫ := by rw [real_inner_comm]; exact p84
  have ha1_nn : 0 ≤ a1 := by
    have h5 := hge_u 5
    rw [hweq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      h2_5, h3_5, h4_5, h0_5] at h5; nlinarith only [h5, h1_5]
  have ha2_nn : 0 ≤ a2 := by
    have h6 := hge_u 6
    rw [hweq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      h1_6, h3_6, h4_6, h0_6] at h6; nlinarith only [h6, h2_6]
  have ha3_nn : 0 ≤ a3 := by
    have h7 := hge_u 7
    rw [hweq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      h1_7, h2_7, h4_7, h0_7] at h7; nlinarith only [h7, h3_7]
  have ha4_nn : 0 ≤ a4 := by
    have h8 := hge_u 8
    rw [hweq, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      h1_8, h2_8, h3_8, h0_8] at h8; nlinarith only [h8, h4_8]
  have hwe : ⟪w, eLast d⟫ = (a1 + a2 + a3 + a4 + a0) * Real.sqrt (1 - 2 * r2) :=
    hcoords_e w a1 a2 a3 a4 a0 hweq
  by_cases ha0_nn : 0 ≤ a0
  · have hnorm_le : ‖w‖ ≤ a1 + a2 + a3 + a4 + a0 := by
      calc
        ‖w‖ = ‖(a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4) + a0 • u 0‖ := by rw [hweq]
        _ ≤ ‖a1 • u 1 + a2 • u 2 + a3 • u 3 + a4 • u 4‖ + ‖a0 • u 0‖ := norm_add_le _ _
        _ ≤ (‖a1 • u 1 + a2 • u 2 + a3 • u 3‖ + ‖a4 • u 4‖) + ‖a0 • u 0‖ := by
          linarith only [norm_add_le (a1 • u 1 + a2 • u 2 + a3 • u 3) (a4 • u 4)]
        _ ≤ ((‖a1 • u 1 + a2 • u 2‖ + ‖a3 • u 3‖) + ‖a4 • u 4‖) + ‖a0 • u 0‖ := by
          linarith only [norm_add_le (a1 • u 1 + a2 • u 2) (a3 • u 3)]
        _ ≤ (((‖a1 • u 1‖ + ‖a2 • u 2‖) + ‖a3 • u 3‖) + ‖a4 • u 4‖) + ‖a0 • u 0‖ := by
          linarith only [norm_add_le (a1 • u 1) (a2 • u 2)]
        _ = a1 + a2 + a3 + a4 + a0 := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha1_nn, abs_of_nonneg ha2_nn,
            abs_of_nonneg ha3_nn, abs_of_nonneg ha4_nn, abs_of_nonneg ha0_nn, hu_norm, mul_one]
    refine ⟨by rw [hwe]; exact mul_nonneg (by linarith only [ha1_nn, ha2_nn, ha3_nn, ha4_nn, ha0_nn]) ht_pos.le, ?_⟩
    rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (a1 + a2 + a3 + a4 + a0) ^ 2 := by nlinarith only [hnorm_le, norm_nonneg w]
    nlinarith only [hsq, hr2]
  · let β : ℝ := -a0
    have hβ_pos : 0 < β := by dsimp only [β]; linarith only [ha0_nn]
    have hw1 : 0 ≤ a1 - β * s1 := by
      have h := hge_u 1; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, h41] at h
      change 0 ≤ a1 * 1 + a2 * 0 + a3 * 0 + a4 * 0 + a0 * s1 at h
      dsimp only [β]; linarith only [h]
    have hw2 : 0 ≤ a2 - β * s1 := by
      have h := hge_u 2; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, h42] at h
      change 0 ≤ a1 * 0 + a2 * 1 + a3 * 0 + a4 * 0 + a0 * s2 at h
      dsimp only [β]; rw [← hs12] at h; linarith only [h]
    have hw3 : 0 ≤ a3 - β * s1 := by
      have h := hge_u 3; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, h43] at h
      change 0 ≤ a1 * 0 + a2 * 0 + a3 * 1 + a4 * 0 + a0 * s3 at h
      dsimp only [β]; rw [← hs13] at h; linarith only [h]
    have hw4 : 0 ≤ a4 - β * s1 := by
      have h := hge_u 4; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o14, o24, o34] at h
      change 0 ≤ a1 * 0 + a2 * 0 + a3 * 0 + a4 * 1 + a0 * s4 at h
      dsimp only [β]; rw [← hs14] at h; linarith only [h]
    have hw0 : 0 ≤ (a1 + a2 + a3 + a4) * s1 - β := by
      have h := hge_u 0; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h10, h20, h30, h40] at h
      rw [← hs12, ← hs13, ← hs14] at h; dsimp only [β]; linarith only [h]
    have hwnorm : ‖w‖ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + β ^ 2 - 2 * β * s1 * (a1 + a2 + a3 + a4) := by
      rw [← real_inner_self_eq_norm_sq, hcoords_norm w a1 a2 a3 a4 a0 hweq, ← hs12, ← hs13, ← hs14]
      dsimp only [β]; ring
    obtain ⟨hsum_nn, hkey⟩ := mk4_cone_neg_alg hs1_pos hcubic hβ_pos hw1 hw2 hw3 hw4 hw0
    have hsum_eq : a1 + a2 + a3 + a4 + a0 = a1 + a2 + a3 + a4 - β := by dsimp only [β]; ring
    refine ⟨by rw [hwe, hsum_eq]; exact mul_nonneg hsum_nn ht_pos.le, ?_⟩
    rw [hwe, hwnorm, hsum_eq, mul_pow, ht_sq]
    nlinarith only [hkey, hr2]

lemma prove_H2 : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r2 X A Q v _ hr2 hAX hQX _ hA2 _ hnorm hdiam hAcl hAQ _ hvQ hcl h0 hsh hnojoin
  let M : Finset (Space 6) := Finset.univ.image v
  have hMQ : M ⊆ Q := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact hvQ i
  have hMX : M ⊆ X := hMQ.trans hQX
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hMne : M.Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
  have hjoinAM : ∀ a ∈ A, ∀ m ∈ M, dist a m = 1 := fun a ha m hm => hAQ a ha m (hMQ hm)
  obtain ⟨hAdim, hApol⟩ := clique_lift_dim_and_conePolar hr2 (fun a ha => hnorm a (hAX ha)) hAcl
  let UA : Submodule ℝ (Space 7) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space 6)))
  let UM : Submodule ℝ (Space 7) := Submodule.span ℝ ((liftVec r2) '' (M : Set (Space 6)))
  have hUA_UM_orth : ∀ u ∈ UA, ∀ w ∈ UM, ⟪u, w⟫ = 0 := by
    intro u hu w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, hm, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hAX ha)) (hnorm m (hMX hm)),
          hjoinAM a ha m hm]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UA UM := by
    rw [Submodule.disjoint_def]
    intro z hzA hzM; exact inner_self_eq_zero.mp (hUA_UM_orth z hzA z hzM)
  have hMdim_le : Module.finrank ℝ UM ≤ 5 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq UA UM
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at hsum
    have hle := Submodule.finrank_le (UA ⊔ UM)
    rw [finrank_euclideanSpace_fin] at hle
    have hAeq : Module.finrank ℝ UA = 2 := by rw [hAdim, hA2]
    omega
  obtain ⟨hMdim, hMpol⟩ := mk4_lift_dim_and_conePolar hr2 (fun i => hnorm (v i) (hQX (hvQ i)))
    hcl h0 hsh hMdim_le
  have hdim_sum : Module.finrank ℝ UA + Module.finrank ℝ UM = 6 + 1 := by
    rw [hAdim, hA2, hMdim]
  exact hnojoin (cone_polar_join_saturation hr2 hAX hMX hAne hMne hnorm hdiam hjoinAM hdim_sum hApol hMpol)

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.prove_H2
