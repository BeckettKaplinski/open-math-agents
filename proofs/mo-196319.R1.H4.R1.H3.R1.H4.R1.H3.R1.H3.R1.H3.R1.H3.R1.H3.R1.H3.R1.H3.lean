import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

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

private lemma q9_187_cone_alg {c s k M p q r0 w1 w2 w3 w4 w5 : ℝ}
    (hc_pos : 0 < c) (hc_lt1 : c < 1) (hs_pos : 0 < s) (hs_sq : s ^ 2 = 1 - c ^ 2)
    (hk_pos : 0 < k) (hk_mul : k * s = 1 - c) (hM_eq : M = s + k)
    (hp_pos : 0 < p) (hp_mul : p * (1 + s ^ 2 + M ^ 2) = 2 * M)
    (hq_pos : 0 < q) (hq_def : q = 1 - M * p) (hr0_pos : 0 < r0)
    (hu0_eq : (s / c + 2 * (p / q) - k) ^ 2 = (s / c) ^ 2 + 2 * (p / q) ^ 2 + 1)
    (hL1 : 0 ≤ w1) (hL2 : 0 ≤ w2) (hL3 : 0 ≤ w3) (hL8 : 0 ≤ w4)
    (hL0 : 0 ≤ (s / c) * r0 * w1 + (p / q) * r0 * w2 + (p / q) * r0 * w3 - r0 * w5)
    (hL4 : 0 ≤ s ^ 2 * w1 + c * w4 - s * c * w5)
    (hL5 : 0 ≤ c * w1 + s * w5)
    (hL6 : 0 ≤ q * w2 + s * p * w4 + p * w5)
    (hL7 : 0 ≤ q * w3 + s * p * w4 + p * w5) :
    0 ≤ w1 + w2 + w3 + w4 + k * w5 ∧
    w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2 ≤ (w1 + w2 + w3 + w4 + k * w5) ^ 2 := by
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hr0_ne : r0 ≠ 0 := hr0_pos.ne'
  have hc1_pos : 0 < 1 + c := by linarith only [hc_pos]
  have hM_pos : 0 < M := by linarith only [hM_eq, hs_pos, hk_pos]
  have hks1 : s = k * (1 + c) := by
    have h1 : s * s = (k * (1 + c)) * s := by
      calc s * s = s ^ 2 := by ring
        _ = (1 - c) * (1 + c) := by rw [hs_sq]; ring
        _ = (k * s) * (1 + c) := by rw [hk_mul]
        _ = (k * (1 + c)) * s := by ring
    exact mul_right_cancel₀ hs_ne h1
  have h1k2_c : (1 - k ^ 2) * (1 + c) = 2 * c := by
    have h1 : (1 - k ^ 2) * (1 + c) * s ^ 2 = (2 * c) * s ^ 2 := by
      have h2 : (1 - k ^ 2) * (1 + c) * s ^ 2 = (s ^ 2 - (k * s) ^ 2) * (1 + c) := by ring
      rw [h2, hk_mul, hs_sq]; ring
    exact mul_right_cancel₀ (sq_pos_of_pos hs_pos).ne' h1
  have h1k2_pos : 0 < 1 - k ^ 2 := by nlinarith only [h1k2_c, hc_pos, hc1_pos]
  have hsk_id : s * (1 + k ^ 2) = 2 * k := by
    have h1 : s * (1 + k ^ 2) * s = (2 * k) * s := by
      have h2 : s * (1 + k ^ 2) * s = s ^ 2 + (k * s) ^ 2 := by ring
      rw [h2, hs_sq, hk_mul]; linear_combination -2 * hk_mul
    exact mul_right_cancel₀ hs_ne h1
  have h2Mq : 2 * M * q = p * (1 + s ^ 2 - M ^ 2) := by
    have h1 : 2 * M * (1 - M * p) = p * (1 + s ^ 2 - M ^ 2) := by
      linear_combination -hp_mul
    rw [hq_def]; exact h1
  have h1sM_eq : 1 + s ^ 2 - M ^ 2 = (1 - k ^ 2) - 2 * (1 - c) := by
    rw [hM_eq]; linear_combination -2 * hk_mul
  have hcs2_pos : 0 < c - s ^ 2 := by
    have h1sM_pos : 0 < 1 + s ^ 2 - M ^ 2 := by nlinarith only [h2Mq, hM_pos, hq_pos, hp_pos]
    have hmul : (1 + s ^ 2 - M ^ 2) * (1 + c) = 2 * (c - s ^ 2) := by
      rw [h1sM_eq]
      linear_combination h1k2_c + 2 * hs_sq
    nlinarith only [h1sM_pos, hc1_pos, hmul]
  have hlin_nn : 0 ≤ w1 + w2 + w3 + w4 + k * w5 := by
    by_cases h5 : 0 ≤ w5
    · nlinarith only [hL1, hL2, hL3, hL8, hk_pos, h5]
    · push Not at h5
      have hks : k * c ≤ s := by
        have h1 : (k * c) * s = c * (1 - c) := by
          calc (k * c) * s = c * (k * s) := by ring
            _ = c * (1 - c) := by rw [hk_mul]
        have h2 : c * (1 - c) ≤ s ^ 2 := by rw [hs_sq]; nlinarith only [hc_pos, hc_lt1]
        nlinarith only [h1, h2, hs_pos]
      have h1 : 0 ≤ c * (w1 + k * w5) := by nlinarith only [hL5, hks, h5]
      nlinarith only [h1, hc_pos, hL2, hL3, hL8]
  refine ⟨hlin_nn, ?_⟩
  by_cases h5 : 0 ≤ w5
  · let a1 : ℝ := 2 * (c - s ^ 2) / c
    let a2 : ℝ := 2 / c
    let a3 : ℝ := 2 * M * q / (p * r0)
    let a4 : ℝ := 2 * k / c
    have ha1_nn : 0 ≤ a1 := div_nonneg (by linarith only [hcs2_pos]) hc_pos.le
    have ha2_nn : 0 ≤ a2 := div_nonneg (by norm_num) hc_pos.le
    have ha3_nn : 0 ≤ a3 := div_nonneg (by nlinarith only [hM_pos, hq_pos]) (mul_pos hp_pos hr0_pos).le
    have ha4_nn : 0 ≤ a4 := div_nonneg (by linarith only [hk_pos]) hc_pos.le
    have h_a1c : a1 * c = 2 * (c - s ^ 2) := div_mul_cancel₀ _ hc_ne
    have h_a2c : a2 * c = 2 := div_mul_cancel₀ _ hc_ne
    have h_a4c : a4 * c = 2 * k := div_mul_cancel₀ _ hc_ne
    have h_w12 : a1 + a2 * s ^ 2 = 2 := by
      have h1 : (a1 + a2 * s ^ 2) * c = 2 * c := by
        calc (a1 + a2 * s ^ 2) * c = a1 * c + (a2 * c) * s ^ 2 := by ring
          _ = 2 * (c - s ^ 2) + 2 * s ^ 2 := by rw [h_a1c, h_a2c]
          _ = 2 * c := by ring
      exact mul_right_cancel₀ hc_ne h1
    have h_a3r0 : a3 * r0 = 1 + s ^ 2 - M ^ 2 := by
      have h1 : a3 * r0 * p = (1 + s ^ 2 - M ^ 2) * p := by
        dsimp only [a3]
        have h2 : 2 * M * q / (p * r0) * r0 * p = 2 * M * q := by field_simp [hp_ne, hr0_ne]
        rw [h2, h2Mq]; ring
      exact mul_right_cancel₀ hp_ne h1
    have h_a3pq : a3 * ((p / q) * r0) = 2 * M := by
      dsimp only [a3]; field_simp [hp_ne, hq_ne, hr0_ne]
    have h_w25 : a3 * ((p / q) * r0) - a2 * (s * c) = 2 * k := by
      rw [h_a3pq, hM_eq]
      have h1 : a2 * (s * c) = 2 * s := by
        calc a2 * (s * c) = (a2 * c) * s := by ring
          _ = 2 * s := by rw [h_a2c]
      linarith only [h1]
    have h_w5sq : a3 * r0 + a4 * (s * c) = 1 - k ^ 2 := by
      rw [h_a3r0, hM_eq]
      have h1 : a4 * (s * c) = 2 * k * s := by
        calc a4 * (s * c) = (a4 * c) * s := by ring
          _ = 2 * k * s := by rw [h_a4c]
      rw [h1]; ring
    have h_w15 : a3 * ((s / c) * r0) + a4 * s ^ 2 = 2 * k := by
      have h1 : (a3 * ((s / c) * r0) + a4 * s ^ 2) * c = s * (a3 * r0 + a4 * (s * c)) := by
        field_simp [hc_ne]
      rw [h_w5sq] at h1
      have h2 : (a3 * ((s / c) * r0) + a4 * s ^ 2) * c * (1 + c) = (2 * k) * c * (1 + c) := by
        calc (a3 * ((s / c) * r0) + a4 * s ^ 2) * c * (1 + c)
            = s * ((1 - k ^ 2) * (1 + c)) := by rw [h1]; ring
          _ = s * (2 * c) := by rw [h1k2_c]
          _ = (k * (1 + c)) * (2 * c) := by rw [hks1]
          _ = (2 * k) * c * (1 + c) := by ring
      exact mul_right_cancel₀ (mul_pos hc_pos hc1_pos).ne' (by linarith only [h2])
    have hid1 : (w1 + w2 + w3 + w4 + k * w5) ^ 2 - (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) =
        2 * w1 * w4 + 2 * w2 * w3 +
        a1 * w1 * (w2 + w3) +
        a2 * (w2 + w3) * (s ^ 2 * w1 + c * w4 - s * c * w5) +
        a3 * ((s / c) * r0 * w1 + (p / q) * r0 * w2 + (p / q) * r0 * w3 - r0 * w5) * w5 +
        a4 * (s ^ 2 * w1 + c * w4 - s * c * w5) * w5 := by
      linear_combination
        (w1 * w2 + w1 * w3) * (-h_w12) + (w2 * w4 + w3 * w4) * (-h_a2c) +
        (w1 * w5) * (-h_w15) + (w2 * w5 + w3 * w5) * (-h_w25) +
        (w4 * w5) * (-h_a4c) + (w5 ^ 2) * h_w5sq
    have ht1 : 0 ≤ 2 * w1 * w4 + 2 * w2 * w3 := by nlinarith only [hL1, hL2, hL3, hL8]
    have ht2 : 0 ≤ a1 * w1 * (w2 + w3) := mul_nonneg (mul_nonneg ha1_nn hL1) (by linarith only [hL2, hL3])
    have ht3 : 0 ≤ a2 * (w2 + w3) * (s ^ 2 * w1 + c * w4 - s * c * w5) :=
      mul_nonneg (mul_nonneg ha2_nn (by linarith only [hL2, hL3])) hL4
    have ht4 : 0 ≤ a3 * ((s / c) * r0 * w1 + (p / q) * r0 * w2 + (p / q) * r0 * w3 - r0 * w5) * w5 :=
      mul_nonneg (mul_nonneg ha3_nn hL0) h5
    have ht5 : 0 ≤ a4 * (s ^ 2 * w1 + c * w4 - s * c * w5) * w5 :=
      mul_nonneg (mul_nonneg ha4_nn hL4) h5
    linarith only [hid1, ht1, ht2, ht3, ht4, ht5]
  · push Not at h5
    let b0 : ℝ := k / p
    let b1 : ℝ := (2 - k * q / p) / c
    let b2 : ℝ := 1 / q
    let b3 : ℝ := 2 - s * p / q
    let b7 : ℝ := (1 - k ^ 2) / (2 * p)
    have hb0_nn : 0 ≤ b0 := div_nonneg hk_pos.le hp_pos.le
    have hb2_nn : 0 ≤ b2 := div_nonneg (by norm_num) hq_pos.le
    have hb7_nn : 0 ≤ b7 := div_nonneg h1k2_pos.le (by linarith only [hp_pos])
    have hb1_nn : 0 ≤ b1 := by
      have h1 : 1 + s ^ 2 - M ^ 2 < 1 := by
        rw [h1sM_eq]; nlinarith only [hc_lt1, hk_pos]
      have h2 : 2 * M * q < p := by nlinarith only [h2Mq, h1, hp_pos]
      have h3 : k * q < 2 * p := by nlinarith only [h2, hM_eq, hs_pos, hk_pos, hq_pos]
      have h4 : k * q / p < 2 := (div_lt_iff₀ hp_pos).mpr h3
      exact div_nonneg (by linarith only [h4]) hc_pos.le
    have hu0_exp : 2 * (p / q) ^ 2 + 4 * (s / c) * (p / q) - 2 * k * (s / c) - 4 * k * (p / q) + (k ^ 2 - 1) = 0 := by
      linear_combination hu0_eq
    have h_b0p : b0 * p = k := div_mul_cancel₀ _ hp_ne
    have h_b1c : b1 * c = 2 - k * q / p := div_mul_cancel₀ _ hc_ne
    have h_b2q : b2 * q = 1 := div_mul_cancel₀ _ hq_ne
    have h_2b7p : 2 * b7 * p = 1 - k ^ 2 := by dsimp only [b7]; field_simp [hp_ne]
    have h_w25 : b1 * s + b2 * p - b7 * q = 2 * k := by
      have h1 : (b1 * s + b2 * p - b7 * q - 2 * k) * (2 * c * p * q) =
          q * q * c * (2 * (p / q) ^ 2 + 4 * (s / c) * (p / q) - 2 * k * (s / c) - 4 * k * (p / q) + (k ^ 2 - 1)) := by
        dsimp only [b1, b2, b7]; field_simp [hc_ne, hp_ne, hq_ne]; ring
      rw [hu0_exp, mul_zero] at h1
      have hne : (2 * c * p * q : ℝ) ≠ 0 := by positivity
      linarith only [(mul_eq_zero.mp h1).resolve_right hne]
    have h_b1_eq_b3 : b1 = b3 := by
      have h1 : (b1 - b3) * (2 * c * p * q * (1 + c)) =
          s * q * q * c * (1 + c) * (2 * (p / q) ^ 2 + 4 * (s / c) * (p / q) - 2 * k * (s / c) - 4 * k * (p / q) + (k ^ 2 - 1)) := by
        have hLHS : (b1 - b3) * (2 * c * p * q * (1 + c)) =
            (2 * (1 - c) * p * q - k * q ^ 2 + s * c * p ^ 2) * (2 * (1 + c)) := by
          dsimp only [b1, b3]; field_simp [hc_ne, hp_ne, hq_ne]; ring
        have hRHS : s * q * q * c * (1 + c) *
            (2 * (p / q) ^ 2 + 4 * (s / c) * (p / q) - 2 * k * (s / c) - 4 * k * (p / q) + (k ^ 2 - 1)) =
            2 * s * c * (1 + c) * p ^ 2 + 4 * s ^ 2 * (1 + c) * p * q -
            2 * k * s ^ 2 * (1 + c) * q ^ 2 - 4 * k * s * c * (1 + c) * p * q -
            (1 - k ^ 2) * (1 + c) * s * c * q ^ 2 := by
          field_simp [hc_ne, hq_ne]; ring
        rw [hLHS, hRHS, h1k2_c]
        have hA : (s * c) * (2 * c) = 2 * k * c ^ 2 * (1 + c) := by rw [hks1]; ring
        linear_combination
          (-4 * (1 + c) * p * q) * hs_sq + (4 * c * (1 + c) * p * q) * hk_mul +
          (2 * k * (1 + c) * q ^ 2) * hs_sq + q ^ 2 * hA
      rw [hu0_exp, mul_zero] at h1
      have hne : (2 * c * p * q * (1 + c) : ℝ) ≠ 0 := by positivity
      linarith only [(mul_eq_zero.mp h1).resolve_right hne]
    have hb3_nn : 0 ≤ b3 := h_b1_eq_b3 ▸ hb1_nn
    have h_w12 : b0 * q + b1 * c = 2 := by
      have h1 : b0 * q = k * q / p := by dsimp only [b0]; ring
      linarith only [h_b1c, h1]
    have h_w14 : 2 * b0 * (s * p) + 2 * c = 2 := by
      have h1 : 2 * b0 * (s * p) = 2 * (k * s) := by
        calc 2 * b0 * (s * p) = 2 * (b0 * p) * s := by ring
          _ = 2 * (k * s) := by rw [h_b0p]; ring
      rw [h1, hk_mul]; ring
    have h_w24 : b2 * (s * p) + b3 = 2 := by
      dsimp only [b2, b3]; ring
    have h_w45 : 2 * s - 2 * b7 * (s * p) = 2 * k := by
      have h1 : 2 * b7 * (s * p) = (1 - k ^ 2) * s := by
        calc 2 * b7 * (s * p) = (2 * b7 * p) * s := by ring
          _ = (1 - k ^ 2) * s := by rw [h_2b7p]
      rw [h1]; linarith only [hsk_id]
    have hid2 : (w1 + w2 + w3 + w4 + k * w5) ^ 2 - (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) =
        b0 * w1 * ((q * w2 + s * p * w4 + p * w5) + (q * w3 + s * p * w4 + p * w5)) +
        b1 * (w2 + w3) * (c * w1 + s * w5) +
        b2 * (w2 * (q * w3 + s * p * w4 + p * w5) + w3 * (q * w2 + s * p * w4 + p * w5)) +
        b3 * (w2 + w3) * w4 +
        2 * (c * w1 + s * w5) * w4 +
        b7 * ((q * w2 + s * p * w4 + p * w5) + (q * w3 + s * p * w4 + p * w5)) * (-w5) := by
      linear_combination
        (w1 * w2 + w1 * w3) * (-h_w12) + (w1 * w4) * (-h_w14) + (2 * w1 * w5) * (-h_b0p) +
        (2 * w2 * w3) * (-h_b2q) + (w2 * w4 + w3 * w4) * (-h_w24) +
        (w2 * w5 + w3 * w5) * (-h_w25) + (w4 * w5) * (-h_w45) + (w5 ^ 2) * h_2b7p
    have ht1 : 0 ≤ b0 * w1 * ((q * w2 + s * p * w4 + p * w5) + (q * w3 + s * p * w4 + p * w5)) :=
      mul_nonneg (mul_nonneg hb0_nn hL1) (by linarith only [hL6, hL7])
    have ht2 : 0 ≤ b1 * (w2 + w3) * (c * w1 + s * w5) :=
      mul_nonneg (mul_nonneg hb1_nn (by linarith only [hL2, hL3])) hL5
    have ht3 : 0 ≤ b2 * (w2 * (q * w3 + s * p * w4 + p * w5) + w3 * (q * w2 + s * p * w4 + p * w5)) :=
      mul_nonneg hb2_nn (add_nonneg (mul_nonneg hL2 hL7) (mul_nonneg hL3 hL6))
    have ht4 : 0 ≤ b3 * (w2 + w3) * w4 :=
      mul_nonneg (mul_nonneg hb3_nn (by linarith only [hL2, hL3])) hL8
    have ht5 : 0 ≤ 2 * (c * w1 + s * w5) * w4 := mul_nonneg (by linarith only [hL5]) hL8
    have ht6 : 0 ≤ b7 * ((q * w2 + s * p * w4 + p * w5) + (q * w3 + s * p * w4 + p * w5)) * (-w5) :=
      mul_nonneg (mul_nonneg hb7_nn (by linarith only [hL6, hL7])) (by linarith only [h5])
    linarith only [hid2, ht1, ht2, ht3, ht4, ht5, ht6]

private lemma q9_187_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {v : Fin 9 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective v)
    (hnorm : ∀ i : Fin 9, ‖v i‖ ^ 2 = r2)
    (hE : ∀ q ∈ ([(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)] : List (Fin 9 × Fin 9)),
      dist (v q.1) (v q.2) = 1)
    (hN : ∀ q ∈ ([(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)] : List (Fin 9 × Fin 9)),
      dist (v q.1) (v q.2) < 1)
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
  have horth : ∀ i j : Fin 9, dist (v i) (v j) = 1 → ⟪u i, u j⟫ = 0 := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j), hd]; norm_num
  have hpos : ∀ i j : Fin 9, dist (v i) (v j) < 1 → 0 < ⟪u i, u j⟫ := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]
  have hlt1 : ∀ i j : Fin 9, i ≠ j → ⟪u i, u j⟫ < 1 := fun i j hij => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    have hdp : 0 < dist (v i) (v j) := dist_pos.mpr (fun h => hij (hinj h))
    nlinarith only [hdp]
  have o05 : ⟪u 0, u 5⟫ = 0 := horth 0 5 (hE (0,5) (by decide))
  have o06 : ⟪u 0, u 6⟫ = 0 := horth 0 6 (hE (0,6) (by decide))
  have o07 : ⟪u 0, u 7⟫ = 0 := horth 0 7 (hE (0,7) (by decide))
  have o08 : ⟪u 0, u 8⟫ = 0 := horth 0 8 (hE (0,8) (by decide))
  have o12 : ⟪u 1, u 2⟫ = 0 := horth 1 2 (hE (1,2) (by decide))
  have o13 : ⟪u 1, u 3⟫ = 0 := horth 1 3 (hE (1,3) (by decide))
  have o16 : ⟪u 1, u 6⟫ = 0 := horth 1 6 (hE (1,6) (by decide))
  have o17 : ⟪u 1, u 7⟫ = 0 := horth 1 7 (hE (1,7) (by decide))
  have o18 : ⟪u 1, u 8⟫ = 0 := horth 1 8 (hE (1,8) (by decide))
  have o23 : ⟪u 2, u 3⟫ = 0 := horth 2 3 (hE (2,3) (by decide))
  have o24 : ⟪u 2, u 4⟫ = 0 := horth 2 4 (hE (2,4) (by decide))
  have o25 : ⟪u 2, u 5⟫ = 0 := horth 2 5 (hE (2,5) (by decide))
  have o27 : ⟪u 2, u 7⟫ = 0 := horth 2 7 (hE (2,7) (by decide))
  have o28 : ⟪u 2, u 8⟫ = 0 := horth 2 8 (hE (2,8) (by decide))
  have o34 : ⟪u 3, u 4⟫ = 0 := horth 3 4 (hE (3,4) (by decide))
  have o35 : ⟪u 3, u 5⟫ = 0 := horth 3 5 (hE (3,5) (by decide))
  have o36 : ⟪u 3, u 6⟫ = 0 := horth 3 6 (hE (3,6) (by decide))
  have o38 : ⟪u 3, u 8⟫ = 0 := horth 3 8 (hE (3,8) (by decide))
  have o45 : ⟪u 4, u 5⟫ = 0 := horth 4 5 (hE (4,5) (by decide))
  have o46 : ⟪u 4, u 6⟫ = 0 := horth 4 6 (hE (4,6) (by decide))
  have o47 : ⟪u 4, u 7⟫ = 0 := horth 4 7 (hE (4,7) (by decide))
  have o58 : ⟪u 5, u 8⟫ = 0 := horth 5 8 (hE (5,8) (by decide))
  have h21 : ⟪u 2, u 1⟫ = 0 := by rw [real_inner_comm]; exact o12
  have h31 : ⟪u 3, u 1⟫ = 0 := by rw [real_inner_comm]; exact o13
  have h81 : ⟪u 8, u 1⟫ = 0 := by rw [real_inner_comm]; exact o18
  have h32 : ⟪u 3, u 2⟫ = 0 := by rw [real_inner_comm]; exact o23
  have h82 : ⟪u 8, u 2⟫ = 0 := by rw [real_inner_comm]; exact o28
  have h83 : ⟪u 8, u 3⟫ = 0 := by rw [real_inner_comm]; exact o38
  let c : ℝ := ⟪u 1, u 5⟫
  have hc_pos : 0 < c := hpos 1 5 (hN (1,5) (by decide))
  have hc_lt1 : c < 1 := hlt1 1 5 (by decide)
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith only [hc_pos, hc_lt1])
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith only [hc_pos, hc_lt1])
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let e5 : Space (d + 1) := s⁻¹ • (u 5 - c • u 1)
  have he5_mem : e5 ∈ U := U.smul_mem _ (U.sub_mem (hu_mem 5) (U.smul_mem _ (hu_mem 1)))
  have h51 : ⟪u 5, u 1⟫ = c := real_inner_comm _ _
  have h52 : ⟪u 5, u 2⟫ = 0 := by rw [real_inner_comm]; exact o25
  have h53 : ⟪u 5, u 3⟫ = 0 := by rw [real_inner_comm]; exact o35
  have oe51 : ⟪e5, u 1⟫ = 0 := by
    simp only [e5, real_inner_smul_left, inner_sub_left, h51, hu_sq]; ring
  have oe52 : ⟪e5, u 2⟫ = 0 := by
    simp only [e5, real_inner_smul_left, inner_sub_left, h52, o12]; ring
  have oe53 : ⟪e5, u 3⟫ = 0 := by
    simp only [e5, real_inner_smul_left, inner_sub_left, h53, o13]; ring
  have oe58 : ⟪e5, u 8⟫ = 0 := by
    simp only [e5, real_inner_smul_left, inner_sub_left, o58, o18]; ring
  have he5_sq : ⟪e5, e5⟫ = 1 := by
    simp only [e5, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hu_sq, h51, show ⟪u 1, u 5⟫ = c from rfl]
    calc s⁻¹ * (s⁻¹ * (1 - c * c) - c * (s⁻¹ * (c - c * 1)))
        = (s⁻¹) ^ 2 * (1 - c ^ 2) := by ring
      _ = (s⁻¹) ^ 2 * s ^ 2 := by rw [← hs_sq]
      _ = (s⁻¹ * s) ^ 2 := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs_ne, one_pow]
  have o1e5 : ⟪u 1, e5⟫ = 0 := by rw [real_inner_comm]; exact oe51
  have o2e5 : ⟪u 2, e5⟫ = 0 := by rw [real_inner_comm]; exact oe52
  have o3e5 : ⟪u 3, e5⟫ = 0 := by rw [real_inner_comm]; exact oe53
  have o8e5 : ⟪u 8, e5⟫ = 0 := by rw [real_inner_comm]; exact oe58
  have hu5_eq : u 5 = c • u 1 + s • e5 := by
    simp only [e5, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel
  have hli : LinearIndependent ℝ ![u 1, u 2, u 3, u 8, e5] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5 = 0 := by
      simpa [Fin.sum_univ_five] using hα
    have d0 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5, u 1⟫ = 0 := by rw [hsum, inner_zero_left]
    have d1 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5, u 2⟫ = 0 := by rw [hsum, inner_zero_left]
    have d2 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5, u 3⟫ = 0 := by rw [hsum, inner_zero_left]
    have d3 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5, u 8⟫ = 0 := by rw [hsum, inner_zero_left]
    have d4 : ⟪α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5, e5⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hu_sq, he5_sq, o12, o13, o18, o23, o28, o38,
      h21, h31, h81, h32, h82, h83, oe51, oe52, oe53, oe58, o1e5, o2e5, o3e5, o8e5] at d0 d1 d2 d3 d4
    have ha0 : α 0 = 0 := by linarith only [d0]
    have ha1 : α 1 = 0 := by linarith only [d1]
    have ha2 : α 2 = 0 := by linarith only [d2]
    have ha3 : α 3 = 0 := by linarith only [d3]
    have ha4 : α 4 = 0 := by linarith only [d4]
    intro i; fin_cases i <;> assumption
  let V5 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 1, u 2, u 3, u 8, e5])
  have hV5_le : V5 ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩
    fin_cases i
    · exact hu_mem 1
    · exact hu_mem 2
    · exact hu_mem 3
    · exact hu_mem 8
    · exact he5_mem
  have hfinV5 : Module.finrank ℝ V5 = 5 := by rw [finrank_span_eq_card hli]; simp
  have hdim_ge : 5 ≤ Module.finrank ℝ U := hfinV5 ▸ Submodule.finrank_mono hV5_le
  have hdim_eq : Module.finrank ℝ U = 5 := by dsimp only [U, S] at hdim_ge ⊢; omega
  have hV5_eq : V5 = U := Submodule.eq_of_le_of_finrank_eq hV5_le (by rw [hfinV5, hdim_eq])
  have hexpand : ∀ z ∈ U,
      z = ⟪z, u 1⟫ • u 1 + ⟪z, u 2⟫ • u 2 + ⟪z, u 3⟫ • u 3 + ⟪z, u 8⟫ • u 8 + ⟪z, e5⟫ • e5 := by
    intro z hz
    have hz' : z ∈ V5 := hV5_eq.symm ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    rcases hz' with ⟨α, hα⟩
    have hz_eq : z = α 0 • u 1 + α 1 • u 2 + α 2 • u 3 + α 3 • u 8 + α 4 • e5 := by
      simpa [Fin.sum_univ_five] using hα.symm
    have c0 : ⟪z, u 1⟫ = α 0 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, h21, h31, h81, oe51]; ring
    have c1 : ⟪z, u 2⟫ = α 1 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, o12, h32, h82, oe52]; ring
    have c2 : ⟪z, u 3⟫ = α 2 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, o13, o23, h83, oe53]; ring
    have c3 : ⟪z, u 8⟫ = α 3 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, hu_sq, o18, o28, o38, oe58]; ring
    have c4 : ⟪z, e5⟫ = α 4 := by
      rw [hz_eq]; simp only [inner_add_left, real_inner_smul_left, he5_sq, o1e5, o2e5, o3e5, o8e5]; ring
    rw [c0, c1, c2, c3, c4]; exact hz_eq
  have hinner_onb : ∀ x y : Space (d + 1), x ∈ U → y ∈ U →
      ⟪x, y⟫ = ⟪x, u 1⟫ * ⟪y, u 1⟫ + ⟪x, u 2⟫ * ⟪y, u 2⟫ +
               ⟪x, u 3⟫ * ⟪y, u 3⟫ + ⟪x, u 8⟫ * ⟪y, u 8⟫ + ⟪x, e5⟫ * ⟪y, e5⟫ := by
    intro x y hx hy
    conv_lhs => rw [hexpand x hx, hexpand y hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu_sq, he5_sq, o12, o13, o18, o23, o28, o38, h21, h31, h81, h32, h82, h83,
      oe51, oe52, oe53, oe58, o1e5, o2e5, o3e5, o8e5]
    ring
  let t : ℝ := Real.sqrt (1 - 2 * r2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith only [hr2])
  have ht_sq : t ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith only [hr2])
  have hue : ∀ i : Fin 9, ⟪u i, eLast d⟫ = t := fun i => liftVec_inner_eLast r2 (v i)
  let k : ℝ := (1 - c) / s
  have hk_pos : 0 < k := div_pos (by linarith only [hc_lt1]) hs_pos
  have hk_mul : k * s = 1 - c := div_mul_cancel₀ _ hs_ne
  have he5e : ⟪e5, eLast d⟫ = k * t := by
    simp only [e5, real_inner_smul_left, inner_sub_left, hue, k]; field_simp [hs_ne]
  have hz_e : ∀ z ∈ U, ⟪z, eLast d⟫ = (⟪z, u 1⟫ + ⟪z, u 2⟫ + ⟪z, u 3⟫ + ⟪z, u 8⟫ + k * ⟪z, e5⟫) * t := by
    intro z hz
    conv_lhs => rw [hexpand z hz]
    simp only [inner_add_left, real_inner_smul_left, hue, he5e]; ring
  have h1k2 : (1 + k ^ 2) * s ^ 2 = 2 * (1 - c) := by
    have h1 : (1 + k ^ 2) * s ^ 2 = s ^ 2 + (k * s) ^ 2 := by ring
    rw [h1, hk_mul, hs_sq]; ring
  have hsolve_ab : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a + k * b = 1 → b ≠ 0 → a = c ∧ b = s := by
    intro a b hsq hlin hbne
    have hq : b * ((1 + k ^ 2) * b - 2 * k) = 0 := by
      have ha : a = 1 - k * b := by linarith only [hlin]
      rw [ha] at hsq; linarith only [hsq]
    have hkb : (1 + k ^ 2) * b = 2 * k := by
      have h1 := (mul_eq_zero.mp hq).resolve_left hbne; linarith only [h1]
    have hbs : b = s := by
      have h1 : 2 * (1 - c) * b = 2 * (1 - c) * s := by
        calc 2 * (1 - c) * b = ((1 + k ^ 2) * s ^ 2) * b := by rw [h1k2]
          _ = ((1 + k ^ 2) * b) * s ^ 2 := by ring
          _ = (2 * k) * s ^ 2 := by rw [hkb]
          _ = 2 * (k * s) * s := by ring
          _ = 2 * (1 - c) * s := by rw [hk_mul]
      exact mul_left_cancel₀ (by linarith only [hc_lt1] : (2 * (1 - c) : ℝ) ≠ 0) h1
    have hac : a = c := by rw [hbs, hk_mul] at hlin; linarith only [hlin]
    exact ⟨hac, hbs⟩
  -- Coordinates of u 4
  have hu4_2 : ⟪u 4, u 2⟫ = 0 := by rw [real_inner_comm]; exact o24
  have hu4_3 : ⟪u 4, u 3⟫ = 0 := by rw [real_inner_comm]; exact o34
  have hu4_orth5 : c * ⟪u 4, u 1⟫ + s * ⟪u 4, e5⟫ = 0 := by
    have h : ⟪u 4, c • u 1 + s • e5⟫ = 0 := by rw [← hu5_eq]; exact o45
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h; exact h
  let beta : ℝ := ⟪u 4, u 1⟫ / s
  have hu4_1_eq : ⟪u 4, u 1⟫ = beta * s := (div_mul_cancel₀ _ hs_ne).symm
  have hu4_5_eq : ⟪u 4, e5⟫ = -(beta * c) := by
    rw [hu4_1_eq] at hu4_orth5
    have h1 : s * (⟪u 4, e5⟫ + beta * c) = 0 := by linarith only [hu4_orth5]
    linarith only [(mul_eq_zero.mp h1).resolve_left hs_ne]
  have hu4_sq : ⟪u 4, u 8⟫ ^ 2 + beta ^ 2 = 1 := by
    have h := hinner_onb (u 4) (u 4) (hu_mem 4) (hu_mem 4)
    rw [hu_sq 4, hu4_2, hu4_3, hu4_1_eq, hu4_5_eq] at h
    have h1 : (beta * s) ^ 2 + (-(beta * c)) ^ 2 = beta ^ 2 * (s ^ 2 + c ^ 2) := by ring
    rw [hs_sq] at h1; linarith only [h, h1]
  have hu4_lin : ⟪u 4, u 8⟫ + k * beta = 1 := by
    have h := hz_e (u 4) (hu_mem 4)
    rw [hue 4, hu4_2, hu4_3, hu4_1_eq, hu4_5_eq] at h
    have h1 : (beta * s + ⟪u 4, u 8⟫ - k * c * beta) * t = 1 * t := by linarith only [h]
    have h2 : beta * s + ⟪u 4, u 8⟫ - k * c * beta = 1 := mul_right_cancel₀ ht_pos.ne' h1
    have hsk : (s - k * c) * s = k * s := by
      have : (s - k * c) * s = s ^ 2 - (k * s) * c := by ring
      rw [this, hs_sq, hk_mul]; ring
    have hsk' : s - k * c = k := mul_right_cancel₀ hs_ne hsk
    linear_combination h2 - beta * hsk'
  have hbeta_ne : beta ≠ 0 := by
    have h14 : 0 < ⟪u 4, u 1⟫ := by rw [real_inner_comm]; exact hpos 1 4 (hN (1,4) (by decide))
    intro h0; rw [h0, zero_mul] at hu4_1_eq; linarith only [h14, hu4_1_eq]
  obtain ⟨hu4_8, hbeta_s⟩ := hsolve_ab ⟪u 4, u 8⟫ beta hu4_sq hu4_lin hbeta_ne
  have hu4_1 : ⟪u 4, u 1⟫ = s ^ 2 := by rw [hu4_1_eq, hbeta_s, sq]
  have hu4_5 : ⟪u 4, e5⟫ = -(s * c) := by rw [hu4_5_eq, hbeta_s]
  -- Coordinates of u 6 and u 7
  let M : ℝ := s + k
  have hM_pos : 0 < M := by linarith only [hs_pos, hk_pos]
  have hdenom_pos : 0 < 1 + s ^ 2 + M ^ 2 := by positivity
  let p : ℝ := 2 * M / (1 + s ^ 2 + M ^ 2)
  let q : ℝ := 1 - M * p
  have hp_pos : 0 < p := div_pos (by linarith only [hM_pos]) hdenom_pos
  have hp_mul : p * (1 + s ^ 2 + M ^ 2) = 2 * M := div_mul_cancel₀ _ hdenom_pos.ne'
  have hsolve_pq : ∀ x y : ℝ, (1 + s ^ 2) * x ^ 2 + y ^ 2 = 1 → y + M * x = 1 → x ≠ 0 →
      x = p ∧ y = q := by
    intro x y hsq hlin hxne
    have hy : y = 1 - M * x := by linarith only [hlin]
    rw [hy] at hsq
    have h1 : x * ((1 + s ^ 2 + M ^ 2) * x - 2 * M) = 0 := by linarith only [hsq]
    have h2 : (1 + s ^ 2 + M ^ 2) * x = 2 * M := by
      linarith only [(mul_eq_zero.mp h1).resolve_left hxne]
    have hxp : x = p := mul_left_cancel₀ hdenom_pos.ne' (by linarith only [h2, hp_mul])
    exact ⟨hxp, by rw [hy, hxp]⟩
  -- u 6
  have hu6_1 : ⟪u 6, u 1⟫ = 0 := by rw [real_inner_comm]; exact o16
  have hu6_3 : ⟪u 6, u 3⟫ = 0 := by rw [real_inner_comm]; exact o36
  have hu6_8_eq : ⟪u 6, u 8⟫ = s * ⟪u 6, e5⟫ := by
    have h := o46
    rw [hinner_onb (u 4) (u 6) (hu_mem 4) (hu_mem 6), hu4_1, hu4_2, hu4_3, hu4_8, hu4_5,
      hu6_1, hu6_3] at h
    have h1 : c * (⟪u 6, u 8⟫ - s * ⟪u 6, e5⟫) = 0 := by linarith only [h]
    linarith only [(mul_eq_zero.mp h1).resolve_left hc_ne]
  have hu6_5_ne : ⟪u 6, e5⟫ ≠ 0 := by
    have h68 : 0 < ⟪u 6, u 8⟫ := hpos 6 8 (hN (6,8) (by decide))
    intro h0; rw [h0, mul_zero] at hu6_8_eq; linarith only [h68, hu6_8_eq]
  have hu6_sq : (1 + s ^ 2) * ⟪u 6, e5⟫ ^ 2 + ⟪u 6, u 2⟫ ^ 2 = 1 := by
    have h := hinner_onb (u 6) (u 6) (hu_mem 6) (hu_mem 6)
    rw [hu_sq 6, hu6_1, hu6_3, hu6_8_eq] at h; linarith only [h]
  have hu6_lin : ⟪u 6, u 2⟫ + M * ⟪u 6, e5⟫ = 1 := by
    have h := hz_e (u 6) (hu_mem 6)
    rw [hue 6, hu6_1, hu6_3, hu6_8_eq] at h
    have h1 : (⟪u 6, u 2⟫ + M * ⟪u 6, e5⟫) * t = 1 * t := by dsimp only [M]; linarith only [h]
    exact mul_right_cancel₀ ht_pos.ne' h1
  obtain ⟨hu6_5, hu6_2⟩ := hsolve_pq ⟪u 6, e5⟫ ⟪u 6, u 2⟫ hu6_sq hu6_lin hu6_5_ne
  have hu6_8 : ⟪u 6, u 8⟫ = s * p := by rw [hu6_8_eq, hu6_5]
  -- u 7
  have hu7_1 : ⟪u 7, u 1⟫ = 0 := by rw [real_inner_comm]; exact o17
  have hu7_2 : ⟪u 7, u 2⟫ = 0 := by rw [real_inner_comm]; exact o27
  have hu7_8_eq : ⟪u 7, u 8⟫ = s * ⟪u 7, e5⟫ := by
    have h := o47
    rw [hinner_onb (u 4) (u 7) (hu_mem 4) (hu_mem 7), hu4_1, hu4_2, hu4_3, hu4_8, hu4_5,
      hu7_1, hu7_2] at h
    have h1 : c * (⟪u 7, u 8⟫ - s * ⟪u 7, e5⟫) = 0 := by linarith only [h]
    linarith only [(mul_eq_zero.mp h1).resolve_left hc_ne]
  have hu7_lin : ⟪u 7, u 3⟫ + M * ⟪u 7, e5⟫ = 1 := by
    have h := hz_e (u 7) (hu_mem 7)
    rw [hue 7, hu7_1, hu7_2, hu7_8_eq] at h
    have h1 : (⟪u 7, u 3⟫ + M * ⟪u 7, e5⟫) * t = 1 * t := by dsimp only [M]; linarith only [h]
    exact mul_right_cancel₀ ht_pos.ne' h1
  have hu7_5_ne : ⟪u 7, e5⟫ ≠ 0 := by
    intro h0
    have hy : ⟪u 7, u 3⟫ = 1 := by rw [h0] at hu7_lin; linarith only [hu7_lin]
    have hlt := hlt1 7 3 (by decide)
    linarith only [hy, hlt]
  have hu7_sq : (1 + s ^ 2) * ⟪u 7, e5⟫ ^ 2 + ⟪u 7, u 3⟫ ^ 2 = 1 := by
    have h := hinner_onb (u 7) (u 7) (hu_mem 7) (hu_mem 7)
    rw [hu_sq 7, hu7_1, hu7_2, hu7_8_eq] at h; linarith only [h]
  obtain ⟨hu7_5, hu7_3⟩ := hsolve_pq ⟪u 7, e5⟫ ⟪u 7, u 3⟫ hu7_sq hu7_lin hu7_5_ne
  have hu7_8 : ⟪u 7, u 8⟫ = s * p := by rw [hu7_8_eq, hu7_5]
  -- Coordinates of u 0 and exact algebraic relation hu0_eq
  let r0 : ℝ := -⟪u 0, e5⟫
  have hu0_5 : ⟪u 0, e5⟫ = -r0 := by dsimp only [r0]; ring
  have hu0_8 : ⟪u 0, u 8⟫ = 0 := o08
  have hu0_1 : ⟪u 0, u 1⟫ = (s / c) * r0 := by
    have h : ⟪u 0, c • u 1 + s • e5⟫ = 0 := by rw [← hu5_eq]; exact o05
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu0_5] at h
    have h1 : (⟪u 0, u 1⟫ - (s / c) * r0) * c = 0 := by field_simp [hc_ne]; linarith only [h]
    linarith only [(mul_eq_zero.mp h1).resolve_right hc_ne]
  have hr0_pos : 0 < r0 := by
    have h01 : 0 < ⟪u 0, u 1⟫ := hpos 0 1 (hN (0,1) (by decide))
    rw [hu0_1] at h01
    have hsc_pos : 0 < s / c := div_pos hs_pos hc_pos
    nlinarith only [h01, hsc_pos]
  have hu0_2_mul : q * ⟪u 0, u 2⟫ = p * r0 := by
    have h := o06
    rw [hinner_onb (u 0) (u 6) (hu_mem 0) (hu_mem 6), hu6_1, hu6_2, hu6_3, hu6_8, hu6_5,
      hu0_8, hu0_5] at h
    linarith only [h]
  have hq_pos : 0 < q := by
    have h02 : 0 < ⟪u 0, u 2⟫ := hpos 0 2 (hN (0,2) (by decide))
    nlinarith only [hu0_2_mul, h02, hp_pos, hr0_pos]
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hu0_2 : ⟪u 0, u 2⟫ = (p / q) * r0 := by
    have h1 : (⟪u 0, u 2⟫ - (p / q) * r0) * q = 0 := by field_simp [hq_ne]; linarith only [hu0_2_mul]
    linarith only [(mul_eq_zero.mp h1).resolve_right hq_ne]
  have hu0_3 : ⟪u 0, u 3⟫ = (p / q) * r0 := by
    have h := o07
    rw [hinner_onb (u 0) (u 7) (hu_mem 0) (hu_mem 7), hu7_1, hu7_2, hu7_3, hu7_8, hu7_5,
      hu0_8, hu0_5] at h
    have h1 : (⟪u 0, u 3⟫ - (p / q) * r0) * q = 0 := by field_simp [hq_ne]; linarith only [h]
    linarith only [(mul_eq_zero.mp h1).resolve_right hq_ne]
  have hu0_lin : (s / c + 2 * (p / q) - k) * r0 = 1 := by
    have h := hz_e (u 0) (hu_mem 0)
    rw [hue 0, hu0_1, hu0_2, hu0_3, hu0_8, hu0_5] at h
    have h1 : ((s / c + 2 * (p / q) - k) * r0) * t = 1 * t := by linarith only [h]
    exact mul_right_cancel₀ ht_pos.ne' h1
  have hu0_sq : ((s / c) ^ 2 + 2 * (p / q) ^ 2 + 1) * r0 ^ 2 = 1 := by
    have h := hinner_onb (u 0) (u 0) (hu_mem 0) (hu_mem 0)
    rw [hu_sq 0, hu0_1, hu0_2, hu0_3, hu0_8, hu0_5] at h
    linarith only [h]
  have hu0_eq : (s / c + 2 * (p / q) - k) ^ 2 = (s / c) ^ 2 + 2 * (p / q) ^ 2 + 1 := by
    have h1 : ((s / c + 2 * (p / q) - k) ^ 2) * r0 ^ 2 =
        ((s / c) ^ 2 + 2 * (p / q) ^ 2 + 1) * r0 ^ 2 := by
      have hsq := congrArg (· ^ 2) hu0_lin
      nlinarith only [hsq, hu0_sq]
    exact mul_right_cancel₀ (sq_pos_of_pos hr0_pos).ne' h1
  -- Cone-polarity via q9_187_cone_alg
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  let w1 : ℝ := ⟪w, u 1⟫
  let w2 : ℝ := ⟪w, u 2⟫
  let w3 : ℝ := ⟪w, u 3⟫
  let w4 : ℝ := ⟪w, u 8⟫
  let w5 : ℝ := ⟪w, e5⟫
  have hw_L : ∀ i : Fin 9, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hL1 : 0 ≤ w1 := hw_L 1
  have hL2 : 0 ≤ w2 := hw_L 2
  have hL3 : 0 ≤ w3 := hw_L 3
  have hL8 : 0 ≤ w4 := hw_L 8
  have hL0 : 0 ≤ (s / c) * r0 * w1 + (p / q) * r0 * w2 + (p / q) * r0 * w3 - r0 * w5 := by
    have h := hw_L 0
    rw [hinner_onb w (u 0) hw (hu_mem 0), hu0_1, hu0_2, hu0_3, hu0_8, hu0_5] at h
    dsimp only [w1, w2, w3, w4, w5]; linarith only [h]
  have hL4 : 0 ≤ s ^ 2 * w1 + c * w4 - s * c * w5 := by
    have h := hw_L 4
    rw [hinner_onb w (u 4) hw (hu_mem 4), hu4_1, hu4_2, hu4_3, hu4_8, hu4_5] at h
    dsimp only [w1, w2, w3, w4, w5]; linarith only [h]
  have hL5 : 0 ≤ c * w1 + s * w5 := by
    have h := hw_L 5
    rw [hu5_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
    dsimp only [w1, w5]; linarith only [h]
  have hL6 : 0 ≤ q * w2 + s * p * w4 + p * w5 := by
    have h := hw_L 6
    rw [hinner_onb w (u 6) hw (hu_mem 6), hu6_1, hu6_2, hu6_3, hu6_8, hu6_5] at h
    dsimp only [w1, w2, w3, w4, w5]; linarith only [h]
  have hL7 : 0 ≤ q * w3 + s * p * w4 + p * w5 := by
    have h := hw_L 7
    rw [hinner_onb w (u 7) hw (hu_mem 7), hu7_1, hu7_2, hu7_3, hu7_8, hu7_5] at h
    dsimp only [w1, w2, w3, w4, w5]; linarith only [h]
  have hwe : ⟪w, eLast d⟫ = (w1 + w2 + w3 + w4 + k * w5) * t := hz_e w hw
  have hwnorm : ‖w‖ ^ 2 = w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner_onb w w hw hw]; dsimp only [w1, w2, w3, w4, w5]; ring
  obtain ⟨hlin_nn, hquad⟩ := q9_187_cone_alg hc_pos hc_lt1 hs_pos hs_sq hk_pos hk_mul rfl
    hp_pos hp_mul hq_pos rfl hr0_pos hu0_eq hL1 hL2 hL3 hL8 hL0 hL4 hL5 hL6 hL7
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg hlin_nn ht_pos.le
  · rw [hwe, hwnorm, mul_pow, ht_sq]
    nlinarith only [hquad, show (0 : ℝ) < 1 - 2 * r2 by linarith only [hr2]]

lemma prove_H3 : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro r2 X A Q v _ hr2 hAX hQX _ hA2 _ hnorm hdiam hAcl hAQ hvinj hvQ hE hN hnojoin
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
  obtain ⟨hMdim, hMpol⟩ := q9_187_lift_dim_and_conePolar hr2 hvinj (fun i => hnorm (v i) (hQX (hvQ i)))
    hE hN hMdim_le
  have hdim_sum : Module.finrank ℝ UA + Module.finrank ℝ UM = 6 + 1 := by
    rw [hAdim, hA2, hMdim]
  exact hnojoin (cone_polar_join_saturation hr2 hAX hMX hAne hMne hnorm hdiam hjoinAM hdim_sum hApol hMpol)

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.prove_H3
