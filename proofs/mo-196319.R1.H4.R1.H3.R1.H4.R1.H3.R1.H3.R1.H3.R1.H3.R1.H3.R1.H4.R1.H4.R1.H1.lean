import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

open OMA.S_mo_196319 Metric Finset SimpleGraph
open scoped RealInnerProductSpace Classical

open OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1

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


private lemma unit_on_line {u v w : Space 9} (hu : ‖u‖ ^ 2 = 1)
    (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1) (hvw : v ≠ w)
    {t : ℝ} (hline : u - w = t • (v - w)) : u = w ∨ u = v := by
  have hu' : ‖u - w‖ ^ 2 = -2 * ⟪u - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw]
    ring
  have hv' : ‖v - w‖ ^ 2 = -2 * ⟪v - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hv, hw]
    ring
  rw [hline, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left] at hu'
  have ht : t ^ 2 = t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)))
    calc
      t ^ 2 * ‖v - w‖ ^ 2 = -2 * (t * ⟪v - w, w⟫) := hu'
      _ = t * ‖v - w‖ ^ 2 := by rw [hv']; ring
  have ht' : t * (t - 1) = 0 := by nlinarith only [ht]
  rcases mul_eq_zero.mp ht' with rfl | heq
  · left
    rw [zero_smul, sub_eq_zero] at hline
    exact hline
  · right
    have ht1 : t = 1 := sub_eq_zero.mp heq
    rw [ht1, one_smul] at hline
    exact sub_left_inj.mp hline

private lemma affine_relation_three {u v w : Space 9}
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c : ℝ) (habc : a + b + c = 0) (h : a • u + b • v + c • w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = -(a + b) := by linarith
  have hdiff : a • (u - w) + b • (v - w) = 0 := by
    rw [hc] at h
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_eq_add_neg, ← neg_smul]
    exact h
  have ha : a = 0 := by
    by_contra hane
    have hline : u - w = (a⁻¹ * -b) • (v - w) := by
      have hswap : a • (u - w) = (-b) • (v - w) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hdiff
      calc
        u - w = a⁻¹ • (a • (u - w)) := by rw [smul_smul, inv_mul_cancel₀ hane, one_smul]
        _ = (a⁻¹ * -b) • (v - w) := by rw [hswap, smul_smul]
    exact (unit_on_line hu hv hw hvw hline).elim huw huv
  have hb : b = 0 := by
    rw [ha, zero_smul, zero_add] at hdiff
    exact (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvw)
  exact ⟨ha, hb, by linarith⟩

private lemma small_block_li {m : ℕ} (hm : m ≤ 3) {u : Fin m → Space 9}
    (hn : ∀ i, ‖u i‖ ^ 2 = 1) (hinj : Function.Injective u)
    (p : Space 9) {t : ℝ} (ht : t ≠ 0) (hp : ∀ i, ⟪u i, p⟫ = t) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsum : ∑ i, a i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right ht
    rw [Finset.sum_mul]
    simpa only [sum_inner, real_inner_smul_left, hp, inner_zero_left] using
      congrArg (fun z : Space 9 => ⟪z, p⟫) ha
  interval_cases m
  · intro i
    exact Fin.elim0 i
  · intro i
    fin_cases i
    simpa using hsum
  · rw [Fin.sum_univ_two] at hsum ha
    have h1 : a 1 = -a 0 := by linarith
    rw [h1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at ha
    have hne : u 0 - u 1 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide +kernel : (0 : Fin 2) ≠ 1) (hinj h))
    have h0 := (smul_eq_zero.mp ha).resolve_right hne
    intro i
    fin_cases i
    · exact h0
    · change a 1 = 0; linarith
  · rw [Fin.sum_univ_three] at hsum ha
    have h := affine_relation_three (hn 0) (hn 1) (hn 2)
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 1) (hinj h))
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 2) (hinj h))
      (fun h => (by decide +kernel : (1 : Fin 3) ≠ 2) (hinj h)) _ _ _ hsum ha
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private lemma lift_injective (r2 : ℝ) : Function.Injective (liftVec (d := 8) r2) := by
  intro x y h
  ext i
  have hxy := congrArg (fun z : Space 9 => z i.castSucc) h
  simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta] at hxy
  exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) hxy

private lemma block_cost
    (n : ℕ) (r2 : ℝ) (B : Fin n → Finset (Space 8))
    (hr : r2 < (1 : ℝ) / 2)
    (hn : ∀ i, ∀ x ∈ B i, ‖x‖ ^ 2 = r2)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, dist x y = 1) :
    (∑ i, min 3 (B i).card) ≤ 9 := by
  let k (i : Fin n) := min 3 (B i).card
  have hk (i) : k i ≤ (B i).card := min_le_right _ _
  choose A hAB hA using fun i => Finset.exists_subset_card_eq (hk i)
  let e (i : Fin n) : Fin (k i) ≃ A i := (finCongr (hA i).symm).trans (A i).equivFin.symm
  let v (i : Fin n) (j : Fin (k i)) := liftVec r2 (e i j).val
  have hv_mem (i j) : (e i j).val ∈ B i := hAB i (e i j).prop
  have hli (i) : LinearIndependent ℝ (v i) :=
    small_block_li (min_le_left _ _) (fun j => liftVec_norm_sq hr (hn i _ (hv_mem i j)))
      ((lift_injective r2).comp (Subtype.val_injective.comp (e i).injective))
      (eLast 8) (ne_of_gt (Real.sqrt_pos.2 (by linarith))) (fun j => liftVec_inner_eLast _ _)
  have horth (i j : Fin n) (hij : i ≠ j) (a : Fin (k i)) (b : Fin (k j)) :
      ⟪v i a, v j b⟫ = 0 := by
    change ⟪liftVec r2 (e i a).val, liftVec r2 (e j b).val⟫ = 0
    rw [liftVec_inner_eq_one_sub_dist_sq hr (hn i _ (hv_mem i a)) (hn j _ (hv_mem j b)),
      hcross i j hij _ (hv_mem i a) _ (hv_mem j b)]
    norm_num
  let vAll (z : Σ i, Fin (k i)) := v z.1 z.2
  have hAll : LinearIndependent ℝ vAll := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    let w (i : Fin n) := ∑ j : Fin (k i), a ⟨i, j⟩ • v i j
    have hsum : ∑ i, w i = 0 := by
      simpa only [Fintype.sum_sigma, vAll, w] using ha
    have hw (i j : Fin n) (hij : i ≠ j) : ⟪w i, w j⟫ = 0 := by
      simp [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, horth i j hij]
    have hzi : w z.1 = 0 := by
      have h0 := congrArg (fun x : Space 9 => ⟪x, w z.1⟫) hsum
      simp only [sum_inner, inner_zero_left] at h0
      rw [Finset.sum_eq_single z.1 (fun i _ hi => hw i z.1 hi) (by simp)] at h0
      exact inner_self_eq_zero.mp h0
    exact Fintype.linearIndependent_iff.mp (hli z.1) (fun j => a ⟨z.1, j⟩) hzi z.2
  simpa [Fintype.card_sigma, k, finrank_euclideanSpace_fin] using hAll.fintype_card_le_finrank

theorem result : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  exact block_cost

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1.result
