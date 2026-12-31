import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical NNReal

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def det3 (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private lemma det3_add_right (a b x y : E3) :
    det3 a b (x + y) = det3 a b x + det3 a b y := by
  simp only [det3, PiLp.add_apply]
  ring

private lemma det3_smul_right (a b x : E3) (r : ℝ) :
    det3 a b (r • x) = r * det3 a b x := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_self_13 (a b : E3) : det3 a b a = 0 := by
  simp only [det3]
  ring

private lemma det3_self_23 (a b : E3) : det3 a b b = 0 := by
  simp only [det3]
  ring

private lemma det3_swap_23 (a b c : E3) : det3 a c b = -det3 a b c := by
  simp only [det3]
  ring

private lemma cramer4 (a b c d : E3) :
    det3 b c d • a + (-det3 a c d) • b + det3 a b d • c + (-det3 a b c) • d = 0 := by
  ext i
  fin_cases i
  · change det3 b c d * a 0 + (-det3 a c d) * b 0 + det3 a b d * c 0 + (-det3 a b c) * d 0 = 0
    simp only [det3]; ring
  · change det3 b c d * a 1 + (-det3 a c d) * b 1 + det3 a b d * c 1 + (-det3 a b c) * d 1 = 0
    simp only [det3]; ring
  · change det3 b c d * a 2 + (-det3 a c d) * b 2 + det3 a b d * c 2 + (-det3 a b c) * d 2 = 0
    simp only [det3]; ring

private lemma exists_lin_dep_of_det3_eq_zero (a b c : E3) (hdet : det3 a b c = 0) :
    ∃ l1 l2 l3 : ℝ, (l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0) ∧ l1 • a + l2 • b + l3 • c = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j =>
    match j with
    | 0 => a i
    | 1 => b i
    | 2 => c i)
  have hMdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    have hEq :
        M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 =
        det3 a b c := by
      simp only [M, Matrix.of_apply, det3]
      ring
    linarith
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  refine ⟨v 0, v 1, v 2, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hv_ne
    ext i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  · ext i
    have hi := congrFun hv_mul i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    linarith

private lemma inner_ge_of_dist_le {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) (hd : dist x y ≤ 1) :
    (1 : ℝ) / 14 ≤ ⟪x, y⟫ := by
  have h1 : ‖x - y‖ ^ 2 ≤ 1 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have h2 := norm_sub_sq_real x y
  linarith

private lemma inner_eq_of_dist_eq {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) (hd : dist x y = 1) :
    ⟪x, y⟫ = (1 : ℝ) / 14 := by
  have h1 : ‖x - y‖ ^ 2 = 1 := by
    rw [← dist_eq_norm, hd]
    norm_num
  have h2 := norm_sub_sq_real x y
  linarith

private lemma norm_mul_norm_eq {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) :
    ‖x‖ * ‖y‖ = (4 : ℝ) / 7 := by
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  have hsq : (‖x‖ * ‖y‖) ^ 2 = ((4 : ℝ) / 7) ^ 2 := by
    calc
      (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ = ((4 : ℝ) / 7) ^ 2 := by rw [hx, hy]; ring
  nlinarith [mul_nonneg hnx hny]

private lemma angle_le_arccos {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) (hd : dist x y ≤ 1) :
    InnerProductGeometry.angle x y ≤ Real.arccos ((1 : ℝ) / 8) := by
  have hinner := inner_ge_of_dist_le hx hy hd
  have hmul := norm_mul_norm_eq hx hy
  rw [InnerProductGeometry.angle, hmul]
  apply Real.arccos_le_arccos
  linarith

private lemma angle_eq_arccos {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) (hd : dist x y = 1) :
    InnerProductGeometry.angle x y = Real.arccos ((1 : ℝ) / 8) := by
  have hinner := inner_eq_of_dist_eq hx hy hd
  have hmul := norm_mul_norm_eq hx hy
  rw [InnerProductGeometry.angle, hmul, hinner]
  norm_num

private lemma not_pos_comb_two {x y z w : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7) (hz : ‖z‖ ^ 2 = (4 : ℝ) / 7)
    (hxy : x ≠ y)
    (hxw : (1 : ℝ) / 14 ≤ ⟪x, w⟫) (hyw : (1 : ℝ) / 14 ≤ ⟪y, w⟫) (hzw : ⟪z, w⟫ = (1 : ℝ) / 14)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcomb : z = α • x + β • y) : False := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hsub := norm_sub_sq_real x y
  have hlt_inner : ⟪x, y⟫ < (4 : ℝ) / 7 := by linarith
  have hnorm : ‖z‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + 2 * α * β * ⟪x, y⟫ + β ^ 2 * ‖y‖ ^ 2 := by
    rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]
    ring
  have hsum_gt : 1 < α + β := by
    have hαβ : 0 < α * β := mul_pos hα hβ
    have hlt_sq : (4 : ℝ) / 7 < (α + β) ^ 2 * ((4 : ℝ) / 7) := by
      nlinarith [hz, hx, hy, hnorm, hlt_inner, hαβ]
    nlinarith
  have hinner : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

private lemma not_pos_comb_three {x y u z w : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7)
    (hu : ‖u‖ ^ 2 = (4 : ℝ) / 7) (hz : ‖z‖ ^ 2 = (4 : ℝ) / 7)
    (hxy : x ≠ y)
    (hxw : (1 : ℝ) / 14 ≤ ⟪x, w⟫) (hyw : (1 : ℝ) / 14 ≤ ⟪y, w⟫)
    (huw : (1 : ℝ) / 14 ≤ ⟪u, w⟫) (hzw : ⟪z, w⟫ = (1 : ℝ) / 14)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hcomb : z = α • x + β • y + γ • u) : False := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hsub_xy := norm_sub_sq_real x y
  have hsub_xu := norm_sub_sq_real x u
  have hsub_yu := norm_sub_sq_real y u
  have hlt_xy : ⟪x, y⟫ < (4 : ℝ) / 7 := by linarith
  have hle_xu : ⟪x, u⟫ ≤ (4 : ℝ) / 7 := by nlinarith [sq_nonneg ‖x - u‖]
  have hle_yu : ⟪y, u⟫ ≤ (4 : ℝ) / 7 := by nlinarith [sq_nonneg ‖y - u‖]
  have hnorm :
      ‖z‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + β ^ 2 * ‖y‖ ^ 2 + γ ^ 2 * ‖u‖ ^ 2 +
        2 * α * β * ⟪x, y⟫ + 2 * α * γ * ⟪x, u⟫ + 2 * β * γ * ⟪y, u⟫ := by
    rw [hcomb, norm_add_sq_real, norm_add_sq_real, inner_add_left,
      norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hγ.le]
    ring
  have hsum_gt : 1 < α + β + γ := by
    have hαβ : 0 < α * β := mul_pos hα hβ
    have hαγ : 0 < α * γ := mul_pos hα hγ
    have hβγ : 0 < β * γ := mul_pos hβ hγ
    have hlt_sq : (4 : ℝ) / 7 < (α + β + γ) ^ 2 * ((4 : ℝ) / 7) := by
      nlinarith [hz, hx, hy, hu, hnorm, hlt_xy, hle_xu, hle_yu, hαβ, hαγ, hβγ]
    nlinarith
  have hinner : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ + γ * ⟪u, w⟫ := by
    rw [hcomb, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

private lemma eq_of_pos_smul_eq {x y : E3}
    (hx : ‖x‖ ^ 2 = (4 : ℝ) / 7) (hy : ‖y‖ ^ 2 = (4 : ℝ) / 7)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (heq : α • x = β • y) : x = y := by
  have hn := congrArg (fun v => ‖v‖ ^ 2) heq
  simp only [norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le, mul_pow, hx, hy] at hn
  have hαβ : α = β := by nlinarith
  rw [hαβ] at heq
  exact smul_right_injective E3 hβ.ne' heq

private lemma det3_ne_zero_of_has_nb (S : Finset E3)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {a b c : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : ∃ w ∈ S, dist a w = 1)
    (hnb : ∃ w ∈ S, dist b w = 1)
    (hnc : ∃ w ∈ S, dist c w = 1) :
    det3 a b c ≠ 0 := by
  intro hdet
  obtain ⟨l1, l2, l3, hne, hlin⟩ := exists_lin_dep_of_det3_eq_zero a b c hdet
  have hna2 := hnorm a ha
  have hnb2 := hnorm b hb
  have hnc2 := hnorm c hc
  have hiaa : ⟪a, a⟫ = (4 : ℝ) / 7 := by rw [real_inner_self_eq_norm_sq, hna2]
  have hiab : (1 : ℝ) / 14 ≤ ⟪b, a⟫ := inner_ge_of_dist_le hnb2 hna2 (hdiam b hb a ha)
  have hiac : (1 : ℝ) / 14 ≤ ⟪c, a⟫ := inner_ge_of_dist_le hnc2 hna2 (hdiam c hc a ha)
  have hdot : l1 * ⟪a, a⟫ + l2 * ⟪b, a⟫ + l3 * ⟪c, a⟫ = 0 := by
    have h0 := congrArg (fun v => ⟪v, a⟫) hlin
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0
    exact h0
  have hkill2 : ∀ {x y : E3}, x ∈ S → y ∈ S → x ≠ y → ∀ {r s : ℝ},
      r ≠ 0 → s ≠ 0 → r • x + s • y = 0 → False := by
    intro x y hx hy hxy r s hr hs hrs
    have hxn := hnorm x hx
    have hyn := hnorm y hy
    have hixx : ⟪x, x⟫ = (4 : ℝ) / 7 := by rw [real_inner_self_eq_norm_sq, hxn]
    have hiyx : (1 : ℝ) / 14 ≤ ⟪y, x⟫ := inner_ge_of_dist_le hyn hxn (hdiam y hy x hx)
    have hd0 : r * ⟪x, x⟫ + s * ⟪y, x⟫ = 0 := by
      have h0 := congrArg (fun v => ⟪v, x⟫) hrs
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0
      exact h0
    rcases lt_or_gt_of_ne hr with hr' | hr' <;> rcases lt_or_gt_of_ne hs with hs' | hs'
    · nlinarith
    · have heq : (-r) • x = s • y := by
        rw [neg_smul]
        exact eq_of_sub_eq_zero (by
          have hneg := congrArg Neg.neg hrs
          simp only [neg_add_rev, neg_zero] at hneg
          rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg)
      exact hxy (eq_of_pos_smul_eq hxn hyn (by linarith) hs' heq)
    · have heq : r • x = (-s) • y := by
        rw [neg_smul]
        exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; exact hrs)
      exact hxy (eq_of_pos_smul_eq hxn hyn hr' (by linarith) heq)
    · nlinarith
  have hkill1 : ∀ {x : E3}, x ∈ S → ∀ {r : ℝ}, r ≠ 0 → r • x = 0 → False := by
    intro x hx r hr hrx
    have hx0 : x = 0 := (smul_eq_zero.mp hrx).resolve_left hr
    have := hnorm x hx
    rw [hx0, norm_zero] at this
    norm_num at this
  by_cases h1 : l1 = 0
  · subst h1
    simp only [zero_smul, zero_add] at hlin
    by_cases h2 : l2 = 0
    · subst h2
      simp only [zero_smul, zero_add] at hlin
      have h3 : l3 ≠ 0 := by tauto
      exact hkill1 hc h3 hlin
    · by_cases h3 : l3 = 0
      · subst h3
        simp only [zero_smul, add_zero] at hlin
        exact hkill1 hb h2 hlin
      · exact hkill2 hb hc hbc h2 h3 hlin
  · by_cases h2 : l2 = 0
    · subst h2
      simp only [zero_smul, add_zero] at hlin
      by_cases h3 : l3 = 0
      · subst h3
        simp only [zero_smul, add_zero] at hlin
        exact hkill1 ha h1 hlin
      · exact hkill2 ha hc hac h1 h3 hlin
    · by_cases h3 : l3 = 0
      · subst h3
        simp only [zero_smul, add_zero] at hlin
        exact hkill2 ha hb hab h1 h2 hlin
      · have hsolve : ∀ {x y z : E3} (rx ry rz : ℝ),
            x ∈ S → y ∈ S → z ∈ S → x ≠ y → (∃ w ∈ S, dist z w = 1) →
            0 < rx → 0 < ry → 0 < rz → rx • x + ry • y = rz • z → False := by
          intro x y z rx ry rz hx hy hz hxy ⟨w, hw, hdw⟩ hrx hry hrz heq
          have hcomb : z = (rx / rz) • x + (ry / rz) • y := by
            have h1' : rz⁻¹ • (rz • z) = rz⁻¹ • (rx • x + ry • y) := congrArg (rz⁻¹ • ·) heq.symm
            rw [inv_smul_smul₀ hrz.ne', smul_add, smul_smul, smul_smul] at h1'
            simpa [div_eq_inv_mul] using h1'
          exact not_pos_comb_two (hnorm x hx) (hnorm y hy) (hnorm z hz) hxy
            (inner_ge_of_dist_le (hnorm x hx) (hnorm w hw) (hdiam x hx w hw))
            (inner_ge_of_dist_le (hnorm y hy) (hnorm w hw) (hdiam y hy w hw))
            (inner_eq_of_dist_eq (hnorm z hz) (hnorm w hw) hdw)
            (div_pos hrx hrz) (div_pos hry hrz) hcomb
        rcases lt_or_gt_of_ne h1 with h1' | h1' <;>
        rcases lt_or_gt_of_ne h2 with h2' | h2' <;>
        rcases lt_or_gt_of_ne h3 with h3' | h3'
        · nlinarith
        · exact hsolve (-l1) (-l2) l3 ha hb hc hab hnc (by linarith) (by linarith) h3' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve (-l1) (-l3) l2 ha hc hb hac hnb (by linarith) (by linarith) h2' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve l2 l3 (-l1) hb hc ha hbc hna h2' h3' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · exact hsolve (-l2) (-l3) l1 hb hc ha hbc hna (by linarith) (by linarith) h1' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve l1 l3 (-l2) ha hc hb hac hnb h1' h3' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · exact hsolve l1 l2 (-l3) ha hb hc hab hnc h1' h2' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · nlinarith

private lemma angle_crossing_case (S : Finset E3)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {a b c d : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hdab : dist a b = 1) (hdcd : dist c d = 1)
    (α β γ δ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (heq : α • a + γ • c = β • b + δ • d) :
    ∃ μ1 μ2 ν1 ν2 : ℝ, 0 < μ1 ∧ 0 < μ2 ∧ 0 < ν1 ∧ 0 < ν2 ∧
      μ1 • a + μ2 • b = ν1 • c + ν2 • d := by
  let v : E3 := α • a + γ • c
  have hv_eq : v = β • b + δ • d := heq
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hdot : ⟪v, a⟫ = 0 := by rw [hv0, inner_zero_left]
    have hna := hnorm a ha
    have hnc := hnorm c hc
    have hiaa : ⟪a, a⟫ = (4 : ℝ) / 7 := by rw [real_inner_self_eq_norm_sq, hna]
    have hica : (1 : ℝ) / 14 ≤ ⟪c, a⟫ := inner_ge_of_dist_le hnc hna (hdiam c hc a ha)
    have hexp : ⟪v, a⟫ = α * ⟪a, a⟫ + γ * ⟪c, a⟫ := by
      simp only [v, inner_add_left, real_inner_smul_left]
    nlinarith
  have hv_ac : v ∈ Submodule.span ℝ≥0 ({a, c} : Set E3) := by
    rw [Submodule.mem_span_pair]
    refine ⟨⟨α, hα.le⟩, ⟨γ, hγ.le⟩, ?_⟩
    rfl
  have hv_bd : v ∈ Submodule.span ℝ≥0 ({b, d} : Set E3) := by
    rw [Submodule.mem_span_pair]
    refine ⟨⟨β, hβ.le⟩, ⟨δ, hδ.le⟩, ?_⟩
    exact hv_eq.symm
  have hang_ac : InnerProductGeometry.angle a c =
      InnerProductGeometry.angle a v + InnerProductGeometry.angle v c :=
    InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hv_ne hv_ac
  have hang_bd : InnerProductGeometry.angle b d =
      InnerProductGeometry.angle b v + InnerProductGeometry.angle v d :=
    InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hv_ne hv_bd
  have htri_ab : InnerProductGeometry.angle a b ≤
      InnerProductGeometry.angle a v + InnerProductGeometry.angle v b :=
    InnerProductGeometry.angle_le_angle_add_angle a v b
  have htri_cd : InnerProductGeometry.angle c d ≤
      InnerProductGeometry.angle c v + InnerProductGeometry.angle v d :=
    InnerProductGeometry.angle_le_angle_add_angle c v d
  have hle_ac := angle_le_arccos (hnorm a ha) (hnorm c hc) (hdiam a ha c hc)
  have hle_bd := angle_le_arccos (hnorm b hb) (hnorm d hd) (hdiam b hb d hd)
  have heq_ab := angle_eq_arccos (hnorm a ha) (hnorm b hb) hdab
  have heq_cd := angle_eq_arccos (hnorm c hc) (hnorm d hd) hdcd
  have hcomm_vb : InnerProductGeometry.angle v b = InnerProductGeometry.angle b v :=
    InnerProductGeometry.angle_comm v b
  have hcomm_cv : InnerProductGeometry.angle c v = InnerProductGeometry.angle v c :=
    InnerProductGeometry.angle_comm c v
  have hab_eq : InnerProductGeometry.angle a b =
      InnerProductGeometry.angle a v + InnerProductGeometry.angle v b := by linarith
  have hcd_eq : InnerProductGeometry.angle c d =
      InnerProductGeometry.angle c v + InnerProductGeometry.angle v d := by linarith
  have hlt_pi : Real.arccos ((1 : ℝ) / 8) < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hv_ab : v ∈ Submodule.span ℝ≥0 ({a, b} : Set E3) := by
    rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff hv_ne).mp hab_eq with hpi | hmem
    · linarith
    · exact hmem
  have hv_cd : v ∈ Submodule.span ℝ≥0 ({c, d} : Set E3) := by
    rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff hv_ne).mp hcd_eq with hpi | hmem
    · linarith
    · exact hmem
  rw [Submodule.mem_span_pair] at hv_ab hv_cd
  obtain ⟨μ1, μ2, hμ⟩ := hv_ab
  obtain ⟨ν1, ν2, hν⟩ := hv_cd
  have hμ1_pos : (0 : ℝ) < (μ1 : ℝ) := by
    by_contra hle
    have h0 : μ1 = 0 := by
      ext
      exact le_antisymm (not_lt.mp hle) μ1.2
    rw [h0, zero_smul, zero_add] at hμ
    have hμ2_pos : (0 : ℝ) < (μ2 : ℝ) := by
      rcases eq_or_lt_of_le μ2.2 with h20 | h2p
      · exfalso; apply hv_ne
        have : μ2 = 0 := Subtype.ext h20.symm
        rw [this, zero_smul] at hμ
        exact hμ.symm
      · exact h2p
    have hcomb : b = (α / (μ2 : ℝ)) • a + (γ / (μ2 : ℝ)) • c := by
      have h1 : (μ2 : ℝ) • b = α • a + γ • c := hμ
      have h2 := congrArg ((μ2 : ℝ)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hμ2_pos.ne', smul_add, smul_smul, smul_smul] at h2
      simpa [div_eq_inv_mul] using h2
    exact not_pos_comb_two (hnorm a ha) (hnorm c hc) (hnorm b hb) hac
      (inner_ge_of_dist_le (hnorm a ha) (hnorm a ha) (hdiam a ha a ha))
      (inner_ge_of_dist_le (hnorm c hc) (hnorm a ha) (hdiam c hc a ha))
      (inner_eq_of_dist_eq (hnorm b hb) (hnorm a ha) (by rw [dist_comm]; exact hdab))
      (div_pos hα hμ2_pos) (div_pos hγ hμ2_pos) hcomb
  have hμ2_pos : (0 : ℝ) < (μ2 : ℝ) := by
    by_contra hle
    have h0 : μ2 = 0 := by
      ext
      exact le_antisymm (not_lt.mp hle) μ2.2
    rw [h0, zero_smul, add_zero] at hμ
    have hcomb : a = (β / (μ1 : ℝ)) • b + (δ / (μ1 : ℝ)) • d := by
      have h1 : (μ1 : ℝ) • a = β • b + δ • d := hμ.trans hv_eq
      have h2 := congrArg ((μ1 : ℝ)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hμ1_pos.ne', smul_add, smul_smul, smul_smul] at h2
      simpa [div_eq_inv_mul] using h2
    exact not_pos_comb_two (hnorm b hb) (hnorm d hd) (hnorm a ha) hbd
      (inner_ge_of_dist_le (hnorm b hb) (hnorm b hb) (hdiam b hb b hb))
      (inner_ge_of_dist_le (hnorm d hd) (hnorm b hb) (hdiam d hd b hb))
      (inner_eq_of_dist_eq (hnorm a ha) (hnorm b hb) hdab)
      (div_pos hβ hμ1_pos) (div_pos hδ hμ1_pos) hcomb
  have hν1_pos : (0 : ℝ) < (ν1 : ℝ) := by
    by_contra hle
    have h0 : ν1 = 0 := by
      ext
      exact le_antisymm (not_lt.mp hle) ν1.2
    rw [h0, zero_smul, zero_add] at hν
    have hν2_pos : (0 : ℝ) < (ν2 : ℝ) := by
      rcases eq_or_lt_of_le ν2.2 with h20 | h2p
      · exfalso; apply hv_ne
        have : ν2 = 0 := Subtype.ext h20.symm
        rw [this, zero_smul] at hν
        exact hν.symm
      · exact h2p
    have hcomb : d = (α / (ν2 : ℝ)) • a + (γ / (ν2 : ℝ)) • c := by
      have h1 : (ν2 : ℝ) • d = α • a + γ • c := hν
      have h2 := congrArg ((ν2 : ℝ)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hν2_pos.ne', smul_add, smul_smul, smul_smul] at h2
      simpa [div_eq_inv_mul] using h2
    exact not_pos_comb_two (hnorm a ha) (hnorm c hc) (hnorm d hd) hac
      (inner_ge_of_dist_le (hnorm a ha) (hnorm c hc) (hdiam a ha c hc))
      (inner_ge_of_dist_le (hnorm c hc) (hnorm c hc) (hdiam c hc c hc))
      (inner_eq_of_dist_eq (hnorm d hd) (hnorm c hc) (by rw [dist_comm]; exact hdcd))
      (div_pos hα hν2_pos) (div_pos hγ hν2_pos) hcomb
  have hν2_pos : (0 : ℝ) < (ν2 : ℝ) := by
    by_contra hle
    have h0 : ν2 = 0 := by
      ext
      exact le_antisymm (not_lt.mp hle) ν2.2
    rw [h0, zero_smul, add_zero] at hν
    have hcomb : c = (β / (ν1 : ℝ)) • b + (δ / (ν1 : ℝ)) • d := by
      have h1 : (ν1 : ℝ) • c = β • b + δ • d := hν.trans hv_eq
      have h2 := congrArg ((ν1 : ℝ)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hν1_pos.ne', smul_add, smul_smul, smul_smul] at h2
      simpa [div_eq_inv_mul] using h2
    exact not_pos_comb_two (hnorm b hb) (hnorm d hd) (hnorm c hc) hbd
      (inner_ge_of_dist_le (hnorm b hb) (hnorm d hd) (hdiam b hb d hd))
      (inner_ge_of_dist_le (hnorm d hd) (hnorm d hd) (hdiam d hd d hd))
      (inner_eq_of_dist_eq (hnorm c hc) (hnorm d hd) hdcd)
      (div_pos hβ hν1_pos) (div_pos hδ hν1_pos) hcomb
  exact ⟨(μ1 : ℝ), (μ2 : ℝ), (ν1 : ℝ), (ν2 : ℝ), hμ1_pos, hμ2_pos, hν1_pos, hν2_pos,
    hμ.trans hν.symm⟩

private lemma edges_cross (S : Finset E3)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {a b c d : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdab : dist a b = 1) (hdcd : dist c d = 1) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      α • a + β • b = γ • c + δ • d := by
  have hna : ∃ w ∈ S, dist a w = 1 := ⟨b, hb, hdab⟩
  have hnb : ∃ w ∈ S, dist b w = 1 := ⟨a, ha, by rw [dist_comm]; exact hdab⟩
  have hnc : ∃ w ∈ S, dist c w = 1 := ⟨d, hd, hdcd⟩
  have hnd : ∃ w ∈ S, dist d w = 1 := ⟨c, hc, by rw [dist_comm]; exact hdcd⟩
  have hex : ∃ l1 l2 l3 l4 : ℝ,
      l1 ≠ 0 ∧ l2 ≠ 0 ∧ l3 ≠ 0 ∧ l4 ≠ 0 ∧ l1 • a + l2 • b + l3 • c + l4 • d = 0 :=
    ⟨det3 b c d, -det3 a c d, det3 a b d, -det3 a b c,
      det3_ne_zero_of_has_nb S hnorm hdiam hb hc hd hbc hbd hcd hnb hnc hnd,
      neg_ne_zero.mpr (det3_ne_zero_of_has_nb S hnorm hdiam ha hc hd hac had hcd hna hnc hnd),
      det3_ne_zero_of_has_nb S hnorm hdiam ha hb hd hab had hbd hna hnb hnd,
      neg_ne_zero.mpr (det3_ne_zero_of_has_nb S hnorm hdiam ha hb hc hab hac hbc hna hnb hnc),
      cramer4 a b c d⟩
  obtain ⟨l1, l2, l3, l4, hl1, hl2, hl3, hl4, hlin⟩ := hex
  have hiaa : ⟪a, a⟫ = (4 : ℝ) / 7 := by rw [real_inner_self_eq_norm_sq, hnorm a ha]
  have hiba : (1 : ℝ) / 14 ≤ ⟪b, a⟫ := inner_ge_of_dist_le (hnorm b hb) (hnorm a ha) (hdiam b hb a ha)
  have hica : (1 : ℝ) / 14 ≤ ⟪c, a⟫ := inner_ge_of_dist_le (hnorm c hc) (hnorm a ha) (hdiam c hc a ha)
  have hida : (1 : ℝ) / 14 ≤ ⟪d, a⟫ := inner_ge_of_dist_le (hnorm d hd) (hnorm a ha) (hdiam d hd a ha)
  have hdot : l1 * ⟪a, a⟫ + l2 * ⟪b, a⟫ + l3 * ⟪c, a⟫ + l4 * ⟪d, a⟫ = 0 := by
    have h0 := congrArg (fun v => ⟪v, a⟫) hlin
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0
    exact h0
  have hkill3 : ∀ {x y u z : E3} (rx ry ru rz : ℝ),
      x ∈ S → y ∈ S → u ∈ S → z ∈ S → x ≠ y → (∃ w ∈ S, dist z w = 1) →
      0 < rx → 0 < ry → 0 < ru → 0 < rz →
      rx • x + ry • y + ru • u = rz • z → False := by
    intro x y u z rx ry ru rz hx hy hu hz hxy ⟨w, hw, hdw⟩ hrx hry hru hrz heq
    have hcomb : z = (rx / rz) • x + (ry / rz) • y + (ru / rz) • u := by
      have h1 := congrArg (rz⁻¹ • ·) heq.symm
      rw [inv_smul_smul₀ hrz.ne', smul_add, smul_add, smul_smul, smul_smul, smul_smul] at h1
      simpa [div_eq_inv_mul] using h1
    exact not_pos_comb_three (hnorm x hx) (hnorm y hy) (hnorm u hu) (hnorm z hz) hxy
      (inner_ge_of_dist_le (hnorm x hx) (hnorm w hw) (hdiam x hx w hw))
      (inner_ge_of_dist_le (hnorm y hy) (hnorm w hw) (hdiam y hy w hw))
      (inner_ge_of_dist_le (hnorm u hu) (hnorm w hw) (hdiam u hu w hw))
      (inner_eq_of_dist_eq (hnorm z hz) (hnorm w hw) hdw)
      (div_pos hrx hrz) (div_pos hry hrz) (div_pos hru hrz) hcomb
  rcases lt_or_gt_of_ne hl1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne hl2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne hl3 with h3 | h3 <;>
  rcases lt_or_gt_of_ne hl4 with h4 | h4
  · exfalso; nlinarith
  · exfalso
    exact hkill3 (-l1) (-l2) (-l3) l4 ha hb hc hd hab hnd (by linarith) (by linarith) (by linarith) h4 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · exfalso
    exact hkill3 (-l1) (-l2) (-l4) l3 ha hb hd hc hab hnc (by linarith) (by linarith) (by linarith) h3 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · exact ⟨-l1, -l2, l3, l4, by linarith, by linarith, h3, h4, by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg)⟩
  · exfalso
    exact hkill3 (-l1) (-l3) (-l4) l2 ha hc hd hb hac hnb (by linarith) (by linarith) (by linarith) h2 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · exact angle_crossing_case S hnorm hdiam ha hb hc hd hac hbd hdab hdcd
      (-l1) l2 (-l3) l4 (by linarith) h2 (by linarith) h4 (by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · obtain ⟨μ1, μ2, ν1, ν2, hμ1, hμ2, hν1, hν2, hres⟩ :=
      angle_crossing_case S hnorm hdiam ha hb hd hc had hbc hdab (by rw [dist_comm]; exact hdcd)
        (-l1) l2 (-l4) l3 (by linarith) h2 (by linarith) h3 (by
        rw [neg_smul, neg_smul]
        exact eq_of_sub_eq_zero (by
          have hneg := congrArg Neg.neg hlin
          simp only [neg_add_rev, neg_zero] at hneg
          rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
    exact ⟨μ1, μ2, ν2, ν1, hμ1, hμ2, hν2, hν1, by rw [hres, add_comm]⟩
  · exfalso
    exact hkill3 l2 l3 l4 (-l1) hb hc hd ha hbc hna h2 h3 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 (-l2) (-l3) (-l4) l1 hb hc hd ha hbc hna (by linarith) (by linarith) (by linarith) h1 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · obtain ⟨μ1, μ2, ν1, ν2, hμ1, hμ2, hν1, hν2, hres⟩ :=
      angle_crossing_case S hnorm hdiam ha hb hd hc had hbc hdab (by rw [dist_comm]; exact hdcd)
        l1 (-l2) l4 (-l3) h1 (by linarith) h4 (by linarith) (by
        rw [neg_smul, neg_smul]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin))
    exact ⟨μ1, μ2, ν2, ν1, hμ1, hμ2, hν2, hν1, by rw [hres, add_comm]⟩
  · exact angle_crossing_case S hnorm hdiam ha hb hc hd hac hbd hdab hdcd
      l1 (-l2) l3 (-l4) h1 (by linarith) h3 (by linarith) (by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 l1 l3 l4 (-l2) ha hc hd hb hac hnb h1 h3 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exact ⟨l1, l2, -l3, -l4, h1, h2, by linarith, by linarith, by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin)⟩
  · exfalso
    exact hkill3 l1 l2 l4 (-l3) ha hb hd hc hab hnc h1 h2 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 l1 l2 l3 (-l4) ha hb hc hd hab hnd h1 h2 h3 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso; nlinarith

private lemma same_side_of_deg_ge_two (S : Finset E3)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {u v z w1 w2 : E3} (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (hw1 : w1 ∈ S) (hw2 : w2 ∈ S)
    (huv : dist u v = 1) (huz : dist u z = 1) (hzv : z ≠ v)
    (hvw1 : dist v w1 = 1) (hvw2 : dist v w2 = 1)
    (hw1u : w1 ≠ u) (hw2u : w2 ≠ u) :
    0 < det3 v u w1 * det3 v u w2 := by
  have hne_vu : v ≠ u := by
    intro h; rw [h, dist_self] at huv; norm_num at huv
  have hne_uz : u ≠ z := by
    intro h; rw [h, dist_self] at huz; norm_num at huz
  have hne_vw1 : v ≠ w1 := by
    intro h; rw [h, dist_self] at hvw1; norm_num at hvw1
  have hne_vw2 : v ≠ w2 := by
    intro h; rw [h, dist_self] at hvw2; norm_num at hvw2
  have hnu : ∃ w ∈ S, dist u w = 1 := ⟨v, hv, huv⟩
  have hnv : ∃ w ∈ S, dist v w = 1 := ⟨u, hu, by rw [dist_comm]; exact huv⟩
  have hnz : ∃ w ∈ S, dist z w = 1 := ⟨u, hu, by rw [dist_comm]; exact huz⟩
  have hnw1 : ∃ w ∈ S, dist w1 w = 1 := ⟨v, hv, by rw [dist_comm]; exact hvw1⟩
  have hnw2 : ∃ w ∈ S, dist w2 w = 1 := ⟨v, hv, by rw [dist_comm]; exact hvw2⟩
  have hdw1_ne : det3 v u w1 ≠ 0 :=
    det3_ne_zero_of_has_nb S hnorm hdiam hv hu hw1 hne_vu hne_vw1 hw1u.symm hnv hnu hnw1
  have hdw2_ne : det3 v u w2 ≠ 0 :=
    det3_ne_zero_of_has_nb S hnorm hdiam hv hu hw2 hne_vu hne_vw2 hw2u.symm hnv hnu hnw2
  have hdz_ne : det3 v u z ≠ 0 :=
    det3_ne_zero_of_has_nb S hnorm hdiam hv hu hz hne_vu hzv.symm hne_uz hnv hnu hnz
  have hsame : ∀ {w : E3}, w ∈ S → dist v w = 1 → w ≠ u →
      ¬ (det3 v u z * det3 v u w < 0) := by
    intro w hw hvw hwu hneg
    have hzw : z ≠ w := by
      intro h; rw [h] at hneg
      nlinarith [sq_nonneg (det3 v u w)]
    have hne_vw : v ≠ w := by
      intro h; rw [h, dist_self] at hvw; norm_num at hvw
    obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hcross⟩ :=
      edges_cross S hnorm hdiam hu hz hv hw hne_uz hne_vu.symm hwu.symm hzv hzw hne_vw huz hvw
    have hdet := congrArg (det3 v u) hcross
    rw [det3_add_right, det3_add_right, det3_smul_right, det3_smul_right,
      det3_smul_right, det3_smul_right, det3_self_23, det3_self_13] at hdet
    have h1 : β * det3 v u z = δ * det3 v u w := by linarith
    have h2 : β * (det3 v u z) ^ 2 = δ * (det3 v u z * det3 v u w) := by
      calc
        β * (det3 v u z) ^ 2 = (β * det3 v u z) * det3 v u z := by ring
        _ = (δ * det3 v u w) * det3 v u z := by rw [h1]
        _ = δ * (det3 v u z * det3 v u w) := by ring
    nlinarith [sq_pos_of_ne_zero hdz_ne]
  have hs1 : 0 ≤ det3 v u z * det3 v u w1 := not_lt.mp (hsame hw1 hvw1 hw1u)
  have hs2 : 0 ≤ det3 v u z * det3 v u w2 := not_lt.mp (hsame hw2 hvw2 hw2u)
  have hmul : 0 < (det3 v u z * det3 v u w1) * (det3 v u z * det3 v u w2) := by
    have h1 : det3 v u z * det3 v u w1 ≠ 0 := mul_ne_zero hdz_ne hdw1_ne
    have h2 : det3 v u z * det3 v u w2 ≠ 0 := mul_ne_zero hdz_ne hdw2_ne
    exact mul_pos (lt_of_le_of_ne hs1 h1.symm) (lt_of_le_of_ne hs2 h2.symm)
  have hsq : 0 < (det3 v u z) ^ 2 := sq_pos_of_ne_zero hdz_ne
  nlinarith

private lemma exists_deg_le_two (S : Finset E3) (hS : S.Nonempty)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∃ x ∈ S, (S.filter (fun y => dist x y = 1)).card ≤ 2 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv⟩ := hS
  have hdegv : 3 ≤ (S.filter (fun y => dist v y = 1)).card := hall v hv
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdegv
  obtain ⟨u1, u2, u3, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hu1_f : u1 ∈ S.filter (fun y => dist v y = 1) := hTsub (by simp)
  have hu2_f : u2 ∈ S.filter (fun y => dist v y = 1) := hTsub (by simp)
  have hu3_f : u3 ∈ S.filter (fun y => dist v y = 1) := hTsub (by simp)
  have hu1 : u1 ∈ S := (Finset.mem_filter.mp hu1_f).1
  have hu2 : u2 ∈ S := (Finset.mem_filter.mp hu2_f).1
  have hu3 : u3 ∈ S := (Finset.mem_filter.mp hu3_f).1
  have hd1 : dist v u1 = 1 := (Finset.mem_filter.mp hu1_f).2
  have hd2 : dist v u2 = 1 := (Finset.mem_filter.mp hu2_f).2
  have hd3 : dist v u3 = 1 := (Finset.mem_filter.mp hu3_f).2
  have hex_other : ∀ {u : E3}, u ∈ S → ∃ z ∈ S, dist u z = 1 ∧ z ≠ v := by
    intro u hu
    have hdegu : 3 ≤ (S.filter (fun y => dist u y = 1)).card := hall u hu
    have hpos : 0 < ((S.filter (fun y => dist u y = 1)).erase v).card := by
      have h2 := Finset.pred_card_le_card_erase (s := S.filter (fun y => dist u y = 1)) (a := v)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
    have hzf := Finset.mem_filter.mp (Finset.mem_erase.mp hz).2
    exact ⟨z, hzf.1, hzf.2, hzv⟩
  obtain ⟨z1, hz1, hdz1, hz1v⟩ := hex_other hu1
  obtain ⟨z2, hz2, hdz2, hz2v⟩ := hex_other hu2
  obtain ⟨z3, hz3, hdz3, hz3v⟩ := hex_other hu3
  have hp1 : 0 < det3 v u1 u2 * det3 v u1 u3 :=
    same_side_of_deg_ge_two S hnorm hdiam hu1 hv hz1 hu2 hu3
      (by rw [dist_comm]; exact hd1) hdz1 hz1v hd2 hd3 hu12.symm hu13.symm
  have hp2 : 0 < det3 v u2 u1 * det3 v u2 u3 :=
    same_side_of_deg_ge_two S hnorm hdiam hu2 hv hz2 hu1 hu3
      (by rw [dist_comm]; exact hd2) hdz2 hz2v hd1 hd3 hu12 hu23.symm
  have hp3 : 0 < det3 v u3 u1 * det3 v u3 u2 :=
    same_side_of_deg_ge_two S hnorm hdiam hu3 hv hz3 hu1 hu2
      (by rw [dist_comm]; exact hd3) hdz3 hz3v hd1 hd2 hu13 hu23
  rw [det3_swap_23 v u1 u2] at hp2
  rw [det3_swap_23 v u1 u3, det3_swap_23 v u2 u3] at hp3
  have hprod : 0 < (det3 v u1 u2 * det3 v u1 u3) *
      ((-det3 v u1 u2) * det3 v u2 u3) *
      ((-det3 v u1 u3) * (-det3 v u2 u3)) :=
    mul_pos (mul_pos hp1 hp2) hp3
  nlinarith [sq_nonneg (det3 v u1 u2 * det3 v u2 u3 * det3 v u1 u3)]

private lemma three_colorable_of_sphere (S : Finset E3)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = (4 : ℝ) / 7)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∃ c : E3 → Fin 3, ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y := by
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx, hdeg⟩ := exists_deg_le_two S hne hnorm hdiam
      have hcard_lt : (S.erase x).card < n := by
        rw [← hN]
        exact Finset.card_erase_lt_of_mem hx
      have hnorm' : ∀ y ∈ S.erase x, ‖y‖ ^ 2 = (4 : ℝ) / 7 :=
        fun y hy => hnorm y (Finset.mem_of_mem_erase hy)
      have hdiam' : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, dist y z ≤ 1 :=
        fun y hy z hz => hdiam y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
      obtain ⟨c', hc'⟩ := ih (S.erase x).card hcard_lt (S.erase x) hnorm' hdiam' rfl
      let used : Finset (Fin 3) := (S.filter (fun y => dist x y = 1)).image c'
      have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
        calc
          used.card ≤ (S.filter (fun y => dist x y = 1)).card := Finset.card_image_le
          _ ≤ 2 := hdeg
          _ < 3 := by decide
          _ = (Finset.univ : Finset (Fin 3)).card := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun z => if z = x then col else c' z, ?_⟩
      intro u hu v hv hd
      by_cases hux : u = x
      · subst hux
        by_cases hvx : v = u
        · subst hvx; simp at hd
        · simp only [ite_true, if_neg hvx]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hv, hd⟩)
      · by_cases hvx : v = x
        · subst hvx
          simp only [if_neg hux, ite_true]
          intro heq
          apply hcol
          rw [← heq]
          exact Finset.mem_image_of_mem c'
            (Finset.mem_filter.mpr ⟨hu, by rw [dist_comm]; exact hd⟩)
        · simp only [if_neg hux, if_neg hvx]
          exact hc' u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) hd
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => 0, by simp⟩

private lemma exists_isometric_to_E3 (W : Submodule ℝ (Space 9))
    (hdim : Module.finrank ℝ W ≤ 3) :
    ∃ ι : W → E3, ∀ x y : W, ⟪ι x, ι y⟫ = ⟪x, y⟫ := by
  let k : ℕ := Module.finrank ℝ W
  let b := stdOrthonormalBasis ℝ W
  let ι : W → E3 := fun x =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun i : Fin 3 => if hi : i.1 < k then (b.repr x) ⟨i.1, hi⟩ else 0)
  refine ⟨ι, ?_⟩
  intro x y
  have h1 : ⟪x, y⟫ = ⟪b.repr x, b.repr y⟫ := (b.repr.inner_map_map x y).symm
  rw [h1, PiLp.inner_apply, PiLp.inner_apply]
  have h2 : ∀ i : Fin 3,
      ι x i = if hi : i.1 < k then (b.repr x) ⟨i.1, hi⟩ else 0 := fun i => rfl
  have h3 : ∀ i : Fin 3,
      ι y i = if hi : i.1 < k then (b.repr y) ⟨i.1, hi⟩ else 0 := fun i => rfl
  simp only [RCLike.inner_apply, conj_trivial, h2, h3]
  have hsum_eq :
      (∑ i : Fin 3, (if hi : i.1 < k then (b.repr y) ⟨i.1, hi⟩ else 0) *
        (if hi : i.1 < k then (b.repr x) ⟨i.1, hi⟩ else 0)) =
      ∑ i : Fin 3, if hi : i.1 < k then (b.repr y) ⟨i.1, hi⟩ * (b.repr x) ⟨i.1, hi⟩ else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  rw [hsum_eq]
  let f : Fin k → ℝ := fun j => (b.repr y) j * (b.repr x) j
  change (∑ i : Fin 3, if hi : i.1 < k then f ⟨i.1, hi⟩ else 0) = ∑ j : Fin k, f j
  have hbij :
      (∑ j : Fin k, f j) =
      ∑ i ∈ (Finset.univ : Finset (Fin 3)).filter (fun i : Fin 3 => i.1 < k),
        if hi : i.1 < k then f ⟨i.1, hi⟩ else 0 := by
    refine Finset.sum_nbij (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hdim⟩ : Fin 3)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j1 _ j2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      have hik : i.1 < k := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp [j.2]
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> rfl

theorem main_proof : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro F hdiam ⟨K, hKF, hKcard, hKcl, hKjoin⟩
  let p : Space 9 := ((7 : ℝ)⁻¹) • ∑ y ∈ K, y
  have hsum_zero : ∑ y ∈ K, (y - p) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hKcard]
    ext i
    simp only [p, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  have hpar : ∀ x : Space 9,
      ∑ y ∈ K, ‖x - y‖ ^ 2 = 7 * ‖x - p‖ ^ 2 + ∑ y ∈ K, ‖y - p‖ ^ 2 := by
    intro x
    have hterm : ∀ y ∈ K,
        ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
      intro y _
      have hsub : x - y = (x - p) - (y - p) := by abel
      rw [hsub, norm_sub_sq_real]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hKcard, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum_zero,
      inner_zero_right]
    ring
  have hK_sum_dist : ∀ x ∈ K, ∑ y ∈ K, ‖x - y‖ ^ 2 = 6 := by
    intro x hx
    rw [← Finset.add_sum_erase K (fun y => ‖x - y‖ ^ 2) hx]
    have h0 : ‖x - x‖ ^ 2 = 0 := by simp
    have h1 : ∀ y ∈ K.erase x, ‖x - y‖ ^ 2 = 1 := by
      intro y hy
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hyK : y ∈ K := Finset.mem_of_mem_erase hy
      rw [← dist_eq_norm, hKcl x hx y hyK hne]
      norm_num
    rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hx,
      hKcard]
    norm_num
  have hsum_sq : ∑ y ∈ K, ‖y - p‖ ^ 2 = 3 := by
    have htot : ∑ x ∈ K, ∑ y ∈ K, ‖x - y‖ ^ 2 = 42 := by
      rw [Finset.sum_congr rfl hK_sum_dist, Finset.sum_const, hKcard]
      norm_num
    have htot2 : ∑ x ∈ K, ∑ y ∈ K, ‖x - y‖ ^ 2 =
        14 * ∑ y ∈ K, ‖y - p‖ ^ 2 := by
      have hrewrite : ∀ x ∈ K, ∑ y ∈ K, ‖x - y‖ ^ 2 = 7 * ‖x - p‖ ^ 2 + ∑ y ∈ K, ‖y - p‖ ^ 2 :=
        fun x _ => hpar x
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, hKcard, nsmul_eq_mul]
      ring
    linarith
  have hK_norm : ∀ y ∈ K, ‖y - p‖ ^ 2 = (3 : ℝ) / 7 := by
    intro y hy
    have h1 := hpar y
    rw [hK_sum_dist y hy, hsum_sq] at h1
    linarith
  have hK_inner : ∀ y ∈ K, ∀ z ∈ K, y ≠ z → ⟪y - p, z - p⟫ = -((1 : ℝ) / 14) := by
    intro y hy z hz hyz
    have h1 : ‖(y - p) - (z - p)‖ ^ 2 = 1 := by
      have hsub : (y - p) - (z - p) = y - z := by abel
      rw [hsub, ← dist_eq_norm, hKcl y hy z hz hyz]
      norm_num
    have h2 := norm_sub_sq_real (y - p) (z - p)
    rw [hK_norm y hy, hK_norm z hz] at h2
    linarith
  have hS_norm : ∀ x ∈ F \ K, ‖x - p‖ ^ 2 = (4 : ℝ) / 7 := by
    intro x hx
    have hsum7 : ∑ y ∈ K, ‖x - y‖ ^ 2 = 7 := by
      have hterm : ∀ y ∈ K, ‖x - y‖ ^ 2 = 1 := by
        intro y hy
        rw [← dist_eq_norm, hKjoin x hx y hy]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hKcard]
      norm_num
    have h1 := hpar x
    rw [hsum7, hsum_sq] at h1
    linarith
  have hS_ortho_K : ∀ x ∈ F \ K, ∀ y ∈ K, ⟪y - p, x - p⟫ = 0 := by
    intro x hx y hy
    have h1 : ‖(y - p) - (x - p)‖ ^ 2 = 1 := by
      have hsub : (y - p) - (x - p) = y - x := by abel
      rw [hsub, ← dist_eq_norm, dist_comm, hKjoin x hx y hy]
      norm_num
    have h2 := norm_sub_sq_real (y - p) (x - p)
    rw [hK_norm y hy, hS_norm x hx] at h2
    linarith
  let V : Submodule ℝ (Space 9) := Submodule.span ℝ {v : Space 9 | ∃ y ∈ K, v = y - p}
  have hS_mem_orth : ∀ x ∈ F \ K, x - p ∈ Vᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro v ⟨y, hy, rfl⟩
      exact hS_ortho_K x hx y hy
    · simp
    · intro u1 u2 _ _ h1 h2
      rw [inner_add_left, h1, h2, add_zero]
    · intro r u1 _ h1
      rw [real_inner_smul_left, h1, mul_zero]
  have hrankV : 6 ≤ Module.finrank ℝ V := by
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y0, hy0⟩ := hKne
    let K' : Finset (Space 9) := K.erase y0
    have hK'card : K'.card = 6 := by
      rw [Finset.card_erase_of_mem hy0, hKcard]
    let g : K' → V := fun y =>
      ⟨y.1 - p, Submodule.subset_span ⟨y.1, Finset.mem_of_mem_erase y.2, rfl⟩⟩
    have hli : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : ∑ y : K', c y • (y.1 - p) = 0 := by
        have h0 := congrArg Subtype.val hc
        simpa [g] using h0
      have hsq0 : ⟪∑ y : K', c y • (y.1 - p), ∑ z : K', c z • (z.1 - p)⟫ = 0 := by
        rw [hval, inner_zero_left]
      rw [sum_inner] at hsq0
      have hexp :
          (∑ y : K', ⟪c y • (y.1 - p), ∑ z : K', c z • (z.1 - p)⟫) =
          (1 : ℝ) / 2 * (∑ y : K', (c y) ^ 2) - (1 : ℝ) / 14 * (∑ y : K', c y) ^ 2 := by
        have hstep1 :
            (∑ y : K', ⟪c y • (y.1 - p), ∑ z : K', c z • (z.1 - p)⟫) =
            ∑ y : K', ∑ z : K', c y * c z * ⟪y.1 - p, z.1 - p⟫ := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hstep1]
        have hstep2 : ∀ y : K', ∀ z : K',
            c y * c z * ⟪y.1 - p, z.1 - p⟫ =
            (if y = z then (1 : ℝ) / 2 * (c y) ^ 2 else 0) - (1 : ℝ) / 14 * (c y * c z) := by
          intro y z
          by_cases hyz : y = z
          · subst hyz
            simp only [ite_true]
            rw [real_inner_self_eq_norm_sq, hK_norm y.1 (Finset.mem_of_mem_erase y.2)]
            ring
          · simp only [if_neg hyz]
            have hne : y.1 ≠ z.1 := fun h => hyz (Subtype.ext h)
            rw [hK_inner y.1 (Finset.mem_of_mem_erase y.2) z.1 (Finset.mem_of_mem_erase z.2) hne]
            ring
        have hstep3 :
            (∑ y : K', ∑ z : K', c y * c z * ⟪y.1 - p, z.1 - p⟫) =
            (∑ y : K', ∑ z : K', if y = z then (1 : ℝ) / 2 * (c y) ^ 2 else 0) -
            (∑ y : K', ∑ z : K', (1 : ℝ) / 14 * (c y * c z)) := by
          simp_rw [hstep2, Finset.sum_sub_distrib]
        rw [hstep3]
        have hdiag :
            (∑ y : K', ∑ z : K', if y = z then (1 : ℝ) / 2 * (c y) ^ 2 else 0) =
            (1 : ℝ) / 2 * ∑ y : K', (c y) ^ 2 := by
          simp [Finset.mul_sum]
        have hoff :
            (∑ y : K', ∑ z : K', (1 : ℝ) / 14 * (c y * c z)) =
            (1 : ℝ) / 14 * (∑ y : K', c y) ^ 2 := by
          rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum]
        rw [hdiag, hoff]
      rw [hexp] at hsq0
      have hcs : (∑ y : K', c y) ^ 2 ≤ ((Finset.univ : Finset K').card : ℝ) * ∑ y : K', (c y) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard6 : ((Finset.univ : Finset K').card : ℝ) = 6 := by
        simp [hK'card]
      rw [hcard6] at hcs
      have hsum_sq_nonneg : 0 ≤ ∑ y : K', (c y) ^ 2 :=
        Finset.sum_nonneg (fun y _ => sq_nonneg (c y))
      have hsum_sq_zero : ∑ y : K', (c y) ^ 2 = 0 := by linarith
      intro y
      have hy0' : (c y) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (c z))).mp hsum_sq_zero y
          (Finset.mem_univ y)
      exact sq_eq_zero_iff.mp hy0'
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hK'card] at hcard_le
    exact hcard_le
  have hrankW : Module.finrank ℝ Vᗮ ≤ 3 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V
    have h9 : Module.finrank ℝ (Space 9) = 9 := finrank_euclideanSpace_fin
    omega
  obtain ⟨ι, hι⟩ := exists_isometric_to_E3 Vᗮ hrankW
  let φ : Space 9 → E3 := fun x =>
    if hx : x - p ∈ Vᗮ then ι ⟨x - p, hx⟩ else 0
  have hφ_inner : ∀ x ∈ F \ K, ∀ y ∈ F \ K, ⟪φ x, φ y⟫ = ⟪x - p, y - p⟫ := by
    intro x hx y hy
    simp only [φ, dif_pos (hS_mem_orth x hx), dif_pos (hS_mem_orth y hy)]
    exact hι ⟨x - p, hS_mem_orth x hx⟩ ⟨y - p, hS_mem_orth y hy⟩
  have hφ_norm : ∀ x ∈ F \ K, ‖φ x‖ ^ 2 = (4 : ℝ) / 7 := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq, hφ_inner x hx x hx, real_inner_self_eq_norm_sq, hS_norm x hx]
  have hφ_dist : ∀ x ∈ F \ K, ∀ y ∈ F \ K, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    have hsq : dist (φ x) (φ y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : x - y = (x - p) - (y - p) := by abel
      rw [h1, norm_sub_sq_real, norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq (φ x), ← real_inner_self_eq_norm_sq (φ y),
        hφ_inner x hx x hx, hφ_inner y hy y hy, hφ_inner x hx y hy,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hd1 : 0 ≤ dist (φ x) (φ y) := dist_nonneg
    have hd2 : 0 ≤ dist x y := dist_nonneg
    nlinarith
  let S3 : Finset E3 := (F \ K).image φ
  have hS3_norm : ∀ u ∈ S3, ‖u‖ ^ 2 = (4 : ℝ) / 7 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact hφ_norm x hx
  have hS3_diam : ∀ u ∈ S3, ∀ v ∈ S3, dist u v ≤ 1 := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rw [hφ_dist x hx y hy]
    exact hdiam x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  obtain ⟨c3, hc3⟩ := three_colorable_of_sphere S3 hS3_norm hS3_diam
  let e : K ≃ Fin K.card := K.equivFin
  refine ⟨fun x =>
    if hx : x ∈ K then ⟨(e ⟨x, hx⟩).1, by have := (e ⟨x, hx⟩).2; omega⟩
    else ⟨7 + (c3 (φ x)).1, by have := (c3 (φ x)).2; omega⟩, ?_⟩
  intro x hx y hy hd
  by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
  · simp only [dif_pos hxK, dif_pos hyK]
    intro heq
    have hxy : x ≠ y := by
      intro h; subst h; simp at hd
    have hfin : e ⟨x, hxK⟩ = e ⟨y, hyK⟩ := Fin.ext (Fin.mk.inj heq)
    exact hxy (congrArg Subtype.val (e.injective hfin))
  · simp only [dif_pos hxK, dif_neg hyK]
    intro heq
    have hval := congrArg Fin.val heq
    simp only at hval
    have hlt := (e ⟨x, hxK⟩).2
    omega
  · simp only [dif_neg hxK, dif_pos hyK]
    intro heq
    have hval := congrArg Fin.val heq
    simp only at hval
    have hlt := (e ⟨y, hyK⟩).2
    omega
  · simp only [dif_neg hxK, dif_neg hyK]
    intro heq
    have hval := congrArg Fin.val heq
    simp only at hval
    have hxS : x ∈ F \ K := Finset.mem_sdiff.mpr ⟨hx, hxK⟩
    have hyS : y ∈ F \ K := Finset.mem_sdiff.mpr ⟨hy, hyK⟩
    have hne3 : c3 (φ x) ≠ c3 (φ y) :=
      hc3 (φ x) (Finset.mem_image_of_mem φ hxS) (φ y) (Finset.mem_image_of_mem φ hyS)
        (by rw [hφ_dist x hxS y hyS]; exact hd)
    exact hne3 (Fin.ext (by omega))

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H1.main_proof

