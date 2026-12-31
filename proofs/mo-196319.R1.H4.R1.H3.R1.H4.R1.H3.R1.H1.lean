import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical NNReal

abbrev E3 := Space 3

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

private lemma inner_ge_of_dist_le {r2 : ℝ} {x y : E3}
    (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) (hd : dist x y ≤ 1) :
    r2 - (1 : ℝ) / 2 ≤ ⟪x, y⟫ := by
  have h1 : ‖x - y‖ ^ 2 ≤ 1 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have h2 := norm_sub_sq_real x y
  linarith

private lemma inner_eq_of_dist_eq {r2 : ℝ} {x y : E3}
    (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) (hd : dist x y = 1) :
    ⟪x, y⟫ = r2 - (1 : ℝ) / 2 := by
  have h1 : ‖x - y‖ ^ 2 = 1 := by
    rw [← dist_eq_norm, hd]
    norm_num
  have h2 := norm_sub_sq_real x y
  linarith

private lemma dist_eq_of_inner_eq {r2 : ℝ} {x y : E3}
    (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) (hin : ⟪x, y⟫ = r2 - (1 : ℝ) / 2) :
    dist x y = 1 := by
  have h2 := norm_sub_sq_real x y
  have hsq : ‖x - y‖ ^ 2 = 1 := by linarith
  have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
  rw [dist_eq_norm]
  nlinarith

private lemma norm_mul_norm_eq {r2 : ℝ} {x y : E3}
    (hr2 : (1 : ℝ) / 2 ≤ r2) (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) :
    ‖x‖ * ‖y‖ = r2 := by
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  have hsq : (‖x‖ * ‖y‖) ^ 2 = r2 ^ 2 := by
    calc
      (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ = r2 ^ 2 := by rw [hx, hy]; ring
  nlinarith [mul_nonneg hnx hny]

private lemma angle_le_arccos {r2 : ℝ} {x y : E3}
    (hr2 : (1 : ℝ) / 2 ≤ r2) (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) (hd : dist x y ≤ 1) :
    InnerProductGeometry.angle x y ≤ Real.arccos ((r2 - (1 : ℝ) / 2) / r2) := by
  have hinner := inner_ge_of_dist_le hx hy hd
  have hmul := norm_mul_norm_eq hr2 hx hy
  rw [InnerProductGeometry.angle, hmul]
  apply Real.arccos_le_arccos
  exact (div_le_div_iff_of_pos_right (by linarith : 0 < r2)).mpr hinner

private lemma angle_eq_arccos {r2 : ℝ} {x y : E3}
    (hr2 : (1 : ℝ) / 2 ≤ r2) (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) (hd : dist x y = 1) :
    InnerProductGeometry.angle x y = Real.arccos ((r2 - (1 : ℝ) / 2) / r2) := by
  have hinner := inner_eq_of_dist_eq hx hy hd
  have hmul := norm_mul_norm_eq hr2 hx hy
  rw [InnerProductGeometry.angle, hmul, hinner]

private lemma eq_of_pos_smul_eq {r2 : ℝ} {x y : E3}
    (hr2 : (1 : ℝ) / 2 ≤ r2) (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (heq : α • x = β • y) : x = y := by
  have hn := congrArg (fun v => ‖v‖ ^ 2) heq
  simp only [norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le, mul_pow, hx, hy] at hn
  have hsq : α ^ 2 = β ^ 2 := mul_right_cancel₀ (by linarith : r2 ≠ 0) hn
  have hαβ : α = β := by nlinarith
  rw [hαβ] at heq
  exact smul_right_injective E3 hβ.ne' heq

private lemma not_pos_comb_two {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
    {x y z : E3} (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S)
    (hxy : x ≠ y) (hzx : z ≠ x)
    (hnb : ∃ w ∈ S, dist z w = 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcomb : z = α • x + β • y) : False := by
  have hx := hnorm x hxS
  have hy := hnorm y hyS
  have hz := hnorm z hzS
  rcases lt_or_eq_of_le hr2 with hgt | heq_half
  · obtain ⟨w, hwS, hdw⟩ := hnb
    have hxw := inner_ge_of_dist_le hx (hnorm w hwS) (hdiam x hxS w hwS)
    have hyw := inner_ge_of_dist_le hy (hnorm w hwS) (hdiam y hyS w hwS)
    have hzw := inner_eq_of_dist_eq hz (hnorm w hwS) hdw
    have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hsub := norm_sub_sq_real x y
    have hlt_inner : ⟪x, y⟫ < r2 := by linarith
    have hnormz : ‖z‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + 2 * α * β * ⟪x, y⟫ + β ^ 2 * ‖y‖ ^ 2 := by
      rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]
      ring
    have hsum_gt : 1 < α + β := by
      have hαβ : 0 < α * β := mul_pos hα hβ
      have hlt_sq : 1 * r2 < (α + β) ^ 2 * r2 := by
        nlinarith [hz, hx, hy, hnormz, hlt_inner, hαβ]
      have hsq1 : 1 < (α + β) ^ 2 := lt_of_mul_lt_mul_right hlt_sq (by linarith : (0 : ℝ) ≤ r2)
      nlinarith
    have hinner : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ := by
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : α * (r2 - (1 : ℝ) / 2) ≤ α * ⟪x, w⟫ := mul_le_mul_of_nonneg_left hxw hα.le
    have h2 : β * (r2 - (1 : ℝ) / 2) ≤ β * ⟪y, w⟫ := mul_le_mul_of_nonneg_left hyw hβ.le
    have h3 : r2 - (1 : ℝ) / 2 < (α + β) * (r2 - (1 : ℝ) / 2) := by
      have := mul_lt_mul_of_pos_right hsum_gt (by linarith : 0 < r2 - (1 : ℝ) / 2)
      linarith
    linarith
  · have hdzx : dist z x ≠ 1 := by
      intro hd1
      have hizx := inner_eq_of_dist_eq hz hx hd1
      have hiyx := inner_ge_of_dist_le hy hx (hdiam y hyS x hxS)
      have hixx : ⟪x, x⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hx]
      have hexp : ⟪z, x⟫ = α * ⟪x, x⟫ + β * ⟪y, x⟫ := by
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 : 0 < α * ⟪x, x⟫ := mul_pos hα (by linarith)
      have h2 : 0 ≤ β * ⟪y, x⟫ := mul_nonneg hβ.le (by linarith)
      linarith
    apply hndom z hzS x hxS hzx hdzx
    intro w hwS hdw
    have hzw := inner_eq_of_dist_eq hz (hnorm w hwS) hdw
    have hxw := inner_ge_of_dist_le hx (hnorm w hwS) (hdiam x hxS w hwS)
    have hyw := inner_ge_of_dist_le hy (hnorm w hwS) (hdiam y hyS w hwS)
    have hexp : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ := by
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hxw0 : ⟪x, w⟫ = r2 - (1 : ℝ) / 2 := by
      have h2 : 0 ≤ β * ⟪y, w⟫ := mul_nonneg hβ.le (by linarith)
      have h1 : α * ⟪x, w⟫ ≤ 0 := by linarith
      have hle0 : ⟪x, w⟫ ≤ 0 := nonpos_of_mul_nonpos_right h1 hα
      linarith
    exact dist_eq_of_inner_eq hx (hnorm w hwS) hxw0

private lemma not_pos_comb_three {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
    {x y u z : E3} (hxS : x ∈ S) (hyS : y ∈ S) (huS : u ∈ S) (hzS : z ∈ S)
    (hxy : x ≠ y) (hzx : z ≠ x)
    (hnb : ∃ w ∈ S, dist z w = 1)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hcomb : z = α • x + β • y + γ • u) : False := by
  have hx := hnorm x hxS
  have hy := hnorm y hyS
  have hu := hnorm u huS
  have hz := hnorm z hzS
  rcases lt_or_eq_of_le hr2 with hgt | heq_half
  · obtain ⟨w, hwS, hdw⟩ := hnb
    have hxw := inner_ge_of_dist_le hx (hnorm w hwS) (hdiam x hxS w hwS)
    have hyw := inner_ge_of_dist_le hy (hnorm w hwS) (hdiam y hyS w hwS)
    have huw := inner_ge_of_dist_le hu (hnorm w hwS) (hdiam u huS w hwS)
    have hzw := inner_eq_of_dist_eq hz (hnorm w hwS) hdw
    have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hsub_xy := norm_sub_sq_real x y
    have hsub_xu := norm_sub_sq_real x u
    have hsub_yu := norm_sub_sq_real y u
    have hlt_xy : ⟪x, y⟫ < r2 := by linarith
    have hle_xu : ⟪x, u⟫ ≤ r2 := by nlinarith [sq_nonneg ‖x - u‖]
    have hle_yu : ⟪y, u⟫ ≤ r2 := by nlinarith [sq_nonneg ‖y - u‖]
    have hnormz :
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
      have hlt_sq : 1 * r2 < (α + β + γ) ^ 2 * r2 := by
        nlinarith [hz, hx, hy, hu, hnormz, hlt_xy, hle_xu, hle_yu, hαβ, hαγ, hβγ]
      have hsq1 : 1 < (α + β + γ) ^ 2 := lt_of_mul_lt_mul_right hlt_sq (by linarith : (0 : ℝ) ≤ r2)
      nlinarith
    have hinner : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ + γ * ⟪u, w⟫ := by
      rw [hcomb, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : α * (r2 - (1 : ℝ) / 2) ≤ α * ⟪x, w⟫ := mul_le_mul_of_nonneg_left hxw hα.le
    have h2 : β * (r2 - (1 : ℝ) / 2) ≤ β * ⟪y, w⟫ := mul_le_mul_of_nonneg_left hyw hβ.le
    have h3 : γ * (r2 - (1 : ℝ) / 2) ≤ γ * ⟪u, w⟫ := mul_le_mul_of_nonneg_left huw hγ.le
    have h4 : r2 - (1 : ℝ) / 2 < (α + β + γ) * (r2 - (1 : ℝ) / 2) := by
      have := mul_lt_mul_of_pos_right hsum_gt (by linarith : 0 < r2 - (1 : ℝ) / 2)
      linarith
    linarith
  · have hdzx : dist z x ≠ 1 := by
      intro hd1
      have hizx := inner_eq_of_dist_eq hz hx hd1
      have hiyx := inner_ge_of_dist_le hy hx (hdiam y hyS x hxS)
      have hiux := inner_ge_of_dist_le hu hx (hdiam u huS x hxS)
      have hixx : ⟪x, x⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hx]
      have hexp : ⟪z, x⟫ = α * ⟪x, x⟫ + β * ⟪y, x⟫ + γ * ⟪u, x⟫ := by
        rw [hcomb, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      have h1 : 0 < α * ⟪x, x⟫ := mul_pos hα (by linarith)
      have h2 : 0 ≤ β * ⟪y, x⟫ := mul_nonneg hβ.le (by linarith)
      have h3 : 0 ≤ γ * ⟪u, x⟫ := mul_nonneg hγ.le (by linarith)
      linarith
    apply hndom z hzS x hxS hzx hdzx
    intro w hwS hdw
    have hzw := inner_eq_of_dist_eq hz (hnorm w hwS) hdw
    have hxw := inner_ge_of_dist_le hx (hnorm w hwS) (hdiam x hxS w hwS)
    have hyw := inner_ge_of_dist_le hy (hnorm w hwS) (hdiam y hyS w hwS)
    have huw := inner_ge_of_dist_le hu (hnorm w hwS) (hdiam u huS w hwS)
    have hexp : ⟪z, w⟫ = α * ⟪x, w⟫ + β * ⟪y, w⟫ + γ * ⟪u, w⟫ := by
      rw [hcomb, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hxw0 : ⟪x, w⟫ = r2 - (1 : ℝ) / 2 := by
      have h2 : 0 ≤ β * ⟪y, w⟫ := mul_nonneg hβ.le (by linarith)
      have h3 : 0 ≤ γ * ⟪u, w⟫ := mul_nonneg hγ.le (by linarith)
      have h1 : α * ⟪x, w⟫ ≤ 0 := by linarith
      have hle0 : ⟪x, w⟫ ≤ 0 := nonpos_of_mul_nonpos_right h1 hα
      linarith
    exact dist_eq_of_inner_eq hx (hnorm w hwS) hxw0

private lemma det3_ne_zero_of_has_nb {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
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
  have hiaa : ⟪a, a⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hna2]
  have hiab : r2 - (1 : ℝ) / 2 ≤ ⟪b, a⟫ := inner_ge_of_dist_le hnb2 hna2 (hdiam b hb a ha)
  have hiac : r2 - (1 : ℝ) / 2 ≤ ⟪c, a⟫ := inner_ge_of_dist_le hnc2 hna2 (hdiam c hc a ha)
  have hdot : l1 * ⟪a, a⟫ + l2 * ⟪b, a⟫ + l3 * ⟪c, a⟫ = 0 := by
    have h0 := congrArg (fun v => ⟪v, a⟫) hlin
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0
    exact h0
  have hkill2 : ∀ {x y : E3}, x ∈ S → y ∈ S → x ≠ y → ∀ {r s : ℝ},
      r ≠ 0 → s ≠ 0 → r • x + s • y = 0 → False := by
    intro x y hx hy hxy r s hr hs hrs
    have hxn := hnorm x hx
    have hyn := hnorm y hy
    have hixx : ⟪x, x⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hxn]
    have hiyx : r2 - (1 : ℝ) / 2 ≤ ⟪y, x⟫ := inner_ge_of_dist_le hyn hxn (hdiam y hy x hx)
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
      exact hxy (eq_of_pos_smul_eq hr2 hxn hyn (by linarith) hs' heq)
    · have heq : r • x = (-s) • y := by
        rw [neg_smul]
        exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; exact hrs)
      exact hxy (eq_of_pos_smul_eq hr2 hxn hyn hr' (by linarith) heq)
    · nlinarith
  have hkill1 : ∀ {x : E3}, x ∈ S → ∀ {r : ℝ}, r ≠ 0 → r • x = 0 → False := by
    intro x hx r hr hrx
    have hx0 : x = 0 := (smul_eq_zero.mp hrx).resolve_left hr
    have := hnorm x hx
    rw [hx0, norm_zero] at this
    nlinarith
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
            x ∈ S → y ∈ S → z ∈ S → x ≠ y → z ≠ x → (∃ w ∈ S, dist z w = 1) →
            0 < rx → 0 < ry → 0 < rz → rx • x + ry • y = rz • z → False := by
          intro x y z rx ry rz hx hy hz hxy hzx hnbz hrx hry hrz heq
          have hcomb : z = (rx / rz) • x + (ry / rz) • y := by
            have h1' : rz⁻¹ • (rz • z) = rz⁻¹ • (rx • x + ry • y) := congrArg (rz⁻¹ • ·) heq.symm
            rw [inv_smul_smul₀ hrz.ne', smul_add, smul_smul, smul_smul] at h1'
            simpa [div_eq_inv_mul] using h1'
          exact not_pos_comb_two S hr2 hnorm hdiam hndom hx hy hz hxy hzx hnbz
            (div_pos hrx hrz) (div_pos hry hrz) hcomb
        rcases lt_or_gt_of_ne h1 with h1' | h1' <;>
        rcases lt_or_gt_of_ne h2 with h2' | h2' <;>
        rcases lt_or_gt_of_ne h3 with h3' | h3'
        · nlinarith
        · exact hsolve (-l1) (-l2) l3 ha hb hc hab hac.symm hnc (by linarith) (by linarith) h3' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve (-l1) (-l3) l2 ha hc hb hac hab.symm hnb (by linarith) (by linarith) h2' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve l2 l3 (-l1) hb hc ha hbc hab hna h2' h3' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · exact hsolve (-l2) (-l3) l1 hb hc ha hbc hab hna (by linarith) (by linarith) h1' (by
            rw [neg_smul, neg_smul]
            exact eq_of_sub_eq_zero (by
              have hneg := congrArg Neg.neg hlin
              simp only [neg_add_rev, neg_zero] at hneg
              rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
        · exact hsolve l1 l3 (-l2) ha hc hb hac hab.symm hnb h1' h3' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · exact hsolve l1 l2 (-l3) ha hb hc hab hac.symm hnc h1' h2' (by linarith) (by
            rw [neg_smul]
            exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
        · nlinarith

private lemma angle_crossing_case {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
    {a b c d : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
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
    have hiaa : ⟪a, a⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hna]
    have hica : r2 - (1 : ℝ) / 2 ≤ ⟪c, a⟫ := inner_ge_of_dist_le hnc hna (hdiam c hc a ha)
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
  have hle_ac := angle_le_arccos hr2 (hnorm a ha) (hnorm c hc) (hdiam a ha c hc)
  have hle_bd := angle_le_arccos hr2 (hnorm b hb) (hnorm d hd) (hdiam b hb d hd)
  have heq_ab := angle_eq_arccos hr2 (hnorm a ha) (hnorm b hb) hdab
  have heq_cd := angle_eq_arccos hr2 (hnorm c hc) (hnorm d hd) hdcd
  have hcomm_vb : InnerProductGeometry.angle v b = InnerProductGeometry.angle b v :=
    InnerProductGeometry.angle_comm v b
  have hcomm_cv : InnerProductGeometry.angle c v = InnerProductGeometry.angle v c :=
    InnerProductGeometry.angle_comm c v
  have hab_eq : InnerProductGeometry.angle a b =
      InnerProductGeometry.angle a v + InnerProductGeometry.angle v b := by linarith
  have hcd_eq : InnerProductGeometry.angle c d =
      InnerProductGeometry.angle c v + InnerProductGeometry.angle v d := by linarith
  have hlt_pi : Real.arccos ((r2 - (1 : ℝ) / 2) / r2) < Real.pi := by
    apply Real.arccos_lt_pi.mpr
    have hnn : 0 ≤ (r2 - (1 : ℝ) / 2) / r2 := div_nonneg (by linarith) (by linarith)
    linarith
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
    exact not_pos_comb_two S hr2 hnorm hdiam hndom ha hc hb hac hab.symm
      ⟨a, ha, by rw [dist_comm]; exact hdab⟩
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
    exact not_pos_comb_two S hr2 hnorm hdiam hndom hb hd ha hbd hab
      ⟨b, hb, hdab⟩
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
    exact not_pos_comb_two S hr2 hnorm hdiam hndom ha hc hd hac had.symm
      ⟨c, hc, by rw [dist_comm]; exact hdcd⟩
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
    exact not_pos_comb_two S hr2 hnorm hdiam hndom hb hd hc hbd hbc.symm
      ⟨d, hd, hdcd⟩
      (div_pos hβ hν1_pos) (div_pos hδ hν1_pos) hcomb
  exact ⟨(μ1 : ℝ), (μ2 : ℝ), (ν1 : ℝ), (ν2 : ℝ), hμ1_pos, hμ2_pos, hν1_pos, hν2_pos,
    hμ.trans hν.symm⟩

private lemma edges_cross {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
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
      det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom hb hc hd hbc hbd hcd hnb hnc hnd,
      neg_ne_zero.mpr (det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom ha hc hd hac had hcd hna hnc hnd),
      det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom ha hb hd hab had hbd hna hnb hnd,
      neg_ne_zero.mpr (det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom ha hb hc hab hac hbc hna hnb hnc),
      cramer4 a b c d⟩
  obtain ⟨l1, l2, l3, l4, hl1, hl2, hl3, hl4, hlin⟩ := hex
  have hiaa : ⟪a, a⟫ = r2 := by rw [real_inner_self_eq_norm_sq, hnorm a ha]
  have hiba : r2 - (1 : ℝ) / 2 ≤ ⟪b, a⟫ := inner_ge_of_dist_le (hnorm b hb) (hnorm a ha) (hdiam b hb a ha)
  have hica : r2 - (1 : ℝ) / 2 ≤ ⟪c, a⟫ := inner_ge_of_dist_le (hnorm c hc) (hnorm a ha) (hdiam c hc a ha)
  have hida : r2 - (1 : ℝ) / 2 ≤ ⟪d, a⟫ := inner_ge_of_dist_le (hnorm d hd) (hnorm a ha) (hdiam d hd a ha)
  have hdot : l1 * ⟪a, a⟫ + l2 * ⟪b, a⟫ + l3 * ⟪c, a⟫ + l4 * ⟪d, a⟫ = 0 := by
    have h0 := congrArg (fun v => ⟪v, a⟫) hlin
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0
    exact h0
  have hkill3 : ∀ {x y u z : E3} (rx ry ru rz : ℝ),
      x ∈ S → y ∈ S → u ∈ S → z ∈ S → x ≠ y → z ≠ x → (∃ w ∈ S, dist z w = 1) →
      0 < rx → 0 < ry → 0 < ru → 0 < rz →
      rx • x + ry • y + ru • u = rz • z → False := by
    intro x y u z rx ry ru rz hx hy hu hz hxy hzx hnbz hrx hry hru hrz heq
    have hcomb : z = (rx / rz) • x + (ry / rz) • y + (ru / rz) • u := by
      have h1 := congrArg (rz⁻¹ • ·) heq.symm
      rw [inv_smul_smul₀ hrz.ne', smul_add, smul_add, smul_smul, smul_smul, smul_smul] at h1
      simpa [div_eq_inv_mul] using h1
    exact not_pos_comb_three S hr2 hnorm hdiam hndom hx hy hu hz hxy hzx hnbz
      (div_pos hrx hrz) (div_pos hry hrz) (div_pos hru hrz) hcomb
  rcases lt_or_gt_of_ne hl1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne hl2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne hl3 with h3 | h3 <;>
  rcases lt_or_gt_of_ne hl4 with h4 | h4
  · exfalso; nlinarith
  · exfalso
    exact hkill3 (-l1) (-l2) (-l3) l4 ha hb hc hd hab had.symm hnd (by linarith) (by linarith) (by linarith) h4 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · exfalso
    exact hkill3 (-l1) (-l2) (-l4) l3 ha hb hd hc hab hac.symm hnc (by linarith) (by linarith) (by linarith) h3 (by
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
    exact hkill3 (-l1) (-l3) (-l4) l2 ha hc hd hb hac hab.symm hnb (by linarith) (by linarith) (by linarith) h2 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · exact angle_crossing_case S hr2 hnorm hdiam hndom ha hb hc hd hab hac had hbc hbd hdab hdcd
      (-l1) l2 (-l3) l4 (by linarith) h2 (by linarith) h4 (by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · obtain ⟨μ1, μ2, ν1, ν2, hμ1, hμ2, hν1, hν2, hres⟩ :=
      angle_crossing_case S hr2 hnorm hdiam hndom ha hb hd hc hab had hac hbd hbc hdab
        (by rw [dist_comm]; exact hdcd)
        (-l1) l2 (-l4) l3 (by linarith) h2 (by linarith) h3 (by
        rw [neg_smul, neg_smul]
        exact eq_of_sub_eq_zero (by
          have hneg := congrArg Neg.neg hlin
          simp only [neg_add_rev, neg_zero] at hneg
          rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
    exact ⟨μ1, μ2, ν2, ν1, hμ1, hμ2, hν2, hν1, by rw [hres, add_comm]⟩
  · exfalso
    exact hkill3 l2 l3 l4 (-l1) hb hc hd ha hbc hab hna h2 h3 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 (-l2) (-l3) (-l4) l1 hb hc hd ha hbc hab hna (by linarith) (by linarith) (by linarith) h1 (by
      rw [neg_smul, neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by
        have hneg := congrArg Neg.neg hlin
        simp only [neg_add_rev, neg_zero] at hneg
        rw [sub_eq_add_neg]; abel_nf at hneg ⊢; exact hneg))
  · obtain ⟨μ1, μ2, ν1, ν2, hμ1, hμ2, hν1, hν2, hres⟩ :=
      angle_crossing_case S hr2 hnorm hdiam hndom ha hb hd hc hab had hac hbd hbc hdab
        (by rw [dist_comm]; exact hdcd)
        l1 (-l2) l4 (-l3) h1 (by linarith) h4 (by linarith) (by
        rw [neg_smul, neg_smul]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin))
    exact ⟨μ1, μ2, ν2, ν1, hμ1, hμ2, hν2, hν1, by rw [hres, add_comm]⟩
  · exact angle_crossing_case S hr2 hnorm hdiam hndom ha hb hc hd hab hac had hbc hbd hdab hdcd
      l1 (-l2) l3 (-l4) h1 (by linarith) h3 (by linarith) (by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 l1 l3 l4 (-l2) ha hc hd hb hac hab.symm hnb h1 h3 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exact ⟨l1, l2, -l3, -l4, h1, h2, by linarith, by linarith, by
      rw [neg_smul, neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hlin ⊢; exact hlin)⟩
  · exfalso
    exact hkill3 l1 l2 l4 (-l3) ha hb hd hc hab hac.symm hnc h1 h2 h4 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso
    exact hkill3 l1 l2 l3 (-l4) ha hb hc hd hab had.symm hnd h1 h2 h3 (by linarith) (by
      rw [neg_smul]
      exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; abel_nf at hlin ⊢; exact hlin))
  · exfalso; nlinarith

private lemma same_side_of_deg_ge_two {r2 : ℝ} (S : Finset E3)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1))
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
    det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom hv hu hw1 hne_vu hne_vw1 hw1u.symm hnv hnu hnw1
  have hdw2_ne : det3 v u w2 ≠ 0 :=
    det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom hv hu hw2 hne_vu hne_vw2 hw2u.symm hnv hnu hnw2
  have hdz_ne : det3 v u z ≠ 0 :=
    det3_ne_zero_of_has_nb S hr2 hnorm hdiam hndom hv hu hz hne_vu hzv.symm hne_uz hnv hnu hnz
  have hsame : ∀ {w : E3}, w ∈ S → dist v w = 1 → w ≠ u →
      ¬ (det3 v u z * det3 v u w < 0) := by
    intro w hw hvw hwu hneg
    have hzw : z ≠ w := by
      intro h; rw [h] at hneg
      nlinarith [sq_nonneg (det3 v u w)]
    have hne_vw : v ≠ w := by
      intro h; rw [h, dist_self] at hvw; norm_num at hvw
    obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hcross⟩ :=
      edges_cross S hr2 hnorm hdiam hndom hu hz hv hw hne_uz hne_vu.symm hwu.symm hzv hzw hne_vw huz hvw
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

private lemma exists_deg_le_two {r2 : ℝ} (S : Finset E3) (hS : S.Nonempty)
    (hr2 : (1 : ℝ) / 2 ≤ r2)
    (hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hndom : ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1)) :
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
    same_side_of_deg_ge_two S hr2 hnorm hdiam hndom hu1 hv hz1 hu2 hu3
      (by rw [dist_comm]; exact hd1) hdz1 hz1v hd2 hd3 hu12.symm hu13.symm
  have hp2 : 0 < det3 v u2 u1 * det3 v u2 u3 :=
    same_side_of_deg_ge_two S hr2 hnorm hdiam hndom hu2 hv hz2 hu1 hu3
      (by rw [dist_comm]; exact hd2) hdz2 hz2v hd1 hd3 hu12 hu23.symm
  have hp3 : 0 < det3 v u3 u1 * det3 v u3 u2 :=
    same_side_of_deg_ge_two S hr2 hnorm hdiam hndom hu3 hv hz3 hu1 hu2
      (by rw [dist_comm]; exact hd3) hdz3 hz3v hd1 hd2 hu13 hu23
  rw [det3_swap_23 v u1 u2] at hp2
  rw [det3_swap_23 v u1 u3, det3_swap_23 v u2 u3] at hp3
  have hprod : 0 < (det3 v u1 u2 * det3 v u1 u3) *
      ((-det3 v u1 u2) * det3 v u2 u3) *
      ((-det3 v u1 u3) * (-det3 v u2 u3)) :=
    mul_pos (mul_pos hp1 hp2) hp3
  nlinarith [sq_nonneg (det3 v u1 u2 * det3 v u2 u3 * det3 v u1 u3)]

theorem main_proof : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro r2 S hr2 hnorm hdiam
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · by_cases hdom :
        ∃ z ∈ S, ∃ x ∈ S, z ≠ x ∧ dist z x ≠ 1 ∧ ∀ w ∈ S, dist z w = 1 → dist x w = 1
      · rcases hdom with ⟨z, hz, x, hx, hzx, hdzx, hdom_w⟩
        have hcard_lt : (S.erase z).card < n := by
          rw [← hN]
          exact Finset.card_erase_lt_of_mem hz
        have hnorm' : ∀ y ∈ S.erase z, ‖y‖ ^ 2 = r2 :=
          fun y hy => hnorm y (Finset.mem_of_mem_erase hy)
        have hdiam' : ∀ y ∈ S.erase z, ∀ w ∈ S.erase z, dist y w ≤ 1 :=
          fun y hy w hw => hdiam y (Finset.mem_of_mem_erase hy) w (Finset.mem_of_mem_erase hw)
        obtain ⟨c', hc'⟩ := ih (S.erase z).card hcard_lt (S.erase z) hnorm' hdiam' rfl
        have hx' : x ∈ S.erase z := Finset.mem_erase.mpr ⟨hzx.symm, hx⟩
        refine ⟨fun u => if u = z then c' x else c' u, ?_⟩
        intro u hu v hv hd
        by_cases huz : u = z
        · subst huz
          by_cases hvz : v = u
          · subst hvz; simp at hd
          · simp only [ite_true, if_neg hvz]
            exact hc' x hx' v (Finset.mem_erase.mpr ⟨hvz, hv⟩) (hdom_w v hv hd)
        · by_cases hvz : v = z
          · subst hvz
            simp only [if_neg huz, ite_true]
            exact (hc' x hx' u (Finset.mem_erase.mpr ⟨huz, hu⟩)
              (hdom_w u hu (by rw [dist_comm]; exact hd))).symm
          · simp only [if_neg huz, if_neg hvz]
            exact hc' u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) hd
      · push Not at hdom
        have hndom :
            ∀ z ∈ S, ∀ x ∈ S, z ≠ x → dist z x ≠ 1 → ¬ (∀ w ∈ S, dist z w = 1 → dist x w = 1) := by
          intro z hz x hx hzx hdzx hall
          obtain ⟨w, hw, hzw, hxw⟩ := hdom z hz x hx hzx hdzx
          exact hxw (hall w hw hzw)
        obtain ⟨x, hx, hdeg⟩ := exists_deg_le_two S hne hr2 hnorm hdiam hndom
        have hcard_lt : (S.erase x).card < n := by
          rw [← hN]
          exact Finset.card_erase_lt_of_mem hx
        have hnorm' : ∀ y ∈ S.erase x, ‖y‖ ^ 2 = r2 :=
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

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1.main_proof
