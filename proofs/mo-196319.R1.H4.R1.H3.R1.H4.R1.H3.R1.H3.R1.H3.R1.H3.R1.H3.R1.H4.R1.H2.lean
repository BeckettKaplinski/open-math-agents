import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical
open OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1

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


private def HasNoShortTriangle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
    a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1

private def HasSmallOrthogonalBlock {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ A B : Finset (Space d), A ⊆ X ∧ B ⊆ X ∧ 1 ≤ A.card ∧ 2 * d - 5 ≤ A.card ∧
    3 ≤ B.card ∧ HasNoShortTriangle A ∧ HasNoShortTriangle B ∧
    (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) ∧
    (∀ x ∈ X \ B, 3 ≤ (B.filter (fun y => dist x y = 1)).card)

private def LiftSpan {d : ℕ} (r2 : ℝ) (X : Finset (Space d)) :
    Submodule ℝ (Space (d + 1)) :=
  Submodule.span ℝ (liftVec r2 '' (X : Set (Space d)))

set_option maxHeartbeats 1000000 in
private theorem triangle_free_coord {d r : ℕ} {X : Finset (Space d)}
    (v : Space d → Space r) (hno3 : HasNoShortTriangle X)
    (hv_norm : ∀ x ∈ X, ‖v x‖ ^ 2 = 1)
    (hv_orth : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ⟪v x, v y⟫ = 0) :
    X.card ≤ 2 * r := by
  classical
  by_cases hne : X.Nonempty
  · let S : Fin r → Fin r → ℝ := fun a b => ∑ x ∈ X, v x a * v x b
    have hFrob_eq :
        (∑ a : Fin r, ∑ b : Fin r, (S a b) ^ 2) =
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      have hL :
          (∑ a : Fin r, ∑ b : Fin r, (S a b) ^ 2) =
          ∑ a : Fin r, ∑ b : Fin r,
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        ring
      rw [hL]
      calc
        (∑ a : Fin r, ∑ b : Fin r,
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b))
          = ∑ a : Fin r, ∑ x ∈ X, ∑ y ∈ X,
              ∑ b : Fin r, (v x a * v y a) * (v x b * v y b) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X,
              ∑ a : Fin r, ∑ b : Fin r, (v x a * v y a) * (v x b * v y b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            have hfac :
                (∑ a : Fin r, ∑ b : Fin r, (v x a * v y a) * (v x b * v y b)) =
                (∑ a : Fin r, v x a * v y a) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
            rw [hfac, PiLp.inner_apply]
            congr 1
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hTr : (∑ a : Fin r, S a a) = (X.card : ℝ) := by
      simp only [S]
      rw [Finset.sum_comm]
      calc
        (∑ x ∈ X, ∑ a : Fin r, v x a * v x a) = ∑ x ∈ X, ‖v x‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp [Real.norm_eq_abs, sq]
        _ = ∑ _x ∈ X, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => hv_norm x hx)
        _ = (X.card : ℝ) := by simp
    have hdiag_le : (∑ a : Fin r, (S a a) ^ 2) ≤
        ∑ a : Fin r, ∑ b : Fin r, (S a b) ^ 2 := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      exact Finset.single_le_sum (f := fun b => (S a b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    have hcs : ((X.card : ℝ) ^ 2) ≤ (r : ℝ) * ∑ a : Fin r, (S a a) ^ 2 := by
      rw [← hTr]
      simpa only [card_univ, Fintype.card_fin] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun a => S a a))
    have hlower : ((X.card : ℝ) ^ 2) ≤ (r : ℝ) * ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      rw [← hFrob_eq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _))
    have hrow : ∀ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 := by
      intro x hx
      let Ax : Finset (Space d) := (X.erase x).filter (fun y => dist x y ≠ 1)
      have hAx_orth : ∀ y ∈ Ax, ∀ z ∈ Ax, y ≠ z → ⟪v y, v z⟫ = 0 := by
        intro y hy z hz hyz
        have hy1 := Finset.mem_filter.mp hy
        have hz1 := Finset.mem_filter.mp hz
        have hyX := Finset.mem_erase.mp hy1.1
        have hzX := Finset.mem_erase.mp hz1.1
        have hor := hno3 x hx y hyX.2 z hzX.2 hyX.1.symm hzX.1.symm hyz
        rcases hor with h1 | h2 | h3
        · exact False.elim (hy1.2 h1)
        · exact False.elim (hz1.2 h2)
        · exact hv_orth y hyX.2 z hzX.2 h3
      let w : Space r := ∑ y ∈ Ax, ⟪v x, v y⟫ • v y
      have hxw : ⟪v x, w⟫ = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        simp only [w, inner_sum, real_inner_smul_right, sq]
      have hww : ‖w‖ ^ 2 = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hyX : y ∈ X := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
        rw [Finset.sum_eq_single y]
        · rw [real_inner_self_eq_norm_sq, hv_norm y hyX]; ring
        · intro z hz hzy
          rw [hAx_orth z hz y hy hzy, mul_zero, mul_zero]
        · intro hyNot; exact False.elim (hyNot hy)
      have hbessel : ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ‖v x - w‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, hv_norm x hx, hxw, hww] at hnn
        linarith
      have hsum_split : ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 = 1 + ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← Finset.add_sum_erase X (fun y => ⟪v x, v y⟫ ^ 2) hx]
        have hxx : ⟪v x, v x⟫ ^ 2 = 1 := by
          rw [real_inner_self_eq_norm_sq, hv_norm x hx]; norm_num
        rw [hxx]
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun y hy hyNot => ?_)
        have hyX : y ∈ X := Finset.mem_of_mem_erase hy
        have hdist : dist x y = 1 := by
          by_contra hne1
          exact hyNot (Finset.mem_filter.mpr ⟨hy, hne1⟩)
        rw [hv_orth x hx y hyX hdist]
        norm_num
      linarith
    have hupper : ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 * (X.card : ℝ) := by
      calc
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ ∑ _x ∈ X, (2 : ℝ) :=
          Finset.sum_le_sum (fun x hx => hrow x hx)
        _ = 2 * (X.card : ℝ) := by simp [mul_comm]
    have hcomb : ((X.card : ℝ) ^ 2) ≤ (r : ℝ) * (2 * (X.card : ℝ)) :=
      hlower.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _))
    have hpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hle_real : (X.card : ℝ) ≤ (2 * r : ℕ) := by
      push_cast at hcomb ⊢
      nlinarith
    exact Nat.cast_le.mp hle_real
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

set_option maxHeartbeats 2000000 in
private theorem triangle_free_rank {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hno3 : HasNoShortTriangle X) :
    X.card ≤ 2 * Module.finrank ℝ (LiftSpan r2 X) := by
  classical
  let U := LiftSpan r2 X
  let r := Module.finrank ℝ U
  let b : OrthonormalBasis (Fin r) ℝ U := stdOrthonormalBasis ℝ U
  let v (x : Space d) : Space r :=
    if hx : x ∈ X then b.repr ⟨liftVec r2 x, Submodule.subset_span ⟨x, hx, rfl⟩⟩ else 0
  have hv_inner (x y : Space d) (hx : x ∈ X) (hy : y ∈ X) :
      ⟪v x, v y⟫ = 1 - dist x y ^ 2 := by
    rw [show v x = b.repr ⟨liftVec r2 x, Submodule.subset_span ⟨x, hx, rfl⟩⟩ from dif_pos hx,
      show v y = b.repr ⟨liftVec r2 y, Submodule.subset_span ⟨y, hy, rfl⟩⟩ from dif_pos hy,
      b.repr.inner_map_map]
    exact liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy)
  have hv_norm (x : Space d) (hx : x ∈ X) : ‖v x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hv_inner x x hx hx, _root_.dist_self]
    norm_num
  have hv_orth (x : Space d) (hx : x ∈ X) (y : Space d) (hy : y ∈ X)
      (hd : dist x y = 1) : ⟪v x, v y⟫ = 0 := by
    rw [hv_inner x y hx hy, hd]
    norm_num
  exact triangle_free_coord v hno3 hv_norm hv_orth

private theorem lift_triple_independent {d : ℕ} {r2 : ℝ} {a b c : Space d}
    (hr2 : r2 < (1 : ℝ) / 2) (ha : ‖a‖ ^ 2 = r2) (hb : ‖b‖ ^ 2 = r2)
    (hc : ‖c‖ ^ 2 = r2) (hab : dist a b = 1) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ (![liftVec r2 a, liftVec r2 b, liftVec r2 c] : Fin 3 → _) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let u := liftVec r2 a
  let v := liftVec r2 b
  let w := liftVec r2 c
  have hs : f 0 • u + f 1 • v + f 2 • w = 0 := by
    simpa [Fin.sum_univ_three, u, v, w] using hf
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 ha]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 hb]
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 hc]
  have huv : ⟪u, v⟫ = 0 := by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 ha hb, hab]
    norm_num
  have hvu : ⟪v, u⟫ = 0 := by rwa [real_inner_comm]
  have h1 := congrArg (fun x => ⟪x, u⟫) hs
  have h2 := congrArg (fun x => ⟪x, v⟫) hs
  have h3 := congrArg (fun x => ⟪x, w⟫) hs
  have hh := congrArg (fun x => ⟪x, eLast d⟫) hs
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, huu, hvv, hww, huv, hvu,
    mul_zero, mul_one, zero_add, add_zero] at h1 h2 h3
  rw [real_inner_comm w u, real_inner_comm w v] at h3
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, u, v, w,
    liftVec_inner_eLast] at hh
  have ht : Real.sqrt (1 - 2 * r2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsum : f 0 + f 1 + f 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right ht
    linear_combination hh
  have hlast : f 2 = 0 := by
    by_contra hne
    have hp : f 0 = -(f 2 * ⟪w, u⟫) := by linarith
    have hq : f 1 = -(f 2 * ⟪w, v⟫) := by linarith
    rw [hp, hq] at hsum h3
    have hlin : 1 - ⟪w, u⟫ - ⟪w, v⟫ = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hne
      linear_combination hsum
    have hsq : 1 - ⟪w, u⟫ ^ 2 - ⟪w, v⟫ ^ 2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hne
      linear_combination h3
    have hpq : ⟪w, u⟫ * ⟪w, v⟫ = 0 := by
      have hsum1 : ⟪w, u⟫ + ⟪w, v⟫ = 1 := by linarith
      nlinarith [congrArg (fun t : ℝ => t ^ 2) hsum1]
    rcases mul_eq_zero.mp hpq with hp0 | hq0
    · have hq1 : ⟪w, v⟫ = 1 := by linarith
      rw [liftVec_inner_eq_one_sub_dist_sq hr2 hc hb] at hq1
      apply hbc.symm
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : dist c b ^ 2 = 0))
    · have hp1 : ⟪w, u⟫ = 1 := by linarith
      rw [liftVec_inner_eq_one_sub_dist_sq hr2 hc ha] at hp1
      apply hac.symm
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : dist c a ^ 2 = 0))
  intro i
  fin_cases i
  · simpa [hlast] using h1
  · simpa [hlast] using h2
  · exact hlast

private theorem join_of_small_orthogonal_block {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hblock : HasSmallOrthogonalBlock X) :
    ∃ A B : Finset (Space d), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
  classical
  obtain ⟨A, B, hAX, hBX, hAcard, hAcard', hBcard, hAtf, hBtf, hAB, hlocal⟩ := hblock
  let U := LiftSpan r2 A
  let V := LiftSpan r2 B
  have horth (u v : Space (d + 1)) (hu : u ∈ U) (hv : v ∈ V) : ⟪u, v⟫ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hAX ha)) (hnorm b (hBX hb)), hAB a ha b hb]
        norm_num
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_right, hx, hy, add_zero]
      · intro t x _ hx
        rw [real_inner_smul_right, hx, mul_zero]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro t x _ hx
      rw [real_inner_smul_left, hx, mul_zero]
  have hdisj : Disjoint U V := by
    rw [Submodule.disjoint_def]
    exact fun z hzU hzV => inner_self_eq_zero.mp (horth z z hzU hzV)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hdim
  have hdim_le := Submodule.finrank_le (U ⊔ V)
  rw [hdim, finrank_euclideanSpace_fin] at hdim_le
  have hArank : A.card ≤ 2 * Module.finrank ℝ U :=
    triangle_free_rank hr2 (fun a ha => hnorm a (hAX ha)) hAtf
  have hVrank : Module.finrank ℝ V ≤ 3 := by omega
  have hf (x a b c : Space d) (hx : x ∈ X \ B) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (hab : dist a b = 1) (hac : a ≠ c) (hbc : b ≠ c)
      (hxa : dist x a = 1) (hxb : dist x b = 1) (hxc : dist x c = 1) :
      ∀ y ∈ B, dist x y = 1 := by
    let f : Fin 3 → Space (d + 1) := ![liftVec r2 a, liftVec r2 b, liftVec r2 c]
    have hli : LinearIndependent ℝ f :=
      lift_triple_independent hr2 (hnorm a (hBX ha)) (hnorm b (hBX hb)) (hnorm c (hBX hc)) hab hac hbc
    have hspan : Submodule.span ℝ (Set.range f) = V := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨a, ha, rfl⟩
        · exact Submodule.subset_span ⟨b, hb, rfl⟩
        · exact Submodule.subset_span ⟨c, hc, rfl⟩
      · rw [finrank_span_eq_card hli, Fintype.card_fin]
        exact hVrank
    have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
    have hzero (z : Space (d + 1)) (hz : z ∈ Submodule.span ℝ (Set.range f)) :
        ⟪liftVec r2 x, z⟫ = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · change ⟪liftVec r2 x, liftVec r2 a⟫ = 0
          rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hxX) (hnorm a (hBX ha)), hxa]
          norm_num
        · change ⟪liftVec r2 x, liftVec r2 b⟫ = 0
          rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hxX) (hnorm b (hBX hb)), hxb]
          norm_num
        · change ⟪liftVec r2 x, liftVec r2 c⟫ = 0
          rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hxX) (hnorm c (hBX hc)), hxc]
          norm_num
      · simp
      · intro z t _ _ hz ht
        rw [inner_add_right, hz, ht, add_zero]
      · intro t z _ hz
        rw [real_inner_smul_right, hz, mul_zero]
    intro y hy
    have h0 := hzero (liftVec r2 y) (hspan ▸ Submodule.subset_span ⟨y, hy, rfl⟩)
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hxX) (hnorm y (hBX hy))] at h0
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hAx : A ⊆ X \ B := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hAX ha, ?_⟩
    intro hb
    have h := hAB a ha a hb
    simp at h
  refine ⟨X \ B, B, (Finset.one_le_card.mp hAcard).mono hAx,
    Finset.one_le_card.mp (by omega), (Finset.disjoint_sdiff.symm), Finset.sdiff_union_of_subset hBX, ?_⟩
  intro x hx y hy
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hlocal x hx)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  obtain ⟨ha, hxa⟩ := Finset.mem_filter.mp (hTsub (by simp : a ∈ ({a, b, c} : Finset _)))
  obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp (hTsub (by simp : b ∈ ({a, b, c} : Finset _)))
  obtain ⟨hc, hxc⟩ := Finset.mem_filter.mp (hTsub (by simp : c ∈ ({a, b, c} : Finset _)))
  rcases hBtf a ha b hb c hc hab hac hbc with hd | hd | hd
  · exact hf x a b c hx ha hb hc hd hac hbc hxa hxb hxc y hy
  · exact hf x a c b hx ha hc hb hd hab hbc.symm hxa hxc hxb y hy
  · exact hf x b c a hx hb hc ha hd hab.symm hac.symm hxb hxc hxa y hy


theorem result : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  constructor
  · intro d r2 X hr hn hb
    exact join_of_small_orthogonal_block hr hn hb
  · intro d r2 X B hr2 hnorm hB
    have hcoeff (f : X → ℝ) (hlin : ∑ x : X, f x • liftVec r2 x.1 = 0)
        (hzero : ∀ x ∈ B, f x = 0) : ∀ x, f x = 0 := by
      classical
      induction hB with
      | full => exact fun x => hzero x (mem_univ x)
      | step B W v w hBW hv hw hclosed hshort hunique hnext ih =>
        let u : X → Space (d + 1) := fun x => liftVec r2 x.1
        have hdot (a b : X) : ⟪u a, u b⟫ = 1 - dist a.1 b.1 ^ 2 :=
          liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a.1 a.2) (hnorm b.1 b.2)
        let p := ∑ x ∈ W, f x • u x
        have horth (a : X) (ha : a ∉ W) : ⟪p, f a • u a⟫ = 0 := by
          by_cases haB : a ∈ B
          · rw [hzero a haB, zero_smul, inner_zero_right]
          · simp only [p, sum_inner, real_inner_smul_left, real_inner_smul_right]
            refine Finset.sum_eq_zero (fun z hz => ?_)
            rw [hdot, hclosed z hz a haB ha]
            ring
        have hpp : ⟪p, p⟫ = 0 := by
          calc
            ⟪p, p⟫ = ∑ a ∈ W, ⟪p, f a • u a⟫ := by rw [show ⟪p, p⟫ = ⟪p, ∑ a ∈ W, f a • u a⟫ from rfl, inner_sum]
            _ = ∑ a : X, ⟪p, f a • u a⟫ :=
              Finset.sum_subset (subset_univ W) (fun a _ ha => horth a ha)
            _ = 0 := by
              rw [← inner_sum, show (∑ a : X, f a • u a) = 0 from hlin, inner_zero_right]
        have hp := inner_self_eq_zero.mp hpp
        have hprod : f w * ⟪u v, u w⟫ = 0 := by
          have h := congrArg (fun z : Space (d + 1) => ⟪u v, z⟫) hp
          change ⟪u v, ∑ x ∈ W, f x • u x⟫ = ⟪u v, (0 : Space (d + 1))⟫ at h
          simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
          rw [Finset.sum_eq_single w] at h
          · exact h
          · intro z hz hzw
            rw [hdot, hunique z hz hzw]
            ring
          · exact fun hn => (hn hw).elim
        have hne : ⟪u v, u w⟫ ≠ 0 := by
          rw [hdot]
          have hnonneg := dist_nonneg (x := v.1) (y := w.1)
          nlinarith
        apply ih
        intro x hx
        rcases mem_insert.mp hx with rfl | hxB
        · exact (mul_eq_zero.mp hprod).resolve_right hne
        · exact hzero x hxB
    classical
    let v : X → Space (d + 1) × (B → ℝ) := fun x =>
      (liftVec r2 x.1, fun j => if j.1 = x then 1 else 0)
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hlin : ∑ x : X, f x • liftVec r2 x.1 = 0 := by
        have h := congrArg Prod.fst hf
        simpa [v, Prod.fst_sum] using h
      have hzero (x : X) (hx : x ∈ B) : f x = 0 := by
        let j : B := ⟨x, hx⟩
        have h := congrArg (fun t : Space (d + 1) × (B → ℝ) => t.2 j) hf
        simp only [v, Prod.snd_sum, Finset.sum_apply,
          Prod.snd_zero, Pi.zero_apply] at h
        rw [Finset.sum_eq_single x] at h
        · simpa [j] using h
        · intro y _ hy
          simp [j, hy.symm]
        · intro hn
          exact (hn (mem_univ x)).elim
      exact hcoeff f hlin hzero
    have h := hv.fintype_card_le_finrank
    simpa [Module.finrank_prod, Module.finrank_pi, finrank_euclideanSpace_fin] using h


end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2.result
