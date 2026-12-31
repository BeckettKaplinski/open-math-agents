import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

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


private theorem color_of_large_clique {d : ℕ} {r2 : ℝ} {X K : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2) (hKX : K ⊆ X) (hKcard : K.card = d)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y := by
  classical
  let v : Option K → Space (d + 1) := fun i =>
    i.elim 0 (fun k => liftVec r2 k.1)
  let s : Set (Option K) := {i | i.isSome}
  have hcard : Module.finrank ℝ (Space (d + 1)) = Fintype.card (Option K) := by
    simp [hKcard]
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    cases i with
    | none => simp [s] at hi
    | some k =>
      cases j with
      | none => simp [s] at hj
      | some l =>
        by_cases heq : k = l
        · subst l
          simp [v, Set.domRestrict,
            liftVec_norm_sq hr2 (hnorm k.1 (hKX k.2))]
        · have hkl : k.1 ≠ l.1 := fun h => heq (Subtype.ext h)
          have hsub : (⟨some k, hi⟩ : s) ≠ ⟨some l, hj⟩ := by
            intro hh
            exact heq (Option.some.inj (congrArg Subtype.val hh))
          rw [if_neg hsub]
          change ⟪liftVec r2 k.1, liftVec r2 l.1⟫ = 0
          rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k.1 (hKX k.2))
            (hnorm l.1 (hKX l.2)), hclique k.1 k.2 l.1 l.2 hkl]
          norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  have hb_some (k : K) : b (some k) = liftVec r2 k.1 := hb (some k) (by simp [s])
  let a (x : Space d) (i : Option K) : ℝ := b.repr (liftVec r2 x) i
  let t (i : Option K) : ℝ := b.repr (eLast d) i
  have hsome (x : Space d) (hx : x ∈ X) (k : K) : 0 ≤ a x (some k) := by
    dsimp [a]
    rw [b.repr_apply_apply, hb_some,
      liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k.1 (hKX k.2)) (hnorm x hx)]
    nlinarith [hdiam k.1 (hKX k.2) x hx, dist_nonneg (x := k.1) (y := x)]
  have hdot (x y : Space d) :
      ⟪liftVec r2 x, liftVec r2 y⟫ =
        a x none * a y none + ∑ k : K, a x (some k) * a y (some k) := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply, Fintype.sum_option]
    simp [a, mul_comm]
  have hheight (x : Space d) : 0 < a x none * t none +
      ∑ k : K, a x (some k) * t (some k) := by
    have heq : ⟪liftVec r2 x, eLast d⟫ =
        a x none * t none + ∑ k : K, a x (some k) * t (some k) := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply, Fintype.sum_option]
      simp [a, t, mul_comm]
    rw [← heq, liftVec_inner_eLast]
    exact Real.sqrt_pos.2 (by linarith)
  let sign : ℝ := if 0 ≤ t none then 1 else -1
  have hsign_sq : sign * sign = 1 := by dsimp [sign]; split <;> norm_num
  have hsign_t : 0 ≤ sign * t none := by dsimp [sign]; split <;> linarith
  let good (x : Space d) := 0 < sign * a x none
  have hchoose (x : Space d) (hx : x ∈ X) (hbad : ¬ good x) :
      ∃ k : K, 0 < a x (some k) := by
    by_contra! h
    have hzero (k : K) : a x (some k) * t (some k) = 0 := by
      rw [le_antisymm (h k) (hsome x hx k), zero_mul]
    have hp := hheight x
    simp only [hzero, sum_const_zero, add_zero] at hp
    have hn : sign * a x none ≤ 0 := le_of_not_gt hbad
    have hm := mul_nonpos_of_nonpos_of_nonneg hn hsign_t
    exact (show (0 : ℝ) < 0 from calc
      (0 : ℝ) < a x none * t none := hp
      _ = (sign * a x none) * (sign * t none) := by linear_combination -(a x none * t none) * hsign_sq
      _ ≤ 0 := hm).false
  let col (x : Space d) : Option K :=
    if h : x ∈ X ∧ ¬ good x then some (Classical.choose (hchoose x h.1 h.2)) else none
  have hcount : Fintype.card (Option K) = d + 1 := by simp [hKcard]
  let e : Option K ≃ Fin (d + 1) := (Fintype.equivFin _).trans (finCongr hcount)
  refine ⟨fun x => e (col x), ?_⟩
  intro x hx y hy hd heq
  have hc := e.injective heq
  have hz := hdot x y
  rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy), hd] at hz
  rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num] at hz
  have hnonneg (k : K) (_ : k ∈ (univ : Finset K)) :
      0 ≤ a x (some k) * a y (some k) := mul_nonneg (hsome x hx k) (hsome y hy k)
  have hprod : a x none * a y none = (sign * a x none) * (sign * a y none) := by
    linear_combination -(a x none * a y none) * hsign_sq
  by_cases hgx : good x
  · have hgy : good y := by
      by_contra hn
      simp [col, hx, hy, hgx, hn] at hc
    have hp : 0 < a x none * a y none := by
      rw [hprod]
      exact mul_pos hgx hgy
    linarith [Finset.sum_nonneg hnonneg]
  · have hgy : ¬ good y := by
      intro hg
      simp [col, hx, hy, hgx, hg] at hc
    let k := Classical.choose (hchoose x hx hgx)
    have hk : 0 < a x (some k) := Classical.choose_spec (hchoose x hx hgx)
    have hl : 0 < a y (some k) := by
      have he : k = Classical.choose (hchoose y hy hgy) := by
        simpa [col, hx, hy, hgx, hgy, k] using hc
      rw [he]
      exact Classical.choose_spec (hchoose y hy hgy)
    have hp : 0 ≤ a x none * a y none := by
      rw [hprod]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hgx) (le_of_not_gt hgy)
    have hterm := single_le_sum hnonneg (mem_univ k)
    linarith [mul_pos hk hl]



theorem result : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro d r2 X K hr hK hcard hn hd hcl
  exact color_of_large_clique hr hK hcard hn hd hcl

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.result
