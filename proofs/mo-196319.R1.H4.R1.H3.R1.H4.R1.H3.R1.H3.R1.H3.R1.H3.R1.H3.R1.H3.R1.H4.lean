import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Complete proof of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.

Architecture:
1. Geometric theorem (no_disjoint_K4_K3_sphere4): on S^3(r) with r^2 < 1/2 and unit
   diameter, any unit K_4 and unit K_3 must intersect (pure 5D lifted-space ONB proof).
2. Pure graph-theoretic theorem (exists_K4_of_not4col_deg4): every 9-vertex graph with
   min degree >= 4 and chromatic number >= 5 contains a K_4 (via R(3,3)=6, R(4,3)=9,
   and an elementary 6-vertex K_4-free non-3-colorable universal-vertex lemma).
3. Fixing a K_4 = {0,1,2,3}, the remaining 5 vertices R = {4,5,6,7,8} form a triangle-free
   5-vertex graph with min degree >= 1, classified into 7 isomorphism types (TF7).
4. Canonicalizing the K_4 non-neighbor masks (L 0, L 1) under S_4 (and sorting L 3 <= L 4
   for K_{2,3}), small independent kernel-checked Bool chunks verify that every tuple is
   eliminated by K_5, 4-coloring, K_4-degree < 4, non-5-criticality, universal K_4 join,
   disjoint K_4 + K_3, M(K_4), or Q9_187.
-/

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

-- =========================================================================
-- PART 1: Geometric Obstruction (No disjoint K_4 and K_3 on S^3(r), r^2 < 1/2)
-- =========================================================================

private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

private noncomputable def liftVec4 (r2 : ℝ) (x : Space 4) : Space 5 :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm
    (fun i => if h : i.1 < 4 then Real.sqrt 2 * x ⟨i.1, h⟩ else Real.sqrt (1 - 2 * r2))

private noncomputable def eLast4 : Space 5 :=
  EuclideanSpace.single (Fin.last 4) (1 : ℝ)

private lemma liftVec4_inner {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) (x y : Space 4) :
    ⟪liftVec4 r2 x, liftVec4 r2 y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsplit :
      (∑ i : Fin 5, liftVec4 r2 y i * liftVec4 r2 x i) =
      (∑ i : Fin 4, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) +
      Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  have hR : (∑ i : Fin 4, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
      2 * ∑ i : Fin 4, y i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
      _ = 2 * (y i * x i) := by rw [h2]
  have htt : Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) = 1 - 2 * r2 := by
    rw [← sq]; exact ht_sq
  simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]

private lemma liftVec4_inner_eq_one_sub_dist_sq {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y : Space 4} (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) :
    ⟪liftVec4 r2 x, liftVec4 r2 y⟫ = 1 - dist x y ^ 2 := by
  rw [liftVec4_inner hr2, dist_eq_norm, norm_sub_sq_real, hx, hy]; ring

private lemma liftVec4_inner_eLast4 (r2 : ℝ) (x : Space 4) :
    ⟪liftVec4 r2 x, eLast4⟫ = Real.sqrt (1 - 2 * r2) := by
  rw [real_inner_comm, eLast4, EuclideanSpace.inner_single_left]
  simp only [liftVec4, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
    not_false_eq_true, one_mul, RCLike.conj_to_real]

lemma no_disjoint_K4_K3_sphere4 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {a : Fin 4 → Space 4} {b : Fin 3 → Space 4}
    (ha_norm : ∀ i, ‖a i‖ ^ 2 = r2) (hb_norm : ∀ j, ‖b j‖ ^ 2 = r2)
    (ha_cl : ∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = 1)
    (hb_cl : ∀ i j : Fin 3, i ≠ j → dist (b i) (b j) = 1)
    (hdisj : ∀ i : Fin 4, ∀ j : Fin 3, a i ≠ b j)
    (hdiam : ∀ i : Fin 4, ∀ j : Fin 3, dist (a i) (b j) ≤ 1) : False := by
  let A : Fin 4 → Space 5 := fun i => liftVec4 r2 (a i)
  let B : Fin 3 → Space 5 := fun j => liftVec4 r2 (b j)
  have hA_sq : ∀ i : Fin 4, ⟪A i, A i⟫ = 1 := fun i => by
    rw [liftVec4_inner_eq_one_sub_dist_sq hr2 (ha_norm i) (ha_norm i), dist_self]; norm_num
  have hA_orth : ∀ i j : Fin 4, i ≠ j → ⟪A i, A j⟫ = 0 := fun i j hij => by
    rw [liftVec4_inner_eq_one_sub_dist_sq hr2 (ha_norm i) (ha_norm j), ha_cl i j hij]; norm_num
  have hB_sq : ∀ j : Fin 3, ⟪B j, B j⟫ = 1 := fun j => by
    rw [liftVec4_inner_eq_one_sub_dist_sq hr2 (hb_norm j) (hb_norm j), dist_self]; norm_num
  have hB_orth : ∀ j k : Fin 3, j ≠ k → ⟪B j, B k⟫ = 0 := fun j k hjk => by
    rw [liftVec4_inner_eq_one_sub_dist_sq hr2 (hb_norm j) (hb_norm k), hb_cl j k hjk]; norm_num
  have hliA : LinearIndependent ℝ A := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have h0 : ⟪∑ k : Fin 4, α k • A k, A i⟫ = 0 := by rw [hα, inner_zero_left]
    rw [sum_inner, Finset.sum_eq_single i] at h0
    · rw [real_inner_smul_left, hA_sq i, mul_one] at h0; exact h0
    · intro k _ hki; rw [real_inner_smul_left, hA_orth k i hki, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let U : Submodule ℝ (Space 5) := Submodule.span ℝ (Set.range A)
  have hfinU : Module.finrank ℝ U = 4 := by
    rw [finrank_span_eq_card hliA, Fintype.card_fin]
  have hfinO : Module.finrank ℝ (Uᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace_fin, hfinU] at h; omega
  have hOne : (Uᗮ : Submodule ℝ (Space 5)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfinO; omega
  obtain ⟨n0, hn0_mem, hn0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOne
  let n : Space 5 := ‖n0‖⁻¹ • n0
  have hn_norm_pos : 0 < ‖n0‖ := norm_pos_iff.mpr hn0_ne
  have hn_sq : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp only [n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_norm_pos),
      inv_mul_cancel₀ hn_norm_pos.ne', one_pow]
  have hAn : ∀ i : Fin 4, ⟪A i, n⟫ = 0 := fun i => by
    have hmem : n ∈ Uᗮ := Uᗮ.smul_mem _ hn0_mem
    exact (Submodule.mem_orthogonal U n).mp hmem (A i) (Submodule.subset_span ⟨i, rfl⟩)
  have hnA : ∀ i : Fin 4, ⟪n, A i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hAn i
  let B5 : Fin 5 → Space 5 := fun i => if h : i.1 < 4 then A ⟨i.1, h⟩ else n
  have hB5_sq : ∀ i : Fin 5, ⟪B5 i, B5 i⟫ = 1 := fun i => by
    dsimp only [B5]; split_ifs with h
    · exact hA_sq _
    · exact hn_sq
  have hB5_orth : ∀ i j : Fin 5, i ≠ j → ⟪B5 i, B5 j⟫ = 0 := fun i j hij => by
    dsimp only [B5]; split_ifs with hi hj
    · exact hA_orth _ _ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · exact hAn _
    · exact hnA _
    · exfalso; apply hij; ext; omega
  have hli5 : LinearIndependent ℝ B5 := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have h0 : ⟪∑ k : Fin 5, α k • B5 k, B5 i⟫ = 0 := by rw [hα, inner_zero_left]
    rw [sum_inner, Finset.sum_eq_single i] at h0
    · rw [real_inner_smul_left, hB5_sq i, mul_one] at h0; exact h0
    · intro k _ hki; rw [real_inner_smul_left, hB5_orth k i hki, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hspan5 : Submodule.span ℝ (Set.range B5) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli5, finrank_euclideanSpace_fin, Fintype.card_fin]
  have hexpand : ∀ z : Space 5, z = (∑ i : Fin 4, ⟪z, A i⟫ • A i) + ⟪z, n⟫ • n := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range B5) := hspan5 ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    rcases hz with ⟨α, hα⟩
    have hα_eq : ∀ k : Fin 5, ⟪z, B5 k⟫ = α k := fun k => by
      rw [← hα, sum_inner, Finset.sum_eq_single k]
      · rw [real_inner_smul_left, hB5_sq k, mul_one]
      · intro j _ hjk; rw [real_inner_smul_left, hB5_orth j k hjk, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    conv_lhs => rw [← hα, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hα_eq i.castSucc]
      simp only [B5, Fin.val_castSucc, dif_pos i.2, Fin.eta]
    · rw [← hα_eq (Fin.last 4)]
      simp only [B5, Fin.val_last, lt_self_iff_false, dif_neg, not_false_eq_true]
  have hparseval : ∀ u v : Space 5,
      ⟪u, v⟫ = (∑ i : Fin 4, ⟪u, A i⟫ * ⟪v, A i⟫) + ⟪u, n⟫ * ⟪v, n⟫ := by
    intro u v
    conv_lhs => rw [hexpand u]
    rw [inner_add_left, sum_inner, real_inner_smul_left, real_inner_comm n v]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left, real_inner_comm (A i) v]
  have hM_nn : ∀ (j : Fin 3) (i : Fin 4), 0 ≤ ⟪B j, A i⟫ := fun j i => by
    rw [real_inner_comm, liftVec4_inner_eq_one_sub_dist_sq hr2 (ha_norm i) (hb_norm j)]
    have h := hdiam i j
    nlinarith [dist_nonneg (x := a i) (y := b j)]
  have hM_lt1 : ∀ (j : Fin 3) (i : Fin 4), ⟪B j, A i⟫ < 1 := fun j i => by
    rw [real_inner_comm, liftVec4_inner_eq_one_sub_dist_sq hr2 (ha_norm i) (hb_norm j)]
    have hpos : 0 < dist (a i) (b j) := dist_pos.mpr (hdisj i j)
    nlinarith
  have hy_prod : ∀ j k : Fin 3, j ≠ k → ⟪B j, n⟫ * ⟪B k, n⟫ ≤ 0 := fun j k hjk => by
    have h0 := hparseval (B j) (B k)
    rw [hB_orth j k hjk] at h0
    have hsum_nn : 0 ≤ ∑ i : Fin 4, ⟪B j, A i⟫ * ⟪B k, A i⟫ :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hM_nn j i) (hM_nn k i))
    linarith
  have hex_y0 : ∃ j : Fin 3, ⟪B j, n⟫ = 0 := by
    have h01 := hy_prod 0 1 (by decide)
    have h02 := hy_prod 0 2 (by decide)
    have h12 := hy_prod 1 2 (by decide)
    rcases lt_trichotomy ⟪B 0, n⟫ 0 with h0n | h0z | h0p
    · rcases lt_trichotomy ⟪B 1, n⟫ 0 with h1n | h1z | h1p
      · exfalso; nlinarith
      · exact ⟨1, h1z⟩
      · rcases lt_trichotomy ⟪B 2, n⟫ 0 with h2n | h2z | h2p
        · exfalso; nlinarith
        · exact ⟨2, h2z⟩
        · exfalso; nlinarith
    · exact ⟨0, h0z⟩
    · rcases lt_trichotomy ⟪B 1, n⟫ 0 with h1n | h1z | h1p
      · rcases lt_trichotomy ⟪B 2, n⟫ 0 with h2n | h2z | h2p
        · exfalso; nlinarith
        · exact ⟨2, h2z⟩
        · exfalso; nlinarith
      · exact ⟨1, h1z⟩
      · exfalso; nlinarith
  obtain ⟨j, hj0⟩ := hex_y0
  have hsum_sq : (∑ i : Fin 4, ⟪B j, A i⟫ ^ 2) = 1 := by
    have h := hparseval (B j) (B j)
    rw [hB_sq j, hj0, mul_zero, add_zero] at h
    have hsq : (∑ i : Fin 4, ⟪B j, A i⟫ * ⟪B j, A i⟫) = ∑ i : Fin 4, ⟪B j, A i⟫ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (sq _).symm)
    linarith
  let t : ℝ := Real.sqrt (1 - 2 * r2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hsum_one : (∑ i : Fin 4, ⟪B j, A i⟫) = 1 := by
    have h := hparseval (B j) eLast4
    rw [liftVec4_inner_eLast4, hj0, zero_mul, add_zero] at h
    have hR : (∑ i : Fin 4, ⟪B j, A i⟫ * ⟪eLast4, A i⟫) = (∑ i : Fin 4, ⟪B j, A i⟫) * t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_comm (A i) eLast4, liftVec4_inner_eLast4]
    rw [hR] at h
    exact mul_right_cancel₀ ht_pos.ne' (by linarith)
  have hsum_diff : (∑ i : Fin 4, ⟪B j, A i⟫ * (1 - ⟪B j, A i⟫)) = 0 := by
    have h : (∑ i : Fin 4, ⟪B j, A i⟫ * (1 - ⟪B j, A i⟫)) =
        (∑ i : Fin 4, ⟪B j, A i⟫) - (∑ i : Fin 4, ⟪B j, A i⟫ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hall0 : ∀ i : Fin 4, ⟪B j, A i⟫ = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hM_nn j i) (by linarith [hM_lt1 j i]))).mp hsum_diff
    intro i
    have h1 := hz i (Finset.mem_univ i)
    exact (mul_eq_zero.mp h1).resolve_right (by linarith [hM_lt1 j i])
  have h0 : (∑ i : Fin 4, ⟪B j, A i⟫) = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
  linarith

-- =========================================================================
-- PART 2: PURE GRAPH THEORY - EVERY 5-CHROMATIC 9-VERTEX GRAPH WITH delta >= 4 HAS K_4
-- =========================================================================

private lemma pair5 {α : Type*} {adj : α → α → Bool} (hs : ∀ x y, adj x y = adj y x) {a b c d e : α}
    (h01 : adj a b = true) (h02 : adj a c = true) (h03 : adj a d = true) (h04 : adj a e = true)
    (h12 : adj b c = true) (h13 : adj b d = true) (h14 : adj b e = true)
    (h23 : adj c d = true) (h24 : adj c e = true) (h34 : adj d e = true) :
    ∀ i j : Fin 5, i ≠ j → adj (![a, b, c, d, e] i) (![a, b, c, d, e] j) = true := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14
    | exact h23 | exact h24 | exact h34
    | exact (hs _ _).trans h01 | exact (hs _ _).trans h02 | exact (hs _ _).trans h03
    | exact (hs _ _).trans h04 | exact (hs _ _).trans h12 | exact (hs _ _).trans h13
    | exact (hs _ _).trans h14 | exact (hs _ _).trans h23 | exact (hs _ _).trans h24
    | exact (hs _ _).trans h34

private lemma pair4 {α : Type*} {adj : α → α → Bool} (hs : ∀ x y, adj x y = adj y x) {a b c d : α}
    (h01 : adj a b = true) (h02 : adj a c = true) (h03 : adj a d = true)
    (h12 : adj b c = true) (h13 : adj b d = true) (h23 : adj c d = true) :
    ∀ i j : Fin 4, i ≠ j → adj (![a, b, c, d] i) (![a, b, c, d] j) = true := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | exact (hs _ _).trans h01 | exact (hs _ _).trans h02 | exact (hs _ _).trans h03
    | exact (hs _ _).trans h12 | exact (hs _ _).trans h13 | exact (hs _ _).trans h23

private lemma pair3 {α : Type*} {adj : α → α → Bool} (hs : ∀ x y, adj x y = adj y x) {a b c : α}
    (h01 : adj a b = true) (h02 : adj a c = true) (h12 : adj b c = true) :
    ∀ i j : Fin 3, i ≠ j → adj (![a, b, c] i) (![a, b, c] j) = true := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | exact h01 | exact h02 | exact h12
    | exact (hs _ _).trans h01 | exact (hs _ _).trans h02 | exact (hs _ _).trans h12

private lemma exists_three_of_card_ge_three {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT3
  exact ⟨a, hTS (hTeq ▸ by simp), b, hTS (hTeq ▸ by simp), c, hTS (hTeq ▸ by simp), hab, hac, hbc⟩

private lemma exists_four_of_card_ge_four {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 4 ≤ S.card) : ∃ f : Fin 4 → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq hS
  let e : Fin 4 ≃ T := (T.equivFin.trans (finCongr hT4)).symm
  exact ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), fun i => hTS (e i).2⟩

private lemma ramsey_3_3 {adj : Fin 9 → Fin 9 → Bool}
    (hsym : ∀ i j, adj i j = adj j i)
    {S : Finset (Fin 9)} (hS : 6 ≤ S.card) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      adj a b = true ∧ adj a c = true ∧ adj b c = true) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      adj a b = false ∧ adj a c = false ∧ adj b c = false) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := S.erase x
  have hT5 : 5 ≤ T.card := by rw [Finset.card_erase_of_mem hx]; omega
  let N := T.filter (fun y => adj x y = true)
  let M := T.filter (fun y => adj x y = false)
  have hNM : N.card + M.card = T.card := by
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]; intro y hyN hyM
      have h1 := (Finset.mem_filter.mp hyN).2
      have h2 := (Finset.mem_filter.mp hyM).2
      rw [h1] at h2; cases h2
    have hU : N ∪ M = T := by
      ext y; simp only [Finset.mem_union, N, M, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases hx' : adj x y
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hU]
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_card_ge_three hN3
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb; have hc' := Finset.mem_filter.mp hc
    have hax : x ≠ a := (Finset.mem_erase.mp ha'.1).1.symm
    have hbx : x ≠ b := (Finset.mem_erase.mp hb'.1).1.symm
    have hcx : x ≠ c := (Finset.mem_erase.mp hc'.1).1.symm
    have haS := Finset.mem_of_mem_erase ha'.1
    have hbS := Finset.mem_of_mem_erase hb'.1
    have hcS := Finset.mem_of_mem_erase hc'.1
    by_cases eab : adj a b = true
    · exact Or.inl ⟨x, hx, a, haS, b, hbS, hax, hbx, hab, ha'.2, hb'.2, eab⟩
    by_cases eac : adj a c = true
    · exact Or.inl ⟨x, hx, a, haS, c, hcS, hax, hcx, hac, ha'.2, hc'.2, eac⟩
    by_cases ebc : adj b c = true
    · exact Or.inl ⟨x, hx, b, hbS, c, hcS, hbx, hcx, hbc, hb'.2, hc'.2, ebc⟩
    · exact Or.inr ⟨a, haS, b, hbS, c, hcS, hab, hac, hbc,
        Bool.eq_false_iff.mpr eab, Bool.eq_false_iff.mpr eac, Bool.eq_false_iff.mpr ebc⟩
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_card_ge_three hM3
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb; have hc' := Finset.mem_filter.mp hc
    have hax : x ≠ a := (Finset.mem_erase.mp ha'.1).1.symm
    have hbx : x ≠ b := (Finset.mem_erase.mp hb'.1).1.symm
    have hcx : x ≠ c := (Finset.mem_erase.mp hc'.1).1.symm
    have haS := Finset.mem_of_mem_erase ha'.1
    have hbS := Finset.mem_of_mem_erase hb'.1
    have hcS := Finset.mem_of_mem_erase hc'.1
    by_cases eab : adj a b = false
    · exact Or.inr ⟨x, hx, a, haS, b, hbS, hax, hbx, hab, ha'.2, hb'.2, eab⟩
    by_cases eac : adj a c = false
    · exact Or.inr ⟨x, hx, a, haS, c, hcS, hax, hcx, hac, ha'.2, hc'.2, eac⟩
    by_cases ebc : adj b c = false
    · exact Or.inr ⟨x, hx, b, hbS, c, hcS, hbx, hcx, hbc, hb'.2, hc'.2, ebc⟩
    · exact Or.inl ⟨a, haS, b, hbS, c, hcS, hab, hac, hbc,
        by simpa using eab, by simpa using eac, by simpa using ebc⟩

private lemma ramsey_4_3 {adj : Fin 9 → Fin 9 → Bool}
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (hnoK4 : ¬ ∃ f : Fin 4 → Fin 9, ∀ i j, i ≠ j → adj (f i) (f j) = true) :
    ∃ a b c : Fin 9, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      adj a b = false ∧ adj a c = false ∧ adj b c = false := by
  by_contra hnoI3
  have hdeg_le5 : ∀ v : Fin 9, (Finset.univ.filter (fun u => adj v u = true)).card ≤ 5 := by
    intro v; by_contra hgt
    have h6 : 6 ≤ (Finset.univ.filter (fun u => adj v u = true)).card := by omega
    rcases ramsey_3_3 hsym h6 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, eab, eac, ebc⟩ |
      ⟨a, _, b, _, c, _, hab, hac, hbc, nab, nac, nbc⟩
    · have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hc' := (Finset.mem_filter.mp hc).2
      apply hnoK4
      exact ⟨![v, a, b, c], pair4 hsym ha' hb' hc' eab eac ebc⟩
    · exact hnoI3 ⟨a, b, c, hab, hac, hbc, nab, nac, nbc⟩
  have hdeg_ge5 : ∀ v : Fin 9, 5 ≤ (Finset.univ.filter (fun u => adj v u = true)).card := by
    intro v; by_contra hlt
    let M := (Finset.univ.erase v).filter (fun u => adj v u = false)
    have hNM : (Finset.univ.filter (fun u => adj v u = true)).card + M.card = 8 := by
      have hNsub : Finset.univ.filter (fun u => adj v u = true) =
          (Finset.univ.erase v).filter (fun u => adj v u = true) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h => ⟨fun heq => (by rw [heq, hirr] at h; cases h), h⟩, fun h => h.2⟩
      rw [hNsub]
      have hdisj : Disjoint ((Finset.univ.erase v).filter (fun u => adj v u = true)) M := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; cases a2
      have hU : ((Finset.univ.erase v).filter (fun u => adj v u = true)) ∪ M = Finset.univ.erase v := by
        ext u; simp only [Finset.mem_union, M, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases adj v u <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
      rw [← Finset.card_union_of_disjoint hdisj, hU, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_fin]
    have hM4 : 4 ≤ M.card := by omega
    obtain ⟨f, hfinj, hfM⟩ := exists_four_of_card_ge_four hM4
    by_cases hcl : ∀ i j : Fin 4, i ≠ j → adj (f i) (f j) = true
    · exact hnoK4 ⟨f, hcl⟩
    · push Not at hcl
      rcases hcl with ⟨i, j, hij, hne⟩
      have hfi := Finset.mem_filter.mp (hfM i)
      have hfj := Finset.mem_filter.mp (hfM j)
      exact hnoI3 ⟨v, f i, f j, (Finset.mem_erase.mp hfi.1).1.symm,
        (Finset.mem_erase.mp hfj.1).1.symm, fun h => hij (hfinj h),
        hfi.2, hfj.2, Bool.eq_false_iff.mpr hne⟩
  have hsum45 : (∑ v : Fin 9, (Finset.univ.filter (fun u => adj v u = true)).card) = 45 := by
    have h5 : ∀ v : Fin 9, (Finset.univ.filter (fun u => adj v u = true)).card = 5 := fun v => by
      have h1 := hdeg_ge5 v; have h2 := hdeg_le5 v; omega
    simp [h5]
  -- Handshaking: sum of degrees is even
  let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin 9 × Fin 9)).filter (fun p => adj p.1 p.2 = true)
  let Elt := E.filter (fun p => p.1 < p.2)
  let Egt := E.filter (fun p => p.2 < p.1)
  have hE_sum : E.card = ∑ v : Fin 9, (Finset.univ.filter (fun u => adj v u = true)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_filter]
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hEU : Elt ∪ Egt = E := by
    ext p; simp only [Finset.mem_union, Elt, Egt, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun h => by
        have h1 := (Finset.mem_filter.mp hp).2; rw [h, hirr] at h1; cases h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hcard_eq : Elt.card = Egt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpE := Finset.mem_filter.mp hp1.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp1.2⟩
      rw [hsym]; exact hpE.2
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      have hq1 := Finset.mem_filter.mp hq
      have hqE := Finset.mem_filter.mp hq1.1
      refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hq1.2⟩, rfl⟩
      rw [hsym]; exact hqE.2
  have heven : E.card = 2 * Elt.card := by
    rw [← hEU, Finset.card_union_of_disjoint hdisj, hcard_eq]; omega
  omega

set_option maxHeartbeats 4000000 in
private lemma six_vertex_K4_free_not3col_has_univ {g : Fin 6 → Fin 6 → Bool}
    (hsym : ∀ i j, g i j = g j i) (hirr : ∀ i, g i i = false)
    (hnoK4 : ¬ ∃ f : Fin 4 → Fin 6, ∀ i j, i ≠ j → g (f i) (f j) = true)
    (hnot3 : ¬ ∃ c : Fin 6 → Fin 3, ∀ i j, g i j = true → c i ≠ c j) :
    ∃ u : Fin 6, ∀ v : Fin 6, v ≠ u → g u v = true := by
  let H : Fin 6 → Fin 6 → Prop := fun i j => i ≠ j ∧ g i j = false
  have hH_sym : ∀ i j, H i j → H j i := fun i j ⟨h1, h2⟩ => ⟨h1.symm, by rw [hsym]; exact h2⟩
  have hnoK4_set : ∀ S : Finset (Fin 6), 4 ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, H x y := by
    intro S hS; by_contra hno; push Not at hno
    obtain ⟨f, hfinj, hfS⟩ := exists_four_of_card_ge_four hS
    apply hnoK4
    refine ⟨f, fun i j hij => ?_⟩
    have h1 := hno (f i) (hfS i) (f j) (hfS j)
    have hne : f i ≠ f j := fun h => hij (hfinj h)
    cases hg : g (f i) (f j)
    · exact False.elim (h1 ⟨hne, hg⟩)
    · rfl
  -- Step 1: H is triangle-free (no I_3 in g)
  have hnoI3 : ∀ a b c : Fin 6, H a b → H a c → H b c → False := by
    intro a b c hab hac hbc
    let I : Finset (Fin 6) := {a, b, c}
    have hI3 : I.card = 3 := by
      simp [I, hab.1, hac.1, hbc.1]
    let T : Finset (Fin 6) := Finset.univ \ I
    have hT3 : T.card = 3 := by
      have h : T.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      rw [Finset.card_fin, hI3] at h; omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hT3
    have hTmem : ∀ w : Fin 6, w ∉ I ↔ w = x ∨ w = y ∨ w = z := fun w => by
      have h1 : w ∈ T ↔ w = x ∨ w = y ∨ w = z := by rw [hTeq]; simp
      rw [← h1]; simp [T]
    have hImem : ∀ w : Fin 6, w ∈ I ↔ w = a ∨ w = b ∨ w = c := fun w => by simp [I]
    by_cases hTcl : g x y = true ∧ g x z = true ∧ g y z = true
    · -- Every w ∈ I misses some vertex of {x, y, z} (else K_4!)
      have hmiss : ∀ w ∈ I, g w x = false ∨ g w y = false ∨ g w z = false := by
        intro w hw; by_contra hall; push Not at hall
        apply hnoK4
        have hwx : w ≠ x := fun h => (hTmem w).mpr (Or.inl h) hw
        have hwy : w ≠ y := fun h => (hTmem w).mpr (Or.inr (Or.inl h)) hw
        have hwz : w ≠ z := fun h => (hTmem w).mpr (Or.inr (Or.inr h)) hw
        exact ⟨![w, x, y, z], pair4 hsym (by simpa using hall.1) (by simpa using hall.2.1)
          (by simpa using hall.2.2) hTcl.1 hTcl.2.1 hTcl.2.2⟩
      let col : Fin 6 → Fin 3 := fun w =>
        if w = x then 0 else if w = y then 1 else if w = z then 2
        else if g w x = false then 0 else if g w y = false then 1 else 2
      apply hnot3; refine ⟨col, fun u v huv => ?_⟩
      by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · rcases (hImem u).mp huI with rfl | rfl | rfl <;> rcases (hImem v).mp hvI with rfl | rfl | rfl
        · rw [hirr] at huv; cases huv
        · rw [hab.2] at huv; cases huv
        · rw [hac.2] at huv; cases huv
        · rw [hsym, hab.2] at huv; cases huv
        · rw [hirr] at huv; cases huv
        · rw [hbc.2] at huv; cases huv
        · rw [hsym, hac.2] at huv; cases huv
        · rw [hsym, hbc.2] at huv; cases huv
        · rw [hirr] at huv; cases huv
      · have hux : u ≠ x := fun h => (hTmem u).mpr (Or.inl h) huI
        have huy : u ≠ y := fun h => (hTmem u).mpr (Or.inr (Or.inl h)) huI
        have huz : u ≠ z := fun h => (hTmem u).mpr (Or.inr (Or.inr h)) huI
        rcases (hTmem v).mp hvI with rfl | rfl | rfl
        · simp only [col, if_neg hux, if_neg huy, if_neg huz, ite_true, huv, Bool.true_eq_false, ite_false]
          split_ifs <;> decide
        · simp only [col, if_neg hux, if_neg huy, if_neg huz, if_neg hxy.symm, ite_true, huv, Bool.true_eq_false, ite_false]
          split_ifs <;> decide
        · simp only [col, if_neg hux, if_neg huy, if_neg huz, if_neg hxz.symm, if_neg hyz.symm, ite_true]
          rcases hmiss u huI with h1 | h1 | h1
          · simp [h1]
          · split_ifs <;> decide
          · rw [h1] at huv; cases huv
      · have hvx : v ≠ x := fun h => (hTmem v).mpr (Or.inl h) hvI
        have hvy : v ≠ y := fun h => (hTmem v).mpr (Or.inr (Or.inl h)) hvI
        have hvz : v ≠ z := fun h => (hTmem v).mpr (Or.inr (Or.inr h)) hvI
        rw [hsym] at huv
        rcases (hTmem u).mp huI with rfl | rfl | rfl
        · simp only [col, if_neg hvx, if_neg hvy, if_neg hvz, ite_true, huv, Bool.true_eq_false, ite_false]
          split_ifs <;> decide
        · simp only [col, if_neg hvx, if_neg hvy, if_neg hvz, if_neg hxy.symm, ite_true, huv, Bool.true_eq_false, ite_false]
          split_ifs <;> decide
        · simp only [col, if_neg hvx, if_neg hvy, if_neg hvz, if_neg hxz.symm, if_neg hyz.symm, ite_true]
          rcases hmiss v hvI with h1 | h1 | h1
          · simp [h1]
          · split_ifs <;> decide
          · rw [h1] at huv; cases huv
      · rcases (hTmem u).mp huI with rfl | rfl | rfl <;> rcases (hTmem v).mp hvI with rfl | rfl | rfl
        · rw [hirr] at huv; cases huv
        · simp [col, hxy, hxy.symm]
        · simp [col, hxz, hxz.symm, hyz.symm]
        · simp [col, hxy, hxy.symm]
        · rw [hirr] at huv; cases huv
        · simp [col, hxy.symm, hxz.symm, hyz.symm]
        · simp [col, hxz, hxz.symm, hyz.symm]
        · simp [col, hxy.symm, hxz.symm, hyz.symm]
        · rw [hirr] at huv; cases huv
    · -- T has a non-edge (p, q): color {p, q} -> 0, third -> 1, I -> 2
      have hne_T : ∃ p q r : Fin 6, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          (∀ w, w ∉ I ↔ w = p ∨ w = q ∨ w = r) ∧ g p q = false := by
        by_cases h1 : g x y = false
        · exact ⟨x, y, z, hxy, hxz, hyz, hTmem, h1⟩
        by_cases h2 : g x z = false
        · exact ⟨x, z, y, hxz, hxy, hyz.symm, fun w => by rw [hTmem w]; clear * -; tauto, h2⟩
        · have h3 : g y z = false := by
            cases hxy' : g x y <;> cases hxz' : g x z <;> cases hyz' : g y z <;> simp_all
          exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, fun w => by rw [hTmem w]; clear * -; tauto, h3⟩
      obtain ⟨p, q, r, hpq, hpr, hqr, hPmem, hgpq⟩ := hne_T
      apply hnot3
      refine ⟨fun w => if w ∈ I then 2 else if w = r then 1 else 0, fun u v huv => ?_⟩
      by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · rcases (hImem u).mp huI with rfl | rfl | rfl <;> rcases (hImem v).mp hvI with rfl | rfl | rfl
        · rw [hirr] at huv; cases huv
        · rw [hab.2] at huv; cases huv
        · rw [hac.2] at huv; cases huv
        · rw [hsym, hab.2] at huv; cases huv
        · rw [hirr] at huv; cases huv
        · rw [hbc.2] at huv; cases huv
        · rw [hsym, hac.2] at huv; cases huv
        · rw [hsym, hbc.2] at huv; cases huv
        · rw [hirr] at huv; cases huv
      · simp only [if_pos huI, if_neg hvI]; split_ifs <;> decide
      · simp only [if_neg huI, if_pos hvI]; split_ifs <;> decide
      · simp only [if_neg huI, if_neg hvI]
        rcases (hPmem u).mp huI with rfl | rfl | rfl <;> rcases (hPmem v).mp hvI with rfl | rfl | rfl
        · rw [hirr] at huv; cases huv
        · rw [hgpq] at huv; cases huv
        · simp [hpr, hpr.symm]
        · rw [hsym, hgpq] at huv; cases huv
        · rw [hirr] at huv; cases huv
        · simp [hqr, hqr.symm]
        · simp [hpr, hpr.symm]
        · simp [hqr, hqr.symm]
        · rw [hirr] at huv; cases huv
  -- Step 2: No 3 pairwise disjoint edges in H
  have hnoM3 : ∀ a1 b1 a2 b2 a3 b3 : Fin 6,
      H a1 b1 → H a2 b2 → H a3 b3 →
      ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6)) = Finset.univ → False := by
    intro a1 b1 a2 b2 a3 b3 h1 h2 h3 hU
    apply hnot3
    refine ⟨fun w => if w = a1 ∨ w = b1 then 0 else if w = a2 ∨ w = b2 then 1 else 2, fun u v huv => ?_⟩
    have hcard6 : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6)).card = 6 := by rw [hU]; simp
    have hmem : ∀ w : Fin 6, w = a1 ∨ w = b1 ∨ w = a2 ∨ w = b2 ∨ w = a3 ∨ w = b3 := fun w => by
      have : w ∈ ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6)) := hU ▸ Finset.mem_univ w
      simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using this
    by_cases hu1 : u = a1 ∨ u = b1
    · by_cases hv1 : v = a1 ∨ v = b1
      · rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · rw [hirr] at huv; cases huv
        · rw [h1.2] at huv; cases huv
        · rw [hsym, h1.2] at huv; cases huv
        · rw [hirr] at huv; cases huv
      · simp only [if_pos hu1, if_neg hv1]; split_ifs <;> decide
    · by_cases hv1 : v = a1 ∨ v = b1
      · simp only [if_neg hu1, if_pos hv1]; split_ifs <;> decide
      · by_cases hu2 : u = a2 ∨ u = b2
        · by_cases hv2 : v = a2 ∨ v = b2
          · rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
            · rw [hirr] at huv; cases huv
            · rw [h2.2] at huv; cases huv
            · rw [hsym, h2.2] at huv; cases huv
            · rw [hirr] at huv; cases huv
          · simp only [if_neg hu1, if_neg hv1, if_pos hu2, if_neg hv2]; decide
        · by_cases hv2 : v = a2 ∨ v = b2
          · simp only [if_neg hu1, if_neg hv1, if_neg hu2, if_pos hv2]; decide
          · have hu3 : u = a3 ∨ u = b3 := by
              rcases hmem u with h|h|h|h|h|h
              exacts [absurd (Or.inl h) hu1, absurd (Or.inr h) hu1, absurd (Or.inl h) hu2,
                absurd (Or.inr h) hu2, Or.inl h, Or.inr h]
            have hv3 : v = a3 ∨ v = b3 := by
              rcases hmem v with h|h|h|h|h|h
              exacts [absurd (Or.inl h) hv1, absurd (Or.inr h) hv1, absurd (Or.inl h) hv2,
                absurd (Or.inr h) hv2, Or.inl h, Or.inr h]
            rcases hu3 with rfl | rfl <;> rcases hv3 with rfl | rfl
            · rw [hirr] at huv; cases huv
            · rw [h3.2] at huv; cases huv
            · rw [hsym, h3.2] at huv; cases huv
            · rw [hirr] at huv; cases huv
  -- Step 3: Suppose no universal vertex, i.e., every vertex has an H-neighbor
  by_contra hnoU
  push Not at hnoU
  have hdeg1 : ∀ v : Fin 6, ∃ u : Fin 6, H v u := by
    intro v; rcases hnoU v with ⟨u, huv, hg⟩
    exact ⟨u, huv.symm, Bool.eq_false_iff.mpr hg⟩
  let degH (v : Fin 6) : ℕ := (Finset.univ.filter (fun u => H v u)).card
  obtain ⟨v0, -, hv0_max⟩ := Finset.exists_max_image Finset.univ degH Finset.univ_nonempty
  by_cases hd4 : 4 ≤ degH v0
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnoK4_set (Finset.univ.filter (fun u => H v0 u)) hd4
    exact hnoI3 v0 x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  by_cases hd3 : degH v0 = 3
  · obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := Finset.card_eq_three.mp hd3
    have ha : H v0 a := (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun u => H v0 u) by rw [hNeq]; simp)).2
    have hb : H v0 b := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun u => H v0 u) by rw [hNeq]; simp)).2
    have hc : H v0 c := (Finset.mem_filter.mp (show c ∈ Finset.univ.filter (fun u => H v0 u) by rw [hNeq]; simp)).2
    have hNab : ¬ H a b := fun h => hnoI3 v0 a b ha hb h
    have hNac : ¬ H a c := fun h => hnoI3 v0 a c ha hc h
    have hNbc : ¬ H b c := fun h => hnoI3 v0 b c hb hc h
    let S4 : Finset (Fin 6) := {v0, a, b, c}
    have hS4_card : S4.card = 4 := by
      simp [S4, ha.1, hb.1, hc.1, hab, hac, hbc]
    let R2 : Finset (Fin 6) := Finset.univ \ S4
    have hR2_card : R2.card = 2 := by
      have h : R2.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S4)
      rw [Finset.card_fin, hS4_card] at h; omega
    obtain ⟨x, y, hxy, hR2eq⟩ := Finset.card_eq_two.mp hR2_card
    have hx_notS : x ∉ S4 := (Finset.mem_sdiff.mp (show x ∈ R2 by rw [hR2eq]; simp)).2
    have hy_notS : y ∉ S4 := (Finset.mem_sdiff.mp (show y ∈ R2 by rw [hR2eq]; simp)).2
    have hU6 : ({v0, a, b, c, x, y} : Finset (Fin 6)) = Finset.univ := by
      ext w; simp only [Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_singleton]
      by_cases hw : w ∈ S4
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw; clear * - hw; tauto
      · have hwR : w ∈ R2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        rw [hR2eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR; clear * - hwR; tauto
    have hmatch : ∀ p q r : Fin 6, ({p, q, r} : Finset (Fin 6)) = {a, b, c} →
        H v0 r → H x p → H y q → False := by
      intro p q r hEq hr hxp hyq
      apply hnoM3 v0 r x p y q hr hxp hyq
      rw [← hU6]; ext w
      have h1 : w ∈ ({p, q, r} : Finset (Fin 6)) ↔ w ∈ ({a, b, c} : Finset (Fin 6)) := by rw [hEq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢; clear * - h1; tauto
    have hno_empty : ∀ z : Fin 6, z ∉ S4 → H z a ∨ H z b ∨ H z c := by
      intro z hz; by_contra hall; push Not at hall
      have hzc : ({a, b, c, z} : Finset (Fin 6)).card = 4 := by
        have hza : z ≠ a := fun h => hz (by simp [S4, h])
        have hzb : z ≠ b := fun h => hz (by simp [S4, h])
        have hzc' : z ≠ c := fun h => hz (by simp [S4, h])
        simp [hab, hac, hbc, hza.symm, hzb.symm, hzc'.symm]
      obtain ⟨u, hu, v, hv, huv⟩ := hnoK4_set {a, b, c, z} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact huv.1 rfl
      · exact hNab huv
      · exact hNac huv
      · exact hall.1 (hH_sym _ _ huv)
      · exact hNab (hH_sym _ _ huv)
      · exact huv.1 rfl
      · exact hNbc huv
      · exact hall.2.1 (hH_sym _ _ huv)
      · exact hNac (hH_sym _ _ huv)
      · exact hNbc (hH_sym _ _ huv)
      · exact huv.1 rfl
      · exact hall.2.2 (hH_sym _ _ huv)
      · exact hall.1 huv
      · exact hall.2.1 huv
      · exact hall.2.2 huv
      · exact huv.1 rfl
    have hkill_same : ∀ p q r : Fin 6, ({p, q, r} : Finset (Fin 6)) = {a, b, c} →
        p ≠ q → p ≠ r → q ≠ r → ¬ H q r → H x p → H y p → ¬ H x q → ¬ H x r → ¬ H y q → ¬ H y r → False := by
      intro p q r hEq hpq hpr hqr hNqr hxp hyp hnxq hnxr hnyq hnyr
      have hnxy : ¬ H x y := fun h => hnoI3 p x y (hH_sym _ _ hxp) (hH_sym _ _ hyp) h
      have hqS : q ∈ S4 := by
        have : q ∈ ({a, b, c} : Finset (Fin 6)) := hEq ▸ by simp
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at this ⊢; clear * - this; tauto
      have hrS : r ∈ S4 := by
        have : r ∈ ({a, b, c} : Finset (Fin 6)) := hEq ▸ by simp
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at this ⊢; clear * - this; tauto
      have hxq : x ≠ q := fun h => hx_notS (h ▸ hqS)
      have hxr : x ≠ r := fun h => hx_notS (h ▸ hrS)
      have hyq : y ≠ q := fun h => hy_notS (h ▸ hqS)
      have hyr : y ≠ r := fun h => hy_notS (h ▸ hrS)
      have hc4 : ({q, r, x, y} : Finset (Fin 6)).card = 4 := by
        simp [hqr, hxq.symm, hxr.symm, hyq.symm, hyr.symm, hxy]
      obtain ⟨u, hu, v, hv, huv⟩ := hnoK4_set {q, r, x, y} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact huv.1 rfl
      · exact hNqr huv
      · exact hnxq (hH_sym _ _ huv)
      · exact hnyq (hH_sym _ _ huv)
      · exact hNqr (hH_sym _ _ huv)
      · exact huv.1 rfl
      · exact hnxr (hH_sym _ _ huv)
      · exact hnyr (hH_sym _ _ huv)
      · exact hnxq huv
      · exact hnxr huv
      · exact huv.1 rfl
      · exact hnxy huv
      · exact hnyq huv
      · exact hnyr huv
      · exact hnxy (hH_sym _ _ huv)
      · exact huv.1 rfl
    rcases hno_empty x hx_notS with hxa | hxb | hxc <;>
    rcases hno_empty y hy_notS with hya | hyb | hyc
    · by_cases hxb' : H x b; · exact hmatch b a c (by clear * -; ext w; simp; tauto) hc hxb' hya
      by_cases hxc' : H x c; · exact hmatch c a b (by clear * -; ext w; simp; tauto) hb hxc' hya
      by_cases hyb' : H y b; · exact hmatch a b c rfl hc hxa hyb'
      by_cases hyc' : H y c; · exact hmatch a c b (by clear * -; ext w; simp; tauto) hb hxa hyc'
      exact hkill_same a b c rfl hab hac hbc hNbc hxa hya hxb' hxc' hyb' hyc'
    · exact hmatch a b c rfl hc hxa hyb
    · exact hmatch a c b (by clear * -; ext w; simp; tauto) hb hxa hyc
    · exact hmatch b a c (by clear * -; ext w; simp; tauto) hc hxb hya
    · by_cases hxa' : H x a; · exact hmatch a b c rfl hc hxa' hyb
      by_cases hxc' : H x c; · exact hmatch c b a (by clear * -; ext w; simp; tauto) ha hxc' hyb
      by_cases hya' : H y a; · exact hmatch b a c (by clear * -; ext w; simp; tauto) hc hxb hya'
      by_cases hyc' : H y c; · exact hmatch b c a (by clear * -; ext w; simp; tauto) ha hxb hyc'
      exact hkill_same b a c (by clear * -; ext w; simp; tauto) hab.symm hbc hac hNac hxb hyb hxa' hxc' hya' hyc'
    · exact hmatch b c a (by clear * -; ext w; simp; tauto) ha hxb hyc
    · exact hmatch c a b (by clear * -; ext w; simp; tauto) hb hxc hya
    · exact hmatch c b a (by clear * -; ext w; simp; tauto) ha hxc hyb
    · by_cases hxa' : H x a; · exact hmatch a c b (by clear * -; ext w; simp; tauto) hb hxa' hyc
      by_cases hxb' : H x b; · exact hmatch b c a (by clear * -; ext w; simp; tauto) ha hxb' hyc
      by_cases hya' : H y a; · exact hmatch c a b (by clear * -; ext w; simp; tauto) hb hxc hya'
      by_cases hyb' : H y b; · exact hmatch c b a (by clear * -; ext w; simp; tauto) ha hxc hyb'
      exact hkill_same c a b (by clear * -; ext w; simp; tauto) hac.symm hbc.symm hab hNab hxc hyc hxa' hxb' hya' hyb'
  · -- Remaining case: degH v <= 2 for all v!
    have hd_le2 : ∀ v : Fin 6, degH v ≤ 2 := fun v => by
      have := hv0_max v (Finset.mem_univ v); omega
    obtain ⟨b0, h0b⟩ := hdeg1 0
    let S4 : Finset (Fin 6) := Finset.univ \ {0, b0}
    have hS4_card : S4.card = 4 := by
      have h : S4.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({0, b0} : Finset (Fin 6)))
      have h2 : ({0, b0} : Finset (Fin 6)).card = 2 := Finset.card_pair h0b.1
      rw [Finset.card_fin, h2] at h; omega
    obtain ⟨c0, hc0, d0, hd0, hcd⟩ := hnoK4_set S4 (by omega)
    have hc_not : c0 ≠ 0 ∧ c0 ≠ b0 := by
      have h := (Finset.mem_sdiff.mp hc0).2; simp at h; exact h
    have hd_not : d0 ≠ 0 ∧ d0 ≠ b0 := by
      have h := (Finset.mem_sdiff.mp hd0).2; simp at h; exact h
    let M4 : Finset (Fin 6) := {0, b0, c0, d0}
    have hM4_card : M4.card = 4 := by
      simp [M4, h0b.1, hc_not.1.symm, hc_not.2.symm, hd_not.1.symm, hd_not.2.symm, hcd.1]
    let R2 : Finset (Fin 6) := Finset.univ \ M4
    have hR2_card : R2.card = 2 := by
      have h : R2.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M4)
      rw [Finset.card_fin, hM4_card] at h; omega
    obtain ⟨x, y, hxy, hR2eq⟩ := Finset.card_eq_two.mp hR2_card
    have hx_not : x ∉ M4 := (Finset.mem_sdiff.mp (show x ∈ R2 by rw [hR2eq]; simp)).2
    have hy_not : y ∉ M4 := (Finset.mem_sdiff.mp (show y ∈ R2 by rw [hR2eq]; simp)).2
    have hU6 : ∀ a b c d : Fin 6, ({a, b, c, d} : Finset (Fin 6)) = M4 →
        ({a, b, c, d, x, y} : Finset (Fin 6)) = Finset.univ := by
      intro a b c d hEq; ext w
      simp only [Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_singleton]
      by_cases hw : w ∈ M4
      · rw [← hEq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; clear * - hw; tauto
      · have hwR : w ∈ R2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        rw [hR2eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR; clear * - hwR; tauto
    have hnxy : ¬ H x y := fun h => hnoM3 0 b0 c0 d0 x y h0b hcd h (hU6 0 b0 c0 d0 rfl)
    have hfinish : ∀ a b c d : Fin 6, ({a, b, c, d} : Finset (Fin 6)) = M4 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        H a b → H c d → H x a → H y c → False := by
      intro a b c d hEq hab hac had hbc hbd hcd' habH hcdH hxa hyc
      have h1 : ¬ H b x := fun h => hnoI3 a b x habH (hH_sym _ _ hxa) h
      have h2 : ¬ H d y := fun h => hnoI3 c d y hcdH (hH_sym _ _ hyc) h
      have h3 : ¬ H b y := fun h => hnoM3 x a y b c d hxa (hH_sym _ _ h) hcdH
        (by rw [← hU6 a b c d hEq]; clear * -; ext w; simp; tauto)
      have h4 : ¬ H d x := fun h => hnoM3 x d y c a b (hH_sym _ _ h) hyc habH
        (by rw [← hU6 a b c d hEq]; clear * -; ext w; simp; tauto)
      have h5 : ¬ H b d := fun h => hnoM3 x a y c b d hxa hyc h
        (by rw [← hU6 a b c d hEq]; clear * -; ext w; simp; tauto)
      have hbM : b ∈ M4 := hEq ▸ by simp
      have hdM : d ∈ M4 := hEq ▸ by simp
      have hbx : b ≠ x := fun h => hx_not (h ▸ hbM)
      have hby : b ≠ y := fun h => hy_not (h ▸ hbM)
      have hdx : d ≠ x := fun h => hx_not (h ▸ hdM)
      have hdy : d ≠ y := fun h => hy_not (h ▸ hdM)
      have hc4 : ({b, d, x, y} : Finset (Fin 6)).card = 4 := by
        simp [hbd, hbx, hby, hdx, hdy, hxy]
      obtain ⟨u, hu, v, hv, huv⟩ := hnoK4_set {b, d, x, y} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact huv.1 rfl
      · exact h5 huv
      · exact h1 huv
      · exact h3 huv
      · exact h5 (hH_sym _ _ huv)
      · exact huv.1 rfl
      · exact h4 huv
      · exact h2 huv
      · exact h1 (hH_sym _ _ huv)
      · exact h4 (hH_sym _ _ huv)
      · exact huv.1 rfl
      · exact hnxy huv
      · exact h3 (hH_sym _ _ huv)
      · exact h2 (hH_sym _ _ huv)
      · exact hnxy (hH_sym _ _ huv)
      · exact huv.1 rfl
    have hstep : ∀ a b c d : Fin 6, ({a, b, c, d} : Finset (Fin 6)) = M4 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        H a b → H c d → H x a → False := by
      intro a b c d hEq hab hac had hbc hbd hcd' habH hcdH hxa
      obtain ⟨w, hyw⟩ := hdeg1 y
      have hwM : w ∈ M4 := by
        by_contra hnot
        have hwR : w ∈ R2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
        rw [hR2eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl
        · exact hnxy (hH_sym _ _ hyw)
        · exact hyw.1 rfl
      rw [← hEq] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with e | e | e | e <;> rw [e] at hyw
      · -- w = a -> a has 3 distinct H-neighbors {b, x, y}, contradicting degH a <= 2!
        have hbM : b ∈ M4 := hEq ▸ by simp
        have hbx : b ≠ x := fun h => hx_not (h ▸ hbM)
        have hby : b ≠ y := fun h => hy_not (h ▸ hbM)
        have hsub : ({b, x, y} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun u => H a u) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          rcases hu with rfl | rfl | rfl
          · exact habH
          · exact hH_sym _ _ hxa
          · exact hH_sym _ _ hyw
        have h3 : 3 ≤ degH a := by
          have := Finset.card_le_card hsub
          have hc3 : ({b, x, y} : Finset (Fin 6)).card = 3 := by simp [hbx, hby, hxy]
          dsimp only [degH]; omega
        have := hd_le2 a; omega
      · exact hnoM3 x a y b c d hxa hyw hcdH (by rw [← hU6 a b c d hEq]; clear * -; ext u; simp; tauto)
      · exact hfinish a b c d hEq hab hac had hbc hbd hcd' habH hcdH hxa hyw
      · exact hfinish a b d c (by rw [← hEq]; clear * -; ext u; simp; tauto) hab had hac hbd hbc hcd'.symm
          habH (hH_sym _ _ hcdH) hxa hyw
    obtain ⟨w, hxw⟩ := hdeg1 x
    have hwM : w ∈ M4 := by
      by_contra hnot
      have hwR : w ∈ R2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
      rw [hR2eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact hxw.1 rfl
      · exact hnxy hxw
    simp only [M4, Finset.mem_insert, Finset.mem_singleton] at hwM
    rcases hwM with e | e | e | e <;> rw [e] at hxw
    · exact hstep 0 b0 c0 d0 rfl h0b.1 hc_not.1.symm hd_not.1.symm hc_not.2.symm hd_not.2.symm hcd.1 h0b hcd hxw
    · exact hstep b0 0 c0 d0 (by clear * -; ext u; simp [M4]; tauto) h0b.1.symm hc_not.2.symm hd_not.2.symm
        hc_not.1.symm hd_not.1.symm hcd.1 (hH_sym _ _ h0b) hcd hxw
    · exact hstep c0 d0 0 b0 (by clear * -; ext u; simp [M4]; tauto) hcd.1 hc_not.1 hc_not.2 hd_not.1 hd_not.2
        h0b.1 hcd h0b hxw
    · exact hstep d0 c0 0 b0 (by clear * -; ext u; simp [M4]; tauto) hcd.1.symm hd_not.1 hd_not.2 hc_not.1 hc_not.2
        h0b.1 (hH_sym _ _ hcd) h0b hxw

set_option maxHeartbeats 4000000 in
private lemma exists_K4_of_not4col_deg4 {adj : Fin 9 → Fin 9 → Bool}
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (hnot4 : ¬ ∃ c : Fin 9 → Fin 4, ∀ i j, adj i j = true → c i ≠ c j)
    (hdeg4 : ∀ i : Fin 9, 4 ≤ (Finset.univ.filter (fun j => adj i j = true)).card) :
    ∃ f : Fin 4 → Fin 9, ∀ i j, i ≠ j → adj (f i) (f j) = true := by
  by_contra hnoK4
  obtain ⟨a, b, c, hab, hac, hbc, nab, nac, nbc⟩ := ramsey_4_3 hsym hirr hnoK4
  have nba := (hsym b a).trans nab
  have nca := (hsym c a).trans nac
  have ncb := (hsym c b).trans nbc
  let I : Finset (Fin 9) := {a, b, c}
  have hI3 : I.card = 3 := by simp [I, hab, hac, hbc]
  let R : Finset (Fin 9) := Finset.univ \ I
  have hR6 : R.card = 6 := by
    have h : R.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_fin, hI3] at h; omega
  let eR : Fin 6 ≃ R := (R.equivFin.trans (finCongr hR6)).symm
  let g : Fin 6 → Fin 6 → Bool := fun i j => adj (eR i).1 (eR j).1
  have hg_sym : ∀ i j, g i j = g j i := fun i j => hsym _ _
  have hg_irr : ∀ i, g i i = false := fun i => hirr _
  have hg_noK4 : ¬ ∃ f : Fin 4 → Fin 6, ∀ i j, i ≠ j → g (f i) (f j) = true := by
    rintro ⟨f, hf⟩; exact hnoK4 ⟨fun i => (eR (f i)).1, hf⟩
  have hg_not3 : ¬ ∃ col : Fin 6 → Fin 3, ∀ i j, g i j = true → col i ≠ col j := by
    rintro ⟨col, hcol⟩; apply hnot4
    refine ⟨fun v => if hv : v ∈ R then ⟨(col (eR.symm ⟨v, hv⟩)).1, by omega⟩ else 3, fun u v huv => ?_⟩
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · simp only [dif_pos hu, dif_pos hv]
      have hg' : g (eR.symm ⟨u, hu⟩) (eR.symm ⟨v, hv⟩) = true := by
        dsimp only [g]; simp [huv]
      intro hEq
      exact hcol _ _ hg' (Fin.ext (Fin.mk.inj hEq))
    · simp only [dif_pos hu, dif_neg hv]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [dif_neg hu, dif_pos hv]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · exfalso
      have huI : u ∈ I := by
        by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
      have hvI : v ∈ I := by
        by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at huI hvI
      rcases huI with rfl | rfl | rfl <;> rcases hvI with rfl | rfl | rfl
      · rw [hirr] at huv; cases huv
      · rw [nab] at huv; cases huv
      · rw [nac] at huv; cases huv
      · rw [hsym, nab] at huv; cases huv
      · rw [hirr] at huv; cases huv
      · rw [nbc] at huv; cases huv
      · rw [hsym, nac] at huv; cases huv
      · rw [hsym, nbc] at huv; cases huv
      · rw [hirr] at huv; cases huv
  obtain ⟨u0, hu0⟩ := six_vertex_K4_free_not3col_has_univ hg_sym hg_irr hg_noK4 hg_not3
  let u : Fin 9 := (eR u0).1
  have huR : u ∈ R := (eR u0).2
  let C : Finset (Fin 9) := R.erase u
  have hC5 : C.card = 5 := by rw [Finset.card_erase_of_mem huR, hR6]
  have hu_adj_C : ∀ w ∈ C, adj u w = true := fun w hw => by
    have hwR : w ∈ R := Finset.mem_of_mem_erase hw
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hne : eR.symm ⟨w, hwR⟩ ≠ u0 := fun h => hwu (by
      have := congrArg (fun z => (eR z).1) h; simpa [u] using this)
    have h := hu0 (eR.symm ⟨w, hwR⟩) hne
    simpa [g, u] using h
  -- C is K_3-free (else K_4 with u!)
  have hC_noK3 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      x ≠ y → x ≠ z → y ≠ z → adj x y = true → adj x z = true → adj y z = true → False := by
    intro x hx y hy z hz hxy hxz hyz exy exz eyz
    apply hnoK4
    exact ⟨![u, x, y, z], pair4 hsym (hu_adj_C x hx) (hu_adj_C y hy) (hu_adj_C z hz) exy exz eyz⟩
  -- C is not 2-colorable (else g is 3-colorable!)
  have hC_not2 : ¬ ∃ c2 : Fin 9 → Fin 2, ∀ x ∈ C, ∀ y ∈ C, adj x y = true → c2 x ≠ c2 y := by
    rintro ⟨c2, hc2⟩; apply hg_not3
    refine ⟨fun i => if i = u0 then 2 else ⟨(c2 (eR i).1).1, by omega⟩, fun i j hij => ?_⟩
    by_cases hi : i = u0 <;> by_cases hj : j = u0
    · rw [hi, hj, hg_irr] at hij; cases hij
    · simp only [if_pos hi, if_neg hj]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [if_neg hi, if_pos hj]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [if_neg hi, if_neg hj]
      have hiC : (eR i).1 ∈ C := Finset.mem_erase.mpr ⟨fun h => hi (eR.injective (Subtype.ext h)), (eR i).2⟩
      have hjC : (eR j).1 ∈ C := Finset.mem_erase.mpr ⟨fun h => hj (eR.injective (Subtype.ext h)), (eR j).2⟩
      intro h; exact hc2 _ hiC _ hjC hij (Fin.ext (Fin.mk.inj h))
  -- C has no I_3 (else K_3-free forces 2-colorable!)
  have hC_noI3 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      x ≠ y → x ≠ z → y ≠ z → adj x y = false → adj x z = false → adj y z = false → False := by
    intro x hx y hy z hz hxy hxz hyz nxy nxz nyz
    have nyx := (hsym y x).trans nxy
    have nzx := (hsym z x).trans nxz
    have nzy := (hsym z y).trans nyz
    let J : Finset (Fin 9) := {x, y, z}
    have hJC : J ⊆ C := by
      intro w hw; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hJ3 : J.card = 3 := by simp [J, hxy, hxz, hyz]
    have hrem2 : (C \ J).card = 2 := by
      have h := Finset.card_sdiff_add_card_eq_card hJC; omega
    obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hrem2
    have hpC : p ∈ C := (Finset.mem_sdiff.mp (show p ∈ C \ J by rw [hPeq]; simp)).1
    have hqC : q ∈ C := (Finset.mem_sdiff.mp (show q ∈ C \ J by rw [hPeq]; simp)).1
    have hpnotJ : p ∉ J := (Finset.mem_sdiff.mp (show p ∈ C \ J by rw [hPeq]; simp)).2
    have hqnotJ : q ∉ J := (Finset.mem_sdiff.mp (show q ∈ C \ J by rw [hPeq]; simp)).2
    by_cases epq : adj p q = true
    · -- No w ∈ J is adj to both p and q (else K_3 in C!)
      apply hC_not2
      refine ⟨fun w => if w = p then 0 else if w = q then 1 else if adj w p = true then 1 else 0,
        fun v1 hv1 v2 hv2 he => ?_⟩
      have hmem : ∀ w ∈ C, w = p ∨ w = q ∨ w ∈ J := fun w hw => by
        by_cases hJ : w ∈ J
        · exact Or.inr (Or.inr hJ)
        · have h1 : w ∈ C \ J := Finset.mem_sdiff.mpr ⟨hw, hJ⟩
          rw [hPeq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1
          exacts [Or.inl h1, Or.inr (Or.inl h1)]
      have hJind : ∀ w1 ∈ J, ∀ w2 ∈ J, adj w1 w2 = false := fun w1 hw1 w2 hw2 => by
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl <;>
          simp [hirr, nxy, nxz, nyz, nyx, nzx, nzy]
      have hno_both : ∀ w ∈ J, adj w p = true → adj w q = true → False := fun w hw hwp hwq =>
        hC_noK3 w (hJC hw) p hpC q hqC (fun h => hpnotJ (h ▸ hw)) (fun h => hqnotJ (h ▸ hw)) hpq hwp hwq epq
      rcases hmem v1 hv1 with e1 | e1 | h1J <;> rcases hmem v2 hv2 with e2 | e2 | h2J
      · rw [e1, e2, hirr] at he; cases he
      · rw [e1, e2]; simp [hpq, hpq.symm]
      · have hne1 : v2 ≠ p := fun h => hpnotJ (h ▸ h2J)
        have hne2 : v2 ≠ q := fun h => hqnotJ (h ▸ h2J)
        rw [e1, hsym] at he; rw [e1]; simp [hne1, hne2, he]
      · rw [e1, e2]; simp [hpq, hpq.symm]
      · rw [e1, e2, hirr] at he; cases he
      · have hne1 : v2 ≠ p := fun h => hpnotJ (h ▸ h2J)
        have hne2 : v2 ≠ q := fun h => hqnotJ (h ▸ h2J)
        rw [e1, hsym] at he
        have hnp : adj v2 p = false := by
          cases h' : adj v2 p
          · rfl
          · exact False.elim (hno_both v2 h2J h' he)
        rw [e1]; simp [hpq.symm, hne1, hne2, hnp]
      · have hne1 : v1 ≠ p := fun h => hpnotJ (h ▸ h1J)
        have hne2 : v1 ≠ q := fun h => hqnotJ (h ▸ h1J)
        rw [e2] at he; rw [e2]; simp [hne1, hne2, he]
      · have hne1 : v1 ≠ p := fun h => hpnotJ (h ▸ h1J)
        have hne2 : v1 ≠ q := fun h => hqnotJ (h ▸ h1J)
        rw [e2] at he
        have hnp : adj v1 p = false := by
          cases h' : adj v1 p
          · rfl
          · exact False.elim (hno_both v1 h1J h' he)
        rw [e2]; simp [hpq.symm, hne1, hne2, hnp]
      · rw [hJind v1 h1J v2 h2J] at he; cases he
    · -- p, q non-adj -> 2-colorable (J -> 0, {p, q} -> 1)!
      apply hC_not2
      refine ⟨fun w => if w ∈ J then 0 else 1, fun v1 hv1 v2 hv2 he => ?_⟩
      by_cases h1 : v1 ∈ J <;> by_cases h2 : v2 ∈ J
      · exfalso; simp only [J, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
          simp [hirr, nxy, nxz, nyz, nyx, nzx, nzy] at he
      · simp [if_pos h1, if_neg h2]
      · simp [if_neg h1, if_pos h2]
      · exfalso
        have h1' : v1 ∈ ({p, q} : Finset (Fin 9)) := hPeq ▸ Finset.mem_sdiff.mpr ⟨hv1, h1⟩
        have h2' : v2 ∈ ({p, q} : Finset (Fin 9)) := hPeq ▸ Finset.mem_sdiff.mpr ⟨hv2, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
        rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
        · rw [hirr] at he; cases he
        · exact epq he
        · rw [hsym] at he; exact epq he
        · rw [hirr] at he; cases he
  -- No x ∈ I is adjacent to u!
  have hI_not_u : ∀ x ∈ I, adj x u = false := by
    intro x hx
    cases hxu : adj x u
    · rfl
    · exfalso
      -- x has >= 4 neighbors in univ, none in I, so >= 3 in C!
      have hsub : Finset.univ.filter (fun y => adj x y = true) ⊆ insert u (C.filter (fun y => adj x y = true)) := by
        intro y hy
        have hxy := (Finset.mem_filter.mp hy).2
        by_cases hyu : y = u
        · rw [hyu]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyu, ?_⟩, hxy⟩)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => ?_⟩
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hyI
          rcases hx with rfl | rfl | rfl <;> rcases hyI with rfl | rfl | rfl <;>
            simp [hirr, nab, nac, nbc, nba, nca, ncb] at hxy
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le u (C.filter (fun y => adj x y = true))
      have h4 := hdeg4 x
      have h3 : 3 ≤ (C.filter (fun y => adj x y = true)).card := by omega
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := exists_three_of_card_ge_three h3
      have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq; have hr' := Finset.mem_filter.mp hr
      by_cases epq : adj p q = true
      · exact hnoK4 ⟨![x, u, p, q], pair4 hsym hxu hp'.2 hq'.2 (hu_adj_C p hp'.1) (hu_adj_C q hq'.1) epq⟩
      by_cases epr : adj p r = true
      · exact hnoK4 ⟨![x, u, p, r], pair4 hsym hxu hp'.2 hr'.2 (hu_adj_C p hp'.1) (hu_adj_C r hr'.1) epr⟩
      by_cases eqr : adj q r = true
      · exact hnoK4 ⟨![x, u, q, r], pair4 hsym hxu hq'.2 hr'.2 (hu_adj_C q hq'.1) (hu_adj_C r hr'.1) eqr⟩
      · exact hC_noI3 p hp'.1 q hq'.1 r hr'.1 hpq hpr hqr
          (Bool.eq_false_iff.mpr epq) (Bool.eq_false_iff.mpr epr) (Bool.eq_false_iff.mpr eqr)
  -- Finally: 3-color C with {1,2,3} and color I ∪ {u} with 0 -> 4-coloring of G!
  -- Since C has card 5 and is K_3-free, C has a non-edge (p1, p2)
  have hC_ne1 : ∃ p1 ∈ C, ∃ p2 ∈ C, p1 ≠ p2 ∧ adj p1 p2 = false := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ C.card)
    by_cases h1 : adj x y = false; · exact ⟨x, hx, y, hy, hxy, h1⟩
    by_cases h2 : adj x z = false; · exact ⟨x, hx, z, hz, hxz, h2⟩
    by_cases h3 : adj y z = false; · exact ⟨y, hy, z, hz, hyz, h3⟩
    exact False.elim (hC_noK3 x hx y hy z hz hxy hxz hyz
      (by simpa using h1) (by simpa using h2) (by simpa using h3))
  obtain ⟨p1, hp1, p2, hp2, hp12, hnp12⟩ := hC_ne1
  have hnp21 := (hsym p2 p1).trans hnp12
  let C3 : Finset (Fin 9) := C \ {p1, p2}
  have hC3_card : C3.card = 3 := by
    have hsub : ({p1, p2} : Finset (Fin 9)) ⊆ C := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h : C3.card + _ = _ := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hp12, hC5] at h; omega
  obtain ⟨q1, q2, q3, hq12, hq13, hq23, hC3eq⟩ := Finset.card_eq_three.mp hC3_card
  have hC3_ne : ∃ r1 r2 r3 : Fin 9, ({r1, r2, r3} : Finset (Fin 9)) = C3 ∧ adj r1 r2 = false := by
    have hq1C : q1 ∈ C := (Finset.mem_sdiff.mp (show q1 ∈ C3 by rw [hC3eq]; simp)).1
    have hq2C : q2 ∈ C := (Finset.mem_sdiff.mp (show q2 ∈ C3 by rw [hC3eq]; simp)).1
    have hq3C : q3 ∈ C := (Finset.mem_sdiff.mp (show q3 ∈ C3 by rw [hC3eq]; simp)).1
    by_cases h1 : adj q1 q2 = false; · exact ⟨q1, q2, q3, hC3eq.symm, h1⟩
    by_cases h2 : adj q1 q3 = false; · exact ⟨q1, q3, q2, by rw [hC3eq]; clear * -; ext w; simp; tauto, h2⟩
    by_cases h3 : adj q2 q3 = false; · exact ⟨q2, q3, q1, by rw [hC3eq]; clear * -; ext w; simp; tauto, h3⟩
    exact False.elim (hC_noK3 q1 hq1C q2 hq2C q3 hq3C hq12 hq13 hq23
      (by simpa using h1) (by simpa using h2) (by simpa using h3))
  obtain ⟨r1, r2, r3, hC3r, hnr12⟩ := hC3_ne
  have hnr21 := (hsym r2 r1).trans hnr12
  apply hnot4
  refine ⟨fun w => if w ∈ I ∨ w = u then 0 else if w = p1 ∨ w = p2 then 1 else if w = r1 ∨ w = r2 then 2 else 3,
    fun x y hxy => ?_⟩
  have hpart : ∀ w : Fin 9, (w ∈ I ∨ w = u) ∨ (w = p1 ∨ w = p2) ∨ (w = r1 ∨ w = r2) ∨ w = r3 := by
    intro w
    by_cases hIu : w ∈ I ∨ w = u; · exact Or.inl hIu
    push Not at hIu
    have hwC : w ∈ C := Finset.mem_erase.mpr ⟨hIu.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hIu.1⟩⟩
    by_cases hp : w = p1 ∨ w = p2; · exact Or.inr (Or.inl hp)
    have hw3 : w ∈ C3 := Finset.mem_sdiff.mpr ⟨hwC, by simp [hp]⟩
    rw [← hC3r] at hw3; simp only [Finset.mem_insert, Finset.mem_singleton] at hw3; clear * - hw3; tauto
  have hdisj_r3 : r3 ∉ I ∧ r3 ≠ u ∧ r3 ≠ p1 ∧ r3 ≠ p2 := by
    have hr3 : r3 ∈ C3 := hC3r ▸ by simp
    have h1 := Finset.mem_sdiff.mp hr3
    have h2 := Finset.mem_erase.mp h1.1
    have h3 := Finset.mem_sdiff.mp h2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    exact ⟨h3.2, h2.1, h1.2.1, h1.2.2⟩
  by_cases hx0 : x ∈ I ∨ x = u <;> by_cases hy0 : y ∈ I ∨ y = u
  · exfalso
    rcases hx0 with hxI | rfl <;> rcases hy0 with hyI | rfl
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hxI hyI
      rcases hxI with rfl | rfl | rfl <;> rcases hyI with rfl | rfl | rfl <;>
        simp [hirr, nab, nac, nbc, nba, nca, ncb] at hxy
    · rw [hI_not_u x hxI] at hxy; cases hxy
    · rw [hsym, hI_not_u y hyI] at hxy; cases hxy
    · rw [hirr] at hxy; cases hxy
  · simp only [if_pos hx0, if_neg hy0]; split_ifs <;> decide
  · simp only [if_neg hx0, if_pos hy0]; split_ifs <;> decide
  · simp only [if_neg hx0, if_neg hy0]
    by_cases hx1 : x = p1 ∨ x = p2 <;> by_cases hy1 : y = p1 ∨ y = p2
    · exfalso; rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;>
        simp [hirr, hnp12, hnp21] at hxy
    · simp only [if_pos hx1, if_neg hy1]; split_ifs <;> decide
    · simp only [if_neg hx1, if_pos hy1]; split_ifs <;> decide
    · simp only [if_neg hx1, if_neg hy1]
      by_cases hx2 : x = r1 ∨ x = r2 <;> by_cases hy2 : y = r1 ∨ y = r2
      · exfalso; rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl <;>
          simp [hirr, hnr12, hnr21] at hxy
      · simp only [if_pos hx2, if_neg hy2]; decide
      · simp only [if_neg hx2, if_pos hy2]; decide
      · exfalso
        have hxr3 : x = r3 := by
          rcases hpart x with h|h|h|h
          exacts [absurd h hx0, absurd h hx1, absurd h hx2, h]
        have hyr3 : y = r3 := by
          rcases hpart y with h|h|h|h
          exacts [absurd h hy0, absurd h hy1, absurd h hy2, h]
        rw [hxr3, hyr3, hirr] at hxy; cases hxy

-- =========================================================================
-- PART 3: PURE-BOOL KERNEL CHECKER FOR TF5 GROUPING & TF7 CASES
-- =========================================================================

-- 4-bit mask decoding via pure pattern match (ZERO bitwise ops!)
private def bit0 : Nat → Bool
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 => true | _ => false
private def bit1 : Nat → Bool
  | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 => true | _ => false
private def bit2 : Nat → Bool
  | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 => true | _ => false
private def bit3 : Nat → Bool
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => true | _ => false

private def hasBit (m : Nat) : Nat → Bool
  | 0 => bit0 m | 1 => bit1 m | 2 => bit2 m | _ => bit3 m

private def addBit (k m : Nat) : Nat :=
  match k with
  | 0 => if bit0 m then m else m + 1
  | 1 => if bit1 m then m else m + 2
  | 2 => if bit2 m then m else m + 4
  | _ => if bit3 m then m else m + 8

private def isPow2_4 : Nat → Bool
  | 1 | 2 | 4 | 8 => true | _ => false

private def pop4 (m : Nat) : Nat :=
  (if bit0 m then 1 else 0) + (if bit1 m then 1 else 0) +
  (if bit2 m then 1 else 0) + (if bit3 m then 1 else 0)

private def masks1 : List Nat := [1, 2, 4, 8]
private def masks2 : List Nat := [1, 2, 4, 8, 3, 5, 6, 9, 10, 12]
private def masks3 : List Nat := [1, 2, 4, 8, 3, 5, 6, 9, 10, 12, 7, 11, 13, 14]
private def masks4 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

-- TF7 edge predicate on Fin 5 (vertices 0..4 correspond to 4..8 in Fin 9)
-- k=0: K1_4, k=1: P3_K2, k=2: S3_e, k=3: P5, k=4: K23_e, k=5: K23, k=6: C5
private def tf7Adj (k u v : Nat) : Bool :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  if u == v then false
  else match k with
  | 0 => b == 4
  | 1 => (a == 0 && b == 1) || (a == 2 && b == 4) || (a == 3 && b == 4)
  | 2 => (a == 0 && b == 4) || (a == 1 && b == 4) || (a == 2 && b == 3) || (a == 3 && b == 4)
  | 3 => (a == 0 && b == 2) || (a == 1 && b == 4) || (a == 2 && b == 3) || (a == 3 && b == 4)
  | 4 => (a == 0 && b == 4) || (a == 1 && b == 3) || (a == 1 && b == 4) || (a == 2 && b == 3) || (a == 2 && b == 4)
  | 5 => (a == 0 && b == 3) || (a == 0 && b == 4) || (a == 1 && b == 3) || (a == 1 && b == 4) || (a == 2 && b == 3) || (a == 2 && b == 4)
  | _ => (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) || (a == 0 && b == 4)

-- S_4 permutations (24 entries as 4-tuples)
private def s4Perms : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def applyPerm4 (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
  match i with
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

private def permMask4 (p : Nat × Nat × Nat × Nat) (m : Nat) : Nat :=
  (if hasBit m (applyPerm4 p 0) then 1 else 0) +
  (if hasBit m (applyPerm4 p 1) then 2 else 0) +
  (if hasBit m (applyPerm4 p 2) then 4 else 0) +
  (if hasBit m (applyPerm4 p 3) then 8 else 0)

private def canonPairs22 : List (Nat × Nat) :=
  [(1,1),(1,2),(1,3),(1,6),(3,1),(3,3),(3,4),(3,5),(3,12)]

private def canonPairs12 : List (Nat × Nat) :=
  [(1,1),(1,2),(1,3),(1,6)]

private def canonPairs11 : List (Nat × Nat) :=
  [(1,1),(1,2)]

-- Verify every pair (a, b) with 1 <= pop4 a <= d0, 1 <= pop4 b <= d1 can be mapped by S_4 into canonPairs
private def checkCanon22 : Bool :=
  masks2.all fun a => masks2.all fun b =>
    s4Perms.any fun p => canonPairs22.any fun q => permMask4 p a == q.1 && permMask4 p b == q.2

private def checkCanon12 : Bool :=
  masks1.all fun a => masks2.all fun b =>
    s4Perms.any fun p => canonPairs12.any fun q => permMask4 p a == q.1 && permMask4 p b == q.2

private def checkCanon11 : Bool :=
  masks1.all fun a => masks1.all fun b =>
    s4Perms.any fun p => canonPairs11.any fun q => permMask4 p a == q.1 && permMask4 p b == q.2

private theorem canon22_ok : checkCanon22 = true := by decide +kernel
private theorem canon12_ok : checkCanon12 = true := by decide +kernel
private theorem canon11_ok : checkCanon11 = true := by decide +kernel

-- TF5 classification via 10-bit code (0..1023)
private def tf5Bit (code idx : Nat) : Bool := (code / (2 ^ idx)) % 2 == 1

private def tf5AdjOfCode (code u v : Nat) : Bool :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  if u == v then false
  else match a, b with
  | 0, 1 => tf5Bit code 0 | 0, 2 => tf5Bit code 1 | 0, 3 => tf5Bit code 2 | 0, 4 => tf5Bit code 3
  | 1, 2 => tf5Bit code 4 | 1, 3 => tf5Bit code 5 | 1, 4 => tf5Bit code 6
  | 2, 3 => tf5Bit code 7 | 2, 4 => tf5Bit code 8 | 3, 4 => tf5Bit code 9
  | _, _ => false

private def isTF5Valid (code : Nat) : Bool :=
  let e := tf5AdjOfCode code
  let noTri :=
    !(e 0 1 && e 0 2 && e 1 2) && !(e 0 1 && e 0 3 && e 1 3) && !(e 0 1 && e 0 4 && e 1 4) &&
    !(e 0 2 && e 0 3 && e 2 3) && !(e 0 2 && e 0 4 && e 2 4) && !(e 0 3 && e 0 4 && e 3 4) &&
    !(e 1 2 && e 1 3 && e 2 3) && !(e 1 2 && e 1 4 && e 2 4) && !(e 1 3 && e 1 4 && e 3 4) &&
    !(e 2 3 && e 2 4 && e 3 4)
  let deg1 :=
    (e 0 1 || e 0 2 || e 0 3 || e 0 4) &&
    (e 1 0 || e 1 2 || e 1 3 || e 1 4) &&
    (e 2 0 || e 2 1 || e 2 3 || e 2 4) &&
    (e 3 0 || e 3 1 || e 3 2 || e 3 4) &&
    (e 4 0 || e 4 1 || e 4 2 || e 4 3)
  noTri && deg1

-- Generate all 120 permutations of [0,1,2,3,4]
private def insAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insAll x ys).map (y :: ·)

private def permsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsOf xs).flatMap (insAll x)

private def s5Perms : List (List Nat) := permsOf [0, 1, 2, 3, 4]

private def permMatchesTF7 (code k : Nat) (p : List Nat) : Bool :=
  let f (i : Nat) := p.getD i 0
  let e := tf5AdjOfCode code
  (e (f 0) (f 1) == tf7Adj k 0 1) && (e (f 0) (f 2) == tf7Adj k 0 2) &&
  (e (f 0) (f 3) == tf7Adj k 0 3) && (e (f 0) (f 4) == tf7Adj k 0 4) &&
  (e (f 1) (f 2) == tf7Adj k 1 2) && (e (f 1) (f 3) == tf7Adj k 1 3) &&
  (e (f 1) (f 4) == tf7Adj k 1 4) && (e (f 2) (f 3) == tf7Adj k 2 3) &&
  (e (f 2) (f 4) == tf7Adj k 2 4) && (e (f 3) (f 4) == tf7Adj k 3 4)

private def checkTF5Range (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let code := lo + d
    !isTF5Valid code || [0,1,2,3,4,5,6].any fun k => s5Perms.any (permMatchesTF7 code k)

-- Split 1024 into 4 chunks of 256
private theorem tf5_ok_0 : checkTF5Range 0 256 = true := by decide +kernel
private theorem tf5_ok_1 : checkTF5Range 256 512 = true := by decide +kernel
private theorem tf5_ok_2 : checkTF5Range 512 768 = true := by decide +kernel
private theorem tf5_ok_3 : checkTF5Range 768 1024 = true := by decide +kernel

-- Unified fast 5-vertex list coloring (zero List allocations!)
private def any4 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3

private def listCol5 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool)
    (m0 m1 m2 m3 m4 : Nat) : Bool :=
  any4 fun c0 => hasBit m0 c0 &&
    any4 fun c1 => hasBit m1 c1 && !(e01 && c0 == c1) &&
      any4 fun c2 => hasBit m2 c2 && !(e02 && c0 == c2) && !(e12 && c1 == c2) &&
        any4 fun c3 => hasBit m3 c3 && !(e03 && c0 == c3) && !(e13 && c1 == c3) && !(e23 && c2 == c3) &&
          any4 fun c4 => hasBit m4 c4 && !(e04 && c0 == c4) && !(e14 && c1 == c4) && !(e24 && c2 == c4) && !(e34 && c3 == c4)

private def listColTF7 (k m0 m1 m2 m3 m4 : Nat) : Bool :=
  listCol5 (tf7Adj k 0 1) (tf7Adj k 0 2) (tf7Adj k 0 3) (tf7Adj k 0 4)
    (tf7Adj k 1 2) (tf7Adj k 1 3) (tf7Adj k 1 4) (tf7Adj k 2 3) (tf7Adj k 2 4) (tf7Adj k 3 4)
    m0 m1 m2 m3 m4

private def listColTF7DelR (k m0 m1 m2 m3 m4 r : Nat) : Bool :=
  let e (u v : Nat) := u != r && v != r && tf7Adj k u v
  let m0' := if r == 0 then 1 else m0
  let m1' := if r == 1 then 1 else m1
  let m2' := if r == 2 then 1 else m2
  let m3' := if r == 3 then 1 else m3
  let m4' := if r == 4 then 1 else m4
  listCol5 (e 0 1) (e 0 2) (e 0 3) (e 0 4) (e 1 2) (e 1 3) (e 1 4) (e 2 3) (e 2 4) (e 3 4)
    m0' m1' m2' m3' m4'

private def listColTF7DelK (k m0 m1 m2 m3 m4 j : Nat) : Bool :=
  listColTF7 k (addBit j m0) (addBit j m1) (addBit j m2) (addBit j m3) (addBit j m4)

private def hasBadDelTF7 (k m0 m1 m2 m3 m4 : Nat) : Bool :=
  !listColTF7DelR k m0 m1 m2 m3 m4 0 || !listColTF7DelR k m0 m1 m2 m3 m4 1 ||
  !listColTF7DelR k m0 m1 m2 m3 m4 2 || !listColTF7DelR k m0 m1 m2 m3 m4 3 ||
  !listColTF7DelR k m0 m1 m2 m3 m4 4 ||
  !listColTF7DelK k m0 m1 m2 m3 m4 0 || !listColTF7DelK k m0 m1 m2 m3 m4 1 ||
  !listColTF7DelK k m0 m1 m2 m3 m4 2 || !listColTF7DelK k m0 m1 m2 m3 m4 3

private def getM5 (m0 m1 m2 m3 m4 : Nat) : Nat → Nat
  | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | _ => m4

private def hasK5TF7 (k m0 m1 m2 m3 m4 : Nat) : Bool :=
  let chk (u v : Nat) :=
    tf7Adj k u v && getM5 m0 m1 m2 m3 m4 u == getM5 m0 m1 m2 m3 m4 v && isPow2_4 (getM5 m0 m1 m2 m3 m4 u)
  chk 0 1 || chk 0 2 || chk 0 3 || chk 0 4 ||
  chk 1 2 || chk 1 3 || chk 1 4 || chk 2 3 || chk 2 4 || chk 3 4

private def hasDegLt4K4 (m0 m1 m2 m3 m4 : Nat) : Bool :=
  any4 fun j => hasBit m0 j && hasBit m1 j && hasBit m2 j && hasBit m3 j && hasBit m4 j

private def hasUnivK4 (m0 m1 m2 m3 m4 : Nat) : Bool :=
  any4 fun j => !hasBit m0 j && !hasBit m1 j && !hasBit m2 j && !hasBit m3 j && !hasBit m4 j

private def gAdj (k m0 m1 m2 m3 m4 i j : Nat) : Bool :=
  if i == j then false
  else if i < 4 && j < 4 then true
  else if i < 4 && j >= 4 then !hasBit (getM5 m0 m1 m2 m3 m4 (j - 4)) i
  else if j < 4 && i >= 4 then !hasBit (getM5 m0 m1 m2 m3 m4 (i - 4)) j
  else tf7Adj k (i - 4) (j - 4)

private def k4k3Wits : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(0,1,2,6,3,4,5),(0,1,2,6,3,4,7),(0,1,2,6,3,4,8),(0,1,2,6,3,5,7),
   (0,1,2,7,3,4,5),(0,1,2,7,3,4,8),(0,1,2,8,3,4,5),(0,1,2,8,3,4,7),
   (0,1,3,5,2,4,7),(0,1,3,5,2,4,8),(0,1,3,6,2,4,5),(0,1,3,6,2,4,8),
   (0,1,3,7,2,4,8),(0,1,3,8,2,4,5),(0,1,6,7,2,3,4),(0,1,6,8,2,3,4),
   (0,2,3,5,1,4,6),(0,2,3,5,1,4,7),(0,2,3,5,1,4,8),(0,2,3,7,1,4,8),
   (0,2,3,8,1,5,6),(0,2,5,7,1,3,4),(0,2,5,8,1,3,4),(0,2,6,7,1,3,4),
   (0,3,5,7,1,2,4),(1,2,3,4,0,5,7),(1,2,3,4,0,5,8),(1,2,3,4,0,6,7),
   (1,2,3,5,0,7,8)]

private def checkK4K3Wit (adj : Nat → Nat → Bool) (w : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d, x, y, z) := w
  a < 9 && b < 9 && c < 9 && d < 9 && x < 9 && y < 9 && z < 9 &&
  a != x && a != y && a != z && b != x && b != y && b != z &&
  c != x && c != y && c != z && d != x && d != y && d != z &&
  adj a b && adj a c && adj a d && adj b c && adj b d && adj c d &&
  adj x y && adj x z && adj y z

private def q9Edges : List (Nat × Nat) :=
  [(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)]

private def q9NonEdges : List (Nat × Nat) :=
  [(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)]

private def checkPermMK4 (adj : Nat → Nat → Bool) (p : List Nat) : Bool :=
  let v (i : Nat) := p.getD i 0
  ([0,1,2,3,4,5,6,7,8].all fun i =>
    v i < 9 && [0,1,2,3,4,5,6,7,8].all fun j => i == j || v i != v j) &&
  ([1,2,3,4].all fun i => [1,2,3,4].all fun j => i == j || adj (v i) (v j)) &&
  ([0,1,2,3].all fun i => adj (v 0) (v (i + 5)) && !adj (v 0) (v (i + 1))) &&
  ([0,1,2,3].all fun i => [0,1,2,3].all fun j =>
    if i == j then !adj (v (i + 5)) (v (j + 1)) else adj (v (i + 5)) (v (j + 1)))

private def checkPermQ9 (adj : Nat → Nat → Bool) (p : List Nat) : Bool :=
  let v (i : Nat) := p.getD i 0
  ([0,1,2,3,4,5,6,7,8].all fun i =>
    v i < 9 && [0,1,2,3,4,5,6,7,8].all fun j => i == j || v i != v j) &&
  (q9Edges.all fun (a, b) => adj (v a) (v b)) &&
  (q9NonEdges.all fun (a, b) => !adj (v a) (v b))

private def mk4Perms : List (List Nat) :=
  [[8, 0, 1, 2, 3, 4, 5, 6, 7],
   [8, 0, 1, 2, 3, 4, 5, 7, 6],
   [8, 1, 2, 3, 7, 4, 5, 6, 0]]

private def q9Perms : List (List Nat) :=
  [[6, 4, 2, 3, 5, 0, 7, 8, 1],
   [5, 4, 1, 2, 6, 0, 7, 8, 3],
   [8, 0, 2, 3, 7, 4, 5, 6, 1],
   [8, 0, 1, 3, 7, 4, 5, 6, 2],
   [4, 5, 0, 1, 6, 2, 7, 8, 3],
   [8, 2, 1, 3, 7, 5, 4, 6, 0],
   [8, 2, 0, 3, 7, 5, 4, 6, 1],
   [8, 3, 1, 2, 7, 6, 4, 5, 0]]

private def checkTuple (k m0 m1 m2 m3 m4 : Nat) : Bool :=
  hasK5TF7 k m0 m1 m2 m3 m4 ||
  listColTF7 k m0 m1 m2 m3 m4 ||
  hasDegLt4K4 m0 m1 m2 m3 m4 ||
  hasBadDelTF7 k m0 m1 m2 m3 m4 ||
  hasUnivK4 m0 m1 m2 m3 m4 ||
  k4k3Wits.any (checkK4K3Wit (gAdj k m0 m1 m2 m3 m4)) ||
  mk4Perms.any (checkPermMK4 (gAdj k m0 m1 m2 m3 m4)) ||
  q9Perms.any (checkPermQ9 (gAdj k m0 m1 m2 m3 m4))

private def checkBlock (k m0 m1 : Nat) (l2 l3 l4 : List Nat) (sort34 : Bool) : Bool :=
  l2.all fun m2 =>
    l3.all fun m3 =>
      l4.all fun m4 =>
        if sort34 && m3 > m4 then true
        else checkTuple k m0 m1 m2 m3 m4

-- Independent small kernel-checked chunks (<= 1400 tuples each!)
private theorem chk_k0 :
    canonPairs11.all (fun q => checkBlock 0 q.1 q.2 masks1 masks1 masks4 false) = true := by decide +kernel

private theorem chk_k1 :
    canonPairs11.all (fun q => checkBlock 1 q.1 q.2 masks1 masks1 masks2 false) = true := by decide +kernel

private theorem chk_k2 :
    canonPairs11.all (fun q => checkBlock 2 q.1 q.2 masks1 masks2 masks3 false) = true := by decide +kernel

private theorem chk_k3_1 : checkBlock 3 1 1 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k3_2 : checkBlock 3 1 2 masks2 masks2 masks2 false = true := by decide +kernel

private theorem chk_k4_1 : checkBlock 4 1 1 masks2 masks2 masks3 false = true := by decide +kernel
private theorem chk_k4_2 : checkBlock 4 1 2 masks2 masks2 masks3 false = true := by decide +kernel
private theorem chk_k4_3 : checkBlock 4 1 3 masks2 masks2 masks3 false = true := by decide +kernel
private theorem chk_k4_4 : checkBlock 4 1 6 masks2 masks2 masks3 false = true := by decide +kernel

private theorem chk_k5_1 : checkBlock 5 1 1 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_2 : checkBlock 5 1 2 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_3 : checkBlock 5 1 3 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_4 : checkBlock 5 1 6 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_5 : checkBlock 5 3 1 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_6 : checkBlock 5 3 3 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_7 : checkBlock 5 3 4 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_8 : checkBlock 5 3 5 masks2 masks3 masks3 true = true := by decide +kernel
private theorem chk_k5_9 : checkBlock 5 3 12 masks2 masks3 masks3 true = true := by decide +kernel

private theorem chk_k6_1 : checkBlock 6 1 1 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_2 : checkBlock 6 1 2 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_3 : checkBlock 6 1 3 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_4 : checkBlock 6 1 6 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_5 : checkBlock 6 3 1 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_6 : checkBlock 6 3 3 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_7 : checkBlock 6 3 4 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_8 : checkBlock 6 3 5 masks2 masks2 masks2 false = true := by decide +kernel
private theorem chk_k6_9 : checkBlock 6 3 12 masks2 masks2 masks2 false = true := by decide +kernel

-- =========================================================================
-- PART 4: SOUNDNESS BRIDGES FROM BOOL CHECKER TO FIN 9 GRAPH HYPOTHESES
-- =========================================================================

private lemma mem_masks_of_pop {m d : Nat} (hm1 : 1 ≤ m) (hm15 : m ≤ 15) (hp : pop4 m ≤ d) :
    (d = 1 → m ∈ masks1) ∧ (d = 2 → m ∈ masks2) ∧ (d = 3 → m ∈ masks3) ∧ (d = 4 → m ∈ masks4) := by
  have h : ∀ n : Fin 16, 1 ≤ n.1 →
      (pop4 n.1 ≤ 1 → n.1 ∈ masks1) ∧ (pop4 n.1 ≤ 2 → n.1 ∈ masks2) ∧
      (pop4 n.1 ≤ 3 → n.1 ∈ masks3) ∧ (pop4 n.1 ≤ 4 → n.1 ∈ masks4) := by decide +kernel
  have h' := h ⟨m, by omega⟩ hm1
  refine ⟨fun h1 => h'.1 (by subst h1; exact hp), fun h2 => h'.2.1 (by subst h2; exact hp),
          fun h3 => h'.2.2.1 (by subst h3; exact hp), fun h4 => h'.2.2.2 (by subst h4; exact hp)⟩

private lemma hasBit_addBit_lt {j m c : Nat} (hj : j < 4) (hm : m < 16) (hc : c < 4) :
    hasBit (addBit j m) c = true ↔ (c = j ∨ hasBit m c = true) := by
  have h : ∀ j' c' : Fin 4, ∀ m' : Fin 16,
      (hasBit (addBit j'.1 m'.1) c'.1 = true) ↔ (c'.1 = j'.1 ∨ hasBit m'.1 c'.1 = true) := by decide +kernel
  exact h ⟨j, hj⟩ ⟨c, hc⟩ ⟨m, hm⟩

private lemma any4_eq_true (f : Nat → Bool) :
    any4 f = true ↔ ∃ c : Fin 4, f c.1 = true := by
  constructor
  · intro h; simp only [any4, Bool.or_eq_true] at h
    rcases h with ((h0 | h1) | h2) | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · rintro ⟨c, hc⟩; fin_cases c <;> simp [any4, hc]

private lemma edge_or {e : Bool} {a b : Fin 4} (h : e = true → a ≠ b) : e = false ∨ a.1 ≠ b.1 := by
  cases e
  · exact Or.inl rfl
  · exact Or.inr (fun h' => h rfl (Fin.ext h'))

private lemma listCol5_iff (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool)
    (m0 m1 m2 m3 m4 : Nat) :
    listCol5 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 m0 m1 m2 m3 m4 = true ↔
    ∃ c0 c1 c2 c3 c4 : Fin 4,
      hasBit m0 c0.1 = true ∧ hasBit m1 c1.1 = true ∧ hasBit m2 c2.1 = true ∧
      hasBit m3 c3.1 = true ∧ hasBit m4 c4.1 = true ∧
      (e01 = true → c0 ≠ c1) ∧ (e02 = true → c0 ≠ c2) ∧ (e03 = true → c0 ≠ c3) ∧
      (e04 = true → c0 ≠ c4) ∧ (e12 = true → c1 ≠ c2) ∧ (e13 = true → c1 ≠ c3) ∧
      (e14 = true → c1 ≠ c4) ∧ (e23 = true → c2 ≠ c3) ∧ (e24 = true → c2 ≠ c4) ∧
      (e34 = true → c3 ≠ c4) := by
  unfold listCol5
  simp only [any4_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c0, h0, c1, ⟨h1, h01⟩, c2, ⟨⟨h2, h02⟩, h12⟩, c3, ⟨⟨⟨h3, h03⟩, h13⟩, h23⟩,
      c4, ⟨⟨⟨⟨h4, h04⟩, h14⟩, h24⟩, h34⟩⟩
    refine ⟨c0, c1, c2, c3, c4, h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro he hEq; simp_all [Fin.ext_iff])
  · rintro ⟨c0, c1, c2, c3, c4, h0, h1, h2, h3, h4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    exact ⟨c0, h0, c1, ⟨h1, edge_or h01⟩, c2, ⟨⟨h2, edge_or h02⟩, edge_or h12⟩,
      c3, ⟨⟨⟨h3, edge_or h03⟩, edge_or h13⟩, edge_or h23⟩,
      c4, ⟨⟨⟨⟨h4, edge_or h04⟩, edge_or h14⟩, edge_or h24⟩, edge_or h34⟩⟩

private lemma perm4_bijective (p : Nat × Nat × Nat × Nat) (hp : p ∈ s4Perms) :
    ∃ σ : Fin 4 ≃ Fin 4, ∀ i : Fin 4, (σ i).1 = applyPerm4 p i.1 := by
  have hok : ∀ p' ∈ s4Perms,
      ([0,1,2,3].all fun i => applyPerm4 p' i < 4) ∧
      ([0,1,2,3].all fun i => [0,1,2,3].all fun j => i == j || applyPerm4 p' i != applyPerm4 p' j) := by
    decide +kernel
  have ⟨hlt, hinj⟩ := hok p hp
  have hlt' : ∀ i : Fin 4, applyPerm4 p i.1 < 4 := fun i => by
    have h1 := List.all_eq_true.mp hlt i.1 (by fin_cases i <;> decide)
    exact decide_eq_true_eq.mp h1
  let f : Fin 4 → Fin 4 := fun i => ⟨applyPerm4 p i.1, hlt' i⟩
  have hf_inj : Function.Injective f := fun i j h => by
    by_contra hne
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinj i.1 (by fin_cases i <;> decide))
      j.1 (by fin_cases j <;> decide)
    have hval : applyPerm4 p i.1 = applyPerm4 p j.1 := congrArg Fin.val h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    rcases h1 with h1 | h1
    · exact hne (Fin.ext h1)
    · exact h1 hval
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), fun _ => rfl⟩

private lemma perm5_bijective (p : List Nat) (hp : p ∈ s5Perms) :
    ∃ σ : Fin 5 ≃ Fin 5, ∀ i : Fin 5, (σ i).1 = p.getD i.1 0 := by
  have hok : s5Perms.all (fun p' =>
      ([0,1,2,3,4].all fun i => p'.getD i 0 < 5) &&
      ([0,1,2,3,4].all fun i => [0,1,2,3,4].all fun j => i == j || p'.getD i 0 != p'.getD j 0)) = true := by
    decide +kernel
  have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hok p hp)
  have hlt' : ∀ i : Fin 5, p.getD i.1 0 < 5 := fun i =>
    decide_eq_true_eq.mp (List.all_eq_true.mp h1.1 i.1 (by fin_cases i <;> decide))
  let f : Fin 5 → Fin 5 := fun i => ⟨p.getD i.1 0, hlt' i⟩
  have hf_inj : Function.Injective f := fun i j h => by
    by_contra hne
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1.2 i.1 (by fin_cases i <;> decide))
      j.1 (by fin_cases j <;> decide)
    have hval : p.getD i.1 0 = p.getD j.1 0 := congrArg Fin.val h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with h2 | h2
    · exact hne (Fin.ext h2)
    · exact h2 hval
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), fun _ => rfl⟩

private lemma mask_encode_spec (f : Fin 4 → Bool) :
    let m := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) + (if f 3 then 8 else 0)
    m < 16 ∧ (∀ i : Fin 4, hasBit m i.1 = f i) ∧
    pop4 m = (Finset.univ.filter (fun i : Fin 4 => f i = true)).card := by
  dsimp only
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
  refine ⟨by decide, fun i => by fin_cases i <;> simp [hasBit, bit0, bit1, bit2, bit3, h0, h1, h2, h3], ?_⟩
  all_goals
    have hcard : (Finset.univ.filter (fun i : Fin 4 => f i = true)).card =
        (if f 0 = true then 1 else 0) + (if f 1 = true then 1 else 0) +
        (if f 2 = true then 1 else 0) + (if f 3 = true then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hcard, h0, h1, h2, h3]; decide

private lemma tf5_bits : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool),
      let n := (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) +
        (if x3 then 8 else 0) + (if x4 then 16 else 0) + (if x5 then 32 else 0) +
        (if x6 then 64 else 0) + (if x7 then 128 else 0) + (if x8 then 256 else 0) +
        (if x9 then 512 else 0)
      ∀ i j : Fin 5, tf5AdjOfCode n i.1 j.1 =
        ((![![false, x0, x1, x2, x3], ![x0, false, x4, x5, x6], ![x1, x4, false, x7, x8],
          ![x2, x5, x7, false, x9], ![x3, x6, x8, x9, false]] : Fin 5 → Fin 5 → Bool) i j) := by
    decide +kernel

set_option maxHeartbeats 1000000 in
private lemma tf5_encode_spec (rAdj : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ i j, rAdj i j = rAdj j i) (hirr : ∀ i, rAdj i i = false) :
    let code :=
      (if rAdj 0 1 then 1 else 0) + (if rAdj 0 2 then 2 else 0) + (if rAdj 0 3 then 4 else 0) +
      (if rAdj 0 4 then 8 else 0) + (if rAdj 1 2 then 16 else 0) + (if rAdj 1 3 then 32 else 0) +
      (if rAdj 1 4 then 64 else 0) + (if rAdj 2 3 then 128 else 0) + (if rAdj 2 4 then 256 else 0) +
      (if rAdj 3 4 then 512 else 0)
    code < 1024 ∧ ∀ i j : Fin 5, tf5AdjOfCode code i.1 j.1 = rAdj i j := by
  dsimp only
  set b0 := rAdj 0 1; set b1 := rAdj 0 2; set b2 := rAdj 0 3; set b3 := rAdj 0 4
  set b4 := rAdj 1 2; set b5 := rAdj 1 3; set b6 := rAdj 1 4
  set b7 := rAdj 2 3; set b8 := rAdj 2 4; set b9 := rAdj 3 4
  let c := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
    (if b9 then 512 else 0)
  have hlt : c < 1024 := by
    dsimp only [c]; split_ifs <;> omega
  refine ⟨hlt, fun i j => ?_⟩
  refine (tf5_bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 i j).trans ?_
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exact (hirr _).symm
    | exact hsym _ _

-- Helper: extend any injection on Fin 4 \ {j} into Fin 4 to an Equiv.Perm (Fin 4)
private lemma exists_perm4_match_compl (j : Fin 4) (c : Fin 4 → Fin 4)
    (hinj : ∀ a b : Fin 4, a ≠ j → b ≠ j → a ≠ b → c a ≠ c b) :
    ∃ σ : Fin 4 ≃ Fin 4, ∀ a : Fin 4, a ≠ j → σ (c a) = a := by
  let S : Finset (Fin 4) := Finset.univ.erase j
  let T : Finset (Fin 4) := S.image c
  have hcardT : T.card = 3 := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => by
      by_contra hne; exact hinj a b (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hne h)]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hlt : T.card < (Finset.univ : Finset (Fin 4)).card := by simp [hcardT]
  obtain ⟨y0, -, hy0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let f : Fin 4 → Fin 4 := fun a => if a = j then y0 else c a
  have hf_inj : Function.Injective f := fun a b h => by
    dsimp only [f] at h
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]
    · simp only [if_pos ha, if_neg hb] at h
      exact False.elim (hy0 (h ▸ Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)))
    · simp only [if_neg ha, if_pos hb] at h
      exact False.elim (hy0 (h.symm ▸ Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)))
    · simp only [if_neg ha, if_neg hb] at h
      by_contra hne; exact hinj a b ha hb hne h
  let τ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨τ.symm, fun a ha => ?_⟩
  have h1 : τ a = c a := by simp [τ, f, ha]
  rw [← h1, Equiv.symm_apply_apply]

-- Master soundness theorem: given a normalized graph matching (k, m0..m4), checkTuple = true gives False!
private lemma gAdj_KK {k m0 m1 m2 m3 m4 i j : Nat} (hij : i ≠ j) (hi : i < 4) (hj : j < 4) :
    gAdj k m0 m1 m2 m3 m4 i j = true := by
  simp [gAdj, hij, hi, hj]

private lemma gAdj_KR {k m0 m1 m2 m3 m4 i j : Nat} (hi : i < 4) (hj : ¬ j < 4) :
    gAdj k m0 m1 m2 m3 m4 i j = !hasBit (getM5 m0 m1 m2 m3 m4 (j - 4)) i := by
  have h1 : i ≠ j := by omega
  have h2 : 4 ≤ j := by omega
  simp [gAdj, h1, hi, hj, h2]

private lemma gAdj_RK {k m0 m1 m2 m3 m4 i j : Nat} (hi : ¬ i < 4) (hj : j < 4) :
    gAdj k m0 m1 m2 m3 m4 i j = !hasBit (getM5 m0 m1 m2 m3 m4 (i - 4)) j := by
  have h1 : i ≠ j := by omega
  have h2 : 4 ≤ i := by omega
  simp [gAdj, h1, hi, hj, h2]

private lemma tf7Adj_self (k u : Nat) : tf7Adj k u u = false := by
  simp [tf7Adj]

private lemma gAdj_RR {k m0 m1 m2 m3 m4 i j : Nat} (hi : ¬ i < 4) (hj : ¬ j < 4) :
    gAdj k m0 m1 m2 m3 m4 i j = tf7Adj k (i - 4) (j - 4) := by
  by_cases hij : i = j
  · subst hij; rw [tf7Adj_self]; simp [gAdj]
  · simp [gAdj, hij, hi, hj]

private lemma gAdj_KR' {k m0 m1 m2 m3 m4 i v : Nat} (hi : i < 4) :
    gAdj k m0 m1 m2 m3 m4 i (v + 4) = !hasBit (getM5 m0 m1 m2 m3 m4 v) i := by
  rw [gAdj_KR hi (by omega), Nat.add_sub_cancel]

private lemma gAdj_RR' {k m0 m1 m2 m3 m4 u v : Nat} :
    gAdj k m0 m1 m2 m3 m4 (u + 4) (v + 4) = tf7Adj k u v := by
  rw [gAdj_RR (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]

set_option maxHeartbeats 4000000 in
private lemma checkTuple_sound {adj : Fin 9 → Fin 9 → Bool}
    (hnot4 : ¬ ∃ c : Fin 9 → Fin 4, ∀ i j, adj i j = true → c i ≠ c j)
    (hcrit : ∀ del : Fin 9, ∃ c : Fin 9 → Fin 4, ∀ i j, i ≠ del → j ≠ del → adj i j = true → c i ≠ c j)
    (hdeg4 : ∀ i : Fin 9, 4 ≤ (Finset.univ.filter (fun j => adj i j = true)).card)
    (hnoK5 : ¬ ∃ f : Fin 5 → Fin 9, ∀ i j, i ≠ j → adj (f i) (f j) = true)
    (hnojoin : ¬ ∃ P : Fin 9 → Bool, (∃ i, P i = true) ∧ (∃ i, P i = false) ∧
      ∀ i j, P i = true → P j = false → adj i j = true)
    (hnoK4K3 : ¬ ∃ (a : Fin 4 → Fin 9) (b : Fin 3 → Fin 9),
      (∀ i j, i ≠ j → adj (a i) (a j) = true) ∧
      (∀ i j, i ≠ j → adj (b i) (b j) = true) ∧ (∀ i j, a i ≠ b j))
    (hnoMK4 : ¬ ∃ v : Fin 9 → Fin 9, Function.Injective v ∧
      (∀ i j : Fin 4, i ≠ j → adj (v ⟨i.1 + 1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = true) ∧
      (∀ i : Fin 4, adj (v 0) (v ⟨i.1 + 5, by omega⟩) = true ∧ adj (v 0) (v ⟨i.1 + 1, by omega⟩) = false) ∧
      (∀ i j : Fin 4, if i = j then adj (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = false
        else adj (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = true))
    (hnoQ9 : ¬ ∃ v : Fin 9 → Fin 9, Function.Injective v ∧
      (∀ q ∈ ([(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)] : List (Fin 9 × Fin 9)),
        adj (v q.1) (v q.2) = true) ∧
      (∀ q ∈ ([(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)] : List (Fin 9 × Fin 9)),
        adj (v q.1) (v q.2) = false))
    {k m0 m1 m2 m3 m4 : Nat}
    (hm0 : m0 < 16) (hm1 : m1 < 16) (hm2 : m2 < 16) (hm3 : m3 < 16) (hm4 : m4 < 16)
    (hadj : ∀ i j : Fin 9, adj i j = gAdj k m0 m1 m2 m3 m4 i.1 j.1)
    (hchk : checkTuple k m0 m1 m2 m3 m4 = true) : False := by
  have hm_lt : ∀ r : Fin 5, getM5 m0 m1 m2 m3 m4 r.1 < 16 := fun r => by
    fin_cases r <;> assumption
  have htf7_sym : ∀ u v : Fin 5, tf7Adj k u.1 v.1 = tf7Adj k v.1 u.1 := by
    intro u v; unfold tf7Adj
    by_cases huv : u.1 = v.1
    · simp [huv]
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ v.1 < u.1 := not_lt.mpr hlt.le
        have h2 : ¬ v.1 = u.1 := fun h => huv h.symm
        simp [huv, h2, hlt, h1]
      · have h1 : ¬ u.1 < v.1 := not_lt.mpr hgt.le
        have h2 : ¬ v.1 = u.1 := fun h => huv h.symm
        simp [huv, h2, hgt, h1]
  have hgsym : ∀ u v : Fin 9, gAdj k m0 m1 m2 m3 m4 u.1 v.1 = gAdj k m0 m1 m2 m3 m4 v.1 u.1 := by
    intro u v
    by_cases hu4 : u.1 < 4 <;> by_cases hv4 : v.1 < 4
    · by_cases huv : u.1 = v.1
      · rw [huv]
      · rw [gAdj_KK huv hu4 hv4, gAdj_KK (Ne.symm huv) hv4 hu4]
    · rw [gAdj_KR hu4 hv4, gAdj_RK hv4 hu4]
    · rw [gAdj_RK hu4 hv4, gAdj_KR hv4 hu4]
    · rw [gAdj_RR hu4 hv4, gAdj_RR hv4 hu4]
      exact htf7_sym ⟨u.1 - 4, by omega⟩ ⟨v.1 - 4, by omega⟩
  have hs : ∀ u v : Fin 9, adj u v = adj v u := fun u v => by rw [hadj, hadj, hgsym]
  have hR5 : ∀ r : Nat, r < 5 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := fun r hr => by omega
  -- Unpack disjunction in checkTuple
  unfold checkTuple at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((((((hK5 | hLC) | hDeg) | hBad) | hUniv) | hK43) | hMK4) | hQ9
  · -- Case 1: hasK5TF7 -> K_5 in adj!
    have hkill : ∀ u v : Fin 5, tf7Adj k u.1 v.1 = true →
        getM5 m0 m1 m2 m3 m4 u.1 = getM5 m0 m1 m2 m3 m4 v.1 →
        isPow2_4 (getM5 m0 m1 m2 m3 m4 u.1) = true → False := by
      intro u v huv heq hpow
      have hex_j : ∃ j : Fin 4, ∀ a : Fin 4, a ≠ j → hasBit (getM5 m0 m1 m2 m3 m4 u.1) a.1 = false := by
        have haux : ∀ m : Fin 16, isPow2_4 m.1 = true →
            ∃ j : Fin 4, ∀ a : Fin 4, a ≠ j → hasBit m.1 a.1 = false := by decide +kernel
        exact haux ⟨getM5 m0 m1 m2 m3 m4 u.1, hm_lt u⟩ hpow
      obtain ⟨j, hj⟩ := hex_j
      -- {Fin 4 \ {j}} ∪ {4+u, 4+v} is a K_5!
      let S3 : Finset (Fin 4) := Finset.univ.erase j
      have hS3 : S3.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      let e3 : Fin 3 ≃ S3 := (S3.equivFin.trans (finCongr hS3)).symm
      have hne_e3 : ∀ a b : Fin 3, a ≠ b → (e3 a).1.1 ≠ (e3 b).1.1 := fun a b hab h =>
        hab (e3.injective (Subtype.ext (Fin.ext h)))
      have he3_ne_j : ∀ a : Fin 3, (e3 a).1 ≠ j := fun a => (Finset.mem_erase.mp (e3 a).2).1
      let w : Fin 3 → Fin 9 := fun a => ⟨(e3 a).1.1, by omega⟩
      have hww : ∀ a b : Fin 3, a ≠ b → adj (w a) (w b) = true := fun a b hab => by
        rw [hadj]; exact gAdj_KK (hne_e3 a b hab) (e3 a).1.2 (e3 b).1.2
      have hwu : ∀ a : Fin 3, adj (w a) ⟨u.1 + 4, by omega⟩ = true := fun a => by
        rw [hadj]
        exact (gAdj_KR' (e3 a).1.2).trans (by rw [hj _ (he3_ne_j a)]; rfl)
      have hwv : ∀ a : Fin 3, adj (w a) ⟨v.1 + 4, by omega⟩ = true := fun a => by
        rw [hadj]
        exact (gAdj_KR' (e3 a).1.2).trans (by rw [← heq, hj _ (he3_ne_j a)]; rfl)
      have huv9 : adj ⟨u.1 + 4, by omega⟩ ⟨v.1 + 4, by omega⟩ = true := by
        rw [hadj]; exact gAdj_RR'.trans huv
      exact hnoK5 ⟨_, pair5 hs (hww 0 1 (by decide)) (hww 0 2 (by decide)) (hwu 0) (hwv 0)
        (hww 1 2 (by decide)) (hwu 1) (hwv 1) (hwu 2) (hwv 2) huv9⟩
    unfold hasK5TF7 at hK5
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hK5
    rcases hK5 with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
    · exact hkill 0 1 h.1.1 h.1.2 h.2
    · exact hkill 0 2 h.1.1 h.1.2 h.2
    · exact hkill 0 3 h.1.1 h.1.2 h.2
    · exact hkill 0 4 h.1.1 h.1.2 h.2
    · exact hkill 1 2 h.1.1 h.1.2 h.2
    · exact hkill 1 3 h.1.1 h.1.2 h.2
    · exact hkill 1 4 h.1.1 h.1.2 h.2
    · exact hkill 2 3 h.1.1 h.1.2 h.2
    · exact hkill 2 4 h.1.1 h.1.2 h.2
    · exact hkill 3 4 h.1.1 h.1.2 h.2
  · -- Case 2: listColTF7 -> 4-coloring of G!
    rw [listColTF7, listCol5_iff] at hLC
    rcases hLC with ⟨c0, c1, c2, c3, c4, h0, h1, h2, h3, h4,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    let cs : Fin 5 → Fin 4 := ![c0, c1, c2, c3, c4]
    have hbit : ∀ u : Fin 5, hasBit (getM5 m0 m1 m2 m3 m4 u.1) (cs u).1 = true := by
      intro u; fin_cases u
      exacts [h0, h1, h2, h3, h4]
    have hedge_lt : ∀ u v : Fin 5, u < v → tf7Adj k u.1 v.1 = true → cs u ≠ cs v := by
      intro u v hlt
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact absurd hlt (by decide)
        | exact h01
        | exact h02
        | exact h03
        | exact h04
        | exact h12
        | exact h13
        | exact h14
        | exact h23
        | exact h24
        | exact h34
    have hedge : ∀ u v : Fin 5, tf7Adj k u.1 v.1 = true → cs u ≠ cs v := by
      intro u v huv
      rcases lt_trichotomy u v with h | h | h
      · exact hedge_lt u v h huv
      · rw [h, tf7Adj_self] at huv; cases huv
      · exact (hedge_lt v u h ((htf7_sym v u).trans huv)).symm
    let col : Fin 9 → Fin 4 := fun i =>
      if h : i.1 < 4 then ⟨i.1, h⟩ else cs ⟨i.1 - 4, by omega⟩
    have hKR : ∀ i j : Fin 9, i.1 < 4 → ¬ j.1 < 4 → adj i j = true → col i ≠ col j := by
      intro i j hi hj hij hEq
      rw [hadj, gAdj_KR hi hj] at hij
      have hb := hbit ⟨j.1 - 4, by omega⟩
      dsimp only [col] at hEq
      rw [dif_pos hi, dif_neg hj] at hEq
      rw [← hEq] at hb
      rw [hb] at hij; cases hij
    apply hnot4; refine ⟨col, fun i j hij => ?_⟩
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · intro hEq
      dsimp only [col] at hEq
      rw [dif_pos hi, dif_pos hj] at hEq
      have hEq' : i = j := Fin.ext (Fin.mk.inj hEq)
      rw [hEq', hadj] at hij; simp [gAdj] at hij
    · exact hKR i j hi hj hij
    · exact (hKR j i hj hi ((hs j i).trans hij)).symm
    · rw [hadj, gAdj_RR hi hj] at hij
      dsimp only [col]
      rw [dif_neg hi, dif_neg hj]
      exact hedge ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩ hij
  · -- Case 3: hasDegLt4K4 -> some j ∈ {0,1,2,3} has deg <= 3!
    unfold hasDegLt4K4 at hDeg
    rw [any4_eq_true] at hDeg
    rcases hDeg with ⟨j, hj⟩
    simp only [Bool.and_eq_true] at hj
    let j9 : Fin 9 := ⟨j.1, by omega⟩
    have hsub : Finset.univ.filter (fun u : Fin 9 => adj j9 u = true) ⊆
        (Finset.univ.filter (fun u : Fin 9 => u.1 < 4)).erase j9 := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).2
      rw [hadj] at h1
      refine Finset.mem_erase.mpr ⟨fun heq => (by rw [heq] at h1; simp [gAdj] at h1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      by_contra hge4
      rw [gAdj_KR (show j9.1 < 4 from j.2) hge4] at h1
      have hbj : hasBit (getM5 m0 m1 m2 m3 m4 (u.1 - 4)) j9.1 = true := by
        rcases hR5 (u.1 - 4) (by omega) with h | h | h | h | h <;> rw [h]
        exacts [hj.1.1.1.1, hj.1.1.1.2, hj.1.1.2, hj.1.2, hj.2]
      rw [hbj] at h1; cases h1
    have hle := Finset.card_le_card hsub
    have hc3 : ((Finset.univ.filter (fun u : Fin 9 => u.1 < 4)).erase j9).card = 3 := by
      have h4 : (Finset.univ.filter (fun u : Fin 9 => u.1 < 4)).card = 4 := by decide +kernel
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j9, j.2⟩), h4]
    have h4 := hdeg4 j9; omega
  · -- Case 4: hasBadDelTF7 -> contradicts hcrit!
    have hbadR : ∀ r : Fin 5, listColTF7DelR k m0 m1 m2 m3 m4 r.1 = false → False := by
      intro r hr
      let del : Fin 9 := ⟨r.1 + 4, by omega⟩
      obtain ⟨c, hc⟩ := hcrit del
      -- c is injective on Fin 4 -> permute so c' j = j on Fin 4!
      have hc_inj4 : Function.Injective (fun i : Fin 4 => c ⟨i.1, by omega⟩) := fun a b h => by
        by_contra hne
        have ha : (⟨a.1, by omega⟩ : Fin 9) ≠ del := fun h' => by have := congrArg Fin.val h'; dsimp [del] at this; omega
        have hb : (⟨b.1, by omega⟩ : Fin 9) ≠ del := fun h' => by have := congrArg Fin.val h'; dsimp [del] at this; omega
        have had : adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = true := by
          rw [hadj]; exact gAdj_KK (fun h' => hne (Fin.ext h')) a.2 b.2
        exact hc _ _ ha hb had h
      let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective (fun i : Fin 4 => c ⟨i.1, by omega⟩)
        ((Finite.injective_iff_bijective).mp hc_inj4)
      let c' : Fin 5 → Fin 4 := fun s => if s = r then 0 else σ.symm (c ⟨s.1 + 4, by omega⟩)
      have hc'_bit : ∀ s : Fin 5,
          hasBit (if r.1 == s.1 then 1 else getM5 m0 m1 m2 m3 m4 s.1) (c' s).1 = true := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simp [c', hasBit, bit0]
        · have hne_nat : ¬ (r.1 = s.1) := fun h => hsr (Fin.ext h.symm)
          simp only [c', if_neg hsr, beq_false_of_ne hne_nat, Bool.false_eq_true, ite_false]
          set col := σ.symm (c ⟨s.1 + 4, by omega⟩)
          by_contra hfalse
          have hbf : hasBit (getM5 m0 m1 m2 m3 m4 s.1) col.1 = false := Bool.eq_false_iff.mpr hfalse
          have had : adj ⟨col.1, by omega⟩ ⟨s.1 + 4, by omega⟩ = true := by
            rw [hadj]; exact (gAdj_KR' col.2).trans (by rw [hbf]; rfl)
          have hcol_eq : c ⟨col.1, by omega⟩ = c ⟨s.1 + 4, by omega⟩ := by
            change σ col = c ⟨s.1 + 4, by omega⟩; exact Equiv.apply_symm_apply σ _
          exact hc ⟨col.1, by omega⟩ ⟨s.1 + 4, by omega⟩
            (fun h => by have := congrArg Fin.val h; dsimp [del] at this; omega)
            (fun h => hsr (Fin.ext (by have := congrArg Fin.val h; dsimp [del] at this; omega)))
            had hcol_eq
      have hc'_edge : ∀ u v : Fin 5,
          (u.1 != r.1 && v.1 != r.1 && tf7Adj k u.1 v.1) = true → c' u ≠ c' v := by
        intro u v huv
        simp only [Bool.and_eq_true, bne_iff_ne] at huv
        have hur : u ≠ r := fun h => huv.1.1 (congrArg Fin.val h)
        have hvr : v ≠ r := fun h => huv.1.2 (congrArg Fin.val h)
        simp only [c', if_neg hur, if_neg hvr]
        intro hEq
        have hcEq : c ⟨u.1 + 4, by omega⟩ = c ⟨v.1 + 4, by omega⟩ := σ.symm.injective hEq
        have had : adj ⟨u.1 + 4, by omega⟩ ⟨v.1 + 4, by omega⟩ = true := by
          rw [hadj]; exact gAdj_RR'.trans huv.2
        exact hc ⟨u.1 + 4, by omega⟩ ⟨v.1 + 4, by omega⟩
          (fun h => hur (Fin.ext (by have := congrArg Fin.val h; dsimp [del] at this; omega)))
          (fun h => hvr (Fin.ext (by have := congrArg Fin.val h; dsimp [del] at this; omega)))
          had hcEq
      have htrue : listColTF7DelR k m0 m1 m2 m3 m4 r.1 = true := by
        exact (listCol5_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨c' 0, c' 1, c' 2, c' 3, c' 4,
          hc'_bit 0, hc'_bit 1, hc'_bit 2, hc'_bit 3, hc'_bit 4,
          hc'_edge 0 1, hc'_edge 0 2, hc'_edge 0 3, hc'_edge 0 4,
          hc'_edge 1 2, hc'_edge 1 3, hc'_edge 1 4, hc'_edge 2 3, hc'_edge 2 4, hc'_edge 3 4⟩
      rw [hr] at htrue; cases htrue
    have hbadK : ∀ j : Fin 4, listColTF7DelK k m0 m1 m2 m3 m4 j.1 = false → False := by
      intro j hj
      let del : Fin 9 := ⟨j.1, by omega⟩
      obtain ⟨c, hc⟩ := hcrit del
      obtain ⟨σ, hσ⟩ := exists_perm4_match_compl j (fun i => c ⟨i.1, by omega⟩) (fun a b ha hb hab => by
        have had : adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = true := by
          rw [hadj]; exact gAdj_KK (fun h => hab (Fin.ext h)) a.2 b.2
        exact hc ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
          (fun h => ha (Fin.ext (congrArg (fun z : Fin 9 => z.1) h)))
          (fun h => hb (Fin.ext (congrArg (fun z : Fin 9 => z.1) h))) had)
      let c' : Fin 5 → Fin 4 := fun s => σ (c ⟨s.1 + 4, by omega⟩)
      have hc'_bit : ∀ s : Fin 5, hasBit (addBit j.1 (getM5 m0 m1 m2 m3 m4 s.1)) (c' s).1 = true := by
        intro s
        rw [hasBit_addBit_lt j.2 (hm_lt s) (c' s).2]
        by_cases hcj : c' s = j
        · exact Or.inl (congrArg Fin.val hcj)
        · right; by_contra hfalse
          have hbf : hasBit (getM5 m0 m1 m2 m3 m4 s.1) (c' s).1 = false := Bool.eq_false_iff.mpr hfalse
          have had : adj ⟨(c' s).1, by omega⟩ ⟨s.1 + 4, by omega⟩ = true := by
            rw [hadj]; exact (gAdj_KR' (c' s).2).trans (by rw [hbf]; rfl)
          have hEq : c ⟨(c' s).1, by omega⟩ = c ⟨s.1 + 4, by omega⟩ := by
            apply σ.injective
            rw [hσ (c' s) hcj]
          exact hc ⟨(c' s).1, by omega⟩ ⟨s.1 + 4, by omega⟩
            (fun h => hcj (Fin.ext (congrArg (fun z : Fin 9 => z.1) h)))
            (fun h => by have := congrArg Fin.val h; dsimp [del] at this; omega)
            had hEq
      have hc'_edge : ∀ u v : Fin 5, tf7Adj k u.1 v.1 = true → c' u ≠ c' v := by
        intro u v huv hEq
        have hcEq : c ⟨u.1 + 4, by omega⟩ = c ⟨v.1 + 4, by omega⟩ := σ.injective hEq
        have had : adj ⟨u.1 + 4, by omega⟩ ⟨v.1 + 4, by omega⟩ = true := by
          rw [hadj]; exact gAdj_RR'.trans huv
        exact hc ⟨u.1 + 4, by omega⟩ ⟨v.1 + 4, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp [del] at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [del] at this; omega)
          had hcEq
      have htrue : listColTF7DelK k m0 m1 m2 m3 m4 j.1 = true := by
        exact (listCol5_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨c' 0, c' 1, c' 2, c' 3, c' 4,
          hc'_bit 0, hc'_bit 1, hc'_bit 2, hc'_bit 3, hc'_bit 4,
          hc'_edge 0 1, hc'_edge 0 2, hc'_edge 0 3, hc'_edge 0 4,
          hc'_edge 1 2, hc'_edge 1 3, hc'_edge 1 4, hc'_edge 2 3, hc'_edge 2 4, hc'_edge 3 4⟩
      rw [hj] at htrue; cases htrue
    unfold hasBadDelTF7 at hBad
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hBad
    rcases hBad with (((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7)|h8
    · exact hbadR 0 h0
    · exact hbadR 1 h1
    · exact hbadR 2 h2
    · exact hbadR 3 h3
    · exact hbadR 4 h4
    · exact hbadK 0 h5
    · exact hbadK 1 h6
    · exact hbadK 2 h7
    · exact hbadK 3 h8
  · -- Case 5: hasUnivK4 -> {j} * (univ \ {j}) is a join!
    unfold hasUnivK4 at hUniv
    rw [any4_eq_true] at hUniv
    rcases hUniv with ⟨j, hj⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
    let j9 : Fin 9 := ⟨j.1, by omega⟩
    apply hnojoin
    refine ⟨fun u => decide (u = j9), ⟨j9, by simp⟩,
      ⟨⟨4, by omega⟩, decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp [j9] at this; omega)⟩, ?_⟩
    intro u v hu hv
    have huEq : u = j9 := decide_eq_true_eq.mp hu
    have hvNe : v ≠ j9 := by intro h; rw [h] at hv; simp at hv
    subst huEq; rw [hadj]
    by_cases hv4 : v.1 < 4
    · exact gAdj_KK (fun h => hvNe (Fin.ext h.symm)) j.2 hv4
    · rw [gAdj_KR (show j9.1 < 4 from j.2) hv4]
      have hbj : hasBit (getM5 m0 m1 m2 m3 m4 (v.1 - 4)) j9.1 = false := by
        rcases hR5 (v.1 - 4) (by omega) with h | h | h | h | h <;> rw [h]
        exacts [hj.1.1.1.1, hj.1.1.1.2, hj.1.1.2, hj.1.2, hj.2]
      rw [hbj]; rfl
  · -- Case 6: k4k3Wits -> disjoint K_4 and K_3!
    rw [List.any_eq_true] at hK43
    rcases hK43 with ⟨⟨a, b, c, d, x, y, z⟩, _, hw⟩
    unfold checkK4K3Wit at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hx⟩, hy⟩, hz⟩,
      hax⟩, hay⟩, haz⟩, hbx⟩, hby⟩, hbz⟩, hcx⟩, hcy⟩, hcz⟩, hdx⟩, hdy⟩, hdz⟩,
      eab⟩, eac⟩, ead⟩, ebc⟩, ebd⟩, ecd⟩, exy⟩, exz⟩, eyz⟩
    let fa : Fin 4 → Fin 9 := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
    let fb : Fin 3 → Fin 9 := ![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩]
    apply hnoK4K3; refine ⟨fa, fb, ?_, ?_, ?_⟩
    · exact pair4 hs (by rw [hadj]; exact eab) (by rw [hadj]; exact eac) (by rw [hadj]; exact ead)
        (by rw [hadj]; exact ebc) (by rw [hadj]; exact ebd) (by rw [hadj]; exact ecd)
    · exact pair3 hs (by rw [hadj]; exact exy) (by rw [hadj]; exact exz) (by rw [hadj]; exact eyz)
    · intro i j hEq
      have hval := congrArg Fin.val hEq
      fin_cases i <;> fin_cases j <;> dsimp [fa, fb] at hval <;> contradiction
  · -- Case 7: mk4Perms -> M(K_4)!
    rw [List.any_eq_true] at hMK4
    rcases hMK4 with ⟨p, _, hp⟩
    unfold checkPermMK4 at hp
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨⟨hinj, hcl⟩, h0⟩, hsh⟩
    have hlt : ∀ i : Fin 9, p.getD i.1 0 < 9 := fun i =>
      (hinj i.1 (by fin_cases i <;> decide)).1
    let v : Fin 9 → Fin 9 := fun i => ⟨p.getD i.1 0, hlt i⟩
    apply hnoMK4; refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro i j hEq; by_contra hne
      have h1 := (hinj i.1 (by fin_cases i <;> decide)).2 j.1 (by fin_cases j <;> decide)
      rcases h1 with h1 | h1
      · exact hne (Fin.ext h1)
      · exact h1 (congrArg Fin.val hEq)
    · intro i j hij; rw [hadj]
      have h1 := hcl (i.1 + 1) (by fin_cases i <;> decide) (j.1 + 1) (by fin_cases j <;> decide)
      rcases h1 with h1 | h1
      · exact False.elim (hij (Fin.ext (by omega)))
      · exact h1
    · intro i
      have h1 := h0 i.1 (by fin_cases i <;> decide)
      rw [hadj, hadj]; exact h1
    · intro i j
      have h1 := hsh i.1 (by fin_cases i <;> decide) j.1 (by fin_cases j <;> decide)
      rw [hadj]
      by_cases hij : i = j
      · subst hij; simp only [ite_true] at h1 ⊢
        rw [Bool.not_eq_true'] at h1; exact h1
      · have hne : ¬ (i.1 = j.1) := fun h => hij (Fin.ext h)
        rw [if_neg hne] at h1; rw [if_neg hij]; exact h1
  · -- Case 8: q9Perms -> Q9_187!
    rw [List.any_eq_true] at hQ9
    rcases hQ9 with ⟨p, _, hp⟩
    unfold checkPermQ9 at hp
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨hinj, he⟩, hn⟩
    have hlt : ∀ i : Fin 9, p.getD i.1 0 < 9 := fun i =>
      (hinj i.1 (by fin_cases i <;> decide)).1
    let v : Fin 9 → Fin 9 := fun i => ⟨p.getD i.1 0, hlt i⟩
    apply hnoQ9; refine ⟨v, ?_, ?_, ?_⟩
    · intro i j hEq; by_contra hne
      have h1 := (hinj i.1 (by fin_cases i <;> decide)).2 j.1 (by fin_cases j <;> decide)
      rcases h1 with h1 | h1
      · exact hne (Fin.ext h1)
      · exact h1 (congrArg Fin.val hEq)
    · intro q hq; rw [hadj]
      have hq' : (q.1.1, q.2.1) ∈ q9Edges := by
        rcases List.mem_iff_get.mp hq with ⟨idx, rfl⟩
        fin_cases idx <;> decide
      exact he (q.1.1, q.2.1) hq'
    · intro q hq; rw [hadj]
      have hq' : (q.1.1, q.2.1) ∈ q9NonEdges := by
        rcases List.mem_iff_get.mp hq with ⟨idx, rfl⟩
        fin_cases idx <;> decide
      exact hn (q.1.1, q.2.1) hq'

-- =========================================================================
-- PART 5: MAIN COMBINATORIAL GROUPING ON FIN 9
-- =========================================================================

private lemma checkTuple_congr {k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h : checkTuple k b0 b1 b2 b3 b4 = true) : checkTuple k a0 a1 a2 a3 a4 = true := by
  subst h0; subst h1; subst h2; subst h3; subst h4; exact h

set_option maxHeartbeats 8000000 in
lemma nine_vertex_classification {adj : Fin 9 → Fin 9 → Bool}
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (hnot4 : ¬ ∃ c : Fin 9 → Fin 4, ∀ i j, adj i j = true → c i ≠ c j)
    (hcrit : ∀ del : Fin 9, ∃ c : Fin 9 → Fin 4, ∀ i j, i ≠ del → j ≠ del → adj i j = true → c i ≠ c j)
    (hnojoin : ¬ ∃ P : Fin 9 → Bool, (∃ i, P i = true) ∧ (∃ i, P i = false) ∧
      ∀ i j, P i = true → P j = false → adj i j = true)
    (hnoK4K3 : ¬ ∃ (a : Fin 4 → Fin 9) (b : Fin 3 → Fin 9),
      (∀ i j, i ≠ j → adj (a i) (a j) = true) ∧
      (∀ i j, i ≠ j → adj (b i) (b j) = true) ∧ (∀ i j, a i ≠ b j))
    (hnoMK4 : ¬ ∃ v : Fin 9 → Fin 9, Function.Injective v ∧
      (∀ i j : Fin 4, i ≠ j → adj (v ⟨i.1 + 1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = true) ∧
      (∀ i : Fin 4, adj (v 0) (v ⟨i.1 + 5, by omega⟩) = true ∧ adj (v 0) (v ⟨i.1 + 1, by omega⟩) = false) ∧
      (∀ i j : Fin 4, if i = j then adj (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = false
        else adj (v ⟨i.1 + 5, by omega⟩) (v ⟨j.1 + 1, by omega⟩) = true))
    (hnoQ9 : ¬ ∃ v : Fin 9 → Fin 9, Function.Injective v ∧
      (∀ q ∈ ([(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(5,8)] : List (Fin 9 × Fin 9)),
        adj (v q.1) (v q.2) = true) ∧
      (∀ q ∈ ([(1,4),(1,5),(4,8),(6,7),(6,8),(5,7),(0,1),(0,2),(0,3),(0,4)] : List (Fin 9 × Fin 9)),
        adj (v q.1) (v q.2) = false)) : False := by
  -- Derive deg >= 4 and no K_5 from hnot4 and hcrit
  have hdeg4 : ∀ i : Fin 9, 4 ≤ (Finset.univ.filter (fun j => adj i j = true)).card := by
    intro i; by_contra hlt
    obtain ⟨c, hc⟩ := hcrit i
    let used : Finset (Fin 4) := (Finset.univ.filter (fun j => adj i j = true)).image c
    have hused_lt : used.card < (Finset.univ : Finset (Fin 4)).card := by
      have h1 : used.card ≤ _ := Finset.card_image_le
      simp only [Finset.card_fin]; omega
    obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    apply hnot4
    refine ⟨fun u => if u = i then col else c u, fun u v huv => ?_⟩
    by_cases hui : u = i <;> by_cases hvi : v = i
    · rw [hui, hvi, hirr] at huv; cases huv
    · subst hui; simp only [ite_true, if_neg hvi]; intro hEq; apply hcol
      rw [hEq]; exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
    · subst hvi; simp only [if_neg hui, ite_true]; intro hEq; apply hcol
      rw [← hEq]; exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hsym]; exact huv⟩)
    · simp only [if_neg hui, if_neg hvi]; exact hc u v hui hvi huv
  have hnoK5 : ¬ ∃ f : Fin 5 → Fin 9, ∀ i j, i ≠ j → adj (f i) (f j) = true := by
    rintro ⟨f, hf⟩
    have hf_inj : Function.Injective f := fun i j h => by
      by_contra hne; have h1 := hf i j hne; rw [h, hirr] at h1; cases h1
    let S : Finset (Fin 9) := Finset.univ.image f
    have hS5 : S.card = 5 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hlt : S.card < (Finset.univ : Finset (Fin 9)).card := by simp [hS5]
    obtain ⟨del, -, hdel⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨c, hc⟩ := hcrit del
    have hcinj : Function.Injective (fun i : Fin 5 => c (f i)) := fun i j h => by
      by_contra hne
      have hi : f i ≠ del := fun h' => hdel (h' ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      have hj : f j ≠ del := fun h' => hdel (h' ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
      exact hc (f i) (f j) hi hj (hf i j hne) h
    have hle := Fintype.card_le_of_injective _ hcinj
    simp at hle
  -- Step 1: Find a K_4!
  obtain ⟨fk, hfk⟩ := exists_K4_of_not4col_deg4 hsym hirr hnot4 hdeg4
  have hfk_inj : Function.Injective fk := fun i j h => by
    by_contra hne; have h1 := hfk i j hne; rw [h, hirr] at h1; cases h1
  let K : Finset (Fin 9) := Finset.univ.image fk
  have hK4 : K.card = 4 := by rw [Finset.card_image_of_injective _ hfk_inj, Finset.card_fin]
  let R : Finset (Fin 9) := Finset.univ \ K
  have hR5 : R.card = 5 := by
    have h : R.card + _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    rw [Finset.card_fin, hK4] at h; omega
  let eR : Fin 5 ≃ R := (R.equivFin.trans (finCongr hR5)).symm
  -- Step 2: Classify R into TF7!
  let rAdj : Fin 5 → Fin 5 → Bool := fun i j => adj (eR i).1 (eR j).1
  have hr_sym : ∀ i j, rAdj i j = rAdj j i := fun i j => hsym _ _
  have hr_irr : ∀ i, rAdj i i = false := fun i => hirr _
  obtain ⟨hcode_lt, hcode_adj⟩ := tf5_encode_spec rAdj hr_sym hr_irr
  set code :=
    (if rAdj 0 1 then 1 else 0) + (if rAdj 0 2 then 2 else 0) + (if rAdj 0 3 then 4 else 0) +
    (if rAdj 0 4 then 8 else 0) + (if rAdj 1 2 then 16 else 0) + (if rAdj 1 3 then 32 else 0) +
    (if rAdj 1 4 then 64 else 0) + (if rAdj 2 3 then 128 else 0) + (if rAdj 2 4 then 256 else 0) +
    (if rAdj 3 4 then 512 else 0)
  have hr_noTri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      rAdj a b = true → rAdj a c = true → rAdj b c = true → False := by
    intro a b c hab hac hbc eab eac ebc
    apply hnoK4K3
    refine ⟨fk, ![(eR a).1, (eR b).1, (eR c).1], hfk, pair3 hsym eab eac ebc, ?_⟩
    · intro i j hEq
      have hmemK : fk i ∈ K := Finset.mem_image_of_mem fk (Finset.mem_univ i)
      fin_cases j
      · have h : fk i = (eR a).1 := hEq
        exact (Finset.mem_sdiff.mp (eR a).2).2 (h ▸ hmemK)
      · have h : fk i = (eR b).1 := hEq
        exact (Finset.mem_sdiff.mp (eR b).2).2 (h ▸ hmemK)
      · have h : fk i = (eR c).1 := hEq
        exact (Finset.mem_sdiff.mp (eR c).2).2 (h ▸ hmemK)
  have hr_deg1 : ∀ i : Fin 5, ∃ j : Fin 5, rAdj i j = true := by
    intro i; by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (fun u => adj (eR i).1 u = true) ⊆ K := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).2
      by_contra huNotK
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huNotK⟩
      have h2 := hno (eR.symm ⟨u, huR⟩)
      dsimp only [rAdj] at h2; simp [h1] at h2
    have h4 := hdeg4 (eR i).1
    have hEq : Finset.univ.filter (fun u => adj (eR i).1 u = true) = K :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hnoK5
    refine ⟨fun t : Fin 5 => if h : t.1 < 4 then fk ⟨t.1, h⟩ else (eR i).1, fun t1 t2 ht => ?_⟩
    by_cases h1 : t1.1 < 4 <;> by_cases h2 : t2.1 < 4
    · simp only [dif_pos h1, dif_pos h2]
      exact hfk _ _ (fun h => ht (Fin.ext (Fin.mk.inj h)))
    · simp only [dif_pos h1, dif_neg h2]; rw [hsym]
      have hmem : fk ⟨t1.1, h1⟩ ∈ Finset.univ.filter (fun u => adj (eR i).1 u = true) :=
        hEq ▸ Finset.mem_image_of_mem fk (Finset.mem_univ _)
      exact (Finset.mem_filter.mp hmem).2
    · simp only [dif_neg h1, dif_pos h2]
      have hmem : fk ⟨t2.1, h2⟩ ∈ Finset.univ.filter (fun u => adj (eR i).1 u = true) :=
        hEq ▸ Finset.mem_image_of_mem fk (Finset.mem_univ _)
      exact (Finset.mem_filter.mp hmem).2
    · exfalso; apply ht; ext; omega
  have hvalid : isTF5Valid code = true := by
    unfold isTF5Valid; rw [Bool.and_eq_true]
    have he : ∀ i j : Fin 5, tf5AdjOfCode code i.1 j.1 = rAdj i j := hcode_adj
    constructor
    · have hT : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
          (!(tf5AdjOfCode code a.1 b.1 && tf5AdjOfCode code a.1 c.1 && tf5AdjOfCode code b.1 c.1)) = true := by
        intro a b c hab hac hbc
        rw [he, he, he]
        cases e1 : rAdj a b <;> cases e2 : rAdj a c <;> cases e3 : rAdj b c <;> try rfl
        exact (hr_noTri a b c hab hac hbc e1 e2 e3).elim
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hT 0 1 2 (by decide) (by decide) (by decide), hT 0 1 3 (by decide) (by decide) (by decide)⟩,
        hT 0 1 4 (by decide) (by decide) (by decide)⟩, hT 0 2 3 (by decide) (by decide) (by decide)⟩,
        hT 0 2 4 (by decide) (by decide) (by decide)⟩, hT 0 3 4 (by decide) (by decide) (by decide)⟩,
        hT 1 2 3 (by decide) (by decide) (by decide)⟩, hT 1 2 4 (by decide) (by decide) (by decide)⟩,
        hT 1 3 4 (by decide) (by decide) (by decide)⟩, hT 2 3 4 (by decide) (by decide) (by decide)⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true]
      have h1 : ∀ i : Fin 5,
          rAdj i 0 = true ∨ rAdj i 1 = true ∨ rAdj i 2 = true ∨ rAdj i 3 = true ∨ rAdj i 4 = true := fun i => by
        obtain ⟨j, hj⟩ := hr_deg1 i
        fin_cases j
        exacts [Or.inl hj, Or.inr (Or.inl hj), Or.inr (Or.inr (Or.inl hj)),
          Or.inr (Or.inr (Or.inr (Or.inl hj))), Or.inr (Or.inr (Or.inr (Or.inr hj)))]
      have he' : ∀ i j : Fin 5, rAdj i j = true → tf5AdjOfCode code i.1 j.1 = true := fun i j h => (he i j).trans h
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rcases h1 0 with h|h|h|h|h
        · rw [hr_irr] at h; cases h
        · exact Or.inl (Or.inl (Or.inl (he' 0 1 h)))
        · exact Or.inl (Or.inl (Or.inr (he' 0 2 h)))
        · exact Or.inl (Or.inr (he' 0 3 h))
        · exact Or.inr (he' 0 4 h)
      · rcases h1 1 with h|h|h|h|h
        · exact Or.inl (Or.inl (Or.inl (he' 1 0 h)))
        · rw [hr_irr] at h; cases h
        · exact Or.inl (Or.inl (Or.inr (he' 1 2 h)))
        · exact Or.inl (Or.inr (he' 1 3 h))
        · exact Or.inr (he' 1 4 h)
      · rcases h1 2 with h|h|h|h|h
        · exact Or.inl (Or.inl (Or.inl (he' 2 0 h)))
        · exact Or.inl (Or.inl (Or.inr (he' 2 1 h)))
        · rw [hr_irr] at h; cases h
        · exact Or.inl (Or.inr (he' 2 3 h))
        · exact Or.inr (he' 2 4 h)
      · rcases h1 3 with h|h|h|h|h
        · exact Or.inl (Or.inl (Or.inl (he' 3 0 h)))
        · exact Or.inl (Or.inl (Or.inr (he' 3 1 h)))
        · exact Or.inl (Or.inr (he' 3 2 h))
        · rw [hr_irr] at h; cases h
        · exact Or.inr (he' 3 4 h)
      · rcases h1 4 with h|h|h|h|h
        · exact Or.inl (Or.inl (Or.inl (he' 4 0 h)))
        · exact Or.inl (Or.inl (Or.inr (he' 4 1 h)))
        · exact Or.inl (Or.inr (he' 4 2 h))
        · exact Or.inr (he' 4 3 h)
        · rw [hr_irr] at h; cases h
  have hmatch : ∃ k ∈ ([0,1,2,3,4,5,6] : List Nat), ∃ p ∈ s5Perms, permMatchesTF7 code k p = true := by
    have hchunk : ∀ lo hi, checkTF5Range lo hi = true → lo ≤ code → code < hi →
        ∃ k ∈ ([0,1,2,3,4,5,6] : List Nat), ∃ p ∈ s5Perms, permMatchesTF7 code k p = true := by
      intro lo hi hc hlo hhi
      have h1 := List.all_eq_true.mp hc (code - lo) (List.mem_range.mpr (by omega))
      have heq : lo + (code - lo) = code := by omega
      rw [heq] at h1
      simp only [Bool.or_eq_true, Bool.not_eq_true', hvalid, Bool.true_eq_false, false_or,
        List.any_eq_true] at h1
      exact h1
    by_cases h256 : code < 256
    · exact hchunk 0 256 tf5_ok_0 (by omega) h256
    by_cases h512 : code < 512
    · exact hchunk 256 512 tf5_ok_1 (by omega) h512
    by_cases h768 : code < 768
    · exact hchunk 512 768 tf5_ok_2 (by omega) h768
    · exact hchunk 768 1024 tf5_ok_3 (by omega) hcode_lt
  obtain ⟨k, hk_mem, p5, hp5_mem, hp5_match⟩ := hmatch
  obtain ⟨σ5, hσ5⟩ := perm5_bijective p5 hp5_mem
  -- Now reindex Fin 9 via (fk on 0..3, eR ∘ σ5 on 4..8) and transfer all hypotheses!
  have hdisj_KR : ∀ (a : Fin 4) (b : Fin 5), fk a ≠ (eR (σ5 b)).1 := fun a b h =>
    (Finset.mem_sdiff.mp (eR (σ5 b)).2).2 (h ▸ Finset.mem_image_of_mem fk (Finset.mem_univ a))
  -- Build equivalence π : Fin 9 ≃ Fin 9 given any permutation σ4 : Fin 4 ≃ Fin 4 and τ5 : Fin 5 ≃ Fin 5
  have hrun_reindexed : ∀ (σ4 : Fin 4 ≃ Fin 4) (τ5 : Fin 5 ≃ Fin 5),
      (∀ u v : Fin 5, adj (eR (σ5 (τ5 u))).1 (eR (σ5 (τ5 v))).1 = tf7Adj k u.1 v.1) →
      (let maskOf (r : Fin 5) : Nat :=
          (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 0)) then 1 else 0) +
          (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 1)) then 2 else 0) +
          (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 2)) then 4 else 0) +
          (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 3)) then 8 else 0)
       checkTuple k (maskOf 0) (maskOf 1) (maskOf 2) (maskOf 3) (maskOf 4) = true) → False := by
    intro σ4 τ5 hR_eq hchk
    let f9 : Fin 9 → Fin 9 := fun i =>
      if h : i.1 < 4 then fk (σ4 ⟨i.1, h⟩) else (eR (σ5 (τ5 ⟨i.1 - 4, by omega⟩))).1
    have hf9_inj : Function.Injective f9 := fun i j h => by
      dsimp only [f9] at h
      by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
      · simp only [dif_pos hi, dif_pos hj] at h
        have h1 := σ4.injective (hfk_inj h)
        exact Fin.ext (Fin.mk.inj h1)
      · simp only [dif_pos hi, dif_neg hj] at h
        exact False.elim (hdisj_KR (σ4 ⟨i.1, hi⟩) (τ5 ⟨j.1 - 4, by omega⟩) h)
      · simp only [dif_neg hi, dif_pos hj] at h
        exact False.elim (hdisj_KR (σ4 ⟨j.1, hj⟩) (τ5 ⟨i.1 - 4, by omega⟩) h.symm)
      · simp only [dif_neg hi, dif_neg hj] at h
        have h1 := τ5.injective (σ5.injective (eR.injective (Subtype.ext h)))
        have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
    let π : Fin 9 ≃ Fin 9 := Equiv.ofBijective f9 ((Finite.injective_iff_bijective).mp hf9_inj)
    let adj' : Fin 9 → Fin 9 → Bool := fun i j => adj (π i) (π j)
    let maskOf (r : Fin 5) : Nat :=
      (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 0)) then 1 else 0) +
      (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 1)) then 2 else 0) +
      (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 2)) then 4 else 0) +
      (if !adj (eR (σ5 (τ5 r))).1 (fk (σ4 3)) then 8 else 0)
    have hmspec : ∀ r : Fin 5, maskOf r < 16 ∧
        ∀ a : Fin 4, hasBit (maskOf r) a.1 = !adj (eR (σ5 (τ5 r))).1 (fk (σ4 a)) := fun r => by
      have h := mask_encode_spec (fun a : Fin 4 => !adj (eR (σ5 (τ5 r))).1 (fk (σ4 a)))
      exact ⟨h.1, h.2.1⟩
    have hadj'_eq : ∀ i j : Fin 9,
        adj' i j = gAdj k (maskOf 0) (maskOf 1) (maskOf 2) (maskOf 3) (maskOf 4) i.1 j.1 := by
      have hget : ∀ r : Fin 5, getM5 (maskOf 0) (maskOf 1) (maskOf 2) (maskOf 3) (maskOf 4) r.1 = maskOf r := by
        intro r; fin_cases r <;> rfl
      have hπK : ∀ (i : Fin 9) (hi : i.1 < 4), π i = fk (σ4 ⟨i.1, hi⟩) := fun i hi => dif_pos hi
      have hπR : ∀ (i : Fin 9) (hi : ¬ i.1 < 4), π i = (eR (σ5 (τ5 ⟨i.1 - 4, by omega⟩))).1 :=
        fun i hi => dif_neg hi
      intro i j
      change adj (π i) (π j) = _
      by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
      · by_cases hij : i = j
        · subst hij; rw [hirr]; simp [gAdj]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          rw [gAdj_KK hne hi hj, hπK i hi, hπK j hj]
          exact hfk _ _ (fun h => hne (Fin.mk.inj (σ4.injective h)))
      · rw [gAdj_KR hi hj, hget ⟨j.1 - 4, by omega⟩, (hmspec ⟨j.1 - 4, by omega⟩).2 ⟨i.1, hi⟩,
          Bool.not_not, hπK i hi, hπR j hj]
        exact hsym _ _
      · rw [gAdj_RK hi hj, hget ⟨i.1 - 4, by omega⟩, (hmspec ⟨i.1 - 4, by omega⟩).2 ⟨j.1, hj⟩,
          Bool.not_not, hπR i hi, hπK j hj]
      · rw [gAdj_RR hi hj, hπR i hi, hπR j hj]
        exact hR_eq ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩
    refine checkTuple_sound (adj := adj') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hmspec 0).1 (hmspec 1).1 (hmspec 2).1 (hmspec 3).1 (hmspec 4).1 hadj'_eq hchk
    · rintro ⟨c, hc⟩; exact hnot4 ⟨fun u => c (π.symm u), fun u v huv =>
        hc _ _ (by dsimp only [adj']; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact huv)⟩
    · intro del; obtain ⟨c, hc⟩ := hcrit (π del)
      exact ⟨fun u => c (π u), fun u v hu hv huv =>
        hc (π u) (π v) (fun h => hu (π.injective h)) (fun h => hv (π.injective h)) huv⟩
    · intro i
      have hbij : (Finset.univ.filter (fun j => adj' i j = true)).image π =
          Finset.univ.filter (fun u => adj (π i) u = true) := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, adj']
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hu => ⟨π.symm u, by simpa using hu, Equiv.apply_symm_apply π u⟩⟩
      rw [← Finset.card_image_of_injective _ π.injective, hbij]; exact hdeg4 (π i)
    · rintro ⟨f, hf⟩; exact hnoK5 ⟨fun i => π (f i), hf⟩
    · rintro ⟨P, ⟨i, hi⟩, ⟨j, hj⟩, hPR⟩
      exact hnojoin ⟨fun u => P (π.symm u), ⟨π i, by simpa using hi⟩, ⟨π j, by simpa using hj⟩,
        fun u v hu hv => by
          have h1 := hPR (π.symm u) (π.symm v) hu hv
          dsimp only [adj'] at h1; rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1⟩
    · rintro ⟨fa, fb, hfa, hfb, hfd⟩
      exact hnoK4K3 ⟨fun i => π (fa i), fun j => π (fb j), hfa, hfb, fun i j h => hfd i j (π.injective h)⟩
    · rintro ⟨v, hvinj, hcl, h0, hsh⟩
      exact hnoMK4 ⟨fun i => π (v i), π.injective.comp hvinj, hcl, h0, hsh⟩
    · rintro ⟨v, hvinj, he, hn⟩
      exact hnoQ9 ⟨fun i => π (v i), π.injective.comp hvinj, he, hn⟩
  -- Check that σ5 maps rAdj to tf7Adj k
  have hR_base : ∀ u v : Fin 5, adj (eR (σ5 u)).1 (eR (σ5 v)).1 = tf7Adj k u.1 v.1 := by
    unfold permMatchesTF7 at hp5_match
    simp only [Bool.and_eq_true, beq_iff_eq] at hp5_match
    rcases hp5_match with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e01, e02⟩, e03⟩, e04⟩, e12⟩, e13⟩, e14⟩, e23⟩, e24⟩, e34⟩
    have hstep : ∀ a b : Fin 5, tf5AdjOfCode code (p5.getD a.1 0) (p5.getD b.1 0) = adj (eR (σ5 a)).1 (eR (σ5 b)).1 := by
      intro a b; rw [← hσ5 a, ← hσ5 b, hcode_adj]
    have hlt : ∀ u v : Fin 5, u < v → adj (eR (σ5 u)).1 (eR (σ5 v)).1 = tf7Adj k u.1 v.1 := by
      intro u v huv
      rw [← hstep]
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact absurd huv (by decide)
        | exact e01
        | exact e02
        | exact e03
        | exact e04
        | exact e12
        | exact e13
        | exact e14
        | exact e23
        | exact e24
        | exact e34
    have htsym : ∀ u v : Fin 5, tf7Adj k u.1 v.1 = tf7Adj k v.1 u.1 := by
      intro u v; unfold tf7Adj
      by_cases huv : u.1 = v.1
      · simp [huv]
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · have h1 : ¬ v.1 < u.1 := not_lt.mpr hlt.le
          have h2 : ¬ v.1 = u.1 := fun h => huv h.symm
          simp [huv, h2, hlt, h1]
        · have h1 : ¬ u.1 < v.1 := not_lt.mpr hgt.le
          have h2 : ¬ v.1 = u.1 := fun h => huv h.symm
          simp [huv, h2, hgt, h1]
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · exact hlt u v h
    · rw [h, hirr, tf7Adj_self]
    · rw [hsym, htsym]; exact hlt v u h
  -- Compute raw non-neighbor masks m_base r for r : Fin 5 (before S_4 permutation!)
  let mBase (r : Fin 5) : Nat :=
    (if !adj (eR (σ5 r)).1 (fk 0) then 1 else 0) +
    (if !adj (eR (σ5 r)).1 (fk 1) then 2 else 0) +
    (if !adj (eR (σ5 r)).1 (fk 2) then 4 else 0) +
    (if !adj (eR (σ5 r)).1 (fk 3) then 8 else 0)
  have hmBase_spec : ∀ r : Fin 5, mBase r < 16 ∧ 1 ≤ mBase r ∧
      pop4 (mBase r) ≤ (Finset.univ.filter (fun s : Fin 5 => tf7Adj k r.1 s.1 = true)).card := by
    intro r
    have hs := mask_encode_spec (fun a : Fin 4 => !adj (eR (σ5 r)).1 (fk a))
    have hbit0 : ∀ a : Fin 4, hasBit 0 a.1 = false := by decide
    have hne0 : 1 ≤ mBase r := by
      by_contra h0; have h0' : mBase r = 0 := by omega
      apply hnoK5
      refine ⟨fun t : Fin 5 => if h : t.1 < 4 then fk ⟨t.1, h⟩ else (eR (σ5 r)).1, fun t1 t2 ht => ?_⟩
      by_cases h1 : t1.1 < 4 <;> by_cases h2 : t2.1 < 4
      · simp only [dif_pos h1, dif_pos h2]; exact hfk _ _ (fun h => ht (Fin.ext (Fin.mk.inj h)))
      · simp only [dif_pos h1, dif_neg h2]; rw [hsym]
        have hb : hasBit (mBase r) t1.1 = !adj (eR (σ5 r)).1 (fk ⟨t1.1, h1⟩) := hs.2.1 ⟨t1.1, h1⟩
        rw [h0', show hasBit 0 t1.1 = false from hbit0 ⟨t1.1, h1⟩] at hb
        simpa using hb.symm
      · simp only [dif_neg h1, dif_pos h2]
        have hb : hasBit (mBase r) t2.1 = !adj (eR (σ5 r)).1 (fk ⟨t2.1, h2⟩) := hs.2.1 ⟨t2.1, h2⟩
        rw [h0', show hasBit 0 t2.1 = false from hbit0 ⟨t2.1, h2⟩] at hb
        simpa using hb.symm
      · exfalso; apply ht; ext; omega
    -- deg_G >= 4 => (4 - pop4) + deg_R >= 4 => pop4 <= deg_R!
    have hdegG := hdeg4 (eR (σ5 r)).1
    have hsplit : (Finset.univ.filter (fun u : Fin 9 => adj (eR (σ5 r)).1 u = true)).card =
        (Finset.univ.filter (fun a : Fin 4 => adj (eR (σ5 r)).1 (fk a) = true)).card +
        (Finset.univ.filter (fun s : Fin 5 => tf7Adj k r.1 s.1 = true)).card := by
      let NK := Finset.univ.filter (fun a : Fin 4 => adj (eR (σ5 r)).1 (fk a) = true)
      let NR := Finset.univ.filter (fun s : Fin 5 => tf7Adj k r.1 s.1 = true)
      have hdisj : Disjoint (NK.image fk) (NR.image (fun s => (eR (σ5 s)).1)) := by
        rw [Finset.disjoint_left]; intro u huK huR
        rcases Finset.mem_image.mp huK with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp huR with ⟨s, _, hsEq⟩
        exact hdisj_KR a s hsEq.symm
      have hU : NK.image fk ∪ NR.image (fun s => (eR (σ5 s)).1) =
          Finset.univ.filter (fun u : Fin 9 => adj (eR (σ5 r)).1 u = true) := by
        ext u; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, NK, NR]
        constructor
        · rintro (⟨a, ha, rfl⟩ | ⟨s, hs, rfl⟩)
          · exact ha
          · rwa [hR_base]
        · intro hu
          by_cases huK : u ∈ K
          · rcases Finset.mem_image.mp huK with ⟨a, -, rfl⟩; exact Or.inl ⟨a, hu, rfl⟩
          · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huK⟩
            let s : Fin 5 := σ5.symm (eR.symm ⟨u, huR⟩)
            have hsEq : (eR (σ5 s)).1 = u := by simp [s]
            exact Or.inr ⟨s, by rw [← hR_base, hsEq]; exact hu, hsEq⟩
      have hinjR : Function.Injective (fun s : Fin 5 => (eR (σ5 s)).1) := fun a b h =>
        σ5.injective (eR.injective (Subtype.ext h))
      rw [← hU, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hfk_inj, Finset.card_image_of_injective _ hinjR]
    have hK_compl : (Finset.univ.filter (fun a : Fin 4 => adj (eR (σ5 r)).1 (fk a) = true)).card +
        (Finset.univ.filter (fun a : Fin 4 => (!adj (eR (σ5 r)).1 (fk a)) = true)).card = 4 := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : Fin 4 => adj (eR (σ5 r)).1 (fk a) = true))
          (Finset.univ.filter (fun a : Fin 4 => (!adj (eR (σ5 r)).1 (fk a)) = true)) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; cases a2
      have hU : Finset.univ.filter (fun a : Fin 4 => adj (eR (σ5 r)).1 (fk a) = true) ∪
          Finset.univ.filter (fun a : Fin 4 => (!adj (eR (σ5 r)).1 (fk a)) = true) = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases adj (eR (σ5 r)).1 (fk a) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hU, Finset.card_fin]
    have hpop : pop4 (mBase r) =
        (Finset.univ.filter (fun a : Fin 4 => (!adj (eR (σ5 r)).1 (fk a)) = true)).card := hs.2.2
    refine ⟨hs.1, hne0, by omega⟩
  -- Helper: permMask4 preserves membership in masks_d and connects to σ4!
  have hperm_mask_eq : ∀ (p : Nat × Nat × Nat × Nat) (σ4 : Fin 4 ≃ Fin 4),
      (∀ i : Fin 4, (σ4 i).1 = applyPerm4 p i.1) →
      ∀ r : Fin 5,
        (if !adj (eR (σ5 r)).1 (fk (σ4 0)) then 1 else 0) +
        (if !adj (eR (σ5 r)).1 (fk (σ4 1)) then 2 else 0) +
        (if !adj (eR (σ5 r)).1 (fk (σ4 2)) then 4 else 0) +
        (if !adj (eR (σ5 r)).1 (fk (σ4 3)) then 8 else 0) = permMask4 p (mBase r) := by
    intro p σ4 hσ4 r
    have hs := (mask_encode_spec (fun a : Fin 4 => !adj (eR (σ5 r)).1 (fk a))).2.1
    unfold permMask4
    rw [show applyPerm4 p 0 = (σ4 0).1 from (hσ4 0).symm, show applyPerm4 p 1 = (σ4 1).1 from (hσ4 1).symm,
      show applyPerm4 p 2 = (σ4 2).1 from (hσ4 2).symm, show applyPerm4 p 3 = (σ4 3).1 from (hσ4 3).symm]
    have hs' : ∀ i : Fin 4, hasBit (mBase r) i.1 = !adj (eR (σ5 r)).1 (fk i) := hs
    rw [hs', hs', hs', hs']
  have hperm_pres : ∀ (p : Nat × Nat × Nat × Nat), p ∈ s4Perms →
      ∀ m : Nat,
        (m ∈ masks1 → permMask4 p m ∈ masks1) ∧
        (m ∈ masks2 → permMask4 p m ∈ masks2) ∧
        (m ∈ masks3 → permMask4 p m ∈ masks3) ∧
        (m ∈ masks4 → permMask4 p m ∈ masks4) := by
    have h : s4Perms.all (fun p =>
        (masks1.all fun m => permMask4 p m ∈ masks1) &&
        (masks2.all fun m => permMask4 p m ∈ masks2) &&
        (masks3.all fun m => permMask4 p m ∈ masks3) &&
        (masks4.all fun m => permMask4 p m ∈ masks4)) = true := by decide +kernel
    intro p hp m
    have h1 := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1 m, h1.1.1.2 m, h1.1.2 m, h1.2 m⟩
  have hrun' : ∀ p ∈ s4Perms, ∀ τ5 : Fin 5 ≃ Fin 5,
      (∀ u v : Fin 5, adj (eR (σ5 (τ5 u))).1 (eR (σ5 (τ5 v))).1 = tf7Adj k u.1 v.1) →
      checkTuple k (permMask4 p (mBase (τ5 0))) (permMask4 p (mBase (τ5 1))) (permMask4 p (mBase (τ5 2)))
        (permMask4 p (mBase (τ5 3))) (permMask4 p (mBase (τ5 4))) = true → False := by
    intro p hp τ5 hR hchk
    obtain ⟨σ4, hσ4⟩ := perm4_bijective p hp
    exact hrun_reindexed σ4 τ5 hR (checkTuple_congr (hperm_mask_eq p σ4 hσ4 (τ5 0))
      (hperm_mask_eq p σ4 hσ4 (τ5 1)) (hperm_mask_eq p σ4 hσ4 (τ5 2)) (hperm_mask_eq p σ4 hσ4 (τ5 3))
      (hperm_mask_eq p σ4 hσ4 (τ5 4)) hchk)
  clear hrun_reindexed hperm_mask_eq
  -- Dispatch on k ∈ {0, 1, 2, 3, 4, 5, 6}!
  have hm_mem : ∀ r : Fin 5, ∀ d : Nat,
      (Finset.univ.filter (fun s : Fin 5 => tf7Adj k r.1 s.1 = true)).card = d →
      (d = 1 → mBase r ∈ masks1) ∧ (d = 2 → mBase r ∈ masks2) ∧
      (d = 3 → mBase r ∈ masks3) ∧ (d = 4 → mBase r ∈ masks4) := fun r d hd => by
    have hs := hmBase_spec r
    exact mem_masks_of_pop hs.2.1 (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 0: K1_4, degs = [1, 1, 1, 1, 4]
    have h0 : mBase 0 ∈ masks1 := (hm_mem 0 1 (by decide +kernel)).1 rfl
    have h1 : mBase 1 ∈ masks1 := (hm_mem 1 1 (by decide +kernel)).1 rfl
    have h2 : mBase 2 ∈ masks1 := (hm_mem 2 1 (by decide +kernel)).1 rfl
    have h3 : mBase 3 ∈ masks1 := (hm_mem 3 1 (by decide +kernel)).1 rfl
    have h4 : mBase 4 ∈ masks4 := (hm_mem 4 4 (by decide +kernel)).2.2.2 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon11_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb := List.all_eq_true.mp chk_k0 q hq_mem
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).1 h2)) _ ((hperm_pres p hp _).1 h3)) _ ((hperm_pres p hp _).2.2.2 h4)
    simpa using hchk
  · -- k = 1: P3_K2, degs = [1, 1, 1, 1, 2]
    have h0 : mBase 0 ∈ masks1 := (hm_mem 0 1 (by decide +kernel)).1 rfl
    have h1 : mBase 1 ∈ masks1 := (hm_mem 1 1 (by decide +kernel)).1 rfl
    have h2 : mBase 2 ∈ masks1 := (hm_mem 2 1 (by decide +kernel)).1 rfl
    have h3 : mBase 3 ∈ masks1 := (hm_mem 3 1 (by decide +kernel)).1 rfl
    have h4 : mBase 4 ∈ masks2 := (hm_mem 4 2 (by decide +kernel)).2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon11_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb := List.all_eq_true.mp chk_k1 q hq_mem
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).1 h2)) _ ((hperm_pres p hp _).1 h3)) _ ((hperm_pres p hp _).2.1 h4)
    simpa using hchk
  · -- k = 2: S3_e, degs = [1, 1, 1, 2, 3]
    have h0 : mBase 0 ∈ masks1 := (hm_mem 0 1 (by decide +kernel)).1 rfl
    have h1 : mBase 1 ∈ masks1 := (hm_mem 1 1 (by decide +kernel)).1 rfl
    have h2 : mBase 2 ∈ masks1 := (hm_mem 2 1 (by decide +kernel)).1 rfl
    have h3 : mBase 3 ∈ masks2 := (hm_mem 3 2 (by decide +kernel)).2.1 rfl
    have h4 : mBase 4 ∈ masks3 := (hm_mem 4 3 (by decide +kernel)).2.2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon11_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb := List.all_eq_true.mp chk_k2 q hq_mem
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).1 h2)) _ ((hperm_pres p hp _).2.1 h3)) _ ((hperm_pres p hp _).2.2.1 h4)
    simpa using hchk
  · -- k = 3: P5, degs = [1, 1, 2, 2, 2]
    have h0 : mBase 0 ∈ masks1 := (hm_mem 0 1 (by decide +kernel)).1 rfl
    have h1 : mBase 1 ∈ masks1 := (hm_mem 1 1 (by decide +kernel)).1 rfl
    have h2 : mBase 2 ∈ masks2 := (hm_mem 2 2 (by decide +kernel)).2.1 rfl
    have h3 : mBase 3 ∈ masks2 := (hm_mem 3 2 (by decide +kernel)).2.1 rfl
    have h4 : mBase 4 ∈ masks2 := (hm_mem 4 2 (by decide +kernel)).2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon11_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb : checkBlock 3 q.1 q.2 masks2 masks2 masks2 false = true := by
      simp only [canonPairs11, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl
      · exact chk_k3_1
      · exact chk_k3_2
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).2.1 h2)) _ ((hperm_pres p hp _).2.1 h3)) _ ((hperm_pres p hp _).2.1 h4)
    simpa using hchk
  · -- k = 4: K23_e, degs = [1, 2, 2, 2, 3]
    have h0 : mBase 0 ∈ masks1 := (hm_mem 0 1 (by decide +kernel)).1 rfl
    have h1 : mBase 1 ∈ masks2 := (hm_mem 1 2 (by decide +kernel)).2.1 rfl
    have h2 : mBase 2 ∈ masks2 := (hm_mem 2 2 (by decide +kernel)).2.1 rfl
    have h3 : mBase 3 ∈ masks2 := (hm_mem 3 2 (by decide +kernel)).2.1 rfl
    have h4 : mBase 4 ∈ masks3 := (hm_mem 4 3 (by decide +kernel)).2.2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon12_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb : checkBlock 4 q.1 q.2 masks2 masks2 masks3 false = true := by
      simp only [canonPairs12, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl
      · exact chk_k4_1
      · exact chk_k4_2
      · exact chk_k4_3
      · exact chk_k4_4
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).2.1 h2)) _ ((hperm_pres p hp _).2.1 h3)) _ ((hperm_pres p hp _).2.2.1 h4)
    simpa using hchk
  · -- k = 5: K23, degs = [2, 2, 2, 3, 3], with swap(3, 4) symmetry so m3 <= m4!
    have h0 : mBase 0 ∈ masks2 := (hm_mem 0 2 (by decide +kernel)).2.1 rfl
    have h1 : mBase 1 ∈ masks2 := (hm_mem 1 2 (by decide +kernel)).2.1 rfl
    have h2 : mBase 2 ∈ masks2 := (hm_mem 2 2 (by decide +kernel)).2.1 rfl
    have h3 : mBase 3 ∈ masks3 := (hm_mem 3 3 (by decide +kernel)).2.2.1 rfl
    have h4 : mBase 4 ∈ masks3 := (hm_mem 4 3 (by decide +kernel)).2.2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon22_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    have hb : checkBlock 5 q.1 q.2 masks2 masks3 masks3 true = true := by
      simp only [canonPairs22, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk_k5_1
      · exact chk_k5_2
      · exact chk_k5_3
      · exact chk_k5_4
      · exact chk_k5_5
      · exact chk_k5_6
      · exact chk_k5_7
      · exact chk_k5_8
      · exact chk_k5_9
    by_cases hle34 : permMask4 p (mBase 3) ≤ permMask4 p (mBase 4)
    · apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
      dsimp only [Equiv.refl_apply]
      rw [hq_eq.1, hq_eq.2]
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
        _ ((hperm_pres p hp _).2.1 h2)) _ ((hperm_pres p hp _).2.2.1 h3)) _ ((hperm_pres p hp _).2.2.1 h4)
      have hnotgt : ¬ (permMask4 p (mBase 3) > permMask4 p (mBase 4)) := by omega
      simpa [hnotgt] using hchk
    · let τ : Fin 5 ≃ Fin 5 := Equiv.swap 3 4
      have hR_swap : ∀ u v : Fin 5, adj (eR (σ5 (τ u))).1 (eR (σ5 (τ v))).1 = tf7Adj 5 u.1 v.1 := by
        intro u v; rw [hR_base]; fin_cases u <;> fin_cases v <;> decide
      apply hrun' p hp τ hR_swap
      have hτ0 : τ 0 = 0 := by decide
      have hτ1 : τ 1 = 1 := by decide
      have hτ2 : τ 2 = 2 := by decide
      have hτ3 : τ 3 = 4 := by decide
      have hτ4 : τ 4 = 3 := by decide
      simp only [hτ0, hτ1, hτ2, hτ3, hτ4]
      rw [hq_eq.1, hq_eq.2]
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
        _ ((hperm_pres p hp _).2.1 h2)) _ ((hperm_pres p hp _).2.2.1 h4)) _ ((hperm_pres p hp _).2.2.1 h3)
      have hnotgt : ¬ (permMask4 p (mBase 4) > permMask4 p (mBase 3)) := by omega
      simpa [hnotgt] using hchk
  · -- k = 6: C5, degs = [2, 2, 2, 2, 2]
    have h0 : mBase 0 ∈ masks2 := (hm_mem 0 2 (by decide +kernel)).2.1 rfl
    have h1 : mBase 1 ∈ masks2 := (hm_mem 1 2 (by decide +kernel)).2.1 rfl
    have h2 : mBase 2 ∈ masks2 := (hm_mem 2 2 (by decide +kernel)).2.1 rfl
    have h3 : mBase 3 ∈ masks2 := (hm_mem 3 2 (by decide +kernel)).2.1 rfl
    have h4 : mBase 4 ∈ masks2 := (hm_mem 4 2 (by decide +kernel)).2.1 rfl
    have hcan := List.all_eq_true.mp (List.all_eq_true.mp canon22_ok (mBase 0) h0) (mBase 1) h1
    rw [List.any_eq_true] at hcan
    rcases hcan with ⟨p, hp, hq⟩; rw [List.any_eq_true] at hq
    rcases hq with ⟨q, hq_mem, hq_eq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
    apply hrun' p hp (Equiv.refl (Fin 5)) hR_base
    dsimp only [Equiv.refl_apply]
    rw [hq_eq.1, hq_eq.2]
    have hb : checkBlock 6 q.1 q.2 masks2 masks2 masks2 false = true := by
      simp only [canonPairs22, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk_k6_1
      · exact chk_k6_2
      · exact chk_k6_3
      · exact chk_k6_4
      · exact chk_k6_5
      · exact chk_k6_6
      · exact chk_k6_7
      · exact chk_k6_8
      · exact chk_k6_9
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      _ ((hperm_pres p hp _).2.1 h2)) _ ((hperm_pres p hp _).2.1 h3)) _ ((hperm_pres p hp _).2.1 h4)
    simpa using hchk

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4

open OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  classical
  intro rQ2 Q _ hrQ_lt hQ9 hnorm hdiam hnot4 hcrit hnojoin _ _ _ hnoMK4 hnoQ9
  let eQ : Fin 9 ≃ Q := (Q.equivFin.trans (finCongr hQ9)).symm
  let f : Fin 9 → OMA.S_mo_196319.Space 4 := fun i => (eQ i).1
  have hf_inj : Function.Injective f := fun i j h => eQ.injective (Subtype.ext h)
  have hf_Q : ∀ i : Fin 9, f i ∈ Q := fun i => (eQ i).2
  let adj : Fin 9 → Fin 9 → Bool := fun i j => decide (dist (f i) (f j) = 1)
  have hadj_t : ∀ i j : Fin 9, adj i j = true ↔ dist (f i) (f j) = 1 := fun i j => by
    simp [adj]
  have hadj_f : ∀ i j : Fin 9, adj i j = false → dist (f i) (f j) < 1 := fun i j hf' =>
    lt_of_le_of_ne (hdiam (f i) (hf_Q i) (f j) (hf_Q j)) (by simp [adj] at hf'; exact hf')
  refine nine_vertex_classification (adj := adj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; simp only [adj, dist_comm]
  · intro i; simp [adj]
  · rintro ⟨c, hc⟩; apply hnot4
    refine ⟨fun x => if hx : x ∈ Q then c (eQ.symm ⟨x, hx⟩) else 0, fun x hx y hy hd => ?_⟩
    simp only [dif_pos hx, dif_pos hy]
    exact hc _ _ ((hadj_t _ _).mpr (by simpa [f] using hd))
  · intro del
    obtain ⟨c, hc⟩ := hcrit (Q.erase (f del)) (Finset.erase_ssubset (hf_Q del))
    refine ⟨fun i => c (f i), fun i j hi hj hij => ?_⟩
    exact hc (f i) (Finset.mem_erase.mpr ⟨fun h => hi (hf_inj h), hf_Q i⟩)
      (f j) (Finset.mem_erase.mpr ⟨fun h => hj (hf_inj h), hf_Q j⟩) ((hadj_t i j).mp hij)
  · rintro ⟨P, ⟨i0, hi0⟩, ⟨j0, hj0⟩, hPR⟩
    let Ps : Finset (OMA.S_mo_196319.Space 4) := (Finset.univ.filter (fun i => P i = true)).image f
    let Rs : Finset (OMA.S_mo_196319.Space 4) := (Finset.univ.filter (fun i => P i = false)).image f
    apply hnojoin; refine ⟨Ps, Rs, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨f i0, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩)⟩
    · exact ⟨f j0, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩)⟩
    · rw [Finset.disjoint_left]; intro x hxP hxR
      rcases Finset.mem_image.mp hxP with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hxR with ⟨j, hj, hEq⟩
      have hij : i = j := hf_inj hEq.symm
      rw [hij] at hi
      have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2
      rw [h1] at h2; cases h2
    · ext x; simp only [Finset.mem_union, Ps, Rs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact hf_Q i
      · intro hx
        let i := eQ.symm ⟨x, hx⟩
        have hfi : f i = x := by simp [f, i]
        cases hPi : P i
        · exact Or.inr ⟨i, hPi, hfi⟩
        · exact Or.inl ⟨i, hPi, hfi⟩
    · intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact (hadj_t i j).mp (hPR i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · rintro ⟨a, b, ha, hb, hdisj⟩
    exact no_disjoint_K4_K3_sphere4 hrQ_lt (fun i => hnorm _ (hf_Q (a i))) (fun j => hnorm _ (hf_Q (b j)))
      (fun i j hij => (hadj_t _ _).mp (ha i j hij))
      (fun i j hij => (hadj_t _ _).mp (hb i j hij))
      (fun i j hEq => hdisj i j (hf_inj hEq))
      (fun i j => hdiam _ (hf_Q (a i)) _ (hf_Q (b j)))
  · rintro ⟨v, hvinj, hcl, h0, hsh⟩
    apply hnoMK4
    refine ⟨fun i => f (v i), hf_inj.comp hvinj, fun i => hf_Q (v i),
      fun i j hij => (hadj_t _ _).mp (hcl i j hij),
      fun i => ⟨(hadj_t _ _).mp (h0 i).1, hadj_f _ _ (h0 i).2⟩,
      fun i j => ?_⟩
    have h1 := hsh i j
    split_ifs at h1 ⊢
    · exact hadj_f _ _ h1
    · exact (hadj_t _ _).mp h1
  · rintro ⟨v, hvinj, he, hn⟩
    apply hnoQ9
    refine ⟨fun i => f (v i), hf_inj.comp hvinj, fun i => hf_Q (v i),
      fun q hq => (hadj_t _ _).mp (he q hq),
      fun q hq => hadj_f _ _ (hn q hq)⟩
