import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2 (4-colorability of finite unit-diameter
sets in 3-dimensional Euclidean space) via Gale's regular octahedron enclosure (using a
1-dimensional intermediate-value rotation around the z-axis), 3 coordinate sign flips into
the rational Grunbaum truncated octahedron K = {|x|+|y|+|z| <= 13/15, x,y,z <= 1/2}, a
4-piece polyhedral partition of K into P0, P1, P2, P3, and the 3-step Bauer maximum
principle verified against exact integer-scaled vertices via decide +kernel.
-/

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

abbrev E3 := Space 3
abbrev VecZ := ℤ × ℤ × ℤ

private noncomputable def mkE3 (x y z : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

private lemma mkE3_0 (x y z : ℝ) : mkE3 x y z 0 = x := rfl
private lemma mkE3_1 (x y z : ℝ) : mkE3 x y z 1 = y := rfl
private lemma mkE3_2 (x y z : ℝ) : mkE3 x y z 2 = z := rfl

private lemma e3_norm_sq (p : E3) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma e3_dist_sq (p q : E3) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, e3_norm_sq]
  rfl

private def dotZ (a : VecZ) (p : E3) : ℝ :=
  (a.1 : ℝ) * p 0 + (a.2.1 : ℝ) * p 1 + (a.2.2 : ℝ) * p 2

private lemma dotZ_add (a : VecZ) (p q : E3) : dotZ a (p + q) = dotZ a p + dotZ a q := by
  simp only [dotZ, PiLp.add_apply]; ring

private lemma dotZ_sub (a : VecZ) (p q : E3) : dotZ a (p - q) = dotZ a p - dotZ a q := by
  simp only [dotZ, PiLp.sub_apply]; ring

private lemma dotZ_smul (a : VecZ) (t : ℝ) (p : E3) : dotZ a (t • p) = t * dotZ a p := by
  simp only [dotZ, PiLp.smul_apply, smul_eq_mul]; ring

private def dotZZ (a b : VecZ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def crossZ (a b : VecZ) : VecZ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

private def det3Z (a b c : VecZ) : ℤ :=
  dotZZ c (crossZ a b)

private def cramerNum (a b c : VecZ) (ra rb rc : ℤ) : VecZ :=
  let c1 : VecZ := (ra, rb, rc)
  let c2 : VecZ := (a.2.1, b.2.1, c.2.1)
  let c3 : VecZ := (a.2.2, b.2.2, c.2.2)
  let c0 : VecZ := (a.1, b.1, c.1)
  (det3Z c1 c2 c3, det3Z c0 c1 c3, det3Z c0 c2 c1)

private lemma cramer_eq (a b c : VecZ) (ra rb rc : ℤ) (p : E3)
    (ha : dotZ a p = (ra : ℝ)) (hb : dotZ b p = (rb : ℝ)) (hc : dotZ c p = (rc : ℝ)) :
    let D : ℝ := (det3Z a b c : ℝ)
    let n := cramerNum a b c ra rb rc
    D * p 0 = (n.1 : ℝ) ∧ D * p 1 = (n.2.1 : ℝ) ∧ D * p 2 = (n.2.2 : ℝ) := by
  dsimp only
  have h1 :
      (det3Z a b c : ℝ) * p 0 - ((cramerNum a b c ra rb rc).1 : ℝ) =
      ((b.2.1 : ℝ) * c.2.2 - b.2.2 * c.2.1) * (dotZ a p - ra) +
      ((c.2.1 : ℝ) * a.2.2 - c.2.2 * a.2.1) * (dotZ b p - rb) +
      ((a.2.1 : ℝ) * b.2.2 - a.2.2 * b.2.1) * (dotZ c p - rc) := by
    simp only [det3Z, cramerNum, dotZZ, crossZ, dotZ]
    push_cast
    ring
  have h2 :
      (det3Z a b c : ℝ) * p 1 - ((cramerNum a b c ra rb rc).2.1 : ℝ) =
      ((b.2.2 : ℝ) * c.1 - b.1 * c.2.2) * (dotZ a p - ra) +
      ((c.2.2 : ℝ) * a.1 - c.1 * a.2.2) * (dotZ b p - rb) +
      ((a.2.2 : ℝ) * b.1 - a.1 * b.2.2) * (dotZ c p - rc) := by
    simp only [det3Z, cramerNum, dotZZ, crossZ, dotZ]
    push_cast
    ring
  have h3 :
      (det3Z a b c : ℝ) * p 2 - ((cramerNum a b c ra rb rc).2.2 : ℝ) =
      ((b.1 : ℝ) * c.2.1 - b.2.1 * c.1) * (dotZ a p - ra) +
      ((c.1 : ℝ) * a.2.1 - c.2.1 * a.1) * (dotZ b p - rb) +
      ((a.1 : ℝ) * b.2.1 - a.2.1 * b.1) * (dotZ c p - rc) := by
    simp only [det3Z, cramerNum, dotZZ, crossZ, dotZ]
    push_cast
    ring
  rw [ha, hb, hc] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

private def InPoly (A : Fin 14 → VecZ) (b : Fin 14 → ℤ) (p : E3) : Prop :=
  ∀ i : Fin 14, dotZ (A i) p ≤ (b i : ℝ)

private lemma push_along_dir (A : Fin 14 → VecZ) (b : Fin 14 → ℤ)
    (hbdd : ∀ x : E3, InPoly A b x → ‖x‖ ≤ 200)
    (p d q : E3) (hp : InPoly A b p) (hd : d ≠ 0) :
    ∃ (p' : E3) (i : Fin 14),
      InPoly A b p' ∧
      ‖p - q‖ ^ 2 ≤ ‖p' - q‖ ^ 2 ∧
      dotZ (A i) p' = (b i : ℝ) ∧
      dotZ (A i) d ≠ 0 ∧
      ∀ j : Fin 14, dotZ (A j) p = (b j : ℝ) → dotZ (A j) d = 0 → dotZ (A j) p' = (b j : ℝ) := by
  let Spos : Finset (Fin 14) := Finset.univ.filter (fun i => 0 < dotZ (A i) d)
  let Sneg : Finset (Fin 14) := Finset.univ.filter (fun i => dotZ (A i) d < 0)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hSpos : Spos.Nonempty := by
    by_contra hemp
    have hall : ∀ i : Fin 14, dotZ (A i) d ≤ 0 := by
      intro i
      by_contra hlt
      push Not at hlt
      exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
    let t : ℝ := (201 + ‖p‖) / ‖d‖
    have ht_pos : 0 < t := div_pos (by linarith [norm_nonneg p]) hd_pos
    have hin : InPoly A b (p + t • d) := by
      intro i
      rw [dotZ_add, dotZ_smul]
      have h1 := hp i
      have h2 : t * dotZ (A i) d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hall i)
      linarith
    have hle := hbdd (p + t • d) hin
    have htri : ‖t • d‖ ≤ ‖p + t • d‖ + ‖p‖ := by
      have hsub : t • d = (p + t • d) - p := by abel
      calc
        ‖t • d‖ = ‖(p + t • d) - p‖ := congrArg norm hsub
        _ ≤ ‖p + t • d‖ + ‖p‖ := norm_sub_le (p + t • d) p
    have htd : ‖t • d‖ = 201 + ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [t]
      exact div_mul_cancel₀ (201 + ‖p‖) hd_pos.ne'
    linarith
  have hSneg : Sneg.Nonempty := by
    by_contra hemp
    have hall : ∀ i : Fin 14, 0 ≤ dotZ (A i) d := by
      intro i
      by_contra hlt
      push Not at hlt
      exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
    let t : ℝ := (201 + ‖p‖) / ‖d‖
    have ht_pos : 0 < t := div_pos (by linarith [norm_nonneg p]) hd_pos
    have hin : InPoly A b (p - t • d) := by
      intro i
      rw [dotZ_sub, dotZ_smul]
      have h1 := hp i
      have h2 : 0 ≤ t * dotZ (A i) d := mul_nonneg ht_pos.le (hall i)
      linarith
    have hle := hbdd (p - t • d) hin
    have htri : ‖t • d‖ ≤ ‖p - t • d‖ + ‖p‖ := by
      have hsub : t • d = p - (p - t • d) := by abel
      calc
        ‖t • d‖ = ‖p - (p - t • d)‖ := congrArg norm hsub
        _ ≤ ‖p‖ + ‖p - t • d‖ := norm_sub_le p (p - t • d)
        _ = ‖p - t • d‖ + ‖p‖ := add_comm _ _
    have htd : ‖t • d‖ = 201 + ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [t]
      exact div_mul_cancel₀ (201 + ‖p‖) hd_pos.ne'
    linarith
  let fpos : Fin 14 → ℝ := fun i => ((b i : ℝ) - dotZ (A i) p) / dotZ (A i) d
  let fneg : Fin 14 → ℝ := fun i => ((b i : ℝ) - dotZ (A i) p) / (-dotZ (A i) d)
  obtain ⟨ip, hip_mem, hip_min⟩ := Finset.exists_min_image Spos fpos hSpos
  obtain ⟨in_, hin_mem, hin_min⟩ := Finset.exists_min_image Sneg fneg hSneg
  have hip_pos : 0 < dotZ (A ip) d := (Finset.mem_filter.mp hip_mem).2
  have hin_neg : dotZ (A in_) d < 0 := (Finset.mem_filter.mp hin_mem).2
  let tp : ℝ := fpos ip
  let tn : ℝ := fneg in_
  have htp_nn : 0 ≤ tp := div_nonneg (by linarith [hp ip]) hip_pos.le
  have htn_nn : 0 ≤ tn := div_nonneg (by linarith [hp in_]) (by linarith)
  let p1 : E3 := p + tp • d
  let p2 : E3 := p - tn • d
  have hp1_in : InPoly A b p1 := by
    intro k
    rw [dotZ_add, dotZ_smul]
    by_cases hk : 0 < dotZ (A k) d
    · have hle : tp ≤ fpos k := hip_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hmul := mul_le_mul_of_nonneg_right hle hk.le
      simp only [fpos] at hmul
      rw [div_mul_cancel₀ _ hk.ne'] at hmul
      linarith
    · push Not at hk
      have hmul : tp * dotZ (A k) d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htp_nn hk
      linarith [hp k]
  have hp2_in : InPoly A b p2 := by
    intro k
    rw [dotZ_sub, dotZ_smul]
    by_cases hk : dotZ (A k) d < 0
    · have hle : tn ≤ fneg k := hin_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hpos_neg : 0 < -dotZ (A k) d := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hpos_neg.le
      simp only [fneg] at hmul
      rw [div_mul_cancel₀ _ hpos_neg.ne'] at hmul
      linarith
    · push Not at hk
      have hmul : 0 ≤ tn * dotZ (A k) d := mul_nonneg htn_nn hk
      linarith [hp k]
  have hp1_eq : dotZ (A ip) p1 = (b ip : ℝ) := by
    rw [dotZ_add, dotZ_smul]
    simp only [tp, fpos]
    rw [div_mul_cancel₀ _ hip_pos.ne']
    ring
  have hp2_eq : dotZ (A in_) p2 = (b in_ : ℝ) := by
    rw [dotZ_sub, dotZ_smul]
    simp only [tn, fneg]
    have hne : -dotZ (A in_) d ≠ 0 := by linarith
    have hmul : (((b in_ : ℝ) - dotZ (A in_) p) / (-dotZ (A in_) d)) * dotZ (A in_) d =
        -(((b in_ : ℝ) - dotZ (A in_) p) / (-dotZ (A in_) d) * (-dotZ (A in_) d)) := by ring
    rw [hmul, div_mul_cancel₀ _ hne]
    ring
  have hkeep1 : ∀ j : Fin 14, dotZ (A j) p = (b j : ℝ) → dotZ (A j) d = 0 →
      dotZ (A j) p1 = (b j : ℝ) := by
    intro j hj1 hj2
    rw [dotZ_add, dotZ_smul, hj1, hj2, mul_zero, add_zero]
  have hkeep2 : ∀ j : Fin 14, dotZ (A j) p = (b j : ℝ) → dotZ (A j) d = 0 →
      dotZ (A j) p2 = (b j : ℝ) := by
    intro j hj1 hj2
    rw [dotZ_sub, dotZ_smul, hj1, hj2, mul_zero, sub_zero]
  have hconv : ‖p - q‖ ^ 2 ≤ ‖p1 - q‖ ^ 2 ∨ ‖p - q‖ ^ 2 ≤ ‖p2 - q‖ ^ 2 := by
    by_cases htp0 : tp = 0
    · left
      have : p1 = p := by simp [p1, htp0]
      rw [this]
    · have htp_pos : 0 < tp := lt_of_le_of_ne htp_nn (Ne.symm htp0)
      have h1 : ‖p1 - q‖ ^ 2 = ‖p - q‖ ^ 2 + 2 * tp * ⟪p - q, d⟫ + tp ^ 2 * ‖d‖ ^ 2 := by
        have hsub : p1 - q = (p - q) + tp • d := by simp only [p1]; abel
        rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg htp_nn, real_inner_smul_right]
        ring
      have h2 : ‖p2 - q‖ ^ 2 = ‖p - q‖ ^ 2 - 2 * tn * ⟪p - q, d⟫ + tn ^ 2 * ‖d‖ ^ 2 := by
        have hsub : p2 - q = (p - q) - tn • d := by simp only [p2]; abel
        rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg htn_nn, real_inner_smul_right]
        ring
      have hcomb :
          tn * ‖p1 - q‖ ^ 2 + tp * ‖p2 - q‖ ^ 2 =
          (tp + tn) * ‖p - q‖ ^ 2 + tp * tn * (tp + tn) * ‖d‖ ^ 2 := by
        rw [h1, h2]; ring
      have hnn : 0 ≤ tp * tn * (tp + tn) * ‖d‖ ^ 2 := by positivity
      by_contra hboth
      push Not at hboth
      have ha : tn * ‖p1 - q‖ ^ 2 ≤ tn * ‖p - q‖ ^ 2 := mul_le_mul_of_nonneg_left hboth.1.le htn_nn
      have hb : tp * ‖p2 - q‖ ^ 2 < tp * ‖p - q‖ ^ 2 := mul_lt_mul_of_pos_left hboth.2 htp_pos
      linarith
  rcases hconv with hle1 | hle2
  · exact ⟨p1, ip, hp1_in, hle1, hp1_eq, hip_pos.ne', hkeep1⟩
  · exact ⟨p2, in_, hp2_in, hle2, hp2_eq, hin_neg.ne, hkeep2⟩

private lemma poly_max_at_triple (A : Fin 14 → VecZ) (b : Fin 14 → ℤ)
    (hbdd : ∀ x : E3, InPoly A b x → ‖x‖ ≤ 200)
    (p q : E3) (hp : InPoly A b p) :
    ∃ (v : E3) (i1 i2 i3 : Fin 14),
      i1 < i2 ∧ i2 < i3 ∧
      InPoly A b v ∧
      ‖p - q‖ ^ 2 ≤ ‖v - q‖ ^ 2 ∧
      det3Z (A i1) (A i2) (A i3) ≠ 0 ∧
      dotZ (A i1) v = (b i1 : ℝ) ∧
      dotZ (A i2) v = (b i2 : ℝ) ∧
      dotZ (A i3) v = (b i3 : ℝ) := by
  let d1 : E3 := mkE3 1 0 0
  have hd1 : d1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : E3 => x 0) h
    simp [d1, mkE3_0] at h0
  obtain ⟨p1, j1, hp1_in, hp1_le, hp1_eq, hj1_nz, _⟩ :=
    push_along_dir A b hbdd p d1 q hp hd1
  have ha1_ne : (A j1).1 ≠ 0 := by
    intro h0
    apply hj1_nz
    simp [dotZ, d1, mkE3_0, mkE3_1, mkE3_2, h0]
  let d2 : E3 := mkE3 (-(A j1).2.1 : ℝ) ((A j1).1 : ℝ) 0
  have hd2_ne : d2 ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp only [d2, mkE3_1, PiLp.zero_apply] at h1
    exact ha1_ne (Int.cast_eq_zero.mp h1)
  have hd2_orth : dotZ (A j1) d2 = 0 := by
    simp only [dotZ, d2, mkE3_0, mkE3_1, mkE3_2]
    ring
  obtain ⟨p2, j2, hp2_in, hp2_le, hp2_eq2, hj2_nz, hkeep2⟩ :=
    push_along_dir A b hbdd p1 d2 q hp1_in hd2_ne
  have hp2_eq1 : dotZ (A j1) p2 = (b j1 : ℝ) := hkeep2 j1 hp1_eq hd2_orth
  let c12 : VecZ := crossZ (A j1) (A j2)
  let d3 : E3 := mkE3 (c12.1 : ℝ) (c12.2.1 : ℝ) (c12.2.2 : ℝ)
  have hd3_ne : d3 ≠ 0 := by
    intro h
    have hc0 : (c12.1 : ℝ) = 0 := by simpa [d3, mkE3_0] using congrArg (fun x : E3 => x 0) h
    have hc1 : (c12.2.1 : ℝ) = 0 := by simpa [d3, mkE3_1] using congrArg (fun x : E3 => x 1) h
    have hc2 : (c12.2.2 : ℝ) = 0 := by simpa [d3, mkE3_2] using congrArg (fun x : E3 => x 2) h
    have hident :
        ((A j1).1 : ℝ) * dotZ (A j2) d2 =
        ((A j2).1 : ℝ) * dotZ (A j1) d2 + (c12.2.2 : ℝ) * d2 1 - (c12.2.1 : ℝ) * d2 2 := by
      simp only [dotZ, c12, crossZ]
      push_cast
      ring
    rw [hd2_orth, hc2, hc1] at hident
    have hprod0 : ((A j1).1 : ℝ) * dotZ (A j2) d2 = 0 := by linarith
    have ha1_r : ((A j1).1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha1_ne
    exact hj2_nz ((mul_eq_zero.mp hprod0).resolve_left ha1_r)
  have hd3_orth1 : dotZ (A j1) d3 = 0 := by
    simp only [dotZ, d3, c12, crossZ, mkE3_0, mkE3_1, mkE3_2]
    push_cast; ring
  have hd3_orth2 : dotZ (A j2) d3 = 0 := by
    simp only [dotZ, d3, c12, crossZ, mkE3_0, mkE3_1, mkE3_2]
    push_cast; ring
  obtain ⟨p3, j3, hp3_in, hp3_le, hp3_eq3, hj3_nz, hkeep3⟩ :=
    push_along_dir A b hbdd p2 d3 q hp2_in hd3_ne
  have hp3_eq1 : dotZ (A j1) p3 = (b j1 : ℝ) := hkeep3 j1 hp2_eq1 hd3_orth1
  have hp3_eq2 : dotZ (A j2) p3 = (b j2 : ℝ) := hkeep3 j2 hp2_eq2 hd3_orth2
  have hdet_ne : det3Z (A j1) (A j2) (A j3) ≠ 0 := by
    intro h0
    apply hj3_nz
    have heq : dotZ (A j3) d3 = (det3Z (A j1) (A j2) (A j3) : ℝ) := by
      simp only [dotZ, d3, c12, det3Z, dotZZ, crossZ, mkE3_0, mkE3_1, mkE3_2]
      push_cast; ring
    rw [heq, h0]
    simp
  have hle_tot : ‖p - q‖ ^ 2 ≤ ‖p3 - q‖ ^ 2 := (hp1_le.trans hp2_le).trans hp3_le
  have hdet_swap12 : ∀ u v w : VecZ, det3Z v u w = -det3Z u v w := by
    intro u v w; simp only [det3Z, dotZZ, crossZ]; ring
  have hdet_swap23 : ∀ u v w : VecZ, det3Z u w v = -det3Z u v w := by
    intro u v w; simp only [det3Z, dotZZ, crossZ]; ring
  have hdet_self12 : ∀ u w : VecZ, det3Z u u w = 0 := by
    intro u w; simp only [det3Z, dotZZ, crossZ]; ring
  have hdet_self13 : ∀ u v : VecZ, det3Z u v u = 0 := by
    intro u v; simp only [det3Z, dotZZ, crossZ]; ring
  have hdet_self23 : ∀ u v : VecZ, det3Z u v v = 0 := by
    intro u v; simp only [det3Z, dotZZ, crossZ]; ring
  have h12 : j1 ≠ j2 := fun h => hdet_ne (h ▸ hdet_self12 (A j1) (A j3))
  have h13 : j1 ≠ j3 := fun h => hdet_ne (h ▸ hdet_self13 (A j1) (A j2))
  have h23 : j2 ≠ j3 := fun h => hdet_ne (h ▸ hdet_self23 (A j1) (A j2))
  rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
  rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
  rcases lt_or_gt_of_ne h23 with h23' | h23'
  · exact ⟨p3, j1, j2, j3, h12', h23', hp3_in, hle_tot, hdet_ne, hp3_eq1, hp3_eq2, hp3_eq3⟩
  · exact ⟨p3, j1, j3, j2, h13', h23', hp3_in, hle_tot,
      by rw [hdet_swap23]; exact neg_ne_zero.mpr hdet_ne, hp3_eq1, hp3_eq3, hp3_eq2⟩
  · exact False.elim (lt_asymm (h12'.trans h23') h13')
  · exact ⟨p3, j3, j1, j2, h13', h12', hp3_in, hle_tot,
      by rw [hdet_swap12, hdet_swap23]; simpa using hdet_ne, hp3_eq3, hp3_eq1, hp3_eq2⟩
  · exact ⟨p3, j2, j1, j3, h12', h13', hp3_in, hle_tot,
      by rw [hdet_swap12]; exact neg_ne_zero.mpr hdet_ne, hp3_eq2, hp3_eq1, hp3_eq3⟩
  · exact False.elim (lt_asymm (h23'.trans h12') h13')
  · exact ⟨p3, j2, j3, j1, h23', h13', hp3_in, hle_tot,
      by rw [hdet_swap23, hdet_swap12]; simpa using hdet_ne, hp3_eq2, hp3_eq3, hp3_eq1⟩
  · exact ⟨p3, j3, j2, j1, h23', h12', hp3_in, hle_tot,
      by rw [hdet_swap12, hdet_swap23, hdet_swap12]; simpa using hdet_ne, hp3_eq3, hp3_eq2, hp3_eq1⟩

private def intLe (a b : ℤ) : Bool :=
  match Int.sub b a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private def intLt (a b : ℤ) : Bool :=
  intLe (Int.add a 1) b

private lemma intLe_iff (a b : ℤ) : intLe a b = true ↔ a ≤ b := by
  unfold intLe
  change (match b - a with | Int.ofNat _ => true | Int.negSucc _ => false) = true ↔ a ≤ b
  cases h : b - a with
  | ofNat n =>
    simp only [true_iff]
    have hnn : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    linarith
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    linarith

private lemma intLt_iff (a b : ℤ) : intLt a b = true ↔ a < b := by
  unfold intLt
  rw [intLe_iff]
  change a + 1 ≤ b ↔ a < b
  omega

private def range14 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

private def A0N : ℕ → VecZ
  | 0 => (1, 1, 1) | 1 => (1, 1, -1) | 2 => (1, -1, 1) | 3 => (1, -1, -1)
  | 4 => (-1, 1, 1) | 5 => (-1, 1, -1) | 6 => (-1, -1, 1) | 7 => (-1, -1, -1)
  | 8 => (1, 0, 0) | 9 => (0, 1, 0) | 10 => (0, 0, 1)
  | 11 => (-6, -1, -1) | 12 => (-1, -6, -1) | _ => (-1, -1, -6)

private def b0N : ℕ → ℤ
  | 0 => 104 | 1 => 104 | 2 => 104 | 3 => 104
  | 4 => 104 | 5 => 104 | 6 => 104 | 7 => 104
  | 8 => 60 | 9 => 60 | 10 => 60
  | _ => 45

private def A1N : ℕ → VecZ
  | 0 => (1, 1, 1) | 1 => (1, 1, -1) | 2 => (1, -1, 1) | 3 => (1, -1, -1)
  | 4 => (-1, 1, 1) | 5 => (-1, 1, -1) | 6 => (-1, -1, 1) | 7 => (-1, -1, -1)
  | 8 => (1, 0, 0) | 9 => (0, 1, 0) | 10 => (0, 0, 1)
  | 11 => (6, 1, 1) | 12 => (1, -1, 0) | _ => (1, 0, -1)

private def b1N : ℕ → ℤ
  | 0 => 104 | 1 => 104 | 2 => 104 | 3 => 104
  | 4 => 104 | 5 => 104 | 6 => 104 | 7 => 104
  | 8 => 60 | 9 => 60 | 10 => 60
  | 11 => -45 | 12 => 0 | _ => 0

private def A0 (i : Fin 14) : VecZ := A0N i.1
private def b0 (i : Fin 14) : ℤ := b0N i.1
private def A1 (i : Fin 14) : VecZ := A1N i.1
private def b1 (i : Fin 14) : ℤ := b1N i.1

private def verts0 : List VecZ := [
  (-1192, 1272, 3360), (-1192, 3360, 1272), (-840, -840, 3360), (-840, 3360, -840),
  (-315, -315, -315), (0, 2464, 3360), (0, 3360, 2464), (1272, -1192, 3360),
  (1272, 3360, -1192), (2464, 0, 3360), (2464, 3360, 0), (3360, -1192, 1272),
  (3360, -840, -840), (3360, 0, 2464), (3360, 1272, -1192), (3360, 2464, 0)
]

private def verts1 : List VecZ := [
  (-17472, 0, 0), (-8736, -8736, 0), (-8736, 0, -8736), (-7392, 0, 10080),
  (-7392, 10080, 0), (-5824, -5824, -5824), (-3696, -3696, 10080), (-3696, 10080, -3696),
  (-3576, 3816, 10080), (-3576, 10080, 3816), (-2520, -2520, 10080), (-2520, 10080, -2520),
  (-945, -945, -945)
]

private def tripleFeasibleN (A : ℕ → VecZ) (b : ℕ → ℤ) (i1 i2 i3 : ℕ) : Bool :=
  let D := det3Z (A i1) (A i2) (A i3)
  if D == 0 then false
  else
    let n := cramerNum (A i1) (A i2) (A i3) (b i1) (b i2) (b i3)
    range14.all (fun k =>
      let lhs := dotZZ (A k) n
      let rhs := Int.mul (b k) D
      if intLt 0 D then intLe lhs rhs else intLe rhs lhs)

private def tripleInVertsN (A : ℕ → VecZ) (b : ℕ → ℤ) (scale : ℤ) (vs : List VecZ)
    (i1 i2 i3 : ℕ) : Bool :=
  let D := det3Z (A i1) (A i2) (A i3)
  let n := cramerNum (A i1) (A i2) (A i3) (b i1) (b i2) (b i3)
  vs.any (fun v =>
    (Int.mul scale n.1 == Int.mul v.1 D) &&
    (Int.mul scale n.2.1 == Int.mul v.2.1 D) &&
    (Int.mul scale n.2.2 == Int.mul v.2.2 D))

private def checkRow (A : ℕ → VecZ) (b : ℕ → ℤ) (scale : ℤ) (vs : List VecZ) (i1 : ℕ) : Bool :=
  (range14.drop (i1 + 1)).all (fun i2 =>
    (range14.drop (i2 + 1)).all (fun i3 =>
      if tripleFeasibleN A b i1 i2 i3 then tripleInVertsN A b scale vs i1 i2 i3 else true))

private def checkVertsDiam (scale : ℤ) (vs : List VecZ) : Bool :=
  let bound := Int.mul 14400 (Int.mul scale scale)
  vs.all (fun u =>
    vs.all (fun v =>
      let dx := Int.sub u.1 v.1
      let dy := Int.sub u.2.1 v.2.1
      let dz := Int.sub u.2.2 v.2.2
      intLt (Int.add (Int.add (Int.mul dx dx) (Int.mul dy dy)) (Int.mul dz dz)) bound))

private theorem hrow0_0 : checkRow A0N b0N 56 verts0 0 = true := by decide +kernel
private theorem hrow0_1 : checkRow A0N b0N 56 verts0 1 = true := by decide +kernel
private theorem hrow0_2 : checkRow A0N b0N 56 verts0 2 = true := by decide +kernel
private theorem hrow0_3 : checkRow A0N b0N 56 verts0 3 = true := by decide +kernel
private theorem hrow0_4 : checkRow A0N b0N 56 verts0 4 = true := by decide +kernel
private theorem hrow0_5 : checkRow A0N b0N 56 verts0 5 = true := by decide +kernel
private theorem hrow0_6 : checkRow A0N b0N 56 verts0 6 = true := by decide +kernel
private theorem hrow0_7 : checkRow A0N b0N 56 verts0 7 = true := by decide +kernel
private theorem hrow0_8 : checkRow A0N b0N 56 verts0 8 = true := by decide +kernel
private theorem hrow0_9 : checkRow A0N b0N 56 verts0 9 = true := by decide +kernel
private theorem hrow0_10 : checkRow A0N b0N 56 verts0 10 = true := by decide +kernel
private theorem hrow0_11 : checkRow A0N b0N 56 verts0 11 = true := by decide +kernel

private theorem hrow1_0 : checkRow A1N b1N 168 verts1 0 = true := by decide +kernel
private theorem hrow1_1 : checkRow A1N b1N 168 verts1 1 = true := by decide +kernel
private theorem hrow1_2 : checkRow A1N b1N 168 verts1 2 = true := by decide +kernel
private theorem hrow1_3 : checkRow A1N b1N 168 verts1 3 = true := by decide +kernel
private theorem hrow1_4 : checkRow A1N b1N 168 verts1 4 = true := by decide +kernel
private theorem hrow1_5 : checkRow A1N b1N 168 verts1 5 = true := by decide +kernel
private theorem hrow1_6 : checkRow A1N b1N 168 verts1 6 = true := by decide +kernel
private theorem hrow1_7 : checkRow A1N b1N 168 verts1 7 = true := by decide +kernel
private theorem hrow1_8 : checkRow A1N b1N 168 verts1 8 = true := by decide +kernel
private theorem hrow1_9 : checkRow A1N b1N 168 verts1 9 = true := by decide +kernel
private theorem hrow1_10 : checkRow A1N b1N 168 verts1 10 = true := by decide +kernel
private theorem hrow1_11 : checkRow A1N b1N 168 verts1 11 = true := by decide +kernel

private theorem hcheck_diam0 : checkVertsDiam 56 verts0 = true := by decide +kernel
private theorem hcheck_diam1 : checkVertsDiam 168 verts1 = true := by decide +kernel

private lemma hrows0 : ∀ i : Fin 14, checkRow A0N b0N 56 verts0 i.1 = true := by
  intro i
  fin_cases i
  · exact hrow0_0
  · exact hrow0_1
  · exact hrow0_2
  · exact hrow0_3
  · exact hrow0_4
  · exact hrow0_5
  · exact hrow0_6
  · exact hrow0_7
  · exact hrow0_8
  · exact hrow0_9
  · exact hrow0_10
  · exact hrow0_11
  · decide +kernel
  · decide +kernel

private lemma hrows1 : ∀ i : Fin 14, checkRow A1N b1N 168 verts1 i.1 = true := by
  intro i
  fin_cases i
  · exact hrow1_0
  · exact hrow1_1
  · exact hrow1_2
  · exact hrow1_3
  · exact hrow1_4
  · exact hrow1_5
  · exact hrow1_6
  · exact hrow1_7
  · exact hrow1_8
  · exact hrow1_9
  · exact hrow1_10
  · exact hrow1_11
  · decide +kernel
  · decide +kernel

private lemma mem_range14_drop {a b : ℕ} (hab : a < b) (hb : b < 14) :
    b ∈ range14.drop (a + 1) := by
  have h1 : range14 = List.range 14 := rfl
  rw [h1]
  have hlt : a + 1 ≤ b := by omega
  have hmem : b = (List.range 14)[b]'(by simp [hb]) := by simp
  have hidx : b - (a + 1) < ((List.range 14).drop (a + 1)).length := by simp; omega
  have hget : ((List.range 14).drop (a + 1))[b - (a + 1)]'hidx = b := by
    rw [List.getElem_drop]
    simp; omega
  rw [← hget]
  exact List.getElem_mem hidx

private lemma bdd_of_octa (A : Fin 14 → VecZ) (b : Fin 14 → ℤ)
    (h0 : A 0 = (1, 1, 1) ∧ b 0 = 104)
    (h1 : A 1 = (1, 1, -1) ∧ b 1 = 104)
    (h2 : A 2 = (1, -1, 1) ∧ b 2 = 104)
    (h3 : A 3 = (1, -1, -1) ∧ b 3 = 104)
    (h4 : A 4 = (-1, 1, 1) ∧ b 4 = 104)
    (h5 : A 5 = (-1, 1, -1) ∧ b 5 = 104)
    (h6 : A 6 = (-1, -1, 1) ∧ b 6 = 104)
    (h7 : A 7 = (-1, -1, -1) ∧ b 7 = 104)
    (x : E3) (hx : InPoly A b x) : ‖x‖ ≤ 200 := by
  have c0 : x 0 + x 1 + x 2 ≤ 104 := by
    have := hx 0; rw [h0.1, h0.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c1 : x 0 + x 1 - x 2 ≤ 104 := by
    have := hx 1; rw [h1.1, h1.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c2 : x 0 - x 1 + x 2 ≤ 104 := by
    have := hx 2; rw [h2.1, h2.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c3 : x 0 - x 1 - x 2 ≤ 104 := by
    have := hx 3; rw [h3.1, h3.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c4 : -x 0 + x 1 + x 2 ≤ 104 := by
    have := hx 4; rw [h4.1, h4.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c5 : -x 0 + x 1 - x 2 ≤ 104 := by
    have := hx 5; rw [h5.1, h5.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c6 : -x 0 - x 1 + x 2 ≤ 104 := by
    have := hx 6; rw [h6.1, h6.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have c7 : -x 0 - x 1 - x 2 ≤ 104 := by
    have := hx 7; rw [h7.1, h7.2] at this; simp only [dotZ] at this; norm_num at this; linarith
  have bx0 : -104 ≤ x 0 ∧ x 0 ≤ 104 := ⟨by linarith, by linarith⟩
  have bx1 : -104 ≤ x 1 ∧ x 1 ≤ 104 := ⟨by linarith, by linarith⟩
  have bx2 : -104 ≤ x 2 ∧ x 2 ≤ 104 := ⟨by linarith, by linarith⟩
  have s0 : (x 0) ^ 2 ≤ 104 ^ 2 := by nlinarith [bx0.1, bx0.2]
  have s1 : (x 1) ^ 2 ≤ 104 ^ 2 := by nlinarith [bx1.1, bx1.2]
  have s2 : (x 2) ^ 2 ≤ 104 ^ 2 := by nlinarith [bx2.1, bx2.2]
  have hsq : ‖x‖ ^ 2 ≤ 200 ^ 2 := by
    rw [e3_norm_sq]
    linarith
  nlinarith [norm_nonneg x]

private lemma poly_diam_lt (AN : ℕ → VecZ) (bN : ℕ → ℤ) (scale : ℤ) (vs : List VecZ)
    (hscale : 0 < scale)
    (hbdd : ∀ x : E3, InPoly (fun i => AN i.1) (fun i => bN i.1) x → ‖x‖ ≤ 200)
    (hrows : ∀ i : Fin 14, checkRow AN bN scale vs i.1 = true)
    (hdiam : checkVertsDiam scale vs = true)
    (p q : E3)
    (hp : InPoly (fun i => AN i.1) (fun i => bN i.1) p)
    (hq : InPoly (fun i => AN i.1) (fun i => bN i.1) q) :
    dist p q ^ 2 < 14400 := by
  let A : Fin 14 → VecZ := fun i => AN i.1
  let b : Fin 14 → ℤ := fun i => bN i.1
  have hv_mem : ∀ (v : E3) (i1 i2 i3 : Fin 14),
      i1 < i2 → i2 < i3 → InPoly A b v → det3Z (A i1) (A i2) (A i3) ≠ 0 →
      dotZ (A i1) v = (b i1 : ℝ) → dotZ (A i2) v = (b i2 : ℝ) → dotZ (A i3) v = (b i3 : ℝ) →
      ∃ u ∈ vs, (scale : ℝ) * v 0 = (u.1 : ℝ) ∧ (scale : ℝ) * v 1 = (u.2.1 : ℝ) ∧
        (scale : ℝ) * v 2 = (u.2.2 : ℝ) := by
    intro v i1 i2 i3 h12 h23 hv_in hD hv1 hv2 hv3
    set D : ℤ := det3Z (AN i1.1) (AN i2.1) (AN i3.1)
    set n : VecZ := cramerNum (AN i1.1) (AN i2.1) (AN i3.1) (bN i1.1) (bN i2.1) (bN i3.1)
    have hcram := cramer_eq (AN i1.1) (AN i2.1) (AN i3.1) (bN i1.1) (bN i2.1) (bN i3.1) v hv1 hv2 hv3
    have hfeas : tripleFeasibleN AN bN i1.1 i2.1 i3.1 = true := by
      dsimp only [tripleFeasibleN]
      have hbeq : (det3Z (AN i1.1) (AN i2.1) (AN i3.1) == 0) = false := beq_false_of_ne hD
      rw [hbeq]
      simp only [Bool.false_eq_true, ite_false, List.all_eq_true]
      intro k hk_mem
      have hk14 : k < 14 := by
        have : range14 = List.range 14 := rfl
        rw [this, List.mem_range] at hk_mem
        exact hk_mem
      have hk := hv_in ⟨k, hk14⟩
      have hdot : (dotZZ (AN k) n : ℝ) = (D : ℝ) * dotZ (AN k) v := by
        simp only [dotZZ, dotZ]
        push_cast
        have e0 := hcram.1
        have e1 := hcram.2.1
        have e2 := hcram.2.2
        dsimp only at e0 e1 e2
        linear_combination -((AN k).1 : ℝ) * e0 - ((AN k).2.1 : ℝ) * e1 - ((AN k).2.2 : ℝ) * e2
      by_cases hDpos : 0 < D
      · have hlt_t : intLt 0 (det3Z (AN i1.1) (AN i2.1) (AN i3.1)) = true := (intLt_iff 0 D).mpr hDpos
        simp only [hlt_t, ite_true]
        rw [intLe_iff]
        change dotZZ (AN k) n ≤ bN k * D
        have hD_r : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hDpos
        have hle_r : (dotZZ (AN k) n : ℝ) ≤ (bN k * D : ℝ) := by
          rw [hdot]
          have := mul_le_mul_of_nonneg_left hk hD_r.le
          linarith
        exact_mod_cast hle_r
      · have hlt_f : intLt 0 (det3Z (AN i1.1) (AN i2.1) (AN i3.1)) = false := by
          change intLt 0 D = false
          cases h : intLt 0 D with
          | false => rfl
          | true => exact False.elim (hDpos ((intLt_iff 0 D).mp h))
        simp only [hlt_f, Bool.false_eq_true, ite_false]
        rw [intLe_iff]
        change bN k * D ≤ dotZZ (AN k) n
        have hDneg : D < 0 := lt_of_le_of_ne (not_lt.mp hDpos) hD
        have hD_r : (D : ℝ) < 0 := Int.cast_lt_zero.mpr hDneg
        have hle_r : (bN k * D : ℝ) ≤ (dotZZ (AN k) n : ℝ) := by
          rw [hdot]
          have := mul_le_mul_of_nonpos_left hk hD_r.le
          linarith
        exact_mod_cast hle_r
    have hin_vs : tripleInVertsN AN bN scale vs i1.1 i2.1 i3.1 = true := by
      have hr := hrows i1
      simp only [checkRow, List.all_eq_true] at hr
      have h := hr i2.1 (mem_range14_drop h12 i2.2) i3.1 (mem_range14_drop h23 i3.2)
      simp only [hfeas, ite_true] at h
      exact h
    simp only [tripleInVertsN, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hin_vs
    obtain ⟨u, hu_mem, ⟨⟨hu0, hu1⟩, hu2⟩⟩ := hin_vs
    change scale * n.1 = u.1 * D at hu0
    change scale * n.2.1 = u.2.1 * D at hu1
    change scale * n.2.2 = u.2.2 * D at hu2
    have hD_r : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
    have e0 : (D : ℝ) * ((scale : ℝ) * v 0) = (D : ℝ) * (u.1 : ℝ) := by
      have h1 : (D : ℝ) * v 0 = (n.1 : ℝ) := hcram.1
      have h2 : (scale : ℝ) * (n.1 : ℝ) = (u.1 : ℝ) * (D : ℝ) := by exact_mod_cast hu0
      linear_combination (scale : ℝ) * h1 + h2
    have e1 : (D : ℝ) * ((scale : ℝ) * v 1) = (D : ℝ) * (u.2.1 : ℝ) := by
      have h1 : (D : ℝ) * v 1 = (n.2.1 : ℝ) := hcram.2.1
      have h2 : (scale : ℝ) * (n.2.1 : ℝ) = (u.2.1 : ℝ) * (D : ℝ) := by exact_mod_cast hu1
      linear_combination (scale : ℝ) * h1 + h2
    have e2 : (D : ℝ) * ((scale : ℝ) * v 2) = (D : ℝ) * (u.2.2 : ℝ) := by
      have h1 : (D : ℝ) * v 2 = (n.2.2 : ℝ) := hcram.2.2
      have h2 : (scale : ℝ) * (n.2.2 : ℝ) = (u.2.2 : ℝ) * (D : ℝ) := by exact_mod_cast hu2
      linear_combination (scale : ℝ) * h1 + h2
    exact ⟨u, hu_mem, mul_left_cancel₀ hD_r e0, mul_left_cancel₀ hD_r e1, mul_left_cancel₀ hD_r e2⟩
  obtain ⟨v1, i1, i2, i3, h12, h23, hv1_in, hle1, hD1, heq1a, heq1b, heq1c⟩ :=
    poly_max_at_triple A b hbdd p q hp
  obtain ⟨v2, j1, j2, j3, hj12, hj23, hv2_in, hle2, hD2, heq2a, heq2b, heq2c⟩ :=
    poly_max_at_triple A b hbdd q v1 hq
  obtain ⟨u1, hu1_mem, hu1_0, hu1_1, hu1_2⟩ := hv_mem v1 i1 i2 i3 h12 h23 hv1_in hD1 heq1a heq1b heq1c
  obtain ⟨u2, hu2_mem, hu2_0, hu2_1, hu2_2⟩ := hv_mem v2 j1 j2 j3 hj12 hj23 hv2_in hD2 heq2a heq2b heq2c
  have hlt_int : (u1.1 - u2.1) * (u1.1 - u2.1) + (u1.2.1 - u2.2.1) * (u1.2.1 - u2.2.1) +
      (u1.2.2 - u2.2.2) * (u1.2.2 - u2.2.2) < 14400 * (scale * scale) := by
    simp only [checkVertsDiam, List.all_eq_true] at hdiam
    exact (intLt_iff _ _).mp (hdiam u1 hu1_mem u2 hu2_mem)
  have hlt_r : ((u1.1 : ℝ) - u2.1) ^ 2 + ((u1.2.1 : ℝ) - u2.2.1) ^ 2 + ((u1.2.2 : ℝ) - u2.2.2) ^ 2 <
      14400 * (scale : ℝ) ^ 2 := by
    have h : ((u1.1 : ℝ) - u2.1) * ((u1.1 : ℝ) - u2.1) +
        ((u1.2.1 : ℝ) - u2.2.1) * ((u1.2.1 : ℝ) - u2.2.1) +
        ((u1.2.2 : ℝ) - u2.2.2) * ((u1.2.2 : ℝ) - u2.2.2) <
        14400 * ((scale : ℝ) * (scale : ℝ)) := by exact_mod_cast hlt_int
    linarith [sq ((u1.1 : ℝ) - u2.1), sq ((u1.2.1 : ℝ) - u2.2.1),
      sq ((u1.2.2 : ℝ) - u2.2.2), sq (scale : ℝ)]
  have hscale_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr hscale)
  have hdv12 : (scale : ℝ) ^ 2 * ‖v2 - v1‖ ^ 2 < (scale : ℝ) ^ 2 * 14400 := by
    have hnorm : ‖v2 - v1‖ ^ 2 = (v1 0 - v2 0) ^ 2 + (v1 1 - v2 1) ^ 2 + (v1 2 - v2 2) ^ 2 := by
      rw [e3_norm_sq]
      change (v2 0 - v1 0) ^ 2 + (v2 1 - v1 1) ^ 2 + (v2 2 - v1 2) ^ 2 = _
      ring
    rw [hnorm]
    have hexp :
        (scale : ℝ) ^ 2 * ((v1 0 - v2 0) ^ 2 + (v1 1 - v2 1) ^ 2 + (v1 2 - v2 2) ^ 2) =
        ((scale : ℝ) * v1 0 - (scale : ℝ) * v2 0) ^ 2 +
        ((scale : ℝ) * v1 1 - (scale : ℝ) * v2 1) ^ 2 +
        ((scale : ℝ) * v1 2 - (scale : ℝ) * v2 2) ^ 2 := by ring
    rw [hexp, hu1_0, hu1_1, hu1_2, hu2_0, hu2_1, hu2_2]
    linarith
  have hdv12' : ‖v2 - v1‖ ^ 2 < 14400 := lt_of_mul_lt_mul_left hdv12 hscale_pos.le
  have hsym : ‖v1 - q‖ ^ 2 = ‖q - v1‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm]
  rw [dist_eq_norm]
  linarith

private lemma P0_diam_lt (p q : E3) (hp : InPoly A0 b0 p) (hq : InPoly A0 b0 q) :
    dist p q ^ 2 < 14400 :=
  poly_diam_lt A0N b0N 56 verts0 (by norm_num)
    (bdd_of_octa A0 b0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    hrows0 hcheck_diam0 p q hp hq

private lemma P1_diam_lt (p q : E3) (hp : InPoly A1 b1 p) (hq : InPoly A1 b1 q) :
    dist p q ^ 2 < 14400 :=
  poly_diam_lt A1N b1N 168 verts1 (by norm_num)
    (bdd_of_octa A1 b1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    hrows1 hcheck_diam1 p q hp hq

private noncomputable def rotZ (θ : ℝ) (p : E3) : E3 :=
  mkE3 (Real.cos θ * p 0 - Real.sin θ * p 1)
       (Real.sin θ * p 0 + Real.cos θ * p 1)
       (p 2)

private lemma rotZ_dist (θ : ℝ) (p q : E3) : dist (rotZ θ p) (rotZ θ q) = dist p q := by
  have hsq : dist (rotZ θ p) (rotZ θ q) ^ 2 = dist p q ^ 2 := by
    rw [e3_dist_sq, e3_dist_sq]
    simp only [rotZ, mkE3_0, mkE3_1, mkE3_2]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hsc
  nlinarith [dist_nonneg (x := rotZ θ p) (y := rotZ θ q), dist_nonneg (x := p) (y := q)]

private def L0 (p : E3) : ℝ := p 0 + p 1 + p 2
private def L1 (p : E3) : ℝ := p 0 - p 1 - p 2
private def L2 (p : E3) : ℝ := -p 0 + p 1 - p 2
private def L3 (p : E3) : ℝ := -p 0 - p 1 + p 2

private lemma sup'_cons_eq {α : Type*} (a : α) (s : Finset α) (ha : a ∉ s) (hs : s.Nonempty)
    (g : α → ℝ) :
    (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) g = max (g a) (s.sup' hs g) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun b hb => ?_)
    rcases Finset.mem_cons.mp hb with rfl | hbs
    · exact le_max_left _ _
    · exact le_trans (Finset.le_sup' g hbs) (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact Finset.le_sup' g (Finset.mem_cons_self a s)
    · refine Finset.sup'_le _ _ (fun b hbs => ?_)
      exact Finset.le_sup' g (Finset.mem_cons_of_mem hbs)

private lemma inf'_cons_eq {α : Type*} (a : α) (s : Finset α) (ha : a ∉ s) (hs : s.Nonempty)
    (g : α → ℝ) :
    (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) g = min (g a) (s.inf' hs g) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact Finset.inf'_le g (Finset.mem_cons_self a s)
    · refine Finset.le_inf' _ _ (fun b hbs => ?_)
      exact Finset.inf'_le g (Finset.mem_cons_of_mem hbs)
  · refine Finset.le_inf' _ _ (fun b hb => ?_)
    rcases Finset.mem_cons.mp hb with rfl | hbs
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (Finset.inf'_le g hbs)

private lemma continuous_sup' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun θ => S.sup' hS (fun a => f a θ)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun θ => s.sup' hs (fun b => f b θ)) :=
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have hfun : (fun θ => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b => f b θ)) =
        (fun θ => max (f a θ) (s.sup' hs (fun b => f b θ))) := by
      ext θ
      exact sup'_cons_eq a s ha hs (fun b => f b θ)
    rw [hfun]
    exact hfa.max hfs

private lemma continuous_inf' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun θ => S.inf' hS (fun a => f a θ)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun θ => s.inf' hs (fun b => f b θ)) :=
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have hfun : (fun θ => (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun b => f b θ)) =
        (fun θ => min (f a θ) (s.inf' hs (fun b => f b θ))) := by
      ext θ
      exact inf'_cons_eq a s ha hs (fun b => f b θ)
    rw [hfun]
    exact hfa.min hfs

private lemma sup'_neg {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    S.sup' hS (fun a => -f a) = -(S.inf' hS f) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun a ha => ?_)
    linarith [Finset.inf'_le f ha]
  · have h1 : -(S.sup' hS (fun b => -f b)) ≤ S.inf' hS f :=
      Finset.le_inf' _ _ (fun a ha => by linarith [Finset.le_sup' (fun b => -f b) ha])
    linarith

private lemma inf'_neg {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    S.inf' hS (fun a => -f a) = -(S.sup' hS f) := by
  apply le_antisymm
  · have h1 : S.sup' hS f ≤ -(S.inf' hS (fun b => -f b)) :=
      Finset.sup'_le _ _ (fun a ha => by linarith [Finset.inf'_le (fun b => -f b) ha])
    linarith
  · refine Finset.le_inf' _ _ (fun a ha => ?_)
    linarith [Finset.le_sup' f ha]

private lemma coord_neg_le_half_of_dist (a b : E3) (i : Fin 3)
    (hd : dist a b ≤ 1) (ha : (1 : ℝ) / 2 < a i) :
    (-1 : ℝ) * b i ≤ (1 : ℝ) / 2 := by
  have hdsq : dist a b ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := a) (y := b)]
  rw [e3_dist_sq] at hdsq
  have hcoord : (a i - b i) ^ 2 ≤ 1 := by
    fin_cases i
    · change (a 0 - b 0) ^ 2 ≤ 1
      nlinarith [sq_nonneg (a 1 - b 1), sq_nonneg (a 2 - b 2)]
    · change (a 1 - b 1) ^ 2 ≤ 1
      nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 2 - b 2)]
    · change (a 2 - b 2) ^ 2 ≤ 1
      nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
  nlinarith

private lemma abs_sum_le_of_octa (x y z M : ℝ)
    (h0 : -M ≤ x + y + z ∧ x + y + z ≤ M)
    (h1 : -M ≤ x - y - z ∧ x - y - z ≤ M)
    (h2 : -M ≤ -x + y - z ∧ -x + y - z ≤ M)
    (h3 : -M ≤ -x - y + z ∧ -x - y + z ≤ M) :
    |x| + |y| + |z| ≤ M := by
  rcases le_total 0 x with a0 | a0 <;>
  rcases le_total 0 y with a1 | a1 <;>
  rcases le_total 0 z with a2 | a2 <;>
  simp only [abs_of_nonneg, abs_of_nonpos, a0, a1, a2] <;> linarith

private lemma octa_width_le (X : Finset E3) (hX : X.Nonempty)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (θ : ℝ) (L : E3 → ℝ) (a0 a1 a2 : ℝ)
    (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1) (ha2 : a2 ^ 2 = 1)
    (hL : ∀ p : E3, L p = a0 * p 0 + a1 * p 1 + a2 * p 2) :
    X.sup' hX (fun x => L (rotZ θ x)) - X.inf' hX (fun x => L (rotZ θ x)) ≤ (26 : ℝ) / 15 := by
  obtain ⟨x1, hx1, hmax⟩ := Finset.exists_mem_eq_sup' hX (fun x => L (rotZ θ x))
  obtain ⟨x2, hx2, hmin_neg⟩ := Finset.exists_mem_eq_sup' hX (fun x => -(L (rotZ θ x)))
  have hmin : X.inf' hX (fun x => L (rotZ θ x)) = L (rotZ θ x2) := by
    rw [sup'_neg] at hmin_neg
    linarith
  rw [hmax, hmin]
  have hd : dist (rotZ θ x1) (rotZ θ x2) ^ 2 ≤ 1 := by
    rw [rotZ_dist]
    nlinarith [hdiam x1 hx1 x2 hx2, dist_nonneg (x := x1) (y := x2)]
  rw [e3_dist_sq] at hd
  let d0 := (rotZ θ x1) 0 - (rotZ θ x2) 0
  let d1 := (rotZ θ x1) 1 - (rotZ θ x2) 1
  let d2 := (rotZ θ x1) 2 - (rotZ θ x2) 2
  have hdiff : L (rotZ θ x1) - L (rotZ θ x2) = a0 * d0 + a1 * d1 + a2 * d2 := by
    rw [hL, hL]; simp only [d0, d1, d2]; ring
  let u0 := a0 * d0
  let u1 := a1 * d1
  let u2 := a2 * d2
  have hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by
    simp only [u0, u1, u2]
    linear_combination d0 ^ 2 * ha0 + d1 ^ 2 * ha1 + d2 ^ 2 * ha2
  have hcs : (u0 + u1 + u2) ^ 2 ≤ 3 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
    nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u1 - u2), sq_nonneg (u2 - u0)]
  have hsq3 : (L (rotZ θ x1) - L (rotZ θ x2)) ^ 2 ≤ 3 := by
    rw [hdiff]
    change (u0 + u1 + u2) ^ 2 ≤ 3
    linarith
  nlinarith

private lemma gale_enclosure (X : Finset E3) (hX : X.Nonempty)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) :
    ∃ (φ : E3 → E3),
      (∀ x ∈ X, ∀ y ∈ X, dist (φ x) (φ y) = 120 * dist x y) ∧
      (∀ x ∈ X,
        let y := φ x
        y 0 + y 1 + y 2 ≤ 104 ∧ y 0 + y 1 - y 2 ≤ 104 ∧
        y 0 - y 1 + y 2 ≤ 104 ∧ y 0 - y 1 - y 2 ≤ 104 ∧
        -y 0 + y 1 + y 2 ≤ 104 ∧ -y 0 + y 1 - y 2 ≤ 104 ∧
        -y 0 - y 1 + y 2 ≤ 104 ∧ -y 0 - y 1 - y 2 ≤ 104 ∧
        y 0 ≤ 60 ∧ y 1 ≤ 60 ∧ y 2 ≤ 60) := by
  let M0 : ℝ → ℝ := fun θ => X.sup' hX (fun x => L0 (rotZ θ x))
  let m0 : ℝ → ℝ := fun θ => X.inf' hX (fun x => L0 (rotZ θ x))
  let M1 : ℝ → ℝ := fun θ => X.sup' hX (fun x => L1 (rotZ θ x))
  let m1 : ℝ → ℝ := fun θ => X.inf' hX (fun x => L1 (rotZ θ x))
  let M2 : ℝ → ℝ := fun θ => X.sup' hX (fun x => L2 (rotZ θ x))
  let m2 : ℝ → ℝ := fun θ => X.inf' hX (fun x => L2 (rotZ θ x))
  let M3 : ℝ → ℝ := fun θ => X.sup' hX (fun x => L3 (rotZ θ x))
  let m3 : ℝ → ℝ := fun θ => X.inf' hX (fun x => L3 (rotZ θ x))
  let g : ℝ → ℝ := fun θ => (M0 θ + m0 θ) + (M1 θ + m1 θ) + (M2 θ + m2 θ) + (M3 θ + m3 θ)
  have hcont_rot : ∀ (x : E3) (c0 c1 c2 : ℝ),
      Continuous (fun θ => c0 * (rotZ θ x) 0 + c1 * (rotZ θ x) 1 + c2 * (rotZ θ x) 2) := by
    intro x c0 c1 c2
    simp only [rotZ, mkE3_0, mkE3_1, mkE3_2]
    fun_prop
  have hcont_g : Continuous g := by
    have hM0 : Continuous M0 := continuous_sup' X hX _ (fun x _ => by
      simpa [L0] using hcont_rot x 1 1 1)
    have hm0 : Continuous m0 := continuous_inf' X hX _ (fun x _ => by
      simpa [L0] using hcont_rot x 1 1 1)
    have hM1 : Continuous M1 := continuous_sup' X hX _ (fun x _ => by
      have := hcont_rot x 1 (-1) (-1)
      convert this using 1; ext θ; simp [L1]; ring)
    have hm1 : Continuous m1 := continuous_inf' X hX _ (fun x _ => by
      have := hcont_rot x 1 (-1) (-1)
      convert this using 1; ext θ; simp [L1]; ring)
    have hM2 : Continuous M2 := continuous_sup' X hX _ (fun x _ => by
      have := hcont_rot x (-1) 1 (-1)
      convert this using 1; ext θ; simp [L2]; ring)
    have hm2 : Continuous m2 := continuous_inf' X hX _ (fun x _ => by
      have := hcont_rot x (-1) 1 (-1)
      convert this using 1; ext θ; simp [L2]; ring)
    have hM3 : Continuous M3 := continuous_sup' X hX _ (fun x _ => by
      have := hcont_rot x (-1) (-1) 1
      convert this using 1; ext θ; simp [L3]; ring)
    have hm3 : Continuous m3 := continuous_inf' X hX _ (fun x _ => by
      have := hcont_rot x (-1) (-1) 1
      convert this using 1; ext θ; simp [L3]; ring)
    fun_prop
  have hrot_half : ∀ x : E3,
      L0 (rotZ (Real.pi / 2) x) = -L2 (rotZ 0 x) ∧
      L1 (rotZ (Real.pi / 2) x) = -L0 (rotZ 0 x) ∧
      L2 (rotZ (Real.pi / 2) x) = -L3 (rotZ 0 x) ∧
      L3 (rotZ (Real.pi / 2) x) = -L1 (rotZ 0 x) := by
    intro x
    simp only [L0, L1, L2, L3, rotZ, mkE3_0, mkE3_1, mkE3_2,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hg_neg : g (Real.pi / 2) = -g 0 := by
    have eM0 : M0 (Real.pi / 2) = -m2 0 := by
      simp only [M0, m2]
      have : (fun x => L0 (rotZ (Real.pi / 2) x)) = (fun x => -L2 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).1)
      rw [this, sup'_neg]
    have em0 : m0 (Real.pi / 2) = -M2 0 := by
      simp only [m0, M2]
      have : (fun x => L0 (rotZ (Real.pi / 2) x)) = (fun x => -L2 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).1)
      rw [this, inf'_neg]
    have eM1 : M1 (Real.pi / 2) = -m0 0 := by
      simp only [M1, m0]
      have : (fun x => L1 (rotZ (Real.pi / 2) x)) = (fun x => -L0 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.1)
      rw [this, sup'_neg]
    have em1 : m1 (Real.pi / 2) = -M0 0 := by
      simp only [m1, M0]
      have : (fun x => L1 (rotZ (Real.pi / 2) x)) = (fun x => -L0 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.1)
      rw [this, inf'_neg]
    have eM2 : M2 (Real.pi / 2) = -m3 0 := by
      simp only [M2, m3]
      have : (fun x => L2 (rotZ (Real.pi / 2) x)) = (fun x => -L3 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.2.1)
      rw [this, sup'_neg]
    have em2 : m2 (Real.pi / 2) = -M3 0 := by
      simp only [m2, M3]
      have : (fun x => L2 (rotZ (Real.pi / 2) x)) = (fun x => -L3 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.2.1)
      rw [this, inf'_neg]
    have eM3 : M3 (Real.pi / 2) = -m1 0 := by
      simp only [M3, m1]
      have : (fun x => L3 (rotZ (Real.pi / 2) x)) = (fun x => -L1 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.2.2)
      rw [this, sup'_neg]
    have em3 : m3 (Real.pi / 2) = -M1 0 := by
      simp only [m3, M1]
      have : (fun x => L3 (rotZ (Real.pi / 2) x)) = (fun x => -L1 (rotZ 0 x)) :=
        funext (fun x => (hrot_half x).2.2.2)
      rw [this, inf'_neg]
    simp only [g, eM0, em0, eM1, em1, eM2, em2, eM3, em3]
    ring
  have hpi_nn : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨θ, _, hg0⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g θ = 0 := by
    by_cases h0 : g 0 ≤ 0
    · exact intermediate_value_Icc hpi_nn hcont_g.continuousOn ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' hpi_nn hcont_g.continuousOn ⟨by linarith, by linarith⟩
  let c0 := (M0 θ + m0 θ) / 2
  let c1 := (M1 θ + m1 θ) / 2
  let c2 := (M2 θ + m2 θ) / 2
  let c3 := (M3 θ + m3 θ) / 2
  have hcsum : c0 + c1 + c2 + c3 = 0 := by simp only [c0, c1, c2, c3, g] at *; linarith
  let t : E3 := mkE3 ((c0 + c1) / 2) ((c0 + c2) / 2) ((c0 + c3) / 2)
  have hLt0 : L0 t = c0 := by simp only [L0, t, mkE3_0, mkE3_1, mkE3_2]; linarith
  have hLt1 : L1 t = c1 := by simp only [L1, t, mkE3_0, mkE3_1, mkE3_2]; linarith
  have hLt2 : L2 t = c2 := by simp only [L2, t, mkE3_0, mkE3_1, mkE3_2]; linarith
  have hLt3 : L3 t = c3 := by simp only [L3, t, mkE3_0, mkE3_1, mkE3_2]; linarith
  have hw0 : M0 θ - m0 θ ≤ (26 : ℝ) / 15 :=
    octa_width_le X hX hdiam θ L0 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun p => by simp [L0])
  have hw1 : M1 θ - m1 θ ≤ (26 : ℝ) / 15 :=
    octa_width_le X hX hdiam θ L1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (fun p => by simp [L1]; ring)
  have hw2 : M2 θ - m2 θ ≤ (26 : ℝ) / 15 :=
    octa_width_le X hX hdiam θ L2 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (fun p => by simp [L2]; ring)
  have hw3 : M3 θ - m3 θ ≤ (26 : ℝ) / 15 :=
    octa_width_le X hX hdiam θ L3 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (fun p => by simp [L3]; ring)
  let ψ : E3 → E3 := fun x => rotZ θ x - t
  have hψ_dist : ∀ x ∈ X, ∀ y ∈ X, dist (ψ x) (ψ y) = dist x y := by
    intro x _ y _
    simp only [ψ]
    rw [dist_sub_right, rotZ_dist]
  have hψ_oct : ∀ x ∈ X,
      |L0 (ψ x)| ≤ (13 : ℝ) / 15 ∧ |L1 (ψ x)| ≤ (13 : ℝ) / 15 ∧
      |L2 (ψ x)| ≤ (13 : ℝ) / 15 ∧ |L3 (ψ x)| ≤ (13 : ℝ) / 15 := by
    intro x hx
    have h0_le : L0 (rotZ θ x) ≤ M0 θ := Finset.le_sup' (fun z => L0 (rotZ θ z)) hx
    have h0_ge : m0 θ ≤ L0 (rotZ θ x) := Finset.inf'_le (fun z => L0 (rotZ θ z)) hx
    have h1_le : L1 (rotZ θ x) ≤ M1 θ := Finset.le_sup' (fun z => L1 (rotZ θ z)) hx
    have h1_ge : m1 θ ≤ L1 (rotZ θ x) := Finset.inf'_le (fun z => L1 (rotZ θ z)) hx
    have h2_le : L2 (rotZ θ x) ≤ M2 θ := Finset.le_sup' (fun z => L2 (rotZ θ z)) hx
    have h2_ge : m2 θ ≤ L2 (rotZ θ x) := Finset.inf'_le (fun z => L2 (rotZ θ z)) hx
    have h3_le : L3 (rotZ θ x) ≤ M3 θ := Finset.le_sup' (fun z => L3 (rotZ θ z)) hx
    have h3_ge : m3 θ ≤ L3 (rotZ θ x) := Finset.inf'_le (fun z => L3 (rotZ θ z)) hx
    have s0 : L0 (ψ x) = L0 (rotZ θ x) - c0 := by
      rw [← hLt0]; simp only [ψ, L0, PiLp.sub_apply]; ring
    have s1 : L1 (ψ x) = L1 (rotZ θ x) - c1 := by
      rw [← hLt1]; simp only [ψ, L1, PiLp.sub_apply]; ring
    have s2 : L2 (ψ x) = L2 (rotZ θ x) - c2 := by
      rw [← hLt2]; simp only [ψ, L2, PiLp.sub_apply]; ring
    have s3 : L3 (ψ x) = L3 (rotZ θ x) - c3 := by
      rw [← hLt3]; simp only [ψ, L3, PiLp.sub_apply]; ring
    refine ⟨abs_le.mpr ⟨by simp only [s0, c0]; linarith, by simp only [s0, c0]; linarith⟩,
            abs_le.mpr ⟨by simp only [s1, c1]; linarith, by simp only [s1, c1]; linarith⟩,
            abs_le.mpr ⟨by simp only [s2, c2]; linarith, by simp only [s2, c2]; linarith⟩,
            abs_le.mpr ⟨by simp only [s3, c3]; linarith, by simp only [s3, c3]; linarith⟩⟩
  have hsign : ∀ i : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ X, s * (ψ x) i ≤ (1 : ℝ) / 2 := by
    intro i
    by_cases hpos : ∀ x ∈ X, (ψ x) i ≤ (1 : ℝ) / 2
    · exact ⟨1, Or.inl rfl, fun x hx => by simpa using hpos x hx⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      push Not at hpos
      obtain ⟨x0, hx0, hx0_gt⟩ := hpos
      intro x hx
      have hd : dist (ψ x0) (ψ x) ≤ 1 := by rw [hψ_dist x0 hx0 x hx]; exact hdiam x0 hx0 x hx
      exact coord_neg_le_half_of_dist (ψ x0) (ψ x) i hd hx0_gt
  obtain ⟨s0, hs0, hle0⟩ := hsign 0
  obtain ⟨s1, hs1, hle1⟩ := hsign 1
  obtain ⟨s2, hs2, hle2⟩ := hsign 2
  let φ : E3 → E3 := fun x =>
    mkE3 (120 * s0 * (ψ x) 0) (120 * s1 * (ψ x) 1) (120 * s2 * (ψ x) 2)
  refine ⟨φ, ?_, ?_⟩
  · intro x hx y hy
    have hs0sq : s0 ^ 2 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
    have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have hsq : dist (φ x) (φ y) ^ 2 = (120 * dist x y) ^ 2 := by
      rw [← hψ_dist x hx y hy, mul_pow, e3_dist_sq, e3_dist_sq]
      simp only [φ, mkE3_0, mkE3_1, mkE3_2]
      linear_combination
        14400 * ((ψ x) 0 - (ψ y) 0) ^ 2 * hs0sq +
        14400 * ((ψ x) 1 - (ψ y) 1) ^ 2 * hs1sq +
        14400 * ((ψ x) 2 - (ψ y) 2) ^ 2 * hs2sq
    nlinarith [dist_nonneg (x := φ x) (y := φ y), dist_nonneg (x := x) (y := y)]
  · intro x hx
    have hoct := hψ_oct x hx
    have h0 := abs_le.mp hoct.1
    have h1 := abs_le.mp hoct.2.1
    have h2 := abs_le.mp hoct.2.2.1
    have h3 := abs_le.mp hoct.2.2.2
    simp only [L0, L1, L2, L3] at h0 h1 h2 h3
    have habs : |(ψ x) 0| + |(ψ x) 1| + |(ψ x) 2| ≤ (13 : ℝ) / 15 :=
      abs_sum_le_of_octa ((ψ x) 0) ((ψ x) 1) ((ψ x) 2) ((13 : ℝ) / 15) h0 h1 h2 h3
    have hφabs : |φ x 0| + |φ x 1| + |φ x 2| ≤ 104 := by
      simp only [φ, mkE3_0, mkE3_1, mkE3_2]
      have ha0 : |120 * s0 * (ψ x) 0| = 120 * |(ψ x) 0| := by
        rcases hs0 with rfl | rfl <;> simp [abs_mul]
      have ha1 : |120 * s1 * (ψ x) 1| = 120 * |(ψ x) 1| := by
        rcases hs1 with rfl | rfl <;> simp [abs_mul]
      have ha2 : |120 * s2 * (ψ x) 2| = 120 * |(ψ x) 2| := by
        rcases hs2 with rfl | rfl <;> simp [abs_mul]
      rw [ha0, ha1, ha2]
      linarith
    have b0' := le_abs_self (φ x 0)
    have b0'' := neg_le_abs (φ x 0)
    have b1' := le_abs_self (φ x 1)
    have b1'' := neg_le_abs (φ x 1)
    have b2' := le_abs_self (φ x 2)
    have b2'' := neg_le_abs (φ x 2)
    have hc0 : φ x 0 ≤ 60 := by simp only [φ, mkE3_0]; linarith [hle0 x hx]
    have hc1 : φ x 1 ≤ 60 := by simp only [φ, mkE3_1]; linarith [hle1 x hx]
    have hc2 : φ x 2 ≤ 60 := by simp only [φ, mkE3_2]; linarith [hle2 x hx]
    dsimp only
    exact ⟨by linarith, by linarith, by linarith, by linarith,
           by linarith, by linarith, by linarith, by linarith,
           hc0, hc1, hc2⟩

private lemma inPoly_base (A : Fin 14 → VecZ) (b : Fin 14 → ℤ) (y : E3)
    (hbase :
      y 0 + y 1 + y 2 ≤ 104 ∧ y 0 + y 1 - y 2 ≤ 104 ∧
      y 0 - y 1 + y 2 ≤ 104 ∧ y 0 - y 1 - y 2 ≤ 104 ∧
      -y 0 + y 1 + y 2 ≤ 104 ∧ -y 0 + y 1 - y 2 ≤ 104 ∧
      -y 0 - y 1 + y 2 ≤ 104 ∧ -y 0 - y 1 - y 2 ≤ 104 ∧
      y 0 ≤ 60 ∧ y 1 ≤ 60 ∧ y 2 ≤ 60)
    (hA0 : A 0 = (1, 1, 1) ∧ b 0 = 104) (hA1 : A 1 = (1, 1, -1) ∧ b 1 = 104)
    (hA2 : A 2 = (1, -1, 1) ∧ b 2 = 104) (hA3 : A 3 = (1, -1, -1) ∧ b 3 = 104)
    (hA4 : A 4 = (-1, 1, 1) ∧ b 4 = 104) (hA5 : A 5 = (-1, 1, -1) ∧ b 5 = 104)
    (hA6 : A 6 = (-1, -1, 1) ∧ b 6 = 104) (hA7 : A 7 = (-1, -1, -1) ∧ b 7 = 104)
    (hA8 : A 8 = (1, 0, 0) ∧ b 8 = 60) (hA9 : A 9 = (0, 1, 0) ∧ b 9 = 60)
    (hA10 : A 10 = (0, 0, 1) ∧ b 10 = 60)
    (h11 : dotZ (A 11) y ≤ (b 11 : ℝ))
    (h12 : dotZ (A 12) y ≤ (b 12 : ℝ))
    (h13 : dotZ (A 13) y ≤ (b 13 : ℝ)) :
    InPoly A b y := by
  intro i
  match i with
  | 0 => rw [hA0.1, hA0.2]; simp only [dotZ]; norm_num; linarith
  | 1 => rw [hA1.1, hA1.2]; simp only [dotZ]; norm_num; linarith
  | 2 => rw [hA2.1, hA2.2]; simp only [dotZ]; norm_num; linarith
  | 3 => rw [hA3.1, hA3.2]; simp only [dotZ]; norm_num; linarith
  | 4 => rw [hA4.1, hA4.2]; simp only [dotZ]; norm_num; linarith
  | 5 => rw [hA5.1, hA5.2]; simp only [dotZ]; norm_num; linarith
  | 6 => rw [hA6.1, hA6.2]; simp only [dotZ]; norm_num; linarith
  | 7 => rw [hA7.1, hA7.2]; simp only [dotZ]; norm_num; linarith
  | 8 => rw [hA8.1, hA8.2]; simp only [dotZ]; norm_num; linarith
  | 9 => rw [hA9.1, hA9.2]; simp only [dotZ]; norm_num; linarith
  | 10 => rw [hA10.1, hA10.2]; simp only [dotZ]; norm_num; linarith
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13

theorem main_proof : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro _ X _ _ _ hdiam
  by_cases hX : X.Nonempty
  · obtain ⟨φ, hφ_dist, hφ_K⟩ := gale_enclosure X hX hdiam
    let col : E3 → Fin 4 := fun x =>
      let y := φ x
      if -6 * y 0 - y 1 - y 2 ≤ 45 ∧ -y 0 - 6 * y 1 - y 2 ≤ 45 ∧ -y 0 - y 1 - 6 * y 2 ≤ 45 then 0
      else if y 0 ≤ y 1 ∧ y 0 ≤ y 2 then 1
      else if y 1 ≤ y 0 ∧ y 1 ≤ y 2 then 2
      else 3
    refine ⟨col, ?_⟩
    intro x hx z hz hdxz heq
    have hdy : dist (φ x) (φ z) ^ 2 = 14400 := by
      rw [hφ_dist x hx z hz, hdxz]
      norm_num
    set y1 := φ x
    set y2 := φ z
    have hK1 := hφ_K x hx
    have hK2 := hφ_K z hz
    dsimp only at hK1 hK2
    have hmkP0 : ∀ y : E3,
        (y 0 + y 1 + y 2 ≤ 104 ∧ y 0 + y 1 - y 2 ≤ 104 ∧
         y 0 - y 1 + y 2 ≤ 104 ∧ y 0 - y 1 - y 2 ≤ 104 ∧
         -y 0 + y 1 + y 2 ≤ 104 ∧ -y 0 + y 1 - y 2 ≤ 104 ∧
         -y 0 - y 1 + y 2 ≤ 104 ∧ -y 0 - y 1 - y 2 ≤ 104 ∧
         y 0 ≤ 60 ∧ y 1 ≤ 60 ∧ y 2 ≤ 60) →
        -6 * y 0 - y 1 - y 2 ≤ 45 → -y 0 - 6 * y 1 - y 2 ≤ 45 → -y 0 - y 1 - 6 * y 2 ≤ 45 →
        InPoly A0 b0 y := fun y hK a b c =>
      inPoly_base A0 b0 y hK ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (by simp only [A0, b0, A0N, b0N, dotZ]; norm_num; linarith)
        (by simp only [A0, b0, A0N, b0N, dotZ]; norm_num; linarith)
        (by simp only [A0, b0, A0N, b0N, dotZ]; norm_num; linarith)
    have hmkP1 : ∀ y : E3,
        (y 0 + y 1 + y 2 ≤ 104 ∧ y 0 + y 1 - y 2 ≤ 104 ∧
         y 0 - y 1 + y 2 ≤ 104 ∧ y 0 - y 1 - y 2 ≤ 104 ∧
         -y 0 + y 1 + y 2 ≤ 104 ∧ -y 0 + y 1 - y 2 ≤ 104 ∧
         -y 0 - y 1 + y 2 ≤ 104 ∧ -y 0 - y 1 - y 2 ≤ 104 ∧
         y 0 ≤ 60 ∧ y 1 ≤ 60 ∧ y 2 ≤ 60) →
        6 * y 0 + y 1 + y 2 ≤ -45 → y 0 ≤ y 1 → y 0 ≤ y 2 →
        InPoly A1 b1 y := fun y hK a b c =>
      inPoly_base A1 b1 y hK ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (by simp only [A1, b1, A1N, b1N, dotZ]; norm_num; linarith)
        (by simp only [A1, b1, A1N, b1N, dotZ]; norm_num; linarith)
        (by simp only [A1, b1, A1N, b1N, dotZ]; norm_num; linarith)
    have hcol_cases : ∀ y : E3,
        (y 0 + y 1 + y 2 ≤ 104 ∧ y 0 + y 1 - y 2 ≤ 104 ∧
         y 0 - y 1 + y 2 ≤ 104 ∧ y 0 - y 1 - y 2 ≤ 104 ∧
         -y 0 + y 1 + y 2 ≤ 104 ∧ -y 0 + y 1 - y 2 ≤ 104 ∧
         -y 0 - y 1 + y 2 ≤ 104 ∧ -y 0 - y 1 - y 2 ≤ 104 ∧
         y 0 ≤ 60 ∧ y 1 ≤ 60 ∧ y 2 ≤ 60) →
        ∀ c : Fin 4,
          (if -6 * y 0 - y 1 - y 2 ≤ 45 ∧ -y 0 - 6 * y 1 - y 2 ≤ 45 ∧ -y 0 - y 1 - 6 * y 2 ≤ 45 then (0 : Fin 4)
           else if y 0 ≤ y 1 ∧ y 0 ≤ y 2 then 1
           else if y 1 ≤ y 0 ∧ y 1 ≤ y 2 then 2
           else 3) = c →
          match c with
          | 0 => InPoly A0 b0 y
          | 1 => InPoly A1 b1 y
          | 2 => InPoly A1 b1 (mkE3 (y 1) (y 0) (y 2))
          | 3 => InPoly A1 b1 (mkE3 (y 2) (y 1) (y 0)) := by
      intro y hK c hc
      split_ifs at hc with h0 h1 h2
      · subst hc; exact hmkP0 y hK h0.1 h0.2.1 h0.2.2
      · subst hc
        have hlt : 6 * y 0 + y 1 + y 2 ≤ -45 := by
          by_contra hgt; push Not at hgt
          exact h0 ⟨by linarith, by linarith, by linarith⟩
        exact hmkP1 y hK hlt h1.1 h1.2
      · subst hc
        have hlt : 6 * y 1 + y 0 + y 2 ≤ -45 := by
          by_contra hgt; push Not at hgt
          exact h0 ⟨by linarith, by linarith, by linarith⟩
        apply hmkP1 (mkE3 (y 1) (y 0) (y 2))
        · simp only [mkE3_0, mkE3_1, mkE3_2]
          exact ⟨by linarith, by linarith, by linarith, by linarith,
                 by linarith, by linarith, by linarith, by linarith,
                 hK.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2⟩
        · simp only [mkE3_0, mkE3_1, mkE3_2]; linarith
        · simp only [mkE3_0, mkE3_1]; exact h2.1
        · simp only [mkE3_0, mkE3_2]; exact h2.2
      · subst hc
        have hz0 : y 2 ≤ y 0 := by
          by_contra hgt; push Not at hgt
          rcases le_total (y 0) (y 1) with h01 | h10
          · exact h1 ⟨h01, by linarith⟩
          · exact h2 ⟨h10, by linarith⟩
        have hz1 : y 2 ≤ y 1 := by
          by_contra hgt; push Not at hgt
          rcases le_total (y 0) (y 1) with h01 | h10
          · exact h1 ⟨h01, by linarith⟩
          · exact h2 ⟨h10, by linarith⟩
        have hlt : 6 * y 2 + y 1 + y 0 ≤ -45 := by
          by_contra hgt; push Not at hgt
          exact h0 ⟨by linarith, by linarith, by linarith⟩
        apply hmkP1 (mkE3 (y 2) (y 1) (y 0))
        · simp only [mkE3_0, mkE3_1, mkE3_2]
          exact ⟨by linarith, by linarith, by linarith, by linarith,
                 by linarith, by linarith, by linarith, by linarith,
                 hK.2.2.2.2.2.2.2.2.2.2, hK.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.1⟩
        · simp only [mkE3_0, mkE3_1, mkE3_2]; linarith
        · simp only [mkE3_0, mkE3_1]; exact hz1
        · simp only [mkE3_0, mkE3_2]; exact hz0
    match hcx : col x with
    | 0 =>
      have hc1 : InPoly A0 b0 y1 := hcol_cases y1 hK1 0 hcx
      have hc2 : InPoly A0 b0 y2 := hcol_cases y2 hK2 0 (heq.symm.trans hcx)
      have hlt := P0_diam_lt y1 y2 hc1 hc2
      linarith
    | 1 =>
      have hc1 : InPoly A1 b1 y1 := hcol_cases y1 hK1 1 hcx
      have hc2 : InPoly A1 b1 y2 := hcol_cases y2 hK2 1 (heq.symm.trans hcx)
      have hlt := P1_diam_lt y1 y2 hc1 hc2
      linarith
    | 2 =>
      have hc1 : InPoly A1 b1 (mkE3 (y1 1) (y1 0) (y1 2)) := hcol_cases y1 hK1 2 hcx
      have hc2 : InPoly A1 b1 (mkE3 (y2 1) (y2 0) (y2 2)) := hcol_cases y2 hK2 2 (heq.symm.trans hcx)
      have hlt := P1_diam_lt (mkE3 (y1 1) (y1 0) (y1 2)) (mkE3 (y2 1) (y2 0) (y2 2)) hc1 hc2
      have hdeq : dist (mkE3 (y1 1) (y1 0) (y1 2)) (mkE3 (y2 1) (y2 0) (y2 2)) ^ 2 = dist y1 y2 ^ 2 := by
        rw [e3_dist_sq, e3_dist_sq]; simp only [mkE3_0, mkE3_1, mkE3_2]; ring
      linarith
    | 3 =>
      have hc1 : InPoly A1 b1 (mkE3 (y1 2) (y1 1) (y1 0)) := hcol_cases y1 hK1 3 hcx
      have hc2 : InPoly A1 b1 (mkE3 (y2 2) (y2 1) (y2 0)) := hcol_cases y2 hK2 3 (heq.symm.trans hcx)
      have hlt := P1_diam_lt (mkE3 (y1 2) (y1 1) (y1 0)) (mkE3 (y2 2) (y2 1) (y2 0)) hc1 hc2
      have hdeq : dist (mkE3 (y1 2) (y1 1) (y1 0)) (mkE3 (y2 2) (y2 1) (y2 0)) ^ 2 = dist y1 y2 ^ 2 := by
        rw [e3_dist_sq, e3_dist_sq]; simp only [mkE3_0, mkE3_1, mkE3_2]; ring
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    exact ⟨fun _ => 0, by simp⟩

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.main_proof
