import OMAStatements.S_mo_275905_c2
import Mathlib

/-!
Proof of the corrected edition. Part 1: diagonal examples. Part 2: an entry is at most the
operator norm, and for a positive semidefinite matrix the operator norm is its largest
eigenvalue, whose k-th power is at most the trace of the k-th power. The lemma part_three (Frobenius norms)
proves the answer's inequality, which the theorem no longer claims; it is kept but unused.
-/

namespace OMA.P_mo_275905_c2

open Matrix Finset OMA.S_mo_275905_c2
open scoped ComplexOrder

section frob

open scoped Matrix.Norms.Frobenius

lemma trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Mᴴ * M).trace.re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, Complex.re_sum, conjTranspose_apply,
    RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma frob_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  rw [trace_re, frobenius_norm_def]
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [frob_sq, trace_re]
    calc ‖M i j‖ ^ 2 ≤ ∑ k, ‖M i k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2) (fun k _ => by positivity)
            (mem_univ j)
      _ ≤ ∑ l, ∑ k, ‖M l k‖ ^ 2 :=
          Finset.single_le_sum (f := fun l => ∑ k, ‖M l k‖ ^ 2)
            (fun l _ => Finset.sum_nonneg fun k _ => by positivity) (mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1

lemma pow_half {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ 2) ^ ((k : ℝ) / 2) = x ^ k := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  rw [show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]

lemma part_three (n : ℕ) (A B D : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin n) :
    ‖(D * A * D * A * D * A * B) i i‖ ≤
      (A ^ 2).trace.re ^ (3 / 2 : ℝ) * (B ^ 2).trace.re ^ (1 / 2 : ℝ) *
        (Dᴴ * D).trace.re ^ (3 / 2 : ℝ) := by
  have h := fun M N : Matrix (Fin n) (Fin n) ℂ => frobenius_norm_mul M N
  have hA2 : (A ^ 2).trace.re = ‖A‖ ^ 2 := by
    rw [frob_sq, hA.eq, sq]
  have hB2 : (B ^ 2).trace.re = ‖B‖ ^ 2 := by
    rw [frob_sq, hB.eq, sq]
  rw [hA2, hB2, ← frob_sq]
  rw [show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / 2 by norm_num,
    show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / 2 by norm_num,
    pow_half (norm_nonneg A), pow_half (norm_nonneg B), pow_half (norm_nonneg D)]
  calc ‖(D * A * D * A * D * A * B) i i‖ ≤ ‖D * A * D * A * D * A * B‖ := entry_le _ _ _
    _ ≤ ‖D * A * D * A * D * A‖ * ‖B‖ := h _ _
    _ ≤ ‖D * A * D * A * D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A * D * A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A * D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A‖ * ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ = ‖A‖ ^ 3 * ‖B‖ ^ 1 * ‖D‖ ^ 3 := by ring

end frob

section bad

lemma dg_mul {n : ℕ} (d e : Fin n → ℝ) : dg d * dg e = dg (d * e) := by
  simp [dg, diagonal_mul_diagonal]

lemma dg_herm {n : ℕ} (d : Fin n → ℝ) : (dg d).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dg]
  · simp [dg, diagonal_apply, h, Ne.symm h]

lemma dg_psd {n : ℕ} (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) : (dg d).PosSemidef := by
  unfold dg
  rw [posSemidef_diagonal_iff]
  intro j
  exact Complex.zero_le_real.2 (hd j)

lemma dg_trace {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : (dg d ^ k).trace = ((∑ j, d j ^ k : ℝ) : ℂ) := by
  simp [dg, diagonal_pow, trace_diagonal]

lemma beats_of (p q r C : ℝ) (a b d : Fin 3 → ℝ) (h1 : ∑ j, d j ^ 3 = 1)
    (h2 : ∑ j, a j ^ 3 = 1) (h3 : ∑ j, b j = 1)
    (h4 : C < |d 0 * a 0 * d 0 * a 0 * d 0 * a 0 * b 0|) : Beats p q r C (dg a) (dg b) d := by
  have t1 : (dg d ^ 3).trace = 1 := by rw [dg_trace, h1]; simp
  have t2 : (dg a ^ 3).trace = 1 := by rw [dg_trace, h2]; simp
  have t3 : (dg b).trace = 1 := by
    have := dg_trace b 1
    simp only [pow_one] at this
    rw [this, h3]; simp
  refine ⟨t1, t2, t3, ?_⟩
  rw [t1, t2, t3]
  simp only [dg_mul]
  simp only [norm_one, Real.one_rpow, mul_one, dg, diagonal_apply_eq, Pi.mul_apply]
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h4

lemma part_one (p q r C : ℝ) :
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        A.PosSemidef ∧ B.PosSemidef ∧ Beats p q r C A B d) ∧
      (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        (∀ j, 0 ≤ d j) ∧ A.IsHermitian ∧ B.PosSemidef ∧ Beats p q r C A B d) ∧
      (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
        (∀ j, 0 ≤ d j) ∧ A.PosSemidef ∧ B.IsHermitian ∧ Beats p q r C A B d) := by
  set u : ℝ := |C| + 2 with hu
  have hu2 : 2 ≤ u := by rw [hu]; linarith [abs_nonneg C]
  have hCu : C < u := by rw [hu]; linarith [le_abs_self C]
  have hu3 : u ≤ u ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ u) (by linarith : (0:ℝ) ≤ u - 1))
      (by linarith : (0:ℝ) ≤ u + 1)]
  have e : ∀ j, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) j := by intro j; fin_cases j <;> simp
  have sU3 : ∑ j, (![u, -u, 1] : Fin 3 → ℝ) j ^ 3 = 1 := by
    simp [Fin.sum_univ_three]; ring
  have sU1 : ∑ j, (![u, -u, 1] : Fin 3 → ℝ) j = 1 := by
    simp [Fin.sum_univ_three]
  have sE3 : ∑ j, (![1, 0, 0] : Fin 3 → ℝ) j ^ 3 = 1 := by simp [Fin.sum_univ_three]
  have sE1 : ∑ j, (![1, 0, 0] : Fin 3 → ℝ) j = 1 := by simp [Fin.sum_univ_three]
  have hpos : 0 < u := by linarith
  refine ⟨⟨dg ![1, 0, 0], dg ![1, 0, 0], ![u, -u, 1], dg_psd _ e, dg_psd _ e,
      beats_of p q r C _ _ _ sU3 sE3 sE1 ?_⟩,
    ⟨dg ![u, -u, 1], dg ![1, 0, 0], ![1, 0, 0], e, dg_herm _, dg_psd _ e,
      beats_of p q r C _ _ _ sE3 sU3 sE1 ?_⟩,
    ⟨dg ![1, 0, 0], dg ![u, -u, 1], ![1, 0, 0], e, dg_psd _ e, dg_herm _,
      beats_of p q r C _ _ _ sE3 sE3 sU1 ?_⟩⟩
  · simp only [Matrix.cons_val_zero, mul_one]
    rw [show u * u * u = u ^ 3 by ring, abs_of_pos (by positivity)]; linarith
  · simp only [Matrix.cons_val_zero, mul_one, one_mul]
    rw [show u * u * u = u ^ 3 by ring, abs_of_pos (by positivity)]; linarith
  · simp only [Matrix.cons_val_zero, one_mul]
    rw [abs_of_pos hpos]; exact hCu

end bad

section l2

open scoped Matrix.Norms.L2Operator

lemma entry_le_op {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ‖M i i‖ ≤ ‖M‖ := by
  have h := l2_opNorm_mulVec M (EuclideanSpace.single i (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp [mulVec, dotProduct, PiLp.single_apply]

lemma conj_le {n : ℕ} (P X Q : Matrix (Fin n) (Fin n) ℂ) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) :
    ‖P * X * Q‖ ≤ ‖X‖ := by
  calc ‖P * X * Q‖ ≤ ‖P * X‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ ‖P‖ * ‖X‖ * ‖Q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖X‖ := by rw [hP, hQ, one_mul, mul_one]

lemma diag_le {n : ℕ} (lam : Fin n → ℝ) (m : Fin n) (hl0 : ∀ j, 0 ≤ lam j)
    (hm : ∀ j, lam j ≤ lam m) :
    ‖(diagonal (RCLike.ofReal ∘ lam) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ lam m := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (hl0 m)).2 fun j => ?_
  simp only [Function.comp_apply, RCLike.norm_ofReal]
  rw [abs_of_nonneg (hl0 j)]
  exact hm j

lemma psd_pow {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (k : ℕ) : ‖A‖ ^ k ≤ ‖(A ^ k).trace‖ := by
  have hH := hA.1
  have hl0 : ∀ j, 0 ≤ hH.eigenvalues j := hA.eigenvalues_nonneg
  have hsp := hH.spectral_theorem
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hU : ‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)‖ = 1 :=
    CStarRing.norm_of_mem_unitary hH.eigenvectorUnitary.2
  have hU' : ‖((star hH.eigenvectorUnitary : unitary (Matrix (Fin n) (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (star hH.eigenvectorUnitary).2
  have hnA : ‖A‖ ≤ hH.eigenvalues m := by
    have h1 := conj_le _ (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) _ hU hU'
    have e := hsp
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at e
    rw [← e] at h1
    exact h1.trans (diag_le _ m hl0 fun j => hm j (Finset.mem_univ _))
  have htr : (A ^ k).trace = ((∑ j, hH.eigenvalues j ^ k : ℝ) : ℂ) := by
    conv_lhs => rw [hsp]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_comm,
      ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, diagonal_pow, trace_diagonal]
    push_cast
    simp
  have hs : 0 ≤ ∑ j, hH.eigenvalues j ^ k := Finset.sum_nonneg fun j _ => pow_nonneg (hl0 j) k
  rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  calc ‖A‖ ^ k ≤ hH.eigenvalues m ^ k := pow_le_pow_left₀ (norm_nonneg _) hnA k
    _ ≤ ∑ j, hH.eigenvalues j ^ k :=
      Finset.single_le_sum (f := fun j => hH.eigenvalues j ^ k)
        (fun j _ => pow_nonneg (hl0 j) k) (Finset.mem_univ m)

lemma part_two (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hd : ∀ j, 0 ≤ d j) (i : Fin n) :
    ‖(dg d * A * dg d * A * dg d * A * B) i i‖ ≤
      ‖(dg d ^ 3).trace‖ * ‖(A ^ 3).trace‖ * ‖B.trace‖ := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  have hD := psd_pow (dg d) (dg_psd d hd) 3
  have hA3 := psd_pow A hA 3
  have hB1 := psd_pow B hB 1
  rw [pow_one, pow_one] at hB1
  set D := dg d
  calc ‖(D * A * D * A * D * A * B) i i‖ ≤ ‖D * A * D * A * D * A * B‖ := entry_le_op _ _
    _ ≤ ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact norm_mul_le _ _
    _ = ‖D‖ ^ 3 * ‖A‖ ^ 3 * ‖B‖ := by ring
    _ ≤ ‖(D ^ 3).trace‖ * ‖(A ^ 3).trace‖ * ‖B.trace‖ := by gcongr

end l2

end OMA.P_mo_275905_c2

open OMA.P_mo_275905_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_275905_c2.main := by
  refine ⟨part_one, ?_⟩
  intro n A B d hA hB hd i
  exact part_two n A B d hA hB hd i
