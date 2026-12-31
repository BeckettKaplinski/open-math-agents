import OMAStatements.S_oeis_a065919_c2

/-!
# A065919 的修正生成函数恒等式

递推和微分方程部分改编自 chalu72 的 Apache-2.0 证明，已适配 c2 声明。
https://github.com/chalu72/open-math-agents/blob/a065919-corrected/proofs/oeis-a065919.lean

最后直接比较 (1 - 8X) P² 和 Q² 的导数及常数项，再由常数项确定平方根的符号。
-/

namespace A065919Corrected
open OMA.S_oeis_a065919_c2 PowerSeries

/-- Bessel 多项式在 4 处展开时第 `k` 项的权重。 -/
def bpw (k : ℕ) : ℕ := Nat.centralBinom k * k.factorial * 2 ^ k

lemma bp_term (n k : ℕ) (h : k ≤ n) :
    (n + k).factorial / ((n - k).factorial * k.factorial) =
      (n + k).choose (2 * k) * (Nat.centralBinom k * k.factorial) := by
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  have h2 : n + k - 2 * k = n - k := by omega
  have h3 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h4 : 2 * k - k = k := by omega
  rw [h2] at h1
  rw [h4] at h3
  rw [Nat.centralBinom_eq_two_mul_choose, ← h1, ← h3]
  ring

lemma bp_a (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * bpw k := by
  unfold a bpw
  apply Finset.sum_congr rfl
  intro k hk
  rw [bp_term n k (by have := Finset.mem_range.mp hk; omega)]
  ring

lemma bp_w (k : ℕ) : bpw (k + 1) = 4 * (2 * k + 1) * bpw k := by
  unfold bpw
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.factorial_succ, pow_succ]
  calc Nat.centralBinom (k + 1) * ((k + 1) * k.factorial) * (2 ^ k * 2)
      = ((k + 1) * Nat.centralBinom (k + 1)) * k.factorial * 2 ^ k * 2 := by ring
    _ = 4 * (2 * k + 1) * (Nat.centralBinom k * k.factorial * 2 ^ k) := by rw [h]; ring

lemma bp_key (n k : ℕ) : (n + k + 3).choose (2 * k + 2) * (2 * k + 1) =
    (2 * n + 3) * (n + k + 1).choose (2 * k) + (2 * k + 1) * (n + k + 1).choose (2 * k + 2) := by
  rcases le_or_gt k (n + 1) with h | h
  · have e1 : (n + k + 3).choose (2 * k + 2) = (n + k + 1).choose (2 * k) +
        2 * (n + k + 1).choose (2 * k + 1) + (n + k + 1).choose (2 * k + 2) := by
      rw [show n + k + 3 = (n + k + 1) + 1 + 1 by ring, Nat.choose_succ_succ',
        Nat.choose_succ_succ' (n + k + 1) (2 * k), Nat.choose_succ_succ' (n + k + 1) (2 * k + 1)]
      ring
    have e2 := Nat.choose_succ_right_eq (n + k + 1) (2 * k)
    have e3 : (n + k + 1).choose (2 * k + 1) * (2 * k + 1) + (n + k + 1).choose (2 * k) * k =
        (n + k + 1).choose (2 * k) * (n + 1) := by
      rw [e2, ← mul_add]
      congr 1
      omega
    rw [e1]
    nlinarith [e3]
  · rw [Nat.choose_eq_zero_of_lt (show n + k + 3 < 2 * k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + k + 1 < 2 * k by omega),
      Nat.choose_eq_zero_of_lt (show n + k + 1 < 2 * k + 2 by omega)]
    ring

lemma bp_rec (n : ℕ) : a (n + 2) = (8 * n + 12) * a (n + 1) + a n := by
  have hz : a n = ∑ k ∈ Finset.range (n + 2), (n + k + 1).choose (2 * k + 2) * bpw (k + 1) + 1 := by
    rw [bp_a, Finset.sum_range_succ' _ n, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (show n + n + 1 < 2 * n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + (n + 1) + 1 < 2 * (n + 1) + 2 by omega)]
    have hb : bpw 0 = 1 := by simp [bpw]
    have hc : ∀ k, (n + (k + 1)).choose (2 * (k + 1)) = (n + k + 1).choose (2 * k + 2) := fun k => by
      rw [show n + (k + 1) = n + k + 1 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
    simp only [hc, zero_mul, add_zero, mul_zero, Nat.choose_zero_right, mul_one, hb]
  have hl : a (n + 2) = ∑ k ∈ Finset.range (n + 2), (n + k + 3).choose (2 * k + 2) * bpw (k + 1) + 1 := by
    rw [bp_a, Finset.sum_range_succ' _ (n + 2)]
    have hb : bpw 0 = 1 := by simp [bpw]
    have hc : ∀ k, (n + 2 + (k + 1)).choose (2 * (k + 1)) = (n + k + 3).choose (2 * k + 2) := fun k => by
      rw [show n + 2 + (k + 1) = n + k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
    simp only [hc, mul_zero, Nat.choose_zero_right, mul_one, hb]
  rw [hl, hz, bp_a (n + 1), Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [bp_w, show n + 1 + k = n + k + 1 by ring]
  have h := bp_key n k
  calc (n + k + 3).choose (2 * k + 2) * (4 * (2 * k + 1) * bpw k)
      = 4 * bpw k * ((n + k + 3).choose (2 * k + 2) * (2 * k + 1)) := by ring
    _ = _ := by rw [h]; ring

lemma bp_dmul (F H : ℚ⟦X⟧) : PowerSeries.derivative ℚ (F * H) =
    F * PowerSeries.derivative ℚ H + H * PowerSeries.derivative ℚ F := by
  rw [Derivation.leibniz]
  simp [smul_eq_mul]

lemma bp_c8 (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - 8 * X) * F) = coeff (n + 1) F - 8 * coeff n F := by
  have h : (1 - 8 * X) * F = F - C 8 * (X * F) := by
    rw [show (C (8 : ℚ) : ℚ⟦X⟧) = 8 from map_ofNat C 8]
    ring
  rw [h, map_sub, coeff_C_mul, coeff_succ_X_mul]

lemma bp_c8z (F : ℚ⟦X⟧) : coeff 0 ((1 - 8 * X) * F) = coeff 0 F := by
  have h : (1 - 8 * X) * F = F - C 8 * (X * F) := by
    rw [show (C (8 : ℚ) : ℚ⟦X⟧) = 8 from map_ofNat C 8]
    ring
  rw [h, map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

lemma bp_c4 (F : ℚ⟦X⟧) (n : ℕ) : coeff n (4 * F) = 4 * coeff n F := by
  rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]

noncomputable def bpP : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ))

noncomputable def bpQ : ℚ⟦X⟧ :=
  1 + PowerSeries.X * PowerSeries.mk (fun n => (a n : ℚ) / ((n + 1).factorial : ℚ))

noncomputable def bpB : ℚ⟦X⟧ := PowerSeries.mk (fun n => (A059304 n : ℚ))

lemma bp_a0 : a 0 = 1 := by simp [a]

lemma bp_a1 : a 1 = 5 := by simp [a, Finset.sum_range_succ, Nat.factorial]

lemma bp_dQ : PowerSeries.derivative ℚ bpQ = bpP := by
  ext n
  rw [coeff_derivative, bpQ, bpP, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one,
    if_neg (Nat.succ_ne_zero n), zero_add, Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma bp_dP : (1 - 8 * X) * PowerSeries.derivative ℚ bpP = 4 * bpP + bpQ := by
  ext n
  rcases n with _ | m
  · rw [bp_c8z, coeff_derivative, map_add, bp_c4, bpP, bpQ, map_add, coeff_zero_X_mul, coeff_mk,
      coeff_mk, bp_a0, bp_a1]
    simp
    norm_num
  · rw [bp_c8, coeff_derivative, coeff_derivative, map_add, bp_c4, bpP, bpQ, map_add,
      coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero m),
      zero_add, Nat.factorial_succ (m + 1), bp_rec m]
    push_cast
    have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

lemma bp_Bn (n : ℕ) : A059304 n = 2 ^ n * Nat.centralBinom n := by
  unfold A059304
  have h4 : 2 * n - n = n := by omega
  have hd := Nat.factorial_mul_factorial_dvd_factorial (show n ≤ 2 * n by omega)
  rw [h4] at hd
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (show n ≤ 2 * n by omega),
    h4, sq, Nat.mul_div_assoc _ hd]

lemma bp_Brec (n : ℕ) : ((n : ℚ) + 1) * (A059304 (n + 1) : ℚ) = (8 * (n : ℚ) + 4) * (A059304 n : ℚ) := by
  rw [bp_Bn, bp_Bn]
  have h : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  push_cast
  rw [pow_succ]
  linear_combination (2 : ℚ) ^ n * 2 * h

lemma bp_dB : (1 - 8 * X) * PowerSeries.derivative ℚ bpB = 4 * bpB := by
  ext n
  rcases n with _ | m
  · rw [bp_c8z, coeff_derivative, bp_c4, bpB, coeff_mk, coeff_mk]
    have h := bp_Brec 0
    push_cast at h ⊢
    linear_combination h
  · rw [bp_c8, coeff_derivative, coeff_derivative, bp_c4, bpB, coeff_mk, coeff_mk]
    have h := bp_Brec (m + 1)
    push_cast at h ⊢
    linear_combination h

lemma bp_d8 : PowerSeries.derivative ℚ (1 - 8 * X : ℚ⟦X⟧) = -8 := by
  rw [show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm, map_sub, bp_dmul, derivative_X, derivative_C,
    Derivation.map_one_eq_zero]
  ring

lemma bp_B2 : (1 - 8 * X) * bpB ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [bp_dmul, bp_d8, sq, bp_dmul, Derivation.map_one_eq_zero]
    linear_combination (2 * bpB) * bp_dB
  · simp [bpB, A059304]

lemma bp_P2 : (1 - 8 * X) * bpP ^ 2 = bpQ ^ 2 := by
  apply PowerSeries.derivative.ext
  · rw [bp_dmul, bp_d8, sq bpP, bp_dmul bpP bpP, sq bpQ, bp_dmul bpQ bpQ, bp_dQ]
    linear_combination (2 * bpP) * bp_dP
  · simp [bpP, bpQ, bp_a0]

lemma bp_main : bpP = bpB * bpQ := by
  have hs : bpP ^ 2 = (bpB * bpQ) ^ 2 := by
    linear_combination bpB ^ 2 * bp_P2 - bpP ^ 2 * bp_B2
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right ?_
  intro h
  have hc := congrArg (constantCoeff (R := ℚ)) h
  norm_num [bpP, bpB, bpQ, bp_a0, A059304] at hc

end A065919Corrected

open OMA.S_oeis_a065919_c2 A065919Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a065919_c2.main := by
  change bpP * bpQ⁻¹ = bpB
  have hq : constantCoeff bpQ ≠ 0 := by simp [bpQ]
  rw [bp_main, mul_assoc, PowerSeries.mul_inv_cancel _ hq, mul_one]
