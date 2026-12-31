import OMAStatements.S_oeis_a195205_c2

open OMA.S_oeis_a195205_c2

namespace A195205

noncomputable section

section

open Polynomial

/-- d k n 是 P n 关于 x 的 k 阶前向差分。-/
private def d : ℕ → ℕ → Polynomial ℤ
  | 0, n => P n
  | k + 1, n => (d k n).comp (X + 1) - d k n

private def b (k n : ℕ) : Polynomial ℤ :=
  3 * d k n + 2 * d (k + 1) n

private lemma d_initial (k : ℕ) : d (k + 1) 0 = 0 := by
  induction k with
  | zero => simp [d, P]
  | succ k ih => rw [d, ih, zero_comp, sub_zero]

private lemma b_step (k n : ℕ) :
    b (k + 1) n = (b k n).comp (X + 1) - b k n := by
  simp only [b, d, add_comp, mul_comp, ofNat_comp, sub_comp]
  ring

private lemma d_first (n : ℕ) : d 0 (n + 1) = X * b 0 n := by
  simp only [b, d, P]
  ring

/-- 对 x 乘以 b 0 n 反复取差分，产生相邻两阶的系数。-/
private lemma d_step (k n : ℕ) :
    d (k + 1) (n + 1) = (X + (k + 1 : Polynomial ℤ)) * b (k + 1) n +
      (k + 1 : Polynomial ℤ) * b k n := by
  induction k with
  | zero =>
      rw [d, d_first, b_step, mul_comp, X_comp, Nat.cast_zero]
      ring
  | succ k ih =>
      rw [d, ih, b_step (k + 1), b_step k]
      simp only [add_comp, mul_comp, X_comp, natCast_comp, one_comp, Nat.cast_succ]
      ring

end

open PowerSeries

private def F (k : ℕ) : PowerSeries (Polynomial ℤ) := PowerSeries.mk (d k)
private def G (k : ℕ) : PowerSeries (Polynomial ℤ) := PowerSeries.mk (b k)

private lemma G_eq (k : ℕ) : G k = 3 * F k + 2 * F (k + 1) := by
  have h : G k = C (3 : Polynomial ℤ) * F k + C (2 : Polynomial ℤ) * F (k + 1) := by
    apply PowerSeries.ext
    intro n
    simp only [G, F, map_add, coeff_C_mul, coeff_mk, b]
  simpa only [map_ofNat] using h

/-- R 为偶数层递推中 F 扣除向下一层贡献后的部分。-/
private def R (k : ℕ) : PowerSeries (Polynomial ℤ) :=
  F k - C (Polynomial.X + (k : Polynomial ℤ)) * (X * G k)

private lemma R_zero : R 0 = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp only [R, F, map_sub, coeff_mk, d, P, coeff_C_mul]
      simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [R, F, G, coeff_one, d_first]

private lemma R_step (k : ℕ) :
    R (k + 1) = C (k + 1 : Polynomial ℤ) * (X * G k) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp only [R, F, map_sub, coeff_mk, d_initial, coeff_C_mul]
      simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
      simp only [R, F, G, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk,
        Nat.cast_succ, d_step, add_sub_cancel_left]

private lemma c_even (k : ℕ) :
    C (c (2 * k)) = 3 * C (Polynomial.X + (k : Polynomial ℤ)) := by
  simp [c, map_ofNat, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]

private lemma c_odd (k : ℕ) :
    C (c (2 * k + 1)) = 2 * C (k + 1 : Polynomial ℤ) := by
  simp [c, map_ofNat]
  ring

/-- 清除一层分母。分母常数项为 1，故在整系数形式幂级数环内可逆。-/
private lemma peel (N m : ℕ) (f g : PowerSeries (Polynomial ℤ)) :
    f - cf (N + 1) m * (f - g) =
      cf (N + 1) m * (g - C (c m) * X * (cf N (m + 1) * f)) := by
  have h : cf (N + 1) m * (1 - C (c m) * X * cf N (m + 1)) = 1 := by
    rw [cf]
    exact invOfUnit_mul _ _ (by simp)
  linear_combination -f * h

private def err (N k : ℕ) : PowerSeries (Polynomial ℤ) :=
  F k - cf N (2 * k) * R k

private lemma odd_step (N k : ℕ) :
    G k - cf (N + 1) (2 * k + 1) * (3 * F k) =
      cf (N + 1) (2 * k + 1) * (2 * err N (k + 1)) := by
  have h : 3 * F k = G k - 2 * F (k + 1) := by rw [G_eq]; ring
  rw [h, peel, c_odd, err, R_step, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  ring

/-- 每消去相邻的偶、奇两层，误差中就显式出现一个 z 因子。-/
private lemma err_step (N k : ℕ) :
    err (N + 2) k = X * (2 * C (Polynomial.X + (k : Polynomial ℤ)) *
      cf (N + 2) (2 * k) * cf (N + 1) (2 * k + 1)) * err N (k + 1) := by
  rw [err, R, peel, c_even]
  linear_combination (X * C (Polynomial.X + (k : Polynomial ℤ)) * cf (N + 2) (2 * k)) *
    odd_step N k

private lemma err_dvd (r N k : ℕ) (h : 2 * r ≤ N) : X ^ r ∣ err N k := by
  induction r generalizing N k with
  | zero => simp
  | succ r ih =>
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      rw [err_step, pow_succ', mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih M (k + 1) (by omega)) _)

end

end A195205

open A195205

theorem OMA.solution : type_of% @OMA.S_oeis_a195205_c2.main := by
  intro n
  refine ⟨2 * (n + 1), ?_⟩
  intro N hN
  have h := PowerSeries.X_pow_dvd_iff.mp (err_dvd (n + 1) N 0 hN) n (Nat.lt_succ_self n)
  rw [err, R_zero, mul_one, mul_zero, map_sub, F, PowerSeries.coeff_mk, d] at h
  exact (sub_eq_zero.mp h).symm
