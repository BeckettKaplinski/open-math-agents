import OMAReductions.R_oeis_a064807_R1_H3_R2_H1_R1_H2_R1

-- Step oeis-a064807.R1.H3.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R2.H1.R1.H2.R1
-- Credit: @bdolan02
-- Source: https://oeis.org/A064807 (statement by @ShoQo; reduction by @walterreade).
-- Complementary-divisor dyadic-block method adapted from @remuonageru's proof of
-- proofs/oeis-a064807.R1.H3.R2.H1.R1.H1.lean, tightening the first 7 terms explicitly
-- so 12 * sigma 1 n <= 32 * n + 72 * n + 1068 < 108 * n = 12 * (9 * n) for all 300 < n <= 600.

open Finset ArithmeticFunction

private lemma block_bound (n a b : ℕ) (ha : 0 < a) :
    (∑ d ∈ Ico a b, n / d) ≤ (b - a) * (n / a) := by
  calc
    _ ≤ ∑ _d ∈ Ico a b, n / a := by
      refine sum_le_sum fun d hd => (Nat.le_div_iff_mul_le ha).mpr ?_
      exact (Nat.mul_le_mul_left _ (mem_Ico.mp hd).1).trans (Nat.div_mul_le_self n d)
    _ = _ := by rw [sum_const, Nat.card_Ico, smul_eq_mul]

private lemma mul12_div_le (n k c : ℕ) (h : 12 ≤ c * k) : 12 * (n / k) ≤ c * n := by
  calc
    12 * (n / k) ≤ (c * k) * (n / k) := Nat.mul_le_mul_right _ h
    _ = c * (k * (n / k)) := by rw [Nat.mul_assoc]
    _ ≤ c * n := Nat.mul_le_mul_left c (Nat.mul_div_le n k)

private lemma unit_block_12 (n a b c : ℕ) (ha : 0 < a) (hab : b - a = 1) (h : 12 ≤ c * a) :
    12 * (∑ d ∈ Ico a b, n / d) ≤ c * n := by
  have hb := block_bound n a b ha
  rw [hab, Nat.one_mul] at hb
  exact (Nat.mul_le_mul_left 12 hb).trans (mul12_div_le n a c h)

/-- Each full dyadic block `[2^(a+i), 2^(a+i+1))` contributes at most `n`. -/
private lemma dyadic_bound_from (n a k : ℕ) :
    (∑ d ∈ Ico (2 ^ a) (2 ^ (a + k)), n / d) ≤ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 < (2 : ℕ) ^ (a + k) := by positivity
    have h1 : (2 : ℕ) ^ a ≤ (2 : ℕ) ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2 : ℕ) ^ (a + k) ≤ (2 : ℕ) ^ (a + (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h := block_bound n (2 ^ (a + k)) (2 ^ (a + (k + 1))) ha
    rw [show (2 : ℕ) ^ (a + (k + 1)) - 2 ^ (a + k) = 2 ^ (a + k) by
      rw [show a + (k + 1) = (a + k) + 1 by omega, pow_succ]; omega] at h
    rw [← sum_Ico_consecutive _ h1 h2, Nat.succ_mul]
    exact Nat.add_le_add ih (h.trans (Nat.mul_div_le n _))

/-- Complementary divisors in `[1, 600]` split into `[1, 8)`, six dyadic blocks `[8, 512)`,
and the tail `[512, 601)`, giving `sigma 1 n < 9 * n` for `300 < n ≤ 600`. -/
private lemma sigma_bound (n : ℕ) (hlo : 300 < n) (hmax : n ≤ 600) :
    sigma 1 n < 9 * n := by
  have hn : 0 < n := by omega
  have sub : n.divisors ⊆ Ico 1 601 := by
    intro d hd
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) (by omega)⟩
  rw [sigma_one_apply, ← Nat.sum_div_divisors n (fun d => d)]
  refine lt_of_le_of_lt (sum_le_sum_of_subset sub) ?_
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 512) (by decide : 512 ≤ 601)]
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 8) (by decide : 8 ≤ 512)]
  have h1 : 12 * (∑ d ∈ Ico 1 8, n / d) ≤ 32 * n := by
    rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 2) (by decide : 2 ≤ 8),
        ← sum_Ico_consecutive _ (by decide : 2 ≤ 3) (by decide : 3 ≤ 8),
        ← sum_Ico_consecutive _ (by decide : 3 ≤ 4) (by decide : 4 ≤ 8),
        ← sum_Ico_consecutive _ (by decide : 4 ≤ 5) (by decide : 5 ≤ 8),
        ← sum_Ico_consecutive _ (by decide : 5 ≤ 6) (by decide : 6 ≤ 8),
        ← sum_Ico_consecutive _ (by decide : 6 ≤ 7) (by decide : 7 ≤ 8)]
    have c1 := unit_block_12 n 1 2 12 (by decide) (by decide) (by decide)
    have c2 := unit_block_12 n 2 3 6 (by decide) (by decide) (by decide)
    have c3 := unit_block_12 n 3 4 4 (by decide) (by decide) (by decide)
    have c4 := unit_block_12 n 4 5 3 (by decide) (by decide) (by decide)
    have c5 := unit_block_12 n 5 6 3 (by decide) (by decide) (by decide)
    have c6 := unit_block_12 n 6 7 2 (by decide) (by decide) (by decide)
    have c7 := unit_block_12 n 7 8 2 (by decide) (by decide) (by decide)
    omega
  have h2 : (∑ d ∈ Ico 8 512, n / d) ≤ 6 * n := dyadic_bound_from n 3 6
  have h3 : (∑ d ∈ Ico 512 601, n / d) ≤ 89 := by
    have hb := block_bound n 512 601 (by decide)
    have hd : n / 512 ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    exact hb.trans ((Nat.mul_le_mul_left _ hd).trans (by decide))
  omega

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro n j hlo hmax _ hj h
  have hlt := sigma_bound n hlo hmax
  have hle := Nat.mul_le_mul_left n (show 9 ≤ 9 * j by omega)
  rw [h] at hlt
  omega
