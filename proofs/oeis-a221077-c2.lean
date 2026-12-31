import OMAStatements.S_oeis_a221077_c2

/-!
奇素数的有限差分证明思路也见 chalu72 在社区评审 #115694 的后续说明
https://github.com/lefttosolve2/open-math-agents/issues/115694 。
这里同时处理模 2 的对角项，以确定所有正下标中唯一失败的位置。
-/

open Finset OMA.S_oeis_a221077_c2

namespace A221077

private lemma stirling_zero {n j : ℕ} (h : n < j) : stirling2Fact n j = 0 := by
  have hz := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  simpa [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul, stirling2Fact] using hz

variable {p n : ℕ} [Fact p.Prime]

private lemma pow_shift (hn : 1 ≤ n) (x : ZMod p) : x ^ (n + (p - 1)) = x ^ n := by
  rw [pow_add]
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega : n ≠ 0), zero_mul]
  · rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

private lemma stirling_shift (hn : 1 ≤ n) (j : ℕ) :
    (stirling2Fact (n + (p - 1)) j : ZMod p) = (stirling2Fact n j : ZMod p) := by
  simp only [stirling2Fact, Int.cast_sum, Int.cast_mul, Int.cast_pow, pow_shift hn]

private lemma weight_shift (hn : 1 ≤ n) (hok : p ≠ 2 ∨ 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    (2 : ZMod p) ^ (n + (p - 1) - j) * (stirling2Fact (n + (p - 1)) j : ZMod p) =
      2 ^ (n - j) * (stirling2Fact n j : ZMod p) := by
  rw [stirling_shift hn, show n + (p - 1) - j = n - j + (p - 1) by omega]
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [pow_shift (by omega : 1 ≤ n - j)]
  · subst j
    by_cases hp : p = 2
    · subst p
      -- 模 2 且 n ≥ 2 时，n 阶差分可以先把幂次降一，因而为零。
      have hn' : 1 ≤ n - 1 := by omega
      have hz := stirling_shift (p := 2) hn' n
      rw [show n - 1 + (2 - 1) = n by omega, stirling_zero (by omega : n - 1 < n),
        Int.cast_zero] at hz
      rw [hz, mul_zero, mul_zero]
    · have htwo : (2 : ZMod p) ≠ 0 := by
        have hnd : ¬ p ∣ 2 := fun hd =>
          hp (le_antisymm (Nat.le_of_dvd (by decide) hd) (Fact.out : p.Prime).two_le)
        simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnd
      rw [pow_add, ZMod.pow_card_sub_one_eq_one htwo, mul_one]

private lemma coeff_shift (hn : 1 ≤ n) (hok : p ≠ 2 ∨ 2 ≤ n) (m : ℕ) :
    (tanhPowCoeff m (n + (p - 1)) : ZMod p) = (tanhPowCoeff m n : ZMod p) := by
  by_cases hm : m = 0
  · simp [tanhPowCoeff, hm, show n ≠ 0 by omega]
  simp only [tanhPowCoeff, if_neg hm, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  symm
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right (Nat.le_add_right n (p - 1))) ?_ ?_
  · intro j hj
    simp only [mem_sdiff, mem_Icc] at hj
    rw [stirling_shift hn, stirling_zero (by omega : n < j), Int.cast_zero, mul_zero]
  · intro j hj
    simp only [mul_assoc, weight_shift hn hok (mem_Icc.mp hj).2]

private lemma periodic (hn : 1 ≤ n) (hok : p ≠ 2 ∨ 2 ≤ n) :
    a (n + (p - 1)) ≡ a n [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [a, Int.cast_sum, Int.cast_mul, Int.cast_pow, pow_shift hn, coeff_shift hn hok]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ (fun _ _ => rfl)
  intro m hm
  simp only [mem_sdiff, mem_range] at hm
  have hmn : n < m := by omega
  simp [tanhPowCoeff, show m ≠ 0 by omega, Icc_eq_empty_of_lt hmn]

end A221077

theorem OMA.solution : type_of% @OMA.S_oeis_a221077_c2.main := by
  intro p n hp hn
  constructor
  · intro h
    by_contra! he
    obtain ⟨rfl, hn2⟩ := he
    have hn1 : n = 1 := by omega
    subst n
    have hbad : ¬ (a (1 + (2 - 1)) ≡ a 1 [ZMOD (2 : ℕ)]) := by decide
    exact hbad h
  · intro hok
    let _ : Fact p.Prime := ⟨hp⟩
    exact A221077.periodic hn hok
