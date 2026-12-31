import OMAStatements.S_oeis_a267458
import Mathlib

namespace A267458Aux

open OMA.S_oeis_a267458

/-- Closed form of the rows of Rule 133. -/
def Fb (t : ℕ) (i : ℤ) : Bool :=
  decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ (i < -(t : ℤ) ∨ (t : ℤ) < i ∨ (i % 2 = 0 ∧ 2 - (t : ℤ) ≤ i ∧ i ≤ (t : ℤ) - 2))))

lemma rule_iff (x1 x2 x3 : Bool) : ruleOut 133 x1 x2 x3 = true ↔
    (x1 = false ∧ x3 = false) ∨ (x1 = true ∧ x2 = true ∧ x3 = true) := by
  revert x1 x2 x3
  decide

lemma cellF (t : ℕ) : ∀ i : ℤ, cell 133 t i = Fb t i := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = Fb 0 i
    unfold Fb
    apply decide_eq_decide.mpr
    omega
  | succ t ih =>
    intro i
    show ruleOut 133 (cell 133 t (i - 1)) (cell 133 t i) (cell 133 t (i + 1)) = Fb (t + 1) i
    rw [ih (i - 1), ih i, ih (i + 1), Bool.eq_iff_iff, rule_iff]
    simp only [Fb, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

lemma on_trunc (t : ℕ) (h : 2 ≤ t) :
    onCount 133 t = ∑ j ∈ Finset.range (2 * t - 1),
      if 2 ≤ j ∧ j % 2 = t % 2 then 1 else 0 := by
  unfold onCount
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (s₁ := Finset.range (2 * t - 1)) (s₂ := Finset.range (2 * t + 1))
    (Finset.range_mono (by omega)) ?_ ?_
  · intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hj, hjs⟩
    rw [Finset.mem_range] at hj hjs
    rw [cellF]
    simp only [Fb, decide_eq_true_eq]
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [cellF]
    simp only [Fb, decide_eq_true_eq]
    split_ifs <;> omega

lemma on_rec (t : ℕ) (h : 2 ≤ t) :
    onCount 133 (t + 2) = onCount 133 t + 2 := by
  rw [on_trunc (t + 2) (by omega), on_trunc t h]
  rw [show (t + 2) % 2 = t % 2 by omega]
  rw [show 2 * (t + 2) - 1 = (2 * t - 1) + 4 by omega,
    Finset.sum_range_add]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> omega

lemma on_mod : ∀ t : ℕ, 2 ≤ t →
    (onCount 133 t : ℤ) = (t : ℤ) - 1 - ((t % 2 : ℕ) : ℤ) := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero => intro h; omega
  | one => intro h; omega
  | more t ih _ =>
    intro h
    by_cases ht : 2 ≤ t
    · rw [on_rec t ht]
      push_cast
      have := ih ht
      omega
    · have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> decide

lemma onQ0 (t : ℕ) (h0 : 2 ≤ t) (hp : t % 2 = 0) :
    ((onCount 133 t : ℤ) : ℚ) = (t : ℚ) - 1 := by
  rw [on_mod t h0, hp]
  push_cast
  ring

lemma onQ1 (t : ℕ) (h0 : 3 ≤ t) (hp : t % 2 = 1) :
    ((onCount 133 t : ℤ) : ℚ) = (t : ℚ) - 2 := by
  rw [on_mod t (by omega), hp]
  push_cast
  ring


lemma aC0 (n : ℕ) (h0 : 2 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = (0 : ℚ) * (n : ℚ) ^ 3 + (0 : ℚ) * (n : ℚ) ^ 2 + (1 : ℚ) * (n : ℚ) + (-1 : ℚ) := by
  unfold a
  rw [onQ0 n (by omega) hp]
  ring

lemma aC1 (n : ℕ) (h0 : 3 ≤ n) (hp : n % 2 = 1) : (a n : ℚ) = (0 : ℚ) * (n : ℚ) ^ 3 + (0 : ℚ) * (n : ℚ) ^ 2 + (1 : ℚ) * (n : ℚ) + (-2 : ℚ) := by
  unfold a
  rw [onQ1 n (by omega) hp]
  ring

lemma av0 : (a 0 : ℚ) = 1 := by
  have h : a 0 = 1 := by decide
  rw [h]
  norm_num

lemma av1 : (a 1 : ℚ) = 1 := by
  have h : a 1 = 1 := by decide
  rw [h]
  norm_num

lemma av2 : (a 2 : ℚ) = 1 := by
  rw [aC0 2 (by norm_num) (by norm_num)]
  norm_num

lemma av3 : (a 3 : ℚ) = 1 := by
  rw [aC1 3 (by norm_num) (by norm_num)]
  norm_num

lemma av4 : (a 4 : ℚ) = 3 := by
  rw [aC0 4 (by norm_num) (by norm_num)]
  norm_num

lemma av5 : (a 5 : ℚ) = 3 := by
  rw [aC1 5 (by norm_num) (by norm_num)]
  norm_num

lemma rec_gen (m : ℕ) : (1 : ℚ) * (a (m + 6) : ℚ) + (-1 : ℚ) * (a (m + 5) : ℚ) + (-1 : ℚ) * (a (m + 4) : ℚ) + (1 : ℚ) * (a (m + 3) : ℚ) = 0 := by
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
  · rw [aC0 (m + 6) (by omega) (by omega),
      aC1 (m + 5) (by omega) (by omega),
      aC0 (m + 4) (by omega) (by omega),
      aC1 (m + 3) (by omega) (by omega)]
    push_cast
    ring
  · rw [aC1 (m + 6) (by omega) (by omega),
      aC0 (m + 5) (by omega) (by omega),
      aC1 (m + 4) (by omega) (by omega),
      aC0 (m + 3) (by omega) (by omega)]
    push_cast
    ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A267458Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a267458 A267458Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267458.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 3 with hs | hs
    · interval_cases n <;> norm_num [av0, av1, av2, av3, av4, av5]
    · rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
      · have h1 : (-1 : ℚ) ^ n = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; omega)
        rw [aC0 n (by omega) h, h1]
        ring
      · have h1 : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
        rw [aC1 n (by omega) h, h1]
        ring
  · intro n hn
    rcases Nat.lt_or_ge n 6 with hs | hs
    · interval_cases n <;> norm_num [av0, av1, av2, av3, av4, av5]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      rw [show j + 3 - 1 = j + 2 from by omega, show j + 3 - 2 = j + 1 from by omega, show j + 3 - 3 = j from by omega]
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
      · rw [aC1 (j + 3) (by omega) (by omega), aC0 (j + 2) (by omega) (by omega), aC1 (j + 1) (by omega) (by omega), aC0 (j) (by omega) (by omega)]
        push_cast
        ring
      · rw [aC0 (j + 3) (by omega) (by omega), aC1 (j + 2) (by omega) (by omega), aC0 (j + 1) (by omega) (by omega), aC1 (j) (by omega) (by omega)]
        push_cast
        ring
  · have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : PowerSeries ℚ), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
      fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
    ext n
    rw [show ∀ g : PowerSeries ℚ, g * (((1 - X) ^ 2 * (1 + X) : PowerSeries ℚ)) = g - g * X - g * X ^ 2 + g * X ^ 3 by intro; ring]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, av0, av1, av2, av3, av4, av5] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X]
      have hrec := rec_gen m
      linarith
