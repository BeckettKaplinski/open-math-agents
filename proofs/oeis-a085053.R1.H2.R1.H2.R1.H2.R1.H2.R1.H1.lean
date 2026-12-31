import OMAReductions.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a085053.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @s618392

-- 272 < x < 273 ^ 2 coprime to 272! is prime; the kernel finds k < 43 for each n.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b
  have P : ∀ x, x.Coprime (272).factorial → 272 < x → x < 273 ^ 2 → x.Prime := fun x h u v =>
    by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reducePow] at *
      omega
  have H : ∀ i < 300, ∃ k < 43, 1 ≤ k ∧ (i + 1671) * k + 1 < 273 ^ 2 ∧
      ((i + 1671) * k + 1).Coprime (272).factorial := by
    decide +kernel
  obtain ⟨k, -, c, d, e⟩ := H (n - 1671) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at d e
  exact ⟨k, c, by nlinarith, P _ e (by nlinarith) d⟩
