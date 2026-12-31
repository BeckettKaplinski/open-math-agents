import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos373.erdos_373.variants.suranyi.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos373.erdos_373.variants.suranyi.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ a b : ℕ, 1200 < a → a ≤ 2400 → 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b _ ha hb _
  apply ne_of_lt
  calc
    (2 * a + 3) ^ 2 ≤ 4803 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ < 4 * Nat.factorial 11 + 1 := by decide
    _ ≤ 4 * b.factorial + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.factorial_le (by omega))) 1
