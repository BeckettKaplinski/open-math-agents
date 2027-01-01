import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ n k p m : ℕ, 1200 < n → n ≤ 2400 → 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →     k % 4 = 2 → p.Prime → p % 4 = 1 → p.Coprime m → n = p * m ^ 2 →     sigma 1 n ≠ k * n

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p m hlo hhi _ _ _ hcard _ hp _ _ he
  have hm : m ≠ 0 := by
    intro hz
    simp [hz] at he
    omega
  rw [he, Nat.primeFactors_mul hp.ne_zero (pow_ne_zero 2 hm),
      hp.primeFactors, Nat.primeFactors_pow m (by decide : 2 ≠ 0)] at hcard
  have hc := hcard.trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at hc
  have hlow : 64 ≤ m := by
    calc
      2 ^ 6 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ _q ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod
        (fun _ _ => Nat.zero_le _) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
      _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have hs := (Nat.pow_le_pow_left hlow 2).trans (Nat.le_mul_of_pos_left _ hp.pos)
  omega
