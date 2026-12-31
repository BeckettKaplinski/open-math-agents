import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Adapted from the distinct-prime product bound in @huurou's earlier intervals.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/030d1953f755f1daccfa6c02346d5bd29b87fe18/proofs/OeisA76495.conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/030d1953f755f1daccfa6c02346d5bd29b87fe18/proofs/OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.lean
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _ hcard
  have lower : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne := hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hprod : 3 ^ n.primeFactors.card ≤ n :=
    (Finset.pow_card_le_prod n.primeFactors id 3 lower).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have hcount : 7 ≤ n.primeFactors.card := by omega
  have hbound : 3 ^ 7 ≤ n := (Nat.pow_le_pow_right (by decide) hcount).trans hprod
  exact False.elim ((by decide : ¬ (3 ^ 7 ≤ (1200 : ℕ))) (hbound.trans hhi))
