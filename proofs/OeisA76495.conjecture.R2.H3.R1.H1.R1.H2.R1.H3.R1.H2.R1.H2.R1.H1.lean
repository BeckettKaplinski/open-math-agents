import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Adapted from the distinct-prime product bound in @huurou's earlier intervals.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/030d1953f755f1daccfa6c02346d5bd29b87fe18/proofs/OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.lean
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ hmin hcard
  have lower : ∀ p ∈ n.primeFactors, 11 ≤ p := fun p hp =>
    hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp))
  have hprod : 11 ^ n.primeFactors.card ≤ n :=
    (Finset.pow_card_le_prod n.primeFactors id 11 lower).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have hcount : 3 ≤ n.primeFactors.card := by omega
  have hbound : 11 ^ 3 ≤ n := (Nat.pow_le_pow_right (by decide) hcount).trans hprod
  exact False.elim ((by decide : ¬ (11 ^ 3 ≤ (1200 : ℕ))) (hbound.trans hhi))
