import OMAReductions.R_oeis_a114786_R1_H2_R1

-- Problem: oeis-a114786.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @thread3d for the index split in #255725, @niclorusso for the statement.
-- Uses: @perturbedmuffin for the background census in note 3198711.
-- Source: https://oeis.org/A114786
-- Count primes strictly below 547 to certify the index, then prefix one four.

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a114786_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  have hc : Nat.count Nat.Prime 547 = 100 := by decide +kernel
  have hp : OMA.S_oeis_a114786.prime 101 = 547 := by
    change Nat.nth Nat.Prime 100 = 547
    rw [← hc]
    exact Nat.nth_count (p := Nat.Prime) (by decide +kernel : Nat.Prime 547)
  refine ⟨1, le_rfl, ?_⟩
  rw [hp]
  decide +kernel
