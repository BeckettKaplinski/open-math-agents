import OMAReductions.R_oeis_a307542_R1_H2_R1

/-!
Split step `oeis-a307542.R1.H2.R1.H2` at `k = 150000`.
H1 is the finite range `64298 < k ≤ 150000`, checked by kernel computation.
H2 is the remaining tail `150000 < k`.
-/

namespace OMA.R_oeis_a307542_R1_H2_R1_H2_R1

open OMA.S_oeis_a307542

/-- The finite range `64298 < k ≤ 150000`. -/
def H1 : Prop := ∀ k : ℕ, 64298 < k → k ≤ 150000 → k % 4 = 2 →
  (goldbachPrimes k).Nonempty →
  ∃ q, q.Prime ∧ (k-q).Prime ∧ q*q+q ≤ k

/-- The tail `150000 < k`. -/
def H2 : Prop := ∀ k : ℕ, 150000 < k → k % 4 = 2 →
  (goldbachPrimes k).Nonempty →
  ∃ q, q.Prime ∧ (k-q).Prime ∧ q*q+q ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a307542_R1_H2_R1.H2 := by
  intro h1 h2 k hk h4 hne
  by_cases hle : k ≤ 150000
  · exact h1 k hk hle h4 hne
  · exact h2 k (by omega) h4 hne

end OMA.R_oeis_a307542_R1_H2_R1_H2_R1
