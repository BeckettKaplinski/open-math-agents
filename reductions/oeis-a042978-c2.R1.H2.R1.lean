import OMAReductions.R_oeis_a042978_c2_R1

/-!
# Reduction oeis-a042978-c2.R1.H2.R1

Split the tail `p > 1500` of the Stern prime statement by the residue of `p` modulo 4:
`H1` covers `p ≡ 1 (mod 4)` and `H2` the remaining residues (even `p > 2` are not prime, so
`H2` is effectively `p ≡ 3 (mod 4)`).
-/

namespace OMA.R_oeis_a042978_c2_R1_H2_R1

open OMA.S_oeis_a042978_c2

/-- The tail for `p ≡ 1 (mod 4)`. -/
def H1 : Prop := ∀ p : ℕ, 1500 < p → p % 4 = 1 → ¬ isSternPrime p

/-- The tail for `p ≢ 1 (mod 4)`. -/
def H2 : Prop := ∀ p : ℕ, 1500 < p → p % 4 ≠ 1 → ¬ isSternPrime p

theorem main : H1 → H2 → OMA.R_oeis_a042978_c2_R1.H2 := by
  intro h1 h2 p hp
  by_cases h : p % 4 = 1
  · exact h1 p hp h
  · exact h2 p hp h

end OMA.R_oeis_a042978_c2_R1_H2_R1