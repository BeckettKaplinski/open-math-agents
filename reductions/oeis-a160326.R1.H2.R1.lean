import OMAReductions.R_oeis_a160326_R1

/-!
# Reduction oeis-a160326.R1.H2.R1

Split at `n = 20000`. `H1` is the finite range `n ≤ 20000`, checked against an explicit witness table
in the leaf proof. `H2` is the open tail `20000 < n`.
-/

namespace OMA.R_oeis_a160326_R1_H2_R1

/-- The finite range `n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, (∃ p ∈ n.primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p n)) → n ≤ 20000 →
  ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z * (3 * z - 1) / 2 = n

/-- The open tail `20000 < n`. -/
def H2 : Prop := ∀ n : ℕ, (∃ p ∈ n.primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p n)) → 20000 < n →
  ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z * (3 * z - 1) / 2 = n

theorem main : H1 → H2 → OMA.R_oeis_a160326_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 20000
  · exact h1 n hn hle
  · exact h2 n hn (by omega)

end OMA.R_oeis_a160326_R1_H2_R1
