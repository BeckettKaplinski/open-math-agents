import OMAReductions.R_oeis_a073272_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a073272.R1.H2.R1.H1.R1.H2.R1: split the tail `300 < M` by the parity of `M`

`H1` is the even case and `H2` the odd case. Each is split once more at `M = 10000`.
-/

namespace OMA.R_oeis_a073272_R1_H2_R1_H1_R1_H2_R1

/-- The tail for even `M`. -/
def H1 : Prop :=
  ∀ M : ℕ, 300 < M → M % 2 = 0 → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ M ^ 2 < x ∧ x < y ∧ y < (M + 1) ^ 2

/-- The tail for odd `M`. -/
def H2 : Prop :=
  ∀ M : ℕ, 300 < M → M % 2 = 1 → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ M ^ 2 < x ∧ x < y ∧ y < (M + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a073272_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 M hM
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · exact h1 M hM h
  · exact h2 M hM h

end OMA.R_oeis_a073272_R1_H2_R1_H1_R1_H2_R1
