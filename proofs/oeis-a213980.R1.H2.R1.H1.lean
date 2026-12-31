import OMAReductions.R_oeis_a213980_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a213980

/-- The bound 1 along the entire orbit characterizes prime starts above 1. -/
private theorem orbit_bound_one (p : ℕ) (hp : 1 < p) :
    (∀ i : ℕ, cardFactors (f^[i] p) ≤ 1) ↔ p.Prime := by
  constructor
  · intro h
    apply cardFactors_eq_one_iff_prime.mp
    exact Nat.le_antisymm (h 0) (cardFactors_pos_iff_one_lt.mpr hp)
  · intro prime i
    have fixed : f p = p := by
      rw [f, cardFactors_apply_prime prime, Nat.add_sub_cancel]
    exact le_of_eq (by rw [Function.iterate_fixed fixed, cardFactors_apply_prime prime])

theorem OMA.solution : OMA.R_oeis_a213980_R1_H2_R1.H1 := by
  intro n hn he
  subst n
  exact ⟨1, (orbit_bound_one 2 hn).mpr Nat.prime_two⟩
