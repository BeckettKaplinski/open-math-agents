import OMAReductions.R_oeis_a099119_c2_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits the tail oeis-a099119-c2.R1.H1.R1.H2.R1.H2 (m > 24) at m = 30. The finite part m ≤ 30 is settled by a
-- finite computation (filed as a separate step proof); the tail m > 30 keeps the open content.

namespace OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1

/-- H1 of oeis-a099119-c2.R1 (tail of R1.H1.R1.H2.R1) for the indices 24 < m ≤ 30. -/
def H1 : Prop :=
  ∀ m c x : ℕ, 24 < m → m ≤ 30 → c ∣ (m-1).factorial → Nat.Coprime m ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m) →
    x ^ 2 = 4 * m * c + 1 → 2 * m ∣ x - 1 ∨ 2 * m ∣ x + 1

/-- H1 of oeis-a099119-c2.R1 (tail of R1.H1.R1.H2.R1) for the indices m > 30. -/
def H2 : Prop :=
  ∀ m c x : ℕ, 30 < m → c ∣ (m-1).factorial → Nat.Coprime m ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m) →
    x ^ 2 = 4 * m * c + 1 → 2 * m ∣ x - 1 ∨ 2 * m ∣ x + 1

theorem main : H1 → H2 → OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m c x hm hc hcop hpq hx
  rcases le_or_gt m 30 with h | h
  · exact h1 m c x hm h hc hcop hpq hx
  · exact h2 m c x h hc hcop hpq hx

end OMA.R_oeis_a099119_c2_R1_H1_R1_H2_R1_H2_R1
