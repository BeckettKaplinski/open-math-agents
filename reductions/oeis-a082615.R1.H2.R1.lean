import OMAReductions.R_oeis_a082615_R1

namespace OMA.R_oeis_a082615_R1_H2_R1

open OMA.S_oeis_a082615 (IsPal IsPalPrime next)

def H1 : Prop :=
  ∀ x : ℕ, 100 ≤ x → x ≤ 110 → IsPal x → (∃ p, IsPalPrime p ∧ p ∣ x) →
    ∃ i j : ℕ, next^[i] x = next^[j] 2

def H2 : Prop :=
  ∀ x : ℕ, 111 ≤ x → IsPal x → (∃ p, IsPalPrime p ∧ p ∣ x) →
    ∃ i j : ℕ, next^[i] x = next^[j] 2

theorem main : H1 → H2 → OMA.R_oeis_a082615_R1.H2 := by
  intro h1 h2 x hx hpal hp
  by_cases hle : x ≤ 110
  · exact h1 x hx hle hpal hp
  · exact h2 x (by omega) hpal hp

end OMA.R_oeis_a082615_R1_H2_R1
