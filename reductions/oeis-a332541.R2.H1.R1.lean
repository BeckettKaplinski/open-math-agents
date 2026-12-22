import OMAReductions.R_oeis_a332541_R2

namespace OMA.R_oeis_a332541_R2_H1_R1

open OMA.S_oeis_a332541

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 6 →
    ∃ q s m : ℕ, q.Prime ∧ Odd q ∧
      (2 ^ padicValNat 2 (a n) * q ^ (2 * s + 1)).Coprime m ∧
      a n = (2 ^ padicValNat 2 (a n) * q ^ (2 * s + 1)) * m

def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    ∃ q s m : ℕ, q.Prime ∧ Odd q ∧
      (2 ^ padicValNat 2 (a n) * q ^ (2 * s + 1)).Coprime m ∧
      a n = (2 ^ padicValNat 2 (a n) * q ^ (2 * s + 1)) * m

theorem main : H1 → H2 → OMA.R_oeis_a332541_R2.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 6
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a332541_R2_H1_R1
