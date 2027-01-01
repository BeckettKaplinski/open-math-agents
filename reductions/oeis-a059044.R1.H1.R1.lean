import OMAReductions.R_oeis_a059044_R1

namespace OMA.R_oeis_a059044_R1_H1_R1

def H1 : Prop :=
  ∀ L a M : ℕ, 11 ≤ L → 0 < M → ¬ Nat.Coprime a M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
      ¬ q ∣ a + M * t + i * L.factorial) →
    ∃ t : ℕ, M < a + M * t ∧ ∀ i < L, (a + M * t + i * L.factorial).Prime

def H2 : Prop :=
  ∀ L a M : ℕ, 11 ≤ L → 0 < M → Nat.Coprime a M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
      ¬ q ∣ a + M * t + i * L.factorial) →
    ∃ t : ℕ, M < a + M * t ∧ ∀ i < L, (a + M * t + i * L.factorial).Prime

theorem main : H1 → H2 → OMA.R_oeis_a059044_R1.H1 := by
  intro h1 h2 L a M hL hM hloc
  by_cases hcop : Nat.Coprime a M
  · exact h2 L a M hL hM hcop hloc
  · exact h1 L a M hL hM hcop hloc

end OMA.R_oeis_a059044_R1_H1_R1
