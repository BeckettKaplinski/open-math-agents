import OMAReductions.R_oeis_a244254_R1

namespace OMA.R_oeis_a244254_R1_H1_R1

def H1 : Prop :=
  ∀ m d Q r : ℕ, 0 < m → 0 < d → 0 < Q → ¬ Nat.Coprime Q r →
    d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + i * d) →
    ∀ B : ℕ, ∃ t > B, ∀ i ≤ m, Nat.Prime (Q * t + r + i * d)

def H2 : Prop :=
  ∀ m d Q r : ℕ, 0 < m → 0 < d → 0 < Q → Nat.Coprime Q r →
    d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + i * d) →
    ∀ B : ℕ, ∃ t > B, ∀ i ≤ m, Nat.Prime (Q * t + r + i * d)

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1.H1 := by
  intro h1 h2 m d Q r hm hd hQ hdeq hloc B
  by_cases hcop : Nat.Coprime Q r
  · exact h2 m d Q r hm hd hQ hcop hdeq hloc B
  · exact h1 m d Q r hm hd hQ hcop hdeq hloc B

end OMA.R_oeis_a244254_R1_H1_R1
