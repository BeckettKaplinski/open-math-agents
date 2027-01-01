import OMAReductions.R_mo_314392_R1

namespace OMA.R_mo_314392_R1_H2_R1

def H1 : Prop :=
  ∀ (k : ℕ), k = 0 → ∀ (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v)) →
    ∃ u v : ℕ, ∀ j, (c j + m j * (u + j.val * v)).Prime

def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v)) →
    ∃ u v : ℕ, ∀ j, (c j + m j * (u + j.val * v)).Prime

theorem main : H1 → H2 → OMA.R_mo_314392_R1.H2 := by
  intro h1 h2 k c m hm hloc
  by_cases hk0 : k = 0
  · exact h1 k hk0 c m hm hloc
  · exact h2 k (by omega) c m hm hloc

end OMA.R_mo_314392_R1_H2_R1
