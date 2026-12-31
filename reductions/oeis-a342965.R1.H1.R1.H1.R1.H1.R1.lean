import OMAReductions.R_oeis_a342965_R1_H1_R1_H1_R1

/-!
Bisect H1 band [10, 160] at k = 85.
-/

namespace OMA.R_oeis_a342965_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k ≤ 85 → (k % 4 = 1 ∨ k % 4 = 2) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = 4 * (r * r)

def H2 : Prop :=
  ∀ k : ℕ, 85 < k → k ≤ 160 → (k % 4 = 1 ∨ k % 4 = 2) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = 4 * (r * r)

theorem main : H1 → H2 → OMA.R_oeis_a342965_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 85
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a342965_R1_H1_R1_H1_R1_H1_R1
