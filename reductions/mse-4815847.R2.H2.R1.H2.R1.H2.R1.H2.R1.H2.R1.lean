import OMAReductions.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 2448.
-/

namespace OMA.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mse_4815847 OMA.R_mse_4815847_R2 Finset

def H1 : Prop :=
  ∀ N : ℕ, 1224 < N → N ≤ 2448 → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + 2 * b → a + ((N : ℝ) - 3) * b < 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

def H2 : Prop :=
  ∀ N : ℕ, 2448 < N → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + 2 * b → a + ((N : ℝ) - 3) * b < 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 2448
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
