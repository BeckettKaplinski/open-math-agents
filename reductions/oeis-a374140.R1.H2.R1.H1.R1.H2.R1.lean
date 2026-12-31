import OMAReductions.R_oeis_a374140_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 310.
-/

namespace OMA.R_oeis_a374140_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a374140

def H1 : Prop :=
  ∀ n : ℕ, 155 < n → n ≤ 310 → n ≤ 305 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

def H2 : Prop :=
  ∀ n : ℕ, 310 < n → n ≤ 305 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 310
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a374140_R1_H2_R1_H1_R1_H2_R1
