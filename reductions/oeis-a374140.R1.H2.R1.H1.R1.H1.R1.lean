import OMAReductions.R_oeis_a374140_R1_H2_R1_H1_R1

/-!
Bisect H1 band (5, 155] at n = 80.
-/

namespace OMA.R_oeis_a374140_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a374140

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 80 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

def H2 : Prop :=
  ∀ n : ℕ, 80 < n → n ≤ 155 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 80
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a374140_R1_H2_R1_H1_R1_H1_R1
