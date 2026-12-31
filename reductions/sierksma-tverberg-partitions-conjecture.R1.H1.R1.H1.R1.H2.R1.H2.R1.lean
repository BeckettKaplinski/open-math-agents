import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 306.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

def H1 : Prop :=
  ∀ r : ℕ, 153 < r → r ≤ 306 → r ≤ 303 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

def H2 : Prop :=
  ∀ r : ℕ, 306 < r → r ≤ 303 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 306
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1
