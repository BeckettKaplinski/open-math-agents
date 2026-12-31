import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 308.
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 154 < r → r ≤ 308 → r ≤ 304 → Even r → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      (∃ A B, H.IsBipartiteWith A B) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

def H2 : Prop :=
  ∀ r : ℕ, 308 < r → r ≤ 304 → Even r → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      (∃ A B, H.IsBipartiteWith A B) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 308
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1_H2_R1
