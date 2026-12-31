import OMAReductions.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1_H2_R1

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), IsKConnected G 7 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card ≤ 6 → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), IsKConnected G 7 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card ≤ 6 → False

theorem main : H1 → H2 → OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1_H2_R1
