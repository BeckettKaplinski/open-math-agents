import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (614, 1228] at k = 921.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 614 < k → k ≤ 921 → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

def H2 : Prop :=
  ∀ k : ℕ, 921 < k → k ≤ 1228 → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 921
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H2_R1_H1_R1
