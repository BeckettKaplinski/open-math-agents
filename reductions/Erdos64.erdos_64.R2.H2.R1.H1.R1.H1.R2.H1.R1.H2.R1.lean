import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1

/-!
Cap-split of `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R2.H1.R1.H2` at `Fintype.card V ≤ 36`.
The finite side `H1` (`10 < |V| ≤ 36`) is proved by 4-walk counting (every 4-regular
girth-≥ 5 graph on at most 36 vertices contains a C₈).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 36 → Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → ¬ (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
    36 < Fintype.card V → Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → ¬ (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 V _ Q _ hgt hne hdeg h4 h3
  by_cases h : Fintype.card V ≤ 36
  · exact h1 V Q hgt h hne hdeg h4 h3
  · exact h2 V Q (Nat.lt_of_not_ge h) hne hdeg h4 h3

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1
