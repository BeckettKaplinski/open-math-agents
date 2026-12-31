import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1

/-!
Cap-split of `Erdos64.erdos_64.R3.H1.R1.H1.R1.H1.R1.H1` at `Fintype.card V ≤ 12`.
Since `12 ≤ |V|` and `2 ∣ |V|`, `H1` is `|V| = 12` (vacuous by 4-walk counting:
`24 = |W4(s0)| ≤ 2 * (|V| - 1)` forces `|V| ≥ 13`), and `H2` raises the floor to `14 ≤ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    12 ≤ Fintype.card V →
    Fintype.card V ≤ 12 →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v, G.degree v = 3) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    14 ≤ Fintype.card V →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v, G.degree v = 3) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 V G _ _ h12 heven hmin h2conn hdeg h4 h8 h3
  by_cases hle : Fintype.card V ≤ 12
  · exact h1 V G h12 hle heven hmin h2conn hdeg h4 h8 h3
  · rcases heven with ⟨m, hm⟩
    exact h2 V G (by omega) ⟨m, hm⟩ hmin h2conn hdeg h4 h8 h3

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1_H1_R1
