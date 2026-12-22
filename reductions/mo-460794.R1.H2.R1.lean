import OMAReductions.R_mo_460794_R1

namespace OMA.R_mo_460794_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), Fintype.card V ≤ 3 → C.IsHamiltonianCycle →
    (∀ v, ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges) →
    (∀ (G' : SimpleGraph V) (x : V), G' ≤ G → (∀ e ∈ C.edges, e ∈ G'.edgeSet) →
      ∃ v, v ≠ x ∧ ¬ Odd (G'.neighborSet v).ncard) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), 4 ≤ Fintype.card V → C.IsHamiltonianCycle →
    (∀ v, ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges) →
    (∀ (G' : SimpleGraph V) (x : V), G' ≤ G → (∀ e ∈ C.edges, e ∈ G'.edgeSet) →
      ∃ v, v ≠ x ∧ ¬ Odd (G'.neighborSet v).ncard) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

theorem main : H1 → H2 → OMA.R_mo_460794_R1.H2 := by
  intro h1 h2 V _ _ G v₀ C hham hchord hparity
  by_cases hle : Fintype.card V ≤ 3
  · exact h1 V G v₀ C hle hham hchord hparity
  · exact h2 V G v₀ C (by omega) hham hchord hparity

end OMA.R_mo_460794_R1_H2_R1
