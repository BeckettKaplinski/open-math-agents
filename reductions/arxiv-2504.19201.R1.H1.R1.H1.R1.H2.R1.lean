import OMAReductions.R_arxiv_2504_19201_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_arxiv_2504_19201_R1_H1_R1_H1_R1_H2_R1

open OMA.S_arxiv_2504_19201

def H1 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → n ≤ 300 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)

theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 300
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2504_19201_R1_H1_R1_H1_R1_H2_R1
