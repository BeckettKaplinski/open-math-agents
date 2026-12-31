import OMAReductions.R_arxiv_2407_00238_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_arxiv_2407_00238_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 75 → ∀ (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.largerFamily m a)) (2 + a.sum)

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → ∀ (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.largerFamily m a)) (2 + a.sum)

theorem main : H1 → H2 → OMA.R_arxiv_2407_00238_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 75
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2407_00238_R1_H1_R1_H2_R1_H1_R1_H1_R1
