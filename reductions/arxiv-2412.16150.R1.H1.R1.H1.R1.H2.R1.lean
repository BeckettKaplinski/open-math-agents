import OMAReductions.R_arxiv_2412_16150_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_arxiv_2412_16150_R1_H1_R1_H1_R1_H2_R1

open OMA.S_arxiv_2412_16150

def H1 : Prop :=
  ∀ r s : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

def H2 : Prop :=
  ∀ r s : ℕ, 300 < r → r ≤ 300 → 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

theorem main : H1 → H2 → OMA.R_arxiv_2412_16150_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r s hlo
  by_cases h : r ≤ 300
  · exact h1 r s hlo h
  · exact h2 r s (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2412_16150_R1_H1_R1_H1_R1_H2_R1
