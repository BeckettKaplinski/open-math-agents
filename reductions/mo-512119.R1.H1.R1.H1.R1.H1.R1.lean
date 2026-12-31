import OMAReductions.R_mo_512119_R1_H1_R1_H1_R1

/-!
Bisect H1 band [4, 154] at M = 79.
-/

namespace OMA.R_mo_512119_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M ≤ 79 → ¬ M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

def H2 : Prop :=
  ∀ M : ℕ, 79 < M → M ≤ 154 → ¬ M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

theorem main : H1 → H2 → OMA.R_mo_512119_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 79
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_512119_R1_H1_R1_H1_R1_H1_R1
