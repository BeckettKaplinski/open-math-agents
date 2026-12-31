import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_105613

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    HaveSameDeck A B → Isomorphic A B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_105613_R1_H2_R1_H2_R1_H1_R1_H2_R1
