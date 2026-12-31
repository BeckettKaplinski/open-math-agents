-- corrects: mo-375795
import Mathlib

/-!
Triangle coloring in random graphs, https://mathoverflow.net/questions/375795

True means black for a ball and male for a person. The uniform law on profiles
is independent uniform sampling without replacement within each triple.
Ordering the three draws gives every three-element set six representations.
The algorithm reads just one profile, hence uses zero reselections.
We give a sufficient threshold, with no claim of sharpness.
-/
namespace OMA.S_mo_375795_c2

abbrev Profile (m n : ℕ) := Fin m → (Fin 3 ↪ Fin n)

variable {m n : ℕ}

def feasible (sex : Fin m → Bool) (t : Profile m n) (b : Fin n → Bool) : Prop :=
  ∀ i, 2 ≤ ((Finset.univ : Finset (Fin 3)).filter fun k => b (t i k) = sex i).card

def clauses (sex : Fin m → Bool) (t : Profile m n) (b : Fin n → Bool) : Prop :=
  ∀ i k l, k ≠ l → b (t i k) = sex i ∨ b (t i l) = sex i

def color (sex : Fin m → Bool) (t : Profile m n) (x : Fin n) : Bool :=
  decide (∃ i, sex i = true ∧ ∃ k, t i k = x)

noncomputable def failure (n : ℕ) (sex : Fin m → Bool) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Profile m n)).filter fun t =>
    ¬ feasible sex t (color sex t)).card : ℝ) / Fintype.card (Profile m n)

theorem main :
    (∀ (m n : ℕ) (sex : Fin m → Bool) (t : Profile m n) (b : Fin n → Bool),
      feasible sex t b ↔ clauses sex t b) ∧
    (∀ (m n : ℕ) (sex : Fin m → Bool), 3 ≤ n →
      failure n sex ≤ (81 : ℝ) * m ^ 3 / (n * ((n : ℝ) - 1))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, m ^ 2 ≤ n →
      ∀ sex : Fin m → Bool, failure n sex < ε) ∧
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ sex : Fin m → Bool, failure n sex < ε) := by sorry

end OMA.S_mo_375795_c2
