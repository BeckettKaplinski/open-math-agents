-- corrects: mo-214954
import Mathlib

/-!
MathOverflow 214954. A bounded arithmetic characterization by enumeration.
For each marked square array of residues below n, count first returns in its
columns and test for intermediate masks. A mask must give symmetric marks
on the array and reproduce itself in every marked row. The test uses only
finite counts and comparisons and makes no claim of efficiency.
-/

namespace OMA.S_mo_214954_c2

def walk {α : Type} (a : α → α → α) (e i : α) : ℕ → α
  | 0 => e
  | k + 1 => a (walk a e i k) i

def returns {α : Type} [Fintype α] [DecidableEq α] (a : α → α → α) (e : α) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun i =>
    walk a e i d = e ∧ ∀ k < d, 0 < k → walk a e i k ≠ e).card

def masks {α : Type} [Fintype α] [DecidableEq α] (a : α → α → α) (e : α) : ℕ :=
  (Finset.univ.filter fun s : Finset (α) =>
    e ∈ s ∧ s ≠ {e} ∧ s ≠ Finset.univ ∧
    (∀ i j, a i j ∈ s ↔ a j i ∈ s) ∧
    (∀ i ∈ s, ∀ j, a i j ∈ s ↔ j ∈ s)).card

def score (n : ℕ) (x : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × (Fin n → Fin n → Fin n) =>
    (∀ i, p.2 p.1 i = i) ∧
    (∀ i, ∃ j, p.2 j i = p.1) ∧
    (∀ i j k, p.2 (p.2 i j) k = p.2 i (p.2 j k)) ∧
    masks p.2 p.1 = 0 ∧
    ∀ d ∈ n.divisors, returns p.2 p.1 d = x d * Nat.totient d).card

theorem main : ∀ (n : ℕ) (x : ℕ → ℕ), 0 < n →
    (∑ d ∈ n.divisors, x d * Nat.totient d) = n →
    ((∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : IsSimpleGroup G),
      Nat.card G = n ∧ ∀ d ∈ n.divisors,
        x d * Nat.totient d = Nat.card {g : G // orderOf g = d}) ↔
      1 < n ∧ 0 < score n x) := by sorry

end OMA.S_mo_214954_c2
