-- corrects: oeis-a281511
import Mathlib

/-!
# OEIS A281511 — admissible triples in the greedy sequence

Source: https://oeis.org/A281511
We shift the first index to zero. The original conjecture quantifies over all
positive values and offsets. We retain exactly the patterns realizable in some
positive sequence satisfying the avoidance rule, without imposing greediness
on that witness. In particular, equally spaced triples of distinct positions
are excluded. The target sequence still uses the least legal value at each
step, which gives the lexicographic minimum since fresh values always work.
-/

namespace OMA.S_oeis_a281511_c2

def legal (b : ℕ → ℕ) : Prop :=
  (∀ n, 0 < b n) ∧ ∀ p j k : ℕ, 1 ≤ j → j ≤ k →
    b p = b (p + j) → b p = b (p + k) → b (p + j + k) ≠ b p

def occurs (b : ℕ → ℕ) (i j k : ℕ) : Prop :=
  ∃ n, b n = i ∧ b (n + j) = i ∧ b (n + k) = i

def choices (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ ¬ ∃ p j k : ℕ, 1 ≤ j ∧ j ≤ k ∧ p + j + k = l.length ∧
    l.getD p 0 = m ∧ l.getD (p + j) 0 = m ∧ l.getD (p + k) 0 = m}

noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [sInf (choices (pre n))]

noncomputable def a (n : ℕ) : ℕ := sInf (choices (pre n))

theorem main : ∀ i j k : ℕ, 0 < i → 0 < j → 0 < k →
    (∃ b, legal b ∧ occurs b i j k) → occurs a i j k := by sorry

end OMA.S_oeis_a281511_c2
