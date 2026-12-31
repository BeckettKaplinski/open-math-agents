import OMAReductions.R_oeis_a091182_c2_R1

/-!
Structural split of `oeis-a091182-c2.R1.H2` on the smallest parts `y ∈ {1, 2, 3}`.

`H1` is the case where `primePair 1 (n - y) y` holds for one of `y = 1, 2, 3` (for `y = 1` this says
`n - 2` and `n` are twin primes); then `(n - y, y)` is a witness, since `y ≤ n - y` for `n > 3420`.
It is proved below as `H1_holds`. `H2` is the open remainder, where none of the three holds.
-/

namespace OMA.R_oeis_a091182_c2_R1_H2_R1

open OMA.S_oeis_a091182_c2

private theorem witness (n y : ℕ) (hn : 3420 < n) (hy1 : 0 < y) (hy : y ≤ 3)
    (hp : primePair 1 (n - y) y) :
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y :=
  ⟨n - y, y, hy1, by omega, by omega, hp⟩

def H1 : Prop := ∀ n : ℕ, 3420 < n →
    (primePair 1 (n - 1) 1 ∨ primePair 1 (n - 2) 2 ∨ primePair 1 (n - 3) 3) →
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y

def H2 : Prop := ∀ n : ℕ, 3420 < n →
    ¬ primePair 1 (n - 1) 1 → ¬ primePair 1 (n - 2) 2 → ¬ primePair 1 (n - 3) 3 →
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y

theorem H1_holds : H1 := by
  intro n hn h
  rcases h with h | h | h
  · exact witness n 1 hn (by norm_num) (by norm_num) h
  · exact witness n 2 hn (by norm_num) (by norm_num) h
  · exact witness n 3 hn (by norm_num) (by norm_num) h

theorem main : H1 → H2 → OMA.R_oeis_a091182_c2_R1.H2 := by
  intro h1 h2 n hn
  by_cases a : primePair 1 (n - 1) 1
  · exact h1 n hn (Or.inl a)
  by_cases b : primePair 1 (n - 2) 2
  · exact h1 n hn (Or.inr (Or.inl b))
  by_cases c : primePair 1 (n - 3) 3
  · exact h1 n hn (Or.inr (Or.inr c))
  exact h2 n hn a b c

end OMA.R_oeis_a091182_c2_R1_H2_R1
