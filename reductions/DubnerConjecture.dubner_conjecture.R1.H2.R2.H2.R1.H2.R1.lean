import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1

/-!
Structural split of `DubnerConjecture.dubner_conjecture.R1.H2.R2.H2.R1.H2` on a small twin prime
summand `p ∈ {5, 7, 11, 13}`.

Each of `5, 7, 11, 13` is a twin prime. `H1` is the case where `n - p` is a twin prime for one of
them; then `(p, n - p)` is a witness. It is proved below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 31000 < n → Even n → n % 6 ≠ 0 →
    (DubnerConjecture.IsTwinPrime (n - 5) ∨ DubnerConjecture.IsTwinPrime (n - 7) ∨
      DubnerConjecture.IsTwinPrime (n - 11) ∨ DubnerConjecture.IsTwinPrime (n - 13)) →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 31000 < n → Even n → n % 6 ≠ 0 →
    ¬ DubnerConjecture.IsTwinPrime (n - 5) → ¬ DubnerConjecture.IsTwinPrime (n - 7) →
    ¬ DubnerConjecture.IsTwinPrime (n - 11) → ¬ DubnerConjecture.IsTwinPrime (n - 13) →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn _ _ h
  have t5 : DubnerConjecture.IsTwinPrime 5 := ⟨by norm_num, Or.inl (by norm_num)⟩
  have t7 : DubnerConjecture.IsTwinPrime 7 := ⟨by norm_num, Or.inl (by norm_num)⟩
  have t11 : DubnerConjecture.IsTwinPrime 11 := ⟨by norm_num, Or.inr (by norm_num)⟩
  have t13 : DubnerConjecture.IsTwinPrime 13 := ⟨by norm_num, Or.inl (by norm_num)⟩
  rcases h with h | h | h | h
  · exact ⟨5, n - 5, t5, h, by omega⟩
  · exact ⟨7, n - 7, t7, h, by omega⟩
  · exact ⟨11, n - 11, t11, h, by omega⟩
  · exact ⟨13, n - 13, t13, h, by omega⟩

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hn he h6
  by_cases a : DubnerConjecture.IsTwinPrime (n - 5)
  · exact h1 n hn he h6 (Or.inl a)
  by_cases b : DubnerConjecture.IsTwinPrime (n - 7)
  · exact h1 n hn he h6 (Or.inr (Or.inl b))
  by_cases c : DubnerConjecture.IsTwinPrime (n - 11)
  · exact h1 n hn he h6 (Or.inr (Or.inr (Or.inl c)))
  by_cases d : DubnerConjecture.IsTwinPrime (n - 13)
  · exact h1 n hn he h6 (Or.inr (Or.inr (Or.inr d)))
  exact h2 n hn he h6 a b c d

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H2_R1_H2_R1
