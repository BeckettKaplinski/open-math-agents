import OMAReductions.R_oeis_a306239_R1_H2_R1

/-!
Structural split of `oeis-a306239.R1.H2.R1.H2` on whether `n` is already a sum of two pentagonal
numbers.

`H1` is the case `n = pen z + pen w` for some `z, w`; then `x = y = 0` completes a representation.
It is proved below as `H1_holds`. `H2` is the open remainder, where `n` is not a sum of two
pentagonal numbers.
-/

namespace OMA.R_oeis_a306239_R1_H2_R1_H2_R1

open OMA.S_oeis_a306239

def H1 : Prop := ∀ n : ℕ, 30000 < n → n ≠ 16 → (∃ z w : ℕ, pen z + pen w = n) →
  ∃ x y z w : ℕ, x ^ 6 + y ^ 3 + pen z + pen w = n

def H2 : Prop := ∀ n : ℕ, 30000 < n → n ≠ 16 → (∀ z w : ℕ, pen z + pen w ≠ n) →
  ∃ x y z w : ℕ, x ^ 6 + y ^ 3 + pen z + pen w = n

theorem H1_holds : H1 := by
  rintro n _ _ ⟨z, w, h⟩
  exact ⟨0, 0, z, w, by simpa using h⟩

theorem main : H1 → H2 → OMA.R_oeis_a306239_R1_H2_R1.H2 := by
  intro h1 h2 n hn h16
  by_cases h : ∃ z w : ℕ, pen z + pen w = n
  · exact h1 n hn h16 h
  · exact h2 n hn h16 fun z w hzw => h ⟨z, w, hzw⟩

end OMA.R_oeis_a306239_R1_H2_R1_H2_R1
