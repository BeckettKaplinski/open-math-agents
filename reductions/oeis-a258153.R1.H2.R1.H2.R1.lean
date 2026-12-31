import OMAReductions.R_oeis_a258153_R1_H2_R1

/-!
Structural split of `oeis-a258153.R1.H2.R1.H2` on the small primes `p ∈ {2, 5}`.

Both `2 * 2 + 3 = 7` and `2 * 5 + 3 = 13` are prime. `H1` is the case where `n + r - p^2` is prime
for some `r < 6` and `p ∈ {2, 5}`; then `(r, p, n + r - p^2)` is a witness, since `p^2 ≤ 25 < n`.
It is proved below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_oeis_a258153_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n % 2 ≠ 0 → 0 < n →
    (∃ r : ℕ, r < 6 ∧ (Nat.Prime (n + r - 4) ∨ Nat.Prime (n + r - 25))) →
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → n % 2 ≠ 0 → 0 < n →
    (∀ r : ℕ, r < 6 → ¬ Nat.Prime (n + r - 4) ∧ ¬ Nat.Prime (n + r - 25)) →
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q

theorem H1_holds : H1 := by
  rintro n hn _ _ ⟨r, hr, h | h⟩
  · exact ⟨r, 2, n + r - 4, hr, by norm_num, h, by norm_num, by omega⟩
  · exact ⟨r, 5, n + r - 25, hr, by norm_num, h, by norm_num, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a258153_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho hp
  by_cases h : ∃ r : ℕ, r < 6 ∧ (Nat.Prime (n + r - 4) ∨ Nat.Prime (n + r - 25))
  · exact h1 n hn ho hp h
  · exact h2 n hn ho hp fun r hr =>
      ⟨fun a => h ⟨r, hr, Or.inl a⟩, fun b => h ⟨r, hr, Or.inr b⟩⟩

end OMA.R_oeis_a258153_R1_H2_R1_H2_R1
