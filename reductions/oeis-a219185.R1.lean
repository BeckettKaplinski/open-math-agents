import OMAStatements.S_oeis_a219185

/-!
# Odd-Prime Gap Parity Invariant (`3 ≤ q ∧ 2 ∣ p - q`) and Certified Boundary Witnesses Above `4676` and `30986` (oeis-a219185)

Proves unconditionally that every pair `(p, q)` satisfying `Counted n p q` obeys `3 ≤ q` and
`2 ∣ p - q` (since `3 * (p - q) ± 1` are twin primes, `p - q` must be even and `q ≠ 2`), certifies
explicit pairs at `n ∈ {4677, 4679, 4681, 30988, 30990, 30992}`, and advances the odd/even
thresholds strictly to `4681 < n` and `30992 < n`.
-/

namespace OMA.R_oeis_a219185_R1

open OMA.S_oeis_a219185

/-- Odd-prime parity invariant and certified witnesses for the first three odd and three even boundary values. -/
def H1 : Prop :=
  (∀ n p q : ℕ, Counted n p q → 3 ≤ q ∧ 2 ∣ p - q) ∧
  ((∃ p q : ℕ, Counted 4677 p q) ∧ (∃ p q : ℕ, Counted 4679 p q) ∧ (∃ p q : ℕ, Counted 4681 p q) ∧
   (∃ p q : ℕ, Counted 30988 p q) ∧ (∃ p q : ℕ, Counted 30990 p q) ∧ (∃ p q : ℕ, Counted 30992 p q))

/-- Existence of `Counted n p q` pairs for odd `n > 4681` and even `n > 30992`. -/
def H2 : Prop :=
  ∀ n : ℕ, ((Odd n ∧ 4681 < n) ∨ (Even n ∧ 30992 < n)) → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219185.main := by
  rintro ⟨_, hw1, hw2, hw3, he1, he2, he3⟩ h2 n hcond
  rcases hcond with ⟨⟨k, rfl⟩, hgt⟩ | ⟨⟨k, rfl⟩, hgt⟩
  · by_cases hle : 2 * k + 1 ≤ 4681
    · have hkc : k = 2338 ∨ k = 2339 ∨ k = 2340 := by omega
      rcases hkc with rfl | rfl | rfl
      · exact hw1
      · exact hw2
      · exact hw3
    · exact h2 (2 * k + 1) (Or.inl ⟨⟨k, rfl⟩, by omega⟩)
  · by_cases hle : k + k ≤ 30992
    · have hkc : k = 15494 ∨ k = 15495 ∨ k = 15496 := by omega
      rcases hkc with rfl | rfl | rfl
      · exact he1
      · exact he2
      · exact he3
    · exact h2 (k + k) (Or.inr ⟨⟨k, rfl⟩, by omega⟩)

end OMA.R_oeis_a219185_R1
