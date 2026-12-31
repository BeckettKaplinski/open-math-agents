import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2
import Mathlib

/-!
Threshold split of `FeitThompsonPrimeConjecture.feit_thompson_primes.R2.H1` at `q = 5999`.

`H1` is the finite range `q ≤ 5999`, proved below as `H1_holds`: writing `q = 6 m + 5`, kernel
evaluation shows `q ^ 2 + q + 1 ∤ (3 ^ q - 1) / 2` for every `m < 1000` (primality is not even
needed in this range). `H2` is the open range `q > 5999`.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2_H1_R1

private theorem blk_0 : ∀ k : ℕ, k < 500 →
    ¬ ((6 * (0 + k) + 5) ^ 2 + (6 * (0 + k) + 5) + 1) ∣ (3 ^ (6 * (0 + k) + 5) - 1) / 2 := by
  decide +kernel

private theorem blk_500 : ∀ k : ℕ, k < 500 →
    ¬ ((6 * (500 + k) + 5) ^ 2 + (6 * (500 + k) + 5) + 1) ∣ (3 ^ (6 * (500 + k) + 5) - 1) / 2 := by
  decide +kernel

private theorem small (m : ℕ) (hm : m < 1000) :
    ¬ ((6 * m + 5) ^ 2 + (6 * m + 5) + 1) ∣ (3 ^ (6 * m + 5) - 1) / 2 := by
  rcases Nat.lt_or_ge m 500 with g500 | g500
  · obtain ⟨k, rfl⟩ : ∃ k, m = 0 + k := ⟨m - 0, by omega⟩
    exact blk_0 k (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = 500 + k := ⟨m - 500, by omega⟩
  exact blk_500 k (by omega)

/-- The finite range `q ≤ 5999` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ q : ℕ, q ≤ 5999 → q.Prime → q % 6 = 5 → (q ^ 2 + q + 1).Prime →
    ¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2

/-- The open range `q > 5999`. -/
def H2 : Prop :=
  ∀ q : ℕ, 5999 < q → q.Prime → q % 6 = 5 → (q ^ 2 + q + 1).Prime →
    ¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2

theorem H1_holds : H1 := by
  intro q hle _ h6 _
  obtain ⟨m, rfl⟩ : ∃ m, q = 6 * m + 5 := ⟨q / 6, by omega⟩
  exact small m (by omega)

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2.H1 := by
  intro h1 h2 q hq h6 hN
  by_cases hle : q ≤ 5999
  · exact h1 q hle hq h6 hN
  · exact h2 q (by omega) hq h6 hN

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2_H1_R1
