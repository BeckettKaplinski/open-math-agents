import OMAReductions.R_mse_1861380_R1_H2_R1

/-!
Structural split of `mse-1861380.R1.H2.R1.H2` on small lower primes `q ≤ 100`.

`H1` is the case where `2^n + q` is prime for some prime `q ≤ 100`; then `(2^n + q, q)` is a
witness. It is proved below as `H1_holds`. `H2` is the open remainder, where `2^n + q` is composite
for every prime `q ≤ 100`.
-/

namespace OMA.R_mse_1861380_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 26 < n → n % 2 = 0 →
  (∃ q : ℕ, q ≤ 100 ∧ q.Prime ∧ (2 ^ n + q).Prime) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

def H2 : Prop := ∀ n : ℕ, 26 < n → n % 2 = 0 →
  (∀ q : ℕ, q ≤ 100 → q.Prime → ¬ (2 ^ n + q).Prime) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

theorem H1_holds : H1 := by
  rintro n _ _ ⟨q, _, hq, hp⟩
  have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
  exact ⟨2 ^ n + q, q, hp, hq, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_mse_1861380_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  by_cases h : ∃ q : ℕ, q ≤ 100 ∧ q.Prime ∧ (2 ^ n + q).Prime
  · exact h1 n hn he h
  · exact h2 n hn he fun q hq hqp hp => h ⟨q, hq, hqp, hp⟩

end OMA.R_mse_1861380_R1_H2_R1_H2_R1
