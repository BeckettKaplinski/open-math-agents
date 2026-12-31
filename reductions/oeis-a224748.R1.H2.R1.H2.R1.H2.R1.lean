import OMAReductions.R_oeis_a224748_R1_H2_R1_H2_R1

/-!
Structural split of `oeis-a224748.R1.H2.R1.H2.R1.H2` on small primes `q ≤ 100`.

`H1` is the case where `p + q - 1` is prime for some prime `q ≤ 100`; since `p > 25037`, `q < p`,
so `q` is a witness. It is proved below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_oeis_a224748_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 25037 < p → (∃ q : ℕ, q ≤ 100 ∧ q.Prime ∧ (p + q - 1).Prime) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 25037 < p → (∀ q : ℕ, q ≤ 100 → q.Prime → ¬ (p + q - 1).Prime) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q - 1).Prime

theorem H1_holds : H1 := by
  rintro p _ _ hp ⟨q, hq, hqp, h⟩
  exact ⟨q, hqp, by omega, h⟩

theorem main : H1 → H2 → OMA.R_oeis_a224748_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p h300 hpr hp
  by_cases h : ∃ q : ℕ, q ≤ 100 ∧ q.Prime ∧ (p + q - 1).Prime
  · exact h1 p h300 hpr hp h
  · exact h2 p h300 hpr hp fun q hq hqp hr => h ⟨q, hq, hqp, hr⟩

end OMA.R_oeis_a224748_R1_H2_R1_H2_R1_H2_R1
