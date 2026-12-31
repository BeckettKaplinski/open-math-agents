-- corrects: oeis-a270753
import Mathlib

namespace OMA.S_oeis_a270753_c2

/-- A representation n=p+q-r by primes with p<q. -/
def admissible (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∃ r : ℕ, r.Prime ∧ n+r = p+q

/-- Kimberling's A270003, the minimum of the first coordinate. -/
noncomputable def firstPrime (n : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ q : ℕ, admissible n p q}

/-- Kimberling's A270753, the minimum of the second coordinate after fixing p. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | admissible n (firstPrime n) q}

/-- A066169 in its original inverse-totient definition. -/
noncomputable def inverseTotient (k : ℕ) : ℕ :=
  sInf {w : ℕ | k ≤ w.totient}

/-- R. J. Mathar's conjecture for OEIS A270753. -/
theorem main : ∀ n : ℕ, 2 < n → a n = inverseTotient (n - 1) := by
  sorry

end OMA.S_oeis_a270753_c2
