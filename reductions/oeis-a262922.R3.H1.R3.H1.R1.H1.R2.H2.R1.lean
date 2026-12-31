import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H2.R1`

Split of the leaf `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H2` (the one-dimensional
core of `oeis-a262922.R3.H1.R3.H1.R1.H1` for `R % 6 = 2`) into an upper leaf
and a deep leaf.

Write `X k := m k - (R-1)`. The value sits above the lower third when
`2 * k + 4 * R - 3 < 3 * m k` (that is, `2*k + R < 3 * X k`), and deep
otherwise; the two conditions are exact complements, so the leaf splits by
excluded middle into:

* H1 — *eventually above the lower third everywhere* is contradictory. This
  hypothesis is closable with the prime machinery of the merged reduction of
  @William7743 (`prime_halving` at a modulus `2 * p` with `p` a prime
  congruent to one modulo `3*(R+1)`, the projection to the two-dimensional
  iteration, the strict envelope after an event of size at least three)
  together with the merged window of @gaogentleman-beep (from every start
  coprime to `p` in the high zone at row `p - 1`, the coefficient leaves
  `{2, 3, 4, 5}` in bounded time).
* H2 — *deep hits occur cofinally* is contradictory. This is the
  coprimality version of the sieve: the descent from a deep value under the
  core's everywhere-coprimality constraint.

No `u` and no sequence appears: both hypotheses receive the full core
hypotheses (A)–(E) of the parent leaf.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1

/-- **Eventually above the lower third is contradictory.** -/
def H1 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 = 2 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    (∃ J, ∀ k ≥ J, 2 * k + 4 * R - 3 < 3 * m k) →
    False

/-- **Cofinally deep is contradictory.** -/
def H2 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 = 2 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    (∀ M, ∃ k ≥ M, 3 * m k ≤ 2 * k + 4 * R - 3) →
    False

/-- **The reduction.** The leaf `H2` of the one-dimensional core follows from
the upper leaf and the deep leaf. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2.H2 := by
  intro hupper hdeep R m K hR hReven hmod hA hB hC hD hE
  rcases Classical.em (∃ J, ∀ k ≥ J, 2 * k + 4 * R - 3 < 3 * m k) with
    habove | hbelow
  · exact hupper R m K hR hReven hmod hA hB hC hD hE habove
  · refine hdeep R m K hR hReven hmod hA hB hC hD hE ?_
    intro M
    rcases Classical.em (∃ k ≥ M, 3 * m k ≤ 2 * k + 4 * R - 3) with hhit | hnone
    · exact hhit
    · exfalso
      apply hbelow
      refine ⟨M, ?_⟩
      intro k hk
      rcases Nat.lt_or_ge (2 * k + 4 * R - 3) (3 * m k) with h | h
      · exact h
      · exact absurd ⟨k, hk, h⟩ hnone

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1
