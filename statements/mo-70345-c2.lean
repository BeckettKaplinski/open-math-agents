-- corrects: mo-70345
import Mathlib

/-!
MathOverflow 70345, Welford's loss-of-digits question.
With p binary significand bits and unrestricted exponents, the positive
correction can repeatedly disappear altogether. This is a long-stream
counterexample, not a ranking of algorithms for short samples.
The integer counter is exact. Division by the count and evaluation of the
rational weight each round once. All other arithmetic rounds operation by
operation. Ties may be broken either way, consistently.
-/
namespace OMA.S_mo_70345_c2

noncomputable section

def Binary (p : ℕ) (x : ℝ) : Prop :=
  ∃ (m : ℤ) (e : ℤ), |(m : ℝ)| ≤ (2 : ℝ)^p ∧ x = m * (2 : ℝ)^e

def Nearest (p : ℕ) (r : ℝ → ℝ) : Prop :=
  ∀ x, Binary p (r x) ∧ ∀ y, Binary p y → |r x - x| ≤ |y - x|

def sample (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 2

def exactSS (n : ℕ) : ℝ :=
  let μ := (∑ i ∈ Finset.range n, sample i) / n
  ∑ i ∈ Finset.range n, (sample i - μ)^2

def correction (r : ℝ → ℝ) (n : ℕ) (μ : ℝ) : ℝ :=
  r (r ((n : ℝ) / (n + 1)) * r (r (sample n - μ) ^ 2))

/-- State after n observations, with zero initial state. -/
def online (r : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let s := online r n
    (r (s.1 + r (r (sample n - s.1) / (n + 1 : ℝ))),
     r (s.2 + correction r n s.1))

theorem main : ∀ (p : ℕ), 2 ≤ p →
    (∃ r, Nearest p r) ∧ ∀ r, Nearest p r →
    (∀ k : ℕ, exactSS (2*k) = (k : ℝ) / 2) ∧
    ∃ N : ℕ, ∀ n ≥ N,
      (online r n).2 = (online r N).2 ∧
      ∃ i ∈ Finset.Icc n (n+1), 1/32 ≤ correction r i (online r i).1 := by
  sorry

end
end OMA.S_mo_70345_c2
