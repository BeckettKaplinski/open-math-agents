-- corrects: mo-355499
import Mathlib

/-!
MathOverflow 355499, Bounds on Fourier coefficients for GL(3).
For normalized full-level GL(3) Hecke eigenforms we use the Möbius-inverted
Hecke identity and the absolute-value symmetry from contragredience.
The analytic input is the two-variable Rankin–Selberg estimate alone.
For p = 1 + ε the fixed index costs only its p-th power in either sum.
-/
namespace OMA.S_mo_355499_c2

noncomputable def cut (Y : ℝ) : Finset ℕ :=
  (Finset.range ⌈Y⌉₊).filter (0 < ·)

def Hecke (L : ℕ → ℕ → ℂ) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → L n m =
    ∑ d ∈ (n.gcd m).divisors, (ArithmeticFunction.moebius d : ℂ) *
      L (n / d) 1 * L 1 (m / d)

def RankinSelberg (L : ℕ → ℕ → ℂ) (p C : ℝ) : Prop :=
  ∀ Y : ℝ, 0 < Y →
    (∑ n ∈ cut Y, ∑ m ∈ cut (Y / (n : ℝ) ^ 2), ‖L n m‖ ^ 2) ≤ C * Y ^ p

theorem main : ∀ ε C : ℝ, 0 < ε → 0 < C →
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ → ℕ → ℂ, L 1 1 = 1 → Hecke L →
      (∀ n m : ℕ, 0 < n → 0 < m → ‖L n m‖ = ‖L m n‖) →
      RankinSelberg L (1 + ε) C →
      ∀ x : ℝ, 0 < x → ∀ m n : ℕ, 0 < m → 0 < n →
        (∑ k ∈ cut (Real.sqrt x), ‖L k m‖ ^ 2) ≤
          K * (m : ℝ) ^ (1 + ε) * (Real.sqrt x) ^ (1 + ε) ∧
        (∑ k ∈ cut x, ‖L n k‖ ^ 2) ≤
          K * (n : ℝ) ^ (1 + ε) * x ^ (1 + ε) := by sorry

end OMA.S_mo_355499_c2
