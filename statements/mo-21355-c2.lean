-- corrects: mo-21355
import Mathlib

/-!
MathOverflow 21355. Filter the nonconstant monomials by any injective
natural numbering. At each step test whether an integer combination of
earlier monomials can keep a positive multiple of the new one in a
bounded strip on the zero set. Keep a witness for the least such multiple.
The tests are mathematical criteria and need not terminate as an algorithm.
-/
namespace OMA.S_mo_21355_c2
open MvPolynomial

abbrev Expn (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ

variable {n : ℕ}

def bounded (f : MvPolynomial (Fin n) ℝ) (p : Poly n) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin n → ℝ, eval x f = 0 →
    |eval₂ (Int.castRingHom ℝ) x p| ≤ M

def stage (r : Expn n → ℕ) (k : ℕ) (p : Poly n) : Prop :=
  ∀ e, e ≠ 0 → k < r e → coeff e p = 0

def candidate (f : MvPolynomial (Fin n) ℝ) (r : Expn n → ℕ)
    (e : Expn n) (p : Poly n) : Prop :=
  e ≠ 0 ∧ bounded f p ∧ stage r (r e) p ∧ 0 < coeff e p

def pivots (f : MvPolynomial (Fin n) ℝ) (r : Expn n → ℕ)
    (g : Expn n → Poly n) : Prop :=
  ∀ e, (candidate f r e (g e) ∧
    ∀ p, candidate f r e p → coeff e (g e) ≤ coeff e p) ∨
    (g e = 0 ∧ ∀ p, ¬ candidate f r e p)

/-- Keep a pivot only if earlier ones cannot reproduce its top coefficient
without introducing higher terms. Products and cancellation are allowed. -/
def jumps (r : Expn n → ℕ) (g : Expn n → Poly n) : Set (Expn n) :=
  {e | ¬ ∃ p ∈ Subring.closure (g '' {d | r d < r e}),
    stage r (r e) p ∧ coeff e p = coeff e (g e)}

/-- No nonzero integer polynomial vanishes on all integral points of the zero set. -/
def denseIntegralPoints (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ p : Poly n, (∀ x : Fin n → ℤ, eval (fun i => (x i : ℝ)) f = 0 →
    eval x p = 0) → p = 0

theorem main :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℝ) (r : Expn n → ℕ)
    (_hr : Function.Injective r),
    (denseIntegralPoints f → {p | bounded f p} = Set.range (C : ℤ →+* Poly n)) ∧
    (∃ g, pivots f r g) ∧
    ({p | bounded f p} = Set.range (C : ℤ →+* Poly n) ↔
      ∀ e p, ¬ candidate f r e p) ∧
    ∀ g, pivots f r g →
      (↑(Subring.closure (g '' jumps r g)) : Set (Poly n)) = {p | bounded f p} ∧
      ((∃ t : Finset (Poly n), (↑(Subring.closure (t : Set (Poly n))) : Set (Poly n)) =
        {p | bounded f p}) ↔ (jumps r g).Finite) := by sorry

end OMA.S_mo_21355_c2
