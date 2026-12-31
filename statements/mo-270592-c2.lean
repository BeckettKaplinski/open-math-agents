-- corrects: mo-270592
import Mathlib

/-!
# An anticommutator analogue of the Zassenhaus formula?

MathOverflow 270592 (yhay81). We take the direct analogue to keep the
ordered factorization
  exp(t(A+B)) = exp(tA) exp(tB) exp(t² C₂) exp(t³ C₃) ⋯
and allow arbitrary homogeneous anticommutator polynomials in place of
homogeneous Lie polynomials. This is a formal identity in a central t.
It does not ask about alternative splittings of the leading factors.
-/

namespace OMA.S_mo_270592_c2

/-- Universal expressions indexed by total degree in the two inputs. -/
inductive Expr : ℕ → Type
  | x : Expr 1
  | y : Expr 1
  | zero {n : ℕ} : Expr n
  | add {n : ℕ} : Expr n → Expr n → Expr n
  | scale {n : ℕ} : ℝ → Expr n → Expr n
  | anti {m n : ℕ} : Expr m → Expr n → Expr (m + n)

variable {R : Type} [Ring R] [Algebra ℝ R]

def eval (A B : R) : {n : ℕ} → Expr n → R
  | _, .x => A
  | _, .y => B
  | _, .zero => 0
  | _, .add p q => eval A B p + eval A B q
  | _, .scale c p => c • eval A B p
  | _, .anti p q => eval A B p * eval A B q + eval A B q * eval A B p

/-- Coefficients of exp(t^d X) for d positive. -/
noncomputable def factor (d : ℕ) (X : R) (k : ℕ) : R :=
  if k % d = 0 then (((k / d).factorial : ℝ)⁻¹) • X ^ (k / d) else 0

def conv (f g : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

/-- Append r correction factors, ending at degree r+1. -/
noncomputable def productCoeffs (C : ∀ n, Expr n) (A B : R) : ℕ → ℕ → R
  | 0 => conv (factor 1 A) (factor 1 B)
  | r + 1 => conv (productCoeffs C A B r) (factor (r + 2) (eval A B (C (r + 2))))

/-- In degree k all factors of order greater than k contribute only 1. -/
theorem main :
    ∃ C : ∀ n, Expr n, ∀ (S : Type) [Ring S] [Algebra ℝ S] (A B : S) (k : ℕ),
      factor 1 (A + B) k = productCoeffs C A B (k - 1) k := by
  sorry

end OMA.S_mo_270592_c2
