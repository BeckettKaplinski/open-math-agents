-- corrects: mo-409365
import Mathlib

namespace OMA.S_mo_409365_c2

abbrev Row (n : ℕ) := (Fin n → ℚ) × ℕ+
abbrev Coeff (n : ℕ) := (Fin n → ℚ) × ℚ

variable {n : ℕ}

def tailValue (b : Fin n → ℝ) (a : Fin n → ℚ) : ℝ :=
  ∑ i, (a i : ℝ) * b i

def value (b : Fin n → ℝ) (c : Coeff n) : ℝ :=
  tailValue b c.1 + c.2

def dotQ (u a : Fin n → ℚ) : ℚ := ∑ i, a i * u i

def entry (p : Row n) (k : ℤ) : Coeff n :=
  (p.1, (k : ℚ) / (p.2.val : ℚ))

def project (u : Fin n → ℚ) (x : ℚ) (p : Row n) : Coeff n :=
  entry p (round ((x - dotQ u p.1) * (p.2.val : ℚ)))

def loss (u : Fin n → ℚ) (x : ℚ) (c : Coeff n) : ℚ :=
  |x - (dotQ u c.1 + c.2)|

def recover (u : Fin n → ℚ) (x : ℚ) (p : Row n) : List (Row n) → Coeff n
  | [] => project u x p
  | q :: qs =>
    let c := recover u x q qs
    let a := project u x p
    if loss u x a ≤ loss u x c then a else c

def feasible (rows : List (Row n)) (c : Coeff n) : Prop :=
  ∃ p ∈ rows, ∃ k : ℤ, c = entry p k

/-- For the real extension in MathOverflow 409365 one may take b to be the
six listed cosines. Redundancy with 1 is harmless for approximation.
A row specifies rational coefficients of b and a positive denominator
for the constant term. For instance one can supply all tails and
denominators up to chosen height bounds. The numerator ranges over
all integers, with just one rounding per row instead of enumeration.

The finite observations x and u approximate r and b. We budget δ each
for observation error and accumulated error in a row. The algorithm
minimizes observed error, approximates within any requested ε given
a sufficiently fine denominator, and recovers exact coefficients
when the true candidate is isolated at this precision. Restricting
rows to irrational tails guarantees genuinely nonrational output. -/
theorem main :
    ∀ (n : ℕ) (E : IntermediateField ℚ ℝ) (b : Fin n → ℝ), (∀ i, b i ∈ E) →
    ∀ (u : Fin n → ℚ) (x : ℚ) (r δ : ℝ) (p : Row n) (ps : List (Row n)),
    |r - (x : ℝ)| ≤ δ →
    (∀ q ∈ p :: ps, (∑ i, |(q.1 i : ℝ)| * |b i - (u i : ℝ)|) ≤ δ) →
    let c := recover u x p ps
    feasible (p :: ps) c ∧ value b c ∈ E ∧
    (∀ a, feasible (p :: ps) a →
      loss u x c ≤ loss u x a ∧ |r - value b c| ≤ |r - value b a| + 4 * δ) ∧
    (∀ ε : ℝ, (∃ q ∈ p :: ps, 1 / (2 * (q.2.val : ℝ)) + 2 * δ < ε) →
      |r - value b c| < ε) ∧
    (∀ a, feasible (p :: ps) a → value b a = r →
      (∀ d, feasible (p :: ps) d → d ≠ a → 4 * δ < |r - value b d|) → c = a) ∧
    ((∀ q ∈ p :: ps, ∀ z : ℚ, tailValue b q.1 ≠ (z : ℝ)) →
      ∀ z : ℚ, value b c ≠ (z : ℝ)) := by sorry

end OMA.S_mo_409365_c2
