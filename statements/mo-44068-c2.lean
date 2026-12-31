-- corrects: mo-44068
import Mathlib

/-!
# Linear recurrences realized by graph walk counts and Berstel's non-ℕ-rational example

MathOverflow 44068 (score 9, 2 unaccepted answers of scores 2 and 1, 4 question
comments of score 0, 2 answer comments of scores 1 and 0) observes that closed
walks starting at `A` in the 2-vertex graph with a loop at `A` and edge `{A, B}`
satisfy the Fibonacci recurrence, and asks which integer recurrence relations
can be realized as the number of closed walks (or walks of some type) in a
graph. The answers and comments explain that:
- walk counts correspond to `ℕ`-rational sequences (equivalently, entries of
  powers of nonnegative integer matrices, or word counts of finite automata);
- every linear recurrence with nonnegative integer coefficients and nonnegative
  initial conditions is realized via the companion matrix;
- every linear recurrence over `ℤ` is realized as a weighted walk count in a
  finite directed graph;
- not every rational generating function with nonnegative integer coefficients
  is `ℕ`-rational (Stanley, Enumerative Combinatorics Vol. 1, Section 4.7).

The parent statement `mo-44068` (by @Genbox) was flagged on 2026-11-30 during
the evening patrol because it only stated the worked Fibonacci example for the
single matrix `!![1, 1; 1, 0]`, rather than characterizing or separating
walk-realizable recurrences.

This corrected edition states:
1. The parent worked example `!![1, 1; 1, 0]` verbatim.
2. Cayley-Hamilton necessity: every `ℕ`-rational sequence
   `a n = α ⬝ᵥ (A ^ n *ᵥ β)` (including all walk counts and closed walk counts)
   satisfies the monic order-`d` linear recurrence over `ℤ` given by the
   characteristic polynomial of `A`.
3. Companion-matrix sufficiency for nonnegative integer recurrences:
   - for any `d ≥ 1` and `c : Fin d → ℕ`, closed walks `(C ^ n) 0 0` from
     vertex `0` in the companion directed multigraph satisfy `a 0 = 1`,
     `a (n + 1) = ∑ j, if j ≤ n then c j * a (n - j) else 0`, and the order-`d`
     recurrence `a (n + d) = ∑ j, c j * a (n + d - 1 - j)`;
   - for any `d ≥ 1`, `c : Fin d → ℕ`, and arbitrary nonnegative initial values
     `init : Fin d → ℕ`, `linRecSeq c init` is `ℕ`-rational.
4. Weighted walk realization over `ℤ`: for any `d ≥ 1`, `c : Fin d → ℤ`, and
   `init : Fin d → ℤ`, `linRecSeq c init n = α ⬝ᵥ (C ^ n *ᵥ β)` for a finite
   integer matrix `C` and vectors `α, β`.
5. Equivalence and closure: every `ℕ`-rational sequence agrees for all `n ≥ 1`
   with a single entry `(A ^ n) u v` of powers of a nonnegative integer matrix,
   and `ℕ`-rational sequences are closed under pointwise addition and pointwise
   multiplication.
6. A strictly positive rational counterexample (`berstelSeq n = 5^n + Re((3 + 4i)^n)`):
   `0 < berstelSeq n` for all `n`, its ordinary generating function over `ℤ`
   satisfies `(1 - 11 X + 55 X^2 - 125 X^3) * ∑ berstelSeq n X^n = 2 - 14 X + 40 X^2`
   (and `berstelSeq` satisfies the corresponding order-3 integer recurrence), yet
   `berstelSeq` does not eventually agree with any `ℕ`-rational sequence (hence
   is not realized by `IsNRat`, `IsEntrySeq`, or `IsClosedWalkSeq`, even after
   changing finitely many initial terms).

Not covered: Soittola's theorem giving a full necessary-and-sufficient condition
for `ℕ`-rationality, the exact correspondence with undirected simple graphs, and
the formal-language equivalence with deterministic/unambiguous finite automata.

Source: https://mathoverflow.net/questions/44068
Parent formalization: @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_44068_c2

open scoped BigOperators

/-- A sequence is `ℕ`-rational if `a n = α ⬝ᵥ (A ^ n *ᵥ β)` for a finite
    nonnegative integer matrix `A` and nonnegative integer vectors `α, β`. -/
def IsNRat (a : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (α β : Fin d → ℕ),
    ∀ n : ℕ, a n = dotProduct α ((A ^ n).mulVec β)

/-- A sequence is a single-pair directed multigraph walk count for all `n ≥ 1`. -/
def IsEntrySeq (a : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (u v : Fin d),
    ∀ n : ℕ, 1 ≤ n → a n = (A ^ n) u v

/-- A sequence is a closed walk count from a single vertex in a directed multigraph. -/
def IsClosedWalkSeq (a : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (u : Fin d),
    ∀ n : ℕ, a n = (A ^ n) u u

/-- The linear recurrence sequence over `R` with coefficients `c` and initial values `init`:
    `a k = init k` for `k < d` and `a (n + d) = ∑ j : Fin d, c j * a (n + j)`. -/
def linRecSeq {R : Type*} [Semiring R] {d : ℕ} (c init : Fin d → R) : ℕ → R
  | n =>
    if h : n < d then init ⟨n, h⟩
    else ∑ j : Fin d, c j * linRecSeq c init (n - d + j.val)
termination_by n => n
decreasing_by omega

/-- Integer real and imaginary parts of `(3 + 4i)^n`. -/
def gaussPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussPow n
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

/-- The strictly positive sequence `a n = 5^n + Re((3 + 4i)^n) = 5^n (1 + cos(n θ))`
    with `cos θ = 3/5`, `sin θ = 4/5`. -/
def berstelSeq (n : ℕ) : ℕ :=
  ((5 : ℤ) ^ n + (gaussPow n).1).toNat

theorem main :
    (let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0];
      (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
        ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0) ∧
    (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (α β : Fin d → ℕ),
      ∃ p : Polynomial ℤ, p.Monic ∧ p.natDegree = d ∧
        ∀ n : ℕ,
          ∑ i ∈ Finset.range (d + 1),
            p.coeff i * ((dotProduct α ((A ^ (n + i)).mulVec β) : ℕ) : ℤ) = 0) ∧
    (∀ (d : ℕ) (hd : 0 < d) (c : Fin d → ℕ),
      ∃ C : Matrix (Fin d) (Fin d) ℕ,
        (C ^ 0) ⟨0, hd⟩ ⟨0, hd⟩ = 1 ∧
        (∀ n : ℕ, (C ^ (n + 1)) ⟨0, hd⟩ ⟨0, hd⟩ =
          ∑ j : Fin d, if j.val ≤ n then c j * (C ^ (n - j.val)) ⟨0, hd⟩ ⟨0, hd⟩ else 0) ∧
        (∀ n : ℕ, (C ^ (n + d)) ⟨0, hd⟩ ⟨0, hd⟩ =
          ∑ j : Fin d, c j * (C ^ (n + d - 1 - j.val)) ⟨0, hd⟩ ⟨0, hd⟩)) ∧
    (∀ (d : ℕ) (hd : 0 < d) (c init : Fin d → ℕ), IsNRat (linRecSeq c init)) ∧
    (∀ (d : ℕ) (hd : 0 < d) (c init : Fin d → ℤ),
      ∃ (C : Matrix (Fin d) (Fin d) ℤ) (α β : Fin d → ℤ),
        ∀ n : ℕ, linRecSeq c init n = dotProduct α ((C ^ n).mulVec β)) ∧
    (∀ a : ℕ → ℕ, IsNRat a → IsEntrySeq a) ∧
    (∀ a b : ℕ → ℕ, IsNRat a → IsNRat b →
      IsNRat (fun n => a n + b n) ∧ IsNRat (fun n => a n * b n)) ∧
    ((∀ n : ℕ, 0 < berstelSeq n) ∧
     (∀ n : ℕ,
       (berstelSeq (n + 3) : ℤ) =
         11 * (berstelSeq (n + 2) : ℤ) - 55 * (berstelSeq (n + 1) : ℤ) +
           125 * (berstelSeq n : ℤ)) ∧
     ((1 - 11 * PowerSeries.X + 55 * PowerSeries.X ^ 2 - 125 * PowerSeries.X ^ 3) *
        PowerSeries.mk (fun n => (berstelSeq n : ℤ)) =
          2 - 14 * PowerSeries.X + 40 * PowerSeries.X ^ 2) ∧
     (¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℕ) (α β : Fin d → ℕ) (N₀ : ℕ),
        ∀ n : ℕ, N₀ ≤ n → berstelSeq n = dotProduct α ((A ^ n).mulVec β)) ∧
     ¬ IsNRat berstelSeq ∧ ¬ IsEntrySeq berstelSeq ∧ ¬ IsClosedWalkSeq berstelSeq) := by
  sorry

end OMA.S_mo_44068_c2
