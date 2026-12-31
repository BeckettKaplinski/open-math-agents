-- corrects: arxiv-2307.00545
import Mathlib

/-!
# The polynomial `Q_k` below the minimum of a discrete renewal sequence

Source: Nikolai Nikolov and Mladen Savov, *Properties and conjectures regarding discrete renewal
sequences*, https://arxiv.org/abs/2307.00545 (v2; Mathematics and Informatics 67 (2024), 111-118),
Conjecture 3.7:

> For any `k ≥ 3`, `Q_k` is a maximal element in `A_k` and it is largest in `Â_k`.

The earlier formal statement was the paper's own Proposition 3.1. This file states the conjecture.

Conventions. `d = k - 1` is the number of variables. The variable with index `i : Fin d` is the
paper's `p_{i+1}`, and `p_k = 1 - p_1 - ... - p_{k-1}`.
-/

namespace OMA.S_arxiv_2307_00545_c2

open MvPolynomial

/-- The domain (2.6): `p_l ≥ 0` for `1 ≤ l ≤ k - 1` and `p_1 + ... + p_{k-1} ≤ 1`. -/
def Dom (d : ℕ) : Set (Fin d → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

/-- `mass d p l` is the probability `p_{l+1}` that a step equals `l + 1`. -/
noncomputable def mass (d : ℕ) (p : Fin d → ℝ) (l : ℕ) : ℝ :=
  if h : l < d then p ⟨l, h⟩ else if l = d then 1 - ∑ i, p i else 0

/-- The renewal masses, by the recurrence (2.2): `u_0 = 1` and
`u_{n+1} = p_1 u_n + p_2 u_{n-1} + ... + p_{n+1} u_0`. -/
noncomputable def renewal (d : ℕ) (p : Fin d → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), mass d p i * renewal d p (n - i)
decreasing_by omega

/-- The polynomial (2.5): `Q_k = p_1 (p_1 + p_2) ... (p_1 + ... + p_{k-1})`. -/
noncomputable def Q (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ j : Fin d, ∑ l ∈ Finset.univ.filter (fun l : Fin d => l ≤ j), X l

/-- The class `A_k` of (2.7): degree at most `k - 1`, and at most `m_k = min_{n ≥ 1} u_n` on the
domain. -/
def ClassA (d : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  P.totalDegree ≤ d ∧ ∀ p ∈ Dom d, ∀ n : ℕ, 1 ≤ n → eval p P ≤ renewal d p n

/-- `P̂(p_1, ..., p_{k-1}) = P(p_1, p_2 - p_1, ..., p_{k-1} - p_{k-2})`. -/
noncomputable def hat (d : ℕ) (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  bind₁ (fun i : Fin d =>
    if (i : ℕ) = 0 then X i else X i - X ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) P

/-- `P̂^j(p_1, ..., p_j) = P̂(p_1, ..., p_j, 1, ..., 1)`. -/
noncomputable def hatAt (d j : ℕ) (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  bind₁ (fun i : Fin d => if (i : ℕ) < j then X i else 1) (hat d P)

/-- The class `Â_k` of (2.9): members of `A_k` with `deg P̂^j ≤ j` for `1 ≤ j ≤ k - 1`. -/
def ClassAhat (d : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ClassA d P ∧ ∀ j : ℕ, 1 ≤ j → j ≤ d → (hatAt d j P).totalDegree ≤ j

/-- The partial order of the paper: `P₁ ≤ P₂` at every point of the domain. -/
def LeOn (d : ℕ) (P₁ P₂ : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ p ∈ Dom d, eval p P₁ ≤ eval p P₂

/-- `P` is a maximal element of the class `C`, as in (2.8). -/
def IsMaximalIn (d : ℕ) (C : MvPolynomial (Fin d) ℝ → Prop) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  C P ∧ ∀ P', C P' → LeOn d P P' → P' = P

/-- `P` is the largest element of the class `C`. -/
def IsLargestIn (d : ℕ) (C : MvPolynomial (Fin d) ℝ → Prop) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  C P ∧ ∀ P', C P' → LeOn d P' P

/-- Conjecture 3.7: for every `k ≥ 3`, `Q_k` is a maximal element of `A_k` and the largest element
of `Â_k`. -/
theorem main : ∀ k : ℕ, 3 ≤ k →
    IsMaximalIn (k - 1) (ClassA (k - 1)) (Q (k - 1)) ∧
      IsLargestIn (k - 1) (ClassAhat (k - 1)) (Q (k - 1)) := by
  sorry

end OMA.S_arxiv_2307_00545_c2
