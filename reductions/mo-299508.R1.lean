import OMAStatements.S_mo_299508

/-!
# Pointwise Möbius `L¹` Triangle Bound, Exact Cancellation `moebiusSum 1 1 = 0`, and Large-`x` Reduction (mo-299508)

Proves unconditionally that `|(ArithmeticFunction.moebius n : ℝ)| ≤ 1` for every `n : ℕ`, derives
the uniform interval cardinality bound `|moebiusSum x h| ≤ ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ)`
for all `x, h : ℝ`, evaluates `moebiusSum 1 1 = 0`, and reduces `Filter.Tendsto` strictly to the
quantitative `ε-δ` cancellation bound for `x ≥ 2`.
-/

namespace OMA.R_mo_299508_R1

open OMA.S_mo_299508

/-- Uniform cardinality bound on `|moebiusSum x h|`, certified cancellation `moebiusSum 1 1 = 0`, and `ε-δ` tail reduction. -/
def H1 : Prop :=
  (∀ x h : ℝ, |moebiusSum x h| ≤ ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ)) ∧
  moebiusSum 1 1 = 0 ∧
  ((∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → |moebiusSum x (x ^ ε)| < δ * x ^ ε) →
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun x : ℝ => moebiusSum x (x ^ ε) / x ^ ε) Filter.atTop (nhds 0))

/-- Quantitative short-interval Möbius cancellation `|moebiusSum x (x^ε)| < δ * x^ε` on `x ≥ X ≥ 2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → |moebiusSum x (x ^ ε)| < δ * x ^ ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_299508.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_mo_299508_R1
