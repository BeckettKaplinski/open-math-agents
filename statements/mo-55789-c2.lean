-- corrects: mo-55789
import Mathlib

/-!
# Mutual hitting measures between two sets in a finite irreducible Markov chain

Given disjoint nonempty subsets `X₁`, `X₂` of the state space `V` of a finite irreducible
Markov chain with transition matrix `P`, the question defines mutual hitting probability
measures `μ₁` on `X₁` and `μ₂` on `X₂` such that:
- starting from `μ₁`, the first hitting point in `X₂` has distribution `μ₂`, and
- starting from `μ₂`, the first hitting point in `X₁` has distribution `μ₁`.

It recalls the unbiased random walk on `ZMod 5` with `X₁ = {0, 1}`, `X₂ = {3, 4}`,
`μ₁(0) = μ₂(4) = 2/3`, `μ₁(1) = μ₂(3) = 1/3`, and asks how to understand these measures
via standard Markov chain constructions.

The answer (and George Lowther's comment) constructs the lifted chain on `V × Bool` that
records whether the chain's most recent visit to `X₁ ∪ X₂` was in `X₁` (`false`) or `X₂`
(`true`), so that `μ₁` and `μ₂` arise from the stationary distribution of the lifted chain
(specifically, as the normalized entry fluxes into `X₁ × {false}` from `V × {true}` and
into `X₂ × {true}` from `V × {false}`).

This corrected statement retains the parent `ZMod 5` example verbatim and states:
1. For every finite state space `V`, irreducible row-stochastic matrix `P : V → V → ℝ`, and
   disjoint nonempty `X₁, X₂ : Finset V`, the discrete Dirichlet hitting matrix `h` to `X₂`
   exists uniquely, is nonnegative, and has rows summing to `1` on `X₂`.
2. For any such `P, X₁, X₂, h, g`, there exists a unique pair of probability distributions
   `(μ₁, μ₂)` supported on `X₁` and `X₂` satisfying the mutual hitting equations
   `∀ y ∈ X₂, ∑ x ∈ X₁, μ₁ x * h x y = μ₂ y` and `∀ x ∈ X₁, ∑ y ∈ X₂, μ₂ y * g y x = μ₁ x`.
3. Lifted-chain characterization: the lifted chain `liftedP P X₁ X₂` on `V × Bool` admits
   a unique stationary probability distribution `π`, and `(μ₁, μ₂)` is exactly the
   normalized entry flux of `π` into `X₁ × {false}` (from `V × {true}`) and into
   `X₂ × {true}` (from `V × {false}`).

Source: https://mathoverflow.net/questions/55789 (question body, comments, and answer).
Parent statement mo-55789 submitted by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: infinite-state or reducible Markov chains.
-/

namespace OMA.S_mo_55789_c2

/-- A row-stochastic transition matrix on `V`. -/
def IsStochastic {V : Type} [Fintype V] (P : V → V → ℝ) : Prop :=
  (∀ x y : V, 0 ≤ P x y) ∧ ∀ x : V, ∑ y : V, P x y = 1

/-- Irreducibility of a finite transition matrix: every pair of states communicates in some
number of steps with positive probability. -/
def IsIrreducible {V : Type} [Fintype V] [DecidableEq V] (P : V → V → ℝ) : Prop :=
  ∀ x y : V, ∃ k : ℕ, 0 < ((Matrix.of P) ^ k) x y

/-- Discrete Dirichlet characterization of the first-hitting distribution of `T`. -/
def IsHitting {V : Type} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (T : Finset V) (h : V → V → ℝ) : Prop :=
  (∀ x ∈ T, ∀ y : V, h x y = if x = y then 1 else 0) ∧
  (∀ x : V, x ∉ T → ∀ y : V, h x y = ∑ z : V, P x z * h z y)

/-- Mutual hitting pair of probability distributions on `X₁` and `X₂`. -/
def IsMutualHitting {V : Type} [Fintype V]
    (X₁ X₂ : Finset V) (h g : V → V → ℝ) (μ₁ μ₂ : V → ℝ) : Prop :=
  (∀ x : V, 0 ≤ μ₁ x) ∧ (∀ x : V, x ∉ X₁ → μ₁ x = 0) ∧ (∑ x ∈ X₁, μ₁ x = 1) ∧
  (∀ y : V, 0 ≤ μ₂ y) ∧ (∀ y : V, y ∉ X₂ → μ₂ y = 0) ∧ (∑ y ∈ X₂, μ₂ y = 1) ∧
  (∀ y ∈ X₂, ∑ x ∈ X₁, μ₁ x * h x y = μ₂ y) ∧
  (∀ x ∈ X₁, ∑ y ∈ X₂, μ₂ y * g y x = μ₁ x)

/-- Flag update of the lifted chain recording whether the most recent visit to `X₁ ∪ X₂`
was in `X₁` (`false`) or `X₂` (`true`). -/
def nextFlag {V : Type} [DecidableEq V] (X₁ X₂ : Finset V) (b : Bool) (z : V) : Bool :=
  if z ∈ X₁ then false else if z ∈ X₂ then true else b

/-- Transition matrix of the lifted chain on `V × Bool`. -/
def liftedP {V : Type} [DecidableEq V] (P : V → V → ℝ) (X₁ X₂ : Finset V)
    (p q : V × Bool) : ℝ :=
  if q.2 = nextFlag X₁ X₂ p.2 q.1 then P p.1 q.1 else 0

/-- Stationary probability distribution for a transition matrix `Q`. -/
def IsStationary {W : Type} [Fintype W] (Q : W → W → ℝ) (π : W → ℝ) : Prop :=
  (∀ w : W, 0 ≤ π w) ∧ (∑ w : W, π w = 1) ∧
  (∀ w : W, ∑ u : W, π u * Q u w = π w)

theorem main :
    (∀ h g : ZMod 5 → ZMod 5 → ℚ,
      (∀ y x : ZMod 5, x ∈ ({3, 4} : Finset (ZMod 5)) → h x y = if x = y then 1 else 0) →
      (∀ y x : ZMod 5, x ∉ ({3, 4} : Finset (ZMod 5)) →
        h x y = (h (x + 1) y + h (x - 1) y) / 2) →
      (∀ y x : ZMod 5, x ∈ ({0, 1} : Finset (ZMod 5)) → g x y = if x = y then 1 else 0) →
      (∀ y x : ZMod 5, x ∉ ({0, 1} : Finset (ZMod 5)) →
        g x y = (g (x + 1) y + g (x - 1) y) / 2) →
      ∀ μ₁ μ₂ : ZMod 5 → ℚ,
        μ₁ 0 = 2 / 3 → μ₁ 1 = 1 / 3 → μ₂ 4 = 2 / 3 → μ₂ 3 = 1 / 3 →
        (∀ y ∈ ({3, 4} : Finset (ZMod 5)), ∑ x ∈ ({0, 1} : Finset (ZMod 5)), μ₁ x * h x y = μ₂ y) ∧
        (∀ y ∈ ({0, 1} : Finset (ZMod 5)), ∑ x ∈ ({3, 4} : Finset (ZMod 5)), μ₂ x * g x y = μ₁ y)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (X₁ X₂ : Finset V),
      IsStochastic P → IsIrreducible P →
      Disjoint X₁ X₂ → X₁.Nonempty → X₂.Nonempty →
      ∃! h : V → V → ℝ, IsHitting P X₂ h ∧
        (∀ x y : V, 0 ≤ h x y) ∧ (∀ x : V, ∑ y ∈ X₂, h x y = 1)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (X₁ X₂ : Finset V)
      (h g : V → V → ℝ),
      IsStochastic P → IsIrreducible P →
      Disjoint X₁ X₂ → X₁.Nonempty → X₂.Nonempty →
      IsHitting P X₂ h → IsHitting P X₁ g →
      (∃! p : (V → ℝ) × (V → ℝ), IsMutualHitting X₁ X₂ h g p.1 p.2) ∧
      (∃! π : (V × Bool) → ℝ, IsStationary (liftedP P X₁ X₂) π) ∧
      (∀ (π : (V × Bool) → ℝ) (μ₁ μ₂ : V → ℝ),
        IsStationary (liftedP P X₁ X₂) π →
        IsMutualHitting X₁ X₂ h g μ₁ μ₂ →
        let c : ℝ := ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x
        0 < c ∧
        (∀ x ∈ X₁, μ₁ x = (∑ u : V, π (u, true) * P u x) / c) ∧
        (∀ y ∈ X₂, μ₂ y = (∑ u : V, π (u, false) * P u y) / c))) := by
  sorry

end OMA.S_mo_55789_c2
