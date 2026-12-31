-- corrects: mo-343020
import Mathlib

/-!
# Criteria for iterative square roots f(f(x)) = g(x)

This is a corrected edition of `mo-343020`.

Source: https://mathoverflow.net/questions/343020
Parent formalization: `statements/mo-343020.lean` (AI-generated with Codex, submitted by
`@Genbox`).
Thread status: question (score 3, 0 answers, 4 comments).

MathOverflow question 343020 asks for criteria ensuring the solvability of the functional
equation `f (f x) = g x` in three settings:
1. `g` an arbitrary function (asking for an arbitrary `f`),
2. `g` continuous (asking for a continuous `f`),
3. `g` continuously differentiable (asking for a `C¹` `f`).
The parent statement (flagged on 2026-12-01) states only that real affine maps `x ↦ a x + b`
with `a ≥ 0` admit a `C¹` iterative square root.

This corrected edition states:
1. The parent affine `C¹` statement verbatim.
2. Complete characterization for nonconstant real affine maps `x ↦ a x + b` (`a ≠ 0`): a `C⁰`
   or `C¹` iterative square root exists iff `0 < a`, while an arbitrary (possibly
   discontinuous) iterative square root exists for every `a ≠ 0`.
3. For arbitrary self-maps `g : α → α` (not assumed injective or bijective), the necessary
   condition that for every positive even `k`, the set of minimal-period-`k` orbits admits a
   fixed-point-free involution.
4. For every injective self-map `g : α → α` (on any type `α`, finite or infinite), the exact
   if-and-only-if criterion: `∃ f, ∀ x, f (f x) = g x` iff the even-length cycle orbits, the
   `ℤ`-chain orbits, and the roots `α \ range g` each admit a fixed-point-free involution.
5. For every bijection `g : Equiv.Perm α`, the exact if-and-only-if criterion (dropping the
   empty root set), and for finite `α`, the parity criterion that every positive even `k` has
   an even number of minimal-period-`k` orbits.
6. In the `C⁰` setting on `ℝ`: no strictly decreasing continuous `g : ℝ → ℝ` has a continuous
   iterative square root, whereas every strictly increasing continuous bijection `g : ℝ → ℝ`
   without fixed points (`(∀ x, x < g x) ∨ (∀ x, g x < x)`) admits a continuous strictly
   increasing iterative square root.
7. In the `C¹` setting on `ℝ`: at any fixed point `p` of a differentiable iterative square
   root `f`, `0 ≤ deriv g p`; and every fixed-point-free `C¹` diffeomorphism `g : ℝ → ℝ` with
   `0 < deriv g x` everywhere and `g x → ±∞` as `x → ±∞` admits a `C¹` strictly increasing
   iterative square root.

Not covered: a full necessary-and-sufficient graph-theoretic criterion for arbitrary
non-injective self-maps `g : α → α` (with merging trees), and a full necessary-and-sufficient
`C⁰` or `C¹` criterion for arbitrary real functions with fixed points or non-monotone maps.

Credit: @yhay81
-/

namespace OMA.S_mo_343020_c2

def HasFpfInvolution (β : Type) : Prop :=
  ∃ τ : β → β, (∀ b, τ (τ b) = b) ∧ ∀ b, τ b ≠ b

def SameOrbit {α : Type} (g : α → α) (x y : α) : Prop :=
  ∃ m n : ℕ, g^[m] x = g^[n] y

def orbitSetoid {α : Type} (g : α → α) : Setoid α where
  r := SameOrbit g
  iseqv :=
    { refl := fun x => ⟨0, 0, rfl⟩
      symm := fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
      trans := fun {x y z} ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ =>
        ⟨m₂ + m₁, n₁ + n₂, by
          calc g^[m₂ + m₁] x = g^[m₂] (g^[m₁] x) := Function.iterate_add_apply g m₂ m₁ x
            _ = g^[m₂] (g^[n₁] y) := by rw [h₁]
            _ = g^[n₁] (g^[m₂] y) := by
              rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
            _ = g^[n₁] (g^[n₂] z) := by rw [h₂]
            _ = g^[n₁ + n₂] z := (Function.iterate_add_apply g n₁ n₂ z).symm⟩ }

def IsMinPeriod {α : Type} (g : α → α) (k : ℕ) (x : α) : Prop :=
  0 < k ∧ g^[k] x = x ∧ ∀ m : ℕ, 0 < m → m < k → g^[m] x ≠ x

def CycleOrbits {α : Type} (g : α → α) (k : ℕ) : Type :=
  Quotient (Setoid.comap (Subtype.val : {x : α // IsMinPeriod g k x} → α) (orbitSetoid g))

def IsZChain {α : Type} (g : α → α) (x : α) : Prop :=
  (∀ k : ℕ, 0 < k → g^[k] x ≠ x) ∧ ∀ n : ℕ, ∃ y : α, g^[n] y = x

def ZChainOrbits {α : Type} (g : α → α) : Type :=
  Quotient (Setoid.comap (Subtype.val : {x : α // IsZChain g x} → α) (orbitSetoid g))

theorem main :
    (∀ a b : ℝ, 0 ≤ a → ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b) ∧
    (∀ a b : ℝ, a ≠ 0 →
      ((∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = a * x + b) ↔ 0 < a) ∧
      ((∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b) ↔ 0 < a) ∧
      (∃ f : ℝ → ℝ, ∀ x, f (f x) = a * x + b)) ∧
    (∀ (α : Type) (g : α → α),
      (∃ f : α → α, ∀ x, f (f x) = g x) →
      ∀ k : ℕ, 0 < k → Even k → HasFpfInvolution (CycleOrbits g k)) ∧
    (∀ (α : Type) (g : α → α), Function.Injective g →
      ((∃ f : α → α, ∀ x, f (f x) = g x) ↔
        (∀ k : ℕ, 0 < k → Even k → HasFpfInvolution (CycleOrbits g k)) ∧
        HasFpfInvolution (ZChainOrbits g) ∧
        HasFpfInvolution {r : α // r ∉ Set.range g})) ∧
    (∀ (α : Type) (g : Equiv.Perm α),
      (∃ f : α → α, ∀ x, f (f x) = g x) ↔
        (∀ k : ℕ, 0 < k → Even k → HasFpfInvolution (CycleOrbits g k)) ∧
        HasFpfInvolution (ZChainOrbits g)) ∧
    (∀ (α : Type) [Fintype α] (g : Equiv.Perm α),
      (∃ f : α → α, ∀ x, f (f x) = g x) ↔
        ∀ k : ℕ, 0 < k → Even k → Even (Nat.card (CycleOrbits g k))) ∧
    (∀ g : ℝ → ℝ, Continuous g → StrictAnti g →
      ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = g x) ∧
    (∀ g : ℝ → ℝ, Continuous g → StrictMono g →
      Filter.Tendsto g Filter.atBot Filter.atBot →
      Filter.Tendsto g Filter.atTop Filter.atTop →
      ((∀ x, x < g x) ∨ (∀ x, g x < x)) →
      ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ∀ x, f (f x) = g x) ∧
    (∀ g f : ℝ → ℝ, (∀ x, f (f x) = g x) → Differentiable ℝ f →
      ∀ p : ℝ, f p = p → 0 ≤ deriv g p) ∧
    (∀ g : ℝ → ℝ, ContDiff ℝ 1 g → (∀ x, 0 < deriv g x) →
      Filter.Tendsto g Filter.atBot Filter.atBot →
      Filter.Tendsto g Filter.atTop Filter.atTop →
      ((∀ x, x < g x) ∨ (∀ x, g x < x)) →
      ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ StrictMono f ∧ ∀ x, f (f x) = g x) := by
  sorry

end OMA.S_mo_343020_c2
