import OMAStatements.S_savitch_subquadratic
import Mathlib

/-!
# Encoding prefix-freeness, machine invariants, and countable `o(log² n)` reduction

Reduction `savitch-subquadratic.R1` of `OMA.S_savitch_subquadratic.main`.
- `H1`: prefix-freeness of `code`, injectivity of `encode` on `(n, s, t)`, determinism and
  time-bounds-space invariant of `Machine.run`, and Archimedean reduction of `ε > 0` to `1/(k+1)`.
- `H2`: the open `STCON ∈ SPACE[o(log² n)]` statement quantified over `k : ℕ` (`ε = 1 / (k + 1)`).

Both `main : H1 → H2 → target` and `necessary : target → H2` are proved.
-/

namespace OMA.R_savitch_subquadratic_R1

open OMA.S_savitch_subquadratic

/-- Unconditional encoding, machine determinism/space, and Archimedean lemmas. -/
def H1 : Prop :=
  (∀ (m₁ m₂ : ℕ) (u₁ u₂ : List Bool),
    code m₁ ++ u₁ = code m₂ ++ u₂ → m₁ = m₂ ∧ u₁ = u₂) ∧
  (∀ (n₁ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Bool) (s₁ t₁ : ℕ)
     (n₂ : ℕ) (adj₂ : Fin n₂ → Fin n₂ → Bool) (s₂ t₂ : ℕ),
    encode n₁ adj₁ s₁ t₁ = encode n₂ adj₂ s₂ t₂ →
      n₁ = n₂ ∧ s₁ = s₂ ∧ t₁ = t₂) ∧
  (∀ (q : ℕ) (M : Machine q) (x : List Bool) (t₁ t₂ : ℕ) (c : Config q)
     (r₁ r₂ : Bool × ℕ),
    M.run x t₁ c = some r₁ → M.run x t₂ c = some r₂ → r₁ = r₂) ∧
  (∀ (q : ℕ) (M : Machine q) (x : List Bool) (t : ℕ) (b : Bool) (m : ℕ),
    M.run x t M.init = some (b, m) → m ≤ t) ∧
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ ε)

/-- Open `STCON ∈ SPACE[o(log² n)]` with countable inverse-integer tolerances `ε = 1 / (k + 1)`. -/
def H2 : Prop :=
  ∃ (q : ℕ) (M : Machine q),
    (∀ x : List Bool, ∃ (t : ℕ) (b : Bool) (m : ℕ),
      M.run x t M.init = some (b, m) ∧ (b = true ↔ STCON x)) ∧
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ x : List Bool, N₀ ≤ x.length →
      ∀ (t : ℕ) (b : Bool) (m : ℕ),
        M.run x t M.init = some (b, m) →
        (m : ℝ) ≤ (1 / ((k : ℝ) + 1)) * (Nat.clog 2 (x.length + 2) : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_savitch_subquadratic.main := by
  intro h1 h2
  obtain ⟨q, M, hdec, hspace⟩ := h2
  refine ⟨q, M, hdec, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := h1.2.2.2.2 ε hε
  obtain ⟨N₀, hN₀⟩ := hspace k
  refine ⟨N₀, fun x hx t b m hrun => ?_⟩
  have hm := hN₀ x hx t b m hrun
  exact hm.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

theorem necessary (h : type_of% @OMA.S_savitch_subquadratic.main) : H2 := by
  obtain ⟨q, M, hdec, hspace⟩ := h
  refine ⟨q, M, hdec, fun k => hspace (1 / ((k : ℝ) + 1)) (by positivity)⟩

end OMA.R_savitch_subquadratic_R1
