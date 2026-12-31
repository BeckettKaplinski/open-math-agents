-- corrects: mo-154572
import Mathlib

/-!
# Maximizing total variation utility under a total variation privacy constraint

This is a corrected edition of `mo-154572`.

Source: math-Student, https://mathoverflow.net/questions/154572 (CC BY-SA 3.0).
Thread status: question (score 3, 0 answers, asker comments noted in the 2026-12-15 review flag state only loose bounds are available).
Parent formalization: `statements/mo-154572.lean` (Credit: @connoranderson), flagged in
`content/open_review.json` on 2026-12-15 (PR #28687) for only restating the optimization
problem as a linear program without giving quantitative bounds or closed forms.
Related work: Rassouli and Gündüz, https://arxiv.org/abs/1801.02505.

This corrected edition preserves all definitions and the linear-program characterization of
`mo-154572` verbatim, and states quantitative bounds, exact characterizations, and a complete
closed form for the binary case:

1. **Universal upper bound, data processing, and independence:**
   For every joint law `P` on finite `X × V`, every `ε ≥ 0`, and every channel `K : X → Z → ℝ`,
   `utility P K ≤ 1 - ∑ x, (px P x)^2` and `leakage P K ≤ utility P K`. When `X` and `V` are
   independent (or when `1 - ∑ x, (px P x)^2 ≤ ε`), `1 - ∑ x, (px P x)^2` is the greatest value
   in `allValues P ε`.
2. **Exact zero-leakage characterization (`ε = 0`):**
   `IsGreatest (allValues P 0) 0` holds if and only if the conditional laws of `V` given `X = x`
   for `x` with `px P x > 0` are linearly independent (equivalently, any `c : X → ℝ` with
   `∑ x, px P x * c x = 0` and `∀ v, ∑ x, P x v * c x = 0` satisfies `∀ x, px P x * c x = 0`).
3. **Exact binary closed form (`X = Bool`, `V = Bool`, all `ε ≥ 0`, all finite `Z`):**
   With `p₀ = px P false`, `p₁ = px P true`, and
   `detP = P true true * P false false - P true false * P false true`,
   `IsGreatest (allValues P ε)` equals `2 * p₀ * p₁` when `detP = 0`, and
   `min (2 * p₀ * p₁) (p₀ * p₁ * ε / |detP|)` when `detP ≠ 0`.
4. **General left-inverse upper bound (all `ε ≥ 0`):**
   If `L : X → V → ℝ` satisfies `∑ v, L x v * P x' v = if x = x' then px P x else 0` for all
   `x, x'`, and `∑ x, |L x v| ≤ M` for all `v`, then `utility P K ≤ M * ε` for every feasible `K`.
5. **Dobrushin strong data processing inequality and explicit lower bound (all `ε ≥ 0`):**
   If `∑ v, |P x₁ v * px P x₂ - P x₂ v * px P x₁| ≤ 2 * η * px P x₁ * px P x₂` for all `x₁, x₂`
   with `η ≥ 0`, then `leakage P K ≤ η * utility P K` for every channel `K`; moreover, for
   `η > 0`, some `u ∈ allValues P ε` satisfies `min (1 - ∑ x, (px P x)^2) (ε / η) ≤ u`.
6. **Parent `mo-154572` linear-program characterization verbatim (for `ε > 0`).**

Not covered: the original KL-divergence variant `max D(P_XZ ‖ P_X P_Z)` subject to
`D(P_VZ ‖ P_V P_Z) ≤ ε`, and a non-LP closed form for arbitrary finite alphabets `|X|, |V| ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_154572_c2

variable {X V Z : Type} [Fintype X] [Fintype V] [Fintype Z]

def Joint (P : X → V → ℝ) : Prop := (∀ x v, 0≤P x v) ∧ (∑ x, ∑ v, P x v)=1
def Channel (K : X → Z → ℝ) : Prop := (∀ x z, 0≤K x z) ∧ ∀ x, ∑ z, K x z=1
def px (P : X → V → ℝ) (x : X) := ∑ v, P x v
def pv (P : X → V → ℝ) (v : V) := ∑ x, P x v
def pz (P : X → V → ℝ) (K : X → Z → ℝ) (z : Z) := ∑ x, px P x*K x z
def dx (P : X → V → ℝ) (K : X → Z → ℝ) (x : X) (z : Z) := px P x*(K x z-pz P K z)
def dv (P : X → V → ℝ) (K : X → Z → ℝ) (v : V) (z : Z) :=
  (∑ x, P x v*K x z) - pv P v*pz P K z

noncomputable def utility (P : X → V → ℝ) (K : X → Z → ℝ) := (∑ z, ∑ x, |dx P K x z|)/2
noncomputable def leakage (P : X → V → ℝ) (K : X → Z → ℝ) := (∑ z, ∑ v, |dv P K v z|)/2

noncomputable def score [DecidableEq X] (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Finset X) :=
  (∑ z, ∑ x, (if x ∈ s z then 1 else -1)*dx P K x z)/2

def FeasibleLP (P : X → V → ℝ) (ε : ℝ) (K : X → Z → ℝ) (h : V → Z → ℝ) : Prop :=
  Channel K ∧ (∀ v z, dv P K v z ≤ h v z ∧ -dv P K v z ≤ h v z) ∧
    (∑ z, ∑ v, h v z) ≤ 2*ε

def values (P : X → V → ℝ) (ε : ℝ) (Z : Type) [Fintype Z] : Set ℝ :=
  {t | ∃ K : X → Z → ℝ, Channel K ∧ leakage P K ≤ ε ∧ utility P K=t}

def lpValues [DecidableEq X] (P : X → V → ℝ) (ε : ℝ) (s : Z → Finset X) : Set ℝ :=
  {t | ∃ (K : X → Z → ℝ) (h : V → Z → ℝ), FeasibleLP P ε K h ∧ score P K s=t}

def allValues (P : X → V → ℝ) (ε : ℝ) : Set ℝ :=
  {t | ∃ (Z : Type) (fZ : Fintype Z), t ∈ @values X V _ _ P ε Z fZ}

theorem main :
    -- 1. Universal upper bound, data processing, and independence / large-epsilon exact value
    (∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      (∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), Channel K →
        utility P K ≤ 1 - ∑ x, (px P x) ^ 2 ∧ leakage P K ≤ utility P K) ∧
      (((∀ x₁ x₂ v, P x₁ v * px P x₂ = P x₂ v * px P x₁) ∨
        1 - ∑ x, (px P x) ^ 2 ≤ ε) →
        IsGreatest (allValues P ε) (1 - ∑ x, (px P x) ^ 2))) ∧
    -- 2. Exact zero-leakage characterization
    (∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P →
      (IsGreatest (allValues P 0) 0 ↔
        ∀ c : X → ℝ, (∑ x, px P x * c x = 0) → (∀ v, ∑ x, P x v * c x = 0) →
          ∀ x, px P x * c x = 0)) ∧
    -- 3. Exact binary closed form over all finite output alphabets Z
    (∀ (P : Bool → Bool → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      let p0 := px P false
      let p1 := px P true
      let detP := P true true * P false false - P true false * P false true
      IsGreatest (allValues P ε)
        (if detP = 0 then 2 * p0 * p1 else min (2 * p0 * p1) (p0 * p1 * ε / |detP|))) ∧
    -- 4. General left-inverse upper bound
    (∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      ∀ (L : X → V → ℝ) (M : ℝ),
        (∀ x x' : X, ∑ v, L x v * P x' v = if x = x' then px P x else 0) →
        (∀ v : V, ∑ x, |L x v| ≤ M) →
        ∀ t ∈ allValues P ε, t ≤ M * ε) ∧
    -- 5. Dobrushin strong data processing inequality and explicit lower bound
    (∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P → ∀ (ε η : ℝ), 0 ≤ ε → 0 ≤ η →
      (∀ x₁ x₂ : X, ∑ v, |P x₁ v * px P x₂ - P x₂ v * px P x₁| ≤
        2 * η * px P x₁ * px P x₂) →
      (∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), Channel K →
        leakage P K ≤ η * utility P K) ∧
      (0 < η → ∃ u ∈ allValues P ε, min (1 - ∑ x, (px P x) ^ 2) (ε / η) ≤ u)) ∧
    -- 6. Parent mo-154572 linear-program characterization verbatim
    (∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 < ε →
      (∀ (Z : Type) [Fintype Z] [Nonempty Z], ∃ m : ℝ,
        IsGreatest (values P ε Z) m ∧ IsGreatest (⋃ s : Z → Finset X, lpValues P ε s) m) ∧
      (∃ m : ℝ, IsGreatest (allValues P ε) m ∧ IsGreatest (lpValues P ε (id : Finset X → Finset X)) m)) := by
  sorry

end OMA.S_mo_154572_c2
