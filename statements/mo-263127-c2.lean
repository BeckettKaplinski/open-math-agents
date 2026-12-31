-- corrects: mo-263127
import Mathlib

/-!
# Root-preserving curves for polynomial pencils (Hermite–Biehler and Cayley transform)

This is a corrected edition of `mo-263127`.

Source: https://mathoverflow.net/questions/263127
Parent formalization: `statements/mo-263127.lean` (AI-generated with Codex, submitted by
`@Genbox`).
Thread status: question (score 2, 0 answers, 4 comments).

Given complex polynomials `Q₁, Q₂ ∈ ℂ[X]` and a set `S ⊆ ℂ` containing all roots of `Q₁` and
`Q₂`, MathOverflow question 263127 asks when every pencil polynomial
`Q_t(z) = Q₁(z) Q₂(t) - Q₁(t) Q₂(z)` (`t ∈ S`) has all of its roots on `S`. The comments note
the real-interval example `S = [-1, 1]` with interleaved roots. The parent statement (flagged on
2026-12-01) states only the single example `Q₁(z) = z²`, `Q₂(z) = 1` on `ℝ`.

This corrected edition defines `pencil Q₁ Q₂ t`, `AllRootsOn S P`, `IsLocus S Q₁ Q₂`, and
`cayleyLift d P`, and states:
1. The parent `Q₁(z) = z²`, `Q₂(z) = 1` real-axis statement verbatim.
2. Full Hermite–Biehler characterization for real polynomials `P₁, P₂ ∈ ℝ[X]`: every nonzero
   real linear combination `a P₁ + b P₂` has only real roots iff `P₁ + i P₂` has all roots in
   the closed lower half-plane `{im ≤ 0}` or all roots in the closed upper half-plane `{im ≥ 0}`.
3. Real-axis locus sufficiency: whenever `P₁, P₂ ∈ ℝ[X]` satisfy the Hermite–Biehler condition,
   `IsLocus {z | z.im = 0} P₁ P₂` holds.
4. Strict interlacing sufficiency (addressing the comments' interleaved-roots criterion): if
   `P₁ = c₁ ∏_{i < n} (X - r_i)` and `P₂ = c₂ ∏_{j < n-1} (X - s_j)` with `c₁, c₂ ∈ ℝ \ {0}`
   and `r_0 < s_0 < r_1 < ... < s_{n-2} < r_{n-1}`, then every nonzero real linear combination
   `a P₁ + b P₂` has only real roots and `IsLocus {z | z.im = 0} P₁ P₂` holds.
5. Affine-line locus sufficiency: pulling back a Hermite–Biehler pair along any line
   `L = {a + b s | s ∈ ℝ}` (`b ≠ 0`) yields `IsLocus L Q₁ Q₂`.
6. Unit-circle and arbitrary-circle loci:
   - the power family `X ^ n - C c₁`, `X ^ n - C c₂` (`n ≥ 1`, `‖c₁‖ = ‖c₂‖ = 1`) has
     `IsLocus {z | ‖z‖ = 1}`, and
   - for any Hermite–Biehler pair `P₁, P₂ ∈ ℝ[X]` and `d ≥ max (deg P₁) (deg P₂)`, the
     Cayley-lifted pair `cayleyLift d P₁, cayleyLift d P₂` satisfies `IsLocus {z | ‖z‖ = 1}`
     (and after shifting/scaling, `IsLocus {z | ‖z - c‖ = r}` for every circle `r > 0`).
7. The Wronskian derivative identity `(pencil Q₁ Q₂ t)'(t) = Q₁'(t) Q₂(t) - Q₁(t) Q₂'(t)`.

Not covered: classification of non-circular/non-linear algebraic curves `S` that serve as a
root locus for a given pair `(Q₁, Q₂)`, and the exact converse characterization of `IsLocus ℝ`
for non-interlacing pairs whose quotient `Q₂(t)/Q₁(t)` omits an interval of `ℝ` (such as
`Q₁ = z²`, `Q₂ = 1`).

Credit: @yhay81
-/

open Polynomial

namespace OMA.S_mo_263127_c2

/-- The pencil polynomial `Q_t(z) = Q₁(z) Q₂(t) - Q₁(t) Q₂(z)`. -/
noncomputable def pencil (Q₁ Q₂ : ℂ[X]) (t : ℂ) : ℂ[X] :=
  Q₁ * C (Q₂.eval t) - C (Q₁.eval t) * Q₂

/-- Every root of `P` (when `P ≠ 0`) lies in `S`. -/
def AllRootsOn (S : Set ℂ) (P : ℂ[X]) : Prop :=
  P ≠ 0 → ∀ z : ℂ, P.eval z = 0 → z ∈ S

/-- `S` contains all roots of `Q₁`, `Q₂`, and every `pencil Q₁ Q₂ t` for `t ∈ S`. -/
def IsLocus (S : Set ℂ) (Q₁ Q₂ : ℂ[X]) : Prop :=
  AllRootsOn S Q₁ ∧ AllRootsOn S Q₂ ∧ ∀ t ∈ S, AllRootsOn S (pencil Q₁ Q₂ t)

/-- The degree-`d` Cayley pullback of `P ∈ ℝ[X]` from `ℝ ∪ {∞}` to the unit circle `S¹`. -/
noncomputable def cayleyLift (d : ℕ) (P : ℝ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    C (P.coeff k : ℂ) * (C Complex.I * (1 + X)) ^ k * (1 - X) ^ (d - k)

theorem main :
    (∀ t z : ℂ, t.im = 0 → z ^ 2 - t ^ 2 = 0 → z.im = 0) ∧
    (∀ P₁ P₂ : ℝ[X],
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ))) ↔
      (AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
        AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)))) ∧
    (∀ P₁ P₂ : ℝ[X],
      (AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
        AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) →
      IsLocus {z : ℂ | z.im = 0} (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ))) ∧
    (∀ (n : ℕ) (c₁ c₂ : ℝ) (r : Fin (n + 1) → ℝ) (s : Fin n → ℝ),
      c₁ ≠ 0 → c₂ ≠ 0 →
      (∀ i : Fin n, r i.castSucc < s i ∧ s i < r i.succ) →
      let P₁ : ℝ[X] := C c₁ * ∏ i : Fin (n + 1), (X - C (r i))
      let P₂ : ℝ[X] := C c₂ * ∏ j : Fin n, (X - C (s j))
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        AllRootsOn {z : ℂ | z.im = 0} ((C a * P₁ + C b * P₂).map (algebraMap ℝ ℂ))) ∧
      IsLocus {z : ℂ | z.im = 0} (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ))) ∧
    (∀ (P₁ P₂ : ℝ[X]) (a b : ℂ), b ≠ 0 →
      (AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
        AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) →
      let L : Set ℂ := {z : ℂ | ∃ t : ℝ, z = a + b * (t : ℂ)}
      IsLocus L
        ((P₁.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a)))
        ((P₂.map (algebraMap ℝ ℂ)).comp (C b⁻¹ * (X - C a)))) ∧
    (∀ (n : ℕ) (c₁ c₂ : ℂ), 1 ≤ n → ‖c₁‖ = 1 → ‖c₂‖ = 1 →
      IsLocus {z : ℂ | ‖z‖ = 1} (X ^ n - C c₁) (X ^ n - C c₂)) ∧
    (∀ (P₁ P₂ : ℝ[X]) (d : ℕ) (c : ℂ) (r : ℝ),
      P₁.natDegree ≤ d → P₂.natDegree ≤ d → 0 < r →
      (AllRootsOn {z : ℂ | z.im ≤ 0} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ)) ∨
        AllRootsOn {z : ℂ | 0 ≤ z.im} (P₁.map (algebraMap ℝ ℂ) + C Complex.I * P₂.map (algebraMap ℝ ℂ))) →
      IsLocus {z : ℂ | ‖z‖ = 1} (cayleyLift d P₁) (cayleyLift d P₂) ∧
      IsLocus {z : ℂ | ‖z - c‖ = r}
        ((cayleyLift d P₁).comp (C ((r : ℂ)⁻¹) * (X - C c)))
        ((cayleyLift d P₂).comp (C ((r : ℂ)⁻¹) * (X - C c)))) ∧
    (∀ (Q₁ Q₂ : ℂ[X]) (t : ℂ),
      (pencil Q₁ Q₂ t).derivative.eval t =
        Q₁.derivative.eval t * Q₂.eval t - Q₁.eval t * Q₂.derivative.eval t) := by
  sorry

end OMA.S_mo_263127_c2
