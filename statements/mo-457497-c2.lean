-- corrects: mo-457497
import Mathlib

/-!
# Binary codes with both lower and upper bounds on pairwise distance

MathOverflow 457497 asks whether there is an analogue of the Gilbert-Varshamov
bound for binary codes of length `n` whose distinct codewords have pairwise
Hamming distances bounded both below (for example `n / 8`) and above (for
example `n / 2`), and asks for the maximum size of such codes (and in comment
1186130, for general upper bounds such as `n / 4`).

The unaccepted answer 464755 by aleph proposes restricting the code space to a
subset `S` of diameter at most `D` (such as a Hamming ball of radius `D / 2`)
and applying the Gu-Fuja generalized Gilbert-Varshamov bound: a code in `S` of
minimum distance `d` exists of size at least `|S| / avg_{x in S} |B_S(x, d-1)|`.

The parent statement `mo-457497` only determined the maximum size for `n = 2`
(it is 2). This corrected edition states:
1. the Gu-Fuja generalized Gilbert-Varshamov bound for every `n`, `d >= 1`, `D`,
   and every subset `S` of `{0, 1}^n` of diameter at most `D`,
2. the Hamming-ball diameter-`D` Gilbert-Varshamov bound for all `n`, `d >= 1`, `D`,
3. the constant-weight Gilbert-Varshamov bound for all `n`, `d >= 1`, `w <= n`,
   `2 * w <= D`,
4. the general asymptotic binary-entropy rate lower bounds (both Hamming-ball
   and constant-weight) for all `0 < alpha <= delta / 2` and `delta <= 1`,
5. the explicit exponential lower bound `2^(n / 4)` for all sufficiently large
   `n` in the question's `[n / 8, n / 2]` range,
6. the Hamming packing upper bound and the complement upper bound `2^(n - 1)`
   for `D < n`, and
7. the exact parent `n = 2` result verbatim.

Not covered: the exact asymptotic maximum exponent or exact finite-`n` formula
for codes with pairwise distance in `[n / 8, n / 2]` (or general `[alpha n, delta n]`),
which the question also asks for and which remains open in general; Kleitman's
maximal anticode theorem bounding every diameter-`D` subset by the Hamming ball
size is also not stated here.

Source: https://mathoverflow.net/questions/457497
Parent formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_457497_c2

def distance {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

def valid {n : ℕ} (d D : ℕ) (s : Finset (Fin n → Bool)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → d ≤ distance u v ∧ distance u v ≤ D

def validParent (s : Finset (Fin 2 → Bool)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 2 ≤ 8 * distance u v ∧ 2 * distance u v ≤ 2

def ball {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) (r : ℕ) :
    Finset (Fin n → Bool) :=
  S.filter fun y => distance x y ≤ r

def vol (n r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (r + 1), Nat.choose n t

noncomputable def binH (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

theorem main :
    (∀ (n d D : ℕ) (S : Finset (Fin n → Bool)), 1 ≤ d →
      (∀ u ∈ S, ∀ v ∈ S, distance u v ≤ D) →
      ∃ C ⊆ S, valid d D C ∧
        S.card ^ 2 ≤ C.card * ∑ x ∈ S, (ball S x (d - 1)).card) ∧
    (∀ n d D : ℕ, 1 ≤ d →
      ∃ C : Finset (Fin n → Bool), valid d D C ∧
        vol n (D / 2) ≤ C.card * vol n (d - 1)) ∧
    (∀ n d D w : ℕ, 1 ≤ d → w ≤ n → 2 * w ≤ D →
      ∃ C : Finset (Fin n → Bool), valid d D C ∧
        Nat.choose n w ≤
          C.card * ∑ j ∈ Finset.range ((d - 1) / 2 + 1),
            Nat.choose w j * Nat.choose (n - w) j) ∧
    (∀ α δ ε : ℝ, 0 < α → α < δ / 2 → δ ≤ 1 → 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
          α * n ≤ (distance u v : ℝ) ∧ (distance u v : ℝ) ≤ δ * n) ∧
        (2 : ℝ) ^ ((binH (δ / 2) - binH α - ε) * n) ≤ (C.card : ℝ)) ∧
    (∀ α δ ε : ℝ, 0 < α → α ≤ δ / 2 → δ ≤ 1 → 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
          α * n ≤ (distance u v : ℝ) ∧ (distance u v : ℝ) ≤ δ * n) ∧
        (2 : ℝ) ^ ((binH (δ / 2) - (δ / 2) * binH (α / δ) -
          (1 - δ / 2) * binH (α / (2 - δ)) - ε) * n) ≤ (C.card : ℝ)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
        n ≤ 8 * distance u v ∧ 2 * distance u v ≤ n) ∧
      (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (C.card : ℝ)) ∧
    (∀ n d D : ℕ, 1 ≤ d → ∀ C : Finset (Fin n → Bool), valid d D C →
      C.card * vol n ((d - 1) / 2) ≤ 2 ^ n) ∧
    (∀ n d D : ℕ, D < n → ∀ C : Finset (Fin n → Bool), valid d D C →
      C.card ≤ 2 ^ (n - 1)) ∧
    ((∀ s : Finset (Fin 2 → Bool), validParent s → s.card ≤ 2) ∧
      ∃ s : Finset (Fin 2 → Bool), validParent s ∧ s.card = 2) := by sorry

end OMA.S_mo_457497_c2
