-- corrects: mo-91039
import Mathlib

/-!
# The entropy bound on the volume of a Hamming ball and its applications

For `n` and `t <= n / 2`, the volume of a binary Hamming ball of radius `t` satisfies
`sum_{i=0}^t C(n, i) <= 2^(n * H(t / n))`, where `H(p) = (-p log p - (1 - p) log (1 - p)) / log 2`
is the binary entropy function in bits (`Real.binEntropy p / Real.log 2`).

The question states this bound and asks for simple, self-contained applications of it.
This corrected statement retains the parent inequality verbatim and states all three
applications given in the question comments and answers:
1. Gilbert-Varshamov lower bound (comment): for every `n` and `d` with `1 <= d` and
   `2 * (d - 1) <= n`, there exists a binary code `C` of length `n` and minimum Hamming
   distance at least `d` with `|C| >= 2^(n * (1 - H((d - 1) / n)))`.
2. Balanced binomial concentration and `G(n, 1/2)` edge discrepancy (answer of score 2):
   the quadratic bound `H(1/2 - x) <= 1 - 2 x^2 / log 2` for `x in [0, 1/2]`, the resulting
   non-asymptotic tail bound `sum_{|i - n/2| >= delta} C(n, i) <= 2 * 2^n * exp(-2 delta^2 / n)`,
   the `1 - o(1)` concentration of `Bin(n, 1/2)` inside `(n/2 - omega(n) sqrt(n), n/2 + omega(n) sqrt(n))`
   for every `omega(n) -> +infinity`, and the consequence that for `G(n, 1/2)` (modeled as
   uniform subsets of pairs `{i < j}` in `Fin n`) the fraction of graphs with
   `|#edges - #non-edges| <= omega(n) * n` tends to `1`.
3. Diameter lower bound for Cayley graphs of finite abelian groups (answer of score 2,
   after Newman and Rabinovich): for every finite additive commutative group `G`, symmetric
   generating set `S` of size `d`, and radius `L`, the number of elements reachable from `0`
   by a word of length at most `L` in `S` is at most `C(d + L, L) <= 2^((d + L) H(L / (d + L)))`,
   and for any `c0, c1 > 0` with `(c0 + c1) H(c1 / (c0 + c1)) < 1` and any `|G| >= 2`,
   if `|S| <= c0 log_2 |G|` and `L <= c1 log_2 |G|`, then some element of `G` is not reachable
   in at most `L` steps (so the Cayley diameter exceeds `c1 log_2 |G|`).

Note on the answer's binomial sum: the answer writes `sum_{l=0}^L C(d + l, l)` bounded by
`2^((d + L) H(L / (d + L)))`, whereas the exact weak-composition count of words of length
at most `L` in `d` commuting generators is `C(d + L, L)` (which is `sum_{l=0}^L C(d - 1 + l, l)`
for `d >= 1`), and `C(d + L, L) <= 2^((d + L) H(L / (d + L)))` holds unconditionally for all
`d, L : ℕ` (unlike `C(d + L + 1, L)` which can exceed `2^((d + L) H(L / (d + L)))`, e.g. at
`d = 1, L = 10`).

Source: https://mathoverflow.net/questions/91039 (question body, comments, and both answers).
Parent statement mo-91039 submitted by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: the expository/pedagogical question of which applications suit an introductory
course, and any formalization of `SimpleGraph` beyond identifying labeled graphs on `n`
vertices with subsets of `{(i, j) : Fin n x Fin n | i < j}`.
-/

namespace OMA.S_mo_91039_c2

/-- Binary entropy in bits: `Real.binEntropy p / Real.log 2`. -/
noncomputable def binH (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

/-- Elements of `G` reachable from `0` by a word of length at most `L` in `S`. -/
def Reachable {G : Type} [AddCommGroup G] (S : Finset G) (L : ℕ) (g : G) : Prop :=
  ∃ l : List G, l.length ≤ L ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum = g

/-- The set of unordered pairs of distinct vertices of `Fin n`, represented by `i < j`. -/
abbrev EdgePair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem main :
    (∀ n t : ℕ, 2 * t ≤ n →
      (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤
        (2 : ℝ) ^ ((n : ℝ) * binH ((t : ℝ) / n))) ∧
    (∀ n d : ℕ, 1 ≤ d → 2 * (d - 1) ≤ n →
      ∃ C : Finset (Fin n → Bool),
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) ∧
        (2 : ℝ) ^ ((n : ℝ) * (1 - binH (((d - 1 : ℕ) : ℝ) / n))) ≤ (C.card : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      binH (1 / 2 - x) ≤ 1 - 2 * x ^ 2 / Real.log 2) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
      (∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ => δ ≤ |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ)) ≤ 2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ))) ∧
    (∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop →
      Filter.Tendsto
        (fun n : ℕ =>
          (∑ i ∈ (Finset.range (n + 1)).filter
            (fun i : ℕ => |(i : ℝ) - (n : ℝ) / 2| < ω n * Real.sqrt n),
            (n.choose i : ℝ)) / (2 : ℝ) ^ n)
        Filter.atTop (nhds 1)) ∧
    (∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop →
      Filter.Tendsto
        (fun n : ℕ =>
          ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
            |(G.card : ℝ) - ((n.choose 2 - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))).card : ℝ) /
            (2 : ℝ) ^ (n.choose 2))
        Filter.atTop (nhds 1)) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (L : ℕ),
      ∃ B : Finset G, (∀ g : G, Reachable S L g → g ∈ B) ∧
        B.card ≤ (S.card + L).choose L ∧
        ((S.card + L).choose L : ℝ) ≤
          (2 : ℝ) ^ (((S.card + L : ℕ) : ℝ) * binH ((L : ℝ) / ((S.card + L : ℕ) : ℝ)))) ∧
    (∀ c₀ c₁ : ℝ, 0 < c₀ → 0 < c₁ → (c₀ + c₁) * binH (c₁ / (c₀ + c₁)) < 1 →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (L : ℕ),
        2 ≤ Fintype.card G →
        (∀ s ∈ S, -s ∈ S) →
        (S.card : ℝ) ≤ c₀ * Real.logb 2 (Fintype.card G : ℝ) →
        (L : ℝ) ≤ c₁ * Real.logb 2 (Fintype.card G : ℝ) →
        ∃ g : G, ¬ Reachable S L g) := by
  sorry

end OMA.S_mo_91039_c2
