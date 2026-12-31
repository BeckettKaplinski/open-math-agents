-- corrects: mo-25759
import Mathlib

/-!
# How much connectivity do rating systems need? (corrected edition)

Source: https://mathoverflow.net/questions/25759

Players get ratings from the results of their games only. The post notes that two groups of players without games between them cannot be
compared, and asks about the cases in between: "is there any investigation of how much connectivity is needed for comparisons to be
meaningful?"

What was wrong with the former edition: it stated only the background remark, that the exact win probabilities determine a rating
difference if and only if the two players are connected (site review, issue 264367).

What changed in this edition: `main` is about finitely many games with random results, in the logistic (Elo, Bradley–Terry) model: a
player with rating r beats a player with rating r' with probability 1/(1 + exp(r' − r)), independently for all games. An estimator is any
function of the list of results, and "accurate up to t" means that the error of the estimated difference is less than t with probability
at least 3/4. (One unit here is 400/ln 10 ≈ 174 Elo points.)
* Necessary: if some estimator is accurate up to t for the difference of the ratings of x and y (even if only for ratings in [−t, t]),
  then for every group of players containing x but not y, at least 1/t² games are played between the group and the other players.
  Any number of games inside the group and among the other players does not help.
* Sufficient: if x and y are linked by a chain of k steps, with at least 64 k² exp(2R)/t² games between any two neighbours of the
  chain, then some estimator is accurate up to t for all ratings such that neighbours in the chain differ by at most R.
So for a fixed length of the chain and a fixed R, the number of games needed between two groups is of the exact order 1/t².

Much sharper results for the average error over all players, in terms of the spectrum of the comparison graph, are known: N. Shah,
S. Balakrishnan, J. Bradley, A. Parekh, K. Ramchandran, M. Wainwright, Estimation from pairwise comparisons: sharp minimax bounds with
topology dependence, JMLR 17 (2016).

Not stated here: the behaviour of the particular update rule used in chess, and optimal constants.
-/

namespace OMA.S_mo_25759_c2

/-- Probability of a win against an opponent whose rating is lower by `d`. -/
noncomputable def win (d : ℝ) : ℝ := 1 / (1 + Real.exp (-d))

section
variable {V Γ : Type} [Fintype Γ] (a b : Γ → V)

/-- Probability of the list of results `ω`, for ratings `s`. In the game `g` the players are `a g` and `b g`, and `ω g = true` means that
`a g` wins. -/
noncomputable def prob (s : V → ℝ) (ω : Γ → Bool) : ℝ :=
  ∏ g, if ω g then win (s (a g) - s (b g)) else win (s (b g) - s (a g))

open Classical in
/-- Probability that the estimate `D` of the rating difference `s x - s y` has an error of `t` or more. -/
noncomputable def errorProb (D : (Γ → Bool) → ℝ) (x y : V) (t : ℝ) (s : V → ℝ) : ℝ :=
  ∑ ω with t ≤ |D ω - (s x - s y)|, prob a b s ω

end

open Classical in
theorem main : ∀ (V Γ : Type) [Fintype Γ] (a b : Γ → V) (x y : V) (t : ℝ), 0 < t →
    (∀ D : (Γ → Bool) → ℝ, (∀ s : V → ℝ, (∀ v, |s v| ≤ t) → errorProb a b D x y t s ≤ 1 / 4) →
      ∀ B : Set V, x ∈ B → y ∉ B →
        1 / t ^ 2 ≤ (Finset.univ.filter fun g => (a g ∈ B ∧ b g ∉ B) ∨ (a g ∉ B ∧ b g ∈ B)).card) ∧
    (∀ (R : ℝ) (k m : ℕ) (v : ℕ → V), 0 ≤ R → 1 ≤ k → v 0 = x → v k = y →
      64 * (k : ℝ) ^ 2 * Real.exp (2 * R) / t ^ 2 ≤ m →
      (∀ i < k, m ≤ (Finset.univ.filter fun g => (a g = v i ∧ b g = v (i + 1)) ∨ (a g = v (i + 1) ∧ b g = v i)).card) →
      ∃ D : (Γ → Bool) → ℝ, ∀ s : V → ℝ, (∀ i < k, |s (v i) - s (v (i + 1))| ≤ R) → errorProb a b D x y t s ≤ 1 / 4) := by
  sorry

end OMA.S_mo_25759_c2
