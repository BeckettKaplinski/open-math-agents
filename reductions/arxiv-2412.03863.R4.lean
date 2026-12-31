import OMAStatements.S_arxiv_2412_03863

-- Reduction arxiv-2412.03863.R4 of Further analysis on the second frequency of union-closed set families
-- Credit: @EHRobinson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A split by the number k in Nagel's conjecture. It proves nothing by itself.
-- H1 is the case k = 2, the second frequency, which is the subject of the source article.
-- It is known: S. Das and S. Wu, "Frequent elements in union-closed set families"
-- (arXiv:2412.03862, version 3), Theorem 1.4, prove the conjecture for every k at least 2.
-- H2 is every other k. It contains k = 1, which is Frankl's union-closed sets conjecture and
-- keeps all the open difficulty; its cases with k at least 3 are covered by the same theorem.

namespace OMA.R_arxiv_2412_03863_R4

/-- The case `k = 2` of Nagel's conjecture: a finite union-closed family whose ground set has at
least two points has two points, each lying in at least a third of its sets. A theorem of Das
and Wu (arXiv:2412.03862). -/
def H1 : Prop :=
  ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    2 ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = 2 ∧
      ∀ x ∈ S, F.card ≤ 3 * (F.filter (fun A => x ∈ A)).card

/-- Nagel's conjecture for every positive `k` other than `2`. The case `k = 1` is Frankl's
union-closed sets conjecture, which is open. -/
def H2 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset ℕ)), 0 < k → k ≠ 2 →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    k ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_03863.main := by
  intro h1 h2 k F hk hF hcard
  by_cases h : k = 2
  · subst h
    exact h1 F hF hcard
  · exact h2 k F hk h hF hcard

end OMA.R_arxiv_2412_03863_R4
