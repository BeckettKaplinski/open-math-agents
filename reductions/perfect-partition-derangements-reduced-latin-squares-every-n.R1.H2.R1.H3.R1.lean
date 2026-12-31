import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1
-- Reduction perfect-partition-derangements-reduced-latin-squares-every-n.R1.H2.R1.H3.R1
-- (the finite packet step H3 of R1.H2.R1, for 8 <= n < 2^64, split at n = 8).
-- Credit: @Briggs599
-- Each H becomes its own step once this file is accepted. Proving both closes the parent step.
--
-- H1: n = 8. The derangements of Fin 8 split into perfect sets (a perfect partition of L_{8,1}).
--     Posed open in arXiv:2611.07118 (Question 1.2 of Brualdi, Chiang and Li; the source writes
--     that every n >= 8 is open).
-- H2: the packet statement H3 of R1.H2.R1, word for word, for 9 <= n < 2^64.
--
-- What is proved here, with no gaps: H1 gives H3 at n = 8. The packets are the parts of the
-- partition, each part is tiled by itself (a part has n - 1 = 7 <= 8^3 rows), every weight is 1
-- and s = 0, so every derangement lies in exactly one packet and its weight sum is 1 = 2 * 0 + 1.

namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H3_R1

open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

/-- The case n = 8: a partition of the derangements of Fin 8 into perfect sets. -/
def H1 : Prop :=
  ∃ Q : Finpartition (D 8), ∀ P ∈ Q.parts, IsPerfectSet 8 P

/-- The packet statement for 9 ≤ n < 2^64. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n < 2 ^ 64 →
    ∃ (family : Finset (Finset (Equiv.Perm (Fin n)))) (w : Finset (Equiv.Perm (Fin n)) → ℕ)
      (s : ℕ), (∀ U ∈ family, U ⊆ D n ∧ U.card ≤ n ^ 3 ∧
        ∃ Q : Finpartition U, ∀ P ∈ Q.parts, IsPerfectSet n P) ∧
      ∀ f ∈ D n, (family.filter (fun U => f ∈ U)).card ≤ 2 ∧
        (∑ U ∈ family.filter (fun U => f ∈ U), w U) = 2 * s + 1

/-- A perfect partition of `D n` is a packet family: its parts, each of weight 1, with s = 0. -/
theorem packets_of_partition {n : ℕ} (hn : n - 1 ≤ n ^ 3) (Q : Finpartition (D n))
    (hQ : ∀ P ∈ Q.parts, IsPerfectSet n P) :
    (∀ U ∈ Q.parts, U ⊆ D n ∧ U.card ≤ n ^ 3 ∧
        ∃ q : Finpartition U, ∀ P ∈ q.parts, IsPerfectSet n P) ∧
      ∀ f ∈ D n, (Q.parts.filter (fun U => f ∈ U)).card ≤ 2 ∧
        (∑ U ∈ Q.parts.filter (fun U => f ∈ U), (fun _ => 1) U) = 2 * 0 + 1 := by
  refine ⟨?_, ?_⟩
  · intro U hU
    refine ⟨Q.le hU, ?_, ⟨Finpartition.indiscrete (Q.ne_bot hU), ?_⟩⟩
    · rw [(hQ U hU).2.1]
      exact hn
    · intro P hP
      have e : P = U := by
        first
          | exact Finset.mem_singleton.mp hP
          | simpa using hP
      rw [e]
      exact hQ U hU
  · intro f hf
    obtain ⟨P, ⟨hP, hfP⟩, huniq⟩ := Q.existsUnique_mem hf
    have e : Q.parts.filter (fun U => f ∈ U) = {P} := by
      ext U
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h
        exact huniq U h
      · intro h
        rw [h]
        exact ⟨hP, hfP⟩
    rw [e, Finset.card_singleton, Finset.sum_singleton]
    exact ⟨by norm_num, by norm_num⟩

theorem main : H1 → H2 →
    OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1.H3 := by
  intro h1 h2 n hn hlt
  rcases le_or_gt 9 n with h9 | h9
  · exact h2 n h9 hlt
  · obtain rfl : n = 8 := by omega
    obtain ⟨Q, hQ⟩ : ∃ Q : Finpartition (D 8), ∀ P ∈ Q.parts, IsPerfectSet 8 P := h1
    exact ⟨Q.parts, fun _ => 1, 0, packets_of_partition (by norm_num) Q hQ⟩

end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H3_R1
