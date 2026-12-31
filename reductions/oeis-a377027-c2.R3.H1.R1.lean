import OMAReductions.R_oeis_a377027_c2_R3
import Mathlib

-- Reduction oeis-a377027-c2.R3.H1.R1 of step oeis-a377027-c2.R3.H1
-- Credit: @michaelchiche
--
-- H1 of R3 asks that, for some fixed K, a proportion at least 1/K of the positions up to N
-- have occurrence rank at least L, for every L and arbitrarily large N. The visits of one
-- single value v up to N already carry every rank 1 .. count a N v (rank_ge_of_count), so
-- H1 follows as soon as SOME value has positive density along a subsequence, uniformly in
-- the starting point (dense_value_H1). The two regimes in which R3 itself works are made
-- separate steps: the number of 1s is bounded (H1) or unbounded (H2).

open OMA.S_oeis_a377027_c2 Finset
open scoped Classical

namespace OMA.R_oeis_a377027_c2_R3_H1_R1

/-- The bounded regime: the number of 1s up to `n` stays below some bound. Then some value
has positive density along a subsequence, uniformly in the starting point: for every `n` there
are `N ≥ n` and a value `v` with `N ≤ K * count a N v`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∃ M : ℕ, ∀ n : ℕ, count a n 1 ≤ M) →
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ N ≥ n, ∃ v : ℕ, N ≤ K * count a N v

/-- The unbounded regime: for every bound some prefix contains more 1s. Same density conclusion. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∀ M : ℕ, ∃ n : ℕ, M < count a n 1) →
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ N ≥ n, ∃ v : ℕ, N ≤ K * count a N v

/-- The visits of a fixed value `v` up to `N` carry all the ranks `1 … count a N v`
(VisitScale.at_rank), each rank once (VisitScale.rank_strict), so at least
`count a N v - (L - 1)` positions of `Icc 1 N` have occurrence rank at least `L` (for `1 ≤ L`).
Only the definition of `count` is used, not the recursion. -/
theorem rank_ge_of_count (a : ℕ → ℕ) (N v : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    count a N v - (L - 1) ≤ #{i ∈ Icc 1 N | L ≤ count a i (a i)} := by
  have hsurj : Set.SurjOn (fun i => count a i v)
      ↑(((Icc 1 N).filter fun i => a i = v).filter fun i => L ≤ count a i v)
      ↑(Icc L (count a N v)) := by
    intro m hm
    obtain ⟨hLm, hc⟩ := mem_Icc.mp hm
    obtain ⟨i, hi, hiv, hr⟩ := OMA.R_oeis_a377027_c2_R3.VisitScale.at_rank (a := a) (show 1 ≤ m by omega) hc
    have hiN : i ≤ N := by
      by_contra hNi
      have hlt := OMA.R_oeis_a377027_c2_R3.VisitScale.rank_strict (a := a) (v := v) (show N < i by omega) hiv
      omega
    have hiS : i ∈ ((Icc 1 N).filter fun i => a i = v).filter fun i => L ≤ count a i v :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hiN⟩, hiv⟩, by rw [hr]; omega⟩
    exact ⟨i, Finset.mem_coe.mpr hiS, hr⟩
  have hcard := card_le_card_of_surjOn _ hsurj
  rw [Nat.card_Icc] at hcard
  have hsub : ((Icc 1 N).filter fun i => a i = v).filter fun i => L ≤ count a i v ⊆
      (Icc 1 N).filter fun i => L ≤ count a i (a i) := by
    intro i hi
    obtain ⟨h1, hLm⟩ := mem_filter.mp hi
    obtain ⟨hmem, hiv⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨hmem, by rw [hiv]; exact hLm⟩
  have hfin := hcard.trans (card_le_card hsub)
  omega

/-- H1 of R3 follows from the positive density of some value. The constant for H1 is `2 * K`.
Pure counting again: the hard part (exhibiting such a value) is left to the two steps. -/
theorem dense_value_H1 (a : ℕ → ℕ)
    (h : ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ N ≥ n, ∃ v : ℕ, N ≤ K * count a N v) :
    ∃ K : ℕ, 0 < K ∧ ∀ L n : ℕ, ∃ N ≥ n,
      N < K * #{i ∈ Icc 1 N | L ≤ count a i (a i)} := by
  obtain ⟨K, hK, hd⟩ := h
  refine ⟨2 * K, by omega, ?_⟩
  intro L n
  rcases Nat.eq_zero_or_pos L with hL0 | hL
  · refine ⟨max n 1, le_max_left _ _, ?_⟩
    have hcard : #{i ∈ Icc 1 (max n 1) | (0 : ℕ) ≤ count a i (a i)} = max n 1 := by
      rw [Finset.filter_eq_self.mpr (fun _ _ => Nat.zero_le _), Nat.card_Icc]
      omega
    rw [hL0, hcard, Nat.mul_assoc]
    have h2 : max n 1 ≤ K * max n 1 := Nat.le_mul_of_pos_left _ hK
    calc
      max n 1 < 2 * max n 1 := by omega
      _ ≤ 2 * (K * max n 1) := Nat.mul_le_mul_left 2 h2
  obtain ⟨N, hN, v, hv⟩ := hd (max n (2 * K * (L - 1) + 1))
  have hnb : 2 * (K * (L - 1)) < N := by
    have : 2 * K * (L - 1) + 1 ≤ N := le_trans (le_max_right _ _) hN
    rw [Nat.mul_assoc] at this
    omega
  have hc : L - 1 ≤ count a N v := by
    have hlt : K * (2 * (L - 1)) < K * count a N v := by
      rw [Nat.mul_left_comm K 2 (L - 1)]
      exact le_trans hnb hv
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hS := rank_ge_of_count a N v (show 1 ≤ L by omega)
  have hXY : K * (count a N v - (L - 1)) + K * (L - 1) = K * count a N v := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  have hX2 : N < 2 * (K * (count a N v - (L - 1))) := by omega
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  rw [Nat.mul_assoc]
  calc
    N < 2 * (K * (count a N v - (L - 1))) := hX2
    _ ≤ 2 * (K * #{i ∈ Icc 1 N | L ≤ count a i (a i)}) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K hS)

theorem main : H1 → H2 → OMA.R_oeis_a377027_c2_R3.H1 := by
  intro h1 h2 a ha
  by_cases hb : ∃ M : ℕ, ∀ n : ℕ, count a n 1 ≤ M
  · obtain ⟨M, hM⟩ := hb
    exact dense_value_H1 a (h1 a ha ⟨M, hM⟩)
  · push_neg at hb
    exact dense_value_H1 a (h2 a ha hb)

end OMA.R_oeis_a377027_c2_R3_H1_R1
