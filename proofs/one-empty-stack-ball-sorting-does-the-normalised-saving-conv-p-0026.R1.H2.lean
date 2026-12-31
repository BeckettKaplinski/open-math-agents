import OMAReductions.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1

-- Credit: @iKzN
/-! If errors on terminal half-blocks are at most a times their length,
then the error of any prefix of length n is at most B + a*n. The halves
partition each prefix exactly, with no regularity or boundedness required. -/
open Filter Topology Finset

theorem OMA.solution : OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1.H2 := by
  intro f c limit
  have residual (a : ℝ) (ha : 0 < a) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(∑ i ∈ range n, f i) - (n : ℝ) * c| ≤ B + a * n := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 limit a ha
    let u := fun n : ℕ => (∑ i ∈ range n, f i) - (n : ℝ) * c
    let B := ∑ i ∈ range N, |u i|
    have pos : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨B, pos, ?_⟩
    intro n
    change |u n| ≤ _
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < N
      · exact le_add_of_le_of_nonneg
          (single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (mem_range.mpr small))
          (by positivity)
      by_cases zero : n = 0
      · simp [zero, u, pos]
      have lt : n/2 < n := Nat.div_lt_self (by omega) (by decide)
      have hp : (0 : ℝ) < ((n - n/2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
      have estimate := hN n (le_of_not_gt small)
      rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp] at estimate
      have split : u n = u (n / 2) +
          ((∑ i ∈ Ico (n / 2) n, f i) - ((n - n / 2 : ℕ) : ℝ) * c) := by
        unfold u
        rw [← sum_range_add_sum_Ico f lt.le, Nat.cast_sub lt.le]
        ring
      rw [split]
      apply (abs_add_le _ _).trans
      rw [Nat.cast_sub lt.le] at estimate ⊢
      linarith only [ih _ lt, estimate.le]
  apply Metric.tendsto_atTop.2
  intro ε he
  obtain ⟨B,_,bound⟩ := residual (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := exists_nat_gt (B / (ε/2))
  refine ⟨N+1, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lower : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have small := (div_lt_iff₀ (half_pos he)).mp (hN.trans_le lower)
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith only [small, bound n]
