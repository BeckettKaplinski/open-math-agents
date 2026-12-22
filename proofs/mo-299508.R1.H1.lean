import OMAReductions.R_mo_299508_R1

open OMA.S_mo_299508

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hsq : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

theorem OMA.solution : OMA.R_mo_299508_R1.H1 := by
  refine ⟨fun x h => ?_, ?_, fun h2 ε hε => ?_⟩
  · unfold moebiusSum
    calc |∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (ArithmeticFunction.moebius n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, |(ArithmeticFunction.moebius n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum (fun n _ => abs_moebius_le_one n)
      _ = ((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) := by simp
  · unfold moebiusSum
    have hc : ⌈(1 : ℝ)⌉₊ = 1 := Nat.ceil_one
    have hf : ⌊(1 : ℝ) + 1⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    rw [hc, hf]
    have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hset, Finset.sum_pair (by omega)]
    have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    have hm2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)
    rw [hm1, hm2]; norm_num
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨X, hX2, hbound⟩ := h2 ε hε δ hδ
    refine ⟨X, fun x hx => ?_⟩
    have hxpos : 0 < x := by linarith
    have hrpos : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hrpos, div_lt_iff₀ hrpos]
    exact hbound x hx
