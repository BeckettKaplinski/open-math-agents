import OMAReductions.R_mo_516513_R3_H2_R1_H2_R1_H2_R1

/- MO 516513. Adapt the odd-input test of bigdegenenergy (PR 407824)
   to retain the exception 945. Use a recursive sum for the kernel check. -/
private def divisorSumBelow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => divisorSumBelow n k + if n % k = 0 then k else 0

private theorem sum_spec (n k : ℕ) :
    divisorSumBelow n k = ∑ d ∈ Finset.range k, if d ∣ n then d else 0 := by
  induction k with
  | zero => simp [divisorSumBelow]
  | succ k ih => simp only [divisorSumBelow, ih, Finset.sum_range_succ, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem scan : ∀ k : Fin 300,
    let n := 2 * k.val + 601
    n = 945 ∨ divisorSumBelow n n ≤ n := by
  decide +kernel

private theorem only945 {n : ℕ} (lo : 600 < n) (hi : n ≤ 1200) (ho : Odd n)
    (ha : OMA.S_mo_516513.IsAbundant n) : n = 945 := by
  obtain ⟨m, hm⟩ := ho
  have h : n = 945 ∨ divisorSumBelow n n ≤ n := by
    have h := scan ⟨m - 300, by omega⟩
    dsimp only at h
    rwa [show 2 * (m - 300) + 601 = n by omega] at h
  refine h.resolve_right ?_
  unfold OMA.S_mo_516513.IsAbundant at ha
  rw [← Nat.filter_dvd_eq_properDivisors (by omega : n ≠ 0), Finset.sum_filter, ← sum_spec] at ha
  exact not_le.mpr ha

theorem OMA.solution : OMA.R_mo_516513_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ho ha _ _ _
  obtain rfl := only945 lo hi ho ha
  refine ⟨{1, 7, 15, 135, 315}, ?_, by decide +kernel⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
  decide
