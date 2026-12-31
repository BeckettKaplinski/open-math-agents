import OMAStatements.S_oeis_a380038_c2

open OMA.S_oeis_a380038_c2

private theorem initial : pentagonalCoefficient 0 = 1 := by
  unfold pentagonalCoefficient
  split
  next h =>
    have hh := Classical.choose_spec h
    have hz : Classical.choose h = 0 := by
      generalize Classical.choose h = x at *
      have hu : x * (3 * x + 1) ≤ 1 := by omega
      by_contra hn
      rcases lt_or_gt_of_ne hn with hx | hx
      · nlinarith [show x ≤ -1 by omega]
      · nlinarith [show x ≥ 1 by omega]
    simp [hz]
  next h => exact (h ⟨0, by decide⟩).elim

private theorem later (r : ℕ) :
    ∃ m ≥ r, pentagonalCoefficient m ≠ 0 := by
  let m := r * (3 * r + 1) / 2
  have hm : r ≤ m := by
    unfold m
    have : 2 * r ≤ r * (3 * r + 1) := by
      cases r <;> nlinarith
    omega
  refine ⟨m, hm, ?_⟩
  have h : ∃ x : ℤ, x * (3 * x + 1) / 2 = m := by
    refine ⟨r, ?_⟩
    unfold m
    simp [Int.natCast_ediv]
  unfold pentagonalCoefficient
  rw [dif_pos h]
  exact pow_ne_zero _ (by decide)

private theorem agree {c d : ℕ → ℤ} (n k : ℕ)
    (h : ∀ i < n, c i = d i) : entry c n k = entry d n k := by
  conv_lhs => rw [entry]
  conv_rhs => rw [entry]
  split
  · split
    · rfl
    · exact h _ (by omega)
  split
  · rfl
  exact congrArg₂ (· - ·) (agree _ _ (fun i hi => h i (by omega)))
    (agree _ _ (fun i hi => h i (by omega)))
termination_by n + k
decreasing_by all_goals omega

/-- Zeroing the current coefficient leaves columns k ≥ 2 unchanged and
restores the previous value in column 1. -/
private theorem bound {m : ℕ} (hm : 0 < m)
    (opt : ∀ c : ℕ → ℤ, c 0 = 1 →
      rowNorm pentagonalCoefficient (m+1) ≤ rowNorm c (m+1)) :
    (pentagonalCoefficient m).natAbs + (entry pentagonalCoefficient (m+1) 1).natAbs ≤
      (entry pentagonalCoefficient m 1).natAbs := by
  let d := Function.update pentagonalCoefficient m 0
  have hd : ∀ i < m, pentagonalCoefficient i = d i := by
    intro i hi
    simp [d, ne_of_lt hi]
  have le := opt d ((hd 0 hm).symm.trans initial)
  have tail (i : ℕ) :
      entry pentagonalCoefficient (m+1) (i+1+1) = entry d (m+1) (i+1+1) := by
    conv_lhs => rw [entry]
    conv_rhs => rw [entry]
    simp only [if_neg (by omega : i+1+1 ≠ 0)]
    split
    · rfl
    exact congrArg₂ (· - ·) (agree _ _ (fun j hj => hd j (by omega)))
      (agree _ _ (fun j hj => hd j (by omega)))
  have first : entry d (m+1) 1 = entry pentagonalCoefficient m 1 := by
    rw [agree m 1 hd, entry, if_neg (by decide : 1 ≠ 0), if_neg (by omega : ¬ m+1 < 1)]
    change entry d m 1 - entry d (m+1) 0 = _
    have hz : entry d (m+1) 0 = 0 := by rw [entry]; simp [d]
    rw [hz, sub_zero]
  unfold rowNorm at le
  simp only [Finset.sum_range_succ', tail, first] at le
  have zero (c : ℕ → ℤ) : entry c (m+1) 0 = c m := by rw [entry]; simp
  rw [zero, zero, show d m = 0 by simp [d]] at le
  simp only [Nat.zero_add] at le
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038_c2.main) := by
  rintro ⟨N, h⟩
  let f := fun n => (entry pentagonalCoefficient n 1).natAbs
  -- A tail minimum cannot be followed by a strict decrease.
  obtain ⟨r, hr, hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)).has_min
    (f '' Set.Ici (N+1)) ⟨_, N+1, Set.mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨t, ht, rfl⟩ := hr
  change N+1 ≤ t at ht
  have mono : AntitoneOn f (Set.Ici (N+1)) := by
    intro i hi j hjMem hij
    clear hjMem
    change N+1 ≤ i at hi
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have b := bound (m := j) (by omega) (h _ (by omega))
      exact le_trans (Nat.le_of_add_left_le b) ih
  obtain ⟨m, hm, hn⟩ := later t
  have a := mono (show t ∈ Set.Ici (N+1) from ht) (show m ∈ Set.Ici (N+1) from by
    change N+1 ≤ m; omega) hm
  have b := bound (m := m) (by omega) (h _ (by omega))
  apply hmin (f (m+1)) ⟨m+1, show N+1 ≤ m+1 by omega, rfl⟩
  unfold f at *
  omega
