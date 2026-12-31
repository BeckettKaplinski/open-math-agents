import OMAReductions.R_oeis_a290015_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a290015.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a290015.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ p b c l : ℕ, 1200 < p → p ≤ 2400 → p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →     p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p b c l hlo hhi hp _ hc _ hl _ he
  have term (i : ℕ) (hi : i < l) : c ^ i ≤ p := by
    rw [he]
    exact Finset.single_le_sum (f := fun j => c ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  have cb : c < 7 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 4).trans (term 4 hl)
    omega
  have lb : l < 13 := by
    by_contra! h
    have := (Nat.pow_le_pow_left hc 12).trans (term 12 h)
    omega
  have formula : p = (c ^ l - 1) / (c - 1) := by
    rw [he, ← geom_sum_mul_of_one_le (show 1 ≤ c by omega), Nat.mul_div_cancel _ (by omega : 0 < c - 1)]
  have cert : ∀ x : Fin 7, ∀ y : Fin 13, 2 ≤ x.val → 5 ≤ y.val →
      let n := (x.val ^ y.val - 1) / (x.val - 1)
      1200 < n → n ≤ 2400 → n = 1365 ∨ n = 1555 ∨ n = 2047 := by decide
  have cases' : p = 1365 ∨ p = 1555 ∨ p = 2047 := by
    rw [formula] at hlo hhi ⊢
    exact cert ⟨c, cb⟩ ⟨l, lb⟩ hc hl hlo hhi
  rcases cases' with rfl | rfl | rfl <;> norm_num at hp
