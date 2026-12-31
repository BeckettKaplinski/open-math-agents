import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @BeckettKaplinski
-- H2 := ∀ p q e t : ℕ, 900 < p → p ≤ 1200 → 1000 < p → p.Prime → q.Prime → 3 < q → p-1=2*e*q →     e=2^t → 15 ≤ t → p ∣ Nat.gcd (2^e - 1) (3^e + 1) →     (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →     ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧         ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p q e t _ hp _ _ _ hq hfactor he ht
  have lower : 32768 ≤ e := by
    rw [he]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hprod := Nat.le_mul_of_pos_right (2 * e) (by omega : 0 < q)
  omega
