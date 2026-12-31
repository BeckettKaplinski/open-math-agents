import OMAStatements.S_oeis_a230550_c2

open OMA.S_oeis_a230550_c2 PowerSeries

private def layout : Finset (ℕ × ℕ) :=
  {(0,0), (2,0), (4,0), (5,1), (0,3), (2,3), (3,4), (5,4)}

private theorem bound : a 7 ≤ 20 := by
  apply Nat.sInf_le
  refine ⟨layout, ?_, ?_⟩
  · unfold Packing
    decide +kernel
  · decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230550_c2.main) := by
  intro h
  let D : ℚ⟦X⟧ := (1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2)
  let N : ℚ⟦X⟧ := X ^ 2 * (-2 * X ^ 10 + X ^ 9 + 2 * X ^ 8 + 8 * X ^ 7 +
    11 * X ^ 6 + 8 * X ^ 5 + 6 * X ^ 4 + 7 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1)
  let P : ℚ⟦X⟧ := X^2 + 2*X^3 + 5*X^4 + 10*X^5 + 13*X^6 + 22*X^7
  let R : ℚ⟦X⟧ := 33 + 40*X + 18*X^2 - 5*X^3 - 18*X^4 + 8*X^5 -
    21*X^6 - 30*X^7 - 12*X^8 + 13*X^9 + 22*X^10
  have hd : constantCoeff D ≠ 0 := by simp [D]
  have hn : N = P * D + R * X^8 := by unfold N P D R; ring
  have he : N * D⁻¹ = P + (R * D⁻¹) * X^8 := by
    rw [hn, add_mul, mul_assoc P, PowerSeries.mul_inv_cancel D hd, mul_one]
    ring
  change PowerSeries.mk (fun n => (a n : ℚ)) = N * D⁻¹ at h
  rw [he] at h
  have hc := congrArg (coeff 7) h
  unfold P at hc
  have c (n : ℕ) : (n : ℚ⟦X⟧) = C (n : ℚ) := (map_natCast C n).symm
  have cs := And.intro (c 2) (And.intro (c 5) (And.intro (c 10) (And.intro (c 13) (c 22))))
  simp only [Nat.cast_ofNat] at cs
  rw [cs.1, cs.2.1, cs.2.2.1, cs.2.2.2.1, cs.2.2.2.2] at hc
  simp only [coeff_mk, map_add, coeff_mul_X_pow', coeff_X_pow, coeff_C] at hc
  norm_num at hc
  have hb : (a 7 : ℚ) ≤ 20 := by exact_mod_cast bound
  linarith
