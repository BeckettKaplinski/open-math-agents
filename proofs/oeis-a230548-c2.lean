import OMAStatements.S_oeis_a230548_c2

open OMA.S_oeis_a230548_c2 PowerSeries

private def witness : Finset (ℕ × ℕ) :=
  {(0,0), (4,0), (1,1), (5,1), (2,2), (0,4), (3,4), (5,4)}

private theorem lower : 8 ≤ a 7 := by
  have h : witness ∈ ((anchors 7).powerset.filter packing) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    decide
  have hc : witness.card = 8 := by decide
  rw [← hc]
  exact Finset.le_sup (f := Finset.card) h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230548_c2.main) := by
  intro h
  have hl : (8 : ℚ) ≤ a 7 := by exact_mod_cast lower
  generalize a = b at h hl
  let F := PowerSeries.mk (fun n => (b n : ℚ))
  let x : PowerSeries ℚ := X
  let D := (1 + x ^ 3) * (1 - x ^ 3) ^ 2 * (1 - x ^ 2)
  have hd : constantCoeff D ≠ 0 := by simp [D, x]
  have e : F - F*x^2 - F*x^3 + F*x^5 - F*x^6 + F*x^8 + F*x^9 - F*x^11 =
      x^12 + x^10 + x^7 + x^7 + x^6 + x^6 + x^6 + x^5 + x^5 + x^4 + x^4 + x^3 := by
    calc
      _ = F * D := by unfold D; ring
      _ = _ := by
        unfold F
        rw [h, mul_assoc, PowerSeries.inv_mul_cancel D hd, mul_one]
        unfold x
        ring
  have c := fun n : ℕ => congrArg (PowerSeries.coeff n) e
  simp only [F, x, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow] at c
  have h0 := c 0
  have h1 := c 1
  have h2 := c 2
  have h3 := c 3
  have h4 := c 4
  have h5 := c 5
  have h7 := c 7
  norm_num at h0 h1 h2 h3 h4 h5 h7
  simp only [h0, h1, Nat.cast_zero] at h2 h3 h4 h5 h7
  linarith only [hl, h2, h3, h4, h5, h7]
