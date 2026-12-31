import OMAStatements.S_oeis_a270363

-- Credit: @ivillar (first proof, #24066), @czm111111 (shorter proof).
-- Source: https://oeis.org/A270363, recurrence by R. J. Mathar.
-- Use the square-root argument of #24066. Apply a third-order
-- differential operator to U, after clearing the cubic factor.
open PowerSeries OMA.S_oeis_a270363

noncomputable abbrev D := d⁄dX ℚ

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270363.main := by
  have s : S^2 = R := by
    rw [sq S,S, ←coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),←map_mul,
      ←binomialSeries_add,show (1/2+1/2:ℚ)=(1:ℕ) by norm_num,
      binomialSeries_nat,pow_one,map_add,map_one,substAlgHom_X]
    ring
  rintro (_|_|_|_|k) _ <;> try omega
  unfold a
  set P := (2-10*X+8*X^2+2*X^3-8*X^4 : ℚ⟦X⟧)
  set A := (1-4*X-3*X^2+12*X^3+(-1+6*X-X^2)*S)*P⁻¹
  let W := S*R⁻¹
  let U := 1-3*X^2+(-1+6*X-X^2)*W
  have i := PowerSeries.inv_mul_cancel R (by simp [R])
  have e : U = 2*((1-X+X^3)*A) := by
    apply mul_left_cancel₀ (show R ≠ 0 by intro t; simp [t] at i)
    have h := PowerSeries.inv_mul_cancel P (by simp [P,map_ofNat])
    unfold U A W P R
    unfold P at h
    unfold R at i
    linear_combination (-1+6*X-X^2)*S*i - (1-4*X-3*X^2+12*X^3+(-1+6*X-X^2)*S)*h
  have h : 2*R*D W = 4*W := by
    have a : S*W = 1 := by unfold W; rw [← mul_assoc, ← sq, s, mul_comm, i]
    have b := congrArg D a
    have c := congrArg D s
    rw [← s]
    simp [R,←map_ofNat C] at b c; simp only [map_ofNat] at b c
    linear_combination 2*S*b-W*c
  have q : 2*(7*X^2*R*D (D (D U)) + (4*X-86*X^2)*D (D U) +
      (68*X-12)*D U-48*U) = -96+96*X+504*X^2 := by
    have j := congrArg D h
    have l := congrArg D j
    simp [U,R,←map_ofNat C] at h j l ⊢;simp only [map_ofNat] at h j l ⊢
    linear_combination 7*X^2*(-1+6*X-X^2)*l +
      (-4*X+150*X^2-46*X^3)*j + (12-68*X-42*X^2)*h
  have c := congrArg (coeff (k+3)) q
  simp [R,e, coeff_X, -Derivation.leibniz, ←map_ofNat C,
    add_mul, sub_mul, pow_succ, mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢
  linear_combination c/2
