import OMAStatements.S_oeis_a159772
import Mathlib

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159772.main := by
  intro T G hT hG n hn
  have hP : (1 - 4*X)*G^3 +
      (X*(6*X - 1))*G^2 +
      (-4*X^3)*G +
      (X^4) = 0 := by
    linear_combination X*G^3*hT +
      (G^2-X*(G^2+(G-X+X*G*T)*G+(G-X)^2+(G-X)*X*G*T+(X*G*T)^2))*hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((-3*(4*X - 1))*G^2 +
      (2*X*(6*X - 1))*G +
      (-4*X^3) : ℚ⟦X⟧) ≠ 0 := by
    let H := 1 + T*G
    have hg : G = X*H := by dsimp [H]; linear_combination hG
    have h0 : constantCoeff G = 0 := by rw [hg]; simp
    rw [show ((-3*(4*X - 1))*G^2 + (2*X*(6*X - 1))*G + (-4*X^3) : ℚ⟦X⟧) =
        X^2*((3-12*X)*H^2+(12*X-2)*H-4*X) by rw [hg]; ring]
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h
    have hc := congrArg constantCoeff h
    norm_num [H, h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X^2*(16*X^3 + 8*X^2 + 11*X - 4) * derivative ℚ G =
      (2*(8*X^2 - 4*X + 1))*G^2 +
      (2*X*(8*X^3 - 6*X^2 + 6*X - 3))*G +
      (X^3*(8*X + 1)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X^2*(16*X^3 + 8*X^2 + 11*X - 4)) * dp -
      (2*(24*G*X^2 - 12*G*X + 3*G + 32*X^4 + 20*X^2 - 8*X)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (512*X^8 - 128*X^7 + 288*X^6 - 344*X^5 + 176*X^4 - 43*X^3 + 4*X^2) * derivative ℚ (derivative ℚ G) +
      (-128*X^6 - 192*X^5 + 456*X^4 - 184*X^3 + 43*X^2 - 6*X) * derivative ℚ G +
      (128*X^5 + 96*X^4 - 432*X^3 + 220*X^2 - 48*X + 6) * G =
      -32*X^5 + 24*X^4 + 12*X^3 - 3*X^2 := by
    have hq : (16*X^3 + 8*X^2 + 11*X - 4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hq)
    linear_combination
      (X^2*(4*X - 1)*(8*X^2 - 4*X + 1)*(16*X^3 + 8*X^2 + 11*X - 4)) * dr +
      (4*(256*G*X^5 - 320*G*X^4 + 192*G*X^3 - 64*G*X^2 + 12*G*X - G - 512*X^7 - 80*X^5 + 184*X^4 - 89*X^3 +
        20*X^2 - 2*X)) * r +
      (-8*(8*X^2 - 4*X + 1)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
