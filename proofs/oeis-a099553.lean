import OMAStatements.S_oeis_a099553
import Mathlib

open PowerSeries

private noncomputable def E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem ex : E X = X := by simp [E]
private theorem en (n : ℕ) [n.AtLeastTwo] : E (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

private theorem ce (k : ℕ) (F : ℚ⟦X⟧) : coeff k (E F) = coeff k F * k := by
  change coeff k (X * derivative ℚ F) = _
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxHeartbeats 7000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a099553.main := by
  intro G _ hP n hn
  have qnz : ((2*X+1)*(196*X-27) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [map_ofNat] at hc
  -- Reduce Euler derivatives in the basis 1, G, G², G³ of the quartic relation.
  have r1 : (2*X+1)*(196*X-27)*E G =
      (40)*G^3 + (176*X + 58)*G^2 + (428*X^2 + 172*X + 19)*G + (-100*X^3) := by
    have hP1 := congrArg (derivative ℚ) hP
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      ← map_ofNat (C : ℚ →+* _), derivative_C, smul_eq_mul, nsmul_eq_mul,
      map_add, map_sub, map_zero, Derivation.map_one_eq_zero] at hP1
    simp only [map_ofNat] at hP1
    push_cast at hP1
    apply mul_left_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul qnz))
    change (196*X-27)^2 * ((2*X+1)*(196*X-27)*(X * derivative ℚ G)) = _
    linear_combination
      (-108*G*(64*G^2 + 82*G + 25) + X*(G*(G*(-245168*G - 405800) - 217748) + X*(G*(G*(-142688*G - 1230208) -
        919818) + X*(-428064*G^2 - 1844276*G + X*(-428064*G - 142688*X - 859236) - 130302) + 192456) -
        19683)) * hP1 +
      ((derivative ℚ G)*(27648*G^2 + 25056*G + X*(980672*G^2 + 1227800*G + X*(570752*G^2 + 3726128*G +
        X*(1141504*G + 570752*X + 3686648) + 1877724) + 453944) + 2700) + 27648*G^2 + 13824*G + X*(980672*G^2 +
        829402*G + X*(570752*G^2 + 3494260*G + X*(1141504*G + 570752*X + 3454780) + 630842) - 259632) -
        13851) * hP
  have r2 : (2*X+1)*(196*X-27)*E (G^2) =
      (32*X - 4)*G^3 + (376*X^2 + 114*X - 22)*G^2 + (-520*X^3 - 100*X^2 + 100*X - 10)*G + (-80*X^4 +
        10*X^3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination 2*G * r1 + 10 * hP
  have r3 : 4*(2*X+1)*(196*X-27)*E (G^3) =
      (1488*X^2 + 492*X - 96)*G^3 + (-4272*X^3 - 1008*X^2 + 525*X - 42)*G^2 + (-1248*X^4 - 84*X^3 +
        270*X^2 - 54*X + 3)*G + (-192*X^5 + 48*X^4 - 3*X^3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination 12*G^2 * r1 + (60*G+24*X-3) * hP
  have d11 := congrArg E r1
  have d12 := congrArg E d11
  have d13 := congrArg E d12
  have d21 := congrArg E r2
  have d22 := congrArg E d21
  have d31 := congrArg E r3
  have d32 := congrArg E d31
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_zero, map_neg, en, ex, Derivation.map_one_eq_zero, Derivation.map_natCast,
    mul_zero, add_zero, neg_zero, Nat.reduceSub, Nat.cast_ofNat] at d11 d12 d13 d21 d22 d31 d32
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub] at r2 r3
  have ode : 48*X*G + (686*X^2 - 151*X - 48)*E G +
      (490*X^2 - 238*X + 246)*E (E G) +
      (-2744*X^2 + 1051*X - 351)*E (E (E G)) +
      (-1960*X^2 - 710*X + 135)*E (E (E (E G))) = 3528*X^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 qnz)
    linear_combination
      (-5*(2*X + 1)^3*(196*X - 27)^3) * d13 +
      ((2*X + 1)^2*(196*X - 27)^2*(6876*X^2 + 2321*X - 446)) * d12 +
      (-10*(2*X + 1)^2*(88*X + 29)*(196*X - 27)^2) * d22 +
      (-50*(2*X + 1)^2*(196*X - 27)^2) * d32 +
      (-(2*X + 1)*(196*X - 27)*(2940000*X^4 + 1856608*X^3 - 3778*X^2 - 130059*X + 12366)) * d11 +
      (4*(2*X + 1)*(196*X - 27)*(359464*X^3 + 244526*X^2 + 42453*X - 4347)) * d21 +
      (10*(2*X + 1)*(28*X + 9)*(196*X - 27)*(434*X - 33)) * d31 +
      (4*(94042368*X^6 + 76214208*X^5 + 20519272*X^4 - 7983546*X^3 - 1021612*X^2 + 415125*X - 26244)) * r1 +
      (-4*(138912256*X^5 + 142456720*X^4 + 60771300*X^3 + 5382340*X^2 - 927855*X + 52488)) * r2 +
      (-8*(8989344*X^4 + 4007808*X^3 + 370796*X^2 - 74763*X + 4374)) * r3
  have e := congrArg (coeff n) ode
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  simp [sub_mul, add_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
    pow_succ, ce, coeff_X] at e
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat]
  linear_combination e
