import OMAStatements.S_oeis_a045742

/-!
Absorb k/(n-1) into the binomial coefficient. The resulting convolution
is a single coefficient of a power of H = (1+X)^3/(1-X), times 1/(1-X).
The recurrence follows from a degree-seven polynomial R by extracting
coefficient m+3 of X G' - (m+3) G, where G = R (1+X) H^(m+2)/(1-X)^3.
-/

open PowerSeries OMA.S_oeis_a045742

namespace Faces

private noncomputable def U : ℚ⟦X⟧ := 1+X
private noncomputable def S : ℚ⟦X⟧ := 1-X
private noncomputable def V : ℚ⟦X⟧ := S⁻¹
private noncomputable def H := U^3*V

private lemma unit : S*V = 1 := PowerSeries.mul_inv_cancel _ (by simp [S])
private lemma scale : S*H = U^3 := by rw [H, mul_left_comm, unit, mul_one]
private lemma snz : S ≠ 0 := fun h => by simpa [h] using unit

private lemma diagonal (n : ℕ) : a (n+3) = coeff n (V * H^(n+2)) := by
  have inv : V^(n+2+1) = mk (fun k => ((n+2+k).choose (n+2) : ℚ)) := by
    apply mul_right_cancel₀ (pow_ne_zero (n+2+1) snz)
    rw [← mul_pow, mul_comm V S, unit, one_pow]
    exact (mk_add_choose_mul_one_sub_pow_eq_one ℚ (n+2)).symm
  have binom (k r : ℕ) : coeff k (U^r) = r.choose k := by
    unfold U
    induction r generalizing k with
    | zero => cases k <;> simp
    | succ r ih => cases k <;> simp [pow_succ, mul_add, ih, Nat.choose_succ_succ, add_comm]
  rw [H, mul_pow, ← pow_mul, mul_left_comm, ← pow_succ', inv, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, a, Finset.sum_Ico_eq_sum_range, Finset.sum_div]
  simp only [Nat.reduceSubDiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mk, binom, Nat.choose_symm_add,
    show n+3+(1+j)-2 = n+2+j by omega, show 3*(n+3)-3 = 3*(n+2) by omega,
    show n+1-(1+j) = n-j by omega, add_comm 1 j]
  have h := Nat.choose_succ_right_eq (n+2+j) j
  rw [Nat.add_sub_cancel] at h
  qify at h
  push_cast
  rw [show (n:ℚ)+3-1 = n+2 by ring, div_eq_iff (by positivity)]
  linear_combination ((3*(n+2)).choose (n-j) : ℚ)*h

private noncomputable def R (m : ℚ) : ℚ⟦X⟧ :=
  C (-34350 - 28285*m - 6898*m^2 - 523*m^3) * X^0 +
  C (-489825 - 294915*m - 50615*m^2 - 2245*m^3) * X^1 +
  C (1982910 + 1853873*m + 552976*m^2 + 51969*m^3) * X^2 +
  C (-5067885 - 5386531*m - 1916931*m^2 - 228173*m^3) * X^3 +
  C (9040710 + 9328769*m + 3169566*m^2 + 354739*m^3) * X^4 +
  C (160485 - 104461*m - 142661*m^2 - 30003*m^3) * X^5 +
  C (-298710 - 303381*m - 101996*m^2 - 11353*m^3) * X^6 +
  C (-17175 - 17005*m - 5329*m^2 - 523*m^3) * X^7

private def p0 (m : ℚ) := 34350 + 28285*m + 6898*m^2 + 523*m^3
private def p1 (m : ℚ) := -120000 - 116670*m - 41304*m^2 - 4554*m^3
private def p2 (m : ℚ) := -3268320 - 2667336*m - 688500*m^2 - 56484*m^3
private def p3 (m : ℚ) := 9394560 + 10609488*m + 3969000*m^2 + 491832*m^3

private lemma cert (m : ℚ) :
    X*S*U*d⁄dX ℚ (R m) +
    (X*(C (3*m+7)*S+C (m+5)*U) - C (m+3)*S*U)*R m =
      C (m+3)*(C (p0 m)*U^9 + C (p1 m)*X*U^6*S +
        C (p2 m)*X^2*U^3*S^2 + C (p3 m)*X^3*S^3) := by
  simp [U, S, R, p0, p1, p2, p3, Derivation.leibniz, ← map_ofNat C]
  simp only [map_ofNat]
  ring

private lemma shift (m : ℕ) :
    p0 m*a (m+6) + p1 m*a (m+5) + p2 m*a (m+4) + p3 m*a (m+3) = 0 := by
  let B := H^(m+2)
  let W := U*R m*B
  let G := V^3*W
  have hs : U*S*d⁄dX ℚ H = (3*S+U)*H := by
    have d := congrArg (derivative ℚ) scale
    simp [U, S, Derivation.leibniz] at d
    linear_combination (norm := (unfold U S; ring)) (1+X)*d - 3*scale
  have slope : U*S*d⁄dX ℚ B = C ((m:ℚ)+2)*(3*S+U)*B := by
    simp only [B, Derivation.leibniz_pow, nsmul_eq_mul, Nat.reduceSubDiff, Nat.cast_add,
      Nat.cast_ofNat, map_add, map_natCast, map_ofNat, smul_eq_mul]
    linear_combination ((m:ℚ⟦X⟧)+2)*H^(m+1)*hs
  have eq : S^3*G = W := by rw [show S^3*G = (S*V)^3*W by unfold G; ring, unit]; simp
  have dg : S^4*d⁄dX ℚ G = S*d⁄dX ℚ W + 3*W := by
    have d := congrArg (derivative ℚ) eq
    simp [S, Derivation.leibniz] at d
    linear_combination (norm := (unfold S; ring)) (1-X)*d+3*eq
  have reduce (k : ℕ) (hk : k ≤ 3) :
      S^4 * (V * H^(m+2+k)) = U^(3*k)*S^(3-k)*B := by
    rw [pow_add H, pow_mul, ← scale, mul_pow]
    rw [show S^4 = S*S^k*S^(3-k) by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; ring]
    unfold B
    linear_combination S^k*S^(3-k)*H^(m+2)*H^k*unit
  have id : X*d⁄dX ℚ G-C ((m:ℚ)+3)*G =
      C ((m:ℚ)+3)*(C (p0 m)*(V*H^(m+5)) + C (p1 m)*(X*(V*H^(m+4))) +
        C (p2 m)*(X^2*(V*H^(m+3))) + C (p3 m)*(X^3*(V*H^(m+2)))) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 snz)
    have h : S^4*(X*d⁄dX ℚ G-C ((m:ℚ)+3)*G) =
        B*(X*S*U*d⁄dX ℚ (R m)+(X*(C (3*(m:ℚ)+7)*S+C ((m:ℚ)+5)*U)-
          C ((m:ℚ)+3)*S*U)*R m) := by
      linear_combination (norm := (unfold W U S
                                   simp [Derivation.leibniz, map_ofNat]
                                   ring))
        X*dg - C ((m:ℚ)+3)*S*eq + X*R m*slope
    rw [h, cert]
    linear_combination -C ((m:ℚ)+3)*(C (p0 m)*reduce 3 (by decide)+
      C (p1 m)*X*reduce 2 (by decide) + C (p2 m)*X^2*reduce 1 (by decide)+
      C (p3 m)*X^3*reduce 0 (by decide))
  have h := congrArg (coeff (m+3)) id
  rw [map_sub, coeff_C_mul, coeff_C_mul] at h
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul, coeff_succ_X_mul, coeff_derivative] at h
  rw [coeff_X_pow_mul _ 2 (m+1)] at h
  rw [diagonal (m+3), diagonal (m+2), diagonal (m+1), diagonal m]
  push_cast at h
  apply mul_left_cancel₀ (show (m:ℚ)+3 ≠ 0 by positivity)
  linear_combination -h

end Faces

open Faces in
theorem OMA.solution : type_of% @OMA.S_oeis_a045742.main := by
  intro n hn
  by_cases hn' : 6 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    have h := shift m
    unfold p0 p1 p2 p3 at h
    simp only [Nat.reduceSubDiff]
    push_cast
    linear_combination h
  · obtain rfl : n = 5 := by omega
    norm_num [a, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
