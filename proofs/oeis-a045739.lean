import OMAStatements.S_oeis_a045739

/-!
Write Q = (1+X)^2 + X. Expanding Q^(n+3) in the two summands
shows that a(n+3) is the coefficient of degree n+1 in Q³ P^n,
where P = (1+X) Q. Integration by parts at degree m+6 then
gives Mathar's recurrence with a polynomial certificate R.
-/

open Polynomial OMA.S_oeis_a045739

namespace Forests

private noncomputable def Q : ℚ[X] := (1+X)^2 + X
private noncomputable def P := (1+X)*Q
private noncomputable def F := Q^3

private lemma diagonal (n : ℕ) : a (n+3) = (F*P^n).coeff (n+1) := by
  have prod : F*P^n = (1+X)^n * (((1+X)^2+X)^(n+3) : ℚ[X]) := by
    unfold F P Q
    rw [mul_pow, pow_add]
    ring
  have term (j : ℕ) : ((1+X)^n * (((1+X)^2)^j * X^(n+3-j) *
      (((n+3).choose j : ℕ) : ℚ[X]))).coeff (n+1) =
      if n+3-j ≤ n+1 then ((n+3).choose j : ℚ) *
        (n+2*j).choose (n+1-(n+3-j)) else 0 := by
    rw [show (1+X)^n * (((1+X)^2)^j * X^(n+3-j) * (((n+3).choose j : ℕ) : ℚ[X])) =
      C (((n+3).choose j : ℕ) : ℚ) * (X^(n+3-j)*(1+X)^(n+2*j)) by
        rw [map_natCast, pow_add, pow_mul]; ring,
      coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
    split <;> simp
  rw [prod, add_pow _ _ (n+3), Finset.mul_sum, finsetSum_coeff]
  simp only [term]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', if_neg (by omega), if_neg (by omega),
    add_zero, add_zero, a, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.reduceSubDiff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [if_pos (by omega), show n+1-(n+1-j)=j by omega,
    show n+3+2*(1+j)-1=n+2*(j+1+1) by omega, add_comm 1 j]
  have h := Nat.choose_succ_right_eq (n+2*(j+1+1)) j
  rw [show n+2*(j+1+1)-j = n+3+(j+1) by omega] at h
  qify at h
  push_cast
  rw [div_eq_iff (by positivity)]
  linear_combination ((n+3).choose (j+1+1) : ℚ)*h

private noncomputable def R (m : ℚ) : ℚ[X] :=
  C (414670200 + 373908200*m + 114826072*m^2 + 14687128*m^3 + 672176*m^4) * X^0 +
  C (17069837160 + 13522594432*m + 3817652134*m^2 + 460325692*m^3 + 20165280*m^4) * X^1 +
  C (256925361360 + 197746901732*m + 55260760446*m^2 + 6698413134*m^3 + 299142220*m^4) * X^2 +
  C (1943542003800 + 1479174679900*m + 412213134426*m^2 + 50177614262*m^3 + 2263695336*m^4) * X^3 +
  C (8272230049890 + 6180371469503*m + 1693049615288*m^2 + 202605327867*m^3 + 8978103992*m^4) * X^4 +
  C (19950831633420 + 14214956964344*m + 3673971423629*m^2 + 408582647328*m^3 + 16482660023*m^4) * X^5 +
  C (22467033507900 + 13191421169840*m + 2434659623625*m^2 + 122420855296*m^3 - 3445685469*m^4) * X^6 +
  C (-9866581009770 - 16653788404149*m - 7646212357237*m^2 - 1358542843832*m^3 - 83456931774*m^4) * X^7 +
  C (-72747112249650 - 68824185691365*m - 23664540419429*m^2 - 3520385380397*m^3 - 191821152563*m^4) * X^8 +
  C (-117643691199000 - 102814738834700*m - 33048322147248*m^2 - 4642132525420*m^3 - 240854961552*m^4) * X^9 +
  C (-110807100985860 - 93814069424392*m - 29171537051951*m^2 - 3962761048456*m^3 - 198940302077*m^4) * X^10 +
  C (-70489733199150 - 59003030445765*m - 18035445841944*m^2 - 2398431236564*m^3 - 117516116455*m^4) * X^11 +
  C (-32053089043710 - 26939070959017*m - 8200898888766*m^2 - 1079623139219*m^3 - 52117302120*m^4) * X^12 +
  C (-10675567243320 - 9126745439044*m - 2798593840592*m^2 - 368626101108*m^3 - 17714585310*m^4) * X^13 +
  C (-2616961559640 - 2295862291328*m - 714523213490*m^2 - 94889294972*m^3 - 4576690290*m^4) * X^14 +
  C (-465659762010 - 420156402777*m - 133002818025*m^2 - 17857641450*m^3 - 867611172*m^4) * X^15 +
  C (-57669095160 - 53241571632*m - 17088772990*m^2 - 2315752774*m^3 - 113261656*m^4) * X^16 +
  C (-4490285880 - 4196875316*m - 1357067768*m^2 - 184832708*m^3 - 9074376*m^4) * X^17 +
  C (-165868080 - 155092216*m - 50178680*m^2 - 6839432*m^3 - 336088*m^4) * X^18

private def p0 (m : ℚ) := -82934040 - 58194832*m - 11326248*m^2 - 672176*m^3
private def p1 (m : ℚ) := -716332500 - 239861774*m - 24316340*m^2 - 672176*m^3
private def p2 (m : ℚ) := 6670802660 + 2385905838*m + 116501098*m^2 - 17500476*m^3
private def p3 (m : ℚ) := 28667441532 + 22986358188*m + 6158589952*m^2 + 549190948*m^3
private def p4 (m : ℚ) := 4890998130 + 4266283405*m + 1293582285*m^2 + 126921020*m^3
private def p5 (m : ℚ) := -1707199600 - 2470207000*m - 847059275*m^2 - 84051875*m^3

set_option maxHeartbeats 2400000 in
private lemma cert (m : ℚ) :
    X*P*derivative (R m) + (C (m+1)*X*derivative P - C (m+6)*P)*R m =
      C ((m+6)*(m+5))*(C (p0 m)*(X^0*(F*P^5)) +
      C (p1 m)*(X^1*(F*P^4)) +
      C (p2 m)*(X^2*(F*P^3)) +
      C (p3 m)*(X^3*(F*P^2)) +
      C (p4 m)*(X^4*(F*P^1)) +
      C (p5 m)*(X^5*(F*P^0))) := by
  unfold R F P Q p0 p1 p2 p3 p4 p5
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, derivative_one, Nat.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_natCast, map_pow, map_neg]
  ring

private lemma shift (m : ℕ) :
    p0 m*a (m+8) +
      p1 m*a (m+7) +
      p2 m*a (m+6) +
      p3 m*a (m+5) +
      p4 m*a (m+4) +
      p5 m*a (m+3) = 0 := by
  let G := R m * P^(m+1)
  have id : X*derivative G - C ((m:ℚ)+6)*G =
      C (((m:ℚ)+6)*(m+5))*(C (p0 m)*(X^0*(F*P^(m+5))) +
      C (p1 m)*(X^1*(F*P^(m+4))) +
      C (p2 m)*(X^2*(F*P^(m+3))) +
      C (p3 m)*(X^3*(F*P^(m+2))) +
      C (p4 m)*(X^4*(F*P^(m+1))) +
      C (p5 m)*(X^5*(F*P^(m+0)))) := by
    unfold G
    rw [derivative_mul, derivative_pow_succ]
    simp only [pow_add]
    have h := cert m
    linear_combination P^m*h
  have h := congrArg (fun p : ℚ[X] => p.coeff (m+6)) id
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_derivative] at h
  simp only [coeff_add, coeff_C_mul] at h
  rw [coeff_X_pow_mul _ 0 (m+6), coeff_X_pow_mul _ 1 (m+5), coeff_X_pow_mul _ 2 (m+4), coeff_X_pow_mul _ 3 (m+3), coeff_X_pow_mul _ 4 (m+2), coeff_X_pow_mul _ 5 (m+1)] at h
  rw [diagonal (m+5), diagonal (m+4), diagonal (m+3), diagonal (m+2), diagonal (m+1), diagonal (m+0)]
  push_cast at h
  apply mul_left_cancel₀ (show ((m:ℚ)+6)*(m+5) ≠ 0 by positivity)
  linear_combination -h

end Forests

open Forests in
theorem OMA.solution : type_of% @OMA.S_oeis_a045739.main := by
  intro n hn
  by_cases hn' : 8 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    have h := shift m
    unfold p0 p1 p2 p3 p4 p5 at h
    simp only [Nat.reduceSubDiff]
    push_cast
    linear_combination h
  · obtain rfl : n = 7 := by omega
    norm_num [a, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
