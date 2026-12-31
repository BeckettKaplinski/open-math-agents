import OMAStatements.S_oeis_a243677_c2

open Polynomial Finset OMA.S_oeis_a243677_c2

namespace RibbonProof

private instance finiteRibbon (n k : ℕ) : Finite (Ribbon n k) := by
  induction n generalizing k with
  | zero => rw [Ribbon]; infer_instance
  | succ n ih =>
    rw [Ribbon]
    have : ∀ j, Finite (Ribbon n j) := ih
    infer_instance

private noncomputable def A : ℚ[X] := X + 1
private noncomputable def B : ℚ[X] := X + 2
private noncomputable def D : ℚ[X] := 2*A - 5*X*B

private noncomputable def H (n k : ℕ) : ℚ :=
  (A^(5*n+k+4) * B^n * D).coeff (n+1) / 2

/- The coefficient of degree n+1 in (n+1)P - X P′ vanishes. -/
private lemma formula (n k : ℕ) :
    H n k * (2 * (n + 1 : ℚ)) =
      k * (A^(5*n+k+4) * B^(n+1)).coeff n := by
  let m := 5*n+k+4
  let P := A^(m+1)*B^(n+1)
  have da : derivative A = 1 := by simp [A]
  have db : derivative B = 1 := by norm_num [B]
  have e : C (n + 1 : ℚ) * (A^m * B^n * D) =
      (C (n + 1 : ℚ) * P - X * derivative P) +
      C (k : ℚ) * (X * (A^m * B^(n+1))) := by
    unfold P
    rw [derivative_mul, derivative_pow, derivative_pow, da, db]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one,
      map_natCast, pow_succ, D]
    have hm : (m : ℚ[X]) = 5*n + k + 4 := by unfold m; push_cast; rfl
    rw [hm]
    generalize A^m = u
    generalize B^n = v
    unfold B
    ring
  have h := congrArg (fun p : ℚ[X] => p.coeff (n+1)) e
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_derivative] at h
  unfold H
  dsimp [m] at h
  linear_combination h

/- Increasing k by one adds precisely the two tails of slack k. -/
private lemma count (n k : ℕ) : (Nat.card (Ribbon n k) : ℚ) = H n k := by
  induction n generalizing k with
  | zero =>
    have h := formula 0 k
    simp [A, B, coeff_X_add_one_pow] at h
    rw [Ribbon, Nat.card_fin]
    linarith
  | succ n ih =>
    rw [Ribbon, Nat.card_sigma, Nat.cast_sum]
    simp only [Nat.card_sum, Nat.cast_add, ih]
    rw [Fin.sum_univ_eq_sum_range (fun i => H n (i+6) + H n (i+5))]
    induction k with
    | zero =>
      have h := formula (n+1) 0
      simp only [Nat.cast_zero, zero_mul] at h
      rw [sum_range_zero]
      exact ((mul_eq_zero.mp h).resolve_right (by positivity)).symm
    | succ k hk =>
      rw [sum_range_succ, hk]
      unfold H
      rw [show 5*n+(k+6)+4 = 5*n+(k+5)+4+1 by omega,
        show 5*(n+1)+(k+1)+4 = 5*n+(k+5)+4+1 by omega,
        show 5*(n+1)+k+4 = 5*n+(k+5)+4 by omega]
      generalize 5*n+(k+5)+4 = m
      rw [← add_div, ← add_div, ← coeff_add, ← coeff_X_mul _ (n+1), ← coeff_add]
      congr 2
      rw [pow_succ A, pow_succ B]
      unfold A B
      ring

private noncomputable def F := A^5 * B

private lemma inner (n i : ℕ) :
    (F^i).coeff n = ∑ j ∈ range (i+1),
      (i.choose j : ℚ) * ((5*i+j).choose n : ℚ) := by
  have h : B = A + 1 := by unfold A B; ring
  rw [F, mul_pow, ← pow_mul, h, add_pow, mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  rw [one_pow, mul_one, ← mul_assoc, ← pow_add, coeff_mul_natCast,
    A, coeff_X_add_one_pow, mul_comm]

/- Expand (F-2)^(n+1) and isolate the term with i = n+1. -/
private lemma outer (n : ℕ) :
    (F^(n+1)).coeff n = 2 * ∑ i ∈ range (n+1),
      (-2 : ℚ)^(n-i) * (F^i).coeff n * ((n+1).choose i : ℚ) := by
  have hd : X ∣ F + C (-2 : ℚ) := by
    rw [X_dvd_iff, ← constantCoeff_apply]
    norm_num [F, A, B, coeff_X_add_one_pow]
  obtain ⟨p,hp⟩ := hd
  have hz : ((F + C (-2 : ℚ))^(n+1)).coeff n = 0 := by
    rw [hp, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  rw [add_pow, sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, mul_one, coeff_add, finsetSum_coeff] at hz
  have hs : (∑ i ∈ range (n+1),
      (F^i * C (-2 : ℚ)^(n+1-i) * ↑((n+1).choose i)).coeff n) =
      -2 * ∑ i ∈ range (n+1),
      (-2 : ℚ)^(n-i) * (F^i).coeff n * ((n+1).choose i : ℚ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [coeff_mul_natCast, ← map_pow, coeff_mul_C,
      show n+1-i = n-i+1 by omega, pow_succ]
    ring
  rw [hs] at hz
  linarith

end RibbonProof

open RibbonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a243677_c2.main := by
  intro n
  rw [a, count]
  have h := formula n 1
  rw [Nat.cast_one, one_mul, show 5*n+1+4 = 5*(n+1) by omega,
    pow_mul, ← mul_pow] at h
  change _ = (RibbonProof.F^(n+1)).coeff n at h
  rw [outer] at h
  apply (mul_right_cancel₀ (show (2 * (n+1 : ℚ)) ≠ 0 by positivity))
  rw [h, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [RibbonProof.inner, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  field_simp
  <;> ring

