import OMAStatements.S_oeis_a301420_c2

open MvPolynomial OMA.S_oeis_a301420_c2

namespace A301420Proof
noncomputable section

private def signs (i : Fin 5) : ℤ := if i = 1 ∨ i = 3 then -1 else 1

private def weight (d : Fin 5 →₀ ℕ) : ℤ :=
  eval signs (monomial d 1)

private def Aligned (p : MvPolynomial (Fin 5) ℤ) : Prop :=
  ∀ d, 0 ≤ p.coeff d * weight d

private theorem base : Aligned 1 := by
  intro d
  rw [coeff_one]
  split
  · subst d
    simp [weight]
  · simp

private theorem plus {p q : MvPolynomial (Fin 5) ℤ} (hp : Aligned p) (hq : Aligned q) :
    Aligned (p + q) := by
  intro d
  rw [coeff_add, add_mul]
  exact add_nonneg (hp d) (hq d)

private theorem step {c : ℤ} {i : Fin 5} {p : MvPolynomial (Fin 5) ℤ}
    (hp : Aligned p) (hc : 0 ≤ c * signs i) : Aligned (term c i p) := by
  intro d
  unfold term
  rw [coeff_C_mul, coeff_mul_X']
  split
  · next hi =>
      have le : Finsupp.single i 1 ≤ d := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have hw (m : Fin 5 →₀ ℕ) : weight (m + Finsupp.single i 1) = weight m * signs i := by
        unfold weight
        rw [monomial_add_single, pow_one, map_mul, eval_X]
      have he := hw (d - Finsupp.single i 1)
      rw [tsub_add_cancel_of_le le] at he
      rw [he, mul_comm (weight _), mul_mul_mul_comm]
      exact mul_nonneg hc (hp _)
  · simp

private theorem alignedT (n : ℕ) : Aligned (T n) := by
  induction n using T.induct <;> rw [T]
  · exact base
  · exact step base (by decide)
  · rename_i h1
    exact plus (step h1 (by decide)) (step base (by decide))
  · rename_i h2 h1
    exact plus (plus (step h2 (by decide)) (step h1 (by decide))) (step base (by decide))
  · rename_i h3 h2 h1
    exact plus (plus (plus (step h3 (by decide)) (step h2 (by decide)))
      (step h1 (by decide))) (step base (by decide))
  · rename_i k h4 h3 h2 h1 h0
    exact plus (plus (plus (plus (step h4 (by decide)) (step h3 (by decide)))
      (step h2 (by decide))) (step h1 (by decide))) (step h0 (by decide))

private theorem atOne (n : ℕ) : eval (fun _ => (1 : ℤ)) (T n) = 1 := by
  induction n using T.induct <;> rw [T] <;>
    simp only [term, map_one, map_add, map_mul, eval_C, eval_X, *] <;> norm_num

private theorem unitWeight (d : Fin 5 →₀ ℕ) : weight d = 1 ∨ weight d = -1 := by
  have h : weight d ^ 2 = 1 := by
    rw [weight, eval_monomial, one_mul, Finsupp.prod, ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp [signs, apply_ite (fun x : ℤ => x ^ 2)]
  exact sq_eq_one_iff.mp h

private def b (n : ℕ) : ℤ := eval signs (T n)

private theorem twice (n : ℕ) : 2 * a n = 1 + b n := by
  unfold a b
  conv_rhs => lhs; rw [← atOne n]
  rw [eval_eq, eval_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hw : weight d = ∏ i ∈ d.support, signs i ^ d i := by
    rw [weight, eval_monomial, one_mul, Finsupp.prod]
  simp only [one_pow, Finset.prod_const_one, mul_one, ← hw]
  have h := alignedT n d
  rcases unitWeight d with hd | hd <;> rw [hd] at h ⊢ <;> simp only [mul_neg, mul_one] at * <;> omega

private theorem recB (n : ℕ) : b (n+5) = 5*b (n+4) + 10*b (n+3) +
    10*b (n+2) + 5*b (n+1) + b n := by
  unfold b
  rw [T.eq_6]
  simp only [term, map_add, map_mul, eval_C, eval_X]
  have e0 : signs 0 = 1 := by decide
  have e1 : signs 1 = -1 := by decide
  have e2 : signs 2 = 1 := by decide
  have e3 : signs 3 = -1 := by decide
  have e4 : signs 4 = 1 := by decide
  rw [e0, e1, e2, e3, e4]
  ring

private theorem recA (n : ℕ) : a (n+6) = 6*a (n+5) + 5*a (n+4) -
    5*a (n+2) - 4*a (n+1) - a n := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination twice (n+6) - 6 * twice (n+5) - 5 * twice (n+4) +
    5 * twice (n+2) + 4 * twice (n+1) + twice n + recB (n+1) - recB n

end
end A301420Proof

open A301420Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301420_c2.main := by
  intro n _
  linear_combination recA (n+8) - recA (n+7) + recA (n+5) - recA (n+4) + recA (n+3) + recA n
