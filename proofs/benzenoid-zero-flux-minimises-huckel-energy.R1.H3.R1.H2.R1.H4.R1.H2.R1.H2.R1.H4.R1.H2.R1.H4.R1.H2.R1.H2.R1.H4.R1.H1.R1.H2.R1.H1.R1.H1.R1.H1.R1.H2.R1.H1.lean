import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @charlesbreeze with OpenAI GPT-6 for this proof
-- Credit: @damred for the formal coefficient reduction and the normalized determinant
-- Credit: @nlhoahiep for the statement, E. H. Lieb, M. Loss, N. Macris and B. Nachtergaele for the flux problem
-- Source: https://arxiv.org/abs/cond-mat/9410025
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420610
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424018
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a966ab373293caa91c806f6e2dbb635063d41168/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean

open Finset

/- Both specializations may cancel monomials. Sum over the original support
   before taking real parts, so each character contributes independently. -/
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro P W φ E hE
  let q := MvPolynomial.map (E 0) P - MvPolynomial.map (E φ) P
  have sub : q.support ⊆ P.support := by
    intro e he
    by_contra hn
    apply MvPolynomial.mem_support_iff.mp he
    simp only [q, MvPolynomial.coeff_sub, MvPolynomial.coeff_map,
      MvPolynomial.notMem_support_iff.mp hn, map_zero, sub_zero]
  refine (sum_subset sub (f := fun e => (q.coeff e).re * W e) ?_).trans ?_
  · intro e _ he
    rw [MvPolynomial.notMem_support_iff.mp he, Complex.zero_re, zero_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm, show q.coeff e = E 0 (P.coeff e) - E φ (P.coeff e) by
    unfold q
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map]]
  apply congrArg (fun r : ℝ => W e * r)
  rw [hE, hE, ← sum_sub_distrib, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, Complex.sub_re, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring
