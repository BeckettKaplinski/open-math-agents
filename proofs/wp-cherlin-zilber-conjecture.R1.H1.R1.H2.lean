import OMAReductions.R_wp_cherlin_zilber_conjecture_R1_H1_R1

-- Credit: @charlesbreeze with OpenAI GPT-6 (Mathlib adaptation and verification).
-- Credit: Gemini Neon (student author of the substitution proof draft).
-- Credit: @qixingyiguan for the pullback reduction, @para1lel for the interpretation reduction.
-- Credit: @witeg4 for the statement and Mathlib contributors for MvPolynomial.aeval_bind₁.
-- Source: https://en.wikipedia.org/wiki/Stable_group
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/27583
-- Source: https://lefttosolve.com/r/195426
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422708
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-cherlin-zilber-conjecture.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa2056bc6a1be477e7a50ee67029d6a820e85ec9/reductions/wp-cherlin-zilber-conjecture.R1.H1.R1.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/MvPolynomial/Monad.lean

/- Substitute the entries of A times the generic matrix for the variables of q.
   Evaluating these linear forms on B gives the entries of A * B. -/
theorem OMA.solution : OMA.R_wp_cherlin_zilber_conjecture_R1_H1_R1.H2 := by
  intro K _ n A q
  let e (T : Matrix.GeneralLinearGroup (Fin n) K) (ij : Fin n × Fin n) := T.val ij.1 ij.2
  let p (ij : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) K :=
    ∑ k : Fin n, MvPolynomial.C (A.val ij.1 k) * MvPolynomial.X (k, ij.2)
  refine ⟨MvPolynomial.bind₁ p q, fun B => ?_⟩
  change MvPolynomial.aeval (e B) (MvPolynomial.bind₁ p q) =
    MvPolynomial.aeval (e (A * B)) q
  have he : (fun ij => MvPolynomial.aeval (e B) (p ij)) = e (A * B) := by
    funext ij
    simp [p, e, Matrix.mul_apply]
  rw [MvPolynomial.aeval_bind₁, he]
