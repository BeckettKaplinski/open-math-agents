import OMAStatements.S_mo_478984
import Mathlib

-- Problem: mo-478984
-- Upstream: https://mathoverflow.net/questions/478984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- After unfolding, each identity is one antiderivative whose boundary values vanish.
open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_478984.main := by
  unfold OMA.S_mo_478984.itoGen OMA.S_mo_478984.dissipativityDensity OMA.S_mo_478984.fokkerPlanckAdj
  have I {f : ℝ → ℝ} {a b} (h : Continuous f) := h.intervalIntegrable (μ := MeasureTheory.volume) a b
  refine (fun a b => ⟨a, b a⟩ : ∀ {p q : Prop}, p → (p → q) → p ∧ q) ?_ fun E =>
    (fun a b => ⟨a, b a⟩ : ∀ {p q : Prop}, p → (p → q) → p ∧ q) ?_ fun H => ⟨?_, ?_⟩
  · intro R b b' σ σ' σ'' f f' f'' _ _ _ _ _ _ _ _ p q r s t u v
    rw [← sub_eq_zero, ← integral_const_mul, ← integral_add (I (by fun_prop)) (I (by fun_prop)), ← integral_sub (I (by fun_prop)) (I (by fun_prop))]
    refine (integral_eq_sub_of_hasDerivAt (fun x _ => ((((p x).mul ((s x).pow 2)).add ((((q x).pow 2).mul (t x)).mul (s x))).sub (((q x).mul (r x)).mul ((s x).pow 2))).const_mul (1 / 2) |>.congr_deriv ?_) (I (by fun_prop))).trans (by simp [u, v])
    simp
    ring
  · intro R ω l b b' σ σ' σ'' f f' f'' o _ _ _ _ _ _ _ _ p q r s t u v w
    have o : -R ≤ R := by linarith
    have a := E R b b' σ σ' σ'' f f' f'' ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› p q r s t u v
    have c := integral_mono_on o (I (by fun_prop)) (I (by fun_prop)) fun x h => mul_le_mul_of_nonneg_right (w x h) (sq_nonneg (f x))
    have d := integral_nonneg (μ := MeasureTheory.volume) o fun x _ => sq_nonneg (σ x * f' x)
    rw [integral_const_mul] at c
    refine ⟨by linarith, fun h => ?_⟩
    have e := integral_nonneg (μ := MeasureTheory.volume) o fun x _ => sq_nonneg (ω * f x - (b x * f' x + 1 / 2 * σ x ^ 2 * f'' x))
    have : ∫ x in (-R)..R, (l * f x - (b x * f' x + 1 / 2 * σ x ^ 2 * f'' x)) ^ 2 = (∫ x in (-R)..R, (ω * f x - (b x * f' x + 1 / 2 * σ x ^ 2 * f'' x)) ^ 2) + (2 * (ω - l) * ∫ x in (-R)..R, (b x * f' x + 1 / 2 * σ x ^ 2 * f'' x) * f x) + (l ^ 2 - ω ^ 2) * ∫ x in (-R)..R, f x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (I (by fun_prop)) (I (by fun_prop)), ← integral_add (I (by fun_prop)) (I (by fun_prop))]
      congr! 2
      ring
    rw [this, a]
    nlinarith
  · intro R ω b b' σ σ' σ'' f f' f'' g g' g'' o _ _ _ _ _ _ _ _ _ _ _ p q r s t u v i j k l
    constructor
    · rw [← sub_eq_zero, ← integral_sub (I (by fun_prop)) (I (by fun_prop))]
      refine (integral_eq_sub_of_hasDerivAt (fun x _ => ((((p x).mul (s x)).mul (u x)).add ((((q x).pow 2).const_mul (1 / 2)).mul (((t x).mul (u x)).sub ((s x).mul (v x))))).sub ((((q x).mul (r x)).mul (s x)).mul (u x)) |>.congr_deriv ?_) (I (by fun_prop))).trans (by simp [i, j, k, l])
      simp
      ring
    · intro w
      refine (Eq.symm (sub_eq_zero.1 ?_)).trans_le (H R ω ω b b' σ σ' σ'' g g' g'' o ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› p q r u v k l w).1
      rw [← integral_sub (I (by fun_prop)) (I (by fun_prop))]
      refine (integral_eq_sub_of_hasDerivAt (fun x _ => ((p x).sub ((q x).mul (r x))).mul ((u x).pow 2) |>.congr_deriv ?_) (I (by fun_prop))).trans (by simp [k, l])
      simp
      ring
  · intro M u v ω d h t o
    have D s := (((hasDerivAt_id s).const_mul (2 * ω)).neg.exp.mul (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (d k s).pow 2))
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun s _ => (D s).continuousAt.continuousWithinAt) (fun s _ => (D s).hasDerivWithinAt) (fun s k => ?_) Set.self_mem_Ici o o
    · simpa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] using this
    · have := h s (interior_subset k)
      simp [mul_assoc, ← Finset.mul_sum, mul_comm (u _ _)]
      gcongr
