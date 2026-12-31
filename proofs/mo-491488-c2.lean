import OMAStatements.S_mo_491488_c2
open MeasureTheory ProbabilityTheory Filter Finset OMA.S_mo_491488_c2
open scoped unitInterval Topology

private lemma exp_err (x t : ℝ) (h : |x| ≤ |t|) :
    Real.exp x - 1 - x ≤ x^2 * Real.exp |t| := by
  have h₁ : Real.exp x - 1 ≤ x * Real.exp x := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    linarith
  have h₂ := Real.add_one_le_exp x
  have h₃ := Real.exp_le_exp.mpr ((le_abs_self x).trans h)
  have h₄ : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg _)
  rcases le_total 0 x with hx | hx
  · nlinarith [mul_le_mul_of_nonneg_left h₁ hx, mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonpos_left h₂ hx, mul_le_mul_of_nonneg_left h₄ (sq_nonneg x)]

private noncomputable def g (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma ir (n : ℕ) : Iic n = range (n+1) := by
  ext k
  simp

private lemma shift (n : ℕ) (p : I) (f : ℕ → ℝ) :
    ((n : ℝ)+1) * p * (∫ k, g k * f (k+1) ∂(binomial n p)) =
    (∫ k, f k ∂(binomial (n+1) p)) - (1-(p : ℝ))^(n+1) * f 0 := by
  rw [integral_binomial, integral_binomial, ir, ir, sum_range_succ' _ (n+1)]
  simp only [smul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
    mul_one, tsub_zero, add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hc : ((n : ℝ)+1) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.add_sub_add_right, pow_succ]
  unfold g
  field_simp
  linear_combination (p : ℝ) * (p : ℝ)^k * (1-(p : ℝ))^(n-k) * f (k+1) * hc

private lemma first (n : ℕ) (p : I) :
    ((n : ℝ)+1) * p * (∫ k, g k ∂(binomial n p)) = 1 - (1-(p : ℝ))^(n+1) := by
  simpa using shift n p (fun _ => 1)

private lemma second (n : ℕ) (p : I) (hp : 0 < (p : ℝ)) :
    (∫ k, g k ^ 2 ∂(binomial n p)) ≤ 2 / (((n : ℝ)+1)*(n+2)*(p : ℝ)^2) := by
  have h : (∫ k, g k ^ 2 ∂(binomial n p)) ≤
      2 * (∫ k, g k * g (k+1) ∂(binomial n p)) := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_binomial _) (integrable_binomial _)
    intro k
    simp only [g, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  have h₁ := shift n p g
  have h₂ := first (n+1) p
  push_cast at h₂
  have h₃ : ((n : ℝ)+1) * p * (∫ k, g k * g (k+1) ∂(binomial n p)) ≤
      (∫ k, g k ∂(binomial (n+1) p)) := by
    rw [h₁]
    exact sub_le_self _ (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) (by simp [g]))
  apply (le_div_iff₀ (by positivity)).mpr
  have h₄ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n : ℝ)+1)*(p : ℝ))
  have h₅ := mul_le_mul_of_nonneg_left (show ((n : ℝ)+1)*p *
      (∫ k, g k ^ 2 ∂(binomial n p)) ≤ 2 * (∫ k, g k ∂(binomial (n+1) p)) by
    linarith) (by positivity : 0 ≤ ((n : ℝ)+1+1)*(p : ℝ))
  linarith [pow_nonneg (sub_nonneg.mpr p.2.2) (n+1+1)]


private lemma bounds (n : ℕ) (p : I) (t : ℝ) (hp : 0 < (p : ℝ)) :
    let a := (1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * p)
    0 ≤ m n p t - 1 - t * a ∧
    m n p t - 1 - t * a ≤ 2 * t^2 * Real.exp |t| /
      (((n : ℝ) + 1) * (n + 2) * (p : ℝ)^2) := by
  let r (k : ℕ) := Real.exp (t / ((k : ℝ)+1)) - 1 - t * g k
  have hr : (∫ k, r k ∂(binomial n p)) =
      m n p t - 1 - t * ((1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * p)) := by
    unfold r m
    rw [integral_sub (integrable_binomial _) (integrable_binomial _),
      integral_sub (integrable_binomial _) (integrable_binomial _), integral_const_mul,
      ← first n p, mul_div_cancel_left₀ _ (by positivity)]
    simp
  dsimp only
  rw [← hr]
  constructor
  · apply integral_nonneg
    intro k
    change 0 ≤ r k
    simp only [r, g, ← mul_div_assoc, mul_one]
    linarith [Real.add_one_le_exp (t / ((k : ℝ)+1))]
  calc
    _ ≤ ∫ k, (t^2 * Real.exp |t|) * g k ^ 2 ∂(binomial n p) := by
      apply integral_mono (integrable_binomial _) (integrable_binomial _)
      intro k
      have hx : |t / ((k : ℝ)+1)| ≤ |t| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < (k : ℝ)+1)]
        exact div_le_self (abs_nonneg _) (by simp)
      simp only [r, g, ← mul_div_assoc, mul_one]
      exact (exp_err _ _ hx).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (second n p hp)
        (by positivity : 0 ≤ t^2 * Real.exp |t|)).trans_eq (by ring)


theorem OMA.solution : type_of% @OMA.S_mo_491488_c2.main := by
  intro p t
  constructor
  · intro Ω inst P X n hX
    have h := hX.integral_comp (f := fun k => Real.exp (t / ((k : ℝ)+1)))
      (integrable_binomial _).aestronglyMeasurable
    dsimp only [Function.comp_def] at h
    dsimp only
    refine ⟨h, ?_⟩
    rw [h]
    split
    next hp =>
      rw [integral_binomial, ir, sum_range_succ']
      simp [hp]
    next hp => exact bounds n p t (lt_of_le_of_ne p.2.1 (Ne.symm hp))
  intro hp
  let L (n : ℕ) := t * (1 - (1 - (p : ℝ))^(n+1))
  let C := 2 * t^2 * Real.exp |t|
  have hl : Tendsto L atTop (𝓝 t) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2)
      (by linarith : 1 - (p : ℝ) < 1)
    simpa [L, pow_succ] using
      ((tendsto_const_nhds (x := t)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq.mul_const (1-(p : ℝ)))))
  have hd : Tendsto (fun n : ℕ => ((n : ℝ)+2) * p) atTop atTop :=
    Tendsto.atTop_mul_const hp (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => by linarith) tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n : ℕ => L n + C / (((n : ℝ)+2) * p)) atTop (𝓝 t) := by
    simpa using hl.add ((tendsto_const_nhds (x := C)).div_atTop hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro n
    have h := mul_le_mul_of_nonneg_left (bounds n p t hp).1
      (by positivity : 0 ≤ ((n : ℝ)+1)*(p : ℝ))
    dsimp only [L]
    field_simp at h
    linarith
  · intro n
    have h := (bounds n p t hp).2
    dsimp only [L, C]
    field_simp at h ⊢
    linarith

