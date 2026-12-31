import OMAStatements.S_mo_64349_c2

open OMA.S_mo_64349_c2 Real MeasureTheory

namespace GaussianParticles

variable {I J : Type} [Fintype I] [Fintype J] {a b : ℝ}

private lemma scale_pos (ha : 0 < a) : 0 < scale a :=
  Real.sqrt_pos.2 (div_pos Real.pi_pos ha)

private lemma unit_kernel (ha : 0 < a) (u : ℝ) :
    (∫ x, kernel a u x) = 1 := by
  unfold kernel
  rw [integral_div, integral_sub_right_eq_self (fun x : ℝ => exp (-a * x^2)) u,
    integral_gaussian]
  exact div_self (scale_pos ha).ne'

omit [Fintype I] in
private lemma terms (ha : 0 < a) (P : Cloud I) (i : I) :
    Integrable (fun x => (P i).2 * kernel a (P i).1 x) :=
  (((integrable_exp_neg_mul_sq ha).comp_sub_right (P i).1).div_const
    (scale a)).const_mul (P i).2

private lemma mass_kde (ha : 0 < a) (P : Cloud I) :
    (∫ x, kde a P x) = total P := by
  unfold kde total
  rw [integral_finsetSum _ (fun i _ => terms ha P i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul, unit_kernel ha, mul_one]

private lemma valid (ha : 0 < a) {P : Cloud I} (h : probabilityWeights P) :
    pdf (kde a P) := by
  refine ⟨fun x => Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i)
    (div_nonneg (exp_pos _).le (scale_pos ha).le), ?_, (mass_kde ha P).trans h.2⟩
  exact integrable_finsetSum _ (fun i _ => terms ha P i)

private lemma some_weight {P : Cloud I} (h : probabilityWeights P) :
    ∃ i, 0 < (P i).2 := by
  by_contra! hn
  have hle : ∑ i, (P i).2 ≤ 0 := Finset.sum_nonpos fun i _ => hn i
  rw [h.2] at hle
  exact one_pos.not_ge hle

private lemma pair_identity (ha : 0 < a) (hb : 0 < b) (u v w z x : ℝ) :
    w * z * (scale (a + b) / (scale a * scale b) *
      exp (-(a * b / (a + b)) * (u - v)^2)) *
      kernel (a + b) ((a * u + b * v) / (a + b)) x =
      w * kernel a u x * (z * kernel b v x) := by
  have hab := add_pos ha hb
  have he : exp (-a * (x - u)^2) * exp (-b * (x - v)^2) =
      exp (-(a * b / (a + b)) * (u - v)^2) *
      exp (-(a + b) * (x - (a * u + b * v) / (a + b))^2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  unfold kernel
  have sa := scale_pos ha
  have sb := scale_pos hb
  have sab := scale_pos hab
  field_simp at he ⊢
  linear_combination -w * z * he

end GaussianParticles

open GaussianParticles

theorem OMA.solution : type_of% @OMA.S_mo_64349_c2.main := by
  intro I J instI instJ a b P Q ha hb hp hq R
  have hab := add_pos ha hb
  have prod_eq (x : ℝ) : kde (a + b) R x = kde a P x * kde b Q x := by
    unfold kde
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      pair_identity ha hb (P i).1 (Q j).1 (P i).2 (Q j).2 x
  have sa := scale_pos ha
  have sb := scale_pos hb
  have sab := scale_pos hab
  have nn : ∀ k, 0 ≤ (R k).2 := by
    rintro ⟨i, j⟩
    exact mul_nonneg (mul_nonneg (hp.1 i) (hq.1 j))
      (mul_nonneg (div_pos sab (mul_pos sa sb)).le (exp_pos _).le)
  have ht : 0 < total R := by
    obtain ⟨i, hi⟩ := some_weight hp
    obtain ⟨j, hj⟩ := some_weight hq
    exact Finset.sum_pos' (fun k _ => nn k) ⟨(i,j), Finset.mem_univ _,
      mul_pos (mul_pos hi hj) (mul_pos (div_pos sab (mul_pos sa sb)) (exp_pos _))⟩
  have hn : probabilityWeights (OMA.S_mo_64349_c2.normalize R) := by
    refine ⟨fun k => div_nonneg (nn k) ht.le, ?_⟩
    simp only [OMA.S_mo_64349_c2.normalize, ← Finset.sum_div]
    exact div_self ht.ne'
  refine ⟨valid ha hp, valid hb hq, prod_eq, ht, ?_, hn, valid hab hn, ?_⟩
  · simp_rw [← prod_eq]
    exact mass_kde hab R
  · intro x
    rw [← prod_eq]
    unfold kde
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [OMA.S_mo_64349_c2.normalize]; ring
