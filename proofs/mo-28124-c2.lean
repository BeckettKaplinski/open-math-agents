import OMAStatements.S_mo_28124_c2

open OMA.S_mo_28124_c2 Finset Complex Filter
open scoped Real Topology

namespace Trig

noncomputable section

variable {ι : Type} [DecidableEq ι]

private lemma coeff_zero (k j : ℕ) (h : k / 2 < j) : coeff k j = 0 := by
  let P : Polynomial ℝ := ∏ a ∈ range (k / 2),
    (Polynomial.X - Polynomial.C (((k % 2 : ℕ) : ℝ) + 2 * a))
  have he : weight k = P.eval := by
    funext x
    simp [weight, P, Polynomial.eval_prod, sub_add_eq_sub_sub]
  have hd : P.natDegree ≤ k / 2 := by
    unfold P
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]
  rw [coeff, he, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hd.trans_lt h)]
  rfl

/- 每加入一个指标 i，子集和算子由 g 变成 g + wᵢ Δg。 -/
private lemma expand (s : Finset ι) (w : ι → ℂ) (g : ℝ → ℝ) :
    (∑ A ∈ s.powerset, (g A.card : ℂ) * (∏ i ∈ A, w i) *
      ∏ i ∈ s \ A, (1 - w i)) =
    ∑ A ∈ s.powerset, ((fwdDiff (1 : ℝ))^[A.card] g 0 : ℝ) * (∏ i ∈ A, w i) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, sum_powerset_insert ha]
    trans (∑ A ∈ s.powerset, (g A.card : ℂ) * (∏ i ∈ A, w i) * ∏ i ∈ s \ A, (1 - w i)) +
      w a * ∑ A ∈ s.powerset, (↑(fwdDiff (1 : ℝ) g A.card) : ℂ) * (∏ i ∈ A, w i) *
        ∏ i ∈ s \ A, (1 - w i)
    · rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have ha' := notMem_mono (mem_powerset.mp hA) ha
      rw [insert_sdiff_of_notMem _ ha', prod_insert (notMem_mono sdiff_subset ha),
        insert_sdiff_insert, sdiff_insert_of_notMem ha, card_insert_of_notMem ha',
        prod_insert ha']
      simp only [fwdDiff, Nat.cast_add, Nat.cast_one, ofReal_sub]
      ring
    · rw [ih, ih, mul_sum]
      congr 1
      refine sum_congr rfl fun A hA => ?_
      have ha' := notMem_mono (mem_powerset.mp hA) ha
      rw [card_insert_of_notMem ha', prod_insert ha', Function.iterate_succ_apply]
      ring

private def proj (k : ℕ) (u : ℂ) : ℝ :=
  (-1 : ℝ) ^ (k / 2) * if k % 2 = 0 then u.re else u.im

private lemma proj_mul (k : ℕ) (x : ℝ) (u : ℂ) :
    proj k (↑x * u) = x * proj k u := by
  unfold proj
  split <;> simp <;> ring

private lemma proj_sum {α : Type} (k : ℕ) (s : Finset α) (u : α → ℂ) :
    proj k (∑ i ∈ s, u i) = ∑ i ∈ s, proj k (u i) := by
  by_cases hk : k % 2 = 0 <;> simp [proj, hk, re_sum, im_sum, mul_sum]

/- 实部或虚部筛选正确的奇偶性。若 n < k 且同奇偶，权重有零因子。 -/
private lemma proj_pow (k n : ℕ) :
    weight k n * proj k (I ^ n) = multiplier k n := by
  have hi : I ^ n = (↑((-1 : ℝ) ^ (n / 2)) : ℂ) * I ^ (n % 2) := by
    rw [ofReal_pow, ofReal_neg, ofReal_one, ← I_sq, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hi, proj_mul, multiplier]
  by_cases hp : n % 2 = k % 2
  · rw [hp]
    have he : proj k (I ^ (k % 2)) = (-1 : ℝ) ^ (k / 2) := by
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h <;> simp [proj, h]
    rw [he]
    by_cases hl : k ≤ n
    · rw [if_pos ⟨rfl, hl⟩, ← pow_add, show n / 2 + k / 2 = 2 * (k / 2) + (n - k) / 2 by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]
    · have hz : weight k n = 0 := by
        refine prod_eq_zero (mem_range.mpr (show n / 2 < k / 2 by omega)) ?_
        have hn : (n : ℝ) = (↑(k % 2) : ℝ) + 2 * ↑(n / 2) := by
          exact_mod_cast (show n = k % 2 + 2 * (n / 2) by omega)
        linarith
      simp [hz, hl]
  · rcases (show (n % 2 = 0 ∧ k % 2 = 1) ∨ (n % 2 = 1 ∧ k % 2 = 0) by omega) with
      ⟨hn,hk⟩ | ⟨hn,hk⟩ <;> simp [proj, hn, hk]

private lemma z_re (x : ℝ) : (z x).re = Real.sin x ^ 2 := by
  simp only [z, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma z_im (x : ℝ) : (z x).im = Real.sin (2 * x) / 2 := by
  simp only [z, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma phase_z (x : ℝ) :
    exp (↑x * I) * z x = ↑(Real.sin x) * I := by
  apply Complex.ext
  · simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
      z_re, z_im, Real.sin_two_mul, I_re, I_im]
    ring
  · simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
      z_re, z_im, Real.sin_two_mul, I_re, I_im]
    linear_combination Real.sin x * Real.sin_sq_add_cos_sq x

private lemma phase_comp (x : ℝ) :
    exp (↑x * I) * (1 - z x) = ↑(Real.cos x) := by
  rw [mul_sub, mul_one, phase_z]
  apply Complex.ext <;> simp [-ofReal_sin, -ofReal_cos]

/- 乘上总相位后，所选指标给出 i sin θ，补集给出 cos θ。 -/
private lemma phase_term (θ : ι → ℝ) (s A : Finset ι) (h : A ⊆ s) (k : ℕ) :
    exp (↑(∑ i ∈ s, θ i) * I) *
      (↑(weight k A.card) * (∏ i ∈ A, z (θ i)) * ∏ i ∈ s \ A, (1 - z (θ i))) =
    (↑(weight k A.card * (∏ i ∈ A, Real.sin (θ i)) *
      ∏ i ∈ s \ A, Real.cos (θ i)) : ℂ) * I ^ A.card := by
  rw [ofReal_sum, sum_mul, Complex.exp_sum, ← prod_sdiff h]
  calc
    _ = ↑(weight k A.card) * (∏ i ∈ A, (exp (↑(θ i) * I) * z (θ i))) *
        ∏ i ∈ s \ A, (exp (↑(θ i) * I) * (1 - z (θ i))) := by
      rw [prod_mul_distrib, prod_mul_distrib]
      ring
    _ = _ := by
      simp only [phase_z, phase_comp, prod_mul_distrib, prod_const, ofReal_mul, ofReal_prod]
      ring

omit [DecidableEq ι] in
private lemma sym_eq (k : ℕ) (θ : ι → ℝ) (A : Finset ι) : symTerm k θ A =
    (coeff k A.card : ℂ) * ∏ i ∈ A, z (θ i) := by
  unfold symTerm
  split
  · rfl
  · next h => simp [coeff_zero k A.card (lt_of_not_ge h)]

private lemma finite_formula (θ : ι → ℝ) (s : Finset ι) (k : ℕ) :
    f k θ s = value k (∑ i ∈ s, θ i) (∑ A ∈ s.powerset, symTerm k θ A) := by
  change _ = proj k (exp (↑(∑ i ∈ s, θ i) * I) * _)
  simp_rw [sym_eq, coeff]
  rw [← expand s (fun i => z (θ i)) (weight k), mul_sum, proj_sum, f]
  refine sum_congr rfl fun A hA => ?_
  rw [phase_term θ s A (mem_powerset.mp hA), proj_mul, ← proj_pow]
  ring

private lemma norm_z (x : ℝ) : ‖z x‖ = |Real.sin x| := by
  simpa only [norm_mul, norm_exp_ofReal_mul_I, norm_I, one_mul, mul_one,
    norm_real, Real.norm_eq_abs] using congrArg norm (phase_z x)

omit [DecidableEq ι] in
private lemma sum_z {θ : ι → ℝ} (hθ : Summable θ) : Summable (fun i => z (θ i)) := by
  refine hθ.abs.of_norm_bounded fun i => ?_
  rw [norm_z]
  exact Real.abs_sin_le_abs

omit [DecidableEq ι] in
private lemma sum_sym {θ : ι → ℝ} (hθ : Summable θ) (k : ℕ) :
    Summable (symTerm k θ) := by
  let b := ∑ j ∈ range (k / 2 + 1), |coeff k j|
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  have hs := summable_finsetProd_of_summable_nonneg (fun i => abs_nonneg (θ i)) hθ.abs
  refine (hs.mul_left b).of_norm_bounded fun A => ?_
  unfold symTerm
  split
  · next h =>
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_prod]
    exact mul_le_mul (single_le_sum (f := fun j => |coeff k j|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le h))) (prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => by rw [norm_z]; exact Real.abs_sin_le_abs)) (by positivity) hb
  · rw [norm_zero]
    exact mul_nonneg hb (prod_nonneg fun _ _ => abs_nonneg _)

private lemma cos_prod {θ : ι → ℝ} (hθ : Summable θ) (A : Finset ι) :
    Multipliable (fun i => if i ∈ A then 1 else Real.cos (θ i)) := by
  let u := fun i => (if i ∈ A then 1 else Real.cos (θ i)) - 1
  have hu : Summable u := by
    refine hθ.abs.of_norm_bounded fun i => ?_
    unfold u
    by_cases hi : i ∈ A
    · simp [hi]
    · simpa [hi] using Real.abs_cos_sub_cos_le (θ i) 0
  have h := Real.multipliable_one_add_of_summable hu
  simpa [u] using h

private lemma mult_bound (k n : ℕ) : |multiplier k n| ≤ ((2 : ℝ) ^ (k / 2)) ^ n := by
  unfold multiplier
  split
  · next h =>
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, weight, Finset.abs_prod]
    have hx : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc
      _ ≤ ∏ _j ∈ range (k / 2), (2 : ℝ) ^ n := by
        apply prod_le_prod (fun _ _ => abs_nonneg _)
        intro j hj
        have ha : ((k % 2 : ℕ) : ℝ) + 2 * j ≤ n := by
          have := mem_range.mp hj
          exact_mod_cast (show k % 2 + 2 * j ≤ n by omega)
        rw [abs_of_nonneg (by linarith)]
        exact le_trans (by have : 0 ≤ ((k % 2 : ℕ) : ℝ) := by positivity
                           have : 0 ≤ (j : ℝ) := by positivity
                           linarith) hx
      _ = _ := by rw [prod_const, card_range, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [abs_zero]
    positivity

/- 对有限子集 A 固定正弦因子，在 s 上截断余弦乘积。 -/
private def cut (k : ℕ) (θ : ι → ℝ) (s A : Finset ι) : ℝ :=
  if A ∈ s.powerset then
    multiplier k A.card * (∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i)
  else 0

private lemma cut_limit {θ : ι → ℝ} (hθ : Summable θ) (k : ℕ) (A : Finset ι) :
    Tendsto (fun s => cut k θ s A) atTop (𝓝 (summand k θ A)) := by
  have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, if i ∈ A then 1 else Real.cos (θ i))
      atTop (𝓝 (∏' i, if i ∈ A then 1 else Real.cos (θ i))) := (cos_prod hθ A).hasProd
  unfold summand
  refine (tendsto_const_nhds.mul ht).congr' ?_
  filter_upwards [eventually_ge_atTop A] with s hs
  rw [cut, if_pos (mem_powerset.mpr hs)]
  have he : s \ A = s.filter (fun i => i ∉ A) := by ext; simp
  rw [he, prod_filter]
  simp only [ite_not]

private lemma cut_bound (k : ℕ) (θ : ι → ℝ) (s A : Finset ι) :
    ‖cut k θ s A‖ ≤ ∏ i ∈ A, (2 : ℝ) ^ (k / 2) * |θ i| := by
  unfold cut
  split
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod,
      prod_mul_distrib, prod_const]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
    · exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one _)
    · exact mul_le_mul (mult_bound k A.card)
        (prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_abs))
        (by positivity) (by positivity)
  · rw [norm_zero]
    exact prod_nonneg fun _ _ => by positivity

private lemma cut_sum (k : ℕ) (θ : ι → ℝ) (s : Finset ι) :
    (∑' A, cut k θ s A) = f k θ s := by
  rw [tsum_eq_sum (s := s.powerset) (fun A hA => by simp [cut, hA])]
  exact sum_congr rfl fun A hA => if_pos hA

/- Tannery 定理将极限移入原题的子集求和。 -/
private lemma infinite_formula {θ : ι → ℝ} {t : ℝ} (hθ : HasSum θ t) (k : ℕ) :
    HasSum (summand k θ) (value k t (∑' A, symTerm k θ A)) := by
  have hb := summable_finsetProd_of_summable_nonneg
    (fun i => show 0 ≤ (2 : ℝ) ^ (k / 2) * |θ i| by positivity)
    (hθ.summable.abs.mul_left _)
  have hd := tendsto_tsum_of_dominated_convergence (f := cut k θ)
    hb (cut_limit hθ.summable k) (Eventually.of_forall (cut_bound k θ))
  have hs : Summable (summand k θ) := by
    exact hb.of_norm_bounded fun A =>
      le_of_tendsto (cut_limit hθ.summable k A).norm
        (Eventually.of_forall fun s => cut_bound k θ s A)
  have hsum : Tendsto (fun s : Finset ι => ∑ A ∈ s.powerset, symTerm k θ A)
      atTop (𝓝 (∑' A, symTerm k θ A)) :=
    (sum_sym hθ.summable k).hasSum.comp tendsto_finset_powerset_atTop_atTop
  have hc : Continuous (fun p : ℝ × ℂ => value k p.1 p.2) := by
    by_cases h : k % 2 = 0 <;> simp only [value, h, if_true, if_false] <;> fun_prop
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, θ i) atTop (𝓝 t) := hθ
  have hh := (hc.tendsto _).comp (ht.prodMk_nhds hsum)
  have he : (∑' A, summand k θ A) = value k t (∑' A, symTerm k θ A) := by
    refine tendsto_nhds_unique hd (hh.congr' ?_)
    exact Eventually.of_forall fun s => ((cut_sum k θ s).trans (finite_formula θ s k)).symm
  rw [← he]
  exact hs.hasSum

/- 按子集大小分组。允许把求和上界提高到任意 r ≥ ⌊k/2⌋。 -/
omit [DecidableEq ι] in
private lemma levels (θ : ι → ℝ) (s : Finset ι) (k r : ℕ) (hr : k / 2 ≤ r) :
    (∑ A ∈ s.powerset, symTerm k θ A) =
    ∑ j ∈ range (r + 1), (coeff k j : ℂ) * ∑ A ∈ s.powersetCard j, ∏ i ∈ A, z (θ i) := by
  simp_rw [powersetCard_eq_filter, sum_filter, mul_sum, mul_ite_zero]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_ite_eq, sym_eq]
  split
  · rfl
  · next h =>
    rw [mem_range] at h
    simp [coeff_zero k A.card (by omega)]

omit [DecidableEq ι] in
private lemma first_level (θ : ι → ℝ) (s : Finset ι) :
    (∑ A ∈ s.powersetCard 1, ∏ i ∈ A, z (θ i)) = ∑ i ∈ s, z (θ i) := by
  rw [powersetCard_one, sum_map]
  simp

private lemma next_two (θ : ι → ℝ) (s : Finset ι) (hs : (∑ i ∈ s, θ i) = π) :
    f 4 θ s = ((∑ i ∈ s, z (θ i)) -
      2 * ∑ A ∈ s.powersetCard 2, ∏ i ∈ A, z (θ i)).re ∧
    f 5 θ s = (3 * (∑ i ∈ s, z (θ i)) -
      2 * ∑ A ∈ s.powersetCard 2, ∏ i ∈ A, z (θ i)).im := by
  rw [finite_formula, finite_formula, hs, levels θ s 4 2 (by decide), levels θ s 5 2 (by decide)]
  simp only [sum_range_succ, sum_range_zero, zero_add, powersetCard_zero, first_level,
    sum_singleton, prod_empty, mul_one]
  norm_num [value, coeff, weight, fwdDiff, Function.iterate_succ_apply, exp_pi_mul_I,
    prod_range_succ]
  constructor <;> ring

/- 前四项中只有空集与单点集可能贡献。 -/
omit [DecidableEq ι] in
private lemma short_finite (θ : ι → ℝ) (k : ℕ) (hk : k / 2 ≤ 1) (s : Finset ι) :
    (∑ A ∈ s.powerset, symTerm k θ A) =
      (coeff k 0 : ℂ) + (coeff k 1 : ℂ) * ∑ i ∈ s, z (θ i) := by
  rw [levels θ s k 1 hk]
  simp [sum_range_succ, first_level]

private lemma short_formula {θ : ι → ℝ} {t : ℝ} (hθ : HasSum θ t)
    (k : ℕ) (hk : k / 2 ≤ 1) :
    HasSum (summand k θ) (value k t ((coeff k 0 : ℂ) +
      (coeff k 1 : ℂ) * ∑' i, z (θ i))) := by
  have hz : Tendsto (fun s : Finset ι => ∑ i ∈ s, z (θ i))
      atTop (𝓝 (∑' i, z (θ i))) := (sum_z hθ.summable).hasSum
  have ht : Tendsto (fun s : Finset ι => ∑ A ∈ s.powerset, symTerm k θ A)
      atTop (𝓝 (∑' A, symTerm k θ A)) :=
    (sum_sym hθ.summable k).hasSum.comp tendsto_finset_powerset_atTop_atTop
  have he : (∑' A, symTerm k θ A) = (coeff k 0 : ℂ) +
      (coeff k 1 : ℂ) * ∑' i, z (θ i) := by
    refine tendsto_nhds_unique ht ?_
    simp_rw [short_finite θ k hk]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hz)
  rw [← he]
  exact infinite_formula hθ k

private lemma chord_sq (x : ℝ) : ‖1 - exp (↑(2 * x : ℝ) * I)‖ ^ 2 =
    4 * Real.sin x ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * x) - 2 * Real.cos_two_mul_eq_one_sub x

end
end Trig

open Trig

theorem OMA.solution : type_of% @OMA.S_mo_28124_c2.main := by
  intro ι inst θ
  refine ⟨?_, next_two θ, ?_⟩
  · intro s k
    rw [finite_formula, levels θ s k (k / 2) le_rfl]
  intro t hθ
  refine ⟨cos_prod hθ.summable, fun k => ⟨sum_sym hθ.summable k, infinite_formula hθ k⟩,
    ?_, ?_, ?_⟩
  · have h := short_formula hθ 0 (by decide)
    norm_num [value, coeff, weight, fwdDiff] at h
    exact h
  · have h := short_formula hθ 1 (by decide)
    norm_num [value, coeff, weight, fwdDiff] at h
    exact h
  intro ht
  subst t
  have h₂ := short_formula hθ 2 (by decide)
  have h₃ := short_formula hθ 3 (by decide)
  norm_num [value, coeff, weight, fwdDiff, exp_pi_mul_I] at h₂ h₃
  rw [Complex.re_tsum (sum_z hθ.summable)] at h₂
  simp_rw [z_re] at h₂
  rw [Complex.im_tsum (sum_z hθ.summable)] at h₃
  simp_rw [z_im, tsum_div_const] at h₃
  refine ⟨h₂, ?_, ?_⟩
  · rw [one_div, inv_mul_eq_div]
    exact h₃
  · simp_rw [chord_sq, tsum_mul_left]
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    exact h₂
