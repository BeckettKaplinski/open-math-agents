import OMAStatements.S_mo_227711_c2

open OMA.S_mo_227711_c2
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators

private theorem output_inj {n : ℕ} (M : Mat n) (hd : M.det ≠ 0) :
    Function.Injective (output M) := by
  intro v w h
  have heq := (EuclideanSpace.equiv (Fin n) ℝ).symm.injective h
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨u, rfl⟩ := hM
  have he := congrArg (Matrix.mulVec (↑u⁻¹ : Mat n)) heq
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at he
  funext i
  have hi := congrFun he i
  change (if v i then (1 : ℝ) else -1) = (if w i then 1 else -1) at hi
  cases hv : v i <;> cases hw : w i <;> first | rfl | norm_num [hv, hw] at hi

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, Fintype.card_fun]

private theorem entropy_eq {n : ℕ} (M : Mat n) (hi : Function.Injective (output M)) :
    entropy M = n := by
  classical
  have hf (v : Cube n) : (Finset.univ.filter fun w => output M w = output M v) = {v} := by
    ext w
    simp [hi.eq_iff]
  simp only [entropy, hf, Finset.card_singleton, Nat.cast_one, one_div, Real.log_inv,
    neg_neg, Finset.sum_const, Finset.card_univ, cube_card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow]
  have h : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  <;> ring

private theorem gap {n : ℕ} (M : Mat n) (hd : M.det ≠ 0) (hn : 0 < n) :
    (n : ℝ) < gaussianH M - log (cellVolume M) / log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 3.14 < Real.pi := Real.pi_gt_d2
  have he : (2.7 : ℝ) < exp 1 := by
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hprod : (2 : ℝ) ^ 4 < 2 * π * exp 1 := calc
    _ < 2 * (3.14 : ℝ) * 2.7 := by norm_num
    _ ≤ _ := by gcongr
  have hlog : 4 * log 2 < log (2 * π * exp 1) := by
    calc
      4 * log 2 = log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ < _ := Real.log_lt_log (by norm_num) hprod
  rw [gaussianH, cellVolume, Real.log_mul (abs_ne_zero.mpr hd) (by positivity),
    Real.log_pow, ← sub_div, lt_div_iff₀ hl]
  have hh := mul_lt_mul_of_pos_left hlog (show 0 < (n : ℝ) by exact_mod_cast hn)
  linarith

private theorem kernel_pos {n : ℕ} (z : Space n) : 0 < kernel z := Real.exp_pos _

private theorem off_limit {n : ℕ} (z d : Space n) (hd : d ≠ 0) :
    Tendsto (fun t : ℝ => kernel (z + t⁻¹ • d)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hn : Tendsto (fun t : ℝ => ‖z + t⁻¹ • d‖) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp ht) ((b + ‖z‖) / ‖d‖),
      self_mem_nhdsWithin] with t htb htp
    have hs := norm_sub_le (z + t⁻¹ • d) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htp.le)] at hs
    have hh := (div_le_iff₀ (norm_pos_iff.mpr hd)).mp htb
    linarith
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp hn) (max 1 (-2 * b))] with t ht
  have h1 := le_trans (le_max_left 1 (-2 * b)) ht
  have h2 := le_trans (le_max_right 1 (-2 * b)) ht
  nlinarith [mul_nonneg (show 0 ≤ ‖z + t⁻¹ • d‖ by positivity)
    (show 0 ≤ ‖z + t⁻¹ • d‖ - 1 by linarith)]

private theorem log_limit {n : ℕ} (M : Mat n) (hi : Function.Injective (output M))
    (v : Cube n) (z : Space n) :
    Tendsto (fun t => log (mixture M t v z)) (𝓝[>] 0) (𝓝 (log (kernel z))) := by
  classical
  have hh (w : Cube n) : Tendsto (fun t : ℝ => kernel (z + t⁻¹ • (output M v - output M w)))
      (𝓝[>] 0) (𝓝 (if w = v then kernel z else 0)) := by
    by_cases hw : w = v
    · subst w
      simpa using tendsto_const_nhds (x := kernel z)
    · rw [if_neg hw]
      exact off_limit z _ (sub_ne_zero.mpr (fun h => hw (hi h).symm))
  have hs := tendsto_finset_sum Finset.univ (fun w _ => hh w)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  exact hs.log (ne_of_gt (kernel_pos z))

private theorem integral_limit {n : ℕ} (M : Mat n) (hi : Function.Injective (output M))
    (v : Cube n) :
    Tendsto (fun t => ∫ z, log (mixture M t v z) ∂stdGaussian (Space n)) (𝓝[>] 0)
      (𝓝 (∫ z, log (kernel z) ∂stdGaussian (Space n))) := by
  classical
  let μ := stdGaussian (Space n)
  have hm (t : ℝ) (z : Space n) : kernel z ≤ mixture M t v z := by
    have h := Finset.single_le_sum (f := fun w => kernel (z + t⁻¹ • (output M v - output M w)))
      (fun w _ => (kernel_pos _).le) (Finset.mem_univ v)
    simpa [mixture] using h
  have hb (t : ℝ) (z : Space n) : mixture M t v z ≤ (2 : ℝ) ^ n := by
    calc
      mixture M t v z ≤ ∑ _w : Cube n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      _ = _ := by simp [cube_card]
  have hp (t : ℝ) (z : Space n) : 0 < mixture M t v z := (kernel_pos z).trans_le (hm t z)
  have hc (t : ℝ) : Continuous (fun z => mixture M t v z) := by
    unfold mixture kernel
    fun_prop
  have hme (t : ℝ) : AEStronglyMeasurable (fun z => log (mixture M t v z)) μ :=
    ((hc t).measurable.log).aestronglyMeasurable
  have hi₂ : Integrable (fun z : Space n => ‖z‖ ^ 2) μ := by
    exact (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)
  have hbound : Integrable (fun z : Space n => ‖z‖ ^ 2 / 2 + log ((2 : ℝ) ^ n)) μ :=
    (hi₂.div_const _).add (integrable_const _)
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun z : Space n => ‖z‖ ^ 2 / 2 + log ((2 : ℝ) ^ n))
  · exact Eventually.of_forall hme
  · refine Eventually.of_forall fun t => ae_of_all _ fun z => ?_
    have hl := Real.log_le_log (hp t z) (hb t z)
    have hh := Real.log_le_log (kernel_pos z) (hm t z)
    rw [kernel, Real.log_exp] at hh
    have hln : 0 ≤ log ((2 : ℝ) ^ n) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖z‖]
  · exact hbound
  · exact ae_of_all _ (log_limit M hi v)

theorem OMA.solution : type_of% @OMA.S_mo_227711_c2.main := by
  intro n M _ hd
  have hi := output_inj M hd
  rw [entropy_eq M hi]
  refine ⟨rfl, gap M hd, ?_⟩
  have hs := tendsto_finset_sum Finset.univ (fun v _ => integral_limit M hi v)
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have heq (t : ℝ) : smoothH M t - noiseH n t =
      (log ((2 : ℝ) ^ n) -
        (∑ v : Cube n, ∫ z, log (mixture M t v z) ∂stdGaussian (Space n)) / 2 ^ n +
        (∫ z, log (kernel z) ∂stdGaussian (Space n))) / log 2 := by
    unfold smoothH noiseH
    rw [← sub_div]
    congr 1
    ring
  simp_rw [heq]
  have ht := (((tendsto_const_nhds (x := log ((2 : ℝ) ^ n))).sub
    (hs.div_const ((2 : ℝ) ^ n))).add
    (tendsto_const_nhds (x := ∫ z, log (kernel z) ∂stdGaussian (Space n)))).div_const (log 2)
  have hl : log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hv : (log ((2 : ℝ) ^ n) -
      (∑ _v : Cube n, ∫ z, log (kernel z) ∂stdGaussian (Space n)) / 2 ^ n +
      (∫ z, log (kernel z) ∂stdGaussian (Space n))) / log 2 = n := by
    simp only [Finset.sum_const, Finset.card_univ, cube_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ hpow, sub_add_cancel,
      Real.log_pow, mul_div_cancel_right₀ _ hl]
  rwa [hv] at ht
