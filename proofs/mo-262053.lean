import OMAStatements.S_mo_262053

open OMA.S_mo_262053
open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.P_mo_262053

lemma ennreal_tsum_pow (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k : ℕ, f k) ^ m = ∑' k : Fin m → ℕ, ∏ j : Fin m, f (k j) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ih, ← ENNReal.tsum_mul_right]
    conv_lhs =>
      arg 1; ext a
      rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod (f := fun (a : ℕ) (i : Fin m → ℕ) => f a * ∏ j, f (i j))]
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
    rw [← e.tsum_eq (fun k : Fin (m + 1) → ℕ => ∏ j, f (k j))]
    refine tsum_congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

lemma ennreal_ofReal_neg_log_one_sub_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ENNReal.ofReal (-Real.log (1 - p) / p) =
      ∑' k : ℕ, ENNReal.ofReal (p ^ k / ((k : ℝ) + 1)) := by
  have habs : |p| < 1 := abs_lt.mpr ⟨by linarith, hp1⟩
  have hlog : HasSum (fun k : ℕ => p ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - p)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hdiv : HasSum (fun k : ℕ => p ^ k / ((k : ℝ) + 1)) (-Real.log (1 - p) / p) := by
    refine (hlog.div_const p).congr_fun fun k => ?_
    rw [pow_succ]
    field_simp
  have hnn : ∀ k : ℕ, 0 ≤ p ^ k / ((k : ℝ) + 1) := fun k =>
    div_nonneg (pow_nonneg hp0.le k) (by positivity)
  rw [← hdiv.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hdiv.summable]

lemma integral_pow_Ioo (s : ℕ) :
    ∫ t : ℝ in Set.Ioo 0 1, t ^ s = 1 / ((s : ℝ) + 1) := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

lemma lintegral_prod_pow_cube (n s : ℕ) :
    ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal (∏ i, x i ^ s) =
      ENNReal.ofReal (1 / ((s : ℝ) + 1) ^ n) := by
  let μ : Fin n → Measure ℝ := fun _ => volume.restrict (Set.Ioo 0 1)
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (Set.pi Set.univ (fun _ => Set.Ioo 0 1)) =
      Measure.pi μ := by
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _ = _
    exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) _
  rw [hmeas]
  have hint_one : Integrable (fun t : ℝ => t ^ s) (volume.restrict (Set.Ioo 0 1)) :=
    ((continuous_pow s).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hint : Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ s) (Measure.pi μ) :=
    Integrable.fintype_prod (fun _ => hint_one)
  have hnn : 0 ≤ᵐ[Measure.pi μ] fun x : Fin n → ℝ => ∏ i, x i ^ s := by
    rw [← hmeas]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)] with x hx
    exact Finset.prod_nonneg fun i _ => pow_nonneg (hx i trivial).1.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (t : ℝ) => t ^ s)]
  simp only [μ, integral_pow_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, inv_pow]

lemma integrand_eq {n m : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ (fun _ => Set.Ioo 0 1)) :
    ENNReal.ofReal ((-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m) =
      ∑' k : Fin m → ℕ,
        ENNReal.ofReal (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) *
        ENNReal.ofReal (∏ i : Fin n, x i ^ (∑ j : Fin m, k j)) := by
  have hp0 : 0 < ∏ i, x i := Finset.prod_pos fun i _ => (hx i trivial).1
  have hp1 : ∏ i, x i < 1 := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ x h0]
    have hrest : ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, x i ≤ 1 :=
      Finset.prod_le_one (fun i _ => (hx i trivial).1.le) (fun i _ => (hx i trivial).2.le)
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, x i :=
      Finset.prod_pos fun i _ => (hx i trivial).1
    nlinarith [(hx ⟨0, hn⟩ trivial).1, (hx ⟨0, hn⟩ trivial).2]
  have hbase_nn : 0 ≤ -Real.log (1 - ∏ i, x i) / ∏ i, x i :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hp0.le
  rw [ENNReal.ofReal_pow hbase_nn, ennreal_ofReal_neg_log_one_sub_div hp0 hp1,
    ennreal_tsum_pow]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => div_nonneg (pow_nonneg hp0.le _) (by positivity)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => div_nonneg zero_le_one (by positivity))]
  congr 1
  rw [show (∏ j : Fin m, (∏ i : Fin n, x i) ^ k j / ((k j : ℝ) + 1)) =
      (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) * (∏ j : Fin m, (∏ i : Fin n, x i) ^ k j) by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow]

lemma measurable_prod_pow (n s : ℕ) :
    Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, x i ^ s)) :=
  ENNReal.measurable_ofReal.comp
    (continuous_finset_prod _ fun i _ => (continuous_pow s).comp (continuous_apply i)).measurable

lemma step1 (n m : ℕ) (hn : 0 < n) :
    K n m = ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ∑' k : Fin m → ℕ,
        ENNReal.ofReal (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) *
        ENNReal.ofReal (∏ i : Fin n, x i ^ (∑ j : Fin m, k j)) := by
  have hcube_meas : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  unfold K
  exact setLIntegral_congr_fun hcube_meas fun x hx => integrand_eq hn hx

lemma step2 (n m : ℕ) :
    (∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ∑' k : Fin m → ℕ,
        ENNReal.ofReal (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) *
        ENNReal.ofReal (∏ i : Fin n, x i ^ (∑ j : Fin m, k j))) =
    ∑' k : Fin m → ℕ,
      ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
        ENNReal.ofReal (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) *
        ENNReal.ofReal (∏ i : Fin n, x i ^ (∑ j : Fin m, k j)) :=
  lintegral_tsum fun k =>
    (measurable_const.mul (measurable_prod_pow n (∑ j : Fin m, k j))).aemeasurable

lemma step3 (n m : ℕ) (k : Fin m → ℕ) :
    (∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal (∏ j : Fin m, (1 / ((k j : ℝ) + 1))) *
      ENNReal.ofReal (∏ i : Fin n, x i ^ (∑ j : Fin m, k j))) =
    ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) / ((∑ j, (k j : ℝ)) + 1) ^ n) := by
  rw [lintegral_const_mul _ (measurable_prod_pow n (∑ j : Fin m, k j)),
    lintegral_prod_pow_cube n (∑ j : Fin m, k j),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => div_nonneg zero_le_one (by positivity))]
  congr 1
  push_cast
  ring

end OMA.P_mo_262053

theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  rw [OMA.P_mo_262053.step1 n m hn, OMA.P_mo_262053.step2 n m]
  exact tsum_congr fun k => OMA.P_mo_262053.step3 n m k
