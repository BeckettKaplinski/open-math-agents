import OMAStatements.S_mo_325679_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix.Norms.L2Operator
open OMA.S_mo_325679_c2

namespace MO325679

noncomputable section

/- 选一个固定的连续三角密度。只需二阶矩严格为正，无需计算它的值。 -/
private lemma exists_law :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ RegularMarginal ν ∧
      (∀ᵐ x ∂ν, |x| ≤ 1) ∧ 0 < (∫ x, x * x ∂ν) ∧
      ∀ v : ℝ, 0 < v → 0 < ν.real {x | x * x < v / 2} := by
  let g : ℝ → ℝ := fun x => max (1 - |x|) 0
  have hg : Continuous g := by unfold g; fun_prop
  have hgn : ∀ x, 0 ≤ g x := fun _ => le_max_right _ _
  have hzero (x : ℝ) (h : 1 ≤ |x|) : g x = 0 :=
    max_eq_right (sub_nonpos.mpr h)
  have hgK : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro x hx
    exact hzero x (le_of_not_ge (fun h => hx (abs_le.mp h)))
  have hgi : Integrable g volume := hg.integrable_of_hasCompactSupport hgK
  let Z := ∫ x, g x
  have hZ : 0 < Z :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hg hgi hgn (by norm_num [g])
  let f : ℝ → ℝ := fun x => g x / Z
  have hf : Continuous f := hg.div_const _
  have hfn : ∀ x, 0 ≤ f x := fun x => div_nonneg (hgn x) hZ.le
  have hfK : HasCompactSupport f := hgK.comp_left (g := fun y => y / Z) (zero_div _)
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfK
  have hf1 : (∫ x, f x) = 1 := (integral_div Z g).trans (div_self hZ.ne')
  let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfn), hf1,
      ENNReal.ofReal_one]
  refine ⟨ν, hν, ⟨f, hf, hfn, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    simp [f, g]
  · intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ hZ.le
    unfold g
    rw [abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)]
    exact max_le_max (sub_le_sub_left hxy _) le_rfl
  · apply (ae_withDensity_iff hf.measurable.ennreal_ofReal).mpr
    refine Eventually.of_forall fun x hx => le_of_not_gt fun h => hx ?_
    simp [f, hzero x h.le]
  · unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hfn _), smul_eq_mul]
    have hc : Continuous (fun x => f x * (x * x)) := hf.mul (continuous_id.mul continuous_id)
    have hk : HasCompactSupport (fun x => f x * (x * x)) :=
      hfK.mul_right (f' := fun x => x * x)
    apply integral_pos_of_integrable_nonneg_nonzero (x := 1/2) hc
      (hc.integrable_of_hasCompactSupport hk) (fun x => mul_nonneg (hfn x) (mul_self_nonneg x))
    norm_num [f, g, hZ.ne']
  · intro v hv
    apply ENNReal.toReal_pos _ (measure_ne_top ν _)
    rw [Ne, withDensity_apply_eq_zero hf.measurable.ennreal_ofReal]
    apply ne_of_gt
    have hopen : IsOpen {x : ℝ | x * x < v / 2} :=
      isOpen_lt (continuous_id.mul continuous_id) continuous_const
    apply lt_of_lt_of_le ((hf.isOpen_support.inter hopen).measure_pos volume ?_)
    · apply measure_mono
      rintro x ⟨hx, hx'⟩
      exact ⟨(ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hfn x) (Ne.symm hx))).ne', hx'⟩
    · exact ⟨0, by simp [Function.mem_support, f, g, hZ.ne'], by simpa using half_pos hv⟩

private lemma even_law {ν : Measure ℝ} (hν : RegularMarginal ν)
    {s : Set ℝ} (hs : MeasurableSet s) : ν (Neg.neg ⁻¹' s) = ν s := by
  obtain ⟨f, hf, _, heven, _, rfl⟩ := hν
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) hs
    hf.measurable.ennreal_ofReal measurable_neg
  rw [Measure.map_neg_eq_self] at h
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  simpa only [heven] using h.symm

/- 独立均匀符号和一个共享实变量的乘积空间。翻转一个符号使交叉矩消失。 -/
private abbrev Cube (n : ℕ) := Fin n → Bool
private abbrev signs (n : ℕ) : Measure (Cube n) := (PMF.uniformOfFintype (Cube n)).toMeasure

variable {n : ℕ}

private def eps (i : Fin n) (s : Cube n) : ℝ := if s i then 1 else -1

private def flip (i : Fin n) (s : Cube n) : Cube n :=
  fun k => if k = i then !(s k) else s k

private lemma eps_flip (i : Fin n) (s : Cube n) : eps i (flip i s) = -eps i s := by
  cases h : s i <;> simp [eps, flip, h]

private lemma eps_sq (i : Fin n) (s : Cube n) : eps i s * eps i s = 1 := by
  unfold eps
  split <;> norm_num

private lemma cancel_flip (i : Fin n) (F : Cube n → ℝ)
    (hF : ∀ s, F (flip i s) = -F s) : (∫ s, F s ∂signs n) = 0 := by
  have hi : Function.Involutive (flip i) := by
    intro s
    funext k
    by_cases h : k = i <;> simp [flip, h]
  have hs : (∑ s, F s) = 0 := by
    have h := Equiv.sum_comp (hi.toPerm (flip i)) F
    change (∑ s, F (flip i s)) = ∑ s, F s at h
    simp_rw [hF, Finset.sum_neg_distrib] at h
    linarith
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ← Finset.smul_sum, hs, smul_zero]

private def coord (i : Fin n) (w : Cube n × ℝ) := eps i w.1 * w.2

private lemma coord_meas (i : Fin n) : Measurable (coord i) :=
  ((measurable_of_countable (eps i)).comp measurable_fst).mul measurable_snd

private lemma coord_law {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : RegularMarginal ν)
    (i : Fin n) : ((signs n).prod ν).map (coord i) = ν := by
  ext s hs
  rw [Measure.map_apply (coord_meas i) hs, Measure.prod_apply ((coord_meas i) hs)]
  have hsec (b : Cube n) : ν (Prod.mk b ⁻¹' (coord i ⁻¹' s)) = ν s := by
    change ν ((fun x => eps i b * x) ⁻¹' s) = ν s
    cases h : b i
    · simpa [eps, h] using even_law hν hs
    · simp [eps, h]
  simp_rw [hsec]
  simp

private lemma coord_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin n) :
    (∫ w, coord i w ∂(signs n).prod ν) = 0 := by
  unfold coord
  rw [integral_prod_mul (eps i) (fun x : ℝ => x),
    cancel_flip i (eps i) (eps_flip i), zero_mul]

private lemma coord_cov (ν : Measure ℝ) [IsProbabilityMeasure ν] (i j : Fin n) :
    covariance (coord i) (coord j) ((signs n).prod ν) =
      ((∫ x, x * x ∂ν) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  simp only [covariance, coord_mean, sub_zero]
  have he (w : Cube n × ℝ) :
      coord i w * coord j w = (eps i w.1 * eps j w.1) * (w.2 * w.2) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [integral_prod_mul (fun s => eps i s * eps j s) (fun x : ℝ => x * x)]
  by_cases hij : i = j
  · subst j
    simp [eps_sq]
  · have hcross (s : Cube n) : eps i (flip i s) * eps j (flip i s) =
        -(eps i s * eps j s) := by
      rw [eps_flip, neg_mul]
      simp [eps, flip, Ne.symm hij]
    rw [cancel_flip i _ hcross]
    simp [hij]

private lemma coord_bound {ν : Measure ℝ} (hb : ∀ᵐ x ∂ν, |x| ≤ 1) :
    ∀ᵐ w ∂(signs n).prod ν, ∀ i, |coord i w| ≤ 1 := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := signs n)).ae hb] with w hw
  intro i
  change |w.2| ≤ 1 at hw
  cases h : w.1 i <;> simpa [coord, eps, h] using hw

private lemma scalar_inv {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]

/- 每个坐标的平方都等于共享变量的平方，所以标准化二次型除以 n 后的分布与 n 无关。 -/
private lemma quad_eq {v : ℝ} (hv : 0 < v) (w : Cube n × ℝ) :
    quad (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun i => coord i w) =
      (n : ℝ) * (v⁻¹ * (w.2 * w.2)) := by
  have hs (i : Fin n) : coord i w * coord i w = w.2 * w.2 := by
    unfold coord
    rw [mul_mul_mul_comm, eps_sq, one_mul]
  simp [quad, scalar_inv hv, Matrix.one_apply, mul_ite, ite_mul, hs]

private lemma tail_lower (ν : Measure ℝ) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0 < v) :
    ν.real {x | x * x < v / 2} ≤
      ((signs n).prod ν).real {w | (n : ℝ) / 2 ≤
        |quad (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun i => coord i w) - n|} := by
  let B : Set ℝ := {x | x * x < v / 2}
  have hmass : ((signs n).prod ν).real (univ ×ˢ B) = ν.real B := by
    simp [measureReal_def]
  refine hmass.ge.trans (measureReal_mono ?_)
  intro w hw
  have hw' : w.2 * w.2 < v / 2 := hw.2
  have hhalf : v⁻¹ * (w.2 * w.2) ≤ 1 / 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hv]
    linarith
  simp only [mem_ofPred_eq, quad_eq hv]
  refine le_trans ?_ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) n)]

/- 当 t = n/2 且协方差为 v I 时，两个指数尺度都随 n 线性增长。 -/
private lemma rate_eq (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    hwRate (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ((n : ℝ) / 2) =
      (n : ℝ) * min (v ^ 2 / 4) (v / 2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfrob : (∑ i : Fin n, ∑ j : Fin n,
      ((v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2) = (n : ℝ) * (v⁻¹) ^ 2 := by
    simp [Matrix.one_apply, mul_ite, ite_pow]
  rw [hwRate, scalar_inv hv, hfrob, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hv), mul_min_of_nonneg _ _ hn'.le]
  congr 1 <;> field_simp
  ring

private lemma large_dimension {C c d p : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hd : 0 < d) (hp : 0 < p) :
    ∃ n : ℕ, 0 < n ∧ C * Real.exp (-c * ((n : ℝ) * d)) < p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / p / (c * d))
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  have hlt : C / p < Real.exp (c * ((n : ℝ) * d)) := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith [(div_lt_iff₀ (mul_pos hc hd)).mp hn]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hp).mp hlt |>.trans_eq (mul_comm _ _)

end
end MO325679

open MO325679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325679_c2.main) := by
  rintro ⟨C, hC, c, hc, bound⟩
  obtain ⟨ν, hprob, hreg, hb, hv, hp⟩ := exists_law
  let v := ∫ x, x * x ∂ν
  change 0 < v at hv
  have hd : 0 < min (v ^ 2 / 4) (v / 2) := by positivity
  obtain ⟨n, hn, hsmall⟩ := large_dimension hC hc hd (hp v hv)
  have hupper := bound n hn (Cube n × ℝ) ((signs n).prod ν) coord
    (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (Matrix.PosDef.one.smul hv)
    (fun i => (coord_meas i).aemeasurable) (coord_bound hb) (coord_mean ν) (coord_cov ν)
    (fun i => by rw [coord_law hreg i]; exact hreg) ((n : ℝ) / 2) (by positivity)
  rw [rate_eq hn hv] at hupper
  exact (not_lt_of_ge ((tail_lower (n := n) ν hv).trans hupper)) hsmall
