import OMAStatements.S_mo_209900_c2

open OMA.S_mo_209900_c2 MeasureTheory Filter UnitAddTorus
open scoped Topology InnerProductSpace Real

noncomputable section

namespace OrderedProof

variable {M : Type} [TopologicalSpace M] {F : ℕ → M → ℂ}

private lemma equi_of_uniform (hc : ∀ n, Continuous (F n)) {f : M → ℂ}
    (hu : TendstoUniformly F f atTop) : Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hu _ hδ)
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, dist (F i y) (F i x) < ε :=
    (eventually_all_finset _).2 fun i _ => Metric.continuousAt_iff'.1 (hc i).continuousAt ε hε
  have hf := hu.continuous (Eventually.of_forall hc).frequently
  filter_upwards [hsmall, Metric.continuousAt_iff'.1 (hf.continuousAt (x := x)) _ hδ]
    with y hy hyf i
  rw [dist_comm]
  rcases lt_or_ge i N with hi | hi
  · exact hy i (Finset.mem_range.mpr hi)
  · have hiy := hN i hi y
    rw [dist_comm] at hiy
    linarith [dist_triangle (F i y) (f y) (F i x), dist_triangle (f y) (f x) (F i x), hN i hi x]

variable [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/- 等度连续使同一个邻域适用于所有部分和。依测度收敛保证该邻域中有一点
   使两个充分靠后的部分和都接近极限，由此得到中心点处的 Cauchy 性。 -/
private lemma cauchy_at {u : M → ℂ} (hm : TendstoInMeasure μ F atTop u)
    (he : Equicontinuous F) (x : M) : CauchySeq (fun n => F n x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {y | ∀ n, dist (F n x) (F n y) < δ}
  have hU : U ∈ 𝓝 x := Metric.equicontinuousAt_iff_right.1 (he x) δ hδ
  have hp : 0 < μ.real U := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hU).ne'
    (measure_ne_top μ U)
  let bad (n : ℕ) := {y | δ ≤ dist (F n y) (u y)}
  have ht : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_measureReal_dist.mp hm δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hp)))
  refine ⟨N, fun m hm' n hn' => ?_⟩
  have hsub : ¬ U ⊆ bad m ∪ bad n := by
    intro h
    have hle : μ.real U ≤ μ.real (bad m) + μ.real (bad n) :=
      (measureReal_mono h).trans (measureReal_union_le _ _)
    linarith [hN m hm', hN n hn']
  obtain ⟨y, hy, hbad⟩ := Set.not_subset.mp hsub
  have hmy : dist (F m y) (u y) < δ := lt_of_not_ge fun h => hbad (Or.inl h)
  have hny : dist (F n y) (u y) < δ := lt_of_not_ge fun h => hbad (Or.inr h)
  have hx (i : ℕ) (hi : dist (F i y) (u y) < δ) : dist (F i x) (u y) < δ + δ :=
    (dist_triangle _ _ _).trans_lt (add_lt_add (hy i) hi)
  have hnx := hx n hny
  rw [dist_comm] at hnx
  change dist (F m x) (F n x) < ε
  linarith only [hx m hmy, hnx, dist_triangle (F m x) (u y) (F n x),
    show δ = ε / 4 from rfl]

private lemma ordered (M : Type) [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → M → ℂ)
    (hc : ∀ n, Continuous (φ n)) (hφ : ∀ n, φ n =ᵐ[μ] B n) (u : Lp ℂ 2 μ) :
    Equicontinuous (partialSums B φ u) ↔
      ∃ f : M → ℂ, f =ᵐ[μ] u ∧ TendstoUniformly (partialSums B φ u) f atTop := by
  constructor
  · intro he
    have hL : HasSum (fun i => ⟪B i, u⟫_ℂ • B i) u := by
      simpa only [HilbertBasis.repr_apply_apply] using B.hasSum_repr u
    have hm : TendstoInMeasure μ (partialSums B φ u) atTop u := by
      apply (tendstoInMeasure_of_tendsto_Lp hL.tendsto_sum_nat).congr_left
      intro N
      refine (Lp.coeFn_fun_finsetSum (Finset.range N) (fun i => ⟪B i, u⟫_ℂ • B i)).trans ?_
      have ha (i : ℕ) : ∀ᵐ x ∂μ, (⟪B i, u⟫_ℂ • B i : Lp ℂ 2 μ) x = ⟪B i, u⟫_ℂ * φ i x := by
        filter_upwards [Lp.coeFn_smul ⟪B i, u⟫_ℂ (B i), hφ i] with x hx h
        rw [hx, Pi.smul_apply, smul_eq_mul, h]
      filter_upwards [ae_all_iff.mpr ha] with x hx
      exact Finset.sum_congr rfl (fun i _ => hx i)
    choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchy_at hm he x)
    refine ⟨f, ?_, ?_⟩
    · obtain ⟨s, hs, has⟩ := hm.exists_seq_tendsto_ae
      filter_upwards [has] with x hx
      exact tendsto_nhds_unique ((hf x).comp hs.tendsto_atTop) hx
    · exact UniformFun.tendsto_iff_tendstoUniformly.mp
        ((he.tendsto_uniformFun_iff_pi atTop f).mpr (tendsto_pi_nhds.mpr hf))
  · rintro ⟨f, _, hf⟩
    exact equi_of_uniform (fun _ => continuous_finsetSum _ fun i _ => (hc i).const_mul _) hf

end OrderedProof

namespace TorusProof

private lemma mode_rep (k : Freq) : ⇑(basis k) =ᵐ[vol] mFourier k := by
  rw [basis, coe_mFourierBasis]
  exact coeFn_mFourierLp 2 _

private lemma derivative_rep (j : Fin 3) (k : Freq) :
    ⇑(basisD j k) =ᵐ[vol] modeD j k := by
  unfold basisD
  filter_upwards [Lp.coeFn_smul (symbol j k) (basis k), mode_rep k] with x hx h
  rw [hx, Pi.smul_apply, h, modeD, ContinuousMap.smul_apply]

private lemma mode_zero (k : Freq) : mFourier k (0 : Torus) = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
    Finset.prod_const_one]

private lemma directional (k : Freq) (j : Fin 3) (x : Torus) :
    HasDerivAt (fun t : ℝ => mFourier k (x + Pi.single j (t : UnitAddCircle)))
      (modeD j k x) 0 := by
  have shift (y : Torus) : mFourier k (x + y) = mFourier k x * mFourier k y := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  have axis (t : UnitAddCircle) : mFourier k (Pi.single j t) = fourier (k j) t := by
    change (∏ i, fourier (k i) ((Pi.single j t : Torus) i)) = _
    rw [Finset.prod_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, fourier_eval_zero]
    · simp
  simp_rw [shift, axis]
  have h := (hasDerivAt_fourier 1 (k j) 0).const_mul (mFourier k x)
  rw [AddCircle.coe_zero, fourier_eval_zero, mul_one, Complex.ofReal_one, div_one,
    mul_comm (mFourier k x)] at h
  exact h

private lemma mode_h1 (k : Freq) :
    HasH1Gradient (basis k) (fun j => basisD j k) := by
  intro j l
  simp only [coeff, basisD, inner_smul_right]
  by_cases h : l = k
  · rw [h]
  · rw [basis.orthonormal.2 h, mul_zero, mul_zero]

private lemma orth_h1 (k l : Freq) (h : k ≠ l) :
    ⟪basis k, basis l⟫_ℂ + ∑ j, ⟪basisD j k, basisD j l⟫_ℂ = 0 := by
  simp only [basisD, inner_smul_right, inner_smul_left, basis.orthonormal.2 h,
    mul_zero, Finset.sum_const_zero, add_zero]

private lemma expansion (u : L2T) : HasSum (fun k => coeff u k • basis k) u := by
  simpa only [HilbertBasis.repr_apply_apply, coeff] using basis.hasSum_repr u

private lemma dExpansion (u : L2T) (g : Fin 3 → L2T) (hg : HasH1Gradient u g) (j : Fin 3) :
    HasSum (fun k => coeff u k • basisD j k) (g j) := by
  simpa only [hg j, basisD, smul_smul, mul_comm] using expansion (g j)

private lemma criterion (u : L2T) :
    UniformSum (fun k => coeff u k • mFourier k) u ↔ Summable (fun k => ‖coeff u k‖) := by
  constructor
  · rintro ⟨f, _, hf⟩
    have h : Summable (coeff u) := by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, mode_zero,
        smul_eq_mul, mul_one] using ((ContinuousMap.evalCLM ℂ (0 : Torus)).hasSum hf).summable
    exact h.norm
  · intro h
    have hs : Summable (fun k => coeff u k • (mFourier k : C(Torus, ℂ))) := by
      apply Summable.of_norm
      simpa only [norm_smul, mFourier_norm, mul_one] using h
    obtain ⟨f, hf⟩ := hs
    refine ⟨f, ?_, hf⟩
    have ht := (ContinuousMap.toLp (E := ℂ) 2 vol ℂ).hasSum hf
    have hto (k : Freq) : ContinuousMap.toLp 2 vol ℂ (mFourier k) = basis k := by
      rw [basis, coe_mFourierBasis]
      rfl
    simp only [map_smul, hto] at ht
    rw [← ht.unique (expansion u)]
    exact (ContinuousMap.coeFn_toLp vol f).symm

private lemma dCriterion (u : L2T) (g : Fin 3 → L2T) (hg : HasH1Gradient u g) (j : Fin 3) :
    UniformSum (fun k => coeff u k • modeD j k) (g j) ↔
      Summable (fun k => ‖symbol j k * coeff u k‖) := by
  simpa only [hg j, modeD, smul_smul, mul_comm] using criterion (g j)

/- 每一层有 (n+1)² 个频率 (n+1, a, b)，其中 0 ≤ a,b ≤ n。
   取系数 (n+1)⁻³，其层和构成调和级数，偏导系数的平方层和则为 O((n+1)⁻²)。 -/

private abbrev Block := Σ n : ℕ, Fin (n+1) × Fin (n+1)

private def freq (b : Block) : Freq :=
  ![(b.1 : ℤ) + 1, (b.2.1.val : ℤ), (b.2.2.val : ℤ)]

private lemma freq_inj : Function.Injective freq := by
  rintro ⟨n, a, b⟩ ⟨m, c, d⟩ h
  have h0 := congrFun h 0
  simp [freq] at h0
  subst m
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [freq] at h1 h2
  rw [Fin.ext h1, Fin.ext h2]

private def height (b : Block) : ℝ := b.1 + 1

private lemma height_ge (b : Block) : 1 ≤ height b := by
  unfold height
  simp

private lemma height_pos (b : Block) : 0 < height b := lt_of_lt_of_le zero_lt_one (height_ge b)

private lemma freq_bound (b : Block) (j : Fin 3) :
    ‖(freq b j : ℂ)‖ ≤ height b := by
  have ha := b.2.1.isLt
  have hb := b.2.2.isLt
  fin_cases j <;> simp [freq, height] <;> norm_cast <;> omega

private lemma layers (p : ℕ) :
    Summable (fun b : Block => (height b ^ (p + 2))⁻¹) ↔ 1 < p := by
  have nonneg (b : Block) : 0 ≤ (height b ^ (p + 2))⁻¹ := by
    have := height_pos b
    positivity
  rw [summable_sigma_of_nonneg nonneg, and_iff_right (fun _ => Summable.of_finite),
    ← Real.summable_nat_pow_inv, ← summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 1]
  apply summable_congr
  intro n
  simp only [height, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [pow_add]
  field_simp

private def mass (k : Freq) : ℝ :=
  Function.extend freq (fun b => (height b ^ 3)⁻¹) 0 k

private lemma mass_freq (b : Block) : mass (freq b) = (height b ^ 3)⁻¹ :=
  freq_inj.extend_apply _ _ _

private lemma mass_off {k : Freq} (hk : k ∉ Set.range freq) : mass k = 0 :=
  Function.extend_apply' _ _ k hk

private lemma mass_nonneg (k : Freq) : 0 ≤ mass k := by
  by_cases hk : k ∈ Set.range freq
  · obtain ⟨b, rfl⟩ := hk
    rw [mass_freq]
    have := height_pos b
    positivity
  · rw [mass_off hk]

private lemma mass_diverges : ¬ Summable mass := by
  intro h
  have hs := h.comp_injective freq_inj
  simp only [Function.comp_def, mass_freq] at hs
  exact lt_irrefl 1 ((layers 1).mp hs)

private lemma realize (a : Freq → ℂ) (ha : Summable (fun k => ‖a k‖ ^ 2)) :
    ∃ u : L2T, ∀ k, coeff u k = a k := by
  have h : Memℓp a 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ha
  let v : lp (fun _ : Freq => ℂ) 2 := ⟨a, h⟩
  refine ⟨basis.repr.symm v, fun k => ?_⟩
  rw [coeff, ← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma realize_weighted (w : Freq → ℂ) (C : ℝ)
    (hw : ∀ b, ‖w (freq b)‖ ≤ C * height b) :
    ∃ u : L2T, ∀ k, coeff u k = w k * mass k := by
  apply realize
  refine (freq_inj.summable_iff ?_).mp ?_
  · intro k hk
    simp [mass_off hk]
  · refine Summable.of_nonneg_of_le (fun b => sq_nonneg _)
      ?_ (((layers 2).mpr (by decide)).mul_left (C ^ 2))
    intro b
    simp only [Function.comp_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mass_nonneg _)]
    calc
      _ ≤ (C * height b * mass (freq b)) ^ 2 := by
        gcongr
        · exact mul_nonneg (norm_nonneg _) (mass_nonneg _)
        · exact mass_nonneg _
        · exact hw b
      _ = _ := by
        rw [mass_freq]
        have := height_pos b
        norm_num
        field_simp

private lemma example_h1 :
    ∃ (u : L2T) (g : Fin 3 → L2T), HasH1Gradient u g ∧ ∀ k, coeff u k = mass k := by
  obtain ⟨u, hu⟩ := realize_weighted (fun _ => 1) 1 (by
    intro b
    simpa only [norm_one, one_mul] using height_ge b)
  simp only [one_mul] at hu
  have hd (j : Fin 3) : ∃ v : L2T, ∀ k, coeff v k = symbol j k * mass k := by
    apply realize_weighted _ ‖(2 : ℂ) * π * Complex.I‖
    intro b
    rw [symbol, norm_mul]
    exact mul_le_mul_of_nonneg_left (freq_bound b j) (norm_nonneg _)
  choose g hg using hd
  exact ⟨u, g, fun j k => by rw [hg, hu], hu⟩

private lemma diverge (e : ℕ ≃ Freq) (a : Freq → ℝ) (ha : ∀ k, mass k ≤ a k) :
    Tendsto (fun N => ∑ r ∈ Finset.range N, a (e r)) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun r => (mass_nonneg (e r)).trans (ha (e r)))).mp
  intro hs
  exact mass_diverges (Summable.of_nonneg_of_le mass_nonneg ha (e.summable_iff.mp hs))

private lemma value_diverges (u : L2T) (hu : ∀ k, coeff u k = mass k) (e : ℕ ≃ Freq) :
    Tendsto (fun N => (sums u e N 0).re) atTop atTop := by
  simp only [sums, Complex.re_sum, hu, mode_zero, mul_one, Complex.ofReal_re]
  exact diverge e mass (fun _ => le_rfl)

private lemma grad_diverges (u : L2T) (hu : ∀ k, coeff u k = mass k) (e : ℕ ≃ Freq) :
    Tendsto (fun N => (gradSums u e N 0 0).im) atTop atTop := by
  simp only [gradSums, Complex.im_sum, hu]
  apply diverge e (fun k => ((mass k : ℂ) * modeD 0 k 0).im)
  intro k
  by_cases hk : k ∈ Set.range freq
  · obtain ⟨b, rfl⟩ := hk
    have h : 1 ≤ 2 * π * height b := by
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (height_ge b)
    have hle := le_mul_of_one_le_right (mass_nonneg (freq b)) h
    simpa [modeD, mode_zero, symbol, freq, height, -fourier_apply] using hle
  · simp [mass_off hk]

/- 将频率按层枚举。在一层内部，尚未求完的项的绝对值之和至多为 1/(n+1)。
   各整层在 L² 中的范数之和有限，因而整层的和几乎处处绝对收敛。 -/
private abbrev Slice (n : ℕ) := Fin (n+1) × Fin (n+1)

private def wave (n : ℕ) (a : Slice n) := freq ⟨n, a⟩

private lemma wave_inj (n : ℕ) : Function.Injective (wave n) := by
  intro a b h
  exact sigma_mk_injective (freq_inj h)

private def layer (n : ℕ) : L2T :=
  ∑ a : Slice n, (mass (wave n a) : ℂ) • basis (wave n a)

private def layerFn (n : ℕ) (x : Torus) : ℂ :=
  ∑ a : Slice n, (mass (wave n a) : ℂ) * mFourier (wave n a) x

private lemma layer_coe (n : ℕ) : ⇑(layer n) =ᵐ[vol] layerFn n := by
  have ha (a : Slice n) : ∀ᵐ x ∂vol, ((mass (wave n a) : ℂ) • basis (wave n a) : L2T) x =
      (mass (wave n a) : ℂ) * mFourier (wave n a) x := by
    filter_upwards [Lp.coeFn_smul (mass (wave n a) : ℂ) (basis (wave n a)), mode_rep (wave n a)]
      with x hx h
    rw [hx, Pi.smul_apply, smul_eq_mul, h]
  refine (Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : Slice n => (mass (wave n a) : ℂ) • basis (wave n a))).trans ?_
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun a _ => hx a

private lemma layer_norm (n : ℕ) : ‖layer n‖ = (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hsq : ‖layer n‖ ^ 2 = ∑ a : Slice n, ‖(mass (wave n a) : ℂ)‖ ^ 2 :=
    (basis.orthonormal.comp (wave n) (wave_inj n)).orthogonalFamily.norm_sum
      (fun a => (mass (wave n a) : ℂ)) Finset.univ
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, wave,
    mass_freq, height, Finset.sum_const, Finset.card_univ, Slice, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma layer_limit (u : L2T) (hu : ∀ k, coeff u k = mass k) :
    ∀ᵐ x ∂vol, Tendsto (fun n => ∑ i ∈ Finset.range n, layerFn i x) atTop (𝓝 (u x)) := by
  have hs : Summable (fun n => ‖layer n‖) := by
    simp_rw [layer_norm]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by decide))
  have hexp : HasSum (fun k => (mass k : ℂ) • basis k) u := by
    simpa only [hu] using expansion u
  have hfreq := (freq_inj.hasSum_iff (f := fun k => (mass k : ℂ) • basis k)
    (fun k hk => by simp [mass_off hk])).mpr hexp
  have hl : HasSum layer u := hfreq.sigma fun n => hasSum_fintype _
  have hae := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  rw [hl.tsum_eq] at hae
  filter_upwards [hae, ae_all_iff.mpr layer_coe] with x hx he
  simpa only [he] using hx.tendsto_sum_nat

private def numbering : Freq ≃ ℕ where
  toFun k := Nat.pair (Nat.pair (Equiv.intEquivNat (k 0)) (Equiv.intEquivNat (k 1)))
    (Equiv.intEquivNat (k 2))
  invFun i := ![Equiv.intEquivNat.symm (Nat.unpair (Nat.unpair i).1).1,
    Equiv.intEquivNat.symm (Nat.unpair (Nat.unpair i).1).2,
    Equiv.intEquivNat.symm (Nat.unpair i).2]
  left_inv k := by
    funext j
    fin_cases j <;> simp
  right_inv i := by simp

private def cut (n : ℕ) := ((2 * (n+1)) ^ 2) ^ 2

private lemma cut_mono : StrictMono cut := by
  intro n m h
  unfold cut
  gcongr

private lemma code_position (b : Block) :
    cut b.1 ≤ numbering (freq b) ∧ numbering (freq b) < cut (b.1+1) := by
  have henc (n : ℕ) : Equiv.intEquivNat (n : ℤ) = 2*n := by
    change Equiv.natSumNatEquivNat (Sum.inl n) = _
    rw [Equiv.natSumNatEquivNat_apply]
    rfl
  let d := 2 * (b.1 + 1)
  let a := 2 * b.2.1.val
  let c := 2 * b.2.2.val
  have ha : a ≤ d := Nat.mul_le_mul_left _ b.2.1.isLt.le
  have hc : c ≤ d := Nat.mul_le_mul_left _ b.2.2.isLt.le
  have hcode : numbering (freq b) = Nat.pair (Nat.pair d a) c := by
    change Nat.pair (Nat.pair (Equiv.intEquivNat ((b.1 : ℤ) + 1))
      (Equiv.intEquivNat (b.2.1.val : ℤ))) (Equiv.intEquivNat (b.2.2.val : ℤ)) = _
    rw [← Nat.cast_add_one, henc, henc, henc]
  rw [hcode]
  have lower (i j : ℕ) : i^2 ≤ Nat.pair i j :=
    (Nat.pow_le_pow_left (le_max_left i j) 2).trans
      ((Nat.le_add_right _ _).trans (Nat.max_sq_add_min_le_pair i j))
  refine ⟨(Nat.pow_le_pow_left (lower d a) 2).trans (lower _ c), ?_⟩
  have hl := Nat.pair_lt_max_add_one_sq d a
  rw [max_eq_left ha] at hl
  have ht := Nat.pair_lt_max_add_one_sq (Nat.pair d a) c
  rw [max_eq_left (hc.trans (Nat.left_le_pair d a))] at ht
  apply ht.trans_le
  apply Nat.pow_le_pow_left
  apply hl.trans_le
  apply Nat.pow_le_pow_left
  unfold d
  omega

private lemma sum_cut {A : Type} [AddCommMonoid A] (f : Freq → A)
    (hf : ∀ k ∉ Set.range freq, f k = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (cut n), f (numbering.symm i) =
      ∑ m ∈ Finset.range n, ∑ a : Slice m, f (wave m a) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (numbering ∘ freq) (numbering.injective.comp freq_inj).injOn
    ?_ ?_ ?_
  · intro b hb
    have hlt := Finset.mem_range.mp (Finset.mem_sigma.mp hb).1
    exact Finset.mem_range.mpr ((code_position b).2.trans_le (cut_mono.monotone hlt))
  · intro i hi hi'
    apply hf
    rintro ⟨b, hb⟩
    have hbi : (numbering ∘ freq) b = i := by simp [hb]
    refine hi' ⟨b, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩, hbi⟩
    apply cut_mono.lt_iff_lt.mp
    exact (code_position b).1.trans_lt (by rw [hb, Equiv.apply_symm_apply]; exact Finset.mem_range.mp hi)
  · intro b _
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rfl

private lemma tail_estimate (u : L2T) (hu : ∀ k, coeff u k = mass k) (x : Torus)
    (n N : ℕ) (hn : cut n ≤ N) (hN : N < cut (n+1)) :
    dist (sums u numbering.symm N x) (sums u numbering.symm (cut n) x) ≤
      1 / ((n : ℝ) + 1) := by
  rw [dist_eq_norm, sums, sums, ← Finset.sum_sdiff_eq_sub (Finset.range_mono hn)]
  let a := fun i => mass (numbering.symm i)
  calc
    _ ≤ ∑ i ∈ Finset.range N \ Finset.range (cut n), a i := by
      apply norm_sum_le_of_le
      intro i _
      rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _)]
      exact mul_le_of_le_one_right (mass_nonneg _)
        (((mFourier (numbering.symm i)).norm_coe_le_norm x).trans mFourier_norm.le)
    _ ≤ ∑ i ∈ Finset.range (cut (n+1)) \ Finset.range (cut n), a i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.sdiff_subset_sdiff (Finset.range_mono hN.le) (Finset.Subset.refl _)
      · exact fun i _ _ => mass_nonneg _
    _ = _ := by
      unfold a
      rw [Finset.sum_sdiff_eq_sub (Finset.range_mono (hn.trans hN.le)),
        sum_cut mass (fun _ h => mass_off h), sum_cut mass (fun _ h => mass_off h),
        Finset.sum_range_succ, add_sub_cancel_left]
      simp only [wave, mass_freq, height, Finset.sum_const, Finset.card_univ, Slice,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

private lemma ae_limit (u : L2T) (hu : ∀ k, coeff u k = mass k) :
    ∀ᵐ x ∂vol, Tendsto (fun N => sums u numbering.symm N x) atTop (𝓝 (u x)) := by
  filter_upwards [layer_limit u hu] with x hx
  have hcut : Tendsto (fun n => sums u numbering.symm (cut n) x) atTop (𝓝 (u x)) := by
    have he (n : ℕ) : sums u numbering.symm (cut n) x =
        ∑ m ∈ Finset.range n, layerFn m x := by
      simp only [sums, hu]
      exact sum_cut (fun k => (mass k : ℂ) * mFourier k x)
        (fun k hk => by simp [mass_off hk]) n
    simp_rw [he]
    exact hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hcut _ (half_pos hε)).and
    (hsmall.eventually (gt_mem_nhds (half_pos hε))))
  filter_upwards [eventually_ge_atTop (cut K)] with N hN
  have h : ∃ n, N < cut (n+1) := ⟨N, Nat.lt_succ_self N |>.trans_le (cut_mono.id_le _)⟩
  let n := Nat.find h
  have hupper : N < cut (n+1) := Nat.find_spec h
  have hlow : cut n ≤ N := by
    rcases hn : n with _ | m
    · exact (cut_mono.monotone (Nat.zero_le _)).trans hN
    · exact le_of_not_gt (Nat.find_min h (show m < n by omega))
  have hkn : K ≤ n := Nat.le_of_lt_succ (cut_mono.lt_iff_lt.mp (hN.trans_lt hupper))
  have hdist := tail_estimate u hu x n N hlow hupper
  apply (dist_triangle _ (sums u numbering.symm (cut n) x) _).trans_lt
  exact (add_lt_add (hdist.trans_lt (hK n hkn).2) (hK n hkn).1).trans_eq (add_halves ε)

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_209900_c2.main := by
  refine ⟨OrderedProof.ordered, basis.orthonormal, mode_rep, derivative_rep, mode_h1,
    orth_h1, directional, criterion, dCriterion, ?_⟩
  obtain ⟨u, g, hg, hu⟩ := example_h1
  refine ⟨u, g, hg, expansion u, dExpansion u g hg, ⟨numbering.symm, ae_limit u hu⟩,
    fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hf.tendsto_at 0)
    exact not_tendsto_atTop_of_tendsto_nhds h (value_diverges u hu e)
  · rintro ⟨f, hf⟩
    have h0 := tendsto_pi_nhds.mp (hf.tendsto_at 0) 0
    have h := Complex.continuous_im.continuousAt.tendsto.comp h0
    exact not_tendsto_atTop_of_tendsto_nhds h (grad_diverges u hu e)

end
