import OMAStatements.S_mo_56400_c2

/-! # Proof of `mo-56400-c2` -/

open scoped BigOperators
open MeasureTheory

namespace OMA.P_mo_56400_c2

open OMA.S_mo_56400_c2

/-! ### Part 1: Parent statement verbatim and general `k ≥ 1` full-norm failure -/

private lemma part1 (C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ (∫ _x in (0 : ℝ)..L, (1 : ℝ)) = L ∧
      Real.sqrt L > (C / L) * Real.sqrt L := by
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have hsqrt : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlt : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith

private lemma diam_Ioo_euc1 (L : ℝ) (hL : 0 < L) :
    Metric.diam {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} = L := by
  set K : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L}
  have hdist : ∀ x y : Euc 1, dist x y = |x 0 - y 0| := by
    intro x y
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff]
    refine ⟨L, fun x hx y hy => ?_⟩
    rw [hdist]
    have hx' : 0 < x 0 ∧ x 0 < L := hx
    have hy' : 0 < y 0 ∧ y 0 < L := hy
    rw [abs_le]
    constructor <;> linarith
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hL.le fun x hx y hy => ?_
    rw [hdist]
    have hx' : 0 < x 0 ∧ x 0 < L := hx
    have hy' : 0 < y 0 ∧ y 0 < L := hy
    rw [abs_le]
    constructor <;> linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    let δ := min (ε / 4) (L / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let x : Euc 1 := WithLp.toLp 2 (fun _ => δ)
    let y : Euc 1 := WithLp.toLp 2 (fun _ => L - δ)
    have hx : x ∈ K := by
      show δ ∈ Set.Ioo (0 : ℝ) L
      exact ⟨hδ, by linarith [min_le_right (ε / 4) (L / 4)]⟩
    have hy : y ∈ K := by
      show L - δ ∈ Set.Ioo (0 : ℝ) L
      exact ⟨by linarith [min_le_right (ε / 4) (L / 4)], by linarith⟩
    have hxy : dist x y = L - 2 * δ := by
      rw [hdist]
      change |δ - (L - δ)| = L - 2 * δ
      have hneg : δ - (L - δ) ≤ 0 := by linarith [min_le_right (ε / 4) (L / 4)]
      rw [abs_of_nonpos hneg]; ring
    have hd : dist x y ≤ Metric.diam K := Metric.dist_le_diam_of_mem hbdd hx hy
    linarith [min_le_left (ε / 4) (L / 4)]

private lemma volume_Ioo_euc1 (L : ℝ) (hL : 0 < L) :
    (volume {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L}).toReal = L := by
  set K : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L}
  have hKeq : K = Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => L / 2)) (L / 2) := by
    ext x
    simp only [K, Set.mem_ofPred_eq, Set.mem_Ioo, Metric.mem_ball, EuclideanSpace.dist_eq,
      Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hKeq, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [show ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 by norm_num, hG]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hval : (L / 2) ^ 1 * (Real.sqrt Real.pi ^ 1 / (Real.sqrt Real.pi / 2)) = L := by
    field_simp [hpi.ne']
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ L / 2),
    ENNReal.toReal_ofReal (by positivity)]
  exact hval

private lemma part2 (k : ℕ) (hk : 1 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧
      let K : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L};
      Metric.diam K = L ∧
      sobolevNorm K k (fun _ => 1) = Real.sqrt L ∧
      sobolevSeminorm K 0 (fun _ => 1) = Real.sqrt L ∧
      sobolevNorm K k (fun _ => 1) > (C / L ^ k) * sobolevSeminorm K 0 (fun _ => 1) := by
  let L : ℝ := C + 2
  have hL : 0 < L := by linarith
  refine ⟨L, hL, diam_Ioo_euc1 L hL, ?_, ?_, ?_⟩
  · have hzero : ∀ j : ℕ, 1 ≤ j →
        sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} j (fun _ => 1) = 0 := by
      intro j hj
      unfold sobolevSeminormSq
      have hderiv : ∀ x : Euc 1, iteratedFDeriv ℝ j (fun _ : Euc 1 => (1 : ℝ)) x = 0 := by
        intro x
        rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (1 : ℝ)]
        rfl
      simp [hderiv]
    have h0 : sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} 0 (fun _ => 1) = L := by
      unfold sobolevSeminormSq
      simp only [norm_iteratedFDeriv_zero, norm_one, one_pow, setIntegral_const, smul_eq_mul,
        mul_one]
      rw [Measure.real, volume_Ioo_euc1 L hL]
    unfold sobolevNorm
    have hsum : ∑ j ∈ Finset.range (k + 1),
        sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} j (fun _ => 1) = L := by
      rw [Finset.sum_eq_single 0]
      · exact h0
      · intro j _ hj; exact hzero j (by omega)
      · intro h; simp at h
    rw [hsum]
  · unfold sobolevSeminorm sobolevSeminormSq
    simp only [norm_iteratedFDeriv_zero, norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one]
    rw [Measure.real, volume_Ioo_euc1 L hL]
  · have hzero : ∀ j : ℕ, 1 ≤ j →
        sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} j (fun _ => 1) = 0 := by
      intro j hj
      unfold sobolevSeminormSq
      have hderiv : ∀ x : Euc 1, iteratedFDeriv ℝ j (fun _ : Euc 1 => (1 : ℝ)) x = 0 := fun x => by
        rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (1 : ℝ)]
        rfl
      simp [hderiv]
    have h0 : sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} 0 (fun _ => 1) = L := by
      unfold sobolevSeminormSq
      simp only [norm_iteratedFDeriv_zero, norm_one, one_pow, setIntegral_const, smul_eq_mul,
        mul_one]
      rw [Measure.real, volume_Ioo_euc1 L hL]
    unfold sobolevNorm sobolevSeminorm
    have hsum : ∑ j ∈ Finset.range (k + 1),
        sobolevSeminormSq {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L} j (fun _ => 1) = L := by
      rw [Finset.sum_eq_single 0]
      · exact h0
      · intro j _ hj; exact hzero j (by omega)
      · intro h; simp at h
    rw [hsum, h0]
    have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    have hpow : L ≤ L ^ k := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ k := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) hk
    have hlt : C / L ^ k < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith

/-! ### Part 3: Geometric shape-regularity bound (Ciarlet Theorem 3.1.3) -/

private lemma part3 (d : ℕ) (Ω : Set (Euc d)) (b : Euc d) (B : Euc d ≃L[ℝ] Euc d)
    (y₀ : Euc d) (ρ : ℝ) (_hΩne : Ω.Nonempty) (hΩbdd : Bornology.IsBounded Ω) (hρ : 0 < ρ)
    (hball : Metric.ball y₀ ρ ⊆ (fun x => b + B x) '' Ω) :
    ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ Metric.diam Ω / (2 * ρ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  by_cases hw : w = 0
  · simp [hw]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : Euc d := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwpos.ne']
  suffices h : ‖B.symm u‖ ≤ Metric.diam Ω / (2 * ρ) by
    have heq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwpos.ne']
    conv_lhs => rw [heq]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hwpos.le, mul_comm (Metric.diam Ω / (2 * ρ))]
    exact mul_le_mul_of_nonneg_left h hwpos.le
  have hmul : 2 * ρ * ‖B.symm u‖ ≤ Metric.diam Ω := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hbound : ∀ t : ℝ, 0 < t → t < ρ → 2 * t * ‖B.symm u‖ ≤ Metric.diam Ω := by
      intro t ht htr
      have hp1 : y₀ + t • u ∈ Metric.ball y₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le, hu, mul_one]
        exact htr
      have hp2 : y₀ - t • u ∈ Metric.ball y₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le, hu, mul_one]
        exact htr
      obtain ⟨x₁, hx₁, hfx₁⟩ := hball hp1
      obtain ⟨x₂, hx₂, hfx₂⟩ := hball hp2
      have hsub : B (x₁ - x₂) = (2 * t) • u := by
        rw [map_sub]
        dsimp only at hfx₁ hfx₂
        calc B x₁ - B x₂ = (b + B x₁) - (b + B x₂) := by abel
          _ = (y₀ + t • u) - (y₀ - t • u) := by rw [hfx₁, hfx₂]
          _ = (2 * t) • u := by rw [two_mul, add_smul]; abel
      have hinv : x₁ - x₂ = (2 * t) • B.symm u := by
        have := congrArg B.symm hsub
        simpa [map_smul] using this
      calc 2 * t * ‖B.symm u‖ = ‖(2 * t) • B.symm u‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ = ‖x₁ - x₂‖ := by rw [hinv]
        _ = dist x₁ x₂ := (dist_eq_norm x₁ x₂).symm
        _ ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩbdd hx₁ hx₂
    by_cases hbu : ‖B.symm u‖ = 0
    · rw [hbu, mul_zero]; linarith [Metric.diam_nonneg (s := Ω)]
    have hbupos : 0 < ‖B.symm u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbu)
    let δ := min (ρ / 2) (ε / (4 * ‖B.symm u‖))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have h1 := hbound (ρ - δ) (by linarith [min_le_left (ρ / 2) (ε / (4 * ‖B.symm u‖))]) (by linarith)
    have h2 : 2 * δ * ‖B.symm u‖ ≤ ε / 2 := by
      have := min_le_right (ρ / 2) (ε / (4 * ‖B.symm u‖))
      have hmul' := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * ‖B.symm u‖)
      have hsimp : ε / (4 * ‖B.symm u‖) * (2 * ‖B.symm u‖) = ε / 2 := by
        field_simp [hbupos.ne']; ring
      linarith
    linarith
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mpr (by linarith)

/-! ### Part 4: Reference-domain and affine-equivalent inverse estimates -/

private lemma norm_compContinuousLinearMap_le {d j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Euc d) ℝ)
    (L : Euc d →L[ℝ] Euc d) :
    ‖M.compContinuousLinearMap (fun _ => L)‖ ≤ ‖L‖ ^ j * ‖M‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  calc ‖(M.compContinuousLinearMap (fun _ => L)) m‖
      = ‖M (fun i => L (m i))‖ := rfl
    _ ≤ ‖M‖ * ∏ i : Fin j, ‖L (m i)‖ := M.le_opNorm _
    _ ≤ ‖M‖ * ∏ i : Fin j, (‖L‖ * ‖m i‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg M)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => L.le_opNorm (m i))
    _ = ‖M‖ * ((∏ _i : Fin j, ‖L‖) * ∏ i : Fin j, ‖m i‖) := by rw [Finset.prod_mul_distrib]
    _ = ‖L‖ ^ j * ‖M‖ * ∏ i : Fin j, ‖m i‖ := by
        simp [Finset.prod_const]; ring

private lemma iteratedFDeriv_comp_affine {d k j : ℕ} (hjk : j ≤ k)
    (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) {v : Euc d → ℝ}
    (hv : ContDiff ℝ (k : ℕ) (fun x => v (b + B x))) (y : Euc d) :
    iteratedFDeriv ℝ j v y =
      (iteratedFDeriv ℝ j (fun x => v (b + B x)) (B.symm (y - b))).compContinuousLinearMap
        (fun _ => (B.symm : Euc d →L[ℝ] Euc d)) := by
  let vhat : Euc d → ℝ := fun x => v (b + B x)
  have hveq : v = (fun z => vhat (z + (-B.symm b))) ∘ (B.symm : Euc d →L[ℝ] Euc d) := by
    ext z
    show v z = v (b + B (B.symm z + (-B.symm b)))
    rw [map_add, map_neg, B.apply_symm_apply, B.apply_symm_apply]
    congr 1; abel
  have hcd_shift : ContDiff ℝ (k : ℕ) (fun z => vhat (z + (-B.symm b))) :=
    hv.comp (contDiff_id.add contDiff_const)
  conv_lhs => rw [hveq]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (B.symm : Euc d →L[ℝ] Euc d) hcd_shift y
    (by exact_mod_cast hjk)]
  rw [iteratedFDeriv_comp_add_right]
  have harg : (B.symm : Euc d →L[ℝ] Euc d) y + -B.symm b = B.symm (y - b) := by
    change B.symm y + -B.symm b = B.symm (y - b)
    rw [map_sub]
    abel
  rw [harg]

private lemma norm_toLp_sq {d : ℕ} {Ω : Set (Euc d)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Euc d → F}
    (hmem : MemLp g 2 (volume.restrict Ω))
    (hint : IntegrableOn (fun x => ‖g x‖ ^ 2) Ω volume) :
    ‖hmem.toLp g‖ ^ 2 = ∫ x in Ω, ‖g x‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hnn : 0 ≤ ∫ x in Ω, ‖g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h1 : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(volume.restrict Ω)) =
      ENNReal.ofReal (∫ x in Ω, ‖g x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hnn]

private lemma reference_inverse_bound {d : ℕ} {Ω : Set (Euc d)} {k : ℕ}
    {P : Submodule ℝ (Euc d → ℝ)} (hP : IsAdmissibleRefSpace Ω k P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v ∈ P,
        (∀ j ≤ k, sobolevSeminorm Ω j v ≤ C * sobolevSeminorm Ω 0 v) ∧
        sobolevNorm Ω k v ≤ C * sobolevSeminorm Ω 0 v := by
  obtain ⟨hopen, _hbdd, hfin, hcd, hint, hdet⟩ := hP
  have : FiniteDimensional ℝ P := hfin
  let μ : Measure (Euc d) := volume.restrict Ω
  have hmem0 : ∀ v : P, MemLp v.val 2 μ := by
    intro v
    have hcont : Continuous v.val := (hcd v.val v.property).continuous
    have hi : IntegrableOn (fun x => ‖v.val x‖ ^ 2) Ω volume := by
      have := hint v.val v.property 0 (Nat.zero_le k)
      simpa [norm_iteratedFDeriv_zero] using this
    exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hi
  let L0 : P →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v => (hmem0 v).toLp v.val
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hmem0 (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem0 u).toLp u.val) ((hmem0 v).toLp v.val),
          (hmem0 u).coeFn_toLp, (hmem0 v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [(hmem0 (c • v)).coeFn_toLp, Lp.coeFn_smul c ((hmem0 v).toLp v.val),
          (hmem0 v).coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; rfl }
  have hL0_inj : Function.Injective L0 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hae : v.val =ᵐ[μ] 0 := by
      filter_upwards [(hmem0 v).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [← hx, show (hmem0 v).toLp v.val = L0 v from rfl, hv, hz]
    have hcont : Continuous v.val := (hcd v.val v.property).continuous
    have hvan : ∀ x ∈ Ω, v.val x = 0 := by
      intro x hx
      by_contra hne
      have hopen_ne : IsOpen (Ω ∩ {z | v.val z ≠ 0}) :=
        hopen.inter (isOpen_ne.preimage hcont)
      have hpos : 0 < volume (Ω ∩ {z | v.val z ≠ 0}) :=
        hopen_ne.measure_pos volume ⟨x, hx, hne⟩
      have hzero : volume ({z | ¬ v.val z = 0} ∩ Ω) = 0 := by
        have h1 : μ {z | ¬ v.val z = 0} = 0 := ae_iff.mp hae
        simpa [μ, Measure.restrict_apply' hopen.measurableSet] using h1
      have hsub : Ω ∩ {z | v.val z ≠ 0} ⊆ {z | ¬ v.val z = 0} ∩ Ω :=
        fun z hz => ⟨hz.2, hz.1⟩
      exact hpos.ne' (measure_mono_null hsub hzero)
    exact Subtype.ext (hdet v.val v.property hvan)
  have hnorm0 : ∀ v : P, ‖L0 v‖ = sobolevSeminorm Ω 0 v.val := by
    intro v
    have hi : IntegrableOn (fun x => ‖v.val x‖ ^ 2) Ω volume := by
      have := hint v.val v.property 0 (Nat.zero_le k)
      simpa [norm_iteratedFDeriv_zero] using this
    have hsq : ‖L0 v‖ ^ 2 = sobolevSeminormSq Ω 0 v.val := by
      rw [show L0 v = (hmem0 v).toLp v.val from rfl, norm_toLp_sq (hmem0 v) hi]
      simp [sobolevSeminormSq, norm_iteratedFDeriv_zero]
    unfold sobolevSeminorm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hCj : ∀ j : ℕ, j ≤ k →
      ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ v ∈ P, sobolevSeminorm Ω j v ≤ Cj * sobolevSeminorm Ω 0 v := by
    intro j hj
    have hmemj : ∀ v : P, MemLp (iteratedFDeriv ℝ j v.val) 2 μ := by
      intro v
      have hcont : Continuous (iteratedFDeriv ℝ j v.val) :=
        (hcd v.val v.property).continuous_iteratedFDeriv (by exact_mod_cast hj)
      exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
        (hint v.val v.property j hj)
    let Lj : P →ₗ[ℝ] Lp (ContinuousMultilinearMap ℝ (fun _ : Fin j => Euc d) ℝ) 2 μ :=
      { toFun := fun v => (hmemj v).toLp (iteratedFDeriv ℝ j v.val)
        map_add' := fun u v => by
          apply Lp.ext
          filter_upwards [(hmemj (u + v)).coeFn_toLp,
            Lp.coeFn_add ((hmemj u).toLp (iteratedFDeriv ℝ j u.val))
              ((hmemj v).toLp (iteratedFDeriv ℝ j v.val)),
            (hmemj u).coeFn_toLp, (hmemj v).coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]
          exact iteratedFDeriv_add_apply
            ((hcd u.val u.property).contDiffAt.of_le (by exact_mod_cast hj))
            ((hcd v.val v.property).contDiffAt.of_le (by exact_mod_cast hj))
        map_smul' := fun c v => by
          apply Lp.ext
          filter_upwards [(hmemj (c • v)).coeFn_toLp,
            Lp.coeFn_smul c ((hmemj v).toLp (iteratedFDeriv ℝ j v.val)),
            (hmemj v).coeFn_toLp] with x h1 h2 h3
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
          exact iteratedFDeriv_const_smul_apply
            ((hcd v.val v.property).contDiffAt.of_le (by exact_mod_cast hj)) }
    let e := LinearEquiv.ofInjective L0 hL0_inj
    have : FiniteDimensional ℝ (LinearMap.range L0) := Module.Finite.range L0
    let T : LinearMap.range L0 →ₗ[ℝ]
        Lp (ContinuousMultilinearMap ℝ (fun _ : Fin j => Euc d) ℝ) 2 μ :=
      Lj.comp e.symm.toLinearMap
    let Tc := T.toContinuousLinearMap
    refine ⟨‖Tc‖, norm_nonneg Tc, fun v hv => ?_⟩
    let vp : P := ⟨v, hv⟩
    have hnormj : ‖Lj vp‖ = sobolevSeminorm Ω j v := by
      have hsq : ‖Lj vp‖ ^ 2 = sobolevSeminormSq Ω j v := by
        rw [show Lj vp = (hmemj vp).toLp (iteratedFDeriv ℝ j vp.val) from rfl,
          norm_toLp_sq (hmemj vp) (hint v hv j hj)]
        rfl
      unfold sobolevSeminorm
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have happ : Tc ⟨L0 vp, ⟨vp, rfl⟩⟩ = Lj vp := by
      change Lj (e.symm (e vp)) = Lj vp
      simp
    calc sobolevSeminorm Ω j v = ‖Lj vp‖ := hnormj.symm
      _ = ‖Tc ⟨L0 vp, ⟨vp, rfl⟩⟩‖ := by rw [happ]
      _ ≤ ‖Tc‖ * ‖(⟨L0 vp, ⟨vp, rfl⟩⟩ : LinearMap.range L0)‖ := Tc.le_opNorm _
      _ = ‖Tc‖ * sobolevSeminorm Ω 0 v := by rw [show ‖(⟨L0 vp, ⟨vp, rfl⟩⟩ : LinearMap.range L0)‖ = ‖L0 vp‖ from rfl, hnorm0 vp]
  choose Cj hCj_nn hCj_le using hCj
  let C : ℝ := Real.sqrt (∑ j : Fin (k + 1), (Cj j.val (Nat.lt_succ_iff.mp j.isLt)) ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun v hv => ?_⟩
  have hnorm_le : sobolevNorm Ω k v ≤ C * sobolevSeminorm Ω 0 v := by
    have hsq : ∑ j ∈ Finset.range (k + 1), sobolevSeminormSq Ω j v ≤
        (∑ j : Fin (k + 1), (Cj j.val (Nat.lt_succ_iff.mp j.isLt)) ^ 2) *
          sobolevSeminormSq Ω 0 v := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := Nat.lt_succ_iff.mp j.isLt
      have h1 := hCj_le j.val hj v hv
      have hnnj : 0 ≤ sobolevSeminormSq Ω j.val v :=
        setIntegral_nonneg hopen.measurableSet (fun _ _ => sq_nonneg _)
      have hnn0 : 0 ≤ sobolevSeminormSq Ω 0 v :=
        setIntegral_nonneg hopen.measurableSet (fun _ _ => sq_nonneg _)
      have hsq1 : (sobolevSeminorm Ω j.val v) ^ 2 ≤
          (Cj j.val hj * sobolevSeminorm Ω 0 v) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      unfold sobolevSeminorm at hsq1
      rw [Real.sq_sqrt hnnj, mul_pow, Real.sq_sqrt hnn0] at hsq1
      exact hsq1
    unfold sobolevNorm sobolevSeminorm
    calc Real.sqrt (∑ j ∈ Finset.range (k + 1), sobolevSeminormSq Ω j v)
        ≤ Real.sqrt ((∑ j : Fin (k + 1), (Cj j.val (Nat.lt_succ_iff.mp j.isLt)) ^ 2) *
            sobolevSeminormSq Ω 0 v) := Real.sqrt_le_sqrt hsq
      _ = C * Real.sqrt (sobolevSeminormSq Ω 0 v) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  refine ⟨fun j hj => ?_, hnorm_le⟩
  calc sobolevSeminorm Ω j v
      ≤ sobolevNorm Ω k v := by
        unfold sobolevSeminorm sobolevNorm
        refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum (f := fun i => sobolevSeminormSq Ω i v)
          (fun i _ => setIntegral_nonneg hopen.measurableSet (fun _ _ => sq_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    _ ≤ C * sobolevSeminorm Ω 0 v := hnorm_le

private lemma affine_scaling_le {d k j : ℕ} (hjk : j ≤ k)
    {Ω : Set (Euc d)} (hΩmeas : MeasurableSet Ω)
    (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) {v : Euc d → ℝ}
    (hvhat : ContDiff ℝ (k : ℕ) (fun x => v (b + B x)))
    (hintj : IntegrableOn (fun x => ‖iteratedFDeriv ℝ j (fun x => v (b + B x)) x‖ ^ 2) Ω volume) :
    let K := (fun x => b + B x) '' Ω;
    sobolevSeminormSq K j v ≤
      |(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ (2 * j) *
        sobolevSeminormSq Ω j (fun x => v (b + B x)) := by
  let f : Euc d → Euc d := fun x => b + B x
  have hf_deriv : ∀ x ∈ Ω, HasFDerivWithinAt f (B : Euc d →L[ℝ] Euc d) Ω x := by
    intro x _
    exact (B.hasFDerivAt.const_add b).hasFDerivWithinAt
  have hf_inj : Set.InjOn f Ω := fun x₁ _ x₂ _ h => B.injective (add_left_cancel h)
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩmeas
    hf_deriv hf_inj (fun y => ‖iteratedFDeriv ℝ j v y‖ ^ 2)
  change ∫ y in f '' Ω, ‖iteratedFDeriv ℝ j v y‖ ^ 2 ≤ _
  rw [hchg]
  simp only [smul_eq_mul]
  have hpt : ∀ x : Euc d,
      ‖iteratedFDeriv ℝ j v (f x)‖ ^ 2 ≤
        ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ (2 * j) *
          ‖iteratedFDeriv ℝ j (fun z => v (b + B z)) x‖ ^ 2 := by
    intro x
    have hcomp := iteratedFDeriv_comp_affine hjk b B hvhat (f x)
    have harg : B.symm (f x - b) = x := by
      simp [f]
    rw [harg] at hcomp
    rw [hcomp]
    have hle := norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (fun z => v (b + B z)) x) (B.symm : Euc d →L[ℝ] Euc d)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, ← pow_mul, mul_comm j 2] at hsq
    exact hsq
  have hcdv : ContDiff ℝ (k : ℕ) v := by
    have hveq : v = (fun z => v (b + B z)) ∘ (fun y => B.symm (y - b)) := by
      ext y; simp
    rw [hveq]
    exact hvhat.comp (B.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hint_lhs : IntegrableOn (fun x => ‖iteratedFDeriv ℝ j v (f x)‖ ^ 2) Ω volume := by
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j v (f x)‖ ^ 2) :=
      (((hcdv.continuous_iteratedFDeriv (by exact_mod_cast hjk)).comp
        (continuous_const.add B.continuous)).norm).pow 2
    exact (hintj.const_mul (‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ (2 * j))).mono'
      hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt x)
  rw [integral_const_mul]
  have hle_int : ∫ x in Ω, ‖iteratedFDeriv ℝ j v (f x)‖ ^ 2 ≤
      ∫ x in Ω, ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ (2 * j) *
        ‖iteratedFDeriv ℝ j (fun z => v (b + B z)) x‖ ^ 2 :=
    setIntegral_mono_on hint_lhs (hintj.const_mul _) hΩmeas (fun x _ => hpt x)
  rw [integral_const_mul] at hle_int
  unfold sobolevSeminormSq
  have hmul := mul_le_mul_of_nonneg_left hle_int (abs_nonneg (B : Euc d →L[ℝ] Euc d).det)
  linarith

private lemma affine_scaling_zero {d : ℕ} {Ω : Set (Euc d)} (hΩmeas : MeasurableSet Ω)
    (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) (v : Euc d → ℝ) :
    let K := (fun x => b + B x) '' Ω;
    sobolevSeminormSq K 0 v =
      |(B : Euc d →L[ℝ] Euc d).det| * sobolevSeminormSq Ω 0 (fun x => v (b + B x)) := by
  let f : Euc d → Euc d := fun x => b + B x
  have hf_deriv : ∀ x ∈ Ω, HasFDerivWithinAt f (B : Euc d →L[ℝ] Euc d) Ω x := fun x _ =>
    (B.hasFDerivAt.const_add b).hasFDerivWithinAt
  have hf_inj : Set.InjOn f Ω := fun x₁ _ x₂ _ h => B.injective (add_left_cancel h)
  unfold sobolevSeminormSq
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩmeas
    hf_deriv hf_inj (fun y => ‖iteratedFDeriv ℝ 0 v y‖ ^ 2)
  change ∫ y in f '' Ω, ‖iteratedFDeriv ℝ 0 v y‖ ^ 2 = _
  rw [hchg]
  simp only [smul_eq_mul, norm_iteratedFDeriv_zero, integral_const_mul]
  rfl

private lemma part4 (d : ℕ) (Ω : Set (Euc d)) (k : ℕ) (P : Submodule ℝ (Euc d → ℝ))
    (hP : IsAdmissibleRefSpace Ω k P) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ v ∈ P,
        (∀ j ≤ k, sobolevSeminorm Ω j v ≤ C * sobolevSeminorm Ω 0 v) ∧
        sobolevNorm Ω k v ≤ C * sobolevSeminorm Ω 0 v) ∧
      (∀ (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) (v : Euc d → ℝ),
        let K := (fun x => b + B x) '' Ω;
        (fun x => v (b + B x)) ∈ P →
        (∀ j ≤ k,
          sobolevSeminorm K j v ≤
            C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j * sobolevSeminorm K 0 v) ∧
        (∀ γ : ℝ, 0 ≤ γ → 0 < Metric.diam K →
          ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ γ / Metric.diam K →
          sobolevSeminorm K k v ≤
            (C * γ ^ k) / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ∧
        (∀ (y₀ : Euc d) (ρ σ : ℝ), 0 < ρ → 0 ≤ σ → 0 < Metric.diam K →
          Metric.ball y₀ ρ ⊆ K → Metric.diam K ≤ σ * (2 * ρ) →
          sobolevSeminorm K k v ≤
            C * (Metric.diam Ω * σ) ^ k / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ∧
        (∀ (γ D : ℝ), 0 ≤ γ → 0 < D → 0 < Metric.diam K → Metric.diam K ≤ D →
          ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ γ / Metric.diam K →
          sobolevNorm K k v ≤
            (C * Real.sqrt (∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2)) /
              (Metric.diam K) ^ k * sobolevSeminorm K 0 v)) := by
  obtain ⟨C, hCnn, href⟩ := reference_inverse_bound hP
  obtain ⟨hopen, hbdd, _hfin, hcd, hint, _hdet⟩ := hP
  refine ⟨C, hCnn, href, fun b B v hvhat => ?_⟩
  set K := (fun x => b + B x) '' Ω
  set vhat : Euc d → ℝ := fun x => v (b + B x)
  have hsemi : ∀ j ≤ k,
      sobolevSeminorm K j v ≤ C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j * sobolevSeminorm K 0 v := by
    intro j hj
    have hsc := affine_scaling_le hj hopen.measurableSet b B (hcd vhat hvhat) (hint vhat hvhat j hj)
    have h0 := affine_scaling_zero hopen.measurableSet b B v
    have hdet_nn : 0 ≤ |(B : Euc d →L[ℝ] Euc d).det| := abs_nonneg _
    have hB_nn : 0 ≤ ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j := pow_nonneg (norm_nonneg _) j
    have hsqrt_le : sobolevSeminorm K j v ≤
        Real.sqrt |(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j *
          sobolevSeminorm Ω j vhat := by
      unfold sobolevSeminorm
      calc Real.sqrt (sobolevSeminormSq K j v)
          ≤ Real.sqrt (|(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ (2 * j) *
              sobolevSeminormSq Ω j vhat) := Real.sqrt_le_sqrt hsc
        _ = Real.sqrt (|(B : Euc d →L[ℝ] Euc d).det| * (‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j) ^ 2) *
              Real.sqrt (sobolevSeminormSq Ω j vhat) := by
            rw [Real.sqrt_mul (mul_nonneg hdet_nn (pow_nonneg (norm_nonneg _) _))]
            congr 2
            rw [show 2 * j = j * 2 by omega, pow_mul]
        _ = Real.sqrt |(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j *
              Real.sqrt (sobolevSeminormSq Ω j vhat) := by
            rw [Real.sqrt_mul hdet_nn, Real.sqrt_sq hB_nn]
    have hsqrt0 : sobolevSeminorm K 0 v =
        Real.sqrt |(B : Euc d →L[ℝ] Euc d).det| * sobolevSeminorm Ω 0 vhat := by
      unfold sobolevSeminorm
      rw [h0, Real.sqrt_mul hdet_nn]
    calc sobolevSeminorm K j v
        ≤ Real.sqrt |(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j *
            sobolevSeminorm Ω j vhat := hsqrt_le
      _ ≤ Real.sqrt |(B : Euc d →L[ℝ] Euc d).det| * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j *
            (C * sobolevSeminorm Ω 0 vhat) :=
          mul_le_mul_of_nonneg_left ((href vhat hvhat).1 j hj)
            (mul_nonneg (Real.sqrt_nonneg _) hB_nn)
      _ = C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j * sobolevSeminorm K 0 v := by
          rw [hsqrt0]; ring
  have hshape : ∀ γ : ℝ, 0 ≤ γ → 0 < Metric.diam K →
      ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ γ / Metric.diam K →
      sobolevSeminorm K k v ≤ (C * γ ^ k) / (Metric.diam K) ^ k * sobolevSeminorm K 0 v := by
    intro γ hγ hd hB
    have hpow : ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ k ≤ (γ / Metric.diam K) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hB k
    rw [div_pow] at hpow
    calc sobolevSeminorm K k v
        ≤ C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ k * sobolevSeminorm K 0 v := hsemi k le_rfl
      _ ≤ C * (γ ^ k / (Metric.diam K) ^ k) * sobolevSeminorm K 0 v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCnn) (Real.sqrt_nonneg _)
      _ = (C * γ ^ k) / (Metric.diam K) ^ k * sobolevSeminorm K 0 v := by ring
  refine ⟨hsemi, hshape, ?_, ?_⟩
  · intro y₀ ρ σ hρ hσ hd hball hreg
    have hΩne : Ω.Nonempty := by
      have hy : y₀ ∈ (fun x => b + B x) '' Ω := hball (Metric.mem_ball_self hρ)
      obtain ⟨x, hx, _⟩ := hy
      exact ⟨x, hx⟩
    have hB1 := part3 d Ω b B y₀ ρ hΩne hbdd hρ hball
    have hB2 : ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ (Metric.diam Ω * σ) / Metric.diam K := by
      calc ‖(B.symm : Euc d →L[ℝ] Euc d)‖
          ≤ Metric.diam Ω / (2 * ρ) := hB1
        _ ≤ (Metric.diam Ω * σ) / Metric.diam K := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ) hd]
            nlinarith [Metric.diam_nonneg (s := Ω)]
    exact hshape (Metric.diam Ω * σ) (mul_nonneg Metric.diam_nonneg hσ) hd hB2
  · intro γ D hγ hD hd hdD hB
    have hsq_sum : ∑ j ∈ Finset.range (k + 1), sobolevSeminormSq K j v ≤
        (∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2) *
          (C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj_le : sobolevSeminorm K j v ≤
          (γ ^ j * D ^ (k - j)) * (C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) := by
        have hpowB : ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j ≤ γ ^ j / (Metric.diam K) ^ j := by
          rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hB j
        have hpowD : (Metric.diam K) ^ (k - j) ≤ D ^ (k - j) :=
          pow_le_pow_left₀ hd.le hdD (k - j)
        have hfrac : γ ^ j / (Metric.diam K) ^ j ≤
            (γ ^ j * D ^ (k - j)) / (Metric.diam K) ^ k := by
          have hk_eq : (Metric.diam K) ^ k = (Metric.diam K) ^ j * (Metric.diam K) ^ (k - j) := by
            rw [← pow_add, show j + (k - j) = k by omega]
          rw [hk_eq]
          have hposj : 0 < (Metric.diam K) ^ j := pow_pos hd j
          have hposkj : 0 < (Metric.diam K) ^ (k - j) := pow_pos hd (k - j)
          rw [div_le_div_iff₀ hposj (mul_pos hposj hposkj)]
          have h1 := mul_le_mul_of_nonneg_left hpowD (mul_nonneg (pow_nonneg hγ j) hposj.le)
          linarith
        calc sobolevSeminorm K j v
            ≤ C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j * sobolevSeminorm K 0 v := hsemi j hjk
          _ ≤ C * ((γ ^ j * D ^ (k - j)) / (Metric.diam K) ^ k) * sobolevSeminorm K 0 v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_trans hpowB hfrac) hCnn) (Real.sqrt_nonneg _)
          _ = (γ ^ j * D ^ (k - j)) * (C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) := by
              ring
      have hKopen : IsOpen K := by
        have hKeq : K = (Homeomorph.addLeft b) '' (B.toHomeomorph '' Ω) := by
          ext y; simp [K, Set.mem_image, eq_neg_add_iff_add_eq]
        rw [hKeq]
        exact (Homeomorph.addLeft b).isOpenMap _ (B.toHomeomorph.isOpenMap Ω hopen)
      have hnnj : 0 ≤ sobolevSeminormSq K j v :=
        setIntegral_nonneg hKopen.measurableSet (fun _ _ => sq_nonneg _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj_le 2
      unfold sobolevSeminorm at hsq
      rw [Real.sq_sqrt hnnj, mul_pow] at hsq
      exact hsq
    unfold sobolevNorm
    calc Real.sqrt (∑ j ∈ Finset.range (k + 1), sobolevSeminormSq K j v)
        ≤ Real.sqrt ((∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2) *
            (C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ^ 2) := Real.sqrt_le_sqrt hsq_sum
      _ = Real.sqrt (∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2) *
            (C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sqrt_sq (mul_nonneg (div_nonneg hCnn (pow_nonneg hd.le k))
              (by unfold sobolevSeminorm; exact Real.sqrt_nonneg _))]
      _ = (C * Real.sqrt (∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2)) /
            (Metric.diam K) ^ k * sobolevSeminorm K 0 v := by ring

/-! ### Part 5: Exact isotropic scaling -/

private lemma diam_affine_smul {d : ℕ} (Ω : Set (Euc d)) (b : Euc d) (h : ℝ) (hh : 0 < h) :
    Metric.diam ((fun x => b + h • x) '' Ω) = h * Metric.diam Ω := by
  let f : Euc d → Euc d := fun x => b + h • x
  have hdist : ∀ x y : Euc d, dist (f x) (f y) = h * dist x y := by
    intro x y
    simp only [f, dist_eq_norm]
    have : (b + h • x) - (b + h • y) = h • (x - y) := by rw [smul_sub]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hh.le]
  by_cases hbdd : Bornology.IsBounded Ω
  · have hbddK : Bornology.IsBounded (f '' Ω) := by
      rw [Metric.isBounded_iff] at hbdd ⊢
      obtain ⟨C, hC⟩ := hbdd
      refine ⟨h * C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hdist]
      exact mul_le_mul_of_nonneg_left (hC hx hy) hh.le
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hh.le (Metric.diam_nonneg (s := Ω))) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hdist]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hx hy) hh.le
    · have hle : Metric.diam Ω ≤ h⁻¹ * Metric.diam (f '' Ω) := by
        refine Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hh.le) Metric.diam_nonneg)
          fun x hx y hy => ?_
        have hxy : h * dist x y ≤ Metric.diam (f '' Ω) := by
          rw [← hdist]
          exact Metric.dist_le_diam_of_mem hbddK ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        calc dist x y = h⁻¹ * (h * dist x y) := by field_simp [hh.ne']
          _ ≤ h⁻¹ * Metric.diam (f '' Ω) := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hh.le)
      have := mul_le_mul_of_nonneg_left hle hh.le
      field_simp [hh.ne'] at this
      linarith
  · have hnbddK : ¬ Bornology.IsBounded (f '' Ω) := by
      intro hK
      apply hbdd
      rw [Metric.isBounded_iff] at hK ⊢
      obtain ⟨C, hC⟩ := hK
      refine ⟨C / h, fun x hx y hy => ?_⟩
      have hxy : h * dist x y ≤ C := by
        rw [← hdist]; exact hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact (le_div_iff₀ hh).mpr (by linarith)
    rw [Metric.diam_eq_zero_of_unbounded hnbddK, Metric.diam_eq_zero_of_unbounded hbdd, mul_zero]

private lemma part5 (d : ℕ) (Ω : Set (Euc d)) (b : Euc d) (h : ℝ) (j : ℕ) (v : Euc d → ℝ)
    (hΩmeas : MeasurableSet Ω) (hh : 0 < h) (hv : ContDiff ℝ (j : ℕ) v) :
    let K := (fun x => b + h • x) '' Ω;
    Metric.diam K = h * Metric.diam Ω ∧
    sobolevSeminormSq K j v =
      (h ^ d / (h ^ j) ^ 2) * sobolevSeminormSq Ω j (fun x => v (b + h • x)) := by
  refine ⟨diam_affine_smul Ω b h hh, ?_⟩
  let B : Euc d ≃L[ℝ] Euc d := ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne')
  let f : Euc d → Euc d := fun x => b + h • x
  have hf_deriv : ∀ x ∈ Ω, HasFDerivWithinAt f (B : Euc d →L[ℝ] Euc d) Ω x := fun x _ =>
    (B.hasFDerivAt.const_add b).hasFDerivWithinAt
  have hf_inj : Set.InjOn f Ω := fun x₁ _ x₂ _ heq => by
    have : h • x₁ = h • x₂ := add_left_cancel heq
    exact smul_right_injective (Euc d) hh.ne' this
  have hdet : |(B : Euc d →L[ℝ] Euc d).det| = h ^ d := by
    have hl : (B : Euc d →L[ℝ] Euc d).toLinearMap = h • LinearMap.id := by
      ext x; simp [B]
    change |LinearMap.det (B : Euc d →L[ℝ] Euc d).toLinearMap| = h ^ d
    rw [hl, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hh.le d)]
  have hvhat : ContDiff ℝ (j : ℕ) (fun x => v (b + h • x)) :=
    hv.comp (contDiff_const.add ((contDiff_id (𝕜 := ℝ)).const_smul h))
  have hpt : ∀ x : Euc d,
      ‖iteratedFDeriv ℝ j v (f x)‖ ^ 2 =
        (1 / (h ^ j) ^ 2) * ‖iteratedFDeriv ℝ j (fun z => v (b + h • z)) x‖ ^ 2 := by
    intro x
    have hcomp := iteratedFDeriv_comp_affine le_rfl b B hvhat (f x)
    have harg : B.symm (f x - b) = x := by
      have : f x = b + B x := rfl
      rw [this, add_sub_cancel_left, B.symm_apply_apply]
    rw [harg] at hcomp
    have hsmul_eq :
        ((iteratedFDeriv ℝ j (fun z => v (b + B z)) x).compContinuousLinearMap
          (fun _ => (B.symm : Euc d →L[ℝ] Euc d))) =
        (h⁻¹ ^ j) • iteratedFDeriv ℝ j (fun z => v (b + h • z)) x := by
      ext m
      change (iteratedFDeriv ℝ j (fun z => v (b + h • z)) x) (fun i => h⁻¹ • m i) =
        (h⁻¹ ^ j) * (iteratedFDeriv ℝ j (fun z => v (b + h • z)) x) m
      have := (iteratedFDeriv ℝ j (fun z => v (b + h • z)) x).map_smul_univ (fun _ => h⁻¹) m
      simpa [Finset.prod_const, Finset.card_fin] using this
    rw [hcomp, hsmul_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) j),
      mul_pow, inv_pow, inv_pow, one_div]
  unfold sobolevSeminormSq
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩmeas
    hf_deriv hf_inj (fun y => ‖iteratedFDeriv ℝ j v y‖ ^ 2)
  change ∫ y in f '' Ω, ‖iteratedFDeriv ℝ j v y‖ ^ 2 = _
  rw [hchg]
  simp only [smul_eq_mul, hdet, hpt, integral_const_mul]
  ring

/-! ### Parts 6–7: Concrete polynomial finite-element space `polySpace d p` -/

private lemma mvpoly_eq_zero_of_eq_zero_on_box :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ),
      (∀ i, a i < b i) →
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → MvPolynomial.eval x Q = 0) →
      Q = 0
  | 0, Q, _, _, _, hzero => by
    have h0 : MvPolynomial.eval Fin.elim0 Q = 0 := hzero Fin.elim0 (fun i => Fin.elim0 i)
    have hC : Q = MvPolynomial.C (MvPolynomial.coeff 0 Q) := MvPolynomial.eq_C_of_isEmpty Q
    have hcoeff : MvPolynomial.coeff 0 Q = 0 := by
      have := h0
      rw [hC, MvPolynomial.eval_C] at this
      exact this
    rw [hC, hcoeff, map_zero]
  | n + 1, Q, a, b, hab, hzero => by
    let R : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n Q
    have hcoeff_zero : ∀ m : ℕ, R.coeff m = 0 := by
      intro m
      refine mvpoly_eq_zero_of_eq_zero_on_box (R.coeff m) (a ∘ Fin.succ) (b ∘ Fin.succ)
        (fun i => hab i.succ) fun x' hx' => ?_
      let r : Polynomial ℝ := R.map (MvPolynomial.eval x')
      have hr_zero : r = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot r ?_
        have hinf : (Set.Ioo (a 0) (b 0)).Infinite := Set.Ioo_infinite (hab 0)
        refine hinf.mono fun t ht => ?_
        show Polynomial.eval t (R.map (MvPolynomial.eval x')) = 0
        have hev : Polynomial.eval t (R.map (MvPolynomial.eval x')) =
            MvPolynomial.eval x' (Polynomial.eval (MvPolynomial.C t) R) := by
          have h := Polynomial.hom_eval₂ R (RingHom.id (MvPolynomial (Fin n) ℝ))
            (MvPolynomial.eval x') (MvPolynomial.C t)
          rw [Polynomial.eval_map]
          simpa only [RingHom.comp_id, MvPolynomial.eval_C, Polynomial.eval₂_id] using h.symm
        rw [hev, show R = MvPolynomial.finSuccEquiv ℝ n Q from rfl,
          MvPolynomial.eval_polynomial_eval_finSuccEquiv]
        simp only [MvPolynomial.eval_C]
        exact hzero (Fin.cons t x') fun i => by
          refine Fin.cases ?_ ?_ i
          · exact ht
          · intro j; exact hx' j
      have := congrArg (fun p : Polynomial ℝ => p.coeff m) hr_zero
      simpa [r, Polynomial.coeff_map] using this
    have hR0 : R = 0 := Polynomial.ext fun m => by simp [hcoeff_zero m]
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [R] using hR0)

private lemma polySpace_mem_mvpoly {d p : ℕ} {v : Euc d → ℝ} (hv : v ∈ polySpace d p) :
    ∃ Q : MvPolynomial (Fin d) ℝ, ∀ x : Euc d, v x = MvPolynomial.eval (fun i => x i) Q := by
  unfold polySpace at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨e, rfl⟩ := hw
    refine ⟨∏ i : Fin d, MvPolynomial.X i ^ (e.val i), fun x => ?_⟩
    simp [map_prod, map_pow]
  | zero => exact ⟨0, fun _ => by simp⟩
  | add w₁ w₂ _ _ h₁ h₂ =>
    obtain ⟨Q₁, hQ₁⟩ := h₁
    obtain ⟨Q₂, hQ₂⟩ := h₂
    exact ⟨Q₁ + Q₂, fun x => by simp [hQ₁ x, hQ₂ x]⟩
  | smul c w _ hw =>
    obtain ⟨Q, hQ⟩ := hw
    exact ⟨MvPolynomial.C c * Q, fun x => by simp [hQ x]⟩

private lemma polySpace_contDiff {d p : ℕ} {v : Euc d → ℝ} (hv : v ∈ polySpace d p) :
    ContDiff ℝ (⊤ : ℕ∞) v := by
  unfold polySpace at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨e, rfl⟩ := hw
    have hprod : ∀ s : Finset (Fin d),
        ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc d => ∏ i ∈ s, (x i) ^ (e.val i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc d => (1 : ℝ)))
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (((EuclideanSpace.proj a).contDiff).pow (e.val a)).mul ih
    exact hprod Finset.univ
  | zero => exact contDiff_const
  | add w₁ w₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c w _ hw => exact contDiff_const.smul hw

private lemma part6 (d p k : ℕ) (Ω : Set (Euc d))
    (_hd : 1 ≤ d) (hΩne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsAdmissibleRefSpace Ω k (polySpace d p) := by
  have hfin : FiniteDimensional ℝ (polySpace d p) := by
    have : Finite {f : Fin d → ℕ // (∑ i : Fin d, f i) ≤ p} := by
      refine Set.Finite.to_subtype ?_
      refine (Set.Finite.pi fun _ : Fin d => Set.finite_le_nat p).subset ?_
      intro f hf i _
      exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hf
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcd : ∀ v ∈ polySpace d p, ContDiff ℝ (k : ℕ) v := fun v hv =>
    (polySpace_contDiff hv).of_le (by exact_mod_cast le_top)
  have hint : ∀ v ∈ polySpace d p, ∀ j ≤ k,
      IntegrableOn (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) Ω volume := by
    intro v hv j hj
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) :=
      ((hcd v hv).continuous_iteratedFDeriv (by exact_mod_cast hj)).norm.pow 2
    have hKcomp : IsCompact (closure Ω) := hbdd.isCompact_closure
    have hbd := hKcomp.bddAbove_image hcont.continuousOn
    obtain ⟨M, hM⟩ := hbd
    have hfinvol : volume Ω < ⊤ := hbdd.measure_lt_top
    have hconst : IntegrableOn (fun _ : Euc d => max M 0) Ω volume :=
      integrableOn_const (hs := hfinvol.ne)
    refine hconst.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_trans (hM ⟨x, subset_closure hx, rfl⟩) (le_max_left M 0)
  have hdet : ∀ v ∈ polySpace d p, (∀ x ∈ Ω, v x = 0) → v = 0 := by
    intro v hv hvan
    obtain ⟨Q, hQ⟩ := polySpace_mem_mvpoly hv
    obtain ⟨x₀, hx₀⟩ := hΩne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    let δ : ℝ := r / (Real.sqrt d + 1)
    have hδ : 0 < δ := by positivity
    have hQ0 : Q = 0 := by
      refine mvpoly_eq_zero_of_eq_zero_on_box Q (fun i => x₀ i - δ) (fun i => x₀ i + δ)
        (fun i => by linarith) fun x hx => ?_
      let xe : Euc d := WithLp.toLp 2 x
      have hmem : xe ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, EuclideanSpace.dist_eq]
        have hsum_le : ∑ i : Fin d, dist (xe i) (x₀ i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
          calc ∑ i : Fin d, dist (xe i) (x₀ i) ^ 2
              ≤ ∑ _i : Fin d, δ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi := hx i
                rw [Real.dist_eq]
                have habs : |x i - x₀ i| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
                have := pow_le_pow_left₀ (abs_nonneg _) habs 2
                simpa [sq_abs] using this
            _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
        have hlt : (d : ℝ) * δ ^ 2 < r ^ 2 := by
          have hd_sq : (d : ℝ) < (Real.sqrt d + 1) ^ 2 := by
            have hnn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
          have hden : 0 < (Real.sqrt d + 1) ^ 2 := by positivity
          have : (d : ℝ) * (r ^ 2 / (Real.sqrt d + 1) ^ 2) < r ^ 2 := by
            rw [mul_div_assoc', div_lt_iff₀ hden]
            nlinarith [sq_pos_of_pos hr]
          simpa [δ, div_pow] using this
        calc Real.sqrt (∑ i : Fin d, dist (xe i) (x₀ i) ^ 2)
            ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
          _ = r := Real.sqrt_sq hr.le
      rw [← hQ xe]
      exact hvan xe (hball hmem)
    ext x
    rw [hQ x, hQ0, map_zero, Pi.zero_apply]
  exact ⟨hopen, hbdd, hfin, hcd, hint, hdet⟩

private lemma part7 (d p k : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : Euc d) (h : ℝ) (v : Euc d → ℝ), 0 < h →
        let K := (fun x => b + h • x) '' unitCube d;
        (fun x => v (b + h • x)) ∈ polySpace d p →
        sobolevSeminorm K k v ≤ C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v := by
  have hne : (unitCube d).Nonempty := ⟨WithLp.toLp 2 (fun _ => (1 : ℝ) / 2), fun _ => by norm_num⟩
  have hopen : IsOpen (unitCube d) := by
    have : unitCube d = ⋂ i : Fin d, {x : Euc d | x i ∈ Set.Ioo (0 : ℝ) 1} := by
      ext x; simp [unitCube]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hbdd : Bornology.IsBounded (unitCube d) := by
    rw [Metric.isBounded_iff]
    refine ⟨Real.sqrt d, fun x hx y hy => ?_⟩
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq]
          have habs : |x i - y i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2
          simpa [sq_abs] using this
      _ = (d : ℝ) := by simp [Finset.sum_const]
  have hdiam_pos : 0 < Metric.diam (unitCube d) := by
    let i0 : Fin d := ⟨0, by omega⟩
    let x1 : Euc d := WithLp.toLp 2 (fun _ => (1 : ℝ) / 4)
    let x2 : Euc d := WithLp.toLp 2 (fun _ => (3 : ℝ) / 4)
    have hx1 : x1 ∈ unitCube d := fun _ => by norm_num
    have hx2 : x2 ∈ unitCube d := fun _ => by norm_num
    have hle : dist x1 x2 ≤ Metric.diam (unitCube d) := Metric.dist_le_diam_of_mem hbdd hx1 hx2
    have hne12 : x1 ≠ x2 := fun heq => by
      have := congrArg (fun z : Euc d => z i0) heq
      norm_num [x1, x2] at this
    exact lt_of_lt_of_le (dist_pos.mpr hne12) hle
  have hadm := part6 d p k (unitCube d) hd hne hopen hbdd
  obtain ⟨C, hCnn, _href, haff⟩ := part4 d (unitCube d) k (polySpace d p) hadm
  refine ⟨C * (Metric.diam (unitCube d)) ^ k, mul_nonneg hCnn (pow_nonneg hdiam_pos.le k), ?_⟩
  intro b h v hh _ hvhat
  let B : Euc d ≃L[ℝ] Euc d := ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne')
  have hdiamK : Metric.diam ((fun x => b + B x) '' unitCube d) = h * Metric.diam (unitCube d) :=
    diam_affine_smul (unitCube d) b h hh
  have hdiamK_pos : 0 < Metric.diam ((fun x => b + B x) '' unitCube d) := by
    rw [hdiamK]; exact mul_pos hh hdiam_pos
  have hBnorm : ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤
      Metric.diam (unitCube d) / Metric.diam ((fun x => b + B x) '' unitCube d) := by
    rw [hdiamK, mul_comm h _, div_mul_eq_div_div, div_self hdiam_pos.ne', one_div]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hh.le) fun w => ?_
    change ‖h⁻¹ • w‖ ≤ h⁻¹ * ‖w‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  exact (haff b B v hvhat).2.1 (Metric.diam (unitCube d)) hdiam_pos.le hdiamK_pos hBnorm

end OMA.P_mo_56400_c2

theorem OMA.solution : type_of% @OMA.S_mo_56400_c2.main :=
  ⟨OMA.P_mo_56400_c2.part1,
   OMA.P_mo_56400_c2.part2,
   OMA.P_mo_56400_c2.part3,
   OMA.P_mo_56400_c2.part4,
   OMA.P_mo_56400_c2.part5,
   OMA.P_mo_56400_c2.part6,
   OMA.P_mo_56400_c2.part7⟩
