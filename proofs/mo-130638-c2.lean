import OMAStatements.S_mo_130638_c2

namespace OMA.P_mo_130638_c2

open MeasureTheory Set Filter Topology OMA.S_mo_130638_c2

lemma inv_prop (β : ℝ) (hβ : 1 < β) : ∀ n : ℕ,
    1 ≤ (agm β n).2 ∧ (agm β n).2 ≤ (agm β n).1 ∧
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  intro n
  induction n with
  | zero => simp [agm, magm]; linarith
  | succ n ih =>
    obtain ⟨hy1, hyx, hξ, hη⟩ := ih
    set x := (agm β n).1
    set y := (agm β n).2
    set ξ := (magm β n).1
    set η := (magm β n).2.1
    set ζ := (magm β n).2.2
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hxy0 : 0 ≤ x * y := mul_nonneg hx0.le hy0.le
    have hsq_eq : Real.sqrt ((ξ - ζ) * (η - ζ)) = 2 ^ n * (x * y) := by
      rw [hξ, hη]
      have : (2 : ℝ) ^ n * x ^ 2 * ((2 : ℝ) ^ n * y ^ 2) = (2 ^ n * (x * y)) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hy1' : 1 ≤ Real.sqrt (x * y) := by
      have : (1 : ℝ) ≤ x * y := by nlinarith
      simpa using Real.sqrt_le_sqrt this
    have hyx' : Real.sqrt (x * y) ≤ (x + y) / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg (x - y)]
    refine ⟨hy1', hyx', ?_, ?_⟩
    · simp only [agm, magm]
      rw [hsq_eq, pow_succ]
      change (ξ + η) / 2 - (ζ - 2 ^ n * (x * y)) = 2 ^ n * 2 * ((x + y) / 2) ^ 2
      have hsum : ξ + η - 2 * ζ = 2 ^ n * (x ^ 2 + y ^ 2) := by linarith
      linarith [hsum, show (2 : ℝ) ^ n * (x ^ 2 + y ^ 2) / 2 + 2 ^ n * (x * y) =
        2 ^ n * 2 * ((x + y) / 2) ^ 2 by ring]
    · simp only [agm, magm]
      rw [hsq_eq, Real.sq_sqrt hxy0, pow_succ]
      change (ζ + 2 ^ n * (x * y)) - (ζ - 2 ^ n * (x * y)) = 2 ^ n * 2 * (x * y)
      ring

lemma telescope (β : ℝ) (hβ : 1 < β) : ∀ n : ℕ,
    (magm β n).1 =
      β ^ 2 - ∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2) := by
  intro n
  induction n with
  | zero => simp [magm]
  | succ n ih =>
    obtain ⟨_, _, hξ, hη⟩ := inv_prop β hβ n
    have hstep : (magm β (n + 1)).1 =
        (magm β n).1 - 2 ^ n * (((agm β n).1 ^ 2 - (agm β n).2 ^ 2) / 2) := by
      simp only [magm]
      linarith
    rw [hstep, ih, Finset.sum_range_succ]
    ring

lemma ellK_diag {L : ℝ} (hL : 0 < L) : ellK L L = Real.pi / (2 * L) := by
  unfold ellK
  have hfn : ∀ u : ℝ, 1 / Real.sqrt ((u ^ 2 + L ^ 2) * (u ^ 2 + L ^ 2)) = 1 / (u ^ 2 + L ^ 2) := by
    intro u
    rw [← sq, Real.sqrt_sq (by positivity)]
  simp_rw [hfn]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun t => Real.arctan (t / L) / L) (1 / (u ^ 2 + L ^ 2)) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).div_const L).arctan.div_const L
    have heq : (1 / (1 + (u / L) ^ 2)) * (1 / L) / L = 1 / (u ^ 2 + L ^ 2) := by
      field_simp [hL.ne']; ring
    rw [← heq]
    exact h1
  have hint_top : Tendsto (fun t => Real.arctan (t / L) / L) atTop (𝓝 (Real.pi / 2 / L)) := by
    have ht : Tendsto (fun t : ℝ => t / L) atTop atTop := tendsto_id.atTop_div_const hL
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht).div_const L
  have hcont_0 : ContinuousWithinAt (fun t => Real.arctan (t / L) / L) (Ici 0) 0 := by
    have hc : Continuous (fun t => Real.arctan (t / L) / L) := by fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 1 / (u ^ 2 + L ^ 2) := fun u _ => by positivity
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg hcont_0 hderiv hpos hint_top
  simp only [zero_div, Real.arctan_zero, sub_zero] at hres
  rw [hres]
  field_simp [hL.ne']

lemma ellK_landen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellK ((a + b) / 2) (Real.sqrt (a * b)) = ellK a b := by
  set a₁ := (a + b) / 2
  set b₁ := Real.sqrt (a * b)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (mul_pos ha hb)
  let g₁ : ℝ → ℝ := fun v => 1 / Real.sqrt ((v ^ 2 + a₁ ^ 2) * (v ^ 2 + b₁ ^ 2))
  let φ : ℝ → ℝ := fun u => (u - a * b / u) / 2
  let φ' : ℝ → ℝ := fun u => (1 + a * b / u ^ 2) / 2
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := by
    intro u hu
    have hunz : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun t : ℝ => t - a * b * t⁻¹) (1 - a * b * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_id u).sub ((hasDerivAt_inv hunz).const_mul (a * b))
    have h2 : HasDerivAt (fun t : ℝ => (t - a * b / t) / 2) ((1 + a * b / u ^ 2) / 2) u := by
      have heq_fn : (fun t : ℝ => (t - a * b / t) / 2) = fun t => (t - a * b * t⁻¹) / 2 := by
        funext t; rw [div_eq_mul_inv (a * b)]
      have heq_val : (1 - a * b * -(u ^ 2)⁻¹) / 2 = (1 + a * b / u ^ 2) / 2 := by
        rw [div_eq_mul_inv (a * b)]; ring
      rw [heq_fn, ← heq_val]
      exact h1.div_const 2
    exact h2.hasDerivWithinAt
  have hφ'_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < φ' u := fun u hu => by dsimp [φ']; positivity
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro u hu w hw heq
    have hu0 : 0 < u := hu
    have hw0 : 0 < w := hw
    have hdiff : (u - w) * (u * w + a * b) = 0 := by
      dsimp [φ] at heq
      field_simp [hu0.ne', hw0.ne'] at heq
      nlinarith
    have hpos : 0 < u * w + a * b := by positivity
    have := mul_eq_zero.mp hdiff
    rcases this with h | h <;> linarith
  have hφ_img : φ '' Ioi 0 = univ := by
    ext v
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    let u : ℝ := v + Real.sqrt (v ^ 2 + a * b)
    have hsq_gt : |v| < Real.sqrt (v ^ 2 + a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith)
    have hu0 : 0 < u := by dsimp [u]; linarith [neg_abs_le v]
    refine ⟨u, hu0, ?_⟩
    dsimp [φ]
    have hsq : Real.sqrt (v ^ 2 + a * b) ^ 2 = v ^ 2 + a * b :=
      Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + a * b)
    have hdiff : u - a * b / u = 2 * v := by
      have h1 : u ^ 2 - a * b = 2 * v * u := by dsimp [u]; nlinarith [hsq]
      field_simp [hu0.ne']
      linarith
    linarith
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g₁
  rw [hφ_img, Measure.restrict_univ] at hchg
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      |φ' u| • g₁ (φ u) = 2 * (1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))) := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [abs_of_pos (hφ'_pos u hu), smul_eq_mul]
    have h1 : (φ u) ^ 2 + a₁ ^ 2 = (u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2) / (4 * u ^ 2) := by
      dsimp [φ, a₁]; field_simp [hu0.ne']; ring
    have h2 : (φ u) ^ 2 + b₁ ^ 2 = (u ^ 2 + a * b) ^ 2 / (4 * u ^ 2) := by
      dsimp [φ, b₁]; rw [Real.sq_sqrt (mul_pos ha hb).le]; field_simp [hu0.ne']; ring
    dsimp [g₁, φ']
    rw [h1, h2]
    have hfac : (u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2) / (4 * u ^ 2) * ((u ^ 2 + a * b) ^ 2 / (4 * u ^ 2)) =
        ((u ^ 2 + a * b) / (4 * u ^ 2)) ^ 2 * ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hden_pos : 0 < Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [hu0.ne', hden_pos.ne']
    ring
  have hR : ∫ v : ℝ, g₁ v = 2 * ellK a b := by
    rw [hchg, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    rfl
  have heven : ∀ v : ℝ, g₁ (-v) = g₁ v := fun v => by simp [g₁]
  have hL : ∫ v : ℝ, g₁ v = 2 * ellK a₁ b₁ := by
    have hset_eq : Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext v; change v < 0 ∨ 0 < v ↔ v ≠ 0; exact ne_iff_lt_or_gt.symm
    have hae_union : (({(0 : ℝ)} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) :=
      ae_eq_univ.mpr (by rw [compl_compl]; exact Real.volume_singleton)
    have hhint : Integrable g₁ volume := by
      have hm : 0 < min a₁ b₁ := lt_min ha₁ hb₁
      have hdom : Integrable (fun v : ℝ => 1 / (v ^ 2 + (min a₁ b₁) ^ 2)) volume := by
        have := integrable_inv_one_add_sq.comp_div hm.ne'
        refine (this.const_mul ((min a₁ b₁) ^ 2)⁻¹).congr (ae_of_all _ fun v => ?_)
        field_simp [hm.ne']; ring
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g₁]; positivity)]
      dsimp [g₁]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← Real.sqrt_sq (by positivity : 0 ≤ v ^ 2 + (min a₁ b₁) ^ 2)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (min a₁ b₁) ^ 2 ≤ a₁ ^ 2 := by nlinarith [min_le_left a₁ b₁, hm]
      have h2 : (min a₁ b₁) ^ 2 ≤ b₁ ^ 2 := by nlinarith [min_le_right a₁ b₁, hm]
      have h3 : v ^ 2 + (min a₁ b₁) ^ 2 ≤ v ^ 2 + a₁ ^ 2 := by linarith
      have h4 : v ^ 2 + (min a₁ b₁) ^ 2 ≤ v ^ 2 + b₁ ^ 2 := by linarith
      nlinarith [sq_nonneg v, sq_nonneg (min a₁ b₁)]
    have hpos_int : ∫ v in Ioi (0 : ℝ), g₁ v = ellK a₁ b₁ := rfl
    have hneg_int : ∫ v in Iio (0 : ℝ), g₁ v = ellK a₁ b₁ := by
      have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) g₁
      simp only [neg_zero] at hcomp
      have hcongr : ∫ v in Ioi (0 : ℝ), g₁ (-v) = ∫ v in Ioi (0 : ℝ), g₁ v :=
        setIntegral_congr_fun measurableSet_Ioi fun v _ => heven v
      have hIio : ∫ v in Iio (0 : ℝ), g₁ v = ∫ v in Iic (0 : ℝ), g₁ v := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
      rw [hIio, ← hcomp, hcongr]
      rfl
    have hsplit : ∫ v : ℝ, g₁ v = (∫ v in Iio (0 : ℝ), g₁ v) + ∫ v in Ioi (0 : ℝ), g₁ v := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae_union, ← hset_eq]
      exact setIntegral_union (s := Set.Iio (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
        (disjoint_left.mpr fun x hx hx' => lt_asymm (Set.mem_Iio.mp hx) (Set.mem_Ioi.mp hx'))
        measurableSet_Ioi hhint.integrableOn hhint.integrableOn
    linarith
  linarith

end OMA.P_mo_130638_c2

theorem OMA.solution : type_of% @OMA.S_mo_130638_c2.main := by
  open MeasureTheory Set Filter Topology OMA.S_mo_130638_c2 OMA.P_mo_130638_c2 in
  intro β hβ
  have hinv := inv_prop β hβ
  have htel := telescope β hβ
  refine ⟨hinv, htel, ?_⟩
  have hquad_agm : ∀ n : ℕ,
      0 ≤ (agm β (n + 1)).1 - (agm β (n + 1)).2 ∧
      (agm β (n + 1)).1 - (agm β (n + 1)).2 ≤ ((agm β n).1 - (agm β n).2) ^ 2 / 8 := by
    intro n
    obtain ⟨hy1, hyx, _, _⟩ := hinv n
    obtain ⟨_, hyx1, _, _⟩ := hinv (n + 1)
    set x := (agm β n).1
    set y := (agm β n).2
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hsqx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsqy : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy1
    have hdiff_eq : (agm β (n + 1)).1 - (agm β (n + 1)).2 = (Real.sqrt x - Real.sqrt y) ^ 2 / 2 := by
      simp only [agm]
      rw [Real.sqrt_mul hx0.le]
      nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
    have hsum_ge : 2 ≤ Real.sqrt x + Real.sqrt y := by
      linarith [Real.sqrt_le_sqrt hyx]
    have hfac : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
    refine ⟨by linarith, ?_⟩
    rw [hdiff_eq, hfac]
    have hsq_ge : 4 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hquad_magm : ∀ n : ℕ,
      0 ≤ (magm β (n + 1)).1 - (magm β (n + 1)).2.1 ∧
      (magm β (n + 1)).1 - (magm β (n + 1)).2.1 ≤
        ((magm β n).1 - (magm β n).2.1) ^ 2 / (8 * 2 ^ n) := by
    intro n
    obtain ⟨hy1, hyx, hξ, hη⟩ := hinv n
    obtain ⟨_, hyx1, hξ1, hη1⟩ := hinv (n + 1)
    set x := (agm β n).1
    set y := (agm β n).2
    have hsub_n : (magm β n).1 - (magm β n).2.1 = 2 ^ n * (x ^ 2 - y ^ 2) := by linarith
    have hsub_n1 : (magm β (n + 1)).1 - (magm β (n + 1)).2.1 = 2 ^ (n - 0) * ((x - y) ^ 2 / 2) := by
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      have : (agm β (n + 1)).1 ^ 2 - (agm β (n + 1)).2 ^ 2 = (x - y) ^ 2 / 4 := by
        simp only [agm]; rw [Real.sq_sqrt (mul_nonneg hx0 hy0)]; ring
      have h1 : (magm β (n + 1)).1 - (magm β (n + 1)).2.1 =
          2 ^ (n + 1) * ((agm β (n + 1)).1 ^ 2 - (agm β (n + 1)).2 ^ 2) := by linarith
      rw [h1, this, pow_succ, Nat.sub_zero]; ring
    have h2p : (0 : ℝ) < 2 ^ n := by positivity
    refine ⟨by rw [hsub_n1]; positivity, ?_⟩
    rw [hsub_n1, hsub_n, Nat.sub_zero]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * 2 ^ n)]
    have hsum2 : 2 ≤ x + y := by linarith
    have hsq4 : 4 ≤ (x + y) ^ 2 := by nlinarith
    have heq : 2 ^ n * ((x - y) ^ 2 / 2) * (8 * 2 ^ n) = (2 ^ n) ^ 2 * (4 * (x - y) ^ 2) := by ring
    have heq2 : (2 ^ n * (x ^ 2 - y ^ 2)) ^ 2 = (2 ^ n) ^ 2 * ((x + y) ^ 2 * (x - y) ^ 2) := by ring
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)) (sq_nonneg _)
  have hx_anti : Antitone (fun n => (agm β n).1) := antitone_nat_of_succ_le fun n => by
    obtain ⟨_, hyx, _, _⟩ := hinv n; simp only [agm]; linarith
  have hy_mono : Monotone (fun n => (agm β n).2) := monotone_nat_of_le_succ fun n => by
    obtain ⟨hy1, hyx, _, _⟩ := hinv n; simp only [agm]
    rw [Real.le_sqrt (by linarith) (by nlinarith)]
    nlinarith
  have hξ_anti : Antitone (fun n => (magm β n).1) := antitone_nat_of_succ_le fun n => by
    obtain ⟨_, hyx, hξ, hη⟩ := hinv n
    have : (magm β n).2.1 ≤ (magm β n).1 := by
      have : (0 : ℝ) ≤ 2 ^ n * ((agm β n).1 ^ 2 - (agm β n).2 ^ 2) := by
        refine mul_nonneg (by positivity) (by nlinarith [hinv n])
      linarith
    simp only [magm]; linarith
  have hη_mono : Monotone (fun n => (magm β n).2.1) := monotone_nat_of_le_succ fun n => by
    obtain ⟨hy1, hyx, hξ, hη⟩ := hinv n
    have hηζ : 0 ≤ (magm β n).2.1 - (magm β n).2.2 := by rw [hη]; positivity
    have hle : (magm β n).2.1 - (magm β n).2.2 ≤ (magm β n).1 - (magm β n).2.2 := by
      rw [hη, hξ]; refine mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    simp only [magm]
    have := Real.le_sqrt_of_sq_le (show ((magm β n).2.1 - (magm β n).2.2) ^ 2 ≤
      ((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2) by nlinarith)
    linarith
  have hgap_agm : ∀ n : ℕ, (agm β n).1 - (agm β n).2 ≤ (β - 1) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [agm]
    | succ n ih =>
      obtain ⟨hy1, hyx, _, _⟩ := hinv n
      have hstep : (agm β (n + 1)).1 - (agm β (n + 1)).2 ≤ ((agm β n).1 - (agm β n).2) / 2 := by
        simp only [agm]
        have : (agm β n).2 ≤ Real.sqrt ((agm β n).1 * (agm β n).2) := by
          rw [Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith
        linarith
      calc (agm β (n + 1)).1 - (agm β (n + 1)).2
          ≤ ((agm β n).1 - (agm β n).2) / 2 := hstep
        _ ≤ ((β - 1) / 2 ^ n) / 2 := by linarith
        _ = (β - 1) / 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hgap_magm : ∀ n : ℕ, (magm β n).1 - (magm β n).2.1 ≤ (β ^ 2 - 1) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [magm]
    | succ n ih =>
      obtain ⟨hy1, hyx, hξ, hη⟩ := hinv n
      obtain ⟨_, _, hξ1, hη1⟩ := hinv (n + 1)
      set x := (agm β n).1
      set y := (agm β n).2
      have hstep : (magm β (n + 1)).1 - (magm β (n + 1)).2.1 ≤ ((magm β n).1 - (magm β n).2.1) / 2 := by
        have h1 : (magm β (n + 1)).1 - (magm β (n + 1)).2.1 = 2 ^ n * ((x - y) ^ 2 / 2) := by
          have hx0 : 0 ≤ x := by linarith
          have hy0 : 0 ≤ y := by linarith
          have : (agm β (n + 1)).1 ^ 2 - (agm β (n + 1)).2 ^ 2 = (x - y) ^ 2 / 4 := by
            simp only [agm]; rw [Real.sq_sqrt (mul_nonneg hx0 hy0)]; ring
          have heq : (magm β (n + 1)).1 - (magm β (n + 1)).2.1 =
              2 ^ (n + 1) * ((agm β (n + 1)).1 ^ 2 - (agm β (n + 1)).2 ^ 2) := by linarith
          rw [heq, this, pow_succ]; ring
        have h2 : (magm β n).1 - (magm β n).2.1 = 2 ^ n * (x ^ 2 - y ^ 2) := by linarith
        rw [h1, h2]
        have : (x - y) ^ 2 ≤ x ^ 2 - y ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
      calc (magm β (n + 1)).1 - (magm β (n + 1)).2.1
          ≤ ((magm β n).1 - (magm β n).2.1) / 2 := hstep
        _ ≤ ((β ^ 2 - 1) / 2 ^ n) / 2 := by linarith
        _ = (β ^ 2 - 1) / 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hb_x : BddBelow (range fun n => (agm β n).1) := ⟨1, by rintro _ ⟨n, rfl⟩; linarith [(hinv n).1, (hinv n).2.1]⟩
  have hb_ξ : BddBelow (range fun n => (magm β n).1) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    have h1 := hy_mono (Nat.zero_le n)
    have h2 := hη_mono (Nat.zero_le n)
    have h3 : (magm β n).2.1 ≤ (magm β n).1 := by
      have hle := (hinv n).2.1; have hy1 := (hinv n).1
      have hξ := (hinv n).2.2.1; have hη := (hinv n).2.2.2
      have hsq : (agm β n).2 ^ 2 ≤ (agm β n).1 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ n)
      linarith
    simp only [magm] at h2; linarith⟩
  let L : ℝ := ⨅ n, (agm β n).1
  let M : ℝ := ⨅ n, (magm β n).1
  have hx_tend : Tendsto (fun n => (agm β n).1) atTop (𝓝 L) := tendsto_atTop_ciInf hx_anti hb_x
  have hξ_tend : Tendsto (fun n => (magm β n).1) atTop (𝓝 M) := tendsto_atTop_ciInf hξ_anti hb_ξ
  have hpow_zero : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hy_tend : Tendsto (fun n => (agm β n).2) atTop (𝓝 L) := by
    have hdiff : Tendsto (fun n => (agm β n).1 - (agm β n).2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sub_nonneg.mpr (hinv n).2.1) (fun n => hgap_agm n)
        (by simpa [div_eq_mul_inv, inv_pow] using hpow_zero.const_mul (β - 1))
    simpa using hx_tend.sub hdiff
  have hη_tend : Tendsto (fun n => (magm β n).2.1) atTop (𝓝 M) := by
    have hdiff : Tendsto (fun n => (magm β n).1 - (magm β n).2.1) atTop (𝓝 0) :=
      squeeze_zero (fun n => by
        have hξ := (hinv n).2.2.1; have hη := (hinv n).2.2.2
        have hle := (hinv n).2.1; have hy1 := (hinv n).1
        have hsq : (agm β n).2 ^ 2 ≤ (agm β n).1 ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ n)
        linarith) (fun n => hgap_magm n)
        (by simpa [div_eq_mul_inv, inv_pow] using hpow_zero.const_mul (β ^ 2 - 1))
    simpa using hξ_tend.sub hdiff
  have hL_gt : 1 < L := by
    have h1_lt : (1 : ℝ) < (agm β 1).2 := by
      simp only [agm]; rw [Real.lt_sqrt (by norm_num)]; linarith
    have hle_L : (agm β 1).2 ≤ L :=
      ge_of_tendsto hy_tend (eventually_ge_atTop 1 |>.mono fun n hn => hy_mono hn)
    exact lt_of_lt_of_le h1_lt hle_L
  have hL_lt : L < β := by
    have h1_lt : (agm β 1).1 < β := by simp only [agm]; linarith
    have hL_le : L ≤ (agm β 1).1 := ciInf_le hb_x 1
    exact lt_of_le_of_lt hL_le h1_lt
  have hM_gt : 1 < M := by
    have h1_lt : (1 : ℝ) < (magm β 1).2.1 := by
      simp only [magm, sub_zero, zero_add, mul_one, Real.sqrt_sq (by linarith : 0 ≤ β)]
      exact hβ
    have hle_M : (magm β 1).2.1 ≤ M :=
      ge_of_tendsto hη_tend (eventually_ge_atTop 1 |>.mono fun n hn => hη_mono hn)
    exact lt_of_lt_of_le h1_lt hle_M
  have hM_lt : M < β ^ 2 := by
    have h1_lt : (magm β 1).1 < β ^ 2 := by simp only [magm]; nlinarith
    have hM_le : M ≤ (magm β 1).1 := ciInf_le hb_ξ 1
    linarith
  have hhasSum : HasSum (fun m : ℕ => 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)) (β ^ 2 - M) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      have hle := (hinv m).2.1; have hy1 := (hinv m).1
      exact mul_nonneg (by positivity) (by nlinarith))]
    have heq : (fun n : ℕ => ∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)) =
        fun n => β ^ 2 - (magm β n).1 := by
      funext n; linarith [htel n]
    rw [heq]
    exact tendsto_const_nhds.sub hξ_tend
  have hellK : ellK β 1 = Real.pi / (2 * L) := by
    have hconst : ∀ n : ℕ, ellK (agm β n).1 (agm β n).2 = ellK β 1 := by
      intro n
      induction n with
      | zero => simp [agm]
      | succ n ih =>
        obtain ⟨hy1, hyx, _, _⟩ := hinv n
        simp only [agm]
        rw [ellK_landen (by linarith) (by linarith), ih]
    have hL0 : 0 < L := by linarith
    have ht_ellK : Tendsto (fun n => ellK (agm β n).1 (agm β n).2) atTop (𝓝 (ellK L L)) := by
      have hdom : IntegrableOn (fun u : ℝ => 1 / (u ^ 2 + 1)) (Ioi 0) volume :=
        integrable_inv_one_add_sq.integrableOn.congr_fun (fun u _ => by ring) measurableSet_Ioi
      refine tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioi (0 : ℝ)))
        (F := fun n u => 1 / Real.sqrt ((u ^ 2 + (agm β n).1 ^ 2) * (u ^ 2 + (agm β n).2 ^ 2)))
        (f := fun u => 1 / Real.sqrt ((u ^ 2 + L ^ 2) * (u ^ 2 + L ^ 2)))
        (fun u : ℝ => 1 / (u ^ 2 + 1)) ?_ hdom ?_ ?_
      · intro n
        have hy1 := (hinv n).1; have hyx := (hinv n).2.1
        have hne : ∀ u : ℝ, Real.sqrt ((u ^ 2 + (agm β n).1 ^ 2) * (u ^ 2 + (agm β n).2 ^ 2)) ≠ 0 :=
          fun u => (Real.sqrt_pos.mpr (by
            have h1 : 0 < u ^ 2 + (agm β n).1 ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (pow_pos (by linarith) 2)
            have h2 : 0 < u ^ 2 + (agm β n).2 ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (pow_pos (by linarith) 2)
            exact mul_pos h1 h2)).ne'
        have hc : Continuous (fun u : ℝ => 1 / Real.sqrt ((u ^ 2 + (agm β n).1 ^ 2) * (u ^ 2 + (agm β n).2 ^ 2))) :=
          continuous_const.div ((((continuous_pow 2).add continuous_const).mul ((continuous_pow 2).add continuous_const)).sqrt) hne
        exact hc.aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun u => ?_
        have hbd : ∀ a b : ℝ, 1 ≤ b → b ≤ a →
            ‖1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))‖ ≤ 1 / (u ^ 2 + 1) := by
          intro a b hb hba
          have hu1 : 0 < u ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg u) zero_lt_one
          have h1 : u ^ 2 + 1 ≤ u ^ 2 + a ^ 2 := add_le_add le_rfl (one_le_pow₀ (hb.trans hba))
          have h2 : u ^ 2 + 1 ≤ u ^ 2 + b ^ 2 := add_le_add le_rfl (one_le_pow₀ hb)
          have hmul : (u ^ 2 + 1) ^ 2 ≤ (u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2) := by
            rw [sq]; exact mul_le_mul h1 h2 hu1.le (hu1.le.trans h1)
          have hsq : u ^ 2 + 1 ≤ Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by
            rw [← Real.sqrt_sq hu1.le]; exact Real.sqrt_le_sqrt hmul
          have hnn : 0 ≤ 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) :=
            div_nonneg zero_le_one (Real.sqrt_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact one_div_le_one_div_of_le hu1 hsq
        exact hbd (agm β n).1 (agm β n).2 (hinv n).1 (hinv n).2.1
      · refine ae_of_all _ fun u => ?_
        have hx2 := (hx_tend.pow 2).const_add (u ^ 2)
        have hy2 := (hy_tend.pow 2).const_add (u ^ 2)
        have hsq := (hx2.mul hy2).sqrt
        have hpos : Real.sqrt ((u ^ 2 + L ^ 2) * (u ^ 2 + L ^ 2)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'
        exact tendsto_const_nhds.div hsq hpos
    have hlim_const : Tendsto (fun n => ellK (agm β n).1 (agm β n).2) atTop (𝓝 (ellK β 1)) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    have heq_lim : ellK β 1 = ellK L L := tendsto_nhds_unique hlim_const ht_ellK
    rw [heq_lim, ellK_diag hL0]
  exact ⟨L, M, hL_gt, hL_lt, hM_gt, hM_lt, hx_tend, hy_tend, hξ_tend, hη_tend,
    hquad_agm, hquad_magm, hhasSum, hellK⟩
