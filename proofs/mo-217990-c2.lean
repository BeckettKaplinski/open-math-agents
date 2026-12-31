import OMAStatements.S_mo_217990_c2

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_217990_c2

variable {p q lam : ℝ}

section Flux
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_J (hp : 1 < p) (v : E) :
    ‖J p v‖ = ‖v‖ ^ (p - 1) := by
  rw [J, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_add_one' (norm_nonneg v) (show p - 2 + 1 ≠ 0 by linarith),
    show p - 2 + 1 = p - 1 by ring]

private theorem power_J (h : Real.HolderConjugate p q) (v : E) :
    ‖J p v‖ ^ q = ‖v‖ ^ p := by
  rw [norm_J h.lt, ← Real.rpow_mul (norm_nonneg _), h.sub_one_mul_conj]

private theorem inv_J (h : Real.HolderConjugate p q) (v : E) :
    J q (J p v) = v := by
  by_cases hv : v = 0
  · simp [hv, J]
  rw [J, norm_J h.lt, ← Real.rpow_mul (norm_nonneg _), J, smul_smul,
    ← Real.rpow_add (norm_pos_iff.mpr hv),
    show (p - 1) * (q - 2) + (p - 2) = 0 by nlinarith [h.mul_eq_add],
    Real.rpow_zero, one_smul]

private theorem pair_J (hp : 0 < p) (v : E) :
    ⟪v, J p v⟫ = ‖v‖ ^ p := by
  rw [J, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_two,
    ← Real.rpow_add' (norm_nonneg v) (show p - 2 + 2 ≠ 0 by linarith), sub_add_cancel]

private theorem scalar_J (hp : 0 < p) (v : ℝ) :
    v * J p v = ‖v‖ ^ p := by
  rw [← Real.inner_apply, pair_J hp]

private theorem scale_J (hl : 0 < lam) (q v : ℝ) :
    J q (-lam * v) = -(lam ^ (q - 1)) * J q v := by
  unfold J
  rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_neg, Real.norm_of_nonneg hl.le,
    Real.mul_rpow hl.le (norm_nonneg _),
    show q - 1 = q - 2 + 1 by ring, Real.rpow_add_one hl.ne']
  ring

private theorem inv_flux (H : E ≃ₗᵢ[ℝ] E) (h : Real.HolderConjugate p q) (v : E) :
    J q (H (J p v)) = H v := by
  calc
    _ = H (J q (J p v)) := by rw [J, H.norm_map, ← H.map_smul]; rfl
    _ = H v := by rw [inv_J h]

end Flux

variable {X : Type} [MeasureSpace X] {Ω : Set X} {u : X → ℝ}

private theorem inL_J {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} (h : Real.HolderConjugate p q) (hf : InL p Ω f) :
    InL q Ω (fun x => J p (f x)) := by
  refine ⟨?_, ?_⟩
  · exact (hf.1.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.smul hf.1
  · simp only [power_J h]
    exact hf.2

private theorem inL_scale (c : ℝ) (hu : InL q Ω u) :
    InL q Ω (fun x => c * u x) := by
  refine ⟨aestronglyMeasurable_const.mul hu.1, ?_⟩
  simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Integrable.const_mul hu.2 _

private theorem unscale (hl : 0 < lam) (v : ℝ) : (-lam)⁻¹ * (-lam * v) = v :=
  inv_mul_cancel_left₀ (neg_ne_zero.mpr hl.ne') v

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] {G : X → X}

private theorem div_dualFlux (H : X ≃ₗᵢ[ℝ] X) (g : X → ℝ) :
    WeakD H q Ω (dualFlux H p G) g ↔ DivGraph q Ω (fun x => J p (G x)) g := by
  simp only [WeakD, dualFlux, H.symm_apply_apply]

private theorem harmonic (H : X ≃ₗᵢ[ℝ] X) (h : Real.HolderConjugate p q)
    (hg : InteriorGrad p Ω u G) :
    WeakDiv Ω (fun x => J p (G x)) 0 ↔
      WeakD H q Ω (dualFlux H p G) 0 ∧
      ∀ η, WeakD H q Ω η 0 → HasCompactSupport η → tsupport η ⊆ Ω →
        (∫ x in Ω, ⟪J q (dualFlux H p G x), η x⟫) = 0 := by
  rw [div_dualFlux]
  constructor
  · intro hd
    refine ⟨⟨inL_J h hg.2.1, ?_, hd⟩, ?_⟩
    · exact ⟨aestronglyMeasurable_zero, by simp [Real.zero_rpow h.symm.ne_zero]⟩
    · intro η hη hc hs
      have ht := hg.2.2 (fun x => H.symm (η x)) 0 (by rw [h.conjExponent_eq]; exact hη)
        (hc.comp_left (map_zero H.symm)) ((tsupport_comp_subset (map_zero H.symm) η).trans hs)
      simp only [dualFlux, inv_flux H h, H.inner_map_eq_flip]
      simpa using ht
  · exact fun ht => ht.1.2.2

/-- 以自身的通量作测试场，得到能量恒等式。这同时控制两边的非零性。-/
private theorem energy (H : X ≃ₗᵢ[ℝ] X) (h : Real.HolderConjugate p q)
    (hg : DirichletGrad p Ω u G)
    (hd : DivGraph q Ω (fun x => J p (G x)) (fun x => -lam * J p (u x))) :
    mass q Ω (dualFlux H p G) = lam * mass p Ω u := by
  have ht := hg.2.2 _ _ (by rw [h.conjExponent_eq]; exact hd)
  have e (v : ℝ) : v * (-lam * J p v) = -lam * ‖v‖ ^ p := by
    rw [mul_left_comm, scalar_J h.pos]
  simp only [pair_J h.pos, e, integral_const_mul] at ht
  rw [neg_mul, neg_neg] at ht
  simpa only [mass, dualFlux, H.norm_map, power_J h] using ht


/-- 对偶方程的每个测试恒等式都可逆地化为零迹梯度的分部积分公式。-/
private theorem test_iff (H : X ≃ₗᵢ[ℝ] X) (h : Real.HolderConjugate p q)
    (hl : 0 < lam) (η : X → X) (z : X → ℝ) :
    ((∫ x in Ω, J q (-lam * J p (u x)) * z x) =
        lam ^ (q - 1) * (∫ x in Ω, ⟪J q (dualFlux H p G x), η x⟫)) ↔
    ((∫ x in Ω, ⟪G x, H.symm (η x)⟫) = -(∫ x in Ω, u x * z x)) := by
  have e (v t : ℝ) : J q (-lam * J p v) * t = -(lam ^ (q - 1)) * (v * t) := by
    rw [scale_J hl, inv_J h, mul_assoc]
  simp only [e, integral_const_mul, dualFlux, inv_flux H h, H.inner_map_eq_flip]
  rw [neg_mul, ← mul_neg]
  constructor
  · intro he
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hl (q - 1)).ne' he.symm
  · intro he
    rw [he]

private theorem eigen_iff (H : X ≃ₗᵢ[ℝ] X) (h : Real.HolderConjugate p q)
    (hl : 0 < lam) (u : X → ℝ) (G : X → X) :
    ScalarEigen p Ω lam u G ↔
      FormEigen H q Ω (lam ^ (q - 1)) (dualFlux H p G) (fun x => -lam * J p (u x)) := by
  unfold FormEigen
  rw [div_dualFlux]
  constructor
  · rintro ⟨hg, hu, he⟩
    have hd : DivGraph q Ω (fun x => J p (G x)) (fun x => -lam * J p (u x)) :=
      ⟨inL_J h hg.2.1, inL_scale _ (inL_J h hg.1), he⟩
    refine ⟨hd, ?_, ?_⟩
    · rw [energy H h hg hd]
      exact mul_pos hl hu
    · intro η z hη
      apply (test_iff H h hl η z).2
      apply hg.2.2
      rw [h.conjExponent_eq]
      exact hη
  · rintro ⟨hd, hmass, he⟩
    have hg : DirichletGrad p Ω u G := by
      refine ⟨?_, ?_, ?_⟩
      · have hu := inL_J h.symm (inL_scale (-lam)⁻¹ hd.2.1)
        simpa only [unscale hl, inv_J h] using hu
      · simpa only [inv_J h] using inL_J h.symm hd.1
      · intro F g hf
        rw [h.conjExponent_eq] at hf
        have hη : WeakD H q Ω (fun x => H (F x)) g := by
          simpa only [WeakD, H.symm_apply_apply] using hf
        have ht := (test_iff (Ω := Ω) (u := u) (G := G) H h hl _ _).1 (he _ _ hη)
        simpa only [H.symm_apply_apply] using ht
    refine ⟨hg, ?_, hd.2.2⟩
    rw [energy H h hg hd] at hmass
    exact pos_of_mul_pos_right hmass hl.le

/-- 从任意对偶特征形式恢复原来的标量函数及其弱梯度。-/
private theorem spectrum_iff (H : X ≃ₗᵢ[ℝ] X) (h : Real.HolderConjugate p q)
    (hl : 0 < lam) :
    lam ∈ dirichletSpectrum p Ω ↔ lam ^ (q - 1) ∈ formSpectrum H q Ω := by
  constructor
  · rintro ⟨u, G, he⟩
    exact ⟨_, _, (eigen_iff H h hl u G).1 he⟩
  · rintro ⟨α, w, he⟩
    let u := fun x => J q ((-lam)⁻¹ * w x)
    let G := fun x => J q (H.symm (α x))
    refine ⟨u, G, (eigen_iff H h hl u G).2 ?_⟩
    have ha : dualFlux H p G = α := by
      funext x
      simp only [dualFlux, G, inv_J h.symm, H.apply_symm_apply]
    have hw : (fun x => -lam * J p (u x)) = w := by
      funext x
      simp only [u, inv_J h.symm, mul_inv_cancel_left₀ (neg_ne_zero.mpr hl.ne')]
    rw [ha, hw]
    exact he

private theorem interval_spectrum (q : ℝ) (I : Set ℝ) :
    formSpectrum (LinearIsometryEquiv.refl ℝ ℝ) q I = neumannSpectrum q I := by
  ext mu
  have hid (v : ℝ) : (LinearIsometryEquiv.refl ℝ ℝ).symm v = v := rfl
  simp only [formSpectrum, neumannSpectrum, Set.mem_ofPred_eq, FormEigen, WeakD,
    DivGraph, WeakDiv, SobolevPair, hid, Real.inner_apply, fderiv_eq_deriv_mul]


section Rayleigh

variable {n : ℕ} {D : Set (Space n)}

private theorem roots_nonempty (hD : IsOpen D) (hn : D.Nonempty) (hq : 1 < q) :
    (rayleighRoots q D).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨f, hs, hc, hf, _, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (hD.mem_nhds hx)
  have h1 : ContDiff ℝ 1 f := by simpa using hf
  refine ⟨_, f, h1, hc, hs, ?_, rfl⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  apply (h1.norm_rpow hq).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := x) (hc.norm.rpow_const hq0.ne')
  · intro y
    exact Real.rpow_nonneg (norm_nonneg _) _
  · simp [hfx]

private theorem roots_bddBelow (p : ℝ) (D : Set (Space n)) :
    BddBelow (rayleighRoots p D) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, _, _, hu, rfl⟩
  exact div_nonneg (Real.rpow_nonneg (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _) _) (Real.rpow_nonneg hu.le _)

private theorem power_deriv {u : Space n → ℝ} (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 1 < r) (x : Space n) :
    ‖fderiv ℝ (fun y => ‖u y‖ ^ r) x‖ = r * ‖u x‖ ^ (r - 1) * ‖fderiv ℝ u x‖ := by
  have he := (hasDerivAt_norm_rpow (u x) hr).comp_hasFDerivAt x
    ((hu.differentiable one_ne_zero) x).hasFDerivAt
  have hr0 : 0 < r := zero_lt_one.trans hr
  unfold Function.comp at he
  rw [he.fderiv, norm_smul, norm_mul, Real.norm_of_nonneg
    (mul_nonneg hr0.le (Real.rpow_nonneg (norm_nonneg _) _)), mul_assoc r,
    ← Real.rpow_add_one' (norm_nonneg (u x)) (show r - 2 + 1 ≠ 0 by linarith),
    show r - 2 + 1 = r - 1 by ring]

/-- 将幂变换后的梯度积分化为两个 q 次积分，用 Hölder 不等式估计。-/
private theorem gradient_bound (hp : 0 < p) (hpq : p < q) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, ‖fderiv ℝ (fun y => ‖u y‖ ^ (q / p)) x‖ ^ p) ≤
      (q / p) ^ p * ((∫ x, ‖fderiv ℝ u x‖ ^ q) ^ (p / q) *
        (∫ x, ‖u x‖ ^ q) ^ ((q - p) / q)) := by
  have hq : 0 < q := hp.trans hpq
  have hr : 1 < q / p := (one_lt_div hp).mpr hpq
  have hd : 0 < q - p := sub_pos.mpr hpq
  have hconj : Real.HolderConjugate (q / p) (q / (q - p)) := by
    apply Real.holderConjugate_iff.2
    refine ⟨hr, ?_⟩
    rw [inv_div, inv_div, ← add_div, add_sub_cancel, div_self hq.ne']
  have hf : Continuous (fun x => ‖fderiv ℝ u x‖ ^ p) :=
    (hu.continuous_fderiv one_ne_zero).norm.rpow_const (fun _ => Or.inr hp.le)
  have hg : Continuous (fun x => ‖u x‖ ^ (q - p)) :=
    hu.continuous.norm.rpow_const (fun _ => Or.inr hd.le)
  have hold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hconj
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (fderiv ℝ u x)) p)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (u x)) (q - p))
    (hf.memLp_of_hasCompactSupport ((hc.fderiv ℝ).norm.rpow_const hp.ne'))
    (hg.memLp_of_hasCompactSupport (hc.norm.rpow_const hd.ne'))
  have e₁ : p * (q / p) = q := by field_simp
  have e₂ : (q - p) * (q / (q - p)) = q := by field_simp
  have e₃ : (q / p - 1) * p = q - p := by field_simp
  have e (x : Space n) :
      ‖fderiv ℝ (fun y => ‖u y‖ ^ (q / p)) x‖ ^ p =
        (q / p) ^ p * (‖fderiv ℝ u x‖ ^ p * ‖u x‖ ^ (q - p)) := by
    rw [power_deriv hu hr, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), e₃]
    ring
  simp only [e, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [← Real.rpow_mul (norm_nonneg _), e₁, e₂, one_div, inv_div] using hold

private theorem quotient_bound {A B M : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < M)
    (h : A ≤ (q / p) ^ p * (B ^ (p / q) * M ^ ((q - p) / q))) :
    p * (A ^ (1 / p) / M ^ (1 / p)) ≤ q * (B ^ (1 / q) / M ^ (1 / q)) := by
  have ht := Real.rpow_le_rpow ha h (show 0 ≤ 1 / p by positivity)
  have he₁ : p * (1 / p) = 1 := by field_simp
  have he₂ : p / q * (1 / p) = 1 / q := by field_simp
  have he₃ : (q - p) / q * (1 / p) + 1 / q = 1 / p := by field_simp; ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hb _) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ q / p), he₁, Real.rpow_one,
    ← Real.rpow_mul hb, he₂, ← Real.rpow_mul hm.le] at ht
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ p * (q / p * (B ^ (1 / q) * M ^ ((q - p) / q * (1 / p)))) * M ^ (1 / q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le) (by positivity)
    _ = q * B ^ (1 / q) * (M ^ ((q - p) / q * (1 / p)) * M ^ (1 / q)) := by
      rw [← mul_assoc p, show p * (q / p) = q by field_simp]
      ring
    _ = _ := by rw [← Real.rpow_add hm, he₃]

private theorem first_comparison (hD : IsOpen D) (hn : D.Nonempty)
    (h : Real.HolderConjugate p q) (hpq : p ≤ q) :
    p * firstDirichletRoot p D ≤ q * firstDirichletRoot q D := by
  rcases hpq.eq_or_lt with he | hlt
  · rw [he]
  have hp := h.pos
  have hq := h.symm.pos
  have hr : 1 < q / p := (one_lt_div hp).mpr hlt
  have hr0 : 0 < q / p := zero_lt_one.trans hr
  rw [mul_comm q, ← div_le_iff₀ hq]
  apply le_csInf (roots_nonempty hD hn h.symm.lt)
  rintro _ ⟨u, hu, hc, hs, hm, rfl⟩
  let v := fun x => ‖u x‖ ^ (q / p)
  have hv : ContDiff ℝ 1 v := hu.norm_rpow hr
  have hvc : HasCompactSupport v := hc.norm.rpow_const hr0.ne'
  have hvs : tsupport v ⊆ D := by
    have hz : (fun t : ℝ => ‖t‖ ^ (q / p)) 0 = 0 := by simp [Real.zero_rpow hr0.ne']
    exact (tsupport_comp_subset (g := fun t : ℝ => ‖t‖ ^ (q / p)) hz u).trans hs
  have mass_eq : (∫ x, ‖v x‖ ^ p) = ∫ x, ‖u x‖ ^ q := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [v]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ q hp.ne']
  have hvp : 0 < ∫ x, ‖v x‖ ^ p := mass_eq.symm ▸ hm
  have lower : firstDirichletRoot p D ≤
      (∫ x, ‖fderiv ℝ v x‖ ^ p) ^ (1 / p) / (∫ x, ‖v x‖ ^ p) ^ (1 / p) :=
    csInf_le (roots_bddBelow p D) ⟨v, hv, hvc, hvs, hvp, rfl⟩
  rw [mass_eq] at lower
  rw [div_le_iff₀ hq, mul_comm _ q]
  refine (mul_le_mul_of_nonneg_left lower hp.le).trans ?_
  exact quotient_bound hp hq (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hm (gradient_bound hp hlt hu hc)

end Rayleigh

end OMA.S_mo_217990_c2

open OMA.S_mo_217990_c2

theorem OMA.solution : type_of% @OMA.S_mo_217990_c2.main := by
  intro p q h
  constructor
  · intro n _ Ω hΩ hn
    refine ⟨?_, ?_, first_comparison hΩ hn h⟩
    · intro u G hg
      exact harmonic (hodge n) h hg
    · intro lam hl
      exact ⟨eigen_iff (hodge n) h hl, spectrum_iff (hodge n) h hl⟩
  · intro a b _ lam hl
    rw [← interval_spectrum]
    exact spectrum_iff _ h hl
