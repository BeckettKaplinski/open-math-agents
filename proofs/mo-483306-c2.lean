import OMAStatements.S_mo_483306_c2

open OMA.S_mo_483306_c2

namespace MO483306

private lemma bound (d : Mode → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ i, r ≤ |d i|) (f : Mode → ℂ) (g : H)
    (h : ∀ i, (d i : ℂ) * f i = g i) (i : Mode) :
    ‖f i‖ ≤ ‖(r⁻¹ • g : H) i‖ := by
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), ← h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv_mul₀ hr).mpr (hd i))

private lemma solve (d : Mode → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ i, r ≤ |d i|) (g : H) :
    ∃ x : H, ∀ i, (d i : ℂ) * x i = g i := by
  let f := fun i => g i / (d i : ℂ)
  have hf : ∀ i, (d i : ℂ) * f i = g i := by
    intro i
    have hn : d i ≠ 0 := abs_pos.mp (hr.trans_le (hd i))
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)
  exact ⟨⟨f, (lp.memℓp (r⁻¹ • g)).mono' (bound d r hr hd f g hf)⟩, hf⟩

private lemma estimate (d : Mode → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ i, r ≤ |d i|) (x g : H) (h : ∀ i, (d i : ℂ) * x i = g i) :
    ‖x‖ ≤ r⁻¹ * ‖g‖ := by
  have hb : ‖x‖ ≤ ‖r⁻¹ • g‖ := lp.norm_mono (by norm_num) (bound d r hr hd x g h)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hb

private lemma energy_eq (d : Mode → ℝ) (hd : ∀ i, d i ≠ 0) (u x : H)
    (h : ∀ i, (d i : ℂ) * x i = u i) :
    energy d 2 u = ‖x‖ ^ 2 := by
  have hs : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num) x
  rw [hs]
  apply tsum_congr
  intro i
  rw [← h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (hd i))]

end MO483306

open MO483306

theorem OMA.solution : type_of% @OMA.S_mo_483306_c2.main := by
  intro A B _ _ V U eig graph gap
  obtain ⟨r, hr, hg⟩ := gap
  let a := weight A B
  let b := fun j => 1 + eig j
  have ha : ∀ i, 1 ≤ a i := by
    intro i
    unfold a weight
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  have hap (i) : 0 < a i := zero_lt_one.trans_le (ha i)
  have hag (i) : 1 ≤ |a i| := (ha i).trans (le_abs_self _)
  let K := 1 + ‖V‖ + r⁻¹ * ‖V‖
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K ^ 2, by positivity, ?_⟩
  intro u
  obtain ⟨x, hx⟩ := solve a 1 one_pos hag u
  obtain ⟨z, hz⟩ := solve a 1 one_pos hag x
  obtain ⟨w, hw⟩ := solve b r hr hg (U u)
  let y := U.symm w
  have hy : U y = w := U.apply_symm_apply _
  have gy := (graph y u).mpr (by rw [hy]; exact hw)
  have gx := (graph x (u + V x)).mp (by
    intro i
    change (a i : ℂ) * x i + V x i = u i + V x i
    rw [hx])
  have hxy : ‖x - y‖ ≤ ‖V y‖ := by
    have h := estimate a 1 one_pos hag (x - y) (V y) (by
      intro i
      change (a i : ℂ) * (x i - y i) = V y i
      rw [mul_sub, hx, sub_eq_iff_eq_add']
      exact (gy i).symm)
    simpa using h
  have hyx : ‖x - y‖ ≤ r⁻¹ * ‖V x‖ := by
    have h := estimate b r hr hg (U (x - y)) (U (V x)) (by
      intro i
      rw [map_sub, hy, lp.coeFn_sub, Pi.sub_apply, mul_sub, hw]
      change ((1 + eig i : ℝ) : ℂ) * U x i - U u i = U (V x) i
      rw [gx, map_add, lp.coeFn_add, Pi.add_apply, add_sub_cancel_left])
    simpa only [U.norm_map] using h
  have h₁ : ‖x‖ ≤ K * ‖y‖ := by
    have t := norm_add_le (x - y) y
    rw [sub_add_cancel] at t
    unfold K
    linarith only [t, hxy, V.le_opNorm y,
      show 0 ≤ r⁻¹ * ‖V‖ * ‖y‖ by positivity]
  have h₂ : ‖y‖ ≤ K * ‖x‖ := by
    have t := norm_add_le (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at t
    unfold K
    linarith only [t, hyx, mul_le_mul_of_nonneg_left (V.le_opNorm x) (inv_pos.mpr hr).le,
      mul_nonneg (norm_nonneg V) (norm_nonneg x)]
  have hzx : ‖z‖ ≤ ‖x‖ := by simpa using estimate a 1 one_pos hag z x hz
  have h4 : energy a 4 u = ‖z‖ ^ 2 := by
    have e := energy_eq (fun i => a i ^ 2) (fun i => pow_ne_zero 2 (hap i).ne') u z (by
      intro i
      rw [Complex.ofReal_pow, sq, mul_assoc, hz, hx])
    rw [← e]
    apply tsum_congr
    intro i
    rw [← pow_mul]
  have e₂ := energy_eq b (fun i => abs_pos.mp (hr.trans_le (hg i))) (U u) (U y)
    (by rw [hy]; exact hw)
  rw [U.norm_map] at e₂
  change energy a 4 u ≤ K ^ 2 * energy b 2 (U u) ∧
    energy a 2 u ≤ K ^ 2 * energy b 2 (U u) ∧ energy b 2 (U u) ≤ K ^ 2 * energy a 2 u
  rw [h4, energy_eq a (fun i => (hap i).ne') u x hx, e₂, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hzx.trans h₁) 2,
    pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2⟩
