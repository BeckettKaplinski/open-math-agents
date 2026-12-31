import OMAStatements.S_mo_255268_c2

/-! # Proof of mo-255268-c2

We prove the sharp constant `C_p = 1 / cos(π / (2p')) = 1 / sin(π / (2p))` for `p > 2` in the
Riesz inequality `‖a‖_p ≤ C_p ‖Re a‖_p` for bounded holomorphic functions on the open unit
disk with `a(0) = 0`:

1. **Upper bound.** We use the `π`-periodic `C¹`, piecewise-`C²` Essén–Verbitsky angular
   majorant `h(θ) = cot(π/(2p)) cos(p arcsin(cos θ))` for `|cos θ| ≤ sin(π/p)` and
   `-cot(π/(2p))` otherwise, which satisfies `1 - (C_p |cos θ|)^p ≤ h(θ)` and has
   nonpositive distributional operator `h'' + p² h ≤ 0`. Averaging `h` over `[θ - ε, θ + ε]`
   yields a `π`-periodic `C²` function `h_ε` satisfying `h_ε'' + p² h_ε ≤ 0` everywhere and
   converging uniformly to `h` as `ε → 0⁺`. Then `F_ε(z) = ‖z‖^p h_ε(arg z)` is `C²` on `ℂ`
   with `ΔF_ε ≤ 0` and `F_ε(0) = 0`, so `v = F_ε ∘ a` satisfies `Δv ≤ 0` on the unit disk.
   Differentiating `Φ(r) = ∫₀^{2π} v(r e^{it}) dt` in polar coordinates gives `Φ(r) ≤ Φ(0) = 0`
   for all `r ∈ (0, 1)`. Letting `ε → 0⁺` yields the radial inequality, and dominated
   convergence as `r → 1⁻` yields the boundary inequality for any a.e. radial limit `b`.
2. **Sharpness.** For `r ∈ (0, 1)`, the function `a_r(z) = i (((1 + rz)/(1 - rz))^{1/p} - 1)`
   is holomorphic on a neighborhood of the closed unit disk with `a_r(0) = 0`, satisfies
   `|Re a_r(e^{it})|^p ≤ sin(π/(2p))^p |(1 + r e^{it})/(1 - r e^{it})|`, and has
   `∫₀^{2π} |(1 + r e^{it})/(1 - r e^{it})| dt → +∞` as `r → 1⁻`, forcing `C ≥ C_p`.
3. **Parent `p = 4` conjunct.** Computed directly via `cos⁴ t = (3 + 4 cos 2t + cos 4t)/8`.
-/

namespace Mo255268Proof

open MeasureTheory Real Filter Topology
open scoped Real

/-! ### Part 1: Constants and trigonometric identities -/

private noncomputable def alpha (p : ℝ) : ℝ := π / (2 * p)

private noncomputable def cotAlpha (p : ℝ) : ℝ := cos (alpha p) / sin (alpha p)

private lemma alpha_pos {p : ℝ} (hp : 2 < p) : 0 < alpha p := by
  unfold alpha; positivity

private lemma alpha_lt_pi_div_four {p : ℝ} (hp : 2 < p) : alpha p < π / 4 := by
  unfold alpha
  have hpi : 0 < π := pi_pos
  have : 4 < 2 * p := by linarith
  exact div_lt_div_of_pos_left hpi (by positivity) this

private lemma sin_alpha_pos {p : ℝ} (hp : 2 < p) : 0 < sin (alpha p) :=
  sin_pos_of_pos_of_lt_pi (alpha_pos hp) (by linarith [alpha_lt_pi_div_four hp, pi_pos])

private lemma cos_alpha_pos {p : ℝ} (hp : 2 < p) : 0 < cos (alpha p) :=
  cos_pos_of_mem_Ioo ⟨by linarith [alpha_pos hp, pi_pos],
    by linarith [alpha_lt_pi_div_four hp, pi_pos]⟩

private lemma cotAlpha_pos {p : ℝ} (hp : 2 < p) : 0 < cotAlpha p :=
  div_pos (cos_alpha_pos hp) (sin_alpha_pos hp)

private lemma pi_div_p_pos {p : ℝ} (hp : 2 < p) : 0 < π / p := by positivity

private lemma pi_div_p_lt_pi_div_two {p : ℝ} (hp : 2 < p) : π / p < π / 2 :=
  div_lt_div_of_pos_left pi_pos (by positivity) hp

private lemma sin_pi_div_p_pos {p : ℝ} (hp : 2 < p) : 0 < sin (π / p) :=
  sin_pos_of_pos_of_lt_pi (pi_div_p_pos hp) (by linarith [pi_div_p_lt_pi_div_two hp, pi_pos])

private lemma sin_pi_div_p_lt_one {p : ℝ} (hp : 2 < p) : sin (π / p) < 1 := by
  have := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_div_p_pos hp, pi_pos] : -(π / 2) ≤ π / p)
    le_rfl (pi_div_p_lt_pi_div_two hp)
  simpa [sin_pi_div_two] using this

private lemma sharpConst_eq_inv_sin {p : ℝ} (hp : 2 < p) :
    OMA.S_mo_255268_c2.sharpConst p = 1 / sin (alpha p) := by
  unfold OMA.S_mo_255268_c2.sharpConst alpha
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  have harg : π / (2 * (p / (p - 1))) = π / 2 - π / (2 * p) := by
    field_simp [h1, h2]
  rw [harg, cos_pi_div_two_sub]

private lemma sharpConst_pos {p : ℝ} (hp : 2 < p) : 0 < OMA.S_mo_255268_c2.sharpConst p := by
  rw [sharpConst_eq_inv_sin hp]
  exact div_pos one_pos (sin_alpha_pos hp)

/-! ### Part 2: The angular majorant `h` and its pointwise inequality -/

private noncomputable def h (p θ : ℝ) : ℝ :=
  if |cos θ| ≤ sin (π / p) then
    cotAlpha p * cos (p * arcsin (cos θ))
  else
    -cotAlpha p

private noncomputable def hpFn (p θ : ℝ) : ℝ :=
  if |cos θ| ≤ sin (π / p) then
    p * cotAlpha p * sin (p * arcsin (cos θ)) * (if 0 ≤ sin θ then 1 else -1)
  else
    0

private lemma h_periodic (p θ : ℝ) : h p (θ + π) = h p θ := by
  unfold h
  simp only [cos_add_pi, abs_neg, arcsin_neg, mul_neg, cos_neg]

private lemma hpFn_periodic {p : ℝ} (hp : 2 < p) (θ : ℝ) : hpFn p (θ + π) = hpFn p θ := by
  unfold hpFn
  simp only [cos_add_pi, sin_add_pi, abs_neg, arcsin_neg, mul_neg, sin_neg]
  by_cases h1 : |cos θ| ≤ sin (π / p)
  · simp only [if_pos h1]
    by_cases hs : 0 < sin θ
    · rw [if_neg (by linarith), if_pos hs.le]; ring
    · by_cases hs0 : sin θ = 0
      · have hcos1 : |cos θ| = 1 := by
          have := sin_sq_add_cos_sq θ
          rw [hs0] at this; nlinarith [sq_abs (cos θ), abs_nonneg (cos θ)]
        linarith [sin_pi_div_p_lt_one hp]
      · have hsn : sin θ < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0
        rw [if_pos (by linarith), if_neg (not_le_of_gt hsn)]; ring
  · simp only [if_neg h1]

private lemma hpFn_bound {p : ℝ} (hp : 2 < p) (θ : ℝ) : |hpFn p θ| ≤ p * cotAlpha p := by
  unfold hpFn
  have hpc : 0 ≤ p * cotAlpha p := mul_nonneg (by linarith) (cotAlpha_pos hp).le
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_nonneg hpc, abs_one, mul_one]
    exact mul_le_of_le_one_right hpc (abs_sin_le_one _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hpc, abs_neg, abs_one, mul_one]
    exact mul_le_of_le_one_right hpc (abs_sin_le_one _)
  · rw [abs_zero]; exact hpc

private lemma h_bound {p : ℝ} (hp : 2 < p) (θ : ℝ) : |h p θ| ≤ cotAlpha p := by
  unfold h
  have hc : 0 ≤ cotAlpha p := (cotAlpha_pos hp).le
  split_ifs
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  · simp [abs_of_nonneg hc]

private lemma sin_arcsin_abs_cos_eq {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    h p θ = if arcsin |cos θ| ≤ π / p then cotAlpha p * cos (p * arcsin |cos θ|)
            else -cotAlpha p := by
  unfold h
  have hpi : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
  have hiff : |cos θ| ≤ sin (π / p) ↔ arcsin |cos θ| ≤ π / p := by
    constructor
    · intro hle
      calc arcsin |cos θ| ≤ arcsin (sin (π / p)) := arcsin_le_arcsin hle
        _ = π / p := arcsin_sin hpi.1 hpi.2
    · intro hle
      have hc : |cos θ| ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg (cos θ)], abs_cos_le_one θ⟩
      calc |cos θ| = sin (arcsin |cos θ|) := (sin_arcsin hc.1 hc.2).symm
        _ ≤ sin (π / p) := sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [arcsin_nonneg.mpr (abs_nonneg (cos θ)), pi_pos])
            (pi_div_p_lt_pi_div_two hp).le hle
  simp only [hiff]
  by_cases hc : 0 ≤ cos θ
  · rw [abs_of_nonneg hc]
  · push Not at hc
    rw [abs_of_neg hc, arcsin_neg, mul_neg, cos_neg]

private lemma x_mul_cot_strictAntiOn :
    StrictAntiOn (fun x : ℝ => x * (cos x / sin x)) (Set.Ioo 0 π) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) π,
      HasDerivAt (fun x : ℝ => x * (cos x / sin x))
        ((sin x * cos x - x) / (sin x) ^ 2) x := by
    intro x hx
    have hsin : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have h1 : HasDerivAt (fun x : ℝ => cos x / sin x) (-1 / (sin x) ^ 2) x := by
      refine ((hasDerivAt_cos x).div (hasDerivAt_sin x) hsin).congr_deriv ?_
      have hsq : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
      congr 1; nlinarith [hsq]
    refine ((hasDerivAt_id x).mul h1).congr_deriv ?_
    simp only [id_eq]
    field_simp [hsin]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
  · exact (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    have hsin2 : 0 < (sin x) ^ 2 := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    have hnum : sin x * cos x - x < 0 := by
      have hlt : sin (2 * x) < 2 * x := sin_lt (by linarith [hx.1])
      rw [sin_two_mul] at hlt; linarith
    exact div_neg_of_neg_of_pos hnum hsin2

private lemma g_nonneg_on {p : ℝ} (hp : 2 < p) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π / p) :
    0 ≤ cotAlpha p * cos (p * v) + (sin v / sin (alpha p)) ^ p - 1 := by
  set α := alpha p
  set g : ℝ → ℝ := fun u => cotAlpha p * cos (p * u) + (sin u / sin α) ^ p - 1
  have hα0 : 0 < α := alpha_pos hp
  have hα1 : α < π / p := by
    unfold α alpha; have := pi_pos; have hpos : 0 < p := by linarith
    rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith
  have hsinα : 0 < sin α := sin_alpha_pos hp
  have hcosα : 0 < cos α := cos_alpha_pos hp
  have hga : g α = 0 := by
    have hsinα' : sin (π / (2 * p)) ≠ 0 := by simpa [α, alpha] using hsinα.ne'
    simp only [g, α, alpha]
    have hpa : p * (π / (2 * p)) = π / 2 := by field_simp [show p ≠ 0 by linarith]
    rw [hpa, cos_pi_div_two, mul_zero, zero_add, div_self hsinα', one_rpow, sub_self]
  -- Derivative of g on (0, π / p)
  have hgd : ∀ u ∈ Set.Ioo 0 (π / p),
      HasDerivAt g
        ((p / sin α) * ((sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u))) u := by
    intro u hu
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_div_p_lt_pi_div_two hp, pi_pos])
    have hd1 : HasDerivAt (fun u => cotAlpha p * cos (p * u))
        (cotAlpha p * (-sin (p * u) * p)) u := by
      have hlin : HasDerivAt (fun u : ℝ => p * u) p u := by
        simpa using (hasDerivAt_id u).const_mul p
      exact ((hasDerivAt_cos (p * u)).comp u hlin).const_mul _
    have hd2 : HasDerivAt (fun u => (sin u / sin α) ^ p)
        (cos u / sin α * p * (sin u / sin α) ^ (p - 1)) u := by
      have hlin : HasDerivAt (fun u : ℝ => sin u / sin α) (cos u / sin α) u :=
        (hasDerivAt_sin u).div_const (sin α)
      exact hlin.rpow_const (p := p) (Or.inl (div_pos hsu hsinα).ne')
    refine ((hd1.add hd2).sub_const 1).congr_deriv ?_
    have hcot : cotAlpha p = cos α / sin α := rfl
    rw [hcot]
    ring
  -- Log-ratio q(u) = (p-1) log(sin u) + log(cos u) - log(sin(p u)) is strictly increasing on (0, π/p)
  set q : ℝ → ℝ := fun u => (p - 1) * log (sin u) + log (cos u) - log (sin (p * u))
  have hqd : ∀ u ∈ Set.Ioo 0 (π / p),
      HasDerivAt q ((p - 2) * (cos u / sin u) +
        (2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u)))) u := by
    intro u hu
    have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
    have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
    have hpu_lt : p * u < π := by
      have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
      rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
    have hspu : 0 < sin (p * u) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hu.1) hpu_lt
    have hs2u : 0 < sin (2 * u) := sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu_pi2])
    have h1 : HasDerivAt (fun u => (p - 1) * log (sin u)) ((p - 1) * (cos u / sin u)) u :=
      ((hasDerivAt_sin u).log hsu.ne').const_mul _
    have h2 : HasDerivAt (fun u => log (cos u)) (-sin u / cos u) u :=
      (hasDerivAt_cos u).log hcu.ne'
    have h3 : HasDerivAt (fun u => log (sin (p * u))) (cos (p * u) * p / sin (p * u)) u := by
      have hlin : HasDerivAt (fun u : ℝ => p * u) p u := by
        simpa using (hasDerivAt_id u).const_mul p
      exact (((hasDerivAt_sin (p * u)).comp u hlin).log hspu.ne')
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have hcot2 : cos u / sin u - sin u / cos u = 2 * (cos (2 * u) / sin (2 * u)) := by
      rw [sin_two_mul, cos_two_mul]
      have hsq : cos u ^ 2 - sin u ^ 2 = 2 * cos u ^ 2 - 1 := by linarith [sin_sq_add_cos_sq u]
      rw [← hsq]
      field_simp [hsu.ne', hcu.ne']
    calc (p - 1) * (cos u / sin u) + -sin u / cos u - cos (p * u) * p / sin (p * u)
        = (p - 2) * (cos u / sin u) + (cos u / sin u - sin u / cos u) - p * (cos (p * u) / sin (p * u)) := by ring
      _ = (p - 2) * (cos u / sin u) + (2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u))) := by
          rw [hcot2]; ring
  have hq_mono : StrictMonoOn q (Set.Ioo 0 (π / p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / p))
    · exact fun u hu => (hqd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      rw [(hqd u hu).deriv]
      have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
      have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
      have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
      have hpu_lt : p * u < π := by
        have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
        rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
      have h2u_lt_pu : 2 * u < p * u := by nlinarith [hu.1]
      have hcot_cmp := x_mul_cot_strictAntiOn
        ⟨by linarith [hu.1], lt_trans h2u_lt_pu hpu_lt⟩
        ⟨mul_pos (by linarith) hu.1, hpu_lt⟩ h2u_lt_pu
      have hterm2 : 0 < 2 * (cos (2 * u) / sin (2 * u)) - p * (cos (p * u) / sin (p * u)) := by
        have h1 : (p * u) * (cos (p * u) / sin (p * u)) < (2 * u) * (cos (2 * u) / sin (2 * u)) := hcot_cmp
        have h2 : p * (cos (p * u) / sin (p * u)) < 2 * (cos (2 * u) / sin (2 * u)) := by
          nlinarith [hu.1]
        linarith
      have hterm1 : 0 < (p - 2) * (cos u / sin u) :=
        mul_pos (by linarith) (div_pos hcu hsu)
      linarith
  have hsign : ∀ u ∈ Set.Ioo 0 (π / p),
      (u < α → (sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u) < 0) ∧
      (α < u → 0 < (sin u / sin α) ^ (p - 1) * cos u - cos α * sin (p * u)) := by
    intro u hu
    have hu_pi2 : u < π / 2 := lt_trans hu.2 (pi_div_p_lt_pi_div_two hp)
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu_pi2, pi_pos])
    have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_pi2⟩
    have hpu_lt : p * u < π := by
      have := mul_lt_mul_of_pos_left hu.2 (by linarith : 0 < p)
      rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
    have hspu : 0 < sin (p * u) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hu.1) hpu_lt
    have hexp_q : ∀ w ∈ Set.Ioo 0 (π / p),
        exp (q w) = (sin w) ^ (p - 1) * cos w / sin (p * w) := by
      intro w hw
      have hw_pi2 : w < π / 2 := lt_trans hw.2 (pi_div_p_lt_pi_div_two hp)
      have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw_pi2, pi_pos])
      have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [hw.1, pi_pos], hw_pi2⟩
      have hpw_lt : p * w < π := by
        have := mul_lt_mul_of_pos_left hw.2 (by linarith : 0 < p)
        rwa [mul_div_cancel₀ _ (by linarith : p ≠ 0)] at this
      have hspw : 0 < sin (p * w) := sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hw.1) hpw_lt
      simp only [q, exp_sub, exp_add, exp_log hcw, exp_log hspw]
      rw [mul_comm (p - 1), ← rpow_def_of_pos hsw]
    have hqa : exp (q α) = (sin α) ^ (p - 1) * cos α := by
      rw [hexp_q α ⟨hα0, hα1⟩]
      have hpa : p * α = π / 2 := by unfold α alpha; field_simp [show p ≠ 0 by linarith]
      rw [hpa, sin_pi_div_two, div_one]
    have hqu := hexp_q u hu
    have hdiv_rpow : (sin u / sin α) ^ (p - 1) = (sin u) ^ (p - 1) / (sin α) ^ (p - 1) :=
      div_rpow hsu.le hsinα.le (p - 1)
    have hpos_sa : 0 < (sin α) ^ (p - 1) := rpow_pos_of_pos hsinα (p - 1)
    constructor
    · intro hlt
      have h1 : exp (q u) < exp (q α) := exp_lt_exp.mpr (hq_mono hu ⟨hα0, hα1⟩ hlt)
      rw [hqu, hqa, div_lt_iff₀ hspu] at h1
      rw [hdiv_rpow, sub_lt_zero]
      have h2 := div_lt_iff₀ hpos_sa |>.mpr (show (sin u) ^ (p - 1) * cos u < cos α * sin (p * u) * (sin α) ^ (p - 1) by nlinarith)
      rwa [div_mul_eq_mul_div]
    · intro hgt
      have h1 : exp (q α) < exp (q u) := exp_lt_exp.mpr (hq_mono ⟨hα0, hα1⟩ hu hgt)
      rw [hqu, hqa, lt_div_iff₀ hspu] at h1
      rw [hdiv_rpow, sub_pos]
      have h2 := lt_div_iff₀ hpos_sa |>.mpr (show cos α * sin (p * u) * (sin α) ^ (p - 1) < (sin u) ^ (p - 1) * cos u by nlinarith)
      rwa [div_mul_eq_mul_div]
  have hg_cont : ContinuousOn g (Set.Icc 0 (π / p)) := by
    apply Continuous.continuousOn
    refine ((((continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).add ?_).sub
      continuous_const)
    exact (continuous_sin.div_const _).rpow_const (fun _ => Or.inr (by linarith))
  have hfactor : 0 < p / sin α := div_pos (by linarith) hsinα
  rcases le_or_gt v α with hva | hav
  · have hanti : AntitoneOn g (Set.Icc 0 α) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 α)
      · exact hg_cont.mono (Set.Icc_subset_Icc_right hα1.le)
      · intro u hu; rw [interior_Icc] at hu
        exact (hgd u ⟨hu.1, lt_trans hu.2 hα1⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hgd u ⟨hu.1, lt_trans hu.2 hα1⟩).deriv]
        exact (mul_neg_of_pos_of_neg hfactor ((hsign u ⟨hu.1, lt_trans hu.2 hα1⟩).1 hu.2)).le
    have := hanti ⟨hv0, hva⟩ ⟨hα0.le, le_rfl⟩ hva
    linarith [hga]
  · have hmono : MonotoneOn g (Set.Icc α (π / p)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc α (π / p))
      · exact hg_cont.mono (Set.Icc_subset_Icc_left hα0.le)
      · intro u hu; rw [interior_Icc] at hu
        exact (hgd u ⟨lt_trans hα0 hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hgd u ⟨lt_trans hα0 hu.1, hu.2⟩).deriv]
        exact (mul_pos hfactor ((hsign u ⟨lt_trans hα0 hu.1, hu.2⟩).2 hu.1)).le
    have := hmono ⟨le_rfl, hα1.le⟩ ⟨hav.le, hv1⟩ hav.le
    linarith [hga]

private lemma majorant_le_h {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    1 - (OMA.S_mo_255268_c2.sharpConst p * |cos θ|) ^ p ≤ h p θ := by
  rw [sharpConst_eq_inv_sin hp, sin_arcsin_abs_cos_eq hp θ]
  set v := arcsin |cos θ|
  have hv0 : 0 ≤ v := arcsin_nonneg.mpr (abs_nonneg _)
  have hv_pi2 : v ≤ π / 2 := arcsin_le_pi_div_two _
  have hsv : sin v = |cos θ| :=
    sin_arcsin (by linarith [abs_nonneg (cos θ)]) (abs_cos_le_one θ)
  rw [← hsv, one_div_mul_eq_div]
  split_ifs with hv1
  · linarith [g_nonneg_on hp hv0 hv1]
  · push Not at hv1
    have hend := g_nonneg_on hp (pi_div_p_pos hp).le le_rfl
    have hpp : p * (π / p) = π := mul_div_cancel₀ _ (by linarith)
    rw [hpp, cos_pi, mul_neg_one] at hend
    have hsin_le : sin (π / p) ≤ sin v :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_div_p_pos hp, pi_pos]) hv_pi2 hv1.le
    have hpow_le : (sin (π / p) / sin (alpha p)) ^ p ≤ (sin v / sin (alpha p)) ^ p :=
      rpow_le_rpow (div_nonneg (sin_pi_div_p_pos hp).le (sin_alpha_pos hp).le)
        (div_le_div_of_nonneg_right hsin_le (sin_alpha_pos hp).le) (by linarith)
    linarith

/-! ### Part 3: Regularity of `h`, `hpFn`, and averaged `C²` smoothing `hEps` -/

private lemma hasDerivAt_h {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (h p) (hpFn p θ) θ := by
  set f1 : ℝ → ℝ := fun x => cotAlpha p * cos (p * arcsin (cos x))
  have hcos_lt_one_of_le : ∀ {x : ℝ}, |cos x| ≤ sin (π / p) → |cos x| < 1 := fun hx =>
    lt_of_le_of_lt hx (sin_pi_div_p_lt_one hp)
  have hf1_deriv : ∀ {x : ℝ}, |cos x| < 1 →
      HasDerivAt f1 (p * cotAlpha p * sin (p * arcsin (cos x)) *
        (if 0 ≤ sin x then 1 else -1)) x := by
    intro x hx
    have hsq : 1 - (cos x) ^ 2 = (sin x) ^ 2 := by linarith [sin_sq_add_cos_sq x]
    have hsin_ne : sin x ≠ 0 := by
      intro h0; rw [h0] at hsq; have : |cos x| = 1 := by
        nlinarith [sq_abs (cos x), abs_nonneg (cos x)]
      linarith
    have h1 : HasDerivAt (fun x => arcsin (cos x))
        ((√(1 - (cos x) ^ 2))⁻¹ * (-sin x)) x := by
      have ha := (hasDerivAt_arcsin (by linarith [neg_abs_le (cos x), hx])
        (by linarith [le_abs_self (cos x), hx])).comp x (hasDerivAt_cos x)
      exact ha.congr_deriv (by rw [one_div])
    have h2 : HasDerivAt (fun x => cos (p * arcsin (cos x)))
        (-sin (p * arcsin (cos x)) * (p * ((√(1 - (cos x) ^ 2))⁻¹ * (-sin x)))) x :=
      (hasDerivAt_cos _).comp x (h1.const_mul p)
    refine (h2.const_mul (cotAlpha p)).congr_deriv ?_
    rw [hsq, sqrt_sq_eq_abs]
    by_cases hs : 0 ≤ sin x
    · rw [if_pos hs, abs_of_nonneg hs]; field_simp [hsin_ne]
    · push Not at hs
      rw [if_neg (not_le_of_gt hs), abs_of_neg hs]; field_simp [hsin_ne]
  by_cases hlt : |cos θ| < sin (π / p)
  · have hopen : ∀ᶠ x in 𝓝 θ, |cos x| < sin (π / p) :=
      (isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt
    have heq : h p =ᶠ[𝓝 θ] f1 := hopen.mono (fun x hx => by unfold h; rw [if_pos hx.le])
    have hd := hf1_deriv (lt_trans hlt (sin_pi_div_p_lt_one hp))
    have hval : hpFn p θ = p * cotAlpha p * sin (p * arcsin (cos θ)) *
        (if 0 ≤ sin θ then 1 else -1) := by unfold hpFn; rw [if_pos hlt.le]
    rw [hval]; exact hd.congr_of_eventuallyEq heq
  · push Not at hlt
    by_cases hgt : sin (π / p) < |cos θ|
    · have hopen : ∀ᶠ x in 𝓝 θ, sin (π / p) < |cos x| :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have heq : h p =ᶠ[𝓝 θ] fun _ => -cotAlpha p :=
        hopen.mono (fun x hx => by unfold h; rw [if_neg (not_le_of_gt hx)])
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_neg (not_le_of_gt hgt)]
      rw [hval]; exact (hasDerivAt_const θ (-cotAlpha p)).congr_of_eventuallyEq heq
    · have heq_b : |cos θ| = sin (π / p) := le_antisymm (not_lt.mp hgt) hlt
      have hsin_pa : sin (p * arcsin (cos θ)) = 0 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), sin_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), sin_neg, sin_pi, neg_zero]
      have hcos_pa : cos (p * arcsin (cos θ)) = -1 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), cos_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), cos_neg, cos_pi]
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_pos heq_b.le, hsin_pa]; ring
      have hf1d : HasDerivAt f1 0 θ := by
        have := hf1_deriv (hcos_lt_one_of_le heq_b.le)
        rwa [hsin_pa, mul_zero, zero_mul] at this
      have hhθ : h p θ = -cotAlpha p := by unfold h; rw [if_pos heq_b.le, hcos_pa]; ring
      have hf1θ : f1 θ = -cotAlpha p := by simp [f1, hcos_pa]
      rw [hval, hasDerivAt_iff_isLittleO]
      rw [hasDerivAt_iff_isLittleO] at hf1d
      exact (Asymptotics.isLittleO_iff.mpr fun c hc => by
        filter_upwards [Asymptotics.isLittleO_iff.mp hf1d hc] with x hx
        simp only [hhθ] at hx ⊢
        unfold h
        split_ifs
        · simpa [f1, hf1θ] using hx
        · simp only [sub_self, smul_zero, norm_zero]; exact mul_nonneg hc.le (norm_nonneg (x - θ)))

private lemma continuous_hpFn {p : ℝ} (hp : 2 < p) : Continuous (hpFn p) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hlt : |cos θ| < sin (π / p)
  · have hsin_ne : sin θ ≠ 0 := by
      intro h0; have := sin_sq_add_cos_sq θ; rw [h0] at this
      have : |cos θ| = 1 := by nlinarith [sq_abs (cos θ), abs_nonneg (cos θ)]
      linarith [sin_pi_div_p_lt_one hp]
    have hopen : ∀ᶠ x in 𝓝 θ, |cos x| < sin (π / p) ∧
        (if 0 ≤ sin x then (1 : ℝ) else -1) = (if 0 ≤ sin θ then 1 else -1) := by
      have h1 := (isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt
      rcases lt_or_gt_of_ne hsin_ne with hs | hs
      · have h2 := (isOpen_lt continuous_sin continuous_const).mem_nhds hs
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨hx1, by rw [if_neg (not_le_of_gt hx2), if_neg (not_le_of_gt hs)]⟩
      · have h2 := (isOpen_lt continuous_const continuous_sin).mem_nhds hs
        filter_upwards [h1, h2] with x hx1 hx2
        exact ⟨hx1, by rw [if_pos hx2.le, if_pos hs.le]⟩
    have hc_fn : Continuous (fun x => p * cotAlpha p * sin (p * arcsin (cos x)) *
        (if 0 ≤ sin θ then (1 : ℝ) else -1)) :=
      ((continuous_sin.comp (continuous_const.mul (continuous_arcsin.comp continuous_cos))).const_mul _).mul continuous_const
    exact hc_fn.continuousAt.congr (hopen.mono fun x ⟨hx1, hx2⟩ => by
      unfold hpFn; rw [if_pos hx1.le, hx2])
  · push Not at hlt
    by_cases hgt : sin (π / p) < |cos θ|
    · have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      exact continuousAt_const.congr (Filter.Eventually.mono hopen fun x hx => by
        unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos x| from hx))])
    · have heq_b : |cos θ| = sin (π / p) := le_antisymm (not_lt.mp hgt) hlt
      have hsin_pa : sin (p * arcsin (cos θ)) = 0 := by
        have hpi_mem : π / p ∈ Set.Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_div_p_pos hp, pi_pos], (pi_div_p_lt_pi_div_two hp).le⟩
        rcases eq_or_eq_neg_of_abs_eq heq_b with hc | hc
        · rw [hc, arcsin_sin hpi_mem.1 hpi_mem.2, mul_div_cancel₀ _ (by linarith), sin_pi]
        · rw [hc, arcsin_neg, arcsin_sin hpi_mem.1 hpi_mem.2, mul_neg,
            mul_div_cancel₀ _ (by linarith), sin_neg, sin_pi, neg_zero]
      have hval : hpFn p θ = 0 := by unfold hpFn; rw [if_pos heq_b.le, hsin_pa]; ring
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hc0 : Continuous (fun x => |p * cotAlpha p * sin (p * arcsin (cos x))|) :=
        continuous_abs.comp ((continuous_sin.comp
          (continuous_const.mul (continuous_arcsin.comp continuous_cos))).const_mul _)
      have h0 : |p * cotAlpha p * sin (p * arcsin (cos θ))| = 0 := by rw [hsin_pa]; simp
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hc0.continuousAt ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hx' := hδ_spec hx
      rw [h0, Real.dist_eq, sub_zero, abs_abs] at hx'
      rw [hval, Real.dist_eq, sub_zero]
      unfold hpFn
      split_ifs
      · simpa [abs_mul] using hx'
      · simpa [abs_mul] using hx'
      · rw [abs_zero]; exact hε

private lemma continuous_h {p : ℝ} (hp : 2 < p) : Continuous (h p) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_h hp θ).continuousAt

/-- `F(θ) = h'(θ) + p² ∫₀^θ h(s) ds` is antitone on `ℝ`. -/
private noncomputable def F_antitone_aux (p θ : ℝ) : ℝ :=
  hpFn p θ + p ^ 2 * ∫ s in (0 : ℝ)..θ, h p s

private lemma F_aux_add_pi {p : ℝ} (hp : 2 < p) (θ : ℝ) :
    F_antitone_aux p (θ + π) - F_antitone_aux p θ =
      p ^ 2 * ∫ s in (0 : ℝ)..π, h p s := by
  unfold F_antitone_aux
  rw [hpFn_periodic hp θ]
  have hc := continuous_h hp
  have h1 : (∫ s in (0 : ℝ)..(θ + π), h p s) - ∫ s in (0 : ℝ)..θ, h p s =
      ∫ s in θ..(θ + π), h p s := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 θ) (hc.intervalIntegrable (μ := volume) θ (θ + π))
    linarith
  have h2 : ∫ s in θ..(θ + π), h p s = ∫ s in (0 : ℝ)..π, h p s := by
    have := Function.Periodic.intervalIntegral_add_eq (h_periodic p) θ 0
    simpa [zero_add] using this
  rw [← h2, ← h1]; ring

private lemma F_aux_antitoneOn_Icc {p : ℝ} (hp : 2 < p) :
    AntitoneOn (F_antitone_aux p) (Set.Icc 0 π) := by
  set t1 := π / 2 - π / p
  set t2 := π / 2 + π / p
  have ht1_pos : 0 < t1 := by unfold t1; linarith [pi_div_p_lt_pi_div_two hp]
  have ht1_lt_t2 : t1 < t2 := by unfold t1 t2; linarith [pi_div_p_pos hp]
  have ht2_lt_pi : t2 < π := by unfold t2; linarith [pi_div_p_lt_pi_div_two hp]
  have hc_h := continuous_h hp
  have hc_F : Continuous (F_antitone_aux p) := by
    unfold F_antitone_aux
    refine (continuous_hpFn hp).add (continuous_const.mul ?_)
    exact intervalIntegral.continuous_primitive (fun a b => hc_h.intervalIntegrable a b) 0
  have hI_deriv : ∀ x : ℝ, HasDerivAt (fun θ => p ^ 2 * ∫ s in (0 : ℝ)..θ, h p s)
      (p ^ 2 * h p x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hc_h.intervalIntegrable 0 x)
      (hc_h.stronglyMeasurableAtFilter volume (𝓝 x)) hc_h.continuousAt).const_mul _
  have hsin_t1 : sin (π / p) = cos t1 := by
    unfold t1; rw [cos_pi_div_two_sub]
  have hcos_gt : ∀ x, (x ∈ Set.Ioo 0 t1 ∨ x ∈ Set.Ioo t2 π) → sin (π / p) < |cos x| := by
    intro x hx
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    rcases hx with ⟨h0, h1⟩ | ⟨h2, hpi⟩
    · rw [abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_div_p_pos hp, ht1_eq]⟩), hsin_t1]
      exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [pi_div_p_pos hp, ht1_eq]) h1
    · have hcn : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [pi_div_p_pos hp, ht2_eq]) (by linarith [pi_pos])
      rw [abs_of_neg hcn, ← cos_pi_sub, hsin_t1]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_div_p_pos hp, ht1_eq])
        (by linarith [ht1_eq, ht2_eq])
  have hcos_lt : ∀ x ∈ Set.Ioo t1 t2, |cos x| < sin (π / p) := by
    intro x ⟨h1, h2⟩
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    have h1' : π / 2 - x < π / p := by linarith
    have h2' : -(π / p) < π / 2 - x := by linarith
    have habs : |π / 2 - x| < π / p := abs_lt.mpr ⟨h2', h1'⟩
    have hcos_eq : cos x = sin (π / 2 - x) := (sin_pi_div_two_sub x).symm
    rw [hcos_eq, show |sin (π / 2 - x)| = sin |π / 2 - x| from
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_div_p_lt_pi_div_two hp, habs])]
    exact sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_div_p_lt_pi_div_two hp, abs_nonneg (π / 2 - x)])
      (pi_div_p_lt_pi_div_two hp).le habs
  have hanti1 : AntitoneOn (F_antitone_aux p) (Set.Icc 0 t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t1) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds
        (hcos_gt x (Or.inl hx))
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hgt := hcos_gt x (Or.inl hx)
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      have hderiv : deriv (F_antitone_aux p) x = 0 + p ^ 2 * h p x := (hd_hp.add (hI_deriv x)).deriv
      rw [hderiv, zero_add]
      unfold h; rw [if_neg (not_le_of_gt hgt)]
      have := cotAlpha_pos hp; nlinarith
  have hanti2 : AntitoneOn (F_antitone_aux p) (Set.Icc t1 t2) := by
    have ht1_eq : t1 = π / 2 - π / p := rfl
    have ht2_eq : t2 = π / 2 + π / p := rfl
    apply antitoneOn_of_deriv_nonpos (convex_Icc t1 t2) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hlt := hcos_lt x hx
      have hx0 : 0 < x := by linarith [hx.1, ht1_pos]
      have hxpi : x < π := by linarith [hx.2, ht2_lt_pi]
      have hopen : ∀ᶠ y in 𝓝 x, |cos y| < sin (π / p) ∧ 0 < y ∧ y < π := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt,
          isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩] with y hy1 hy2
        exact ⟨hy1, hy2.1, hy2.2⟩
      have heq : hpFn p =ᶠ[𝓝 x] fun y => p * cotAlpha p * sin (p * (π / 2 - y)) := by
        filter_upwards [hopen] with y ⟨hy1, hy2, hy3⟩
        unfold hpFn
        have hs : 0 ≤ sin y := (sin_pos_of_pos_of_lt_pi hy2 hy3).le
        have harc : arcsin (cos y) = π / 2 - y := by
          rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
        rw [if_pos hy1.le, if_pos hs, mul_one, harc]
      have hd_hp : HasDerivAt (hpFn p) (-(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x)))) x := by
        have hlin : HasDerivAt (fun y : ℝ => p * (π / 2 - y)) (-p) x := by
          have := ((hasDerivAt_const x (π / 2)).sub (hasDerivAt_id x)).const_mul p
          simpa using this
        have h1 := ((hasDerivAt_sin (p * (π / 2 - x))).comp x hlin).const_mul (p * cotAlpha p)
        exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hlt := hcos_lt x hx
      have hx0 : 0 < x := by linarith [hx.1, ht1_pos]
      have hxpi : x < π := by linarith [hx.2, ht2_lt_pi]
      have hopen : ∀ᶠ y in 𝓝 x, |cos y| < sin (π / p) ∧ 0 < y ∧ y < π := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_cos) continuous_const).mem_nhds hlt,
          isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩] with y hy1 hy2
        exact ⟨hy1, hy2.1, hy2.2⟩
      have heq : hpFn p =ᶠ[𝓝 x] fun y => p * cotAlpha p * sin (p * (π / 2 - y)) := by
        filter_upwards [hopen] with y ⟨hy1, hy2, hy3⟩
        unfold hpFn
        have hs : 0 ≤ sin y := (sin_pos_of_pos_of_lt_pi hy2 hy3).le
        have harc : arcsin (cos y) = π / 2 - y := by
          rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
        rw [if_pos hy1.le, if_pos hs, mul_one, harc]
      have hd_hp : HasDerivAt (hpFn p) (-(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x)))) x := by
        have hlin : HasDerivAt (fun y : ℝ => p * (π / 2 - y)) (-p) x := by
          have := ((hasDerivAt_const x (π / 2)).sub (hasDerivAt_id x)).const_mul p
          simpa using this
        have h1 := ((hasDerivAt_sin (p * (π / 2 - x))).comp x hlin).const_mul (p * cotAlpha p)
        exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)
      have hderiv : deriv (F_antitone_aux p) x =
          -(p ^ 2 * cotAlpha p * cos (p * (π / 2 - x))) + p ^ 2 * h p x :=
        (hd_hp.add (hI_deriv x)).deriv
      have harc : arcsin (cos x) = π / 2 - x := by
        rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
      rw [hderiv]; unfold h; rw [if_pos hlt.le, harc]; linarith
  have hanti3 : AntitoneOn (F_antitone_aux p) (Set.Icc t2 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t2 π) hc_F.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds
        (hcos_gt x (Or.inr hx))
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      exact (hd_hp.add (hI_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hgt := hcos_gt x (Or.inr hx)
      have hopen := (isOpen_lt continuous_const (continuous_abs.comp continuous_cos)).mem_nhds hgt
      have hd_hp : HasDerivAt (hpFn p) 0 x :=
        (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.Eventually.mono hopen fun y hy => by unfold hpFn; rw [if_neg (not_le_of_gt (show sin (π / p) < |cos y| from hy))])
      have hderiv : deriv (F_antitone_aux p) x = 0 + p ^ 2 * h p x := (hd_hp.add (hI_deriv x)).deriv
      rw [hderiv, zero_add]
      unfold h; rw [if_neg (not_le_of_gt hgt)]
      have := cotAlpha_pos hp; nlinarith
  intro a ha b hb hab
  rcases le_or_gt b t1 with hbt1 | ht1b
  · exact hanti1 ⟨ha.1, le_trans hab hbt1⟩ ⟨hb.1, hbt1⟩ hab
  · rcases le_or_gt a t1 with hat1 | ht1a
    · have h1 := hanti1 ⟨ha.1, hat1⟩ ⟨ht1_pos.le, le_rfl⟩ hat1
      rcases le_or_gt b t2 with hbt2 | ht2b
      · exact le_trans (hanti2 ⟨le_rfl, ht1_lt_t2.le⟩ ⟨ht1b.le, hbt2⟩ ht1b.le) h1
      · have h2 := hanti2 ⟨le_rfl, ht1_lt_t2.le⟩ ⟨ht1_lt_t2.le, le_rfl⟩ ht1_lt_t2.le
        have h3 := hanti3 ⟨le_rfl, ht2_lt_pi.le⟩ ⟨ht2b.le, hb.2⟩ ht2b.le
        linarith
    · rcases le_or_gt b t2 with hbt2 | ht2b
      · exact hanti2 ⟨ht1a.le, le_trans hab hbt2⟩ ⟨ht1b.le, hbt2⟩ hab
      · rcases le_or_gt a t2 with hat2 | ht2a
        · exact le_trans (hanti3 ⟨le_rfl, ht2_lt_pi.le⟩ ⟨ht2b.le, hb.2⟩ ht2b.le)
            (hanti2 ⟨ht1a.le, hat2⟩ ⟨ht1_lt_t2.le, le_rfl⟩ hat2)
        · exact hanti3 ⟨ht2a.le, ha.2⟩ ⟨ht2b.le, hb.2⟩ hab

private lemma F_aux_antitone {p : ℝ} (hp : 2 < p) : Antitone (F_antitone_aux p) := by
  set c := p ^ 2 * ∫ s in (0 : ℝ)..π, h p s
  have hc_nonpos : c ≤ 0 := by
    have h1 := F_aux_antitoneOn_Icc hp ⟨le_rfl, pi_pos.le⟩ ⟨pi_pos.le, le_rfl⟩ pi_pos.le
    have h2 := F_aux_add_pi hp 0
    rw [zero_add] at h2; linarith
  have hshift : ∀ (k : ℤ) (θ : ℝ), F_antitone_aux p (θ + k * π) = F_antitone_aux p θ + k * c := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have hstep := F_aux_add_pi hp (θ + (n : ℤ) * π)
      have hih := ih θ
      have h1 : θ + ((n : ℤ) + 1) * π = (θ + (n : ℤ) * π) + π := by push_cast; ring
      change F_antitone_aux p (θ + (((n : ℤ) + 1 : ℤ) : ℝ) * π) =
        F_antitone_aux p θ + (((n : ℤ) + 1 : ℤ) : ℝ) * c
      rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) + 1 by push_cast; rfl]
      rw [show θ + (((n : ℤ) : ℝ) + 1) * π = (θ + ((n : ℤ) : ℝ) * π) + π by ring]
      linarith
    | pred n ih =>
      intro θ
      have hstep := F_aux_add_pi hp (θ + (-(n : ℤ) - 1) * π)
      have hih := ih θ
      have h1 : θ + (-(n : ℤ) - 1) * π + π = θ + (-(n : ℤ)) * π := by push_cast; ring
      rw [h1] at hstep
      push_cast at hstep hih ⊢; linarith
  intro a b hab
  set k : ℤ := ⌊a / π⌋
  set m : ℤ := ⌊b / π⌋
  have hkm : k ≤ m := Int.floor_mono (div_le_div_of_nonneg_right hab pi_pos.le)
  set ra : ℝ := a - k * π
  set rb : ℝ := b - m * π
  have hra : ra ∈ Set.Icc 0 π := by
    have h1 := Int.floor_le (a / π)
    have h2 := Int.lt_floor_add_one (a / π)
    constructor
    · have := (le_div_iff₀ pi_pos).mp h1; linarith
    · have := (div_lt_iff₀ pi_pos).mp h2; linarith
  have hrb : rb ∈ Set.Icc 0 π := by
    have h1 := Int.floor_le (b / π)
    have h2 := Int.lt_floor_add_one (b / π)
    constructor
    · have := (le_div_iff₀ pi_pos).mp h1; linarith
    · have := (div_lt_iff₀ pi_pos).mp h2; linarith
  have hFa : F_antitone_aux p a = F_antitone_aux p ra + k * c := by
    have : a = ra + k * π := by ring
    rw [this, hshift]
  have hFb : F_antitone_aux p b = F_antitone_aux p rb + m * c := by
    have : b = rb + m * π := by ring
    rw [this, hshift]
  rw [hFa, hFb]
  rcases eq_or_lt_of_le hkm with heq | hlt
  · rw [heq]
    have hrarb : ra ≤ rb := by simp only [ra, rb, heq]; linarith
    linarith [F_aux_antitoneOn_Icc hp hra hrb hrarb]
  · have h1 := F_aux_antitoneOn_Icc hp ⟨le_rfl, pi_pos.le⟩ hrb hrb.1
    have h2 := F_aux_antitoneOn_Icc hp hra ⟨pi_pos.le, le_rfl⟩ hra.2
    have h3 : F_antitone_aux p π = F_antitone_aux p 0 + c := by
      have := F_aux_add_pi hp 0; rw [zero_add] at this; linarith
    have hmk : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    nlinarith

/-- Averaged `C²` smoothing of `h`. -/
private noncomputable def hEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * ∫ u in (θ - ε)..(θ + ε), h p u

private noncomputable def hpEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * (h p (θ + ε) - h p (θ - ε))

private noncomputable def hppEps (p ε θ : ℝ) : ℝ :=
  (2 * ε)⁻¹ * (hpFn p (θ + ε) - hpFn p (θ - ε))

private lemma hEps_periodic {p ε : ℝ} (θ : ℝ) : hEps p ε (θ + π) = hEps p ε θ := by
  unfold hEps
  congr 1
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2]
  have := intervalIntegral.integral_comp_add_right (h p) π (a := θ - ε) (b := θ + ε)
  simpa [h_periodic p] using this.symm

private lemma hpEps_periodic {p ε : ℝ} (θ : ℝ) : hpEps p ε (θ + π) = hpEps p ε θ := by
  unfold hpEps
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2, h_periodic p, h_periodic p]

private lemma hppEps_periodic {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    hppEps p ε (θ + π) = hppEps p ε θ := by
  unfold hppEps
  have h1 : θ + π - ε = (θ - ε) + π := by ring
  have h2 : θ + π + ε = (θ + ε) + π := by ring
  rw [h1, h2, hpFn_periodic hp, hpFn_periodic hp]

private lemma hasDerivAt_hEps {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (hEps p ε) (hpEps p ε θ) θ := by
  have hc := continuous_h hp
  have hd_add : HasDerivAt (fun t => ∫ u in (0 : ℝ)..(t + ε), h p u) (h p (θ + ε)) θ := by
    have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, h p u) (h p (θ + ε)) (θ + ε) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 (θ + ε))
        (hc.stronglyMeasurableAtFilter volume (𝓝 (θ + ε))) hc.continuousAt
    exact (h1.comp θ ((hasDerivAt_id θ).add_const ε)).congr_deriv (mul_one _)
  have hd_sub : HasDerivAt (fun t => ∫ u in (0 : ℝ)..(t - ε), h p u) (h p (θ - ε)) θ := by
    have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, h p u) (h p (θ - ε)) (θ - ε) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 (θ - ε))
        (hc.stronglyMeasurableAtFilter volume (𝓝 (θ - ε))) hc.continuousAt
    exact (h1.comp θ ((hasDerivAt_id θ).sub_const ε)).congr_deriv (mul_one _)
  have heq : (fun t => ∫ u in (t - ε)..(t + ε), h p u) =
      fun t => (∫ u in (0 : ℝ)..(t + ε), h p u) - ∫ u in (0 : ℝ)..(t - ε), h p u := by
    ext t
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (t - ε)) (hc.intervalIntegrable (μ := volume) (t - ε) (t + ε))]
  show HasDerivAt (fun t => (2 * ε)⁻¹ * ∫ u in (t - ε)..(t + ε), h p u)
    ((2 * ε)⁻¹ * (h p (θ + ε) - h p (θ - ε))) θ
  have hfun : (fun t => (2 * ε)⁻¹ * ∫ u in (t - ε)..(t + ε), h p u) =
      fun t => (2 * ε)⁻¹ * ((∫ u in (0 : ℝ)..(t + ε), h p u) - ∫ u in (0 : ℝ)..(t - ε), h p u) := by
    ext t; exact congrArg ((2 * ε)⁻¹ * ·) (congrFun heq t)
  rw [hfun]
  exact (hd_add.sub hd_sub).const_mul _

private lemma hasDerivAt_hpEps {p ε : ℝ} (hp : 2 < p) (θ : ℝ) :
    HasDerivAt (hpEps p ε) (hppEps p ε θ) θ := by
  unfold hpEps hppEps
  have h1 := (hasDerivAt_h hp (θ + ε)).comp θ ((hasDerivAt_id θ).add_const ε)
  have h2 := (hasDerivAt_h hp (θ - ε)).comp θ ((hasDerivAt_id θ).sub_const ε)
  simpa using (h1.sub h2).const_mul (2 * ε)⁻¹

private lemma continuous_hppEps {p ε : ℝ} (hp : 2 < p) : Continuous (hppEps p ε) :=
  (((continuous_hpFn hp).comp (continuous_id.add continuous_const)).sub
    ((continuous_hpFn hp).comp (continuous_id.sub continuous_const))).const_mul _

private lemma continuous_hpEps {p ε : ℝ} (hp : 2 < p) : Continuous (hpEps p ε) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_hpEps hp θ).continuousAt

private lemma continuous_hEps {p ε : ℝ} (hp : 2 < p) : Continuous (hEps p ε) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_hEps hp θ).continuousAt

private lemma hEps_superharm {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (θ : ℝ) :
    hppEps p ε θ + p ^ 2 * hEps p ε θ ≤ 0 := by
  have hc := continuous_h hp
  have hsub : (∫ u in (θ - ε)..(θ + ε), h p u) =
      (∫ u in (0 : ℝ)..(θ + ε), h p u) - ∫ u in (0 : ℝ)..(θ - ε), h p u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (θ - ε)) (hc.intervalIntegrable (μ := volume) (θ - ε) (θ + ε))]
  have hanti := F_aux_antitone hp (show θ - ε ≤ θ + ε by linarith)
  unfold F_antitone_aux at hanti
  have hval : hppEps p ε θ + p ^ 2 * hEps p ε θ =
      (2 * ε)⁻¹ * ((hpFn p (θ + ε) + p ^ 2 * ∫ s in (0 : ℝ)..(θ + ε), h p s) -
        (hpFn p (θ - ε) + p ^ 2 * ∫ s in (0 : ℝ)..(θ - ε), h p s)) := by
    unfold hppEps hEps; rw [hsub]; ring
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) (by linarith)

private lemma hEps_bounds {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ θ, |hEps p ε θ| ≤ M0) ∧
      (∀ θ, |hpEps p ε θ| ≤ M1) ∧
      (∀ θ, |hppEps p ε θ| ≤ M2) := by
  refine ⟨cotAlpha p, ε⁻¹ * cotAlpha p, ε⁻¹ * (p * cotAlpha p),
    (cotAlpha_pos hp).le, by have := cotAlpha_pos hp; positivity,
    by have := cotAlpha_pos hp; positivity, ?_, ?_, ?_⟩
  · intro θ
    unfold hEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have hle : |∫ u in (θ - ε)..(θ + ε), h p u| ≤ cotAlpha p * |(θ + ε) - (θ - ε)| := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ - ε) (b := θ + ε)
        (C := cotAlpha p) (f := h p) (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
      rwa [Real.norm_eq_abs] at h0
    have hlen : |(θ + ε) - (θ - ε)| = 2 * ε := by
      have : (θ + ε) - (θ - ε) = 2 * ε := by ring
      rw [this, abs_of_pos (by linarith)]
    rw [hlen] at hle
    calc (2 * ε)⁻¹ * |∫ u in (θ - ε)..(θ + ε), h p u|
        ≤ (2 * ε)⁻¹ * (cotAlpha p * (2 * ε)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
      _ = cotAlpha p := by field_simp [hε.ne']
  · intro θ
    unfold hpEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have h1 := abs_sub (h p (θ + ε)) (h p (θ - ε))
    have h2 := h_bound hp (θ + ε)
    have h3 := h_bound hp (θ - ε)
    calc (2 * ε)⁻¹ * |h p (θ + ε) - h p (θ - ε)|
        ≤ (2 * ε)⁻¹ * (2 * cotAlpha p) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
      _ = ε⁻¹ * cotAlpha p := by field_simp [hε.ne']
  · intro θ
    unfold hppEps
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
    have h1 := abs_sub (hpFn p (θ + ε)) (hpFn p (θ - ε))
    have h2 := hpFn_bound hp (θ + ε)
    have h3 := hpFn_bound hp (θ - ε)
    calc (2 * ε)⁻¹ * |hpFn p (θ + ε) - hpFn p (θ - ε)|
        ≤ (2 * ε)⁻¹ * (2 * (p * cotAlpha p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
      _ = ε⁻¹ * (p * cotAlpha p) := by field_simp [hε.ne']

private lemma hEps_approx {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (θ : ℝ) :
    |hEps p ε θ - h p θ| ≤ p * cotAlpha p * ε := by
  have hc := continuous_h hp
  have hlip : ∀ u : ℝ, |h p u - h p θ| ≤ p * cotAlpha p * |u - θ| := fun u => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h p) (f' := hpFn p) (s := Set.univ) (C := p * cotAlpha p)
      (fun x _ => (hasDerivAt_h hp x).hasDerivWithinAt)
      (fun x _ => hpFn_bound hp x) convex_univ (Set.mem_univ θ) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using this
  have hconst : h p θ = (2 * ε)⁻¹ * ∫ _u in (θ - ε)..(θ + ε), h p θ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hε.ne']; ring
  calc |hEps p ε θ - h p θ|
      = |(2 * ε)⁻¹ * ((∫ u in (θ - ε)..(θ + ε), h p u) -
          ∫ _u in (θ - ε)..(θ + ε), h p θ)| := by
          congr 1; unfold hEps
          have hc' : (2 * ε)⁻¹ * ∫ _u in (θ - ε)..(θ + ε), h p θ = h p θ := hconst.symm
          linarith
    _ = (2 * ε)⁻¹ * |∫ u in (θ - ε)..(θ + ε), (h p u - h p θ)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε)),
            ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
              intervalIntegrable_const]
    _ ≤ (2 * ε)⁻¹ * (p * cotAlpha p * ε * |(θ + ε) - (θ - ε)|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
          have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ - ε) (b := θ + ε)
            (C := p * cotAlpha p * ε) (f := fun u => h p u - h p θ) fun u hu => by
            rw [Set.uIoc_of_le (by linarith : θ - ε ≤ θ + ε)] at hu
            have hu' : |u - θ| ≤ ε := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
            rw [Real.norm_eq_abs]
            exact le_trans (hlip u) (mul_le_mul_of_nonneg_left hu' (by have := cotAlpha_pos hp; positivity))
          rwa [Real.norm_eq_abs] at h0
    _ = p * cotAlpha p * ε := by
          have : (θ + ε) - (θ - ε) = 2 * ε := by ring
          rw [this, abs_of_pos (by linarith)]; field_simp [hε.ne']

/-! ### Part 4: The `C²` superharmonic function `F_ε(z) = ‖z‖^p h_ε(arg z)` on `ℂ` -/

private lemma periodic_arg_shift {f : ℝ → ℝ} (hper : ∀ θ, f (θ + π) = f θ)
    {z0 w : ℂ} (hz0 : z0 ≠ 0) (hre : 0 < (w * star z0).re) :
    f (Complex.arg w) = f (Complex.arg z0 + Real.arctan ((w * star z0).im / (w * star z0).re)) := by
  have h2pi : ∀ (k : ℤ) (θ : ℝ), f (θ + k * (2 * π)) = f θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have h1 : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = ((θ + ((n : ℤ) : ℝ) * (2 * π)) + π) + π := by
        push_cast; ring
      change f (θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π)) = f θ
      rw [h1, hper, hper, ih]
    | pred n ih =>
      intro θ
      have h1 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + π + π = θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      change f (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) = f θ
      rw [← hper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)),
        ← hper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + π), h1, ih]
  set q : ℂ := w * star z0
  have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have harg_q : Complex.arg q = Real.arctan (q.im / q.re) := by
    have hlt : |Complex.arg q| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have htan : Real.tan (Complex.arg q) = q.im / q.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hq_ne]
      have hnr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
      field_simp [hnr]
    rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
  have hw_eq : w = q * z0 / (‖z0‖ ^ 2 : ℝ) := by
    have hmul : z0 * star z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_ne : ((‖z0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hz0)).ne'
    apply eq_div_of_mul_eq hnorm_ne
    rw [← hmul]; simp only [q, Complex.star_def]; ring
  have hscale_arg : Complex.arg (q * z0 / (‖z0‖ ^ 2 : ℝ)) = Complex.arg (q * z0) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul]
    exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz0))
  have harg_mul : ∃ k : ℤ, Complex.arg (q * z0) = Complex.arg q + Complex.arg z0 + k * (2 * π) := by
    have hnorm_prod : (‖q * z0‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr (mul_ne_zero hq_ne hz0)).ne'
    have hexp : Complex.exp ((Complex.arg (q * z0) : ℂ) * Complex.I) =
        Complex.exp (((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (q * z0)
      have h2 := Complex.norm_mul_exp_arg_mul_I q
      have h3 := Complex.norm_mul_exp_arg_mul_I z0
      have hprod : (‖q * z0‖ : ℂ) * Complex.exp ((Complex.arg (q * z0) : ℂ) * Complex.I) =
          (‖q * z0‖ : ℂ) * Complex.exp (((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I) := by
        rw [h1, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        calc q * z0 = ((‖q‖ : ℂ) * Complex.exp ((Complex.arg q : ℂ) * Complex.I)) *
              ((‖z0‖ : ℂ) * Complex.exp ((Complex.arg z0 : ℂ) * Complex.I)) := by rw [h2, h3]
          _ = _ := by ring
      exact mul_left_cancel₀ hnorm_prod hprod
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hcancel : (Complex.arg (q * z0) : ℂ) = ((Complex.arg q + Complex.arg z0 + k * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (Complex.arg (q * z0) : ℂ) * Complex.I
          = ((Complex.arg q + Complex.arg z0 : ℝ) : ℂ) * Complex.I + k * (2 * (π : ℂ) * Complex.I) := hk
        _ = ((Complex.arg q : ℂ) + (Complex.arg z0 : ℂ) + (k : ℂ) * (2 * (π : ℂ))) * Complex.I := by
            push_cast; ring
    exact_mod_cast hcancel
  rcases harg_mul with ⟨k, hk⟩
  rw [hw_eq, hscale_arg, hk, harg_q, add_comm (Real.arctan _), h2pi k]

private noncomputable def FEps (p ε : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ p * hEps p ε (Complex.arg z)

private noncomputable def dFEps (p ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  if z = 0 then 0 else
    let r := ‖z‖
    let a := hEps p ε (Complex.arg z)
    let b := hpEps p ε (Complex.arg z)
    (r ^ (p - 2) * (p * a * z.re - b * z.im)) • Complex.reCLM +
    (r ^ (p - 2) * (p * a * z.im + b * z.re)) • Complex.imCLM

private noncomputable def ddFEps (p ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  if z = 0 then 0 else
    let r := ‖z‖
    let a := hEps p ε (Complex.arg z)
    let b := hpEps p ε (Complex.arg z)
    let c := hppEps p ε (Complex.arg z)
    let x := z.re / r
    let y := z.im / r
    let α11 := r ^ (p - 2) * (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2)
    let α12 := r ^ (p - 2) * (p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y)
    let α22 := r ^ (p - 2) * (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2)
    Complex.reCLM.smulRight (α11 • Complex.reCLM + α12 • Complex.imCLM) +
    Complex.imCLM.smulRight (α12 • Complex.reCLM + α22 • Complex.imCLM)

private lemma dFEps_zero (p ε : ℝ) : dFEps p ε 0 = 0 := by simp [dFEps]
private lemma ddFEps_zero (p ε : ℝ) : ddFEps p ε 0 = 0 := by simp [ddFEps]

private lemma norm_dFEps_le {p ε : ℝ} {M0 M1 : ℝ} (hp : 2 < p)
    (h0 : ∀ θ, |hEps p ε θ| ≤ M0) (h1 : ∀ θ, |hpEps p ε θ| ≤ M1) (z : ℂ) :
    ‖dFEps p ε z‖ ≤ (p * M0 + M1) * ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [dFEps_zero, norm_zero, zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, le_refl]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
      have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
      positivity)
    intro w
    simp only [dFEps, if_neg hz, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
    have hre_eq : (p * hEps p ε (Complex.arg z) * z.re - hpEps p ε (Complex.arg z) * z.im) * w.re +
        (p * hEps p ε (Complex.arg z) * z.im + hpEps p ε (Complex.arg z) * z.re) * w.im =
        p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
        hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re) := by ring
    have hfactor : ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * z.re -
          hpEps p ε (Complex.arg z) * z.im) * w.re +
        ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * z.im +
          hpEps p ε (Complex.arg z) * z.re) * w.im =
        ‖z‖ ^ (p - 2) * (p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
          hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)) := by
      linarith [congrArg (‖z‖ ^ (p - 2) * ·) hre_eq]
    rw [hfactor, abs_mul, abs_of_pos (rpow_pos_of_pos hr _)]
    have hcs1 : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
      have := Complex.abs_re_le_norm (w * star z)
      simpa [Complex.mul_re, mul_comm, norm_mul] using this
    have hcs2 : |z.re * w.im - z.im * w.re| ≤ ‖z‖ * ‖w‖ := by
      have := Complex.abs_im_le_norm (w * star z)
      have him : (w * star z).im = z.re * w.im - z.im * w.re := by
        simp [Complex.mul_im]; ring
      rw [him, norm_mul, norm_star, mul_comm ‖w‖] at this
      exact this
    have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
    have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
    have htri : |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
        hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)| ≤
        (p * M0 + M1) * (‖z‖ * ‖w‖) := by
      calc _ ≤ |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im)| +
              |hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)| := abs_add_le _ _
        _ = p * |hEps p ε (Complex.arg z)| * |z.re * w.re + z.im * w.im| +
              |hpEps p ε (Complex.arg z)| * |z.re * w.im - z.im * w.re| := by
              simp [abs_mul, abs_of_pos (by linarith : 0 < p)]
        _ ≤ p * M0 * (‖z‖ * ‖w‖) + M1 * (‖z‖ * ‖w‖) := by
              gcongr
              · exact h0 _
              · exact h1 _
        _ = _ := by ring
    calc ‖z‖ ^ (p - 2) * |p * hEps p ε (Complex.arg z) * (z.re * w.re + z.im * w.im) +
            hpEps p ε (Complex.arg z) * (z.re * w.im - z.im * w.re)|
        ≤ ‖z‖ ^ (p - 2) * ((p * M0 + M1) * (‖z‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left htri (rpow_nonneg hr.le _)
      _ = (p * M0 + M1) * (‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ)) * ‖w‖ := by rw [rpow_one]; ring
      _ = (p * M0 + M1) * ‖z‖ ^ (p - 1) * ‖w‖ := by rw [← rpow_add hr]; ring_nf

private lemma bilin_bound_helper {S m11 m12 m22 : ℝ} {v w : ℂ}
    (hS : 0 ≤ S) (h11 : |m11| ≤ S) (h12 : |m12| ≤ S) (h22 : |m22| ≤ S) :
    |v.re * (m11 * w.re + m12 * w.im) + v.im * (m12 * w.re + m22 * w.im)| ≤
      2 * S * ‖v‖ * ‖w‖ := by
  have hv1 : |v.re| + |v.im| ≤ √2 * ‖v‖ := by
    have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnv]
    nlinarith [sq_abs v.re, sq_abs v.im, sq_nonneg (|v.re| - |v.im|)]
  have hw1 : |w.re| + |w.im| ≤ √2 * ‖w‖ := by
    have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnw]
    nlinarith [sq_abs w.re, sq_abs w.im, sq_nonneg (|w.re| - |w.im|)]
  have hr1 : |m11 * w.re + m12 * w.im| ≤ S * |w.re| + S * |w.im| := by
    calc |m11 * w.re + m12 * w.im| ≤ |m11 * w.re| + |m12 * w.im| := abs_add_le _ _
      _ = |m11| * |w.re| + |m12| * |w.im| := by rw [abs_mul, abs_mul]
      _ ≤ S * |w.re| + S * |w.im| := add_le_add
          (mul_le_mul_of_nonneg_right h11 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))
  have hr2 : |m12 * w.re + m22 * w.im| ≤ S * |w.re| + S * |w.im| := by
    calc |m12 * w.re + m22 * w.im| ≤ |m12 * w.re| + |m22 * w.im| := abs_add_le _ _
      _ = |m12| * |w.re| + |m22| * |w.im| := by rw [abs_mul, abs_mul]
      _ ≤ S * |w.re| + S * |w.im| := add_le_add
          (mul_le_mul_of_nonneg_right h12 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h22 (abs_nonneg _))
  calc |v.re * (m11 * w.re + m12 * w.im) + v.im * (m12 * w.re + m22 * w.im)|
      ≤ |v.re * (m11 * w.re + m12 * w.im)| + |v.im * (m12 * w.re + m22 * w.im)| := abs_add_le _ _
    _ = |v.re| * |m11 * w.re + m12 * w.im| + |v.im| * |m12 * w.re + m22 * w.im| := by rw [abs_mul, abs_mul]
    _ ≤ |v.re| * (S * |w.re| + S * |w.im|) + |v.im| * (S * |w.re| + S * |w.im|) :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
    _ = S * ((|v.re| + |v.im|) * (|w.re| + |w.im|)) := by ring
    _ ≤ S * ((√2 * ‖v‖) * (√2 * ‖w‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hv1 hw1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))) hS
    _ = S * ((√2 * √2) * ‖v‖ * ‖w‖) := by ring
    _ = 2 * S * ‖v‖ * ‖w‖ := by rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma norm_ddFEps_le {p ε : ℝ} {M0 M1 M2 : ℝ} (hp : 2 < p)
    (h0 : ∀ θ, |hEps p ε θ| ≤ M0) (h1 : ∀ θ, |hpEps p ε θ| ≤ M1)
    (h2 : ∀ θ, |hppEps p ε θ| ≤ M2) (z : ℂ) :
    ‖ddFEps p ε z‖ ≤ (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) := by
  have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _) (h0 0)
  have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (h1 0)
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (h2 0)
  by_cases hz : z = 0
  · subst hz
    rw [ddFEps_zero, norm_zero, zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
    exact le_of_eq (norm_zero (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hK : 0 ≤ (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) := by
      have hrp : 0 ≤ ‖z‖ ^ (p - 2) := rpow_nonneg hr.le _
      have hp0 : 0 ≤ p := by linarith
      nlinarith [mul_nonneg (sq_nonneg p) hM0, mul_nonneg hp0 hM1, hM2]
    have hp1_nn : 0 ≤ p - 1 := by linarith
    have hp0_nn : 0 ≤ p := by linarith
    have hpp1_nn : 0 ≤ p * (p - 1) := mul_nonneg hp0_nn hp1_nn
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg v))
    intro w
    simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    set x := z.re / ‖z‖
    set y := z.im / ‖z‖
    have hx : |x| ≤ 1 := by
      simp only [x, abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (Complex.abs_re_le_norm z)
    have hy : |y| ≤ 1 := by
      simp only [y, abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (Complex.abs_im_le_norm z)
    have ha := h0 (Complex.arg z)
    have hb := h1 (Complex.arg z)
    have hc := h2 (Complex.arg z)
    have hB :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      calc |p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y + (p * a + c) * y ^ 2|
          ≤ |p * (p - 1) * a * x ^ 2| + |2 * (p - 1) * b * (x * y)| + |(p * a + c) * y ^ 2| := by
              have t1 := abs_add_le (p * (p - 1) * a * x ^ 2 - 2 * (p - 1) * b * x * y) ((p * a + c) * y ^ 2)
              have t2 := abs_sub (p * (p - 1) * a * x ^ 2) (2 * (p - 1) * b * x * y)
              have heq_t : 2 * (p - 1) * b * x * y = 2 * (p - 1) * b * (x * y) := by ring
              rw [heq_t] at t1 t2 ⊢
              linarith
        _ ≤ p * (p - 1) * M0 * 1 + 2 * (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn, abs_of_nonneg (sq_nonneg x)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hx2 (sq_nonneg x) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (p - 1))]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by linarith)) hxy (abs_nonneg _) (mul_nonneg (by linarith) hM1)
              · rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hy2 (sq_nonneg y) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0]
    have hB12 :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      have hdiff : |x ^ 2 - y ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
      calc |p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y|
          ≤ |p * (p - 1) * a * (x * y)| + |(p - 1) * b * (x ^ 2 - y ^ 2)| + |(p * a + c) * (x * y)| := by
              have t1 := abs_sub (p * (p - 1) * a * (x * y) + (p - 1) * b * (x ^ 2 - y ^ 2)) ((p * a + c) * (x * y))
              have t2 := abs_add_le (p * (p - 1) * a * (x * y)) ((p - 1) * b * (x ^ 2 - y ^ 2))
              have hrew : p * (p - 1) * a * x * y + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * x * y =
                  p * (p - 1) * a * (x * y) + (p - 1) * b * (x ^ 2 - y ^ 2) - (p * a + c) * (x * y) := by ring
              rw [hrew]; linarith
        _ ≤ p * (p - 1) * M0 * 1 + (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hxy (abs_nonneg _) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb hp1_nn) hdiff (abs_nonneg _) (mul_nonneg hp1_nn hM1)
              · rw [abs_mul]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hxy (abs_nonneg _) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0, mul_nonneg hp0_nn hM1]
    have hB22 :
        |‖z‖ ^ (p - 2) * (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2)| ≤
          (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hr _), mul_comm _ (‖z‖ ^ (p - 2))]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.le _)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy, abs_nonneg y]
      have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, hx, hy]
      calc |p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2|
          ≤ |p * (p - 1) * a * y ^ 2| + |2 * (p - 1) * b * (x * y)| + |(p * a + c) * x ^ 2| := by
              have t1 := abs_add_le (p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * (x * y)) ((p * a + c) * x ^ 2)
              have t2 := abs_add_le (p * (p - 1) * a * y ^ 2) (2 * (p - 1) * b * (x * y))
              have hrew : p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * x * y + (p * a + c) * x ^ 2 =
                  p * (p - 1) * a * y ^ 2 + 2 * (p - 1) * b * (x * y) + (p * a + c) * x ^ 2 := by ring
              rw [hrew]; linarith
        _ ≤ p * (p - 1) * M0 * 1 + 2 * (p - 1) * M1 * 1 + (p * M0 + M2) * 1 := by
              gcongr
              · rw [abs_mul, abs_mul, abs_of_nonneg hpp1_nn, abs_of_nonneg (sq_nonneg y)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpp1_nn) hy2 (sq_nonneg y) (mul_nonneg hpp1_nn hM0)
              · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (p - 1))]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by linarith)) hxy (abs_nonneg _) (mul_nonneg (by linarith) hM1)
              · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
                have hp_ac : |p * a + c| ≤ p * M0 + M2 := by
                  calc _ ≤ |p * a| + |c| := abs_add_le _ _
                    _ = p * |a| + |c| := by rw [abs_mul, abs_of_pos (by linarith)]
                    _ ≤ p * M0 + M2 := by gcongr
                exact mul_le_mul hp_ac hx2 (sq_nonneg x) (add_nonneg (mul_nonneg hp0_nn hM0) hM2)
        _ ≤ p ^ 2 * M0 + 2 * p * M1 + M2 := by nlinarith [mul_nonneg hp0_nn hM0]
    have hS : 0 ≤ (p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2) :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg p) hM0) (mul_nonneg (by linarith) hM1)) hM2)
        (rpow_nonneg hr.le _)
    have hres := bilin_bound_helper (v := v) (w := w) hS hB hB12 hB22
    have heq2 : 2 * ((p ^ 2 * M0 + 2 * p * M1 + M2) * ‖z‖ ^ (p - 2)) * ‖v‖ * ‖w‖ =
        (2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2) * ‖z‖ ^ (p - 2) * ‖v‖ * ‖w‖ := by ring
    exact hres.trans_eq heq2

private lemma hasFDerivAt_arg_local {z0 : ℂ} (hz0 : z0 ≠ 0) :
    HasFDerivAt (fun w : ℂ => Complex.arg z0 +
      Real.arctan ((w * star z0).im / (w * star z0).re))
      ((‖z0‖ ^ 2)⁻¹ • ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM)) z0 := by
  have hr2 : 0 < ‖z0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hre0 : (z0 * star z0).re = ‖z0‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him0 : (z0 * star z0).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hmul_re : HasFDerivAt (fun w : ℂ => (w * star z0).re)
      (z0.re • Complex.reCLM + z0.im • Complex.imCLM) z0 := by
    have heq : (fun w : ℂ => (w * star z0).re) = fun w => z0.re * w.re + z0.im * w.im := by
      ext w; simp [Complex.mul_re]; ring
    rw [heq]
    exact (Complex.reCLM.hasFDerivAt.const_mul z0.re).add (Complex.imCLM.hasFDerivAt.const_mul z0.im)
  have hmul_im : HasFDerivAt (fun w : ℂ => (w * star z0).im)
      ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM) z0 := by
    have heq : (fun w : ℂ => (w * star z0).im) = fun w => (-z0.im) * w.re + z0.re * w.im := by
      ext w; simp [Complex.mul_im]; ring
    rw [heq]
    exact (Complex.reCLM.hasFDerivAt.const_mul (-z0.im)).add (Complex.imCLM.hasFDerivAt.const_mul z0.re)
  have hinv_re : HasFDerivAt (fun w : ℂ => ((w * star z0).re)⁻¹)
      ((-((z0 * star z0).re ^ 2)⁻¹) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) z0 :=
    (hasDerivAt_inv (by rw [hre0]; exact hr2.ne')).comp_hasFDerivAt z0 hmul_re
  have hdiv_raw := hmul_im.mul hinv_re
  have hdiv : HasFDerivAt (fun w : ℂ => (w * star z0).im / (w * star z0).re)
      ((z0 * star z0).im • ((-((z0 * star z0).re ^ 2)⁻¹) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) +
        ((z0 * star z0).re)⁻¹ • ((-z0.im) • Complex.reCLM + z0.re • Complex.imCLM)) z0 :=
    hdiv_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => div_eq_mul_inv _ _)
  have hatan := (Real.hasDerivAt_arctan ((z0 * star z0).im / (z0 * star z0).re)).comp_hasFDerivAt z0 hdiv
  have hadd := hatan.const_add (Complex.arg z0)
  refine hadd.congr_fderiv ?_
  ext w
  simp only [hre0, him0, zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    zero_mul]
  field_simp [hr2.ne']
  ring

private lemma hasFDerivAt_norm_rpow {q : ℝ} {z0 : ℂ} (hz0 : z0 ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖ ^ q)
      ((q * ‖z0‖ ^ (q - 2)) • (z0.re • Complex.reCLM + z0.im • Complex.imCLM)) z0 := by
  have hr : 0 < ‖z0‖ := norm_pos_iff.mpr hz0
  have hns : (fun w : ℂ => ‖w‖ ^ q) = fun w => (w.re ^ 2 + w.im ^ 2) ^ (q / 2) := by
    ext w
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, ← rpow_natCast ‖w‖ 2, ← rpow_mul (norm_nonneg w)]
    congr 1; push_cast; ring
  rw [hns]
  have hpos : z0.re ^ 2 + z0.im ^ 2 = ‖z0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd_sq : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
      ((2 * z0.re) • Complex.reCLM + (2 * z0.im) • Complex.imCLM) z0 := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := z0)).pow 2
    have h2 := (Complex.imCLM.hasFDerivAt (x := z0)).pow 2
    exact (h1.add h2).congr_fderiv (by ext w; simp [pow_one])
  have hd := (Real.hasDerivAt_rpow_const (p := q / 2)
    (Or.inl (by rw [hpos]; exact (sq_pos_of_pos hr).ne'))).comp_hasFDerivAt z0 hd_sq
  refine hd.congr_fderiv ?_
  ext w
  simp only [hpos, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  have hpow : (‖z0‖ ^ 2) ^ (q / 2 - 1) = ‖z0‖ ^ (q - 2) := by
    rw [← rpow_natCast ‖z0‖ 2, ← rpow_mul hr.le]; ring_nf
  rw [hpow]; ring

private lemma hasFDerivAt_FEps {p ε : ℝ} (hp : 2 < p) (z : ℂ) :
    HasFDerivAt (FEps p ε) (dFEps p ε z) z := by
  by_cases hz : z = 0
  · subst hz
    rw [dFEps_zero, hasFDerivAt_iff_isLittleO]
    have hM0 : 0 ≤ cotAlpha p := (cotAlpha_pos hp).le
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hr_lt : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → cotAlpha p * ‖w‖ ^ (p - 1) ≤ c := by
      have ht : Tendsto (fun r : ℝ => cotAlpha p * r ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        simpa [zero_rpow (by linarith : p - 1 ≠ 0)] using
          ((continuous_rpow_const (by linarith : 0 ≤ p - 1)).tendsto 0).const_mul (cotAlpha p)
      rcases Metric.tendsto_nhds_nhds.mp ht c hc with ⟨δ, hδ, hδs⟩
      refine ⟨δ, hδ, fun w hw => ?_⟩
      have h1 := hδs (show dist ‖w‖ 0 < δ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le
    rcases hr_lt with ⟨δ, hδ, hδs⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp only [FEps, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, sub_zero,
      ContinuousLinearMap.zero_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rpow_nonneg (norm_nonneg w) p)]
    have hbd : |hEps p ε (Complex.arg w)| ≤ cotAlpha p := by
      by_cases hε0 : 0 < ε
      · have := hEps_bounds hp hε0
        unfold hEps
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * ε))]
        have hle : |∫ u in (Complex.arg w - ε)..(Complex.arg w + ε), h p u| ≤
            cotAlpha p * |(Complex.arg w + ε) - (Complex.arg w - ε)| := by
          have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := Complex.arg w - ε) (b := Complex.arg w + ε) (C := cotAlpha p) (f := h p)
            (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
          rwa [Real.norm_eq_abs] at h0
        have hlen : |(Complex.arg w + ε) - (Complex.arg w - ε)| = 2 * ε := by
          rw [show (Complex.arg w + ε) - (Complex.arg w - ε) = 2 * ε by ring, abs_of_pos (by linarith)]
        rw [hlen] at hle
        calc (2 * ε)⁻¹ * _ ≤ (2 * ε)⁻¹ * (cotAlpha p * (2 * ε)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
          _ = cotAlpha p := by field_simp [hε0.ne']
      · unfold hEps
        rcases eq_or_lt_of_le (not_lt.mp hε0) with rfl | hneg
        · simp [hM0]
        · rw [abs_mul, abs_of_neg (inv_lt_zero.mpr (by linarith : 2 * ε < 0))]
          have hle : |∫ u in (Complex.arg w - ε)..(Complex.arg w + ε), h p u| ≤
              cotAlpha p * |(Complex.arg w + ε) - (Complex.arg w - ε)| := by
            have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := Complex.arg w - ε) (b := Complex.arg w + ε) (C := cotAlpha p) (f := h p)
              (fun u _ => by rw [Real.norm_eq_abs]; exact h_bound hp u)
            rwa [Real.norm_eq_abs] at h0
          have hlen : |(Complex.arg w + ε) - (Complex.arg w - ε)| = -(2 * ε) := by
            rw [show (Complex.arg w + ε) - (Complex.arg w - ε) = 2 * ε by ring, abs_of_neg (by linarith)]
          rw [hlen] at hle
          calc -(2 * ε)⁻¹ * _ ≤ -(2 * ε)⁻¹ * (cotAlpha p * -(2 * ε)) :=
                mul_le_mul_of_nonneg_left hle (by have := inv_lt_zero.mpr (by linarith : 2 * ε < 0); linarith)
            _ = cotAlpha p := by field_simp [hneg.ne]
    by_cases hw0 : w = 0
    · subst hw0; simp [zero_rpow (by linarith : p ≠ 0)]
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc ‖w‖ ^ p * |hEps p ε (Complex.arg w)|
          ≤ ‖w‖ ^ p * cotAlpha p := mul_le_mul_of_nonneg_left hbd (rpow_nonneg hwp.le p)
        _ = (cotAlpha p * ‖w‖ ^ (p - 1)) * ‖w‖ := by
            rw [show p = (p - 1) + 1 by ring, rpow_add hwp, rpow_one]; ring
        _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right (hδs w hw) hwp.le
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set locH : ℂ → ℝ := fun w => hEps p ε (Complex.arg z +
      Real.arctan ((w * star z).im / (w * star z).re))
    have hre_pos : 0 < (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_pos_of_pos hr
    have hopen : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos
    have heq : FEps p ε =ᶠ[𝓝 z] fun w => ‖w‖ ^ p * locH w :=
      Filter.Eventually.mono hopen fun w hw => by
        simp only [FEps, locH]
        rw [periodic_arg_shift hEps_periodic hz hw]
    have hval0 : Complex.arg z + Real.arctan ((z * star z).im / (z * star z).re) = Complex.arg z := by
      have him0 : (z * star z).im = 0 := by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [him0, zero_div, Real.arctan_zero, add_zero]
    have hd_locH : HasFDerivAt locH
        ((hpEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) •
          ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
      have harg := hasFDerivAt_arg_local hz
      have hd_h := hasDerivAt_hEps (ε := ε) hp (Complex.arg z)
      rw [← hval0] at hd_h
      have hcomp := hd_h.comp_hasFDerivAt z harg
      refine hcomp.congr_fderiv ?_
      ext w
      simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    have hd_r := hasFDerivAt_norm_rpow (q := p) hz
    have hd_prod := (hd_r.mul hd_locH).congr_of_eventuallyEq heq
    refine hd_prod.congr_fderiv ?_
    ext w
    simp only [dFEps, if_neg hz, locH, hval0, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    have hpow : ‖z‖ ^ p * (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (p - 2) := by
      rw [← rpow_natCast ‖z‖ 2, ← rpow_neg hr.le, ← rpow_add hr]; ring_nf
    linear_combination (hpEps p ε (Complex.arg z) * (-z.im * w.re + z.re * w.im)) * hpow

private lemma hasFDerivAt_dFEps_comp_basis {p ε : ℝ} (hp : 2 < p) {z : ℂ} (hz : z ≠ 0) (j : Bool) :
    HasFDerivAt (fun w : ℂ => dFEps p ε w (if j then 1 else Complex.I))
      (ContinuousLinearMap.flip (ddFEps p ε z) (if j then 1 else Complex.I)) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre_pos : 0 < (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_pos_of_pos hr
  have hopen : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re ∧ w ≠ 0 :=
    Filter.inter_mem
      ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos)
      (isOpen_ne.mem_nhds hz)
  set locA : ℂ → ℝ := fun w => hEps p ε (Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re))
  set locB : ℂ → ℝ := fun w => hpEps p ε (Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re))
  have hval0 : Complex.arg z + Real.arctan ((z * star z).im / (z * star z).re) = Complex.arg z := by
    have him0 : (z * star z).im = 0 := by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [him0, zero_div, Real.arctan_zero, add_zero]
  have hd_arg := hasFDerivAt_arg_local hz
  have hd_A : HasFDerivAt locA
      ((hpEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) • ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
    have h1 := hasDerivAt_hEps (ε := ε) hp (Complex.arg z)
    rw [← hval0] at h1
    refine (h1.comp_hasFDerivAt z hd_arg).congr_fderiv ?_
    ext w; simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hd_B : HasFDerivAt locB
      ((hppEps p ε (Complex.arg z) * (‖z‖ ^ 2)⁻¹) • ((-z.im) • Complex.reCLM + z.re • Complex.imCLM)) z := by
    have h1 := hasDerivAt_hpEps (ε := ε) hp (Complex.arg z)
    rw [← hval0] at h1
    refine (h1.comp_hasFDerivAt z hd_arg).congr_fderiv ?_
    ext w; simp only [hval0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hd_r := hasFDerivAt_norm_rpow (q := p - 2) hz
  have hpow2 : ‖z‖ ^ (p - 2 - 2) = ‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹ := by
    rw [← rpow_natCast ‖z‖ 2, ← rpow_neg hr.le, ← rpow_add hr]; ring_nf
  have hnr : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  cases j
  · -- w ↦ dFEps w I = ‖w‖^(p-2) * (p * a * w.im + b * w.re)
    have heq : (fun w => dFEps p ε w Complex.I) =ᶠ[𝓝 z]
        fun w => ‖w‖ ^ (p - 2) * (p * locA w * w.im + locB w * w.re) :=
      Filter.Eventually.mono hopen fun w ⟨hw1, hw2⟩ => by
        simp only [dFEps, if_neg hw2, locA, locB, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1]
    have hd_in := ((hd_A.const_mul p).mul Complex.imCLM.hasFDerivAt).add
      (hd_B.mul Complex.reCLM.hasFDerivAt)
    have hd_tot := (hd_r.mul hd_in).congr_of_eventuallyEq heq
    refine hd_tot.congr_fderiv ?_
    ext v
    have hval0_s : Complex.arg z + Real.arctan ((star z * z).im / (star z * z).re) = Complex.arg z := by
      rw [mul_comm (star z) z, hval0]
    simp only [ddFEps, if_neg hz, locA, locB, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, hpow2, ← div_eq_mul_inv, hval0, hval0_s]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    have hcoeff_re :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.im + b * z.re) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.im + (c * (‖z‖ ^ 2)⁻¹ * -z.im * z.re + b)) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) * (z.im / ‖z‖) +
          (p - 1) * b * ((z.re / ‖z‖) ^ 2 - (z.im / ‖z‖) ^ 2) - (p * a + c) * (z.re / ‖z‖) * (z.im / ‖z‖)) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    have hcoeff_im :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.im + b * z.re) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.im + p * a + c * (‖z‖ ^ 2)⁻¹ * z.re * z.re) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.im / ‖z‖) ^ 2 +
          2 * (p - 1) * b * (z.re / ‖z‖) * (z.im / ‖z‖) + (p * a + c) * (z.re / ‖z‖) ^ 2) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    calc _ = (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * (p * a * z.im + b * z.re) * (z.re * v.re + z.im * v.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im)) * z.im +
                p * a * v.im + c * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im) * z.re + b * v.re) := by ring
      _ = v.re * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.im + b * z.re) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.im + (c * (‖z‖ ^ 2)⁻¹ * -z.im * z.re + b))) +
            v.im * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.im + b * z.re) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.im + p * a + c * (‖z‖ ^ 2)⁻¹ * z.re * z.re)) := by ring
      _ = _ := by
        rw [hcoeff_re, hcoeff_im]
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring
  · -- w ↦ dFEps w 1 = ‖w‖^(p-2) * (p * a * w.re - b * w.im)
    have heq : (fun w => dFEps p ε w 1) =ᶠ[𝓝 z]
        fun w => ‖w‖ ^ (p - 2) * (p * locA w * w.re - locB w * w.im) :=
      Filter.Eventually.mono hopen fun w ⟨hw1, hw2⟩ => by
        simp only [dFEps, if_neg hw2, locA, locB, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero]
        rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1]
    have hd_in := ((hd_A.const_mul p).mul Complex.reCLM.hasFDerivAt).sub
      (hd_B.mul Complex.imCLM.hasFDerivAt)
    have hd_tot := (hd_r.mul hd_in).congr_of_eventuallyEq heq
    refine hd_tot.congr_fderiv ?_
    ext v
    have hval0_s : Complex.arg z + Real.arctan ((star z * z).im / (star z * z).re) = Complex.arg z := by
      rw [mul_comm (star z) z, hval0]
    simp only [ddFEps, if_neg hz, locA, locB, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, hpow2, ← div_eq_mul_inv, hval0, hval0_s]
    set a := hEps p ε (Complex.arg z)
    set b := hpEps p ε (Complex.arg z)
    set c := hppEps p ε (Complex.arg z)
    have hcoeff_re :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.re - b * z.im) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.re + p * a - c * (‖z‖ ^ 2)⁻¹ * -z.im * z.im) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) ^ 2 -
          2 * (p - 1) * b * (z.re / ‖z‖) * (z.im / ‖z‖) + (p * a + c) * (z.im / ‖z‖) ^ 2) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    have hcoeff_im :
        (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.re - b * z.im) +
          ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.re - (c * (‖z‖ ^ 2)⁻¹ * z.re * z.im + b)) =
        ‖z‖ ^ (p - 2) * (p * (p - 1) * a * (z.re / ‖z‖) * (z.im / ‖z‖) +
          (p - 1) * b * ((z.re / ‖z‖) ^ 2 - (z.im / ‖z‖) ^ 2) - (p * a + c) * (z.re / ‖z‖) * (z.im / ‖z‖)) := by
      field_simp [hr.ne']
      rw [← hnr]; ring
    calc _ = (p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * (p * a * z.re - b * z.im) * (z.re * v.re + z.im * v.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im)) * z.re +
                p * a * v.re - (c * (‖z‖ ^ 2)⁻¹ * (-z.im * v.re + z.re * v.im) * z.im + b * v.im)) := by ring
      _ = v.re * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.re * (p * a * z.re - b * z.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * -z.im) * z.re + p * a - c * (‖z‖ ^ 2)⁻¹ * -z.im * z.im)) +
            v.im * ((p - 2) * (‖z‖ ^ (p - 2) * (‖z‖ ^ 2)⁻¹) * z.im * (p * a * z.re - b * z.im) +
              ‖z‖ ^ (p - 2) * (p * (b * (‖z‖ ^ 2)⁻¹ * z.re) * z.re - (c * (‖z‖ ^ 2)⁻¹ * z.re * z.im + b))) := by ring
      _ = _ := by
        rw [hcoeff_re, hcoeff_im]
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring

private lemma hasFDerivAt_dFEps {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (dFEps p ε) (ddFEps p ε z) z := by
  rcases hEps_bounds hp hε with ⟨M0, M1, M2, hM0, hM1, hM2, hb0, hb1, hb2⟩
  by_cases hz : z = 0
  · subst hz
    rw [ddFEps_zero, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun r : ℝ => (p * M0 + M1) * r ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow (by linarith : p - 2 ≠ 0)] using
        ((continuous_rpow_const (by linarith : 0 ≤ p - 2)).tendsto 0).const_mul (p * M0 + M1)
    rcases Metric.tendsto_nhds_nhds.mp ht c hc with ⟨δ, hδ, hδs⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp only [dFEps_zero, sub_zero, ContinuousLinearMap.zero_apply]
    have h1 := norm_dFEps_le hp hb0 hb1 w
    have h2 : (p * M0 + M1) * ‖w‖ ^ (p - 2) ≤ c := by
      have := hδs (show dist ‖w‖ 0 < δ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    by_cases hw0 : w = 0
    · subst hw0; simp [dFEps_zero]
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc ‖dFEps p ε w‖ ≤ (p * M0 + M1) * ‖w‖ ^ (p - 1) := h1
        _ = ((p * M0 + M1) * ‖w‖ ^ (p - 2)) * ‖w‖ := by
            rw [show p - 1 = (p - 2) + 1 by ring, rpow_add hwp, rpow_one]; ring
        _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right h2 hwp.le
  · have hd1 := hasFDerivAt_dFEps_comp_basis (ε := ε) hp hz true
    have hdI := hasFDerivAt_dFEps_comp_basis (ε := ε) hp hz false
    have heq : dFEps p ε = fun w =>
        (dFEps p ε w 1) • Complex.reCLM + (dFEps p ε w Complex.I) • Complex.imCLM := by
      funext w
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      simp [smul_eq_mul, mul_comm]
    have hsm1 : HasFDerivAt (fun w => (dFEps p ε w 1) • Complex.reCLM)
        ((ContinuousLinearMap.flip (ddFEps p ε z) 1).smulRight Complex.reCLM) z :=
      hd1.smul_const Complex.reCLM
    have hsmI : HasFDerivAt (fun w => (dFEps p ε w Complex.I) • Complex.imCLM)
        ((ContinuousLinearMap.flip (ddFEps p ε z) Complex.I).smulRight Complex.imCLM) z :=
      hdI.smul_const Complex.imCLM
    rw [heq]
    refine (hsm1.add hsmI).congr_fderiv ?_
    ext v w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    conv_rhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]

private lemma continuous_ddFEps_apply {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    Continuous (fun x : ℂ × ℂ × ℂ => ddFEps p ε x.1 x.2.1 x.2.2) := by
  rcases hEps_bounds hp hε with ⟨M0, M1, M2, hM0, hM1, hM2, hb0, hb1, hb2⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨z, u0, v0⟩
  by_cases hz : z = 0
  · subst hz
    refine Metric.continuousAt_iff.mpr fun δ hδ => ?_
    set K : ℝ := 2 * p ^ 2 * M0 + 4 * p * M1 + 2 * M2
    have hK_nn : 0 ≤ K := by
      have hp0 : 0 ≤ p := by linarith
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hM0) (mul_nonneg (by positivity) hM1))
        (mul_nonneg (by norm_num) hM2)
    set B : ℝ := (‖u0‖ + 1) * (‖v0‖ + 1)
    have hB_pos : 0 < B := by positivity
    have ht : Tendsto (fun r : ℝ => K * r ^ (p - 2) * B) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow (by linarith : p - 2 ≠ 0)] using
        (((continuous_rpow_const (by linarith : 0 ≤ p - 2)).tendsto 0).const_mul K).mul_const B
    obtain ⟨η, hη, hηs⟩ := Metric.tendsto_nhds_nhds.mp ht δ hδ
    refine ⟨min η 1, lt_min hη zero_lt_one, fun ⟨w, u, v⟩ hw => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hw
    obtain ⟨hwz, hu, hv⟩ := hw
    have hw_lt : ‖w‖ < η := by
      have h1 : dist w 0 < η := lt_of_lt_of_le hwz (min_le_left _ _)
      simpa [Complex.dist_eq, sub_zero] using h1
    have hu_le : ‖u‖ ≤ ‖u0‖ + 1 := by
      have h1 : ‖u - u0‖ < 1 := by simpa [Complex.dist_eq] using lt_of_lt_of_le hu (min_le_right _ _)
      have h2 := norm_add_le (u - u0) u0
      rw [sub_add_cancel] at h2; linarith
    have hv_le : ‖v‖ ≤ ‖v0‖ + 1 := by
      have h1 : ‖v - v0‖ < 1 := by simpa [Complex.dist_eq] using lt_of_lt_of_le hv (min_le_right _ _)
      have h2 := norm_add_le (v - v0) v0
      rw [sub_add_cancel] at h2; linarith
    have hval := hηs (show dist ‖w‖ 0 < η by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hK_nn (rpow_nonneg (norm_nonneg w) _)) hB_pos.le)] at hval
    rw [Real.dist_eq, ddFEps_zero, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]
    calc |ddFEps p ε w u v|
        = ‖ddFEps p ε w u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ddFEps p ε w u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖ddFEps p ε w‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ ((K * ‖w‖ ^ (p - 2)) * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_ddFEps_le hp hb0 hb1 hb2 w) (norm_nonneg u)) (norm_nonneg v)
      _ = K * ‖w‖ ^ (p - 2) * (‖u‖ * ‖v‖) := by ring
      _ ≤ K * ‖w‖ ^ (p - 2) * B := mul_le_mul_of_nonneg_left
          (mul_le_mul hu_le hv_le (norm_nonneg v) (by positivity))
          (mul_nonneg hK_nn (rpow_nonneg (norm_nonneg w) _))
      _ < δ := hval
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre_pos : 0 < (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_pos_of_pos hr
    have hopen_w : ∀ᶠ w in 𝓝 z, 0 < (w * star z).re ∧ w ≠ 0 :=
      Filter.inter_mem
        ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))).mem_nhds hre_pos)
        (isOpen_ne.mem_nhds hz)
    have hopen : ∀ᶠ x : ℂ × ℂ × ℂ in 𝓝 (z, u0, v0), 0 < (x.1 * star z).re ∧ x.1 ≠ 0 :=
      (continuous_fst.continuousAt (x := (z, u0, v0))).eventually hopen_w
    let locArg : ℂ → ℝ := fun w => Complex.arg z + Real.arctan ((w * star z).im / (w * star z).re)
    have hc_arg : ContinuousAt locArg z :=
      continuousAt_const.add (Real.continuous_arctan.continuousAt.comp
        ((Complex.continuous_im.comp (continuous_id.mul continuous_const)).continuousAt.div
          (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt hre_pos.ne'))
    have hc_a : ContinuousAt (fun w => hEps p ε (locArg w)) z := (continuous_hEps hp).continuousAt.comp hc_arg
    have hc_b : ContinuousAt (fun w => hpEps p ε (locArg w)) z := (continuous_hpEps hp).continuousAt.comp hc_arg
    have hc_c : ContinuousAt (fun w => hppEps p ε (locArg w)) z := (continuous_hppEps (ε := ε) hp).continuousAt.comp hc_arg
    have hc_r : ContinuousAt (fun w : ℂ => ‖w‖ ^ (p - 2)) z :=
      continuous_norm.continuousAt.rpow_const (Or.inl hr.ne')
    have hc_x : ContinuousAt (fun w : ℂ => w.re / ‖w‖) z :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hr.ne'
    have hc_y : ContinuousAt (fun w : ℂ => w.im / ‖w‖) z :=
      Complex.continuous_im.continuousAt.div continuous_norm.continuousAt hr.ne'
    have hc_11 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.re / ‖w‖) ^ 2 -
          2 * (p - 1) * hpEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.im / ‖w‖) ^ 2)) z :=
      hc_r.mul (((((continuousAt_const.mul hc_a).mul (hc_x.pow 2)).sub
        (((continuousAt_const.mul hc_b).mul hc_x).mul hc_y)).add
        (((continuousAt_const.mul hc_a).add hc_c).mul (hc_y.pow 2))))
    have hc_12 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p - 1) * hpEps p ε (locArg w) * ((w.re / ‖w‖) ^ 2 - (w.im / ‖w‖) ^ 2) -
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.re / ‖w‖) * (w.im / ‖w‖))) z :=
      hc_r.mul ((((((continuousAt_const.mul hc_a).mul hc_x).mul hc_y).add
        ((continuousAt_const.mul hc_b).mul ((hc_x.pow 2).sub (hc_y.pow 2)))).sub
        ((((continuousAt_const.mul hc_a).add hc_c).mul hc_x).mul hc_y)))
    have hc_22 : ContinuousAt (fun w : ℂ =>
        ‖w‖ ^ (p - 2) * (p * (p - 1) * hEps p ε (locArg w) * (w.im / ‖w‖) ^ 2 +
          2 * (p - 1) * hpEps p ε (locArg w) * (w.re / ‖w‖) * (w.im / ‖w‖) +
          (p * hEps p ε (locArg w) + hppEps p ε (locArg w)) * (w.re / ‖w‖) ^ 2)) z :=
      hc_r.mul (((((continuousAt_const.mul hc_a).mul (hc_y.pow 2)).add
        (((continuousAt_const.mul hc_b).mul hc_x).mul hc_y)).add
        (((continuousAt_const.mul hc_a).add hc_c).mul (hc_x.pow 2))))
    have hf_fst : ContinuousAt (Prod.fst : ℂ × ℂ × ℂ → ℂ) (z, u0, v0) := continuous_fst.continuousAt
    have hf_u : ContinuousAt (fun x : ℂ × ℂ × ℂ => x.2.1) (z, u0, v0) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hf_v : ContinuousAt (fun x : ℂ × ℂ × ℂ => x.2.2) (z, u0, v0) :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hf11 := hc_11.comp hf_fst
    have hf12 := hc_12.comp hf_fst
    have hf22 := hc_22.comp hf_fst
    have hure := Complex.continuous_re.continuousAt.comp hf_u
    have huim := Complex.continuous_im.continuousAt.comp hf_u
    have hvre := Complex.continuous_re.continuousAt.comp hf_v
    have hvim := Complex.continuous_im.continuousAt.comp hf_v
    have hpoly := (hure.mul ((hf11.mul hvre).add (hf12.mul hvim))).add (huim.mul ((hf12.mul hvre).add (hf22.mul hvim)))
    refine hpoly.congr (Filter.Eventually.mono hopen fun x ⟨hw1, hw2⟩ => ?_)
    simp only [ddFEps, if_neg hw2, Function.comp_def, locArg, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Pi.add_apply, Pi.mul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [periodic_arg_shift hEps_periodic hz hw1, periodic_arg_shift hpEps_periodic hz hw1,
      periodic_arg_shift (hppEps_periodic hp) hz hw1]

private lemma ddFEps_symm (p ε : ℝ) (z v w : ℂ) :
    ddFEps p ε z v w = ddFEps p ε z w v := by
  by_cases hz : z = 0
  · simp [ddFEps, hz]
  · simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

private lemma ddFEps_laplacian_nonpos {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (z w : ℂ) :
    ddFEps p ε z w w + ddFEps p ε z (Complex.I * w) (Complex.I * w) ≤ 0 := by
  by_cases hz : z = 0
  · simp [ddFEps, hz]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hxy : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
      have hnr : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      field_simp [hr.ne']; exact hnr
    have hcalc : ddFEps p ε z w w + ddFEps p ε z (Complex.I * w) (Complex.I * w) =
        ‖w‖ ^ 2 * ‖z‖ ^ (p - 2) * (hppEps p ε (Complex.arg z) + p ^ 2 * hEps p ε (Complex.arg z)) := by
      simp only [ddFEps, if_neg hz, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, add_zero]
      have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnw]
      linear_combination (w.re ^ 2 + w.im ^ 2) * ‖z‖ ^ (p - 2) *
        (p ^ 2 * hEps p ε (Complex.arg z) + hppEps p ε (Complex.arg z)) * hxy
    rw [hcalc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hEps_superharm hp hε _)

/-! ### Part 5: Polar-coordinate mean-value inequality for `F_ε ∘ a` -/

private lemma mean_FEps_comp_nonpos {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a (Metric.ball 0 1)) (ha0 : a 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..(2 * π), FEps p ε (a ((r : ℂ) * Complex.exp (Complex.I * t))) ≤ 0 := by
  have hd_a : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt a (deriv a z) z := fun z hz =>
    (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hda_hol : DifferentiableOn ℂ (deriv a) (Metric.ball 0 1) :=
    ha.deriv Metric.isOpen_ball
  have hd_a2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (deriv a) (deriv (deriv a) z) z := fun z hz =>
    (hda_hol.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hc_a : ContinuousOn a (Metric.ball 0 1) := ha.continuousOn
  have hc_da : ContinuousOn (deriv a) (Metric.ball 0 1) := hda_hol.continuousOn
  have hc_d2a : ContinuousOn (deriv (deriv a)) (Metric.ball 0 1) :=
    (hda_hol.deriv Metric.isOpen_ball).continuousOn
  have hc_dF : Continuous (dFEps p ε) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_dFEps hp hε z).continuousAt
  have hc_ddF : Continuous (fun x : ℂ × ℂ × ℂ => ddFEps p ε x.1 x.2.1 x.2.2) := continuous_ddFEps_apply hp hε
  have hc_F : Continuous (FEps p ε) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_FEps hp z).continuousAt
  set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * t)
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
    simp [e, Complex.norm_exp_I_mul_ofReal]
  have he_deriv : ∀ t : ℝ, HasDerivAt e (Complex.I * e t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have h2 : HasFDerivAt Complex.exp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (Complex.I * t))) (Complex.I * t) :=
      (Complex.hasDerivAt_exp _).hasFDerivAt
    exact ((h2.restrictScalars ℝ).comp_hasDerivAt t h1).congr_deriv (by simp [e, mul_comm])
  have hmem : ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → (s : ℂ) * e t ∈ Metric.ball (0 : ℂ) 1 := by
    intro s t hs
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1, he_norm, mul_one]
    exact hs.2
  set g : ℝ → ℝ → ℝ := fun s t => FEps p ε (a ((s : ℂ) * e t))
  set gr : ℝ → ℝ → ℝ := fun s t => dFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t)
  set grr : ℝ → ℝ → ℝ := fun s t =>
    ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) (deriv a ((s : ℂ) * e t) * e t) +
    dFEps p ε (a ((s : ℂ) * e t)) (deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2)
  set gt : ℝ → ℝ → ℝ := fun s t =>
    s * dFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t))
  set gtt : ℝ → ℝ → ℝ := fun s t =>
    s ^ 2 * ddFEps p ε (a ((s : ℂ) * e t))
      (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) +
    s ^ 2 * dFEps p ε (a ((s : ℂ) * e t)) (deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2) -
    s * gr s t
  -- Derivative relations
  have hgr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun s => g s t) (gr s t) s := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun s : ℝ => (s : ℂ) * e t) (e t) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (e t)
    have ha_d : HasDerivAt (fun s : ℝ => a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) s :=
      (HasFDerivAt.comp_hasDerivAt s ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    exact (hasFDerivAt_FEps hp _).comp_hasDerivAt s ha_d
  have hgrr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun s => gr s t) (grr s t) s := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun s : ℝ => (s : ℂ) * e t) (e t) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (e t)
    have ha_d : HasDerivAt (fun s : ℝ => a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t) s :=
      (HasFDerivAt.comp_hasDerivAt s ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    have hd_w : HasDerivAt (fun s : ℝ => deriv a ((s : ℂ) * e t) * e t)
        (deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2) s := by
      have h1 : HasDerivAt (fun s : ℝ => deriv a ((s : ℂ) * e t))
          (deriv (deriv a) ((s : ℂ) * e t) * e t) s := by
        have hraw : HasDerivAt (deriv a ∘ fun s : ℝ => (s : ℂ) * e t) _ s :=
          ((hd_a2 _ hmem_s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hz_d
        exact hraw.congr_deriv (by simp [mul_comm])
      simpa [sq, mul_assoc] using h1.mul_const (e t)
    have hd_L : HasDerivAt (fun s : ℝ => dFEps p ε (a ((s : ℂ) * e t)))
        (ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * e t)) s :=
      (hasFDerivAt_dFEps hp hε _).comp_hasDerivAt s ha_d
    exact (hd_L.clm_apply hd_w).congr_deriv (by simp [grr, add_comm])
  have hgt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun t => g s t) (gt s t) t := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun t : ℝ => (s : ℂ) * e t) ((s : ℂ) * (Complex.I * e t)) t :=
      (he_deriv t).const_mul (s : ℂ)
    have ha_d : HasDerivAt (fun t : ℝ => a ((s : ℂ) * e t))
        (deriv a ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t))) t :=
      (HasFDerivAt.comp_hasDerivAt t ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [mul_comm])
    refine ((hasFDerivAt_FEps hp _).comp_hasDerivAt t ha_d).congr_deriv ?_
    simp only [gt]
    rw [show deriv a ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t)) =
      s • (deriv a ((s : ℂ) * e t) * (Complex.I * e t)) by rw [Complex.real_smul]; ring,
      map_smul, smul_eq_mul]
  have hgtt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, HasDerivAt (fun t => gt s t) (gtt s t) t := by
    intro s hs t
    have hmem_s := hmem s t ⟨hs.1.le, hs.2⟩
    have hz_d : HasDerivAt (fun t : ℝ => (s : ℂ) * e t) ((s : ℂ) * (Complex.I * e t)) t :=
      (he_deriv t).const_mul (s : ℂ)
    have ha_d : HasDerivAt (fun t : ℝ => a ((s : ℂ) * e t))
        (s • (deriv a ((s : ℂ) * e t) * (Complex.I * e t))) t :=
      (HasFDerivAt.comp_hasDerivAt t ((hd_a _ hmem_s).hasFDerivAt.restrictScalars ℝ) hz_d).congr_deriv
        (by simp [Complex.real_smul]; ring)
    have hd_w : HasDerivAt (fun t : ℝ => deriv a ((s : ℂ) * e t) * (Complex.I * e t))
        (s • (deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2) - deriv a ((s : ℂ) * e t) * e t) t := by
      have h1 : HasDerivAt (fun t : ℝ => deriv a ((s : ℂ) * e t))
          (deriv (deriv a) ((s : ℂ) * e t) * ((s : ℂ) * (Complex.I * e t))) t := by
        have hraw : HasDerivAt (deriv a ∘ fun t : ℝ => (s : ℂ) * e t) _ t :=
          ((hd_a2 _ hmem_s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hz_d
        exact hraw.congr_deriv (by simp [mul_comm])
      have h2 := (he_deriv t).const_mul Complex.I
      refine (h1.mul h2).congr_deriv ?_
      rw [Complex.real_smul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((s : ℂ) * deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2 +
        deriv a ((s : ℂ) * e t) * e t) * hI2
    have hd_L : HasDerivAt (fun t : ℝ => dFEps p ε (a ((s : ℂ) * e t)))
        (s • ddFEps p ε (a ((s : ℂ) * e t)) (deriv a ((s : ℂ) * e t) * (Complex.I * e t))) t :=
      ((hasFDerivAt_dFEps hp hε _).comp_hasDerivAt t ha_d).congr_deriv (by rw [map_smul])
    refine ((hd_L.clm_apply hd_w).const_mul s).congr_deriv ?_
    simp only [gtt, gr, map_sub, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- Polar Laplacian identity: s * gr s t + s^2 * grr s t + gtt s t = s^2 * ΔF(a)(|a'|)^2 ≤ 0
  have hpolar : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
      s * gr s t + s ^ 2 * grr s t + gtt s t ≤ 0 := by
    intro s hs t
    have hsum : s * gr s t + s ^ 2 * grr s t + gtt s t =
        s ^ 2 * (ddFEps p ε (a ((s : ℂ) * e t))
            (deriv a ((s : ℂ) * e t) * e t) (deriv a ((s : ℂ) * e t) * e t) +
          ddFEps p ε (a ((s : ℂ) * e t))
            (Complex.I * (deriv a ((s : ℂ) * e t) * e t))
            (Complex.I * (deriv a ((s : ℂ) * e t) * e t))) := by
      simp only [grr, gtt, show deriv a ((s : ℂ) * e t) * (Complex.I * e t) =
        Complex.I * (deriv a ((s : ℂ) * e t) * e t) by ring]
      have hneg : deriv (deriv a) ((s : ℂ) * e t) * -(e t) ^ 2 =
          -(deriv (deriv a) ((s : ℂ) * e t) * (e t) ^ 2) := by ring
      rw [hneg, map_neg]; ring
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (ddFEps_laplacian_nonpos hp hε _ _)
  -- Continuity of g, gr, grr, gt, gtt on [0, R] × [0, 2π] for any R ∈ (r, 1)
  set R := (r + 1) / 2
  have hR_lt : R < 1 := by unfold R; linarith [hr.2]
  have hr_lt_R : r < R := by unfold R; linarith [hr.2]
  have hz_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * e p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) (2 * π)
  have hK_mem : ∀ x ∈ K, (x.1 : ℂ) * e x.2 ∈ Metric.ball (0 : ℂ) 1 := fun x hx =>
    hmem x.1 x.2 ⟨hx.1.1, lt_of_le_of_lt hx.1.2 hR_lt⟩
  have hgr_cont : ContinuousOn (fun x : ℝ × ℝ => gr x.1 x.2) K :=
    hc_dF.comp_continuousOn (hc_a.comp hz_cont.continuousOn hK_mem)
      |>.clm_apply ((hc_da.comp hz_cont.continuousOn hK_mem).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn)
  have hgrr_cont : ContinuousOn (fun x : ℝ × ℝ => grr x.1 x.2) K := by
    have haK := hc_a.comp hz_cont.continuousOn hK_mem
    have hdaK := hc_da.comp hz_cont.continuousOn hK_mem
    have hd2aK := hc_d2a.comp hz_cont.continuousOn hK_mem
    have heK : ContinuousOn (fun x : ℝ × ℝ => e x.2) K :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    exact (hc_ddF.comp_continuousOn (haK.prodMk ((hdaK.mul heK).prodMk (hdaK.mul heK)))).add
      ((hc_dF.comp_continuousOn haK).clm_apply (hd2aK.mul (heK.pow 2)))
  have hgtt_cont : ContinuousOn (fun x : ℝ × ℝ => gtt x.1 x.2) K := by
    have haK := hc_a.comp hz_cont.continuousOn hK_mem
    have hdaK := hc_da.comp hz_cont.continuousOn hK_mem
    have hd2aK := hc_d2a.comp hz_cont.continuousOn hK_mem
    have heK : ContinuousOn (fun x : ℝ × ℝ => e x.2) K :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    exact (((continuousOn_fst.pow 2).mul
      (hc_ddF.comp_continuousOn (haK.prodMk ((hdaK.mul (continuousOn_const.mul heK)).prodMk (hdaK.mul (continuousOn_const.mul heK)))))).add
      ((continuousOn_fst.pow 2).mul
        ((hc_dF.comp_continuousOn haK).clm_apply (hd2aK.mul (heK.pow 2).neg)))).sub
      (continuousOn_fst.mul hgr_cont)
  have hg_cont : ContinuousOn (fun x : ℝ × ℝ => g x.1 x.2) K :=
    hc_F.comp_continuousOn (hc_a.comp hz_cont.continuousOn hK_mem)
  -- Uniform bounds on K for Leibniz rule
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B1, hB1⟩ := hK_cpt.exists_bound_of_continuousOn hgr_cont
  obtain ⟨B2, hB2⟩ := hK_cpt.exists_bound_of_continuousOn hgrr_cont
  -- Define Φ(s) = ∫_0^{2π} g(s, t) dt and Ψ(s) = s * ∫_0^{2π} gr(s, t) dt
  set Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..(2 * π), g s t
  set Ψ : ℝ → ℝ := fun s => s * ∫ t in (0 : ℝ)..(2 * π), gr s t
  have hΦ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt Φ (∫ t in (0 : ℝ)..(2 * π), gr s t) s := by
    intro s hs
    have hmem_I : ∀ x ∈ Set.Ioo (0 : ℝ) R, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, lt_trans hx.2 hR_lt⟩
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := g) (F' := gr) (s := Set.Ioo (0 : ℝ) R) (bound := fun _ => B1)
      (a := 0) (b := 2 * π) (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun x hx =>
        (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨⟨hx.1.le, hx.2.le⟩, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      ((hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity))
      ((hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht x hx =>
        hB1 (x, t) ⟨⟨hx.1.le, hx.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t _ x hx => hgr x (hmem_I x hx) t)).2
  have hΨ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt Ψ ((∫ t in (0 : ℝ)..(2 * π), gr s t) +
        s * ∫ t in (0 : ℝ)..(2 * π), grr s t) s := by
    intro s hs
    have hmem_I : ∀ x ∈ Set.Ioo (0 : ℝ) R, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, lt_trans hx.2 hR_lt⟩
    have hdI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := gr) (F' := grr) (s := Set.Ioo (0 : ℝ) R) (bound := fun _ => B2)
      (a := 0) (b := 2 * π) (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun x hx =>
        (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨⟨hx.1.le, hx.2.le⟩, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      ((hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity))
      ((hgrr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht x hx =>
        hB2 (x, t) ⟨⟨hx.1.le, hx.2.le⟩, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ x hx => hgrr x (hmem_I x hx) t)).2
    have hmul := (hasDerivAt_id s).mul hdI
    have hcongr : HasDerivAt Ψ (1 * (∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t) s :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hcongr.congr_deriv (by ring)
  have hΨ_deriv_nonpos : ∀ s ∈ Set.Ioo (0 : ℝ) R,
      (∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t ≤ 0 := by
    intro s hs
    have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 hR_lt⟩
    have hi_gr : IntervalIntegrable (gr s) volume 0 (2 * π) :=
      (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hi_grr : IntervalIntegrable (grr s) volume 0 (2 * π) :=
      (hgrr_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hi_gtt : IntervalIntegrable (gtt s) volume 0 (2 * π) :=
      (hgtt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).intervalIntegrable_of_Icc (by positivity)
    have hftc : ∫ t in (0 : ℝ)..(2 * π), gtt s t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgtt s hs1 t) hi_gtt]
      have he_per : e (2 * π) = e 0 := by
        simp [e, mul_comm Complex.I, Complex.exp_two_pi_mul_I]
      simp [gt, he_per]
    have hmul : s * ((∫ t in (0 : ℝ)..(2 * π), gr s t) + s * ∫ t in (0 : ℝ)..(2 * π), grr s t) =
        ∫ t in (0 : ℝ)..(2 * π), (s * gr s t + s ^ 2 * grr s t + gtt s t) := by
      rw [intervalIntegral.integral_add ((hi_gr.const_mul s).add (hi_grr.const_mul (s ^ 2))) hi_gtt,
        intervalIntegral.integral_add (hi_gr.const_mul s) (hi_grr.const_mul (s ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
      ring
    have hle : ∫ t in (0 : ℝ)..(2 * π), (s * gr s t + s ^ 2 * grr s t + gtt s t) ≤ 0 := by
      have := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        (((hi_gr.const_mul s).add (hi_grr.const_mul (s ^ 2))).add hi_gtt)
        intervalIntegrable_const (fun t _ => hpolar s hs1 t)
      simpa using this
    exact nonpos_of_mul_nonpos_right (by linarith) hs.1
  -- Continuity of Φ and Ψ on [0, R]
  obtain ⟨B0g, hB0g⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 R) := by
    intro s hs
    exact intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ => B0g)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        ae_of_all _ fun t ht => hB0g (x, t) ⟨hx, by
          rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
          exact ⟨ht.1.le, ht.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t ht =>
        hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩) s hs)
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 R) := by
    refine continuousOn_id.mul ?_
    obtain ⟨B0, hB0⟩ := hK_cpt.exists_bound_of_continuousOn hgr_cont
    have hcI : ContinuousOn (fun s => ∫ t in (0 : ℝ)..(2 * π), gr s t) (Set.Icc 0 R) := by
      intro s hs
      exact intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => B0)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          (hgr_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨hx, by
              rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
              exact ⟨ht.1.le, ht.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          ae_of_all _ fun t ht => hB0 (x, t) ⟨hx, by
            rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
            exact ⟨ht.1.le, ht.2⟩⟩)
        intervalIntegrable_const
        (ae_of_all _ fun t ht =>
          hgr_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x hx => ⟨hx, by
              rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * π)] at ht
              exact ⟨ht.1.le, ht.2⟩⟩) s hs)
    exact hcI
  have hΨ_anti : AntitoneOn Ψ (Set.Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hΨ_cont
      (fun s hs => by rw [interior_Icc] at hs; exact (hΨ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hΨ_deriv s hs).deriv]; exact hΨ_deriv_nonpos s hs)
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hΦ_cont
      (fun s hs => by rw [interior_Icc] at hs; exact (hΦ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; rw [(hΦ_deriv s hs).deriv]
        have hΨle := hΨ_anti ⟨le_rfl, (lt_trans hr.1 hr_lt_R).le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        simp only [Ψ, zero_mul] at hΨle
        exact nonpos_of_mul_nonpos_right hΨle hs.1)
  have hres := hΦ_anti ⟨le_rfl, (lt_trans hr.1 hr_lt_R).le⟩ ⟨hr.1.le, hr_lt_R.le⟩ hr.1.le
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, g, ha0, FEps, zero_rpow (by linarith : p ≠ 0)]
  linarith

/-! ### Part 6: Radial inequality, boundary inequality, sharpness, and `p = 4` -/

private lemma radial_ineq {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : OMA.S_mo_255268_c2.IsBoundedDiskHol a) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    OMA.S_mo_255268_c2.circleLp p (fun t => ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖) ≤
      OMA.S_mo_255268_c2.sharpConst p *
        OMA.S_mo_255268_c2.circleLp p (fun t => (a ((r : ℂ) * Complex.exp (Complex.I * t))).re) := by
  rcases ha with ⟨hhol, ha0, M, hM⟩
  set C := OMA.S_mo_255268_c2.sharpConst p
  have hC : 0 < C := sharpConst_pos hp
  set z : ℝ → ℂ := fun t => (r : ℂ) * Complex.exp (Complex.I * t)
  have hz_mem : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr.2
  have hc_a : Continuous (fun t => a (z t)) :=
    hhol.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      hz_mem
  have hF_le : ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) ≤ 0 := by
    have hstep : ∀ n : ℕ,
        ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) ≤
          2 * π * (max M 0) ^ p * (p * cotAlpha p * (1 / ((n : ℝ) + 1))) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hε_le := mean_FEps_comp_nonpos hp hε hhol ha0 hr
      have hdiff_pt : ∀ t : ℝ,
          ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) - FEps p ε (a (z t)) ≤
            (max M 0) ^ p * (p * cotAlpha p * ε) := by
        intro t
        have hnM : ‖a (z t)‖ ≤ max M 0 := le_trans (hM _ (hz_mem t)) (le_max_left _ _)
        have h1 : |h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t)))| ≤
            p * cotAlpha p * ε := by
          rw [abs_sub_comm]; exact hEps_approx hp hε _
        have h2 : h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t))) ≤
            p * cotAlpha p * ε := le_trans (le_abs_self _) h1
        simp only [FEps]
        calc ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) -
              ‖a (z t)‖ ^ p * hEps p ε (Complex.arg (a (z t)))
            = ‖a (z t)‖ ^ p * (h p (Complex.arg (a (z t))) - hEps p ε (Complex.arg (a (z t)))) := by ring
          _ ≤ ‖a (z t)‖ ^ p * (p * cotAlpha p * ε) :=
              mul_le_mul_of_nonneg_left h2 (rpow_nonneg (norm_nonneg _) p)
          _ ≤ (max M 0) ^ p * (p * cotAlpha p * ε) :=
              mul_le_mul_of_nonneg_right
                (rpow_le_rpow (norm_nonneg _) hnM (by linarith))
                (by have := cotAlpha_pos hp; positivity)
      have hc_FEps : Continuous (fun t => FEps p ε (a (z t))) :=
        (continuous_iff_continuousAt.mpr fun w => (hasFDerivAt_FEps hp w).continuousAt).comp hc_a
      have hc_F0 : Continuous (fun t => ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t)))) := by
        rw [continuous_iff_continuousAt]; intro t
        by_cases ht : a (z t) = 0
        · rw [Metric.continuousAt_iff]; intro δ hδ
          have hlim : Tendsto (fun s => ‖a (z s)‖ ^ p * cotAlpha p) (𝓝 t) (𝓝 0) := by
            have h1 : Tendsto (fun s => ‖a (z s)‖ ^ p) (𝓝 t) (𝓝 (‖a (z t)‖ ^ p)) :=
              ((continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))).tendsto t
            have h2 := h1.mul_const (cotAlpha p)
            simpa [ht, zero_rpow (by linarith : p ≠ 0)] using h2
          rcases Metric.tendsto_nhds_nhds.mp hlim δ hδ with ⟨η, hη, hηs⟩
          refine ⟨η, hη, fun s hs => ?_⟩
          have h1 := hηs hs
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (cotAlpha_pos hp).le)] at h1
          rw [ht, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, Real.dist_eq, sub_zero,
            abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h_bound hp _) (rpow_nonneg (norm_nonneg _) p)) h1
        · have hre_pos : 0 < (a (z t) * star (a (z t))).re := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            exact sq_pos_of_pos (norm_pos_iff.mpr ht)
          have hopen := (isOpen_lt continuous_const
            (Complex.continuous_re.comp (hc_a.mul continuous_const))).mem_nhds hre_pos
          have hc_loc : ContinuousAt (fun s => ‖a (z s)‖ ^ p *
              h p (Complex.arg (a (z t)) +
                Real.arctan ((a (z s) * star (a (z t))).im / (a (z s) * star (a (z t))).re))) t := by
            refine ((continuous_norm.comp hc_a).continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr ht))).mul ?_
            exact (continuous_h hp).continuousAt.comp (continuousAt_const.add
              (Real.continuous_arctan.continuousAt.comp
                ((Complex.continuous_im.comp (hc_a.mul continuous_const)).continuousAt.div
                  (Complex.continuous_re.comp (hc_a.mul continuous_const)).continuousAt hre_pos.ne')))
          exact hc_loc.congr (Filter.Eventually.mono hopen fun s hs => by
            dsimp only; rw [periodic_arg_shift (h_periodic p) ht hs])
      have hi := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        ((hc_F0.sub hc_FEps).intervalIntegrable (μ := volume) 0 (2 * π)) intervalIntegrable_const (fun t _ => hdiff_pt t)
      dsimp only [Pi.sub_apply] at hi
      rw [intervalIntegral.integral_sub (hc_F0.intervalIntegrable (μ := volume) 0 (2 * π)) (hc_FEps.intervalIntegrable (μ := volume) 0 (2 * π)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      linarith
    have htend : Tendsto (fun n : ℕ => 2 * π * (max M 0) ^ p * (p * cotAlpha p * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.const_mul (p * cotAlpha p)).const_mul (2 * π * (max M 0) ^ p)
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  have hpt : ∀ t : ℝ, ‖a (z t)‖ ^ p - C ^ p * |(a (z t)).re| ^ p ≤
      ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t))) := by
    intro t
    have hre_eq : |(a (z t)).re| = ‖a (z t)‖ * |cos (Complex.arg (a (z t)))| := by
      rw [← Complex.norm_mul_cos_arg, abs_mul, abs_of_nonneg (norm_nonneg _)]
    rw [hre_eq]
    have hmul : C ^ p * (‖a (z t)‖ * |cos (Complex.arg (a (z t)))|) ^ p =
        ‖a (z t)‖ ^ p * (C * |cos (Complex.arg (a (z t)))|) ^ p := by
      rw [mul_rpow (norm_nonneg _) (abs_nonneg _), mul_rpow hC.le (abs_nonneg _)]; ring
    rw [hmul, show ‖a (z t)‖ ^ p - ‖a (z t)‖ ^ p * (C * |cos (Complex.arg (a (z t)))|) ^ p =
      ‖a (z t)‖ ^ p * (1 - (C * |cos (Complex.arg (a (z t)))|) ^ p) by ring]
    exact mul_le_mul_of_nonneg_left (majorant_le_h hp _) (rpow_nonneg (norm_nonneg _) p)
  have hc_lhs : Continuous (fun t => ‖a (z t)‖ ^ p) :=
    (continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))
  have hc_rhs : Continuous (fun t => |(a (z t)).re| ^ p) :=
    (continuous_abs.comp (Complex.continuous_re.comp hc_a)).rpow_const (fun _ => Or.inr (by linarith))
  have hc_F0 : Continuous (fun t => ‖a (z t)‖ ^ p * h p (Complex.arg (a (z t)))) := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases ht : a (z t) = 0
    · rw [Metric.continuousAt_iff]; intro δ hδ
      have hlim : Tendsto (fun s => ‖a (z s)‖ ^ p * cotAlpha p) (𝓝 t) (𝓝 0) := by
        have h1 : Tendsto (fun s => ‖a (z s)‖ ^ p) (𝓝 t) (𝓝 (‖a (z t)‖ ^ p)) :=
          ((continuous_norm.comp hc_a).rpow_const (fun _ => Or.inr (by linarith))).tendsto t
        have h2 := h1.mul_const (cotAlpha p)
        simpa [ht, zero_rpow (by linarith : p ≠ 0)] using h2
      rcases Metric.tendsto_nhds_nhds.mp hlim δ hδ with ⟨η, hη, hηs⟩
      refine ⟨η, hη, fun s hs => ?_⟩
      have h1 := hηs hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (cotAlpha_pos hp).le)] at h1
      rw [ht, norm_zero, zero_rpow (by linarith : p ≠ 0), zero_mul, Real.dist_eq, sub_zero,
        abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h_bound hp _) (rpow_nonneg (norm_nonneg _) p)) h1
    · have hre_pos : 0 < (a (z t) * star (a (z t))).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact sq_pos_of_pos (norm_pos_iff.mpr ht)
      have hopen := (isOpen_lt continuous_const
        (Complex.continuous_re.comp (hc_a.mul continuous_const))).mem_nhds hre_pos
      have hc_loc : ContinuousAt (fun s => ‖a (z s)‖ ^ p *
          h p (Complex.arg (a (z t)) +
            Real.arctan ((a (z s) * star (a (z t))).im / (a (z s) * star (a (z t))).re))) t := by
        refine ((continuous_norm.comp hc_a).continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr ht))).mul ?_
        exact (continuous_h hp).continuousAt.comp (continuousAt_const.add
          (Real.continuous_arctan.continuousAt.comp
            ((Complex.continuous_im.comp (hc_a.mul continuous_const)).continuousAt.div
              (Complex.continuous_re.comp (hc_a.mul continuous_const)).continuousAt hre_pos.ne')))
      exact hc_loc.congr (Filter.Eventually.mono hopen fun s hs => by
        dsimp only; rw [periodic_arg_shift (h_periodic p) ht hs])
  have hint_le : ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p ≤
      C ^ p * ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p := by
    have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
      ((hc_lhs.sub (hc_rhs.const_mul (C ^ p))).intervalIntegrable (μ := volume) 0 (2 * π))
      (hc_F0.intervalIntegrable (μ := volume) 0 (2 * π)) (fun t _ => hpt t)
    dsimp only [Pi.sub_apply] at h1
    rw [intervalIntegral.integral_sub (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π))
      ((hc_rhs.const_mul (C ^ p)).intervalIntegrable (μ := volume) 0 (2 * π)),
      intervalIntegral.integral_const_mul] at h1
    linarith
  unfold OMA.S_mo_255268_c2.circleLp
  have hl_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p :=
    intervalIntegral.integral_nonneg (by positivity) (fun t _ => rpow_nonneg (norm_nonneg _) p)
  have hr_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p :=
    intervalIntegral.integral_nonneg (by positivity) (fun t _ => rpow_nonneg (abs_nonneg _) p)
  have heq_abs : (fun t => |‖a (z t)‖| ^ p) = fun t => ‖a (z t)‖ ^ p := by
    ext t; simp [abs_of_nonneg (norm_nonneg _)]
  rw [heq_abs]
  calc (∫ t in (0 : ℝ)..(2 * π), ‖a (z t)‖ ^ p) ^ (1 / p)
      ≤ (C ^ p * ∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) :=
        rpow_le_rpow hl_nn hint_le (by positivity)
    _ = (C ^ p) ^ (1 / p) * (∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) :=
        mul_rpow (rpow_nonneg hC.le p) hr_nn
    _ = C * (∫ t in (0 : ℝ)..(2 * π), |(a (z t)).re| ^ p) ^ (1 / p) := by
        rw [← rpow_mul hC.le, mul_one_div_cancel (by linarith : p ≠ 0), rpow_one]

private lemma boundary_ineq {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} {b : ℝ → ℂ}
    (ha : OMA.S_mo_255268_c2.IsBoundedDiskHol a)
    (hb : OMA.S_mo_255268_c2.HasRadialBoundary a b) :
    OMA.S_mo_255268_c2.circleLp p (fun t => ‖b t‖) ≤
      OMA.S_mo_255268_c2.sharpConst p * OMA.S_mo_255268_c2.circleLp p (fun t => (b t).re) := by
  rcases ha with ⟨hhol, ha0, M, hM⟩
  set M0 := max M 0
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hIoc_ae : ∀ᵐ (t : ℝ) ∂μ,
      Tendsto (fun r : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t))) (𝓝[<] 1) (𝓝 (b t)) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hb
  have hz_mem : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
      (r : ℂ) * Complex.exp (Complex.I * t) ∈ Metric.ball (0 : ℂ) 1 := fun r hr t => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr.2
  have hc_a : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Continuous (fun t : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t))) := fun r hr =>
    hhol.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      (hz_mem r hr)
  have hmem_ev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  have ht1 : Tendsto (fun r : ℝ =>
      ∫ t in (0 : ℝ)..(2 * π), ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖ ^ p)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..(2 * π), ‖b t‖ ^ p)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M0 ^ p) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.mono hmem_ev fun r hr =>
        ((continuous_norm.comp (hc_a r hr)).rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
    · exact Filter.Eventually.mono hmem_ev fun r hr => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
        exact rpow_le_rpow (norm_nonneg _) (le_trans (hM _ (hz_mem r hr t)) (le_max_left _ _)) (by linarith)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact Filter.Eventually.mono hIoc_ae fun t ht =>
        ((continuous_norm.rpow_const (fun _ => Or.inr (by linarith))).tendsto (b t)).comp ht
  have ht2 : Tendsto (fun r : ℝ =>
      ∫ t in (0 : ℝ)..(2 * π), |(a ((r : ℂ) * Complex.exp (Complex.I * t))).re| ^ p)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..(2 * π), |(b t).re| ^ p)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M0 ^ p) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.mono hmem_ev fun r hr =>
        ((continuous_abs.comp (Complex.continuous_re.comp (hc_a r hr))).rpow_const
          (fun _ => Or.inr (by linarith))).aestronglyMeasurable
    · exact Filter.Eventually.mono hmem_ev fun r hr => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
        exact rpow_le_rpow (abs_nonneg _)
          (le_trans (Complex.abs_re_le_norm _) (le_trans (hM _ (hz_mem r hr t)) (le_max_left _ _)))
          (by linarith)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact Filter.Eventually.mono hIoc_ae fun t ht =>
        (((continuous_abs.comp Complex.continuous_re).rpow_const
          (fun _ => Or.inr (by linarith))).tendsto (b t)).comp ht
  have ht1' : Tendsto (fun r : ℝ =>
      OMA.S_mo_255268_c2.circleLp p (fun t => ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖))
      (𝓝[<] 1) (𝓝 (OMA.S_mo_255268_c2.circleLp p (fun t => ‖b t‖))) := by
    unfold OMA.S_mo_255268_c2.circleLp
    simp only [abs_of_nonneg (norm_nonneg _)]
    exact ((continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto _).comp ht1
  have ht2' : Tendsto (fun r : ℝ =>
      OMA.S_mo_255268_c2.sharpConst p *
        OMA.S_mo_255268_c2.circleLp p (fun t => (a ((r : ℂ) * Complex.exp (Complex.I * t))).re))
      (𝓝[<] 1) (𝓝 (OMA.S_mo_255268_c2.sharpConst p *
        OMA.S_mo_255268_c2.circleLp p (fun t => (b t).re))) := by
    unfold OMA.S_mo_255268_c2.circleLp
    exact (((continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto _).comp ht2).const_mul _
  exact le_of_tendsto_of_tendsto ht1' ht2'
    (hmem_ev.mono fun r hr => radial_ineq hp ⟨hhol, ha0, M, hM⟩ hr)

private lemma sharpness {p : ℝ} (hp : 2 < p) {C : ℝ}
    (hC : ∀ a : ℂ → ℂ,
      OMA.S_mo_255268_c2.IsBoundedDiskHol a → ContinuousOn a (Metric.closedBall 0 1) →
      OMA.S_mo_255268_c2.circleLp p (fun t => ‖a (Complex.exp (Complex.I * t))‖) ≤
        C * OMA.S_mo_255268_c2.circleLp p (fun t => (a (Complex.exp (Complex.I * t))).re)) :
    OMA.S_mo_255268_c2.sharpConst p ≤ C := by
  have hC_nn : 0 ≤ C := by
    have htest := hC id ⟨differentiableOn_id, rfl, ⟨1, fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le⟩⟩ continuousOn_id
    have hl : 0 < OMA.S_mo_255268_c2.circleLp p (fun t => ‖(id (Complex.exp (Complex.I * t)))‖) := by
      unfold OMA.S_mo_255268_c2.circleLp
      simp [Complex.norm_exp_I_mul_ofReal]
      positivity
    have hr : 0 ≤ OMA.S_mo_255268_c2.circleLp p (fun t => (id (Complex.exp (Complex.I * t))).re) := by
      unfold OMA.S_mo_255268_c2.circleLp
      exact rpow_nonneg (intervalIntegral.integral_nonneg (by positivity)
        (fun _ _ => rpow_nonneg (abs_nonneg _) p)) _
    by_contra hneg; push Not at hneg
    nlinarith
  rw [sharpConst_eq_inv_sin hp]
  have hsα : 0 < sin (alpha p) := sin_alpha_pos hp
  rw [div_le_iff₀ hsα]
  -- Test a_r(z) = I * (exp((1/p) * log((1 + r z)/(1 - r z))) - 1) for r ∈ [1/2, 1)
  have hbound_r : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1,
      (1 / 2) * Real.log (1 / (1 - r)) ≤
        ∫ t in (0 : ℝ)..(2 * π), ‖(1 + (r : ℂ) * Complex.exp (Complex.I * t)) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * t))‖ ∧
      1 - (2 * π / (∫ t in (0 : ℝ)..(2 * π), ‖(1 + (r : ℂ) * Complex.exp (Complex.I * t)) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * t))‖)) ^ (1 / p) ≤ C * sin (alpha p) := by
    intro r ⟨hr_lo, hr_hi⟩
    have hr_pos : 0 < r := by linarith
    set w : ℂ → ℂ := fun z => (1 + (r : ℂ) * z) / (1 - (r : ℂ) * z)
    set ar : ℂ → ℂ := fun z => Complex.I * (Complex.exp (((1 / p : ℝ) : ℂ) * Complex.log (w z)) - 1)
    have hw_re_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < (w z).re := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hrz : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hr_pos.le hz) hr_hi
      have hden : 1 - (r : ℂ) * z ≠ 0 := by
        intro h0
        have : (r : ℂ) * z = 1 := by linear_combination -h0
        rw [this, norm_one] at hrz; linarith
      have hre : (w z).re = (1 - ‖(r : ℂ) * z‖ ^ 2) / Complex.normSq (1 - (r : ℂ) * z) := by
        simp only [w, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
          Complex.one_re, Complex.one_im, zero_add, zero_sub]
        have hns : ‖(r : ℂ) * z‖ ^ 2 = ((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]; ring
      rw [hre]
      exact div_pos (by nlinarith [norm_nonneg ((r : ℂ) * z)]) (Complex.normSq_pos.mpr hden)
    have hw_slit : ∀ z ∈ Metric.ball (0 : ℂ) (1 / r), (w z) ∈ Complex.slitPlane := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hrz : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact (lt_div_iff₀' hr_pos).mp hz
      have hden : 1 - (r : ℂ) * z ≠ 0 := by
        intro h0
        have : (r : ℂ) * z = 1 := by linear_combination -h0
        rw [this, norm_one] at hrz; linarith
      left
      simp only [w, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.one_re, Complex.one_im, zero_add, zero_sub]
      have hns : ‖(r : ℂ) * z‖ ^ 2 = ((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnum : 0 < 1 - ‖(r : ℂ) * z‖ ^ 2 := by nlinarith [norm_nonneg ((r : ℂ) * z)]
      have hden_pos : 0 < Complex.normSq (1 - (r : ℂ) * z) := Complex.normSq_pos.mpr hden
      have : ((1 + ((r : ℂ) * z).re) * (1 - ((r : ℂ) * z).re) +
          ((r : ℂ) * z).im * -((r : ℂ) * z).im) = 1 - ‖(r : ℂ) * z‖ ^ 2 := by rw [hns]; ring
      rw [show ((1 + ((r : ℂ) * z).re) * (1 - ((r : ℂ) * z).re) / Complex.normSq (1 - (r : ℂ) * z) +
          ((r : ℂ) * z).im * -((r : ℂ) * z).im / Complex.normSq (1 - (r : ℂ) * z)) =
          (1 - ‖(r : ℂ) * z‖ ^ 2) / Complex.normSq (1 - (r : ℂ) * z) by rw [← add_div, this]]
      exact div_pos hnum hden_pos
    have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (1 / r) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hz (one_lt_one_div hr_pos hr_hi)
    have har_hol : DifferentiableOn ℂ ar (Metric.ball 0 (1 / r)) := by
      have hw_hol : DifferentiableOn ℂ w (Metric.ball 0 (1 / r)) := by
        refine ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_
        intro z hz h0
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hrz : ‖(r : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
          exact (lt_div_iff₀' hr_pos).mp hz
        have : (r : ℂ) * z = 1 := by linear_combination -h0
        rw [this, norm_one] at hrz; linarith
      exact (differentiableOn_const Complex.I).mul
        (((Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const _).mul (hw_hol.clog hw_slit)))).sub (differentiableOn_const 1))
    have har_cont : ContinuousOn ar (Metric.closedBall 0 1) :=
      har_hol.continuousOn.mono hcb_sub
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn har_cont
    have har_bd : OMA.S_mo_255268_c2.IsBoundedDiskHol ar :=
      ⟨har_hol.mono (Metric.ball_subset_closedBall.trans hcb_sub),
       by simp [ar, w],
       ⟨M, fun z hz => hM z (Metric.ball_subset_closedBall hz)⟩⟩
    have hineq := hC ar har_bd har_cont
    set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * t)
    have he_mem : ∀ t : ℝ, e t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
      rw [Metric.mem_closedBall, dist_zero_right]; simp [e, Complex.norm_exp_I_mul_ofReal]
    have hc_w : Continuous (fun t : ℝ => ‖w (e t)‖) := by
      refine continuous_norm.comp (Continuous.div ?_ ?_ ?_)
      · exact continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      · exact continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      · intro t h0
        have := hw_re_pos (e t) (he_mem t)
        simp [w, h0] at this
    set J : ℝ := ∫ t in (0 : ℝ)..(2 * π), ‖w (e t)‖
    -- Lower bound on J: integrate over [1 - r, 1] ⊆ [0, 2π]
    have hJ_lb : (1 / 2) * Real.log (1 / (1 - r)) ≤ J := by
      have h1r_pos : 0 < 1 - r := by linarith
      have h1r_le1 : 1 - r ≤ 1 := by linarith
      have h1_le_2pi : 1 ≤ 2 * π := by linarith [pi_gt_three]
      have hpt_lb : ∀ t ∈ Set.Icc (1 - r) 1, 1 / (2 * t) ≤ ‖w (e t)‖ := by
        intro t ⟨ht1, ht2⟩
        have ht_pos : 0 < t := lt_of_lt_of_le h1r_pos ht1
        have hden_le : ‖1 - (r : ℂ) * e t‖ ≤ 2 * t := by
          have hsplit : 1 - (r : ℂ) * e t = ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - e t) := by
            push_cast; ring
          have h1e : ‖1 - e t‖ ≤ t := by
            have hnorm_sq : ‖1 - e t‖ = 2 * |sin (t / 2)| := by
              have hre : (1 - e t).re = 1 - cos t := by
                have h1 : (e t).re = cos t := by
                  simp only [e, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
                    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
                    Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]; ring
                simp [h1]
              have him : (1 - e t).im = -sin t := by
                have h1 : (e t).im = sin t := by
                  simp only [e, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_im,
                    Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
                    Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]; ring
                simp [h1]
              have hns : ‖1 - e t‖ ^ 2 = (1 - cos t) ^ 2 + (-sin t) ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
              have htrig : (1 - cos t) ^ 2 + (-sin t) ^ 2 = (2 * sin (t / 2)) ^ 2 := by
                have hc : cos t = 1 - 2 * (sin (t / 2)) ^ 2 := by
                  have h1 := cos_two_mul (t / 2)
                  rw [show 2 * (t / 2) = t by ring] at h1
                  linarith [sin_sq_add_cos_sq (t / 2)]
                have hs : sin t = 2 * sin (t / 2) * cos (t / 2) := by
                  have h1 := sin_two_mul (t / 2)
                  rw [show 2 * (t / 2) = t by ring] at h1; exact h1
                rw [hc, hs]; nlinarith [sin_sq_add_cos_sq (t / 2)]
              rw [htrig] at hns
              nlinarith [norm_nonneg (1 - e t), sq_abs (sin (t / 2)), abs_nonneg (sin (t / 2))]
            rw [hnorm_sq, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]))]
            linarith [sin_le (by linarith : 0 ≤ t / 2)]
          calc ‖1 - (r : ℂ) * e t‖
              ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - e t)‖ := by rw [hsplit]; exact norm_add_le _ _
            _ = (1 - r) + r * ‖1 - e t‖ := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1r_pos, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
            _ ≤ t + 1 * t := by nlinarith [norm_nonneg (1 - e t)]
            _ = 2 * t := by ring
        have hnum_ge : 1 ≤ ‖1 + (r : ℂ) * e t‖ := by
          have hre : (1 + (r : ℂ) * e t).re = 1 + r * cos t := by
            have h1 : (e t).re = cos t := by
              simp only [e, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
                Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
                Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]; ring
            simp [h1]
          have hcos_nn : 0 ≤ cos t := cos_nonneg_of_mem_Icc
            ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
          calc (1 : ℝ) ≤ 1 + r * cos t := by linarith [mul_nonneg hr_pos.le hcos_nn]
            _ ≤ |1 + r * cos t| := le_abs_self _
            _ = |(1 + (r : ℂ) * e t).re| := by rw [hre]
            _ ≤ ‖1 + (r : ℂ) * e t‖ := Complex.abs_re_le_norm _
        rw [show ‖w (e t)‖ = ‖1 + (r : ℂ) * e t‖ / ‖1 - (r : ℂ) * e t‖ from norm_div _ _]
        have hden_pos : 0 < ‖1 - (r : ℂ) * e t‖ := norm_pos_iff.mpr fun h0 => by
          have := hw_re_pos (e t) (he_mem t); simp [w, h0] at this
        calc 1 / (2 * t) ≤ 1 / ‖1 - (r : ℂ) * e t‖ :=
              div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
          _ ≤ ‖1 + (r : ℂ) * e t‖ / ‖1 - (r : ℂ) * e t‖ :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
      have hlog : ∫ t in (1 - r)..1, 1 / (2 * t) = (1 / 2) * Real.log (1 / (1 - r)) := by
        have h1 : (fun t : ℝ => 1 / (2 * t)) = fun t => (1 / 2) * t⁻¹ := by ext t; ring
        rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos h1r_pos zero_lt_one]
      have hsub1 : ∫ t in (1 - r)..1, ‖w (e t)‖ ≤ ∫ t in (0 : ℝ)..(2 * π), ‖w (e t)‖ := by
        have ha1 := intervalIntegral.integral_add_adjacent_intervals
          (hc_w.intervalIntegrable (μ := volume) 0 (1 - r)) (hc_w.intervalIntegrable (μ := volume) (1 - r) 1)
        have ha2 := intervalIntegral.integral_add_adjacent_intervals
          (hc_w.intervalIntegrable (μ := volume) 0 1) (hc_w.intervalIntegrable (μ := volume) 1 (2 * π))
        have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(1 - r), ‖w (e t)‖ :=
          intervalIntegral.integral_nonneg h1r_pos.le (fun _ _ => norm_nonneg _)
        have hnn2 : 0 ≤ ∫ t in (1 : ℝ)..(2 * π), ‖w (e t)‖ :=
          intervalIntegral.integral_nonneg h1_le_2pi (fun _ _ => norm_nonneg _)
        linarith
      have hmono := intervalIntegral.integral_mono_on h1r_le1
        ((ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id)
          (fun t ht => by dsimp only [Pi.mul_apply, id_eq]; linarith [ht.1, h1r_pos])).intervalIntegrable_of_Icc h1r_le1)
        (hc_w.intervalIntegrable (μ := volume) (1 - r) 1) hpt_lb
      dsimp only [Pi.div_apply, Pi.mul_apply, id_eq] at hmono
      linarith
    have hJ_pos : 0 < J := by
      have h1 : 1 < 1 / (1 - r) := one_lt_one_div (by linarith) (by linarith)
      linarith [Real.log_pos h1]
    -- Upper bound on ‖Re a_r‖_p ≤ sin(alpha p) * J^(1/p)
    have hre_ub : OMA.S_mo_255268_c2.circleLp p (fun t => (ar (e t)).re) ≤
        sin (alpha p) * J ^ (1 / p) := by
      have hpt_re : ∀ t : ℝ, |(ar (e t)).re| ^ p ≤ (sin (alpha p)) ^ p * ‖w (e t)‖ := by
        intro t
        set q := w (e t)
        have hq_re : 0 < q.re := hw_re_pos (e t) (he_mem t)
        have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (by intro h0; rw [h0] at hq_re; simp at hq_re)
        set ζ := Complex.exp (((1 / p : ℝ) : ℂ) * Complex.log q)
        have hre_eq : (ar (e t)).re = -ζ.im := by
          simp only [ar, ζ, q, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.sub_im, Complex.one_im, zero_mul, one_mul, zero_sub, sub_zero]
        have hζ_norm : ‖ζ‖ = ‖q‖ ^ (1 / p) := by
          simp only [ζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.log_re]
          rw [rpow_def_of_pos hq_pos, mul_comm]
        have hζ_im : ζ.im = ‖ζ‖ * sin (Complex.arg q / p) := by
          have : (((1 / p : ℝ) : ℂ) * Complex.log q).im = Complex.arg q / p := by
            simp [Complex.mul_im, Complex.log_im]; ring
          simp only [ζ, Complex.exp_im, this, ← Complex.norm_exp]
        have harg_bd : |Complex.arg q| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
        have hsin_bd : |sin (Complex.arg q / p)| ≤ sin (alpha p) := by
          have hq_div : |Complex.arg q / p| < alpha p := by
            rw [abs_div, abs_of_pos (by linarith : 0 < p)]
            have := div_lt_div_of_pos_right harg_bd (by linarith : 0 < p)
            unfold alpha
            rwa [div_div] at this
          rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [hq_div, alpha_lt_pi_div_four hp, pi_pos])]
          exact sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [abs_nonneg (Complex.arg q / p), pi_pos])
            (by linarith [alpha_lt_pi_div_four hp, pi_pos])
            hq_div.le
        rw [hre_eq, abs_neg, hζ_im, abs_mul, abs_of_nonneg (norm_nonneg _), hζ_norm]
        calc (‖q‖ ^ (1 / p) * |sin (Complex.arg q / p)|) ^ p
            ≤ (‖q‖ ^ (1 / p) * sin (alpha p)) ^ p :=
              rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_left hsin_bd (rpow_nonneg hq_pos.le _)) (by linarith)
          _ = (‖q‖ ^ (1 / p)) ^ p * (sin (alpha p)) ^ p := mul_rpow (rpow_nonneg hq_pos.le _) hsα.le
          _ = (sin (alpha p)) ^ p * ‖q‖ := by
              rw [← rpow_mul hq_pos.le, one_div_mul_cancel (by linarith : p ≠ 0), rpow_one]; ring
      have hc_ar : Continuous (fun t => ar (e t)) :=
        har_cont.comp_continuous (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) he_mem
      have hc_lhs : Continuous (fun t => |(ar (e t)).re| ^ p) :=
        (continuous_abs.comp (Complex.continuous_re.comp hc_ar)).rpow_const (fun _ => Or.inr (by linarith))
      have hint_le : ∫ t in (0 : ℝ)..(2 * π), |(ar (e t)).re| ^ p ≤ (sin (alpha p)) ^ p * J := by
        have := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
          (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π)) ((hc_w.const_mul _).intervalIntegrable (μ := volume) 0 (2 * π)) (fun t _ => hpt_re t)
        rwa [intervalIntegral.integral_const_mul] at this
      unfold OMA.S_mo_255268_c2.circleLp
      calc (∫ t in (0 : ℝ)..(2 * π), |(ar (e t)).re| ^ p) ^ (1 / p)
          ≤ ((sin (alpha p)) ^ p * J) ^ (1 / p) :=
            rpow_le_rpow (intervalIntegral.integral_nonneg (by positivity)
              (fun _ _ => rpow_nonneg (abs_nonneg _) p)) hint_le (by positivity)
        _ = ((sin (alpha p)) ^ p) ^ (1 / p) * J ^ (1 / p) :=
            mul_rpow (rpow_nonneg hsα.le p) hJ_pos.le
        _ = sin (alpha p) * J ^ (1 / p) := by
            rw [← rpow_mul hsα.le, mul_one_div_cancel (by linarith : p ≠ 0), rpow_one]
    -- Lower bound on ‖a_r‖_p ≥ J^(1/p) - (2π)^(1/p) by Minkowski inequality
    have hnorm_lb : J ^ (1 / p) - (2 * π) ^ (1 / p) ≤
        OMA.S_mo_255268_c2.circleLp p (fun t => ‖ar (e t)‖) := by
      have hc_ar : Continuous (fun t => ar (e t)) :=
        har_cont.comp_continuous (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) he_mem
      set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
      have hmink : eLpNorm (fun t => ‖w (e t)‖ ^ (1 / p)) (ENNReal.ofReal p) μ ≤
          eLpNorm (fun t => ‖ar (e t)‖) (ENNReal.ofReal p) μ +
          eLpNorm (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal p) μ := by
        have hpt_tri : ∀ t : ℝ, ‖w (e t)‖ ^ (1 / p) ≤ ‖ar (e t)‖ + 1 := fun t => by
          set ζ := Complex.exp (((1 / p : ℝ) : ℂ) * Complex.log (w (e t)))
          have hq_pos : 0 < ‖w (e t)‖ := norm_pos_iff.mpr (by
            intro h0; have := hw_re_pos (e t) (he_mem t); rw [h0] at this; simp at this)
          have hζ_norm : ‖ζ‖ = ‖w (e t)‖ ^ (1 / p) := by
            simp only [ζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.log_re]
            rw [rpow_def_of_pos hq_pos]; ring_nf
          have har_norm : ‖ar (e t)‖ = ‖ζ - 1‖ := by simp [ar, ζ]
          rw [har_norm, ← hζ_norm]
          have := norm_add_le (ζ - 1) 1
          simpa using this
        have h1 : eLpNorm (fun t => ‖w (e t)‖ ^ (1 / p)) (ENNReal.ofReal p) μ ≤
            eLpNorm (fun t => ‖ar (e t)‖ + 1) (ENNReal.ofReal p) μ :=
          eLpNorm_mono_real fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
            exact hpt_tri t
        refine le_trans h1 (eLpNorm_add_le ?_ ?_ (by
          rw [ENNReal.one_le_ofReal]; linarith))
        · exact (continuous_norm.comp hc_ar).aestronglyMeasurable
        · exact aestronglyMeasurable_const
      have hlp_eq : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
          (eLpNorm f (ENNReal.ofReal p) μ).toReal = OMA.S_mo_255268_c2.circleLp p f := by
        intro f hf hfn
        have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
        have hp_net : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_net, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
        rw [← ENNReal.toReal_rpow]
        unfold OMA.S_mo_255268_c2.circleLp
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        congr 1
        have hlint : ∫⁻ t, ‖f t‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) (2 * π), |f t| ^ p) := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
          · congr 1; ext t
            rw [Real.enorm_eq_ofReal (hfn t), ENNReal.ofReal_rpow_of_nonneg (hfn t) (by linarith),
              abs_of_nonneg (hfn t)]
          · exact ((hf.abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))).continuousOn).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          · exact ae_of_all _ fun t => rpow_nonneg (abs_nonneg (f t)) p
        rw [hlint, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg (fun _ => rpow_nonneg (abs_nonneg _) p))]
      have hfin1 : eLpNorm (fun t => ‖ar (e t)‖) (ENNReal.ofReal p) μ ≠ ⊤ := by
        obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
          (continuous_norm.comp hc_ar).continuousOn
        exact (MeasureTheory.MemLp.of_bound (continuous_norm.comp hc_ar).aestronglyMeasurable K
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
            hK t (Set.Ioc_subset_Icc_self ht))).eLpNorm_ne_top
      have hfin2 : eLpNorm (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal p) μ ≠ ⊤ :=
        (MeasureTheory.MemLp.of_bound aestronglyMeasurable_const 1
          (ae_of_all _ fun _ => by simp)).eLpNorm_ne_top
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hmink
      rw [ENNReal.toReal_add hfin1 hfin2,
        hlp_eq (fun t => ‖w (e t)‖ ^ (1 / p)) (hc_w.rpow_const (fun _ => Or.inr (by positivity))) (fun _ => rpow_nonneg (norm_nonneg _) _),
        hlp_eq (fun t => ‖ar (e t)‖) (continuous_norm.comp hc_ar) (fun _ => norm_nonneg _),
        hlp_eq (fun _ => 1) continuous_const (fun _ => zero_le_one)] at htr
      have hlhs : OMA.S_mo_255268_c2.circleLp p (fun t => ‖w (e t)‖ ^ (1 / p)) = J ^ (1 / p) := by
        unfold OMA.S_mo_255268_c2.circleLp
        congr 1; apply intervalIntegral.integral_congr; intro t _
        dsimp only
        rw [abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
          ← rpow_mul (norm_nonneg _), one_div_mul_cancel (by linarith : p ≠ 0), rpow_one]
      have h1_val : OMA.S_mo_255268_c2.circleLp p (fun _ : ℝ => (1 : ℝ)) = (2 * π) ^ (1 / p) := by
        unfold OMA.S_mo_255268_c2.circleLp; simp
      rw [hlhs, h1_val] at htr; linarith
    refine ⟨hJ_lb, ?_⟩
    have hcomb : J ^ (1 / p) - (2 * π) ^ (1 / p) ≤ C * sin (alpha p) * J ^ (1 / p) := by
      have := mul_le_mul_of_nonneg_left hre_ub hC_nn
      linarith
    have hJp : 0 < J ^ (1 / p) := rpow_pos_of_pos hJ_pos _
    have hdiv := div_le_div_of_nonneg_right hcomb hJp.le
    rw [sub_div, div_self hJp.ne', mul_div_cancel_right₀ _ hJp.ne',
      ← div_rpow (by positivity : 0 ≤ 2 * π) hJ_pos.le] at hdiv
    exact hdiv
  -- Take r → 1⁻
  have hlog_top : Tendsto (fun r : ℝ => (1 / 2) * Real.log (1 / (1 - r))) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun r hr => sub_pos.mpr hr⟩
      have hc : Tendsto (fun r : ℝ => 1 - r) (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa [Pi.sub_def] using (continuous_const (y := (1 : ℝ)).sub continuous_id).tendsto (1 : ℝ)
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    simpa [one_div] using (Real.tendsto_log_atTop.comp h2).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hratio_zero : Tendsto (fun r : ℝ =>
      1 - (2 * π / ((1 / 2) * Real.log (1 / (1 - r)))) ^ (1 / p)) (𝓝[<] 1) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => 2 * π / ((1 / 2) * Real.log (1 / (1 - r)))) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have h2 : Tendsto (fun r : ℝ => (2 * π / ((1 / 2) * Real.log (1 / (1 - r)))) ^ (1 / p))
        (𝓝[<] 1) (𝓝 0) := by
      have hc := ((continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp h1
      rw [zero_rpow (by positivity : 1 / p ≠ 0)] at hc
      exact hc
    simpa using tendsto_const_nhds.sub h2
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1,
      1 - (2 * π / ((1 / 2) * Real.log (1 / (1 - r)))) ^ (1 / p) ≤ C * sin (alpha p) := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun r hr => ⟨hr.1.le, hr.2⟩
    refine h1.mono fun r hr => ?_
    obtain ⟨hJ_lb, hle⟩ := hbound_r r hr
    have hpos_log : 0 < (1 / 2) * Real.log (1 / (1 - r)) :=
      mul_pos (by norm_num) (Real.log_pos (one_lt_one_div (by linarith [hr.2]) (by linarith [hr.1])))
    have hdiv_le : 2 * π / (∫ t in (0 : ℝ)..(2 * π), ‖(1 + (r : ℂ) * Complex.exp (Complex.I * t)) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * t))‖) ≤
        2 * π / ((1 / 2) * Real.log (1 / (1 - r))) :=
      div_le_div_of_nonneg_left (by positivity) hpos_log hJ_lb
    have hrpow_le := rpow_le_rpow (div_nonneg (by positivity) (by linarith)) hdiv_le (by positivity : 0 ≤ 1 / p)
    linarith
  exact le_of_tendsto hratio_zero hev

private lemma cos_pow_four_integral :
    (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
  have heq : (fun t : ℝ => (cos t) ^ 4) =
      fun t => 3 / 8 + (1 / 2) * cos (2 * t) + (1 / 8) * cos (4 * t) := by
    ext t
    have h2 : cos (2 * t) = 2 * (cos t) ^ 2 - 1 := cos_two_mul t
    have h4 : cos (4 * t) = 2 * (cos (2 * t)) ^ 2 - 1 := by
      have := cos_two_mul (2 * t); ring_nf at this ⊢; exact this
    rw [h4, h2]; ring
  have hprim : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => (3 / 8) * t + (1 / 4) * sin (2 * t) + (1 / 32) * sin (4 * t))
        (3 / 8 + (1 / 2) * cos (2 * t) + (1 / 8) * cos (4 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (3 / 8) * t) (3 / 8) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 / 4) * sin (2 * t)) ((1 / 2) * cos (2 * t)) t := by
      have := ((hasDerivAt_sin (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))).const_mul (1 / 4 : ℝ)
      exact this.congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => (1 / 32) * sin (4 * t)) ((1 / 8) * cos (4 * t)) t := by
      have := ((hasDerivAt_sin (4 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (4 : ℝ))).const_mul (1 / 32 : ℝ)
      exact this.congr_deriv (by ring)
    exact (h1.add h2).add h3
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
    ((continuous_const.add (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))) |>.intervalIntegrable _ _)]
  have hs4 : sin (4 * (2 * π)) = 0 := by
    rw [show 4 * (2 * π) = ((8 : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi 8
  have hs2 : sin (2 * (2 * π)) = 0 := by
    rw [show 2 * (2 * π) = ((4 : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi 4
  simp only [mul_zero, sin_zero, hs4, hs2]
  ring

end Mo255268Proof

theorem OMA.solution : type_of% @OMA.S_mo_255268_c2.main := by
  refine ⟨fun p hp => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a r ha hr
    exact Mo255268Proof.radial_ineq hp ha hr
  · intro a b ha hb
    exact Mo255268Proof.boundary_ineq hp ha hb
  · intro C hC
    exact Mo255268Proof.sharpness hp hC
  · refine ⟨Mo255268Proof.cos_pow_four_integral, fun C hC => ?_⟩
    rw [Mo255268Proof.cos_pow_four_integral] at hC
    nlinarith [Real.pi_pos]
