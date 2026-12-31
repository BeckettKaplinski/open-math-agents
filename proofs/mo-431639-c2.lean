import OMAStatements.S_mo_431639_c2

open scoped ContDiff
open OMA.S_mo_431639_c2

namespace WarpedSurface

variable {h : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}

private lemma sliceX (hf : ContDiff ℝ ∞ φ) (y : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => φ (x, y)) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma sliceY (hf : ContDiff ℝ ∞ φ) (x : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => φ (x, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma prodDeriv {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    deriv (fun s => u s * deriv u s) t = deriv u t * deriv u t + u t * deriv (deriv u) t := by
  have hu' : ContDiff ℝ ∞ (deriv u) := ContDiff.deriv' (by simpa using hu)
  exact ((hu.differentiable (by simp) t).hasDerivAt.mul
    (hu'.differentiable (by simp) t).hasDerivAt).deriv

private lemma horizontal (hh : ContDiff ℝ ∞ h) (hp : ∀ x, 0 < h x) (p : ℝ × ℝ) :
    sectional h φ 0 1 p = gauss h p.1 := by
  simp +decide [sectional, gamma, coordD, scale, Fin.sum_univ_three, dx, dy]
  rw [prodDeriv hh, gauss]
  have hn := (hp p.1).ne'
  field_simp
  ring

private lemma verticalX (hf : ContDiff ℝ ∞ φ) (fp : ∀ p, 0 < φ p) (p : ℝ × ℝ) :
    sectional h φ 0 2 p = -dx (dx φ) p / φ p := by
  simp +decide [sectional, gamma, coordD, scale, Fin.sum_univ_three, dx, dy]
  rw [prodDeriv (sliceX hf p.2)]
  have fn := (fp p).ne'
  field_simp
  ring

private lemma verticalY (hf : ContDiff ℝ ∞ φ) (hp : ∀ x, 0 < h x)
    (fp : ∀ p, 0 < φ p) (p : ℝ × ℝ) :
    sectional h φ 1 2 p =
      -(deriv h p.1 / h p.1 * dx φ p + dy (dy φ) p / h p.1 ^ 2) / φ p := by
  simp +decide [sectional, gamma, coordD, scale, Fin.sum_univ_three, dx, dy]
  rw [prodDeriv (sliceY hf p.1)]
  have hn := (hp p.1).ne'
  have fn := (fp p).ne'
  field_simp
  ring

private lemma scalar_eq (hh : ContDiff ℝ ∞ h) (hp : ∀ x, 0 < h x)
    (hf : ContDiff ℝ ∞ φ) (fp : ∀ p, 0 < φ p) (p : ℝ × ℝ) :
    scalar h φ p = 2 * gauss h p.1 - 2 * (laplace h φ p / φ p) := by
  rw [scalar, horizontal hh hp, verticalX hf fp, verticalY hf hp fp, laplace]
  ring

private lemma prescribed (h : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (lam : ℝ)
    (hh : ContDiff ℝ ∞ h) (hp : ∀ x, 0 < h x)
    (hf : ContDiff ℝ ∞ φ) (fp : ∀ p, 0 < φ p) :
    (∀ p, laplace h φ p - lam ^ 2 * φ p = 0) ↔
    (∀ p, scalar h φ p = 2 * gauss h p.1 - 2 * lam ^ 2) := by
  apply forall_congr'
  intro p
  rw [scalar_eq hh hp hf fp, sub_right_inj, mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_iff (fp p).ne', sub_eq_zero]

private lemma scaleDeriv (κ x : ℝ) :
    HasDerivAt (hypScale κ) (hypScale κ x * κ) x := by
  unfold hypScale
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul κ).exp

private lemma scalePos (κ x : ℝ) : 0 < hypScale κ x := Real.exp_pos _

private lemma hypGauss (κ x : ℝ) : gauss (hypScale κ) x = -(κ ^ 2) := by
  have h1 : deriv (hypScale κ) = fun t => hypScale κ t * κ :=
    funext fun t => (scaleDeriv κ t).deriv
  rw [gauss, h1, ((scaleDeriv κ x).mul_const κ).deriv]
  have hn := (scalePos κ x).ne'
  field_simp

/-- y 方向的二次项与反向指数项配合，使得两个方向的导数共同满足屏蔽方程。 -/
private noncomputable def profile (κ : ℝ) (p : ℝ × ℝ) : ℝ :=
  hypScale κ p.1 * (1 + κ ^ 2 * p.2 ^ 2) + hypScale (-κ) p.1

private lemma profileX (κ : ℝ) :
    dx (profile κ) = fun p =>
      hypScale κ p.1 * κ * (1 + κ ^ 2 * p.2 ^ 2) + hypScale (-κ) p.1 * (-κ) := by
  funext p
  exact (((scaleDeriv κ p.1).mul_const (1 + κ ^ 2 * p.2 ^ 2)).add
    (scaleDeriv (-κ) p.1)).deriv

private lemma profileXX (κ : ℝ) (p : ℝ × ℝ) :
    dx (dx (profile κ)) p = κ ^ 2 * profile κ p := by
  rw [profileX, dx]
  have d := ((((scaleDeriv κ p.1).mul_const κ).mul_const (1 + κ ^ 2 * p.2 ^ 2)).add
    ((scaleDeriv (-κ) p.1).mul_const (-κ))).deriv
  exact d.trans (by unfold profile; ring)

private lemma profileY (κ : ℝ) :
    dy (profile κ) = fun p => hypScale κ p.1 * (κ ^ 2 * (2 * p.2)) := by
  funext p
  simp [dy, profile]

private lemma profileYY (κ : ℝ) (p : ℝ × ℝ) :
    dy (dy (profile κ)) p = hypScale κ p.1 * (κ ^ 2 * 2) := by
  rw [profileY, dy]
  simp

private lemma screen (κ : ℝ) (p : ℝ × ℝ) :
    laplace (hypScale κ) (profile κ) p - (Real.sqrt 2 * κ) ^ 2 * profile κ p = 0 := by
  have hi : hypScale (-κ) p.1 = (hypScale κ p.1)⁻¹ := by
    rw [hypScale, hypScale, neg_mul, Real.exp_neg]
  have hn := (scalePos κ p.1).ne'
  rw [laplace, profileXX, profileYY, profileX, (scaleDeriv κ p.1).deriv,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [profile, hi]
  field_simp
  ring

end WarpedSurface

open WarpedSurface

theorem OMA.solution : type_of% @OMA.S_mo_431639_c2.main := by
  refine ⟨prescribed, ?_⟩
  intro κ hk
  have hh : ContDiff ℝ ∞ (hypScale κ) := by unfold hypScale; fun_prop
  have hf : ContDiff ℝ ∞ (profile κ) := by unfold profile hypScale; fun_prop
  have fp : ∀ p, 0 < profile κ p := by
    intro p
    unfold profile hypScale
    positivity
  refine ⟨hypGauss κ, profile κ, hf, fp, ?_, screen κ, ?_⟩
  · intro p
    rw [profileYY]
    exact mul_pos (scalePos κ p.1) (mul_pos (pow_pos hk 2) (by norm_num))
  · intro p
    rw [(prescribed _ _ _ hh (scalePos κ) hf fp).mp (screen κ) p, hypGauss,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
