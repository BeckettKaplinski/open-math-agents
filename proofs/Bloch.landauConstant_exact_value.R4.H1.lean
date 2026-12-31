import OMAReductions.R_Bloch_landauConstant_exact_value_R4
import Mathlib

/-!
# Upper bound for the Bloch Landau constant

Proves Rademacher upper bound for the Landau constant using elliptic functions.
-/

-- Credit: @Qwert-ly
-- Credit: @zxcipo753

noncomputable section

namespace Rademacher

open Set Filter Metric Complex PeriodPair
open UpperHalfPlane hiding I σ
open scoped Topology ComplexConjugate Real

private abbrev r : ℂ := ρ
private def L : PeriodPair where
  ω₁ := r
  ω₂ := 1
  indep := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a h ↦ ?_⟩
    change a • (1 : ℂ) = r at h
    have := congrArg Complex.im h
    rw [Complex.real_smul, mul_one, ofReal_im] at this
    exact ρ.im_pos.ne this

private lemma lat (z : ℂ) :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * r + n = z := by
  simp only [PeriodPair.mem_lattice, L, mul_one]

private lemma cr : conj r = -r - 1 := by
  apply Complex.ext <;> norm_num [r, ρ]

private lemma r3 : r ^ 3 = 1 := by
  linear_combination (r - 1) * ρ_sq

private lemma rot_mem {z : ℂ} (hz : z ∈ L.lattice) : r * z ∈ L.lattice := by
  obtain ⟨m,n,rfl⟩ := (lat z).mp hz
  refine (lat _).mpr ⟨n-m,-m,?_⟩
  push_cast
  linear_combination -(m : ℂ) * ρ_sq

private lemma conj_mem {z : ℂ} (hz : z ∈ L.lattice) : conj z ∈ L.lattice := by
  obtain ⟨m,n,rfl⟩ := (lat z).mp hz
  refine (lat _).mpr ⟨-m,n-m,?_⟩
  simp only [map_add, map_mul, map_intCast, cr]
  push_cast
  ring

private def rot : L.lattice ≃ L.lattice where
  toFun z := ⟨r * z, rot_mem z.2⟩
  invFun z := ⟨r * (r * z), rot_mem (rot_mem z.2)⟩
  left_inv z := by
    apply Subtype.ext
    change r * (r * (r * z.val)) = z.val
    linear_combination z.val * r3
  right_inv z := by
    apply Subtype.ext
    change r * (r * (r * z.val)) = z.val
    linear_combination z.val * r3

private def reflection : L.lattice ≃ L.lattice where
  toFun z := ⟨conj z, conj_mem z.2⟩
  invFun z := ⟨conj z, conj_mem z.2⟩
  left_inv _z := Subtype.ext (conj_conj _)
  right_inv _z := Subtype.ext (conj_conj _)

private lemma wp_conj (z : ℂ) : ℘[L] (conj z) = conj (℘[L] z) := by
  unfold weierstrassP
  rw [Complex.conj_tsum, ← reflection.tsum_eq]
  apply tsum_congr
  intro l
  simp [reflection]

private lemma wp'_conj (z : ℂ) : ℘'[L] (conj z) = conj (℘'[L] z) := by
  unfold derivWeierstrassP
  rw [map_neg, Complex.conj_tsum, ← reflection.tsum_eq]
  congr 1
  apply tsum_congr
  intro l
  simp [reflection, map_ofNat]

private lemma G4 : L.G 4 = 0 := by
  have aux : r ^ 4 * L.G 4 = L.G 4 := by
    unfold PeriodPair.G
    conv_lhs => rw [← rot.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro l
    change r ^ 4 * ((r * l.val) ^ 4)⁻¹ = _
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ρ.ne_zero), one_mul]
  have h : r ^ 4 ≠ 1 := by
    rw [show r ^ 4 = r by rw [pow_succ, r3, one_mul]]
    intro e
    exact ρ.im_pos.ne' (congrArg Complex.im e)
  exact (mul_eq_zero.mp (show (r ^ 4 - 1) * L.G 4 = 0 by linear_combination aux)).resolve_left
    (sub_ne_zero.mpr h)

private lemma curve {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * ℘[L] z ^ 3 - L.g₃ := by
  simpa [PeriodPair.g₂, G4] using L.derivWeierstrassP_sq z hz

private def center : ℂ := (1 + 2 * r) / 3

private lemma center_out : center ∉ L.lattice := by
  intro h
  obtain ⟨m,n,e⟩ := (lat _).mp h
  have he : (3 * (m : ℝ) - 2) * ρ.im = 0 := by
    have t := congrArg Complex.im (show 3 * ((m : ℂ) * r + n) = 1 + 2 * r by
      rw [e, center]; ring)
    simp [r] at t
    linarith
  have hm := (mul_eq_zero.mp he).resolve_right ρ.im_pos.ne'
  have : 3 * m = 2 := by exact_mod_cast (sub_eq_zero.mp hm)
  omega

private lemma center_zero : ℘[L] center = 0 := by
  have h : r ^ 2 * ℘[L] (r * center) = ℘[L] center := by
    unfold weierstrassP
    conv_lhs => rw [← rot.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro l
    change r ^ 2 * (1 / (r * center - r * l.val) ^ 2 - 1 / (r * l.val) ^ 2) = _
    rw [← mul_sub, mul_pow, mul_pow, mul_sub, one_div, one_div, mul_inv, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ρ.ne_zero), one_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ρ.ne_zero), one_mul, one_div, one_div]
  let l : L.lattice := ⟨r + 1, L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice⟩
  have e : r * center = center - l.val := by
    change r * center = center - (r + 1)
    unfold center
    linear_combination 2 / 3 * ρ_sq
  rw [e, L.weierstrassP_sub_coe] at h
  have hn : r ^ 2 - 1 ≠ 0 := by
    intro he
    have h1 : r = 1 := by linear_combination r3 - r * he
    exact ρ.im_pos.ne' (congrArg Complex.im h1)
  exact (mul_eq_zero.mp (show (r ^ 2 - 1) * ℘[L] center = 0 by linear_combination h)).resolve_left hn

private lemma hexagon (x y : ℝ) (hx : |x| ≤ 1 / 2)
    (hy : Real.sqrt 3 * |y| ≤ 1 - |x|) : 3 * (x * x + y * y) ≤ 1 := by
  have h := pow_le_pow_left₀ (by positivity) hy 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at h
  have h' := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)
  nlinarith [sq_abs x]

private lemma cover (z : ℂ) : ∃ w ∈ L.lattice, dist z w ≤ 1 / Real.sqrt 3 := by
  obtain ⟨w, hw, he⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  let v := z - w
  have step (a : ℂ) (ha : a ∈ L.lattice) (hn : ‖a‖ = 1) :
      |2 * (v.re * a.re + v.im * a.im)| ≤ 1 := by
    have cmp (b : ℂ) (hb : b ∈ L.lattice) : ‖v‖ ^ 2 ≤ ‖v - b‖ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖z - w‖ ≤ ‖z - w - b‖
      rw [sub_sub, ← dist_eq_norm, ← dist_eq_norm, ← he]
      exact infDist_le_dist_of_mem (L.lattice.add_mem hw hb)
    have p := cmp a ha
    have q := cmp (-a) (L.lattice.neg_mem ha)
    have t := congrArg (fun x : ℝ ↦ x ^ 2) hn
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, neg_re, neg_im] at p q t
    rw [abs_le]
    constructor <;> nlinarith
  have A := step 1 L.ω₂_mem_lattice (norm_one)
  have B := step r L.ω₁_mem_lattice norm_ρ
  have C := step (conj r) (conj_mem L.ω₁_mem_lattice) (by rw [norm_conj, norm_ρ])
  simp only [one_re, one_im, conj_re, conj_im, r, ρ, coe_mk, abs_le] at A B C
  have h := hexagon v.re v.im (by rw [abs_le]; constructor <;> linarith)
    (by rcases le_total 0 v.re with h|h <;> rcases le_total 0 v.im with k|k <;>
          (first | rw [abs_of_nonneg h] | rw [abs_of_nonpos h]) <;>
          (first | rw [abs_of_nonneg k] | rw [abs_of_nonpos k]) <;> linarith)
  refine ⟨w,hw,?_⟩
  rw [dist_eq_norm, le_div_iff₀ (by positivity)]
  change ‖v‖ * Real.sqrt 3 ≤ 1
  have aux : (‖v‖ * Real.sqrt 3) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, normSq_apply]
    linarith
  nlinarith

open ModularForm EisensteinSeries

private lemma eisen (k : ℕ) (hk : 3 ≤ k) :
    L.G k = riemannZeta k * (2 * E hk ρ) := by
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    (finTwoArrowEquiv ℤ).trans L.latticeEquivProd.symm.toEquiv
  have he (v : Fin 2 → ℤ) : (e v).val = (v 0 : ℂ) * r + v 1 := by
    change (L.latticeEquivProd.symm (v 0, v 1)).val = _
    rw [L.latticeEquiv_symm_apply]
    simp [L]
  rw [PeriodPair.G, ← e.tsum_eq]
  trans ∑' v : Fin 2 → ℤ, eisSummand k v ρ
  · apply tsum_congr
    intro v
    rw [he, eisSummand, zpow_neg, zpow_natCast]
  rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show E hk ρ = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k ρ from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

private lemma E4_zero : E₄ ρ = 0 := by
  have hz : riemannZeta (4 : ℕ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have h := eisen 4 (by norm_num)
  rw [G4] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hz)).resolve_left (by norm_num)

private lemma g3_formula : L.g₃ = 8 * (π : ℂ) ^ 6 / 27 * E₆ ρ := by
  have hz : riemannZeta (6 : ℕ) = (π : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by decide)
    rw [show 2 * (3:ℕ) = 6 by decide, show bernoulli 6 = 1 / 42 by decide +kernel] at h
    norm_num [Nat.factorial] at h ⊢; linear_combination h
  rw [PeriodPair.g₃, eisen 6 (by decide), hz]
  change 140 * (_ * (2 * E₆ ρ)) = _
  ring

private lemma E6_sq : E₆ ρ ^ 2 = -1728 * ModularForm.eta r ^ 24 := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq ρ
  rw [E4_zero, ModularForm.discriminant] at h
  linear_combination 1728 * h

private lemma g3_ne : L.g₃ ≠ 0 := by
  have hn : E₆ ρ ≠ 0 := by
    intro he
    have h := E6_sq
    rw [he, zero_pow (by decide)] at h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (eta_ne_zero ρ.2))) h.symm
  rw [g3_formula]
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))
    (by norm_num)) hn

private lemma center_reg : ℘'[L] center ≠ 0 := by
  have h := curve center_out
  rw [center_zero] at h
  intro e
  rw [e] at h
  exact g3_ne (by linear_combination h)

private lemma parameter : ∃ t : ℝ, 0 < t ∧ L.g₃ = 4 * (t : ℂ) ^ 6 := by
  have hcon : conj center = -center := by
    simp [center, cr, map_ofNat]
    ring
  have hp := wp'_conj center
  rw [hcon, L.derivWeierstrassP_neg] at hp
  have hr : (℘'[L] center).re = 0 := by
    have := congrArg Complex.re hp
    simp only [neg_re, conj_re] at this
    linarith
  let b := (℘'[L] center).im
  have hb : ℘'[L] center = b * I := by
    simpa [hr, b] using (Complex.re_add_im (℘'[L] center)).symm
  have h : L.g₃ = (b : ℂ) ^ 2 := by
    have e := curve center_out
    rw [center_zero, hb, mul_pow, I_sq] at e
    linear_combination e
  have hn : b ≠ 0 := by
    intro e
    exact g3_ne (by simp [h, e])
  let t := (b ^ 2 / 4) ^ ((6 : ℝ)⁻¹)
  have ht : t ^ 6 = b ^ 2 / 4 :=
    by simpa [t] using Real.rpow_inv_natCast_pow (x := b ^ 2 / 4) (by positivity) (by decide : (6 : ℕ) ≠ 0)
  refine ⟨t, by unfold t; positivity, ?_⟩
  rw [h]
  exact_mod_cast (show b ^ 2 = 4 * t ^ 6 by linarith)

private lemma propagate {U : Set ℂ} {f g : ℂ → ℂ} {x y : ℂ}
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (e : f =ᶠ[𝓝 x] g) :
    f =ᶠ[𝓝[≠] y] g := by
  have h : meromorphicOrderAt (f - g) x = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [e.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr hz
  have k : meromorphicOrderAt (f - g) y = ⊤ := by
    by_contra hn
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hU hy hx hn h
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp k] with z hz
  exact sub_eq_zero.mp hz

private lemma wp_deriv {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

private lemma wp_second {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2) z := by
  let F := deriv ℘'[L]
  let G := fun u ↦ 6 * ℘[L] u ^ 2
  have near : F =ᶠ[𝓝 center] G := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds center_out,
      (L.analyticOnNhd_derivWeierstrassP _ center_out).continuousAt.eventually_ne center_reg]
      with u hu hn
    have H : (fun w ↦ ℘'[L] w ^ 2) =ᶠ[𝓝 u] (fun w ↦ 4 * ℘[L] w ^ 3 - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with w hw using curve hw
    have D := (L.analyticOnNhd_derivWeierstrassP _ hu).differentiableAt.hasDerivAt
    have E := (D.pow 2).unique
      ((((wp_deriv hu).pow 3).const_mul 4).sub_const L.g₃ |>.congr_of_eventuallyEq H)
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hn)
    unfold F G
    norm_num at E
    linear_combination E
  have H : F =ᶠ[𝓝[≠] z] G :=
    propagate isPreconnected_univ (mem_univ _) (mem_univ _)
      (fun u _ ↦ (L.meromorphic_derivWeierstrassP u).deriv)
      (fun u _ ↦ by unfold G; fun_prop) near
  have A := L.analyticOnNhd_derivWeierstrassP z hz
  have B : ContinuousAt G z := by
    unfold G
    exact continuousAt_const.mul ((wp_deriv hz).continuousAt.pow 2)
  have he : F z = G z := tendsto_nhds_unique
    (A.deriv.continuousAt.continuousWithinAt : Tendsto F (𝓝[≠] z) (𝓝 (F z)))
    ((B.continuousWithinAt : Tendsto G (𝓝[≠] z) (𝓝 (G z))).congr' H.symm)
  exact A.differentiableAt.hasDerivAt.congr_deriv he

private def P (x : ℝ) := (℘[L] x).re
private def Q (x : ℝ) := (℘'[L] x).re

private lemma P_coe (x : ℝ) : (P x : ℂ) = ℘[L] x :=
  conj_eq_iff_re.mp (by rw [← wp_conj, conj_ofReal])
private lemma Q_coe (x : ℝ) : (Q x : ℂ) = ℘'[L] x :=
  conj_eq_iff_re.mp (by rw [← wp'_conj, conj_ofReal])

private lemma outside {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) : (x : ℂ) ∉ L.lattice := by
  intro h
  obtain ⟨m,n,e⟩ := (lat _).mp h
  have hi := congrArg Complex.im e
  simp [r] at hi
  have hm : m = 0 := by
    by_contra hn
    simp [hn, ρ.im_pos.ne'] at hi
  rw [hm, Int.cast_zero, zero_mul, zero_add] at e
  have en : (n : ℝ) = x := by exact_mod_cast e
  have h1 : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by rw [en]; exact hx.1)
  have h2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hx.2])
  omega

private lemma Q_half : Q (1/2) = 0 := by
  have h := L.derivWeierstrassP_add_coe (-(1/2)) ⟨1,L.ω₂_mem_lattice⟩
  change ℘'[L] (-(1/2) + 1) = ℘'[L] (-(1/2)) at h
  rw [show (-(1/2) + 1 : ℂ) = 1/2 by ring, L.derivWeierstrassP_neg] at h
  apply ofReal_injective
  rw [Q_coe, ofReal_zero, ofReal_div, ofReal_one, ofReal_ofNat]
  linear_combination h / 2

section Period
variable {t : ℝ} (ht : 0 < t) (hg : L.g₃ = 4 * (t : ℂ) ^ 6)
include hg

private lemma real_curve {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) :
    Q x ^ 2 = 4 * P x ^ 3 - 4 * t ^ 6 := by
  apply ofReal_injective
  push_cast
  rw [P_coe, Q_coe, ← hg]
  exact curve (outside hx)

include ht
private lemma P_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) : 0 < P x := by
  have h : 0 < P x ^ 3 := by nlinarith [real_curve hg hx, pow_pos ht 6, sq_nonneg (Q x)]
  exact (show Odd 3 from ⟨1,rfl⟩).pow_pos_iff.mp h

private lemma Q_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) : Q x < 0 := by
  have D (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (1/2)) : HasDerivAt Q (6 * P y ^ 2) y := by
    have H := wp_second (outside hy)
    rw [← P_coe, ← ofReal_pow, ← ofReal_ofNat (n := 6), ← ofReal_mul] at H
    change HasDerivAt (fun x : ℝ => (℘'[L] (x : ℂ)).re) (6 * P y ^ 2) y
    simpa only [ofReal_re] using H.real_of_complex
  have hm : StrictMonoOn Q (Ioc (0 : ℝ) (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun y hy ↦ (D y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' := interior_subset hy
    rw [(D _ hy').deriv]
    have := P_pos ht hg hy'
    positivity
  rw [← Q_half]
  exact hm (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr (by norm_num)) hx.2

private def subU (t x : ℝ) : ℝ := t ^ 6 / P x ^ 3
private def subD (t x : ℝ) : ℝ := -3 * t ^ 6 * Q x / P x ^ 4

omit ht hg in
private lemma sub_zero (t : ℝ) : subU t 0 = 0 := by simp [subU, P]

omit ht in
private lemma sub_half (ht' : t ≠ 0) : subU t (1/2) = 1 := by
  have h := real_curve hg (right_mem_Ioc.mpr (by norm_num : (0 : ℝ) < 1/2))
  rw [Q_half] at h
  unfold subU
  rw [show P (1/2) ^ 3 = t ^ 6 by linarith]
  exact div_self (pow_ne_zero _ ht')

private lemma sub_deriv {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) :
    HasDerivAt (subU t) (subD t x) x := by
  have h : HasDerivAt P (Q x) x := (wp_deriv (outside hx)).real_of_complex
  have hn := (P_pos ht hg hx).ne'
  refine ((hasDerivAt_const x (t ^ 6)).fun_div (h.fun_pow 3) (pow_ne_zero _ hn)).congr_deriv ?_
  unfold subD
  norm_num
  field_simp

omit ht hg in
private lemma invP_cont : ContinuousAt (fun x : ℝ ↦ (P x)⁻¹) 0 := by
  have A : ContinuousAt (℘[L]⁻¹) 0 := by
    rw [continuousAt_iff_punctured_nhds, Pi.inv_apply, L.weierstrassP_zero, inv_zero]
    apply tendsto_zero_of_meromorphicOrderAt_pos
    rw [meromorphicOrderAt_inv, L.order_weierstrassP 0 L.lattice.zero_mem]
    norm_num
  have B : ContinuousAt (℘[L]⁻¹) ((0 : ℝ) : ℂ) := by simpa using A
  have C := Complex.continuous_re.continuousAt.comp (B.comp Complex.continuous_ofReal.continuousAt)
  simpa only [Function.comp_def, Pi.inv_apply, ← P_coe, ← ofReal_inv, ofReal_re] using C

private lemma sub_cont : ContinuousOn (subU t) (Icc 0 (1/2)) := by
  rintro x ⟨hx,hx'⟩
  rcases hx.eq_or_lt with rfl|h
  · have H : ContinuousAt (fun x : ℝ => t ^ 6 * (P x)⁻¹ ^ 3) 0 :=
      (continuousAt_const (y := t ^ 6)).mul (invP_cont.pow 3)
    have hfun : subU t = fun x : ℝ => t ^ 6 * (P x)⁻¹ ^ 3 := by
      funext x
      simp [subU, div_eq_mul_inv, inv_pow]
    rw [hfun]
    exact H.continuousWithinAt
  · exact (sub_deriv ht hg ⟨h,hx'⟩).continuousAt.continuousWithinAt

private lemma sub_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) : 0 < subD t x := by
  have hn := Q_neg ht hg hx
  have hp := P_pos ht hg (Ioo_subset_Ioc_self hx)
  unfold subD
  rw [show -3 * t ^ 6 * Q x = 3 * t ^ 6 * (-Q x) by ring]
  have := neg_pos.mpr hn
  positivity

private lemma integrand {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    subD t x • ((subU t x : ℂ) ^ ((1 : ℂ)/6-1) * (1 - (subU t x : ℂ)) ^ ((1 : ℂ)/2-1))
      = ↑(6*t) := by
  have h := real_curve hg (Ioo_subset_Ioc_self hx)
  have hp := P_pos ht hg (Ioo_subset_Ioc_self hx)
  have hq := Q_neg ht hg hx
  have hu : 0 < subU t x := by unfold subU; positivity
  have hv : 1 - subU t x = Q x ^ 2 / (4 * P x ^ 3) := by
    unfold subU
    field_simp; linarith
  have hw : 0 < 1 - subU t x := by
    rw [hv]
    have := hq.ne
    positivity
  have hd := sub_pos ht hg hx
  have A : subD t x * ((subU t x) ^ ((1:ℝ)/6-1) * (1 - subU t x) ^ ((1:ℝ)/2-1)) = 6*t := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hu.le, ← Real.rpow_mul_natCast hw.le,
      show ((1:ℝ)/6-1) * ↑(6:ℕ) = -↑(5:ℕ) by norm_num,
      show ((1:ℝ)/2-1) * ↑(6:ℕ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg hu.le, Real.rpow_neg hw.le, Real.rpow_natCast, Real.rpow_natCast, hv]
    unfold subD subU
    have hn := hq.ne
    field_simp; ring
  rw [Complex.real_smul]
  simpa only [ofReal_mul, ofReal_cpow hu.le, ofReal_cpow hw.le, ofReal_sub, ofReal_div,
    ofReal_one, ofReal_ofNat] using congrArg Complex.ofReal A

private lemma period : 3 * t = Real.Gamma (1/6) * Real.sqrt π / Real.Gamma (2/3) := by
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((1:ℂ)/6-1) * (1-(u : ℂ)) ^ ((1:ℂ)/2-1)
  have H : (∫ x in (0:ℝ)..1/2, subD t x • (F ∘ subU t) x) =
      ∫ u in subU t 0..subU t (1/2), F u := by
    apply intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    · rw [uIcc_of_le (by norm_num)]
      exact sub_cont ht hg
    · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
      exact fun x hx ↦ sub_deriv ht hg (Ioo_subset_Ioc_self hx)
    · rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
      exact fun x hx ↦ (sub_pos ht hg hx).le
  rw [sub_zero, sub_half hg ht.ne'] at H
  have J : betaIntegral (1/6) (1/2) = ((3*t : ℝ) : ℂ) := by
    change (∫ u in (0:ℝ)..1, F u) = _
    rw [← H]
    dsimp only [F, Function.comp_apply]
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ ((6*t : ℝ) : ℂ))
      (by norm_num) (fun x hx ↦ integrand ht hg hx), intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  apply ofReal_injective
  rw [← J, betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    show (1:ℂ)/6 + 1/2 = 2/3 by norm_num, ← Real.Gamma_one_half_eq]
  simp only [ofReal_div, ofReal_mul, ← Gamma_ofReal, ofReal_one, ofReal_ofNat]

end Period

open MatrixGroups SlashInvariantForm
open scoped ModularForm Manifold ArithmeticFunction.sigma

private abbrev q := Function.Periodic.qParam 1

private lemma q_limit {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n ↦ c n • q z ^ n) (f z)) :
    Tendsto f atImInfty (𝓝 (c 0)) := by
  let F := fun (z : ℍ) (n : ℕ) ↦ c n • q z ^ n
  let g := fun n : ℕ ↦ c n • (0 : ℂ) ^ n
  have hq : Tendsto (fun z : ℍ ↦ q z) atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have H : Tendsto (fun z ↦ ∑' n, F z n) atImInfty (𝓝 (∑' n, g n)) := by
    apply tendsto_tsum_of_dominated_convergence (f := F) (g := g) (h ρ).summable.norm
    · exact fun n ↦ tendsto_const_nhds.smul (hq.pow n)
    · have hp := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero (h := 1) r)
      filter_upwards [hq.norm.eventually (gt_mem_nhds (by simpa using hp : ‖(0:ℂ)‖ < ‖q ρ‖))]
        with z hz n
      simp only [F, norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (norm_nonneg _)
  have hg : ∑' n, g n = c 0 := by
    rw [tsum_eq_single 0]
    · simp [g]
    · intro n hn
      simp [g, zero_pow hn]
  rw [hg] at H
  exact H.congr fun z ↦ (h z).tsum_eq

private lemma E2_limit : Tendsto E2 atImInfty (𝓝 1) := by
  let c := fun n : ℕ ↦ if n = 0 then (1 : ℂ) else -24 * σ 1 n
  have h : ∀ z : ℍ, HasSum (fun n ↦ c n • q z ^ n) (E2 z) := by
    intro z
    simpa only [c, q, Function.Periodic.qParam, ofReal_one, div_one] using
      hasSum_qExpansion_E2 (z := z)
  simpa [c] using q_limit h

private lemma E_limit {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    Tendsto (E hk) atImInfty (𝓝 1) := by
  have h := ModularFormClass.analyticAt_cuspFunction_zero (E hk) one_pos one_mem_strictPeriods_SL
  have h0 : cuspFunction 1 (E hk) 0 = 1 := by
    simpa [qExpansion_coeff] using E_qExpansion_coeff_zero hk he
  have H := h.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [h0] at H
  exact H.congr fun z ↦ SlashInvariantFormClass.eq_cuspFunction (E hk) z
    one_mem_strictPeriods_SL one_ne_zero

private lemma d4_limit :
    Tendsto (Derivative.normalizedDerivOfComplex E₄) atImInfty (𝓝 0) := by
  let C := cuspFunction 1 E₄
  have hc : AnalyticAt ℂ C 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hq : Tendsto (fun z : ℍ ↦ q z) atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have h := (hc.deriv.continuousAt.tendsto.comp hq).mul hq
  rw [mul_zero] at h
  apply h.congr
  intro z
  have he : E₄ ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] C ∘ q := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (SlashInvariantFormClass.eq_cuspFunction E₄ ⟨w,hw⟩ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have hd : HasDerivAt q (q z * (2 * π * I)) (z : ℂ) := by
    have hqf : q = fun x : ℂ => cexp (2 * π * I * x) := by
      funext x
      simp [q, Function.Periodic.qParam]
    rw [hqf]
    simpa [q, Function.Periodic.qParam] using
      (((hasDerivAt_id' (z : ℂ)).const_mul (2 * π * I)).cexp)
  have hC : DifferentiableAt ℂ C (q z) :=
    ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (Function.Periodic.norm_qParam_lt_one one_pos z.2)
  rw [Derivative.normalizedDerivOfComplex,
    ((hC.hasDerivAt.comp (z : ℂ) hd).congr_of_eventuallyEq he).deriv]
  change deriv C (q z) * q z = _
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  field

private lemma serre4 (z : ℍ) : Derivative.serreDerivative 4 E₄ z = -(1/3) * E₆ z := by
  let S := Derivative.serreDerivative 4 E₄
  have inv (γ : SL(2, ℤ)) : S ∣[(6 : ℤ)] γ = S := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ,rfl⟩
    have h : (⇑E₄ ∣[(4 : ℤ)] γ) = ⇑E₄ := by
      rw [SL_slash, slash_action_eqn _ _ hγ]
    simpa [S] using Derivative.serreDerivative_slash_invariant E₄.holo' h
  have h4 : Tendsto E₄ atImInfty (𝓝 1) := E_limit _ ⟨2,rfl⟩
  have h6 : Tendsto E₆ atImInfty (𝓝 1) := E_limit _ ⟨3,rfl⟩
  have hS : Tendsto S atImInfty (𝓝 (-(1/3))) := by
    have h := d4_limit.sub ((E2_limit.const_mul (4 * (12:ℂ)⁻¹)).mul h4)
    rw [show (-(1/3) : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 by norm_num]
    exact h
  let A : ModularForm 𝒮ℒ 6 :=
    { toFun := S
      slash_action_eq' := fun _ ⟨γ,hγ⟩ ↦ hγ ▸ inv γ
      holo' := Derivative.serreDerivative_mdifferentiable 4 E₄.holo'
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [inv γ]
        exact hS.isBigO_one ℝ }
  obtain ⟨c,hc⟩ : ∃ c : ℂ, c • E₆ = A :=
    (finrank_eq_one_iff_of_nonzero' E₆ (E_ne_zero _ ⟨3,rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_six_rank_one) A
  have he (w : ℍ) : c * E₆ w = S w := DFunLike.congr_fun hc w
  have ht := tendsto_nhds_unique ((h6.const_mul c).congr he) hS
  rw [mul_one] at ht
  rw [← ht]
  exact (he z).symm

private def X (a : ℝ) (z : ℂ) := (a : ℂ) ^ 2 * E₄ (ofComplex z) / ModularForm.eta z ^ 8

private lemma X_deriv (a : ℝ) (z : ℍ) :
    HasDerivAt (X a) (-(2 * π * I / 3) * (a : ℂ) ^ 2 * E₆ z / ModularForm.eta z ^ 8) (z : ℂ) := by
  have he := eta_ne_zero z.2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  have h4 : HasDerivAt (E₄ ∘ ofComplex)
      (2 * π * I * (4 * 12⁻¹ * E2 z * E₄ z - (1/3) * E₆ z)) (z : ℂ) := by
    have h := serre4 z
    rw [Derivative.serreDerivative, Derivative.normalizedDerivOfComplex] at h
    have e := (mdifferentiableAt_iff.mp (E₄.holo' z)).hasDerivAt
    refine e.congr_deriv ?_
    have hn : (2 * π * I : ℂ) ≠ 0 := by simp [hπ, hi]
    apply mul_left_cancel₀ (inv_ne_zero hn)
    rw [inv_mul_cancel_left₀ hn]
    linear_combination h
  have hd : HasDerivAt ModularForm.eta ((π * I / 12 * E2 z) * ModularForm.eta z) (z : ℂ) := by
    rw [← logDeriv_eta_eq_E2, logDeriv_apply, div_mul_cancel₀ _ he]
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2).hasDerivAt
  refine ((h4.const_mul ((a:ℂ)^2)).fun_div (hd.fun_pow 8) (pow_ne_zero _ he)).congr_deriv ?_
  rw [Function.comp_apply, ofComplex_apply]
  norm_num
  field_simp; ring

private abbrev disk := ball (0 : ℂ) 1

private lemma origin : (0 : ℂ) ∈ disk := mem_ball_self one_pos

private lemma lift_curve (f d : ℂ → ℂ) (hf : DifferentiableOn ℂ f disk)
    (hd : DifferentiableOn ℂ d disk) (hn : ∀ z ∈ disk, d z ≠ 0) (h0 : f 0 = 0)
    (hode : ∀ z ∈ disk, deriv f z ^ 2 = (4 * f z ^ 3 - L.g₃) * d z ^ 2) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ ‖deriv g 0‖ = ‖d 0‖ ∧
      ∀ z ∈ disk, g z ∉ L.lattice := by
  have A := L.analyticOnNhd_weierstrassP center center_out
  have B : deriv ℘[L] center ≠ 0 := by rw [L.deriv_weierstrassP]; exact center_reg
  let j := A.hasStrictDerivAt.localInverse _ _ _ B
  let k := j ∘ f
  have hj : AnalyticAt ℂ j (f 0) := by
    rw [h0, ← center_zero]
    exact A.analyticAt_localInverse B
  have hk : AnalyticAt ℂ k 0 := hj.comp (hf.analyticAt (isOpen_ball.mem_nhds origin))
  have k0 : k 0 = center := by
    change j (f 0) = _
    rw [h0, ← center_zero]
    exact (A.hasStrictDerivAt.eventually_left_inverse B).self_of_nhds
  have e : ℘[L] ∘ k =ᶠ[𝓝 0] f := by
    have T := (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds origin)).tendsto
    rw [h0.trans center_zero.symm] at T
    exact T.eventually (A.hasStrictDerivAt.eventually_right_inverse B)
  have hsq : ∀ᶠ z in 𝓝 (0 : ℂ), deriv k z ^ 2 = d z ^ 2 := by
    have hc : ContinuousAt (fun z ↦ 4 * f z ^ 3 - L.g₃) 0 :=
      (continuousAt_const.mul ((hf.continuousOn.continuousAt
        (isOpen_ball.mem_nhds origin)).pow 3)).sub continuousAt_const
    have hk0 : k 0 ∉ L.lattice := by rw [k0]; exact center_out
    filter_upwards [e.eventuallyEq_nhds, hk.eventually_analyticAt,
      hc.eventually_ne (y := 0) (by simp [h0, g3_ne]),
      hk.continuousAt (L.isClosed_lattice.isOpen_compl.mem_nhds hk0),
      isOpen_ball.mem_nhds origin] with z he ha hne hout hz
    have h := hode z hz
    rw [← he.deriv_eq, ((wp_deriv hout).comp z ha.differentiableAt.hasDerivAt).deriv,
      mul_pow, curve hout, show ℘[L] (k z) = f z from he.eq_of_nhds] at h
    exact mul_left_cancel₀ hne h
  obtain ⟨s,hs,he⟩ : ∃ s : ℂ, ‖s‖ = 1 ∧ deriv k 0 = s * d 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.self_of_nhds with h|h
    · exact ⟨1, norm_one, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa using h⟩
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have ds : DifferentiableOn ℂ (fun z ↦ s * d z) disk := (differentiableOn_const s).mul hd
  obtain ⟨g,hg0,hg⟩ := ds.isExactOn_ball.with_val_at 0 center
  have dg : DifferentiableOn ℂ g disk := fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  have ne : ∀ᶠ z in 𝓝 (0 : ℂ), deriv k z + s * d z ≠ 0 := by
    have h := hk.deriv.continuousAt.add
      (ds.continuousOn.continuousAt (isOpen_ball.mem_nhds origin))
    apply h.eventually_ne
    change deriv k 0 + s * d 0 ≠ 0
    rw [he, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hs0 (hn 0 origin))
  have hs2 : s ^ 2 = 1 := by
    have h := hsq.self_of_nhds
    rw [he, mul_pow] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 (hn 0 origin)) (h.trans (one_mul _).symm)
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt k (s * d z) z ∧ z ∈ disk := by
    filter_upwards [hk.eventually_analyticAt, ne, hsq, isOpen_ball.mem_nhds origin]
      with z ha hne hz hu
    refine ⟨ha.differentiableAt.hasDerivAt.congr_deriv ?_,hu⟩
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hne
    rw [mul_zero, ← sq_sub_sq, mul_pow, hs2, one_mul, hz, sub_self]
  obtain ⟨ε,hε,H⟩ := Metric.mem_nhds_iff.mp hnear
  have ek : g =ᶠ[𝓝 0] k := by
    filter_upwards [ball_mem_nhds (0:ℂ) hε] with z hz
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (dg.mono (fun _ h ↦ (H h).2))
      (fun _ h ↦ (H h).1.differentiableAt.differentiableWithinAt)
      (fun x h ↦ ((hg x (H h).2).deriv.trans (H h).1.deriv.symm))
      (mem_ball_self hε) (hg0.trans k0.symm) hz
  have ep : ℘[L] ∘ g =ᶠ[𝓝 0] f := (ek.fun_comp ℘[L]).trans e
  refine ⟨g,dg,by rw [(hg 0 origin).deriv, norm_mul, hs, one_mul],?_⟩
  intro z hz hlat
  have ag : AnalyticOnNhd ℂ g disk := dg.analyticOnNhd isOpen_ball
  have af : AnalyticOnNhd ℂ f disk := hf.analyticOnNhd isOpen_ball
  have hp : MeromorphicOn (℘[L] ∘ g) disk :=
    fun w hw ↦ (L.meromorphic_weierstrassP _).comp_analyticAt (ag w hw)
  have eq := propagate (convex_ball _ _).isPreconnected origin hz hp
    (fun w hw ↦ (af w hw).meromorphicAt) ep
  have n : deriv g z ≠ 0 := by rw [(hg z hz).deriv]; exact mul_ne_zero hs0 (hn z hz)
  have h := (af z hz).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr eq, meromorphicOrderAt_comp_of_deriv_ne_zero (ag z hz) n,
    L.order_weierstrassP _ hlat] at h
  have h' : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h
  rw [WithTop.coe_le_coe] at h'
  omega

private def cay (z : ℂ) := (r - conj r * z) / (1 - z)

private lemma cay_zero : cay 0 = r := by simp [cay]

private lemma den {z : ℂ} (hz : z ∈ disk) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hz
  simp [disk, mem_ball] at hz

private lemma cay_pos {z : ℂ} (hz : z ∈ disk) : 0 < (cay z).im := by
  have h : ‖z‖ < 1 := by simpa [disk, mem_ball] using hz
  have hp : 0 < 1 - normSq z := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [cay, div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (den hz))
  convert mul_pos ρ.im_pos hp using 1
  simp only [sub_im, sub_re, one_re, one_im, mul_re, mul_im, conj_re, conj_im,
    normSq_apply, r, coe_im]
  ring

private lemma cay_deriv {z : ℂ} (hz : z ∈ disk) :
    HasDerivAt cay ((r - conj r) / (1 - z) ^ 2) z := by
  refine ((((hasDerivAt_id' z).const_mul (conj r)).const_sub r).fun_div
    ((hasDerivAt_id' z).const_sub 1) (den hz)).congr_deriv ?_
  ring

private lemma cay_factor : r - conj r = (Real.sqrt 3 : ℂ) * I := by
  apply Complex.ext <;> norm_num [r, ρ]

private def scale (a : ℝ) (z : ℂ) :=
  (π * I / (3 * (a:ℂ))) * ModularForm.eta (cay z) ^ 4 * ((r - conj r) / (1 - z) ^ 2)

private lemma scale_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ disk) : scale a z ≠ 0 := by
  unfold scale
  rw [cay_factor]
  have hn : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he := eta_ne_zero (cay_pos hz)
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hp I_ne_zero)
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha.ne'))) (pow_ne_zero _ he))
      (div_ne_zero (mul_ne_zero hn I_ne_zero) (pow_ne_zero _ (den hz)))

private lemma scale_diff (a : ℝ) : DifferentiableOn ℂ (scale a) disk := by
  intro z hz
  have h := (differentiableAt_eta_of_mem_upperHalfPlaneSet (cay_pos hz)).comp z
    (cay_deriv hz).differentiableAt
  have hc : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - u) ^ 2) z := by fun_prop
  have hv : DifferentiableAt ℂ (fun u : ℂ ↦ (r - conj r) / (1 - u) ^ 2) z :=
    (differentiableAt_const _).div hc (pow_ne_zero _ (den hz))
  exact (((differentiableAt_const (π * I / (3 * (a : ℂ)))).mul
    (h.pow 4)).mul hv).differentiableWithinAt

private lemma X_ode {a : ℝ} (ha : 0 < a) (ha6 : L.g₃ = 6912 * (a:ℂ)^6)
    (z : ℍ) :
    (-(2 * π * I / 3) * (a : ℂ) ^ 2 * E₆ z / ModularForm.eta z ^ 8) ^ 2 =
      (4 * X a z ^ 3 - L.g₃) * (π * I / (3 * (a:ℂ)) * ModularForm.eta z ^ 4) ^ 2 := by
  have he := eta_ne_zero z.2
  have hn := ofReal_ne_zero.mpr ha.ne'
  have h : E₆ z ^ 2 = E₄ z ^ 3 - 1728 * ModularForm.eta z ^ 24 := by
    have H := discriminant_eq_E₄_cube_sub_E₆_sq z
    rw [ModularForm.discriminant] at H
    linear_combination 1728 * H
  rw [X, ofComplex_apply, ha6, div_pow, mul_pow, h]
  field_simp; ring

private lemma disk_map {a : ℝ} (ha : 0 < a) (ha6 : L.g₃ = 6912 * (a:ℂ)^6) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ ‖deriv g 0‖ = ‖scale a 0‖ ∧
      ∀ z ∈ disk, g z ∉ L.lattice := by
  refine lift_curve (X a ∘ cay) (scale a) ?_ (scale_diff _) (fun _ hz ↦ scale_ne ha hz) ?_ ?_
  · exact fun z hz ↦ ((X_deriv a ⟨cay z,cay_pos hz⟩).comp z
      (cay_deriv hz)).differentiableAt.differentiableWithinAt
  · simp [cay_zero, X, r, ofComplex_apply, E4_zero]
  · intro z hz
    let w : ℍ := ⟨cay z,cay_pos hz⟩
    rw [((X_deriv a w).comp z (cay_deriv hz)).deriv, mul_pow, X_ode ha ha6]
    change (4 * X a w ^ 3 - L.g₃) * _ * _ = (4 * X a w ^ 3 - L.g₃) * _
    unfold scale
    rw [mul_pow (_ * (ModularForm.eta (cay z)) ^ 4), mul_assoc]

private lemma norm_E6 {a : ℝ} (ha : 0 < a) (ha6 : L.g₃ = 6912 * (a:ℂ)^6) :
    ‖E₆ ρ‖ = 6912 * a ^ 6 * 27 / (8 * π ^ 6) := by
  have h := congrArg (fun u : ℂ ↦ ‖u‖) (g3_formula.symm.trans ha6)
  simp only [norm_mul, norm_div, norm_pow, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos ha] at h
  apply (eq_div_iff (by positivity : 8 * π ^ 6 ≠ 0)).mpr
  linear_combination 27 * h

private lemma norm_scale {a : ℝ} (ha : 0 < a) (ha6 : L.g₃ = 6912 * (a:ℂ)^6) :
    ‖scale a 0‖ ^ 6 = 11664 * a ^ 6 / π ^ 6 := by
  have h := congrArg (fun u : ℂ ↦ ‖u‖) E6_sq
  simp only [norm_pow, norm_mul, norm_neg, norm_ofNat, norm_E6 ha ha6] at h
  have hη : ‖ModularForm.eta r‖ ^ 24 = (6912 * a ^ 6 * 27 / (8 * π ^ 6)) ^ 2 / 1728 := by
    linarith
  have hs : Real.sqrt 3 ^ 6 = 27 := by
    rw [show (6:ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [scale, cay_zero, cay_factor,
    norm_mul, norm_div, norm_pow, norm_I, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos ha, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_ofNat, mul_one]
  rw [mul_pow, mul_pow, ← pow_mul, show (4:ℕ) * 6 = 24 by decide, hη]
  have hnorm : ‖(1 : ℂ) - 0‖ = 1 := by simp
  rw [hnorm]
  simp only [one_pow, div_one]
  rw [hs]
  have hp := Real.pi_ne_zero
  field_simp; ring

private def R : ℝ := Real.Gamma (1/3) * Real.Gamma (5/6) / Real.Gamma (1/6)

private lemma gamma_eq {t : ℝ} (ht : 0 < t) (hg : L.g₃ = 4 * (t:ℂ)^6) :
    R * (3 * t) = 2 ^ ((1:ℝ)/3) * π := by
  have hd := Real.Gamma_mul_Gamma_add_half (1/3)
  rw [show (1:ℝ)/3 + 1/2 = 5/6 by norm_num, show 2 * ((1:ℝ)/3) = 2/3 by norm_num,
    show (1:ℝ) - 2/3 = 1/3 by norm_num] at hd
  have hn := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/6)).ne'
  have hm := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 2/3)).ne'
  rw [R, hd, period ht hg]
  calc
    _ = 2 ^ ((1:ℝ)/3) * (Real.sqrt π) ^ 2 := by field_simp
    _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]

private lemma normalized (hR : 0 < R) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ R * ‖deriv g 0‖ = 1 / Real.sqrt 3 ∧
      ∀ z ∈ disk, g z ∉ L.lattice := by
  obtain ⟨t,ht,hg⟩ := parameter
  let a := (t^6 / 1728) ^ ((6:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have e : a ^ 6 = t ^ 6 / 1728 := by
    simpa [a] using Real.rpow_inv_natCast_pow (x := t ^ 6 / 1728) (by positivity)
      (by decide : (6:ℕ) ≠ 0)
  have ha6 : L.g₃ = 6912 * (a:ℂ)^6 := by
    rw [hg]
    exact_mod_cast (show 4 * t ^ 6 = 6912 * a ^ 6 by linarith)
  obtain ⟨g,dg,eg,hout⟩ := disk_map ha ha6
  refine ⟨g,dg,?_,hout⟩
  have h := congrArg (fun x : ℝ ↦ x ^ 6) (gamma_eq ht hg)
  have hp : ((2 : ℝ) ^ ((1:ℝ) / 3)) ^ 6 = 4 := by
    rw [← Real.rpow_mul_natCast (by norm_num),
      show ((1:ℝ)/3) * ↑(6:ℕ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  change (R * (3 * t)) ^ 6 = (2 ^ ((1:ℝ)/3) * π) ^ 6 at h
  rw [mul_pow, mul_pow, mul_pow, hp] at h
  have hs : Real.sqrt 3 ^ 6 = 27 := by
    rw [show (6:ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp ?_
  rw [mul_pow, eg, norm_scale ha ha6, e, div_pow 1, hs]
  have hπ := Real.pi_ne_zero
  field_simp; linarith

theorem upper (hR : 0 < R) : Bloch.landauConstant ≤ R := by
  obtain ⟨g,dg,he,hout⟩ := normalized hR
  let c := deriv g 0
  have hc : c ≠ 0 := by
    intro h
    change R * ‖c‖ = _ at he
    rw [h, norm_zero, mul_zero] at he
    exact (by positivity : 0 < 1 / Real.sqrt 3).ne he
  let f := fun z ↦ g z / c
  have df : DifferentiableOn ℂ f disk := dg.div_const c
  have df0 : deriv f 0 = 1 := by
    have D := (dg.differentiableAt (isOpen_ball.mem_nhds origin)).hasDerivAt.div_const c
    exact D.deriv.trans (div_self hc)
  unfold Bloch.landauConstant
  apply csSup_le
  · refine ⟨0,?_⟩
    intro F _ _
    exact ⟨0,by simp⟩
  intro B hB
  obtain ⟨x,hx⟩ := hB f df df0
  obtain ⟨w,hw,hd⟩ := cover (x*c)
  by_contra! h
  have hmem : w / c ∈ ball x B := by
    rw [mem_ball, dist_eq_norm, div_sub' hc, mul_comm c x, norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr hc)]
    rw [dist_comm, dist_eq_norm, ← he] at hd
    exact hd.trans_lt (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hc))
  obtain ⟨z,hz,heq⟩ := hx hmem
  have e : g z = w := (div_left_inj' hc).mp heq
  exact hout z hz (e.symm ▸ hw)

end Rademacher

end

theorem OMA.solution : OMA.R_Bloch_landauConstant_exact_value_R4.H1 := by
  intro _ _ h
  exact Rademacher.upper h
