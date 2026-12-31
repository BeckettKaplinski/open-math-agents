import OMAStatements.S_mo_260077_c2

open Real MeasureTheory Set
open OMA.S_mo_260077_c2
noncomputable section
namespace Quadrature
variable {n : ℕ}

abbrev box (n : ℕ) := Metric.closedBall (0 : Coeff n) 2

lemma inside {x : Coeff n} : x ∈ box n ↔ ‖x‖ ≤ 2 := by
  simp [box, Metric.mem_closedBall]

lemma stepIntegral (b c : ℝ) (hc : c ∈ Icc 0 b) :
    (∫ t in (0 : ℝ)..b, if t ≤ c then (1 : ℝ) else 0) = c := by
  have h := intervalIntegral.integral_indicator (μ := volume) (f := fun _ => (1 : ℝ)) hc
  simpa [Set.indicator, intervalIntegral.integral_const] using h

lemma detect {f : Coeff n → ℝ} (hf : Continuous f) (s : ℝ) :
    (∫ x : Coeff n, max (2 - ‖x‖) 0 * max (s - f x) 0) = 0 ↔
      ∀ x ∈ box n, s ≤ f x := by
  let w := fun x : Coeff n => max (2 - ‖x‖) 0 * max (s - f x) 0
  have hout : ∀ x ∉ box n, w x = 0 := by
    intro x hx
    rw [inside, not_le] at hx
    simp [w, max_eq_right (sub_nonpos.mpr hx.le)]
  constructor
  · intro h
    have hw : Continuous w := by unfold w; fun_prop
    have hs : HasCompactSupport w := HasCompactSupport.intro (isCompact_closedBall _ _) hout
    have sub : Metric.ball (0 : Coeff n) 2 ⊆ {x | s ≤ f x} := by
      intro x hx
      change s ≤ f x
      by_contra! hlt
      have hn : ‖x‖ < 2 := by simpa [Metric.mem_ball] using hx
      have hp : 0 < w x := mul_pos (lt_max_of_lt_left (sub_pos.mpr hn))
        (lt_max_of_lt_left (sub_pos.mpr hlt))
      exact (hw.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hs
        (fun y => mul_nonneg (le_max_right _ _) (le_max_right _ _)) hp.ne').ne' h
    have hc := closure_minimal sub (isClosed_le continuous_const hf)
    rw [closure_ball _ (by norm_num)] at hc
    exact fun _ hx => hc hx
  · intro h
    have hw : w = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ box n
      · simp [w, max_eq_right (sub_nonpos.mpr (h x hx))]
      · exact hout x hx
    change (∫ x, w x) = 0
    rw [hw, integral_zero]

lemma level_value {f : Coeff n → ℝ} (hf : Continuous f) {x : Coeff n}
    (hx : x ∈ box n) (hm : ∀ y ∈ box n, f x ≤ f y) (hn : 0 ≤ f x) :
    levels f = min (f x) 1 := by
  unfold levels
  refine Eq.trans ?_ (stepIntegral 1 (min (f x) 1) ⟨le_min hn zero_le_one, min_le_right _ _⟩)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp only [detect hf, le_min_iff, and_iff_left hs.2]
  exact if_congr ⟨fun h => (detect hf s).mp h x hx, fun h => (detect hf s).mpr (fun y hy => h.trans (hm y hy))⟩ rfl rfl

lemma level_zero {f : Coeff n → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    levels f = 0 ↔ ∃ x ∈ box n, f x = 0 := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : Coeff n) 2).exists_isMinOn
    ⟨0, inside.mpr (by simp)⟩ hf.continuousOn
  rw [level_value hf hx (fun _ hy => hm hy) (hn x)]
  constructor
  · intro h
    exact ⟨x, hx, by have := hn x; grind⟩
  · rintro ⟨y, hy, he⟩
    have h : f x ≤ f y := hm hy
    rw [show f x = 0 by linarith [hn x]]
    norm_num

lemma select_coord {g : Coeff n → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (he : ∃ x ∈ box n, g x = 0) (i : Fin n) :
    ∃ x ∈ box n, g x = 0 ∧ x i = extract g i := by
  obtain ⟨a, ha, hz⟩ := he
  have hc := (isCompact_closedBall (0 : Coeff n) 2).inter_right
    (isClosed_eq hg (continuous_const (y := (0 : ℝ))))
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨a, ha, hz⟩ (continuous_apply i).continuousOn
  have hx0 : g x = 0 := hx.2
  refine ⟨x, hx.1, hx0, ?_⟩
  have hb := (norm_le_pi_norm x i).trans (inside.mp hx.1)
  rw [Real.norm_eq_abs, abs_le] at hb
  have test (t : ℝ) :
      levels (fun y => g y + max (t - (y i + 2)) 0) = 0 ↔ t ≤ x i + 2 := by
    rw [level_zero (by fun_prop) (fun y => add_nonneg (hn y) (le_max_right _ _))]
    constructor
    · rintro ⟨y, hy, h⟩
      have h0 : g y = 0 := by linarith [hn y, le_max_right (t - (y i + 2)) 0]
      have h1 : y i ≤ x i := hm (show y ∈ box n ∩ {z | g z = 0} from ⟨hy, h0⟩)
      linarith [le_max_left (t - (y i + 2)) 0]
    · intro h
      exact ⟨x, hx.1, by simp [hx0, max_eq_right (sub_nonpos.mpr h)]⟩
  unfold extract
  simp only [test]
  rw [stepIntegral 4 (x i + 2) ⟨by linarith, by linarith⟩]
  ring

lemma cost_cont : Continuous (@cost n) := by
  unfold cost wave
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

lemma cost_nonneg (a : Coeff n) : 0 ≤ cost a :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)

lemma cost_origin : cost (0 : Coeff n) ≤ 1 := by
  unfold cost
  refine le_trans (b := ∫ _t in (0 : ℝ)..1, (1 : ℝ)) ?_ (by simp)
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  · exact continuous_const.intervalIntegrable _ _
  · intro t _
    simpa [wave] using abs_sin_le_one (2 * π * t)

lemma stage (j : ℕ) (hj : j ≤ n) :
    Continuous (penalty n j) ∧ (∀ x, 0 ≤ penalty n j x) ∧
    (∃ x ∈ box n, penalty n j x = 0) ∧
    ∀ x ∈ box n, penalty n j x = 0 →
      (∀ y ∈ box n, cost x ≤ cost y) ∧
      (∀ i : Fin n, i.val < j → x i = coefficients n i) := by
  induction j with
  | zero =>
    have ho : (0 : Coeff n) ∈ box n := inside.mpr (by simp)
    obtain ⟨a, ha, hm⟩ := (isCompact_closedBall (0 : Coeff n) 2).exists_isMinOn
      ⟨0, ho⟩ cost_cont.continuousOn
    have hv := level_value cost_cont ha (fun _ hy => hm hy) (cost_nonneg a)
    rw [min_eq_left ((show cost a ≤ cost 0 from hm ho).trans cost_origin)] at hv
    simp only [penalty, hv]
    refine ⟨(cost_cont.sub continuous_const).abs, fun _ => abs_nonneg _,
      ⟨a, ha, by simp⟩, ?_⟩
    intro x _ hx
    rw [abs_eq_zero, sub_eq_zero] at hx
    exact ⟨fun y hy => hx.le.trans (hm hy), fun i hi => by omega⟩
  | succ j ih =>
    have h : j < n := hj
    obtain ⟨hc, hn, he, hs⟩ := ih h.le
    obtain ⟨a, ha, hz, heq⟩ := select_coord hc hn he ⟨j, h⟩
    simp only [penalty, dif_pos h]
    refine ⟨hc.add (((continuous_apply _).sub continuous_const).abs),
      fun x => add_nonneg (hn x) (abs_nonneg _), ⟨a, ha, by rw [hz, heq]; simp⟩, ?_⟩
    intro x hx hx0
    have hp : penalty n j x = 0 := by
      linarith [hn x, abs_nonneg (x ⟨j, h⟩ - extract (penalty n j) ⟨j, h⟩)]
    rw [hp, zero_add, abs_eq_zero, sub_eq_zero] at hx0
    obtain ⟨hm, hi⟩ := hs x hx hp
    refine ⟨hm, fun i hij => ?_⟩
    by_cases hlt : i.val < j
    · exact hi i hlt
    · have hi' : i = ⟨j, h⟩ := Fin.ext (by simp; omega)
      subst i
      exact hx0

lemma cos_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..1, cos (2 * π * k * t)) = 0 := by
  have h : 2 * π * (k : ℝ) ≠ 0 := by exact mul_ne_zero (by positivity) (by exact_mod_cast hk)
  rw [intervalIntegral.integral_comp_mul_left cos h, integral_cos, mul_one, mul_zero,
    sin_zero, sub_zero, show 2 * π * (k : ℝ) = (↑(2*k : ℤ) : ℝ) * π by push_cast; ring,
    sin_int_mul_pi, smul_zero]

lemma orth (m k : ℕ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..1, wave m t * wave k t) = if m = k then 1/2 else 0 := by
  let c := fun (z : ℤ) (t : ℝ) => cos (2 * π * z * t)
  have h (t : ℝ) : wave m t * wave k t =
      (c (↑m - ↑k) t - c (↑m + ↑k) t) / 2 := by
    unfold wave c
    push_cast
    rw [mul_sub, sub_mul, mul_add, add_mul, cos_sub, cos_add]
    ring
  have hc (z : ℤ) : IntervalIntegrable (c z) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold c
    fun_prop
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc _) (hc _)]
  have hz (z : ℤ) (hne : z ≠ 0) : (∫ t in (0 : ℝ)..1, c z t) = 0 := cos_zero z hne
  rw [hz (↑m + ↑k) (by omega)]
  by_cases he : m = k
  · subst m
    simp [c]
  · rw [hz (↑m - ↑k) (by omega), if_neg he]
    norm_num

lemma project (a : Coeff n) (i : Fin n) :
    (∫ t in (0 : ℝ)..1, (wave 1 t + ∑ j, a j * wave (2*j.val+3) t) *
      wave (2*i.val+3) t) = a i * (1/2) := by
  let k := 2*i.val+3
  have hk : 0 < k := by unfold k; omega
  have hf (j : Fin n) : IntervalIntegrable
      (fun t => a j * (wave (2*j.val+3) t * wave k t)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  have hg : IntervalIntegrable (fun t => wave 1 t * wave k t) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  simp_rw [add_mul, Finset.sum_mul, mul_assoc (a _) _ _]
  have hs : IntervalIntegrable (fun t => ∑ j, a j * (wave (2*j.val+3) t * wave k t)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  rw [intervalIntegral.integral_add hg hs,
    intervalIntegral.integral_finsetSum (fun j _ => hf j), orth 1 k hk,
    if_neg (show 1 ≠ k by unfold k; omega), zero_add]
  rw [Finset.sum_eq_single i]
  · rw [intervalIntegral.integral_const_mul, orth _ k hk, if_pos rfl]
  · intro j _ hji
    rw [intervalIntegral.integral_const_mul, orth _ k hk,
      if_neg (show 2 * j.val + 3 ≠ k by unfold k; omega), mul_zero]
  · simp

lemma bounded (a : Coeff n) (ha : cost a ≤ 1) : a ∈ box n := by
  rw [inside, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  let f := fun t => wave 1 t + ∑ j, a j * wave (2*j.val+3) t
  let g := wave (2*i.val+3)
  have hf : Continuous f := by unfold f wave; fun_prop
  have hg : Continuous g := by unfold g wave; fun_prop
  have h : ‖a i * (1/2)‖ ≤ 1 := calc
    _ = ‖∫ t in (0 : ℝ)..1, f t * g t‖ := congrArg norm (project a i).symm
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ cost a := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hf.mul hg).norm.intervalIntegrable _ _) (hf.abs.intervalIntegrable _ _)
      intro t _
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    _ ≤ 1 := ha
  rw [norm_mul, Real.norm_eq_abs (1/2), abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  linarith

end Quadrature
open Quadrature

theorem OMA.solution : type_of% @OMA.S_mo_260077_c2.main := by
  intro n a
  obtain ⟨_, _, ⟨x, hx, hz⟩, hs⟩ := stage n (le_refl n)
  obtain ⟨hm, hi⟩ := hs x hx hz
  rw [← show x = coefficients n from funext (fun i => hi i i.isLt)]
  by_cases h : cost a ≤ 1
  · exact hm a (bounded a h)
  · exact (hm 0 (inside.mpr (by simp))).trans (cost_origin.trans (le_of_not_ge h))

end
