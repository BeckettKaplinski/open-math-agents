import OMAStatements.S_oeis_a322008
import Mathlib

/-!
# A proof of Barker's two conjectures for OEIS A322008

Source: https://oeis.org/A322008
Credit: @nskath, assisted by OpenAI Codex (gpt-6), 2026-11-28.
Sequence: M. F. Hasler (2019). Conjectures: Colin Barker (2019).

Taylor bounds and logarithmic moments bound the reciprocal integral deficit.
These prove a(n) = (n+1)^2 + floor((n+6)/8) for n >= 2, with a(0)=2 and
 a(1)=5. Both conjectures then follow by exact algebra.
-/

open Real Set MeasureTheory

namespace A322008Proof

lemma exp_neg_quadratic (z : ℝ) (hz : 0 ≤ z) :
    z - z ^ 2 / 2 ≤ 1 - exp (-z) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t + t^2/2 - exp (-t))
      (-1 + x + exp (-x)) x := by
    convert (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((hasDerivAt_id x).neg.exp) using 1 <;> (first | rfl | (simp only [id_eq, Pi.neg_apply]; ring))
  have hm : MonotoneOn (fun t : ℝ => 1 - t + t^2/2 - exp (-t)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => by linarith [one_sub_le_exp_neg x])
  have hh := hm (show (0 : ℝ) ∈ Ici 0 by simp) hz hz
  simp only [neg_zero, exp_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hh
  linarith

lemma exp_neg_cubic (z : ℝ) (hz : 0 ≤ z) :
    1 - exp (-z) ≤ z - z ^ 2 / 2 + z ^ 3 / 6 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => exp (-t) - 1 + t - t^2/2 + t^3/6)
      (-exp (-x) + 1 - x + x^2/2) x := by
    convert (((((hasDerivAt_id x).neg.exp).sub (hasDerivAt_const x 1)).add
      (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add
      (((hasDerivAt_id x).pow 3).div_const 6) using 1 <;> (first | rfl | (simp only [id_eq, Pi.neg_apply]; ring))
  have hm : MonotoneOn (fun t : ℝ => exp (-t) - 1 + t - t^2/2 + t^3/6)
      (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        linarith [exp_neg_quadratic x hx0])
  have hh := hm (show (0 : ℝ) ∈ Ici 0 by simp) hz hz
  norm_num at hh
  linarith

lemma exp_neg_image : (fun t : ℝ => exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨exp_pos _, by simpa using exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  · intro hx
    refine ⟨-log x, neg_pos.mpr (log_neg hx.1 hx.2), ?_⟩
    simpa using exp_log hx.1

lemma integral_exp_neg_substitution (g : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, g x = ∫ t in Ioi (0 : ℝ), exp (-t) * g (exp (-t)) := by
  rw [← exp_neg_image]
  simpa only [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (by
        convert ((hasDerivAt_id t).neg.exp).hasDerivWithinAt using 1 <;> (first | rfl | simp) :
        HasDerivWithinAt (fun t : ℝ => exp (-t)) (-exp (-t)) (Ioi 0) t))
      (fun x _ y _ h => neg_injective (exp_injective h)) g

lemma integrable_exp_neg_substitution (g : ℝ → ℝ) :
    IntegrableOn g (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun t : ℝ => exp (-t) * g (exp (-t))) (Ioi 0) := by
  rw [← exp_neg_image]
  simpa only [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (by
        convert ((hasDerivAt_id t).neg.exp).hasDerivWithinAt using 1 <;> (first | rfl | simp) :
        HasDerivWithinAt (fun t : ℝ => exp (-t)) (-exp (-t)) (Ioi 0) t))
      (fun x _ y _ h => neg_injective (exp_injective h)) g

lemma moment_transform (m k : ℕ) (t : ℝ) :
    exp (-t) * ((exp (-t)) ^ m * (-log (exp (-t))) ^ k) =
      t ^ k * exp (-(((m : ℝ) + 1) * t)) := by
  rw [log_exp, neg_neg, ← exp_nat_mul, mul_left_comm, ← mul_assoc, ← exp_add]
  rw [mul_comm]
  congr 2
  ring

lemma integral_log_moment (m k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ m * (-log x) ^ k =
      (k.factorial : ℝ) / ((m : ℝ) + 1) ^ (k + 1) := by
  rw [integral_exp_neg_substitution]
  simp_rw [moment_transform]
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := (m : ℝ) + 1) (by positivity) (by positivity)
  simp only [add_sub_cancel_right, rpow_natCast] at h
  rw [h, Gamma_nat_eq_factorial, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp, rpow_natCast]
  simp [div_eq_mul_inv, mul_comm]

lemma integrable_log_moment (m k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m * (-log x) ^ k) (Ioo 0 1) := by
  rw [integrable_exp_neg_substitution]
  simp_rw [moment_transform]
  simpa only [rpow_natCast, rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k : ℝ)) (p := 1) (b := (m : ℝ) + 1)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (by norm_num) (by positivity)

noncomputable def z (n : ℕ) (x : ℝ) : ℝ := x ^ n * (-log x)

lemma z_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 ≤ z n x :=
  mul_nonneg (pow_nonneg hx.1.le n) (neg_nonneg.mpr (log_nonpos hx.1.le hx.2.le))

lemma powerTower_eq_exp (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.rpow x (x ^ n) = exp (-z n x) := by
  change x ^ (x ^ n) = _
  rw [rpow_def_of_pos hx]
  congr 1
  dsimp [z]
  ring

lemma integrable_z_pow (n k : ℕ) :
    IntegrableOn (fun x : ℝ => z n x ^ k) (Ioo 0 1) := by
  simpa only [z, mul_pow, ← pow_mul] using integrable_log_moment (n * k) k

lemma integral_z_pow (n k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, z n x ^ k =
      (k.factorial : ℝ) / ((n : ℝ) * k + 1) ^ (k + 1) := by
  simpa only [z, mul_pow, ← pow_mul, Nat.cast_mul] using integral_log_moment (n * k) k

lemma integrable_powerTower (n : ℕ) :
    IntegrableOn (fun x : ℝ => Real.rpow x (x ^ n)) (Ioo 0 1) := by
  have hc : ContinuousOn (fun x : ℝ => Real.rpow x (x ^ n)) (Ioo 0 1) :=
    continuousOn_id.rpow (continuousOn_id.pow n) (fun x hx => Or.inl (ne_of_gt hx.1))
  refine (integrableOn_const (s := Ioo (0 : ℝ) 1) (C := (1 : ℝ)) (by simp)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  change ‖x ^ (x ^ n)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx.1.le _)]
  exact rpow_le_one hx.1.le hx.2.le (pow_nonneg hx.1.le _)

noncomputable def deficit (n : ℕ) : ℝ :=
  1 - ∫ x : ℝ in (0 : ℝ)..1, Real.rpow x (x ^ n)

lemma integral_deficit (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, 1 - Real.rpow x (x ^ n)) = deficit n := by
  rw [integral_sub (integrableOn_const (C := (1 : ℝ)) (by simp)) (integrable_powerTower n)]
  simp [deficit, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma deficit_bounds (n : ℕ) :
    1 / ((n : ℝ) + 1)^2 - 1 / (2 * n + 1)^3 ≤ deficit n ∧
    deficit n ≤ 1 / ((n : ℝ) + 1)^2 - 1 / (2 * n + 1)^3 +
      1 / (3 * n + 1)^4 := by
  have h1 : IntegrableOn (z n) (Ioo 0 1) := by
    simpa using integrable_z_pow n 1
  have h2 := (integrable_z_pow n 2).div_const 2
  have h3 := (integrable_z_pow n 3).div_const 6
  have h12 : IntegrableOn (fun x => z n x - z n x ^ 2 / 2) (Ioo (0 : ℝ) 1) := h1.sub h2
  have hd := (integrableOn_const (s := Ioo (0 : ℝ) 1) (C := (1 : ℝ)) (by simp)).sub
    (integrable_powerTower n)
  have ilo : (∫ x in Ioo (0 : ℝ) 1, z n x - z n x ^ 2 / 2) =
      1 / ((n : ℝ) + 1)^2 - 1 / (2 * n + 1)^3 := by
    rw [integral_sub h1 h2, integral_div]
    have hi := integral_z_pow n 1
    simp only [pow_one] at hi
    rw [hi, integral_z_pow]
    norm_num
    ring
  have ihi : (∫ x in Ioo (0 : ℝ) 1, z n x - z n x ^ 2 / 2 + z n x ^ 3 / 6) =
      1 / ((n : ℝ) + 1)^2 - 1 / (2 * n + 1)^3 + 1 / (3 * n + 1)^4 := by
    rw [integral_add h12 h3, ilo, integral_div, integral_z_pow]
    norm_num
    ring
  constructor
  · rw [← ilo, ← integral_deficit]
    apply setIntegral_mono_on (h1.sub h2) hd measurableSet_Ioo
    intro x hx
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [powerTower_eq_exp n hx.1]
    exact exp_neg_quadratic _ (z_nonneg n hx)
  · rw [← ihi, ← integral_deficit]
    apply setIntegral_mono_on hd ((h1.sub h2).add h3) measurableSet_Ioo
    intro x hx
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [powerTower_eq_exp n hx.1]
    exact exp_neg_cubic _ (z_nonneg n hx)

noncomputable def lower (n : ℝ) : ℝ := 1 / (n+1)^2 - 1 / (2*n+1)^3
noncomputable def upper (n : ℝ) : ℝ := lower n + 1 / (3*n+1)^4
noncomputable def base (n : ℝ) : ℝ := (n+1)^2 + n/8

lemma lower_pos {n : ℝ} (hn : 1 ≤ n) : 0 < lower n := by
  have : 0 < n := by linarith
  unfold lower
  field_simp
  linarith [sq_nonneg n, show 0 < n^3 by positivity]

lemma upper_pos {n : ℝ} (hn : 1 ≤ n) : 0 < upper n :=
  lt_of_lt_of_le (lower_pos hn) (by dsimp [upper]; exact le_add_of_nonneg_right (by positivity))

lemma reciprocal_lower_bound {n : ℝ} (hn : 1 ≤ n) :
    base n + 1/4 < 1 / upper n := by
  rw [lt_div_iff₀ (upper_pos hn)]
  have : 0 < n := by linarith
  unfold base upper lower
  field_simp
  linarith [sq_nonneg n, show 0 < n^3 by positivity, sq_nonneg (n^2),
    show 0 < n^5 by positivity, sq_nonneg (n^3), show 0 < n^7 by positivity]

lemma reciprocal_upper_bound {n : ℝ} (hn : 6 ≤ n) :
    1 / lower n < base n + 3/8 := by
  rw [div_lt_iff₀ (lower_pos (by linarith : 1 ≤ n))]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ n = t + 6 := ⟨n-6, by linarith, by ring⟩
  unfold base lower
  field_simp
  linarith [sq_nonneg t, show 0 ≤ t^3 by positivity]

lemma reciprocal_bounds {n D : ℝ} (hn : 6 ≤ n)
    (hlo : lower n ≤ D) (hhi : D ≤ upper n) :
    base n + 1/4 < 1/D ∧ 1/D < base n + 3/8 := by
  have hn1 : 1 ≤ n := by linarith
  have hD : 0 < D := lt_of_lt_of_le (lower_pos hn1) hlo
  exact ⟨lt_of_lt_of_le (reciprocal_lower_bound hn1)
      (one_div_le_one_div_of_le hD hhi),
    lt_of_le_of_lt (one_div_le_one_div_of_le (lower_pos hn1) hlo)
      (reciprocal_upper_bound hn)⟩

lemma round_from_uniform_bounds (n : ℕ) (R : ℝ)
    (hlo : base n + 1/4 < R) (hhi : R < base n + 3/8) :
    round R = ((n+1 : ℤ)^2 + ((n+6)/8 : ℕ)) := by
  have hqlo : 8 * ((n+6)/8) ≤ n+6 := Nat.mul_div_le _ _
  have hqhi : n ≤ 8 * ((n+6)/8) + 1 := by omega
  have hlo' : 8 * (((n+6)/8 : ℕ) : ℝ) ≤ (n : ℝ)+6 := by exact_mod_cast hqlo
  have hhi' : (n : ℝ) ≤ 8 * (((n+6)/8 : ℕ) : ℝ) + 1 := by exact_mod_cast hqhi
  rw [round_eq_iff]
  constructor <;> simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one] <;>
    dsimp [base] at * <;> linarith

def value (n : ℕ) : ℤ :=
  (n+1 : ℤ)^2 + ((n+6)/8 : ℕ) + (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0)

lemma round_deficit (n : ℕ) : round (1 / deficit n) = value n := by
  by_cases hn : 6 ≤ n
  · have hb := deficit_bounds n
    have hr := reciprocal_bounds (n := (n : ℝ)) (D := deficit n)
      (by exact_mod_cast hn) hb.1 hb.2
    simpa [value, show n ≠ 0 by omega, show n ≠ 1 by omega] using
      round_from_uniform_bounds n (1 / deficit n) hr.1 hr.2
  · by_cases hn0 : n = 0
    · subst n
      norm_num [deficit, Real.rpow_eq_pow, integral_id, value]
    · have hn1 : 1 ≤ n := by omega
      have hb := deficit_bounds n
      have hl : 0 < lower (n : ℝ) := lower_pos (by exact_mod_cast hn1)
      have hD : 0 < deficit n := lt_of_lt_of_le hl hb.1
      have hlo := one_div_le_one_div_of_le hD hb.2
      have hhi := one_div_le_one_div_of_le hl hb.1
      rw [round_eq_iff]
      interval_cases n <;> norm_num [lower, upper, value] at * <;>
        constructor <;> linarith

lemma value_recurrence (n : ℕ) (hn : 11 < n) :
    value n = 2 * value (n-1) - value (n-2) + value (n-8) -
      2 * value (n-9) + value (n-10) := by
  have hd0 : ((n+6)/8 : ℕ) = (n-8+6)/8+1 := by omega
  have hd1 : ((n-1+6)/8 : ℕ) = (n-9+6)/8+1 := by omega
  have hd2 : ((n-2+6)/8 : ℕ) = (n-10+6)/8+1 := by omega
  simp (disch := omega) only [value, if_neg, add_zero, hd0, hd1, hd2, Nat.cast_add, Nat.cast_one, Nat.cast_sub, Nat.cast_ofNat]
  ring

lemma sequence_formula (n : ℕ) : OMA.S_oeis_a322008.a n = value n :=
  round_deficit n

open PowerSeries OMA.S_oeis_a322008

lemma generating_function : denominator * generatingSeries = numerator := by
  have heq : denominator * generatingSeries =
      generatingSeries - C 2 * (X ^ 1 * generatingSeries) + X ^ 2 * generatingSeries -
        X ^ 8 * generatingSeries + C 2 * (X ^ 9 * generatingSeries) -
        X ^ 10 * generatingSeries := by
    rw [map_ofNat]
    dsimp [denominator]
    ring
  have hnum : numerator =
      (1+1) + X ^ 1 + (X ^ 2 + X ^ 2) + (X ^ 3 + X ^ 3) +
        (X ^ 4 + X ^ 4) + (X ^ 5 + X ^ 5) + (X ^ 6 + X ^ 6) +
        (X ^ 7 + X ^ 7) + X ^ 9 + X ^ 10 - X ^ 11 := by
    dsimp [numerator]
    ring
  rw [heq, hnum]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
    generatingSeries, coeff_mk, coeff_X_pow, coeff_one, sequence_formula]
  by_cases hn : 11 < n
  · simp (disch := omega) only [if_pos, if_neg]
    have hrec := congrArg (Int.cast (R := ℚ)) (value_recurrence n hn)
    push_cast at hrec
    linarith
  · interval_cases n <;> norm_num [value]

end A322008Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a322008.main := by
  refine ⟨A322008Proof.generating_function, ?_⟩
  intro n hn
  simp only [A322008Proof.sequence_formula]
  exact A322008Proof.value_recurrence n hn

