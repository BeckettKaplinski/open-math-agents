import OMAStatements.S_mo_292095_c2

open OMA.S_mo_292095_c2 MeasureTheory Filter Real
open scoped Topology

namespace OMA.P_mo_292095_c2

/-! ### Part 1: Parent telescoping identities -/

lemma term_eq_sub {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
      (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) - 1)) -
        (1 / (2 : ℝ) ^ k) * (1 / (Real.exp (t / 2 ^ k) - 1)) := by
  have hx : Real.exp (t / 2 ^ (k + 1)) ≠ 0 := (Real.exp_pos _).ne'
  have heq : Real.exp (t / 2 ^ k) = (Real.exp (t / 2 ^ (k + 1))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hne1 : Real.exp (t / 2 ^ (k + 1)) - 1 ≠ 0 := by
    intro h
    have he1 : Real.exp (t / 2 ^ (k + 1)) = Real.exp 0 := by
      rw [Real.exp_zero]; exact sub_eq_zero.mp h
    have := Real.exp_injective he1
    exact ht (by
      have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp this).resolve_right h2)
  have hne2 : Real.exp (t / 2 ^ (k + 1)) + 1 ≠ 0 := by positivity
  have hne3 : Real.exp (t / 2 ^ k) - 1 ≠ 0 := by
    rw [heq]
    have : (Real.exp (t / 2 ^ (k + 1))) ^ 2 - 1 =
        (Real.exp (t / 2 ^ (k + 1)) - 1) * (Real.exp (t / 2 ^ (k + 1)) + 1) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  rw [heq] at hne3 ⊢
  rw [pow_succ]
  rw [show t / (2 ^ k * 2) = t / 2 ^ (k + 1) by rw [pow_succ]]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp
  ring

lemma part1_fin (t : ℝ) (ht : t ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
      (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, term_eq_sub ht n]
    ring

lemma tendsto_dyadic_inv_expm1 {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)))
      atTop (nhds (1 / t)) := by
  have ht2 : Tendsto (fun n : ℕ => t / (2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t |>.congr fun n => by
          rw [one_div, inv_pow]
  have hslope : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have h0 := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [Real.exp_zero, smul_eq_mul] at h0
    exact h0.congr fun x => by ring
  have hmem : ∀ n : ℕ, t / (2 : ℝ) ^ n ∈ ({0}ᶜ : Set ℝ) := by
    intro n; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hcomp : Tendsto (fun n : ℕ => (Real.exp (t / 2 ^ n) - 1) / (t / 2 ^ n)) atTop (nhds 1) :=
    hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht2
      (Eventually.of_forall hmem))
  have hinv := (hcomp.inv₀ one_ne_zero).div_const t
  simp only [inv_one] at hinv
  refine hinv.congr fun n => ?_
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have he : Real.exp (t / 2 ^ n) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
  field_simp

lemma part1_inf (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : ℕ => (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)))
      (1 / t - 1 / (Real.exp t - 1)) := by
  have hnn : ∀ k : ℕ, 0 ≤ (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) :=
    fun k => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have h := (tendsto_dyadic_inv_expm1 ht).sub_const (1 / (Real.exp t - 1))
  exact h.congr fun n => (part1_fin t ht.ne' n).symm

/-! ### Part 2: Exact dyadic sum identity & functional equation -/

lemma dyadic_term_tail {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun j : ℕ =>
      (1 / (2 : ℝ) ^ (m + j + 1)) * (1 / (Real.exp (t / 2 ^ (m + j + 1)) + 1)))
      ((1 / (2 : ℝ) ^ m) * (1 / (t / 2 ^ m) - 1 / (Real.exp (t / 2 ^ m) - 1))) := by
  have htm : 0 < t / (2 : ℝ) ^ m := by positivity
  have h := (part1_inf (t / (2 : ℝ) ^ m) htm).mul_left (1 / (2 : ℝ) ^ m)
  refine h.congr_fun fun j => ?_
  have hpow : (2 : ℝ) ^ (m + j + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (j + 1) := by
    rw [show m + j + 1 = m + (j + 1) by omega, pow_add]
  rw [hpow, show t / ((2 : ℝ) ^ m * (2 : ℝ) ^ (j + 1)) = t / 2 ^ m / 2 ^ (j + 1) by ring]
  ring

lemma dyadic_tail_simp {t : ℝ} (_ht : 0 < t) (m : ℕ) :
    (1 / (2 : ℝ) ^ m) * (1 / (t / 2 ^ m) - 1 / (Real.exp (t / 2 ^ m) - 1)) =
      1 / t - 1 / ((2 : ℝ) ^ m * (Real.exp (t / 2 ^ m) - 1)) := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have he : Real.exp (t / 2 ^ m) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
  field_simp

lemma summable_dyadicS_term {t : ℝ} (_ht : 0 < t) :
    Summable (fun k : ℕ =>
      (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1))) := by
  have hdom : Summable (fun k : ℕ => ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ (k + 1))) := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    have hs := h.comp_injective Nat.succ_injective
    exact hs.congr fun k => by simp [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  have hle : 1 / (Real.exp (t / 2 ^ (k + 1)) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.exp_pos (t / 2 ^ (k + 1))]
  calc (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1))
      ≤ (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) * 1 := by gcongr
    _ = ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ (k + 1)) := by rw [one_div, inv_pow]; ring

lemma upper_tri_hasSum {a tail : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * a k))
    (htail : ∀ j : ℕ, HasSum (fun k : ℕ => a (j + k)) (tail j)) :
    HasSum tail (∑' k : ℕ, ((k : ℝ) + 1) * a k) := by
  have htail_nn : ∀ j, 0 ≤ tail j := fun j =>
    (htail j).nonneg fun k => ha (j + k)
  have hstep : ∀ N : ℕ, tail N = a N + tail (N + 1) := by
    intro N
    have hsplit := (htail N).summable.tsum_eq_zero_add
    rw [(htail N).tsum_eq, add_zero] at hsplit
    rw [hsplit]; congr 1
    rw [← (htail (N + 1)).tsum_eq]
    congr 1; funext k; congr 1; omega
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, tail j =
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * a k) + (N : ℝ) * tail N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hstep N]
      push_cast; ring
  have hrem_tend : Tendsto (fun N : ℕ => (N : ℝ) * tail N) atTop (nhds 0) := by
    have htot_lim : Tendsto (fun N : ℕ =>
        (∑' k : ℕ, ((k : ℝ) + 1) * a k) - ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * a k)
        atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, ((k : ℝ) + 1) * a k)).sub
        hsum.hasSum.tendsto_sum_nat
    refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg N) (htail_nn N)) (fun N => ?_) htot_lim
    have hle_sum : (N : ℝ) * tail N ≤ ∑' k : ℕ, (((N + k : ℕ) : ℝ) + 1) * a (N + k) := by
      have h1 : HasSum (fun k : ℕ => (N : ℝ) * a (N + k)) ((N : ℝ) * tail N) :=
        (htail N).mul_left (N : ℝ)
      have h2 : Summable (fun k : ℕ => (((N + k : ℕ) : ℝ) + 1) * a (N + k)) :=
        (summable_nat_add_iff N).mpr hsum |>.congr fun k => by rw [add_comm k N]
      rw [← h1.tsum_eq]
      exact h1.summable.tsum_le_tsum (fun k => by
        have hNk : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ N + k + 1)
        exact mul_le_mul_of_nonneg_right hNk (ha (N + k))) h2
    have htail_eq : (∑' k : ℕ, (((N + k : ℕ) : ℝ) + 1) * a (N + k)) =
        (∑' k : ℕ, ((k : ℝ) + 1) * a k) - ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * a k := by
      have hsp := hsum.sum_add_tsum_nat_add N
      have hcon : (∑' k : ℕ, (((N + k : ℕ) : ℝ) + 1) * a (N + k)) =
          ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * a (k + N) :=
        tsum_congr fun k => by rw [add_comm N k]
      linarith
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg htail_nn]
  have hlim := hsum.hasSum.tendsto_sum_nat.add hrem_tend
  rw [add_zero] at hlim
  exact hlim.congr fun N => (hpart N).symm

lemma part2_clean {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => 1 / t - 1 / ((2 : ℝ) ^ j * (Real.exp (t / 2 ^ j) - 1)))
      (dyadicS t) := by
  let a : ℕ → ℝ := fun k => (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1))
  have ha : ∀ k, 0 ≤ a k := fun k => by positivity
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * a k) :=
    (summable_dyadicS_term ht).congr fun k => by dsimp only [a]; ring
  have htail : ∀ j : ℕ, HasSum (fun k : ℕ => a (j + k))
      (1 / t - 1 / ((2 : ℝ) ^ j * (Real.exp (t / 2 ^ j) - 1))) := by
    intro j
    rw [← dyadic_tail_simp ht j]
    exact (dyadic_term_tail ht j).congr_fun fun k => by dsimp only [a]
  have h := upper_tri_hasSum ha hsum htail
  have hval : (∑' k : ℕ, ((k : ℝ) + 1) * a k) = dyadicS t := by
    unfold dyadicS; congr 1; funext k; dsimp only [a]; ring
  rwa [hval] at h

lemma part3 {t : ℝ} (ht : 0 < t) :
    2 * dyadicS (2 * t) - dyadicS t = 1 / t - 2 / (Real.exp (2 * t) - 1) ∧
    ∀ n : ℕ,
      (2 : ℝ) ^ n * dyadicS ((2 : ℝ) ^ n * t) - dyadicS t =
        (n : ℝ) / t - ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1) / (Real.exp ((2 : ℝ) ^ (j + 1) * t) - 1) := by
  have hstep : ∀ u : ℝ, 0 < u →
      2 * dyadicS (2 * u) - dyadicS u = 1 / u - 2 / (Real.exp (2 * u) - 1) := by
    intro u hu
    have h2u := part2_clean (by linarith : 0 < 2 * u)
    have hu' := part2_clean hu
    have hshift := h2u.mul_left (2 : ℝ)
    have hsplit : (∑' j : ℕ, 2 * (1 / (2 * u) - 1 / ((2 : ℝ) ^ j * (Real.exp (2 * u / 2 ^ j) - 1)))) =
        2 * (1 / (2 * u) - 1 / (Real.exp (2 * u) - 1)) +
        ∑' j : ℕ, 2 * (1 / (2 * u) - 1 / ((2 : ℝ) ^ (j + 1) * (Real.exp (2 * u / 2 ^ (j + 1)) - 1))) := by
      simpa using hshift.summable.tsum_eq_zero_add
    have htail : (∑' j : ℕ, 2 * (1 / (2 * u) - 1 / ((2 : ℝ) ^ (j + 1) * (Real.exp (2 * u / 2 ^ (j + 1)) - 1)))) =
        dyadicS u := by
      rw [← hu'.tsum_eq]
      congr 1; funext j
      rw [pow_succ']
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have he : Real.exp (u / 2 ^ j) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
      rw [show 2 * u / (2 * (2 : ℝ) ^ j) = u / 2 ^ j by field_simp]
      field_simp
    have hL : 2 * dyadicS (2 * u) =
        2 * (1 / (2 * u) - 1 / (Real.exp (2 * u) - 1)) + dyadicS u := by
      rw [← hshift.tsum_eq, hsplit, htail]
    linarith [hL, show 2 * (1 / (2 * u) - 1 / (Real.exp (2 * u) - 1)) =
      1 / u - 2 / (Real.exp (2 * u) - 1) by field_simp]
  refine ⟨hstep t ht, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 0 < (2 : ℝ) ^ n * t := by positivity
    have hs := hstep ((2 : ℝ) ^ n * t) hpow
    have hmul : (2 : ℝ) ^ n * (2 * dyadicS (2 * ((2 : ℝ) ^ n * t)) - dyadicS ((2 : ℝ) ^ n * t)) =
        (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n * t) - 2 / (Real.exp (2 * ((2 : ℝ) ^ n * t)) - 1)) := by
      rw [hs]
    rw [Finset.sum_range_succ]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h1 : (2 : ℝ) ^ (n + 1) * dyadicS ((2 : ℝ) ^ (n + 1) * t) =
        (2 : ℝ) ^ n * (2 * dyadicS (2 * ((2 : ℝ) ^ n * t))) := by
      rw [pow_succ']; ring_nf
    have h2 : (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n * t) - 2 / (Real.exp (2 * ((2 : ℝ) ^ n * t)) - 1)) =
        1 / t - (2 : ℝ) ^ (n + 1) / (Real.exp ((2 : ℝ) ^ (n + 1) * t) - 1) := by
      rw [pow_succ']; field_simp
    rw [h1]
    push_cast
    rw [add_div]
    linarith [ih, hmul, h2]

/-! ### Part 3: 2-adic partial-fraction series & `t → 0+` limit/slope -/

lemma cot_coth_pf {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))
      (1 / 2 - (1 / t - 1 / (Real.exp t - 1))) := by
  let x : ℂ := Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_mem : x ∈ Complex.integerComplement := by
    rintro ⟨n, h⟩
    have him := congrArg Complex.im h
    simp only [x, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_im, zero_mul, one_mul, zero_add] at him
    have : 0 < t / (2 * Real.pi) := by positivity
    linarith
  have hrep := cot_series_rep' (x := x) hx_mem
  have hterm : ∀ n : ℕ,
      1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1)) =
        -Complex.I * (((4 * Real.pi * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hden_r : 0 < t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    have hpos_im : 0 < t / (2 * Real.pi) := by positivity
    have hd1 : x - ((n : ℂ) + 1) ≠ 0 := by
      intro h; have him := congrArg Complex.im h
      simp only [x, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.natCast_im,
        Complex.one_im, zero_mul, one_mul, zero_add, add_zero, sub_zero, Complex.zero_im] at him
      linarith
    have hd2 : x + ((n : ℂ) + 1) ≠ 0 := by
      intro h; have him := congrArg Complex.im h
      simp only [x, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im,
        Complex.one_im, zero_mul, one_mul, zero_add, add_zero, Complex.zero_im] at him
      linarith
    have hsq : x ^ 2 - ((n : ℂ) + 1) ^ 2 =
        -(((t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      simp only [x]; push_cast
      rw [mul_pow, Complex.I_sq]; field_simp; ring
    have h1 : 1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1)) =
        2 * x / (x ^ 2 - ((n : ℂ) + 1) ^ 2) := by
      have hfac : x ^ 2 - ((n : ℂ) + 1) ^ 2 = (x - ((n : ℂ) + 1)) * (x + ((n : ℂ) + 1)) := by ring
      rw [hfac]; field_simp; ring
    rw [h1, hsq]
    simp only [x]; push_cast
    have hden_c : ((t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_r.ne'
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    field_simp
  have hLHS : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x =
      -Complex.I * ((2 * Real.pi * (1 / 2 - (1 / t - 1 / (Real.exp t - 1))) : ℝ) : ℂ) := by
    have hpx : (Real.pi : ℂ) * x = Complex.I * ((t / 2 : ℝ) : ℂ) := by
      simp only [x]; push_cast
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
      field_simp
    have hcot := Complex.cot_eq_exp_ratio ((Real.pi : ℂ) * x)
    have hexp2 : Complex.exp (2 * Complex.I * ((Real.pi : ℂ) * x)) = ((Real.exp (-t) : ℝ) : ℂ) := by
      rw [hpx, Complex.ofReal_exp]; congr 1; push_cast
      calc 2 * Complex.I * (Complex.I * ((t : ℂ) / 2))
          = (Complex.I * Complex.I) * (t : ℂ) := by ring
        _ = -(t : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hcot, hexp2, Real.exp_neg]
    have hden_r : Real.exp t - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr ht))
    have het_c : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    have hden_c : ((Real.exp t : ℂ) - 1) ≠ 0 := by exact_mod_cast hden_r
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [x]; push_cast
    rw [← Complex.ofReal_exp]
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  rw [hLHS] at hrep
  have htsum : (∑' n : ℕ, (1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1)))) =
      -Complex.I * (((∑' n : ℕ, (4 * Real.pi * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
    simp_rw [hterm]
    rw [tsum_mul_left, Complex.ofReal_tsum]
  rw [htsum] at hrep
  have heq_c : ((2 * Real.pi * (1 / 2 - (1 / t - 1 / (Real.exp t - 1))) : ℝ) : ℂ) =
      ((∑' n : ℕ, (4 * Real.pi * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) :=
    mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hrep
  have heq_r := Complex.ofReal_injective heq_c
  have hpull : (∑' n : ℕ, (4 * Real.pi * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) =
      2 * Real.pi * ∑' n : ℕ, (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    rw [← tsum_mul_left]; congr 1; funext n; ring
  rw [hpull] at heq_r
  have hval : (∑' n : ℕ, (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) =
      1 / 2 - (1 / t - 1 / (Real.exp t - 1)) := by
    have : 2 * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ this heq_r.symm
  have hs : Summable (fun n : ℕ => (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
    have hz : Summable (fun n : ℕ => (2 * t / (4 * Real.pi ^ 2)) * (1 / ((n : ℝ) + 1) ^ 2)) :=
      ((hasSum_zeta_two.summable.comp_injective Nat.succ_injective).mul_left (2 * t / (4 * Real.pi ^ 2))).congr
        fun n => by simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hz
    have hden : 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg t)
    calc (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)
        ≤ (2 * t) / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = (2 * t / (4 * Real.pi ^ 2)) * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  exact hs.hasSum_iff.mpr hval

lemma card_dyadic_fiber (r : ℕ) :
    (Finset.filter (fun j : ℕ => 2 ^ j ∣ r + 1) (Finset.range (padicValNat 2 (r + 1) + 1))).card =
      padicValNat 2 (r + 1) + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have hall : Finset.filter (fun j : ℕ => 2 ^ j ∣ r + 1) (Finset.range (padicValNat 2 (r + 1) + 1)) =
      Finset.range (padicValNat 2 (r + 1) + 1) := by
    rw [Finset.filter_eq_self]
    intro j hj
    rw [Finset.mem_range] at hj
    exact (padicValNat_dvd_iff_le hr).mpr (by omega)
  rw [hall, Finset.card_range]

lemma double_dyadic_pf_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun r : ℕ =>
      (2 * t * ((padicValNat 2 (r + 1) : ℝ) + 1)) /
        (t ^ 2 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2))
      (1 - dyadicS t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  let c : ℕ × ℕ → ℝ := fun p =>
    (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * (((2 : ℕ) ^ p.1 * (p.2 + 1) : ℕ) : ℝ) ^ 2)
  have hc_nn : ∀ p, 0 ≤ c p := fun p => by positivity
  have hrow : ∀ j : ℕ, HasSum (fun n : ℕ => c (j, n))
      (1 / (2 : ℝ) ^ (j + 1) - (1 / t - 1 / ((2 : ℝ) ^ j * (Real.exp (t / 2 ^ j) - 1)))) := by
    intro j
    have htj : 0 < t / (2 : ℝ) ^ j := by positivity
    have h := (cot_coth_pf htj).mul_left (1 / (2 : ℝ) ^ j)
    have hval : (1 / (2 : ℝ) ^ j) * (1 / 2 - (1 / (t / 2 ^ j) - 1 / (Real.exp (t / 2 ^ j) - 1))) =
        1 / (2 : ℝ) ^ (j + 1) - (1 / t - 1 / ((2 : ℝ) ^ j * (Real.exp (t / 2 ^ j) - 1))) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have he : Real.exp (t / 2 ^ j) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr htj))
      rw [pow_succ]; field_simp
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    simp only [c]; push_cast
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hhalf : HasSum (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (j + 1)) 1 := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h
    exact h.congr_fun fun j => by rw [pow_succ', one_div_pow]; field_simp
  have hrow_sum : HasSum (fun j : ℕ => ∑' n : ℕ, c (j, n)) (1 - dyadicS t) := by
    have h := hhalf.sub (part2_clean ht)
    exact h.congr_fun fun j => (hrow j).tsum_eq
  have hc_sum : Summable c :=
    (summable_prod_of_nonneg hc_nn).mpr ⟨fun j => (hrow j).summable, hrow_sum.summable⟩
  let g : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * (p.2 + 1) - 1
  have hfib : ∀ r : ℕ, (∑' p : {p : ℕ × ℕ // g p = r}, c p.1) =
      (2 * t * ((padicValNat 2 (r + 1) : ℝ) + 1)) /
        (t ^ 2 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2) := by
    intro r
    have hr : r + 1 ≠ 0 := Nat.succ_ne_zero r
    let S : Finset (ℕ × ℕ) := (Finset.range (padicValNat 2 (r + 1) + 1)).image
      (fun j => (j, (r + 1) / 2 ^ j - 1))
    have hmem : ∀ p : ℕ × ℕ, g p = r ↔ p ∈ S := by
      intro p
      constructor
      · intro hp
        have heq : 2 ^ p.1 * (p.2 + 1) = r + 1 := by
          have hp0 : 0 < 2 ^ p.1 * (p.2 + 1) := by positivity
          dsimp only [g] at hp
          omega
        have hdvd : 2 ^ p.1 ∣ r + 1 := ⟨p.2 + 1, heq.symm⟩
        have hle : p.1 ≤ padicValNat 2 (r + 1) := (padicValNat_dvd_iff_le hr).mp hdvd
        have hp2 : p.2 = (r + 1) / 2 ^ p.1 - 1 := by
          have hdiv := Nat.mul_div_cancel_left (p.2 + 1) (by positivity : 0 < 2 ^ p.1)
          rw [heq] at hdiv; omega
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext rfl hp2.symm
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hdvd : 2 ^ j ∣ r + 1 := (padicValNat_dvd_iff_le hr).mpr (by omega)
        have hpos : 0 < (r + 1) / 2 ^ j := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hdvd) (by positivity)
        show 2 ^ j * ((r + 1) / 2 ^ j - 1 + 1) - 1 = r
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdvd, Nat.add_sub_cancel]
    have hsub_fin : (∑' p : {p : ℕ × ℕ // g p = r}, c p.1) = ∑ p ∈ S, c p := by
      let e : {p : ℕ × ℕ // g p = r} ≃ {p : ℕ × ℕ // p ∈ S} :=
        Equiv.subtypeEquivRight hmem
      calc (∑' p : {p : ℕ × ℕ // g p = r}, c p.1)
          = ∑' q : {p : ℕ × ℕ // p ∈ S}, c q.1 := e.tsum_eq (fun q => c q.1)
        _ = ∑ q : {p : ℕ × ℕ // p ∈ S}, c q.1 := tsum_fintype _
        _ = ∑ p ∈ S, c p := Finset.sum_coe_sort S c
    rw [hsub_fin]
    have hconst : ∀ p ∈ S, c p = (2 * t) / (t ^ 2 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2) := by
      intro p hp
      have hgp : g p = r := (hmem p).mpr hp
      have heq : 2 ^ p.1 * (p.2 + 1) = r + 1 := by
        have hp0 : 0 < 2 ^ p.1 * (p.2 + 1) := by positivity
        dsimp only [g] at hgp
        omega
      simp only [c, heq, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = padicValNat 2 (r + 1) + 1 := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hcard]; push_cast; ring
  have hc_has : HasSum c (1 - dyadicS t) := by
    rw [← hrow_sum.tsum_eq, ← hc_sum.tsum_prod]
    exact hc_sum.hasSum
  have hfib_has : HasSum (fun r : ℕ => ∑' p : g ⁻¹' {r}, c p.1) (1 - dyadicS t) := by
    let e := Equiv.sigmaFiberEquiv g
    have hs : HasSum (fun x : (r : ℕ) × g ⁻¹' {r} => c (e x)) (1 - dyadicS t) :=
      e.hasSum_iff.mpr hc_has
    exact hs.sigma (fun r => (hc_sum.comp_injective Subtype.val_injective).hasSum)
  exact hfib_has.congr_fun fun r => (hfib r).symm

lemma sum_v2_div_sq :
    HasSum (fun r : ℕ =>
      (2 * ((padicValNat 2 (r + 1) : ℝ) + 1)) / (4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2))
      (1 / 9) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hzeta2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one] using h0
  let c : ℕ × ℕ → ℝ := fun p =>
    2 / (4 * Real.pi ^ 2 * (((2 : ℕ) ^ p.1 * (p.2 + 1) : ℕ) : ℝ) ^ 2)
  have hc_nn : ∀ p, 0 ≤ c p := fun p => by positivity
  have hrow : ∀ j : ℕ, HasSum (fun n : ℕ => c (j, n))
      ((1 / 12 : ℝ) * (1 / 4 : ℝ) ^ j) := by
    intro j
    have h := hzeta2.mul_left (2 / (4 * Real.pi ^ 2 * (4 : ℝ) ^ j))
    have hval : 2 / (4 * Real.pi ^ 2 * (4 : ℝ) ^ j) * (Real.pi ^ 2 / 6) =
        (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ j := by
      have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
      rw [one_div_pow]; field_simp; ring
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    simp only [c]; push_cast
    rw [mul_pow, show ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  have hrow_sum : HasSum (fun j : ℕ => ∑' n : ℕ, c (j, n)) (1 / 9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 12 : ℝ)
    rw [show (1 / 12 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 9 by norm_num] at h
    exact h.congr_fun fun j => (hrow j).tsum_eq
  have hc_sum : Summable c :=
    (summable_prod_of_nonneg hc_nn).mpr ⟨fun j => (hrow j).summable, hrow_sum.summable⟩
  let g : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * (p.2 + 1) - 1
  have hfib : ∀ r : ℕ, (∑' p : {p : ℕ × ℕ // g p = r}, c p.1) =
      (2 * ((padicValNat 2 (r + 1) : ℝ) + 1)) / (4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2) := by
    intro r
    have hr : r + 1 ≠ 0 := Nat.succ_ne_zero r
    let S : Finset (ℕ × ℕ) := (Finset.range (padicValNat 2 (r + 1) + 1)).image
      (fun j => (j, (r + 1) / 2 ^ j - 1))
    have hmem : ∀ p : ℕ × ℕ, g p = r ↔ p ∈ S := by
      intro p; constructor
      · intro hp
        have heq : 2 ^ p.1 * (p.2 + 1) = r + 1 := by
          have hp0 : 0 < 2 ^ p.1 * (p.2 + 1) := by positivity
          dsimp only [g] at hp
          omega
        have hdvd : 2 ^ p.1 ∣ r + 1 := ⟨p.2 + 1, heq.symm⟩
        have hle : p.1 ≤ padicValNat 2 (r + 1) := (padicValNat_dvd_iff_le hr).mp hdvd
        have hp2 : p.2 = (r + 1) / 2 ^ p.1 - 1 := by
          have hdiv := Nat.mul_div_cancel_left (p.2 + 1) (by positivity : 0 < 2 ^ p.1)
          rw [heq] at hdiv; omega
        exact Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl hp2.symm⟩
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hdvd : 2 ^ j ∣ r + 1 := (padicValNat_dvd_iff_le hr).mpr (by omega)
        have hpos : 0 < (r + 1) / 2 ^ j := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hdvd) (by positivity)
        show 2 ^ j * ((r + 1) / 2 ^ j - 1 + 1) - 1 = r
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdvd, Nat.add_sub_cancel]
    have hsub_fin : (∑' p : {p : ℕ × ℕ // g p = r}, c p.1) = ∑ p ∈ S, c p := by
      let e : {p : ℕ × ℕ // g p = r} ≃ {p : ℕ × ℕ // p ∈ S} := Equiv.subtypeEquivRight hmem
      calc (∑' p : {p : ℕ × ℕ // g p = r}, c p.1)
          = ∑' q : {p : ℕ × ℕ // p ∈ S}, c q.1 := e.tsum_eq (fun q => c q.1)
        _ = ∑ q : {p : ℕ × ℕ // p ∈ S}, c q.1 := tsum_fintype _
        _ = ∑ p ∈ S, c p := Finset.sum_coe_sort S c
    rw [hsub_fin]
    have hconst : ∀ p ∈ S, c p = 2 / (4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2) := by
      intro p hp
      have hgp : g p = r := (hmem p).mpr hp
      have heq : 2 ^ p.1 * (p.2 + 1) = r + 1 := by
        have hp0 : 0 < 2 ^ p.1 * (p.2 + 1) := by positivity
        dsimp only [g] at hgp
        omega
      simp only [c, heq, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = padicValNat 2 (r + 1) + 1 := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hcard]; push_cast; ring
  have hc_has : HasSum c (1 / 9) := by
    rw [← hrow_sum.tsum_eq, ← hc_sum.tsum_prod]
    exact hc_sum.hasSum
  have hfib_has : HasSum (fun r : ℕ => ∑' p : g ⁻¹' {r}, c p.1) (1 / 9) := by
    let e := Equiv.sigmaFiberEquiv g
    have hs : HasSum (fun x : (r : ℕ) × g ⁻¹' {r} => c (e x)) (1 / 9) :=
      e.hasSum_iff.mpr hc_has
    exact hs.sigma (fun r => (hc_sum.comp_injective Subtype.val_injective).hasSum)
  exact hfib_has.congr_fun fun r => (hfib r).symm

lemma part5 :
    Tendsto dyadicS (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto (fun t : ℝ => (dyadicS t - 1) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 9)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hslope : Tendsto (fun t : ℝ => (1 - dyadicS t) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 9)) := by
    let F : ℝ → ℕ → ℝ := fun t r =>
      (2 * ((padicValNat 2 (r + 1) : ℝ) + 1)) / (t ^ 2 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2)
    let bound : ℕ → ℝ := fun r =>
      (2 * ((padicValNat 2 (r + 1) : ℝ) + 1)) / (4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2)
    have htd : Tendsto (fun t : ℝ => ∑' r : ℕ, F t r) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑' r : ℕ, bound r)) := by
      refine tendsto_tsum_of_dominated_convergence sum_v2_div_sq.summable (fun r => ?_) ?_
      · have hcont : Continuous (fun t : ℝ => F t r) := by
          unfold F
          refine continuous_const.div (by fun_prop) fun t => by positivity
        simpa [F, bound] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t _ r
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [F, bound]; gcongr; linarith [sq_nonneg t]
    rw [sum_v2_div_sq.tsum_eq] at htd
    refine htd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    rw [← (double_dyadic_pf_sum htpos).tsum_eq, ← tsum_div_const]
    congr 1; funext r; unfold F; field_simp
  have hneg : Tendsto (fun t : ℝ => (dyadicS t - 1) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 9)) := by
    simpa [neg_div] using hslope.neg.congr fun t => by ring
  have hlim : Tendsto dyadicS (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h0 : Tendsto (fun t : ℝ => t * ((dyadicS t - 1) / t) + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (-1 / 9) + 1)) :=
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul hneg |>.add_const 1
    simp only [zero_mul, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htn : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    field_simp; ring
  exact ⟨hlim, hneg⟩

/-! ### Part 4: Mellin transform on `(0, 1)` & Dirichlet eta function -/

lemma integral_rpow_exp_neg_mul {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u ^ (s - 1) * Real.exp (-a * u)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-a * u)) = Real.Gamma s / a ^ s := by
  have hg := Real.Gamma_eq_integral hs
  have hint_g : IntegrableOn (fun v : ℝ => v ^ (s - 1) * Real.exp (-v)) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun v _ => mul_comm _ _) measurableSet_Ioi
  have hscale : ∀ u : ℝ,
      Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-v)) (a * u) =
        a ^ (s - 1) * Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-a * v)) u := by
    intro u
    simp only [Set.indicator_apply, Set.mem_Ioi, mul_pos_iff_of_pos_left ha]
    split_ifs with hu
    · rw [Real.mul_rpow ha.le hu.le]; ring_nf
    · ring
  have hsm := Measure.integral_comp_smul volume
    (Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-v))) a
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_of_pos ha] at hsm
  have hL : (∫ u : ℝ, Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-v)) (a * u)) =
      a ^ (s - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-a * u) := by
    simp_rw [hscale]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi]
  have hR : (∫ v : ℝ, Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-v)) v) =
      Real.Gamma s := by
    rw [integral_indicator measurableSet_Ioi]
    calc _ = ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (s - 1) :=
          setIntegral_congr_fun measurableSet_Ioi fun v _ => mul_comm _ _
      _ = Real.Gamma s := hg.symm
  have hval : (∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-a * u)) = Real.Gamma s / a ^ s := by
    rw [hL, hR] at hsm
    have has : a ^ (s - 1) * a = a ^ s := by
      rw [← Real.rpow_add_one ha.ne']; ring_nf
    have h1 : a ^ s * ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-a * u) = Real.Gamma s := by
      calc _ = a * (a ^ (s - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-a * u)) := by
            rw [← mul_assoc, mul_comm a, has]
        _ = a * (a⁻¹ * Real.Gamma s) := by rw [hsm]
        _ = Real.Gamma s := by field_simp
    have hpos : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
    exact eq_div_of_mul_eq hpos (by linarith)
  have hint_s : IntegrableOn (fun u : ℝ => u ^ (s - 1) * Real.exp (-a * u)) (Set.Ioi 0) := by
    have h1 : Integrable (Set.indicator (Set.Ioi 0) (fun v : ℝ => v ^ (s - 1) * Real.exp (-v))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_g
    have h2 := h1.comp_mul_left' ha.ne'
    have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun u : ℝ => u ^ (s - 1) * Real.exp (-a * u))) := by
      refine (h2.const_mul (a ^ (s - 1))⁻¹).congr (Eventually.of_forall fun u => ?_)
      simp_rw [hscale]
      have : a ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      field_simp
    exact (integrable_indicator_iff measurableSet_Ioi).mp h3
  exact ⟨hint_s, hval⟩

lemma fermi_geom_identity (u : ℝ) (N : ℕ) :
    1 / (Real.exp u + 1) =
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * u)) +
        (-1 : ℝ) ^ N * Real.exp (-(N : ℝ) * u) / (Real.exp u + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have he : Real.exp u + 1 ≠ 0 := by positivity
    have h1 : Real.exp (-((N : ℝ) + 1) * u) * Real.exp u = Real.exp (-(N : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    push_cast
    rw [pow_succ, ← h1]
    field_simp
    ring

lemma part6 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ => dyadicS t * t ^ (s - 1)) (Set.Ioi 0) ∧
    ∃ η : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s)
        atTop (nhds η) ∧
      (∫ t in Set.Ioi (0 : ℝ), dyadicS t * t ^ (s - 1)) =
        ((2 : ℝ) ^ (s - 1) / (1 - (2 : ℝ) ^ (s - 1)) ^ 2) * Real.Gamma s * η := by
  have hGpos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  -- Step 1: Fermi-Dirac integral I_s = ∫_0^∞ u^(s-1)/(e^u+1) du = Γ(s) * η
  let fermi : ℝ → ℝ := fun u => u ^ (s - 1) / (Real.exp u + 1)
  have hfermi_int : IntegrableOn fermi (Set.Ioi 0) := by
    have hdom := (integral_rpow_exp_neg_mul hs0 one_pos).1
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    have : Real.exp (-u) = 1 / Real.exp u := by rw [Real.exp_neg, one_div]
    simp only [fermi, neg_mul, one_mul, this]
    calc u ^ (s - 1) / (Real.exp u + 1)
        ≤ u ^ (s - 1) / Real.exp u := by gcongr; linarith
      _ = u ^ (s - 1) * (1 / Real.exp u) := by ring
  let I_s : ℝ := ∫ u in Set.Ioi (0 : ℝ), fermi u
  let η : ℝ := I_s / Real.Gamma s
  have hη : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s)
      atTop (nhds η) := by
    have hdiff : ∀ N : ℕ, 1 ≤ N →
        |I_s - Real.Gamma s * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s| ≤
          Real.Gamma s / (N : ℝ) ^ s := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hsplit : ∀ u : ℝ, fermi u =
          (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (u ^ (s - 1) * Real.exp (-((n : ℝ) + 1) * u))) +
          (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1) := by
        intro u
        have h1 : fermi u = u ^ (s - 1) * (1 / (Real.exp u + 1)) := by simp only [fermi]; ring
        rw [h1, fermi_geom_identity u N, mul_add, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun n _ => by ring
        · ring
      have hint_term : ∀ n ∈ Finset.range N,
          IntegrableOn (fun u : ℝ => (-1 : ℝ) ^ n * (u ^ (s - 1) * Real.exp (-((n : ℝ) + 1) * u)))
            (Set.Ioi 0) :=
        fun n _ => (integral_rpow_exp_neg_mul hs0 (by positivity)).1.const_mul _
      have hint_sum := integrable_finsetSum _ hint_term
      have hint_rem : IntegrableOn (fun u : ℝ =>
          (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1)) (Set.Ioi 0) := by
        have hmeas : AEStronglyMeasurable (fun u : ℝ =>
            (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1))
            (volume.restrict (Set.Ioi 0)) := by
          have hc : ContinuousOn (fun u : ℝ =>
              (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1)) (Set.Ioi 0) := by
            refine ContinuousOn.div ?_ (by fun_prop) (fun u _ => by positivity)
            refine continuousOn_const.mul (ContinuousOn.mul ?_ (by fun_prop))
            exact continuousOn_id.rpow_const fun u hu => Or.inl (Set.mem_Ioi.mp hu).ne'
          exact hc.aestronglyMeasurable measurableSet_Ioi
        refine (integral_rpow_exp_neg_mul hs0 hNpos).1.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [norm_div, norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact div_le_self (by positivity) (by linarith [Real.exp_pos u])
      have hIeq : I_s =
          Real.Gamma s * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) +
          ∫ u in Set.Ioi (0 : ℝ),
            (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1) := by
        show (∫ u in Set.Ioi (0 : ℝ), fermi u) = _
        simp_rw [hsplit]
        rw [integral_add hint_sum hint_rem, integral_finsetSum _ hint_term]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_const_mul, (integral_rpow_exp_neg_mul hs0 (by positivity)).2]; ring
      rw [show I_s - Real.Gamma s * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s =
          ∫ u in Set.Ioi (0 : ℝ),
            (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1) by linarith]
      calc |∫ u in Set.Ioi (0 : ℝ),
              (-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1)|
          ≤ ∫ u in Set.Ioi (0 : ℝ),
              |(-1 : ℝ) ^ N * (u ^ (s - 1) * Real.exp (-(N : ℝ) * u)) / (Real.exp u + 1)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-(N : ℝ) * u) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integral_rpow_exp_neg_mul hs0 hNpos).1 ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 < u := hu
            rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_pos (by positivity), abs_of_pos (by positivity)]
            exact div_le_self (by positivity) (by linarith [Real.exp_pos u])
        _ = Real.Gamma s / (N : ℝ) ^ s := (integral_rpow_exp_neg_mul hs0 hNpos).2
    have hlim0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [norm_norm, Real.norm_eq_abs]
    have h1 := hdiff N hN
    have hsub : |(∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) - η| =
        |I_s - Real.Gamma s * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s| / Real.Gamma s := by
      simp only [η]
      rw [show (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) - I_s / Real.Gamma s =
          -(I_s - Real.Gamma s * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) / Real.Gamma s by
            field_simp; ring, abs_div, abs_neg, abs_of_pos hGpos]
    rw [hsub]
    calc _ ≤ (Real.Gamma s / (N : ℝ) ^ s) / Real.Gamma s := by gcongr
      _ = 1 / (N : ℝ) ^ s := by field_simp
  -- Step 2: Tonelli swap for ∫_0^∞ dyadicS t * t^(s-1) dt
  let term : ℕ → ℝ → ℝ := fun k t =>
    (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) * (t ^ (s - 1) / (Real.exp (t / 2 ^ (k + 1)) + 1))
  have hterm_eq : ∀ t : ℝ, dyadicS t * t ^ (s - 1) = ∑' k : ℕ, term k t := by
    intro t; unfold dyadicS; rw [← tsum_mul_right]; congr 1; funext k; simp only [term]; ring
  have hterm_int : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), term k t) = ((k : ℝ) + 1) * ((2 : ℝ) ^ (s - 1)) ^ (k + 1) * I_s := by
    intro k
    let c : ℝ := (2 : ℝ) ^ (k + 1)
    have hc : 0 < c := by positivity
    have hscale : ∀ t : ℝ,
        Set.indicator (Set.Ioi 0) fermi (c⁻¹ * t) =
          c ^ (1 - s) * Set.indicator (Set.Ioi 0) (fun x : ℝ => x ^ (s - 1) / (Real.exp (x / c) + 1)) t := by
      intro t
      simp only [Set.indicator_apply, Set.mem_Ioi, mul_pos_iff_of_pos_left (inv_pos.mpr hc), fermi]
      split_ifs with ht
      · rw [Real.mul_rpow (inv_pos.mpr hc).le ht.le, Real.inv_rpow hc.le,
            show c⁻¹ * t = t / c by ring,
            show (c ^ (s - 1))⁻¹ = c ^ (1 - s) by rw [← Real.rpow_neg hc.le]; congr 1; ring]
        ring
      · ring
    have hsm := Measure.integral_comp_smul volume (Set.indicator (Set.Ioi 0) fermi) c⁻¹
    simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, abs_of_pos hc] at hsm
    have hL : (∫ t : ℝ, Set.indicator (Set.Ioi 0) fermi (c⁻¹ * t)) =
        c ^ (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp (t / c) + 1) := by
      simp_rw [hscale]; rw [integral_const_mul, integral_indicator measurableSet_Ioi]
    have hR : (∫ u : ℝ, Set.indicator (Set.Ioi 0) fermi u) = I_s :=
      integral_indicator measurableSet_Ioi
    rw [hL, hR] at hsm
    have hval0 : (∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp (t / c) + 1)) = c ^ s * I_s := by
      have hmul : c ^ (s - 1) * c ^ (1 - s) = 1 := by
        rw [← Real.rpow_add hc]; simp
      have hcs : c ^ (s - 1) * c = c ^ s := by
        rw [← Real.rpow_add_one hc.ne']; ring_nf
      calc _ = c ^ (s - 1) * (c ^ (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp (t / c) + 1)) := by
            rw [← mul_assoc, hmul, one_mul]
        _ = c ^ (s - 1) * (c * I_s) := by rw [hsm]
        _ = c ^ s * I_s := by rw [← mul_assoc, hcs]
    have hval : (∫ t in Set.Ioi (0 : ℝ), term k t) =
        ((k : ℝ) + 1) * ((2 : ℝ) ^ (s - 1)) ^ (k + 1) * I_s := by
      show (∫ t in Set.Ioi (0 : ℝ), (((k : ℝ) + 1) / c) * (t ^ (s - 1) / (Real.exp (t / c) + 1))) = _
      rw [integral_const_mul, hval0]
      have hpow : c ^ s / c = ((2 : ℝ) ^ (s - 1)) ^ (k + 1) := by
        have h1 : c ^ s / c = c ^ (s - 1) := by
          rw [div_eq_iff hc.ne', ← Real.rpow_add_one hc.ne']; ring_nf
        rw [h1]
        show ((2 : ℝ) ^ (k + 1)) ^ (s - 1) = ((2 : ℝ) ^ (s - 1)) ^ (k + 1)
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)) (k + 1),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      calc ((k : ℝ) + 1) / c * (c ^ s * I_s) = ((k : ℝ) + 1) * (c ^ s / c) * I_s := by ring
        _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (s - 1)) ^ (k + 1) * I_s := by rw [hpow]
    have hint_k : IntegrableOn (term k) (Set.Ioi 0) := by
      have h1 : Integrable (Set.indicator (Set.Ioi 0) fermi) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hfermi_int
      have h2 := h1.comp_mul_left' (inv_pos.mpr hc).ne'
      have h3 : Integrable (Set.indicator (Set.Ioi 0)
          (fun t : ℝ => t ^ (s - 1) / (Real.exp (t / c) + 1))) := by
        refine (h2.const_mul (c ^ (1 - s))⁻¹).congr (Eventually.of_forall fun t => ?_)
        simp_rw [hscale]
        have : c ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
        field_simp
      have h4 : IntegrableOn (fun t : ℝ => t ^ (s - 1) / (Real.exp (t / c) + 1)) (Set.Ioi 0) :=
        (integrable_indicator_iff measurableSet_Ioi).mp h3
      exact h4.const_mul (((k : ℝ) + 1) / c)
    exact ⟨hint_k, hval⟩
  have hr_pos : 0 < (2 : ℝ) ^ (s - 1) := by positivity
  have hr_lt : (2 : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ((2 : ℝ) ^ (s - 1)) ^ (k + 1))
      ((2 : ℝ) ^ (s - 1) / (1 - (2 : ℝ) ^ (s - 1)) ^ 2) := by
    have h0 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 : ℝ) ^ (s - 1))
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one] using h0
  have hIs_nn : 0 ≤ I_s := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu; positivity
  have hterm_nn : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 ≤ term k t := by
    intro k; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht; positivity
  have hlint' : (∑' k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term k t‖ₑ) =
      ENNReal.ofReal (((2 : ℝ) ^ (s - 1) / (1 - (2 : ℝ) ^ (s - 1)) ^ 2) * I_s) := by
    have hnn : ∀ k, (∫⁻ t in Set.Ioi (0 : ℝ), ‖term k t‖ₑ) =
        ENNReal.ofReal (((k : ℝ) + 1) * ((2 : ℝ) ^ (s - 1)) ^ (k + 1) * I_s) := by
      intro k
      have h1 : (fun t : ℝ => ‖term k t‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
          (fun t : ℝ => ENNReal.ofReal (term k t)) := by
        filter_upwards [hterm_nn k] with t ht
        rw [← ofReal_norm, Real.norm_of_nonneg ht]
      rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal (hterm_int k).1 (hterm_nn k),
          (hterm_int k).2]
    simp_rw [hnn]
    have hsum := hgeom.mul_right I_s
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
  have hdy_int : IntegrableOn (fun t : ℝ => dyadicS t * t ^ (s - 1)) (Set.Ioi 0) := by
    simp_rw [hterm_eq]
    have hmeas : AEStronglyMeasurable (fun t : ℝ => ∑' k : ℕ, term k t)
        (volume.restrict (Set.Ioi 0)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (fun N => Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ => (hterm_int k).1.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hs_t : Summable (fun k : ℕ => term k t) :=
        ((summable_dyadicS_term ht0).mul_right (t ^ (s - 1))).congr fun k => by simp only [term]; ring
      simpa only [Finset.sum_apply] using hs_t.hasSum.tendsto_sum_nat
    have hfin : HasFiniteIntegral (fun t : ℝ => ∑' k : ℕ, term k t)
        (volume.restrict (Set.Ioi 0)) := by
      rw [hasFiniteIntegral_iff_enorm]
      calc (∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' k : ℕ, term k t‖ₑ)
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' k : ℕ, ‖term k t‖ₑ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            have hs_t : Summable (fun k : ℕ => term k t) :=
              ((summable_dyadicS_term ht0).mul_right (t ^ (s - 1))).congr fun k => by simp only [term]; ring
            have hnorm_sum : Summable (fun k : ℕ => ‖term k t‖) :=
              hs_t.congr fun k => by rw [Real.norm_of_nonneg (by positivity)]
            calc ‖∑' k : ℕ, term k t‖ₑ
                = ENNReal.ofReal ‖∑' k : ℕ, term k t‖ := (ofReal_norm _).symm
              _ ≤ ENNReal.ofReal (∑' k : ℕ, ‖term k t‖) :=
                  ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hnorm_sum)
              _ = ∑' k : ℕ, ENNReal.ofReal ‖term k t‖ :=
                  ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hnorm_sum
              _ = ∑' k : ℕ, ‖term k t‖ₑ := tsum_congr fun k => ofReal_norm _
        _ = ∑' k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term k t‖ₑ :=
            lintegral_tsum fun k => (hterm_int k).1.aestronglyMeasurable.enorm
        _ < ⊤ := by rw [hlint']; exact ENNReal.ofReal_lt_top
    exact ⟨hmeas, hfin⟩
  refine ⟨hdy_int, η, hη, ?_⟩
  simp_rw [hterm_eq]
  rw [integral_tsum (fun k => (hterm_int k).1.aestronglyMeasurable)
    (by rw [hlint']; exact ENNReal.ofReal_ne_top)]
  simp_rw [(hterm_int _).2]
  have hsum := hgeom.mul_right I_s
  rw [hsum.tsum_eq]
  simp only [η]; field_simp

end OMA.P_mo_292095_c2

theorem OMA.solution : type_of% @OMA.S_mo_292095_c2.main :=
  ⟨OMA.P_mo_292095_c2.part1_fin,
   OMA.P_mo_292095_c2.part1_inf,
   fun _ ht => OMA.P_mo_292095_c2.part2_clean ht,
   fun _ ht => OMA.P_mo_292095_c2.part3 ht,
   fun _ ht => OMA.P_mo_292095_c2.double_dyadic_pf_sum ht,
   OMA.P_mo_292095_c2.part5,
   OMA.P_mo_292095_c2.part6⟩
