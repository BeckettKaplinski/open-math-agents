import OMAStatements.S_oeis_a001605_c2

-- Reduction oeis-a001605-c2.R1 of A001605: Indices of prime Fibonacci numbers.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a001605_c2_R1

open Filter Topology
open scoped BigOperators
open OMA.S_oeis_a001605_c2

section Helpers

private lemma fib_three_le_of_prime {k : ℕ} (hk : (Nat.fib k).Prime) : 3 ≤ k := by
  by_contra hlt
  have hlt' : k < 3 := Nat.lt_of_not_le hlt
  interval_cases k <;> norm_num [Nat.fib] at hk

private lemma fib_dvd_of_dvd {d k : ℕ} (h : d ∣ k) : Nat.fib d ∣ Nat.fib k := by
  have hgcd : Nat.gcd d k = d := Nat.gcd_eq_left h
  have hfg := Nat.fib_gcd d k
  rw [hgcd] at hfg
  rw [hfg]
  exact Nat.gcd_dvd_right (Nat.fib d) (Nat.fib k)

private lemma fib_lt_fib_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  have hstep : Nat.fib a < Nat.fib (a + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    conv_rhs => rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two]
    rw [show m + 1 + 1 = m + 2 by omega]
    have h1 : 1 ≤ Nat.fib (m + 1) :=
      le_trans (by decide : 1 ≤ Nat.fib 1) (Nat.fib_mono (by omega))
    omega
  exact lt_of_lt_of_le hstep (Nat.fib_mono (by omega))

private lemma prime_or_eq_four_of_fib_prime {k : ℕ} (hk : (Nat.fib k).Prime) :
    k = 4 ∨ k.Prime := by
  have hk3 : 3 ≤ k := fib_three_le_of_prime hk
  by_cases h4 : k = 4
  · exact Or.inl h4
  right
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun d hd2 hdk hdvd => ?_⟩
  have hfdvd : Nat.fib d ∣ Nat.fib k := fib_dvd_of_dvd hdvd
  rcases hk.eq_one_or_self_of_dvd (Nat.fib d) hfdvd with h1 | hself
  · have hd2_eq : d = 2 := by
      by_contra hne
      have hd3 : 3 ≤ d := by omega
      have hge : Nat.fib 3 ≤ Nat.fib d := Nat.fib_mono hd3
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    subst hd2_eq
    rcases hdvd with ⟨m, rfl⟩
    have hm3 : 3 ≤ m := by omega
    have hmdvd : Nat.fib m ∣ Nat.fib (2 * m) := fib_dvd_of_dvd (dvd_mul_left m 2)
    rcases hk.eq_one_or_self_of_dvd (Nat.fib m) hmdvd with hm1 | hmself
    · have hge : Nat.fib 3 ≤ Nat.fib m := Nat.fib_mono hm3
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    · have hlt : Nat.fib m < Nat.fib (2 * m) :=
        fib_lt_fib_of_ge_two (by omega) (by omega)
      omega
  · have hlt : Nat.fib d < Nat.fib k :=
      fib_lt_fib_of_ge_two hd2 hdk
    omega

private lemma fibPrimeCount_eq_primeIndex_add_one {X : ℕ} (hX : 4 ≤ X) :
    Nat.count (fun k => (Nat.fib k).Prime) (X + 1) =
      ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card + 1 := by
  rw [Nat.count_eq_card_filter_range]
  have h4mem : 4 ∈ (Finset.range (X + 1)).filter (fun k => (Nat.fib k).Prime) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by decide⟩
  have h4nmem : 4 ∉ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime) := by
    rw [Finset.mem_filter]
    intro h
    exact (by decide : ¬ Nat.Prime 4) h.2.1
  have hset : (Finset.range (X + 1)).filter (fun k => (Nat.fib k).Prime) =
      insert 4 ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hkX, hkp⟩
      rcases prime_or_eq_four_of_fib_prime hkp with rfl | hprime
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hprime.one_le, by omega⟩, hprime, hkp⟩
    · rintro (rfl | ⟨⟨_, hkX⟩, _, hkp⟩)
      · exact ⟨by omega, by decide⟩
      · exact ⟨by omega, hkp⟩
  rw [hset, Finset.card_insert_of_notMem h4nmem]

private lemma phi_gt_one : 1 < phi := by
  unfold phi
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma phi_lt_two : phi < 2 := by
  unfold phi
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma log_phi_pos : 0 < Real.log phi :=
  Real.log_pos phi_gt_one

private lemma fib_bounds_phi : ∀ k : ℕ, 3 ≤ k →
    phi ^ (k - 2) ≤ (Nat.fib k : ℝ) ∧ (Nat.fib k : ℝ) ≤ phi ^ k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h3 : k = 3
    · subst h3
      have hf3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
      have h1 : phi ≤ 2 := le_of_lt phi_lt_two
      have h2 : (2 : ℝ) ≤ phi ^ 3 := by
        have hsq := phi_sq
        have hgt := phi_gt_one
        nlinarith
      simpa [hf3] using And.intro h1 h2
    by_cases h4 : k = 4
    · subst h4
      have hf4 : (Nat.fib 4 : ℝ) = 3 := by norm_num [Nat.fib]
      have hsq := phi_sq
      have hgt := phi_gt_one
      have hlt := phi_lt_two
      have h1 : phi ^ 2 ≤ 3 := by linarith
      have h2 : (3 : ℝ) ≤ phi ^ 4 := by nlinarith
      simpa [hf4] using And.intro h1 h2
    have hk5 : 5 ≤ k := by omega
    obtain ⟨hlo1, hhi1⟩ := ih (k - 1) (by omega) (by omega)
    obtain ⟨hlo2, hhi2⟩ := ih (k - 2) (by omega) (by omega)
    have hfib : (Nat.fib k : ℝ) = (Nat.fib (k - 1) : ℝ) + (Nat.fib (k - 2) : ℝ) := by
      have hk_eq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk_eq]
      rw [Nat.fib_add_two]
      have hkm1 : k - 1 = (k - 2) + 1 := by omega
      rw [hkm1, Nat.cast_add, add_comm]
    have hpow_lo : phi ^ (k - 2) = phi ^ (k - 1 - 2) + phi ^ (k - 2 - 2) := by
      have e1 : k - 2 = (k - 4) + 2 := by omega
      have e2 : k - 1 - 2 = (k - 4) + 1 := by omega
      have e3 : k - 2 - 2 = k - 4 := by omega
      conv_lhs => rw [e1]
      rw [e2, e3, pow_add, pow_add, phi_sq]
      ring
    have hpow_hi : phi ^ k = phi ^ (k - 1) + phi ^ (k - 2) := by
      have e1 : k = (k - 2) + 2 := by omega
      have e2 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [e1]
      rw [e2, pow_add, pow_add, phi_sq]
      ring
    constructor <;> linarith

private lemma logb_fib_bounds {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) - 2 ≤ Real.logb phi (Nat.fib k : ℝ) ∧
      Real.logb phi (Nat.fib k : ℝ) ≤ (k : ℝ) := by
  obtain ⟨hlo, hhi⟩ := fib_bounds_phi k hk
  have hphi_pos : 0 < phi := lt_trans zero_lt_one phi_gt_one
  have hpow_pos : 0 < phi ^ (k - 2) := pow_pos hphi_pos _
  have hfib_pos : (0 : ℝ) < (Nat.fib k : ℝ) := lt_of_lt_of_le hpow_pos hlo
  have hlog_lo : Real.logb phi (phi ^ (k - 2)) ≤ Real.logb phi (Nat.fib k : ℝ) :=
    Real.logb_le_logb_of_le phi_gt_one hpow_pos hlo
  have hlog_hi : Real.logb phi (Nat.fib k : ℝ) ≤ Real.logb phi (phi ^ k) :=
    Real.logb_le_logb_of_le phi_gt_one hfib_pos hhi
  rw [Real.logb_pow, Real.logb_self_eq_one phi_gt_one, mul_one,
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hlog_lo
  rw [Real.logb_pow, Real.logb_self_eq_one phi_gt_one, mul_one] at hlog_hi
  exact ⟨hlog_lo, hlog_hi⟩

private lemma Y_sub_logb_tendsto_zero (hinf : {k : ℕ | (Nat.fib k).Prime}.Infinite) :
    Tendsto (fun n : ℕ => Y n - Real.logb phi (A001605 n : ℝ)) atTop (𝓝 0) := by
  have hmono : StrictMono A001605 := Nat.nth_strictMono hinf
  have htend : Tendsto (fun n : ℕ => (A001605 n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hlow_tend : Tendsto (fun n : ℕ => Real.logb phi (((A001605 n : ℝ) - 2) / (A001605 n : ℝ)))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => ((A001605 n : ℝ) - 2) / (A001605 n : ℝ)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          ((A001605 n : ℝ) - 2) / (A001605 n : ℝ) = 1 - 2 / (A001605 n : ℝ) := by
        filter_upwards [htend.eventually_gt_atTop 0] with n hn
        field_simp [ne_of_gt hn]
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hzero : Tendsto (fun n : ℕ => 2 / (A001605 n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htend
      simpa using tendsto_const_nhds.sub hzero
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    have hlogb : Tendsto (fun n : ℕ => Real.log (((A001605 n : ℝ) - 2) / (A001605 n : ℝ)) / Real.log phi)
        atTop (𝓝 (Real.log 1 / Real.log phi)) := hlog.div_const (Real.log phi)
    simpa [Real.logb, Real.log_one] using hlogb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    have hprime : (Nat.fib (A001605 n)).Prime := Nat.nth_mem_of_infinite hinf n
    have hk3 : 3 ≤ A001605 n := fib_three_le_of_prime hprime
    obtain ⟨hlo, _⟩ := logb_fib_bounds hk3
    have hk_pos : (0 : ℝ) < (A001605 n : ℝ) := by exact_mod_cast (by omega : 0 < A001605 n)
    have hsub_pos : (0 : ℝ) < (A001605 n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (A001605 n : ℝ) := by exact_mod_cast hk3
      linarith
    have hlog1 : Real.logb phi ((A001605 n : ℝ) - 2) ≤ Y n :=
      Real.logb_le_logb_of_le phi_gt_one hsub_pos hlo
    have hdiv_eq : Real.logb phi (((A001605 n : ℝ) - 2) / (A001605 n : ℝ)) =
        Real.logb phi ((A001605 n : ℝ) - 2) - Real.logb phi (A001605 n : ℝ) :=
      Real.logb_div (ne_of_gt hsub_pos) (ne_of_gt hk_pos)
    linarith
  · filter_upwards with n
    have hprime : (Nat.fib (A001605 n)).Prime := Nat.nth_mem_of_infinite hinf n
    have hk3 : 3 ≤ A001605 n := fib_three_le_of_prime hprime
    obtain ⟨hlo, hhi⟩ := logb_fib_bounds hk3
    have hinner_pos : (0 : ℝ) < Real.logb phi (Nat.fib (A001605 n) : ℝ) := by
      have : (3 : ℝ) ≤ (A001605 n : ℝ) := by exact_mod_cast hk3
      linarith
    have hlog2 : Y n ≤ Real.logb phi (A001605 n : ℝ) :=
      Real.logb_le_logb_of_le phi_gt_one hinner_pos hhi
    linarith

private lemma sum_range_add_one (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_add_one_sq (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma ols_denom_eq (N : ℕ) :
    (N : ℝ) * (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2) -
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) ^ 2 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  rw [sum_range_add_one, sum_range_add_one_sq]
  ring

private lemma ols_denom_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1 : (0 : ℝ) < (N : ℝ) ^ 2 := by linarith
  have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith
  positivity

private lemma G_sub_eq (N : ℕ) (hN : 2 ≤ N) (L : ℝ) :
    G N - L =
      ((N : ℝ) * ∑ n ∈ Finset.range N,
          (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))) /
        ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12) := by
  have hDpos := ols_denom_pos hN
  have hDne : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 ≠ 0 := ne_of_gt hDpos
  unfold G
  rw [ols_denom_eq, eq_div_iff hDne, sub_mul, div_mul_cancel₀ _ hDne]
  have hsum1 := sum_range_add_one N
  have hsum2 := sum_range_add_one_sq N
  have hexp :
      ∑ n ∈ Finset.range N, (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1)) =
        (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * Y n) -
        (((N : ℝ) + 1) / 2) * (∑ n ∈ Finset.range N, Y n) -
        L * (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2) +
        L * (((N : ℝ) + 1) / 2) * (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) := by
    have hterm : ∀ n ∈ Finset.range N,
        (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1)) =
          ((n : ℝ) + 1) * Y n - (((N : ℝ) + 1) / 2) * Y n -
          L * ((n : ℝ) + 1) ^ 2 + L * (((N : ℝ) + 1) / 2) * ((n : ℝ) + 1) := by
      intro n _
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hsum1, hsum2]
  ring

private lemma tendsto_G_of_tendsto_div {L : ℝ}
    (hY : Tendsto (fun n : ℕ => Y n / ((n : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto G atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 16 := by linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hY (ε / 16) hδ
  let C0 : ℝ := ∑ n ∈ Finset.range M, |Y n - L * ((n : ℝ) + 1)|
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun n _ => abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (12 * C0 / ε + 4)
  refine ⟨max (max M K) 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNM : M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNK : K ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hDpos := ols_denom_pos hN2
  rw [Real.dist_eq, G_sub_eq N hN2 L, abs_div, abs_of_pos hDpos]
  have hnum_le :
      |(N : ℝ) * ∑ n ∈ Finset.range N,
          (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))| ≤
        (N : ℝ) ^ 2 / 2 * (C0 + (N : ℝ) ^ 2 * (ε / 16)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ))]
    have hsum_abs :
        |∑ n ∈ Finset.range N, (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))| ≤
          ∑ n ∈ Finset.range N, |(((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hcoeff_le : ∀ n ∈ Finset.range N,
        |((n : ℝ) + 1) - ((N : ℝ) + 1) / 2| ≤ (N : ℝ) / 2 := by
      intro n hn
      have hn_lt : (n : ℝ) + 1 ≤ (N : ℝ) := by
        have := Finset.mem_range.mp hn
        exact_mod_cast this
      have hn_ge : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_le]
      constructor <;> linarith
    have hstep1 :
        ∑ n ∈ Finset.range N, |(((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))| ≤
          ((N : ℝ) / 2) * ∑ n ∈ Finset.range N, |Y n - L * ((n : ℝ) + 1)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoeff_le n hn) (abs_nonneg _)
    have hsplit :
        ∑ n ∈ Finset.range N, |Y n - L * ((n : ℝ) + 1)| =
          C0 + ∑ n ∈ (Finset.range N).filter (fun n => M ≤ n), |Y n - L * ((n : ℝ) + 1)| := by
      have hdisj : Disjoint (Finset.range M) ((Finset.range N).filter (fun n => M ≤ n)) := by
        rw [Finset.disjoint_left]
        intro x hx hxf
        rw [Finset.mem_range] at hx
        rw [Finset.mem_filter] at hxf
        omega
      have hunion : Finset.range N = Finset.range M ∪ (Finset.range N).filter (fun n => M ≤ n) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
        omega
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have htail_le :
        ∑ n ∈ (Finset.range N).filter (fun n => M ≤ n), |Y n - L * ((n : ℝ) + 1)| ≤
          (N : ℝ) ^ 2 * (ε / 16) := by
      have hterm : ∀ n ∈ (Finset.range N).filter (fun n => M ≤ n),
          |Y n - L * ((n : ℝ) + 1)| ≤ (N : ℝ) * (ε / 16) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdist := hM n hn.2
        rw [Real.dist_eq] at hdist
        have hmul : |Y n / ((n : ℝ) + 1) - L| * ((n : ℝ) + 1) ≤ (ε / 16) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (le_of_lt hdist) (le_of_lt hn_pos)
        have heq : |Y n / ((n : ℝ) + 1) - L| * ((n : ℝ) + 1) = |Y n - L * ((n : ℝ) + 1)| := by
          calc |Y n / ((n : ℝ) + 1) - L| * ((n : ℝ) + 1)
              = |Y n / ((n : ℝ) + 1) - L| * |(n : ℝ) + 1| := by rw [abs_of_pos hn_pos]
            _ = |(Y n / ((n : ℝ) + 1) - L) * ((n : ℝ) + 1)| := (abs_mul _ _).symm
            _ = |Y n - L * ((n : ℝ) + 1)| := by
                congr 1
                field_simp [ne_of_gt hn_pos]
        rw [heq] at hmul
        have hn_le : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn.1
        nlinarith
      calc ∑ n ∈ (Finset.range N).filter (fun n => M ≤ n), |Y n - L * ((n : ℝ) + 1)|
          ≤ ∑ _ ∈ (Finset.range N).filter (fun n => M ≤ n), (N : ℝ) * (ε / 16) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.range N).filter (fun n => M ≤ n)).card : ℝ) * ((N : ℝ) * (ε / 16)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((N : ℝ) * (ε / 16)) := by
            have hcard : ((Finset.range N).filter (fun n => M ≤ n)).card ≤ N := by
              calc ((Finset.range N).filter (fun n => M ≤ n)).card
                  ≤ (Finset.range N).card := Finset.card_filter_le _ _
                _ = N := Finset.card_range N
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (N : ℝ) ^ 2 * (ε / 16) := by ring
    have hcomb : (N : ℝ) * |∑ n ∈ Finset.range N, (((n : ℝ) + 1) - ((N : ℝ) + 1) / 2) * (Y n - L * ((n : ℝ) + 1))| ≤
        (N : ℝ) * (((N : ℝ) / 2) * (C0 + (N : ℝ) ^ 2 * (ε / 16))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine hsum_abs.trans (hstep1.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [hsplit]
      linarith
    linarith
  rw [div_lt_iff₀ hDpos]
  have hNK_real : 12 * C0 / ε + 4 < (N : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hNK)
  have hN4 : (4 : ℝ) < (N : ℝ) := by
    have hnonneg : 0 ≤ 12 * C0 / ε := by positivity
    linarith
  have hterm1 : (N : ℝ) ^ 2 / 2 * C0 < (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 * (ε / 4) := by
    have hC0_lt : 12 * C0 < ε * (N : ℝ) := by
      have h1 : 12 * C0 / ε < (N : ℝ) := by linarith
      have h2 : 12 * C0 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      linarith
    have h2N : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
    have h24 : 24 * C0 < ε * ((N : ℝ) ^ 2 - 1) := by
      have h1 : 24 * C0 < 2 * (ε * (N : ℝ)) := by linarith
      have h2 : 2 * (ε * (N : ℝ)) = ε * (2 * (N : ℝ)) := by ring
      have h3 : ε * (2 * (N : ℝ)) ≤ ε * ((N : ℝ) ^ 2 - 1) :=
        mul_le_mul_of_nonneg_left h2N (le_of_lt hε)
      linarith
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 / 48 := by positivity
    have hmul := mul_lt_mul_of_pos_left h24 hpos
    calc (N : ℝ) ^ 2 / 2 * C0
        = (N : ℝ) ^ 2 / 48 * (24 * C0) := by ring
      _ < (N : ℝ) ^ 2 / 48 * (ε * ((N : ℝ) ^ 2 - 1)) := hmul
      _ = (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 * (ε / 4) := by ring
  have hterm2 : (N : ℝ) ^ 2 / 2 * ((N : ℝ) ^ 2 * (ε / 16)) <
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 * (3 * ε / 4) := by
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 * ε / 16 := by positivity
    have hlt : (N : ℝ) ^ 2 / 2 < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    calc (N : ℝ) ^ 2 / 2 * ((N : ℝ) ^ 2 * (ε / 16))
        = (N : ℝ) ^ 2 * ε / 16 * ((N : ℝ) ^ 2 / 2) := by ring
      _ < (N : ℝ) ^ 2 * ε / 16 * ((N : ℝ) ^ 2 - 1) := hmul
      _ = (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 * (3 * ε / 4) := by ring
  linarith

end Helpers

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in Filter.atTop,
      (Real.exp Real.eulerMascheroniConstant / Real.log phi - ε) * Real.log (X : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in Filter.atTop,
      (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) ≤
        (Real.exp Real.eulerMascheroniConstant / Real.log phi + ε) * Real.log (X : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001605_c2.main := by
  intro h1 h2
  set C : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log phi
  have hC_pos : 0 < C := div_pos (Real.exp_pos _) log_phi_pos
  have hinf : {k : ℕ | (Nat.fib k).Prime}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let S : Finset ℕ := hfin.toFinset
    have hlow := h1 (C / 2) (by positivity)
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hlow
    have hlog_unb : Tendsto (fun X : ℕ => (C / 2) * Real.log (X : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hlog_unb.eventually_gt_atTop (S.card : ℝ))
    let X := max X0 X1
    have hcard_le : ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card ≤ S.card := by
      refine Finset.card_le_card fun p hp => ?_
      rw [Finset.mem_filter] at hp
      exact hfin.mem_toFinset.mpr hp.2.2
    have h1X := hX0 X (le_max_left _ _)
    have h2X := hX1 X (le_max_right _ _)
    have hcard_real : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) ≤
        (S.card : ℝ) := by exact_mod_cast hcard_le
    have hsub : C - C / 2 = C / 2 := by ring
    rw [hsub] at h1X
    linarith
  refine ⟨hinf, ?_⟩
  have hcount_tend :
      Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) /
            Real.log (X : ℝ))
        atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (h1 (ε / 2) (by linarith))
    obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (h2 (ε / 2) (by linarith))
    refine ⟨max (max X1 X2) 2, fun X hX => ?_⟩
    have hX2' : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hlog_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlo := hX1 X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    have hhi := hX2 X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : C - ε / 2 ≤ (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) /
          Real.log (X : ℝ) := (le_div_iff₀ hlog_pos).mpr hlo
      linarith
    · have : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) /
          Real.log (X : ℝ) ≤ C + ε / 2 := (div_le_iff₀ hlog_pos).mpr hhi
      linarith
  have hmono : StrictMono A001605 := Nat.nth_strictMono hinf
  have hA_tend : Tendsto A001605 atTop atTop := hmono.tendsto_atTop
  have hcomp := hcount_tend.comp hA_tend
  have hA_ge4 : ∀ᶠ n : ℕ in atTop, 4 ≤ A001605 n := hA_tend.eventually_ge_atTop 4
  have hlogA_tend : Tendsto (fun n : ℕ => Real.log (A001605 n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hA_tend)
  have hratio_n : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Real.log (A001605 n : ℝ)) atTop (𝓝 C) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) + 1) / Real.log (A001605 n : ℝ) =
          (((Finset.Icc 1 (A001605 n)).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) /
              Real.log (A001605 n : ℝ) +
            1 / Real.log (A001605 n : ℝ) := by
      filter_upwards [hA_ge4] with n hn
      have hcnt : Nat.count (fun k => (Nat.fib k).Prime) (A001605 n + 1) = n + 1 := by
        unfold A001605
        rw [Nat.count_succ, Nat.count_nth_of_infinite hinf n,
          if_pos (Nat.nth_mem_of_infinite hinf n)]
      have heq := fibPrimeCount_eq_primeIndex_add_one hn
      rw [hcnt] at heq
      have heqR : ((n : ℝ) + 1) =
          (((Finset.Icc 1 (A001605 n)).filter (fun p => p.Prime ∧ (Nat.fib p).Prime)).card : ℝ) + 1 := by
        exact_mod_cast heq
      rw [heqR, add_div]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hinv_log : Tendsto (fun n : ℕ => 1 / Real.log (A001605 n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogA_tend
    simpa using hcomp.add hinv_log
  have hlogb_div :
      Tendsto (fun n : ℕ => Real.logb phi (A001605 n : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hinv := hratio_n.inv₀ (ne_of_gt hC_pos)
    have hmul := hinv.div_const (Real.log phi)
    have htarget : C⁻¹ / Real.log phi = Real.exp (-Real.eulerMascheroniConstant) := by
      simp only [C, inv_div, Real.exp_neg]
      field_simp [ne_of_gt log_phi_pos, ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
    rw [htarget] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards with n
    simp only [Real.logb, inv_div, div_div, mul_comm]
  have hdiff_div :
      Tendsto (fun n : ℕ => (Y n - Real.logb phi (A001605 n : ℝ)) / ((n : ℝ) + 1))
        atTop (𝓝 0) :=
    (Y_sub_logb_tendsto_zero hinf).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hY_div :
      Tendsto (fun n : ℕ => Y n / ((n : ℝ) + 1))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hsum := hlogb_div.add hdiff_div
    rw [add_zero] at hsum
    refine Tendsto.congr' ?_ hsum
    filter_upwards with n
    ring
  exact tendsto_G_of_tendsto_div hY_div

end OMA.R_oeis_a001605_c2_R1
