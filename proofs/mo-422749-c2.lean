import OMAStatements.S_mo_422749_c2

open scoped BigOperators

section Helpers

private lemma rad_le_of_dvd {m k : ℕ} (hk : 0 < k) (hdvd : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    OMA.S_mo_422749_c2.rad m ≤ k := by
  unfold OMA.S_mo_422749_c2.rad
  have hsub : m.primeFactors ⊆ k.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hdvd p hp.1 hp.2.1, hk.ne'⟩
  calc ∏ p ∈ m.primeFactors, p
      ≤ ∏ p ∈ k.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
          (Nat.mem_primeFactors.mp hp).1.one_le
    _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)

private lemma abc_lower_bound
    (habc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, OMA.S_mo_422749_c2.AbcHolds δ K)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c a b : ℕ), 0 < a → 0 < b →
      a ^ 2 + b ^ 2 = (1 + c ^ 2) ^ n →
      C * (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2 - 1 - ε) ≤ (a : ℝ) ∧
      (b : ℝ) ^ 2 + C ^ 2 * (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) - 2 - 2 * ε) ≤
        (1 + (c : ℝ) ^ 2) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set δ : ℝ := ε / (n : ℝ)
  have hδ : 0 < δ := div_pos hε hn_pos
  obtain ⟨K, hKpos, hK⟩ := habc δ hδ
  have h1δ : 0 < 1 + δ := by linarith
  set C : ℝ := K ^ (-(1 / (1 + δ)))
  have hCpos : 0 < C := Real.rpow_pos_of_pos hKpos _
  refine ⟨C, hCpos, ?_⟩
  intro c a b ha hb heq
  set g : ℕ := Nat.gcd a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set a' : ℕ := a / g
  set b' : ℕ := b / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha'pos : 0 < a' := by
    by_contra h; push Not at h
    have : a' = 0 := Nat.eq_zero_of_le_zero h
    rw [this, mul_zero] at ha_eq; omega
  have hb'pos : 0 < b' := by
    by_contra h; push Not at h
    have : b' = 0 := Nat.eq_zero_of_le_zero h
    rw [this, mul_zero] at hb_eq; omega
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hgpos
  have hcop2 : Nat.Coprime (a' ^ 2) (b' ^ 2) := (hcop.pow_left 2).pow_right 2
  set C' : ℕ := a' ^ 2 + b' ^ 2
  have hC'pos : 0 < C' := by positivity
  have hg2_mul : g ^ 2 * C' = (1 + c ^ 2) ^ n := by
    calc g ^ 2 * (a' ^ 2 + b' ^ 2) = (g * a') ^ 2 + (g * b') ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [← ha_eq, ← hb_eq]
      _ = (1 + c ^ 2) ^ n := heq
  have hC'_dvd : C' ∣ (1 + c ^ 2) ^ n := ⟨g ^ 2, by rw [← hg2_mul, mul_comm]⟩
  have hrad_le : OMA.S_mo_422749_c2.rad (a' ^ 2 * b' ^ 2 * C') ≤ a' * b' * (1 + c ^ 2) := by
    refine rad_le_of_dvd (by positivity) ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hab | hC'p
    · rcases hp.dvd_mul.mp hab with hap | hbp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hap) b') _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hbp) a') _
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow (dvd_trans hC'p hC'_dvd)) _
  have habc_app : (C' : ℝ) ≤ K * (OMA.S_mo_422749_c2.rad (a' ^ 2 * b' ^ 2 * C') : ℝ) ^ (1 + δ) :=
    hK (a' ^ 2) (b' ^ 2) C' (by positivity) (by positivity) hC'pos hcop2 rfl
  set M : ℝ := 1 + (c : ℝ) ^ 2
  have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hMpos : (0 : ℝ) < M := by positivity
  have hbound1 : (C' : ℝ) ≤ K * ((a' : ℝ) * (b' : ℝ) * M) ^ (1 + δ) := by
    refine le_trans habc_app ?_
    gcongr
    have hrad_r : (OMA.S_mo_422749_c2.rad (a' ^ 2 * b' ^ 2 * C') : ℝ) ≤ (a' : ℝ) * (b' : ℝ) * M := by
      have h1 : (OMA.S_mo_422749_c2.rad (a' ^ 2 * b' ^ 2 * C') : ℝ) ≤
          ((a' * b' * (1 + c ^ 2) : ℕ) : ℝ) := by exact_mod_cast hrad_le
      simpa [M] using h1
    simpa [M, mul_assoc] using hrad_r
  have hbound_full : M ^ n ≤ K * ((a : ℝ) * (b : ℝ) * M) ^ (1 + δ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
      nlinarith
    have hg2_rpow : (g : ℝ) ^ 2 ≤ ((g : ℝ) ^ 2) ^ (1 + δ) := by
      calc (g : ℝ) ^ 2 = ((g : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((g : ℝ) ^ 2) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
    have hmul_eq : (g : ℝ) ^ 2 * (C' : ℝ) = M ^ n := by
      have h1 : ((g ^ 2 * C' : ℕ) : ℝ) = (((1 + c ^ 2) ^ n : ℕ) : ℝ) := by exact_mod_cast hg2_mul
      simpa [M] using h1
    have hab_eq : (g : ℝ) ^ 2 * ((a' : ℝ) * (b' : ℝ) * M) = (a : ℝ) * (b : ℝ) * M := by
      have ha_r : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
      have hb_r : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
      rw [ha_r, hb_r]; ring
    calc M ^ n = (g : ℝ) ^ 2 * (C' : ℝ) := hmul_eq.symm
      _ ≤ (g : ℝ) ^ 2 * (K * ((a' : ℝ) * (b' : ℝ) * M) ^ (1 + δ)) := by gcongr
      _ = K * ((g : ℝ) ^ 2 * ((a' : ℝ) * (b' : ℝ) * M) ^ (1 + δ)) := by ring
      _ ≤ K * (((g : ℝ) ^ 2) ^ (1 + δ) * ((a' : ℝ) * (b' : ℝ) * M) ^ (1 + δ)) := by gcongr
      _ = K * (((g : ℝ) ^ 2) * ((a' : ℝ) * (b' : ℝ) * M)) ^ (1 + δ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = K * ((a : ℝ) * (b : ℝ) * M) ^ (1 + δ) := by rw [hab_eq]
  have hb_le : (b : ℝ) ≤ M ^ ((n : ℝ) / 2) := by
    have hb2 : (b : ℝ) ^ 2 ≤ M ^ n := by
      have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = M ^ n := by
        have h1 : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) = (((1 + c ^ 2) ^ n : ℕ) : ℝ) := by exact_mod_cast heq
        simpa [M] using h1
      nlinarith
    calc (b : ℝ) = ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_mul (by positivity)]
            norm_num
      _ ≤ (M ^ n) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hb2 (by norm_num)
      _ = M ^ ((n : ℝ) / 2) := by
            rw [← Real.rpow_natCast M n, ← Real.rpow_mul hMpos.le]
            ring_nf
  have hbound2 : M ^ (n : ℝ) ≤ K * (a : ℝ) ^ (1 + δ) * M ^ (((n : ℝ) / 2 + 1) * (1 + δ)) := by
    have hbM : (b : ℝ) * M ≤ M ^ ((n : ℝ) / 2 + 1) := by
      calc (b : ℝ) * M ≤ M ^ ((n : ℝ) / 2) * M := by gcongr
        _ = M ^ ((n : ℝ) / 2) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = M ^ ((n : ℝ) / 2 + 1) := (Real.rpow_add hMpos _ _).symm
    calc M ^ (n : ℝ) = M ^ n := Real.rpow_natCast M n
      _ ≤ K * ((a : ℝ) * ((b : ℝ) * M)) ^ (1 + δ) := by
          simpa [mul_assoc] using hbound_full
      _ ≤ K * ((a : ℝ) * M ^ ((n : ℝ) / 2 + 1)) ^ (1 + δ) := by gcongr
      _ = K * ((a : ℝ) ^ (1 + δ) * (M ^ ((n : ℝ) / 2 + 1)) ^ (1 + δ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = K * (a : ℝ) ^ (1 + δ) * M ^ (((n : ℝ) / 2 + 1) * (1 + δ)) := by
          rw [← Real.rpow_mul hMpos.le]; ring
  have hbound3 : K⁻¹ * M ^ ((n : ℝ) - ((n : ℝ) / 2 + 1) * (1 + δ)) ≤ (a : ℝ) ^ (1 + δ) := by
    have hMdiv_pos : 0 < M ^ (((n : ℝ) / 2 + 1) * (1 + δ)) := Real.rpow_pos_of_pos hMpos _
    have hsub : M ^ ((n : ℝ) - ((n : ℝ) / 2 + 1) * (1 + δ)) =
        M ^ (n : ℝ) / M ^ (((n : ℝ) / 2 + 1) * (1 + δ)) := Real.rpow_sub hMpos _ _
    rw [hsub, inv_mul_eq_div, div_div, mul_comm (M ^ _), div_le_iff₀ (mul_pos hKpos hMdiv_pos)]
    linarith
  have ha_ge_raw : C * M ^ ((n : ℝ) / (1 + δ) - (n : ℝ) / 2 - 1) ≤ (a : ℝ) := by
    have hinv_pos : 0 < 1 / (1 + δ) := div_pos one_pos h1δ
    have hr := Real.rpow_le_rpow (by positivity) hbound3 hinv_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at hr
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (a : ℝ))] at hr
    have h1mul : (1 + δ) * (1 / (1 + δ)) = 1 := by field_simp
    rw [h1mul, Real.rpow_one] at hr
    have hKpow : K⁻¹ ^ (1 / (1 + δ)) = C := by
      show K⁻¹ ^ (1 / (1 + δ)) = K ^ (-(1 / (1 + δ)))
      rw [Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    have hMpow : (M ^ ((n : ℝ) - ((n : ℝ) / 2 + 1) * (1 + δ))) ^ (1 / (1 + δ)) =
        M ^ ((n : ℝ) / (1 + δ) - (n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_mul hMpos.le]
      congr 1; field_simp; ring
    rw [hKpow, hMpow] at hr
    exact hr
  have hexp_le : (n : ℝ) / 2 - 1 - ε ≤ (n : ℝ) / (1 + δ) - (n : ℝ) / 2 - 1 := by
    have hdiff : (n : ℝ) / (1 + δ) - (n : ℝ) / 2 - 1 - ((n : ℝ) / 2 - 1 - ε) =
        ε - (n : ℝ) * δ / (1 + δ) := by
      field_simp; ring
    have hnδ : (n : ℝ) * δ = ε := by
      show (n : ℝ) * (ε / (n : ℝ)) = ε
      field_simp
    have hnonneg : 0 ≤ ε - (n : ℝ) * δ / (1 + δ) := by
      rw [hnδ, sub_nonneg, div_le_iff₀ h1δ]
      nlinarith
    linarith
  have ha_ge : C * M ^ ((n : ℝ) / 2 - 1 - ε) ≤ (a : ℝ) := by
    calc C * M ^ ((n : ℝ) / 2 - 1 - ε)
        ≤ C * M ^ ((n : ℝ) / (1 + δ) - (n : ℝ) / 2 - 1) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hexp_le) hCpos.le
      _ ≤ (a : ℝ) := ha_ge_raw
  refine ⟨ha_ge, ?_⟩
  have ha2_ge : C ^ 2 * M ^ ((n : ℝ) - 2 - 2 * ε) ≤ (a : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ha_ge 2
    calc C ^ 2 * M ^ ((n : ℝ) - 2 - 2 * ε)
        = C ^ 2 * (M ^ ((n : ℝ) / 2 - 1 - ε)) ^ 2 := by
            congr 1
            rw [← Real.rpow_natCast (M ^ _) 2, ← Real.rpow_mul hMpos.le]
            congr 1; ring
      _ = (C * M ^ ((n : ℝ) / 2 - 1 - ε)) ^ 2 := by ring
      _ ≤ (a : ℝ) ^ 2 := hsq
  have heq_r : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = M ^ n := by
    have h1 : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) = (((1 + c ^ 2) ^ n : ℕ) : ℝ) := by exact_mod_cast heq
    simpa [M] using h1
  linarith

private lemma pellPair_spec (k : ℕ) :
    let a := (OMA.S_mo_422749_c2.pellPair k).1
    let u := (OMA.S_mo_422749_c2.pellPair k).2
    let c := 2 * u
    let b := c ^ 3 + 3 * u
    (a : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2 = 1 ∧
    (1 + c ^ 2) ^ 3 = a ^ 2 + b ^ 2 ∧
    (a : ℝ) = ((2 + Real.sqrt 3) ^ k + (2 - Real.sqrt 3) ^ k) / 2 ∧
    (c : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 := by
  induction k with
  | zero =>
    simp [OMA.S_mo_422749_c2.pellPair]
  | succ k ih =>
    obtain ⟨hpell, _, hba, hbc⟩ := ih
    set a := (OMA.S_mo_422749_c2.pellPair k).1
    set u := (OMA.S_mo_422749_c2.pellPair k).2
    have hstep1 : (OMA.S_mo_422749_c2.pellPair (k + 1)).1 = 2 * a + 3 * u := rfl
    have hstep2 : (OMA.S_mo_422749_c2.pellPair (k + 1)).2 = a + 2 * u := rfl
    have hpell' : ((2 * a + 3 * u : ℕ) : ℤ) ^ 2 - 3 * ((a + 2 * u : ℕ) : ℤ) ^ 2 = 1 := by
      push_cast
      linarith
    have hcub' : (1 + (2 * (a + 2 * u)) ^ 2) ^ 3 =
        (2 * a + 3 * u) ^ 2 + ((2 * (a + 2 * u)) ^ 3 + 3 * (a + 2 * u)) ^ 2 := by
      zify at hpell' ⊢
      nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hba' : ((2 * a + 3 * u : ℕ) : ℝ) =
        ((2 + Real.sqrt 3) ^ (k + 1) + (2 - Real.sqrt 3) ^ (k + 1)) / 2 := by
      push_cast
      rw [hba]
      have hu : (u : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / (2 * Real.sqrt 3) := by
        have hbc' : (2 : ℝ) * (u : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 := by
          simpa using hbc
        linarith [show (u : ℝ) = (2 * (u : ℝ)) / 2 by ring,
          show ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 / 2 =
            ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / (2 * Real.sqrt 3) by ring]
      rw [hu, pow_succ, pow_succ]
      set P := (2 + Real.sqrt 3) ^ k
      set Q := (2 - Real.sqrt 3) ^ k
      field_simp
      ring_nf
      rw [hsq3]
      ring
    have hbc' : ((2 * (a + 2 * u) : ℕ) : ℝ) =
        ((2 + Real.sqrt 3) ^ (k + 1) - (2 - Real.sqrt 3) ^ (k + 1)) / Real.sqrt 3 := by
      push_cast
      rw [hba]
      have hu : (u : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / (2 * Real.sqrt 3) := by
        have hbc0 : (2 : ℝ) * (u : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 := by
          simpa using hbc
        linarith [show (u : ℝ) = (2 * (u : ℝ)) / 2 by ring,
          show ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 / 2 =
            ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / (2 * Real.sqrt 3) by ring]
      rw [hu, pow_succ, pow_succ]
      set P := (2 + Real.sqrt 3) ^ k
      set Q := (2 - Real.sqrt 3) ^ k
      field_simp
      ring
    exact ⟨by simpa [hstep1, hstep2] using hpell',
      by simpa [hstep1, hstep2] using hcub',
      by simpa [hstep1] using hba',
      by simpa [hstep2] using hbc'⟩

private lemma pellPair_pos (k : ℕ) : 1 ≤ (OMA.S_mo_422749_c2.pellPair k).1 := by
  induction k with
  | zero => simp [OMA.S_mo_422749_c2.pellPair]
  | succ k ih =>
    change 1 ≤ 2 * (OMA.S_mo_422749_c2.pellPair k).1 + 3 * (OMA.S_mo_422749_c2.pellPair k).2
    omega

private lemma pellPair_c_strictMono : StrictMono (fun k => 2 * (OMA.S_mo_422749_c2.pellPair k).2) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have ha := pellPair_pos k
  change 2 * (OMA.S_mo_422749_c2.pellPair k).2 <
    2 * ((OMA.S_mo_422749_c2.pellPair k).1 + 2 * (OMA.S_mo_422749_c2.pellPair k).2)
  omega

private lemma trig_param (c d e n : ℕ) (hd : 0 < d) (hsum : d ^ 2 + e ^ 2 = 1 + c ^ 2) :
    let z : ℂ := ⟨(d : ℝ), (e : ℝ)⟩
    let θ : ℝ := Real.arctan ((e : ℝ) / (d : ℝ))
    (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = (1 + (c : ℝ) ^ 2) ^ n ∧
    (z ^ n).re = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.cos ((n : ℝ) * θ) ∧
    (z ^ n).im = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.sin ((n : ℝ) * θ) := by
  intro z θ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_r : (d : ℝ) ^ 2 + (e : ℝ) ^ 2 = 1 + (c : ℝ) ^ 2 := by exact_mod_cast hsum
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  set r : ℝ := Real.sqrt (1 + (c : ℝ) ^ 2)
  have hr_pos : 0 < r := by positivity
  have hsq_eq : Real.sqrt (1 + ((e : ℝ) / (d : ℝ)) ^ 2) = r / (d : ℝ) := by
    have h1 : 1 + ((e : ℝ) / (d : ℝ)) ^ 2 = (1 + (c : ℝ) ^ 2) / (d : ℝ) ^ 2 := by
      field_simp; linarith
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]
  have hcos_eq : Real.cos θ = (d : ℝ) / r := by
    rw [Real.cos_arctan, hsq_eq]; field_simp
  have hsin_eq : Real.sin θ = (e : ℝ) / r := by
    rw [Real.sin_arctan, hsq_eq]; field_simp
  have hz_polar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [z, hcos_eq]; field_simp
    · simp [z, hsin_eq]; field_simp
  have hzn : z ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz_polar, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hrn_eq : r ^ n = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) := by
    change (Real.sqrt (1 + (c : ℝ) ^ 2)) ^ n = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hre : (z ^ n).re = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.cos ((n : ℝ) * θ) := by
    have hzn' : z ^ n = ((r ^ n : ℝ) : ℂ) * ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I) := by
      rw [hzn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hzn', hrn_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (z ^ n).im = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.sin ((n : ℝ) * θ) := by
    have hzn' : z ^ n = ((r ^ n : ℝ) : ℂ) * ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I) := by
      rw [hzn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hzn', hrn_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero]
  have hsq : (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = (1 + (c : ℝ) ^ 2) ^ n := by
    rw [hre, him]
    have hpow2 : ((1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2)) ^ 2 = (1 + (c : ℝ) ^ 2) ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    calc ((1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.cos ((n : ℝ) * θ)) ^ 2 +
            ((1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.sin ((n : ℝ) * θ)) ^ 2
        = ((1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2)) ^ 2 *
            (Real.cos ((n : ℝ) * θ) ^ 2 + Real.sin ((n : ℝ) * θ) ^ 2) := by ring
      _ = (1 + (c : ℝ) ^ 2) ^ n := by rw [Real.cos_sq_add_sin_sq, mul_one, hpow2]
  exact ⟨hsq, hre, him⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_422749_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact abc_lower_bound
  · refine ⟨pellPair_c_strictMono, fun k => ?_⟩
    obtain ⟨hpell, hcub, hba, hbc⟩ := pellPair_spec k
    refine ⟨hpell, hcub, hba, hbc, fun hk => ?_⟩
    have hu_pos : 1 ≤ (OMA.S_mo_422749_c2.pellPair k).2 := by
      have h0 : 2 * (OMA.S_mo_422749_c2.pellPair 0).2 = 0 := rfl
      have hlt : 2 * (OMA.S_mo_422749_c2.pellPair 0).2 < 2 * (OMA.S_mo_422749_c2.pellPair k).2 :=
        pellPair_c_strictMono (Nat.pos_of_ne_zero (by omega))
      omega
    have ha_pos : 1 ≤ (OMA.S_mo_422749_c2.pellPair k).1 := pellPair_pos k
    set a := (OMA.S_mo_422749_c2.pellPair k).1
    set u := (OMA.S_mo_422749_c2.pellPair k).2
    have hpell_nat : a ^ 2 = 3 * u ^ 2 + 1 := by zify; linarith
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · refine ⟨?_, ?_⟩
    · intro c m a b _ ha hab heq
      exact ⟨by nlinarith, by nlinarith⟩
    · intro c hc
      refine ⟨fun a b ha hab heq => by nlinarith, by ring⟩
  · exact trig_param
  · intro c m hc
    have hk : 1 < 1 + c ^ 2 := by nlinarith
    refine ⟨pow_pos (by omega) m, ?_, by rw [pow_succ]; ring⟩
    calc (1 + c ^ 2) ^ m = 1 * (1 + c ^ 2) ^ m := (one_mul _).symm
      _ < c * (1 + c ^ 2) ^ m := mul_lt_mul_of_pos_right hc (pow_pos (by omega) m)
