import OMAStatements.S_arxiv_2309_07879_c2

/-! # Proof of `arxiv-2309.07879-c2` -/

open scoped BigOperators RealInnerProductSpace

namespace OMA.P_arxiv_2309_07879_c2

open OMA.S_arxiv_2309_07879_c2

/-! ### Section 1: Basic properties and `t`-uniformization (`R = 1 + t`, `t ∈ (0, √2)`) -/

private lemma silver_t_param (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let ξ := 1 - z
    let R := ξ + Real.sqrt (1 + ξ ^ 2)
    let t := R - 1
    0 < t ∧ t < Real.sqrt 2 ∧
    R = 1 + t ∧
    z = (2 - t ^ 2) / (2 * (1 + t)) ∧
    z / R = (2 - t ^ 2) / (2 * (1 + t) ^ 2) ∧
    nextSilver z = (2 - t ^ 2) / 2 := by
  intro ξ R t
  have hξ0 : 0 < ξ := by linarith
  have hξ1 : ξ < 1 := by linarith
  have hR_pos : 0 < R := by positivity
  have hR_gt1 : 1 < R := by
    have h1 : Real.sqrt 1 < Real.sqrt (1 + ξ ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [Real.sqrt_one] at h1
    dsimp only [R]; linarith
  have hR_lt : R < 1 + Real.sqrt 2 := by
    have h2 : Real.sqrt (1 + ξ ^ 2) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp only [R]; linarith
  have ht0 : 0 < t := by linarith
  have ht_lt : t < Real.sqrt 2 := by linarith
  have hR_eq : R = 1 + t := by ring
  have hquad : R ^ 2 - 2 * ξ * R - 1 = 0 := by
    have h2 : (R - ξ) ^ 2 = 1 + ξ ^ 2 := by
      have : R - ξ = Real.sqrt (1 + ξ ^ 2) := by dsimp only [R]; ring
      rw [this, Real.sq_sqrt (by positivity)]
    linarith
  have hz_eq : z = (2 - t ^ 2) / (2 * (1 + t)) := by
    rw [hR_eq] at hquad
    have hd : 0 < 2 * (1 + t) := by linarith
    rw [eq_div_iff hd.ne']
    dsimp only [ξ] at hquad
    linarith
  have hy_eq : z / R = (2 - t ^ 2) / (2 * (1 + t) ^ 2) := by
    rw [hz_eq, hR_eq]
    field_simp [(show 1 + t ≠ 0 by linarith)]
  have hz2_eq : nextSilver z = (2 - t ^ 2) / 2 := by
    show z * R = (2 - t ^ 2) / 2
    rw [hz_eq, hR_eq]
    field_simp [(show 1 + t ≠ 0 by linarith)]
  exact ⟨ht0, ht_lt, hR_eq, hz_eq, hy_eq, hz2_eq⟩

private lemma silver_bounds_aux (κ : ℝ) (hκ : 1 ≤ κ) :
    ∀ i : ℕ, 1 / κ ≤ silver κ i ∧ silver κ i ≤ 1 ∧ (1 < κ → silver κ i < 1)
  | 0 => ⟨le_rfl, (div_le_one (by linarith)).mpr hκ, fun h => (div_lt_one (by linarith)).mpr h⟩
  | i + 1 => by
    obtain ⟨hlo, hhi, hstr⟩ := silver_bounds_aux κ hκ i
    by_cases heq : κ = 1
    · subst heq
      have h1 : silver 1 i = 1 := le_antisymm hhi (by simpa using hlo)
      have h2 : silver 1 (i + 1) = 1 := by simp [silver, nextSilver, h1]
      rw [h2]; exact ⟨by norm_num, le_rfl, fun h => by linarith⟩
    have hlt : 1 < κ := lt_of_le_of_ne hκ (Ne.symm heq)
    have hz0 : 0 < silver κ i := lt_of_lt_of_le (by positivity) hlo
    have hz1 : silver κ i < 1 := hstr hlt
    obtain ⟨ht0, ht_lt, _, hz_eq, _, hz2_eq⟩ := silver_t_param (silver κ i) hz0 hz1
    set t := (1 - silver κ i) + Real.sqrt (1 + (1 - silver κ i) ^ 2) - 1
    have ht2_lt2 : t ^ 2 < 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hge : silver κ i ≤ silver κ (i + 1) := by
      show silver κ i ≤ nextSilver (silver κ i)
      rw [hz2_eq, hz_eq]
      rw [div_le_div_iff₀ (by linarith : 0 < 2 * (1 + t)) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hlt1 : silver κ (i + 1) < 1 := by
      show nextSilver (silver κ i) < 1
      rw [hz2_eq]; linarith [sq_pos_of_pos ht0]
    exact ⟨le_trans hlo hge, hlt1.le, fun _ => hlt1⟩

private lemma silver_mono (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) :
    silver κ i ≤ silver κ (i + 1) := by
  obtain ⟨hlo, hhi, hstr⟩ := silver_bounds_aux κ hκ i
  by_cases heq : κ = 1
  · subst heq
    have h1 : silver 1 i = 1 := le_antisymm hhi (by simpa using hlo)
    simp [silver, nextSilver, h1]
  have hlt : 1 < κ := lt_of_le_of_ne hκ (Ne.symm heq)
  have hz0 : 0 < silver κ i := lt_of_lt_of_le (by positivity) hlo
  have hz1 : silver κ i < 1 := hstr hlt
  obtain ⟨ht0, ht_lt, _, hz_eq, _, hz2_eq⟩ := silver_t_param (silver κ i) hz0 hz1
  set t := (1 - silver κ i) + Real.sqrt (1 + (1 - silver κ i) ^ 2) - 1
  have ht2_lt2 : t ^ 2 < 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  show silver κ i ≤ nextSilver (silver κ i)
  rw [hz2_eq, hz_eq, div_le_div_iff₀ (by linarith : 0 < 2 * (1 + t)) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

private lemma silverY_pos_and_lt (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) :
    0 < silverY κ (i + 1) ∧
    silverY κ (i + 1) ≤ silver κ (i + 1) ∧
    (1 < κ → silverY κ (i + 1) < silver κ (i + 1)) := by
  obtain ⟨hlo, hhi, hstr⟩ := silver_bounds_aux κ hκ i
  by_cases heq : κ = 1
  · subst heq
    have h1 : silver 1 i = 1 := le_antisymm hhi (by simpa using hlo)
    simp [silverY, silver, nextSilver, h1]
  have hlt : 1 < κ := lt_of_le_of_ne hκ (Ne.symm heq)
  have hz0 : 0 < silver κ i := lt_of_lt_of_le (by positivity) hlo
  have hz1 : silver κ i < 1 := hstr hlt
  obtain ⟨ht0, ht_lt, _, _, hy_eq, hz2_eq⟩ := silver_t_param (silver κ i) hz0 hz1
  set t := (1 - silver κ i) + Real.sqrt (1 + (1 - silver κ i) ^ 2) - 1
  have ht2_lt2 : t ^ 2 < 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hy_pos : 0 < silverY κ (i + 1) := by
    show 0 < silver κ i / _; rw [hy_eq]; positivity
  have hy_lt : silverY κ (i + 1) < silver κ (i + 1) := by
    show silver κ i / _ < nextSilver (silver κ i)
    rw [hy_eq, hz2_eq, div_lt_div_iff₀ (by positivity : 0 < 2 * (1 + t) ^ 2) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  exact ⟨hy_pos, hy_lt.le, fun _ => hy_lt⟩

private lemma psi_bounds (κ t : ℝ) (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ psi κ t ∧ psi κ t ≤ (1 + κ) / 2 := by
  unfold psi
  have hd : 0 < 1 + t := by linarith
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

private lemma silverSched_len (κ : ℝ) : ∀ i : ℕ, (silverSched κ i).length = 2 ^ i
  | 0 => by simp [silverSched]
  | i + 1 => by
    have ih := silverSched_len κ i
    simp only [silverSched, List.length_append, List.length_dropLast, List.length_singleton, ih]
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [pow_succ]; omega

private lemma silverSched_mem_bounds (κ : ℝ) (hκ : 1 ≤ κ) :
    ∀ i : ℕ, ∀ α ∈ silverSched κ i, 1 ≤ α ∧ α ≤ (1 + κ) / 2
  | 0, α, hα => by
    simp only [silverSched, List.mem_singleton] at hα
    rw [hα]
    exact psi_bounds κ (1 / κ) hκ (by positivity) ((div_le_one (by linarith)).mpr hκ)
  | i + 1, α, hα => by
    have ih := silverSched_mem_bounds κ hκ i
    simp only [silverSched, List.mem_append, List.mem_singleton] at hα
    rcases hα with ((h | h) | h) | h
    · exact ih α (List.dropLast_subset _ h)
    · rw [h]
      obtain ⟨hy0, hyz, _⟩ := silverY_pos_and_lt κ hκ i
      exact psi_bounds κ (silverY κ (i + 1)) hκ hy0.le
        (le_trans hyz (silver_bounds_aux κ hκ (i + 1)).2.1)
    · exact ih α (List.dropLast_subset _ h)
    · rw [h]
      obtain ⟨hz0, hz1, _⟩ := silver_bounds_aux κ hκ (i + 1)
      exact psi_bounds κ (silver κ (i + 1)) hκ (le_trans (by positivity) hz0) hz1

private lemma part2 (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) :
    (silverSched κ i).length = 2 ^ i ∧
    1 / κ ≤ silver κ i ∧ silver κ i ≤ 1 ∧ silver κ i ≤ silver κ (i + 1) ∧
    (1 < κ → silver κ i < 1 ∧ silverY κ (i + 1) < silver κ (i + 1)) ∧
    (∀ α ∈ silverSched κ i, 1 ≤ α ∧ α ≤ (1 + κ) / 2) := by
  obtain ⟨hlo, hhi, hstr⟩ := silver_bounds_aux κ hκ i
  exact ⟨silverSched_len κ i, hlo, hhi, silver_mono κ hκ i,
    fun hlt => ⟨hstr hlt, (silverY_pos_and_lt κ hκ i).2.2 hlt⟩,
    silverSched_mem_bounds κ hκ i⟩

/-! ### Section 2: Dynamics in `h = 2z / (1 + z)`, Corollary 4.4, and Theorem 4.1 -/

private lemma h_step_acc_lo (t : ℝ) (ht0 : 0 < t) (ht_lt : t < Real.sqrt 2)
    (hD1 : 0 < 4 + 2 * t - t ^ 2) (hD2 : 0 < 4 - t ^ 2) :
    let ρ : ℝ := 1 + Real.sqrt 2
    let ν : ℝ := 3 * ρ / (2 * Real.sqrt 2)
    ρ * (2 * (2 - t ^ 2) / (4 + 2 * t - t ^ 2)) -
      ν * (2 * (2 - t ^ 2) / (4 + 2 * t - t ^ 2)) ^ 2 ≤
    2 * (2 - t ^ 2) / (4 - t ^ 2) := by
  intro ρ ν
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2_lt : t ^ 2 < 2 := by nlinarith only [ht0, ht_lt, hsq2]
  set D1 : ℝ := 4 + 2 * t - t ^ 2
  set D2 : ℝ := 4 - t ^ 2
  have hd1 : D1 ≠ 0 := hD1.ne'
  have hd2 : D2 ≠ 0 := hD2.ne'
  have hD_pos : 0 < D2 * D1 ^ 2 := by positivity
  have hdiff :
      2 * (2 - t ^ 2) / D2 - (ρ * (2 * (2 - t ^ 2) / D1) - ν * (2 * (2 - t ^ 2) / D1) ^ 2) =
      (2 - t ^ 2) * (Real.sqrt 2 - t) ^ 2 *
        ((24 - 4 * Real.sqrt 2) + 16 * Real.sqrt 2 * t + (6 + Real.sqrt 2) * t ^ 2) /
        (D2 * D1 ^ 2) := by
    dsimp only [ρ, ν]
    have h1 : 2 * (2 - t ^ 2) / D2 * (D2 * D1 ^ 2) = 2 * (2 - t ^ 2) * D1 ^ 2 := by
      field_simp [hd2]
    have h2 : (1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) * (D2 * D1 ^ 2) =
        (1 + Real.sqrt 2) * 2 * (2 - t ^ 2) * D2 * D1 := by field_simp [hd1]
    have h3 : 3 * (1 + Real.sqrt 2) / (2 * Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) ^ 2 *
        (D2 * D1 ^ 2) = 3 * (1 + Real.sqrt 2) * Real.sqrt 2 * (2 - t ^ 2) ^ 2 * D2 := by
      rw [div_pow]; field_simp [hd1, hsq2_pos.ne']
      ring_nf; rw [hsq2]; ring
    rw [eq_div_iff hD_pos.ne']
    calc (2 * (2 - t ^ 2) / D2 - ((1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) -
          3 * (1 + Real.sqrt 2) / (2 * Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) ^ 2)) * (D2 * D1 ^ 2)
        = 2 * (2 - t ^ 2) / D2 * (D2 * D1 ^ 2) -
          (1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) * (D2 * D1 ^ 2) +
          3 * (1 + Real.sqrt 2) / (2 * Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) ^ 2 * (D2 * D1 ^ 2) := by
            ring
      _ = 2 * (2 - t ^ 2) * D1 ^ 2 - (1 + Real.sqrt 2) * 2 * (2 - t ^ 2) * D2 * D1 +
          3 * (1 + Real.sqrt 2) * Real.sqrt 2 * (2 - t ^ 2) ^ 2 * D2 := by
            rw [h1, h2, h3]
      _ = (2 - t ^ 2) * (Real.sqrt 2 - t) ^ 2 *
          ((24 - 4 * Real.sqrt 2) + 16 * Real.sqrt 2 * t + (6 + Real.sqrt 2) * t ^ 2) := by
            dsimp only [D1, D2]
            have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
            ring_nf
            rw [hsq3, hsq2]
            ring
  have h24 : 0 ≤ 24 - 4 * Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [hs2]
  have hfac_nn : 0 ≤ (24 - 4 * Real.sqrt 2) + 16 * Real.sqrt 2 * t + (6 + Real.sqrt 2) * t ^ 2 :=
    add_nonneg (add_nonneg h24 (mul_nonneg (mul_nonneg (by norm_num) hsq2_pos.le) ht0.le))
      (mul_nonneg (by linarith only [hsq2_pos]) (sq_nonneg t))
  have hnn : 0 ≤ (2 - t ^ 2) * (Real.sqrt 2 - t) ^ 2 *
      ((24 - 4 * Real.sqrt 2) + 16 * Real.sqrt 2 * t + (6 + Real.sqrt 2) * t ^ 2) /
      (D2 * D1 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith only [ht2_lt]) (sq_nonneg _)) hfac_nn) hD_pos.le
  linarith only [hdiff, hnn]

private lemma h_step_bounds (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z)
    let h2 := 2 * nextSilver z / (1 + nextSilver z)
    let ρ : ℝ := 1 + Real.sqrt 2
    let ν : ℝ := 3 * ρ / (2 * Real.sqrt 2)
    0 < h ∧ h < 1 ∧ 0 < h2 ∧ h2 < 1 ∧
    (1 - h) ^ 2 - (1 - h) ^ 4 ≤ 1 - h2 ∧
    1 - h2 ≤ (1 - h) ^ 2 ∧
    ρ * h - ν * h ^ 2 ≤ h2 ∧
    h2 ≤ ρ * h := by
  intro h h2 ρ ν
  obtain ⟨ht0, ht_lt, _, hz_eq, _, hz2_eq⟩ := silver_t_param z hz0 hz1
  set t := (1 - z) + Real.sqrt (1 + (1 - z) ^ 2) - 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2_lt : t ^ 2 < 2 := by nlinarith
  have hD1 : 0 < 4 + 2 * t - t ^ 2 := by nlinarith
  have hD2 : 0 < 4 - t ^ 2 := by nlinarith
  have h1t : 0 < 1 + t := by linarith
  have h1pz : 1 + z = (4 + 2 * t - t ^ 2) / (2 * (1 + t)) := by
    rw [hz_eq]; field_simp [h1t.ne']; ring
  have h1pz2 : 1 + nextSilver z = (4 - t ^ 2) / 2 := by
    rw [hz2_eq]; ring
  have hh_eq : h = 2 * (2 - t ^ 2) / (4 + 2 * t - t ^ 2) := by
    show 2 * z / (1 + z) = _; rw [h1pz, hz_eq]
    field_simp [h1t.ne', hD1.ne']
  have hh2_eq : h2 = 2 * (2 - t ^ 2) / (4 - t ^ 2) := by
    show 2 * nextSilver z / (1 + nextSilver z) = _; rw [h1pz2, hz2_eq]
    field_simp [hD2.ne']
  have h1h_eq : 1 - h = t * (t + 2) / (4 + 2 * t - t ^ 2) := by
    rw [hh_eq]; field_simp [hD1.ne']; ring
  have h1h2_eq : 1 - h2 = t ^ 2 / (4 - t ^ 2) := by
    rw [hh2_eq]; field_simp [hD2.ne']; ring
  refine ⟨by rw [hh_eq]; positivity,
    by linarith [show 0 < 1 - h by rw [h1h_eq]; positivity],
    by rw [hh2_eq]; positivity,
    by linarith [show 0 < 1 - h2 by rw [h1h2_eq]; positivity],
    ?_, ?_, ?_, ?_⟩
  · -- sat_lo: (1-h)^2 - (1-h)^4 ≤ 1 - h2
    rw [h1h_eq, h1h2_eq]
    set D1 : ℝ := 4 + 2 * t - t ^ 2
    set D2 : ℝ := 4 - t ^ 2
    have hd1 : D1 ≠ 0 := hD1.ne'
    have hd2 : D2 ≠ 0 := hD2.ne'
    have hD_pos : 0 < D2 * D1 ^ 4 := by positivity
    have hdiff :
        t ^ 2 / D2 - ((t * (t + 2) / D1) ^ 2 - (t * (t + 2) / D1) ^ 4) =
        t ^ 5 * (64 + 128 * t + 48 * t ^ 2 - 32 * t ^ 3 - 16 * t ^ 4 + t ^ 5) / (D2 * D1 ^ 4) := by
      have h1 : t ^ 2 / D2 * (D2 * D1 ^ 4) = t ^ 2 * D1 ^ 4 := by field_simp [hd2]
      have h2 : (t * (t + 2) / D1) ^ 2 * (D2 * D1 ^ 4) = t ^ 2 * (t + 2) ^ 2 * D2 * D1 ^ 2 := by
        rw [div_pow]; field_simp [hd1]
      have h3 : (t * (t + 2) / D1) ^ 4 * (D2 * D1 ^ 4) = t ^ 4 * (t + 2) ^ 4 * D2 := by
        rw [div_pow]; field_simp [hd1]
      rw [eq_div_iff hD_pos.ne']
      calc (t ^ 2 / D2 - ((t * (t + 2) / D1) ^ 2 - (t * (t + 2) / D1) ^ 4)) * (D2 * D1 ^ 4)
          = t ^ 2 / D2 * (D2 * D1 ^ 4) - (t * (t + 2) / D1) ^ 2 * (D2 * D1 ^ 4) +
            (t * (t + 2) / D1) ^ 4 * (D2 * D1 ^ 4) := by ring
        _ = t ^ 2 * D1 ^ 4 - t ^ 2 * (t + 2) ^ 2 * D2 * D1 ^ 2 + t ^ 4 * (t + 2) ^ 4 * D2 := by
            rw [h1, h2, h3]
        _ = t ^ 5 * (64 + 128 * t + 48 * t ^ 2 - 32 * t ^ 3 - 16 * t ^ 4 + t ^ 5) := by
            dsimp only [D1, D2]; ring
    have hfac : 0 ≤ 64 + 128 * t + 48 * t ^ 2 - 32 * t ^ 3 - 16 * t ^ 4 + t ^ 5 := by
      have ht2 : t ^ 2 ≤ 2 := ht2_lt.le
      have ht4 : t ^ 4 ≤ 4 := by nlinarith
      have h1 : 0 ≤ 16 * (4 - t ^ 4) := by linarith
      have h2 : 0 ≤ 32 * t * (4 - t ^ 2) := by
        exact mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ 48 * t ^ 2 := by positivity
      have h4 : 0 ≤ t ^ 5 := by positivity
      linarith
    have hnn : 0 ≤ t ^ 5 * (64 + 128 * t + 48 * t ^ 2 - 32 * t ^ 3 - 16 * t ^ 4 + t ^ 5) /
        (D2 * D1 ^ 4) :=
      div_nonneg (mul_nonneg (pow_nonneg ht0.le 5) hfac) hD_pos.le
    linarith
  · -- sat_hi: 1 - h2 ≤ (1 - h)^2
    rw [h1h_eq, h1h2_eq]
    set D1 : ℝ := 4 + 2 * t - t ^ 2
    set D2 : ℝ := 4 - t ^ 2
    have hd1 : D1 ≠ 0 := hD1.ne'
    have hd2 : D2 ≠ 0 := hD2.ne'
    have hD_pos : 0 < D1 ^ 2 * D2 := by positivity
    have hdiff :
        (t * (t + 2) / D1) ^ 2 - t ^ 2 / D2 = 2 * t ^ 4 * (2 - t ^ 2) / (D1 ^ 2 * D2) := by
      have h1 : (t * (t + 2) / D1) ^ 2 * (D1 ^ 2 * D2) = t ^ 2 * (t + 2) ^ 2 * D2 := by
        rw [div_pow]; field_simp [hd1]
      have h2 : t ^ 2 / D2 * (D1 ^ 2 * D2) = t ^ 2 * D1 ^ 2 := by field_simp [hd2]
      rw [eq_div_iff hD_pos.ne', sub_mul, h1, h2]
      dsimp only [D1, D2]; ring
    have hnn : 0 ≤ 2 * t ^ 4 * (2 - t ^ 2) / (D1 ^ 2 * D2) :=
      div_nonneg (by positivity) hD_pos.le
    linarith
  · -- acc_lo: ρ * h - ν * h^2 ≤ h2
    rw [hh_eq, hh2_eq]
    exact h_step_acc_lo t ht0 ht_lt hD1 hD2
  · -- acc_hi: h2 ≤ ρ * h
    rw [hh_eq, hh2_eq]
    set D1 : ℝ := 4 + 2 * t - t ^ 2
    set D2 : ℝ := 4 - t ^ 2
    have hd1 : D1 ≠ 0 := hD1.ne'
    have hd2 : D2 ≠ 0 := hD2.ne'
    have hD_pos : 0 < D1 * D2 := by positivity
    have hdiff :
        ρ * (2 * (2 - t ^ 2) / D1) - 2 * (2 - t ^ 2) / D2 =
        2 * (2 - t ^ 2) * (Real.sqrt 2 - t) * (Real.sqrt 2 * t + 4) / (D1 * D2) := by
      dsimp only [ρ]
      have h1 : (1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) * (D1 * D2) =
          (1 + Real.sqrt 2) * 2 * (2 - t ^ 2) * D2 := by field_simp [hd1]
      have h2 : 2 * (2 - t ^ 2) / D2 * (D1 * D2) = 2 * (2 - t ^ 2) * D1 := by field_simp [hd2]
      rw [eq_div_iff hD_pos.ne']
      calc ((1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) - 2 * (2 - t ^ 2) / D2) * (D1 * D2)
          = (1 + Real.sqrt 2) * (2 * (2 - t ^ 2) / D1) * (D1 * D2) -
            2 * (2 - t ^ 2) / D2 * (D1 * D2) := by ring
        _ = (1 + Real.sqrt 2) * 2 * (2 - t ^ 2) * D2 - 2 * (2 - t ^ 2) * D1 := by rw [h1, h2]
        _ = 2 * (2 - t ^ 2) * (Real.sqrt 2 - t) * (Real.sqrt 2 * t + 4) := by
            dsimp only [D1, D2]; ring_nf; rw [hsq2]; ring
    have hnn : 0 ≤ 2 * (2 - t ^ 2) * (Real.sqrt 2 - t) * (Real.sqrt 2 * t + 4) / (D1 * D2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hD_pos.le
    linarith

private lemma rate_eq_one_sub_h_sq (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) :
    rate κ i = (1 - 2 * silver κ i / (1 + silver κ i)) ^ 2 := by
  have hz0 : 0 < silver κ i := lt_of_lt_of_le (by positivity) (silver_bounds_aux κ hκ i).1
  unfold rate
  congr 1
  field_simp [(show 1 + silver κ i ≠ 0 by linarith)]
  ring

private lemma part1 (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) : rate κ (i + 1) ≤ (rate κ i) ^ 2 := by
  by_cases heq : κ = 1
  · subst heq
    have h0 : ∀ j : ℕ, silver 1 j = 1 := by
      intro j; induction j with
      | zero => simp [silver]
      | succ j ih => simp [silver, nextSilver, ih]
    simp [rate, h0]
  have hlt : 1 < κ := lt_of_le_of_ne hκ (Ne.symm heq)
  obtain ⟨hlo, _, hstr⟩ := silver_bounds_aux κ hκ i
  have hz0 : 0 < silver κ i := lt_of_lt_of_le (by positivity) hlo
  have hz1 : silver κ i < 1 := hstr hlt
  obtain ⟨_, _, _, hh2_lt1, _, hsat_hi, _, _⟩ := h_step_bounds (silver κ i) hz0 hz1
  rw [rate_eq_one_sub_h_sq κ hκ i, rate_eq_one_sub_h_sq κ hκ (i + 1)]
  have hsq := pow_le_pow_left₀
    (by show 0 ≤ 1 - 2 * nextSilver (silver κ i) / (1 + nextSilver (silver κ i)); linarith)
    hsat_hi 2
  exact hsq

private lemma exp_neg_two_mul_le_one_sub (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 2 / 3) :
    Real.exp (-2 * h) ≤ 1 - h := by
  have hprod : 1 ≤ (1 - h) * Real.exp (2 * h) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => (1 - u) * Real.exp (2 * u))
        ((1 - 2 * x) * Real.exp (2 * x)) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * x)) x := by
        have := ((hasDerivAt_id x).const_mul 2).exp
        exact this.congr_deriv (by simp [mul_comm])
      have hm := h1.mul h2
      exact hm.congr_deriv (by ring)
    by_cases hhalf : h ≤ 1 / 2
    · have hmono : MonotoneOn (fun u : ℝ => (1 - u) * Real.exp (2 * u)) (Set.Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hderiv x).deriv]
        have hx' := interior_subset hx
        exact mul_nonneg (by linarith [hx'.2]) (Real.exp_pos _).le
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hh0, hhalf⟩ hh0
      simpa using this
    · push Not at hhalf
      have hanti : AntitoneOn (fun u : ℝ => (1 - u) * Real.exp (2 * u)) (Set.Icc (1 / 2) (2 / 3)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hderiv x).deriv]
        have hx' := interior_subset hx
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.1]) (Real.exp_pos _).le
      have hge := hanti ⟨hhalf.le, hh1⟩ ⟨by norm_num, le_rfl⟩ hh1
      have hend : (1 : ℝ) ≤ (1 - (2 / 3 : ℝ)) * Real.exp (2 * (2 / 3 : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        rw [show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num]
        linarith
      linarith
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-2 * h)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero,
    mul_one] at hmul
  exact hmul

private lemma part4 (κ : ℝ) (hκ : 3 ≤ κ) :
    let ρ : ℝ := 1 + Real.sqrt 2;
    let iStar : ℕ := ⌊Real.log (κ / 3) / Real.log ρ⌋₊;
    let nStar : ℕ := 2 ^ iStar;
    (∀ i : ℕ, i ≤ iStar →
      Real.exp (-8 * ρ ^ i / κ) ≤ rate κ i ∧
      rate κ i ≤ Real.exp (-ρ ^ i / κ)) ∧
    (∀ i : ℕ, iStar < i →
      Real.exp (-8 * (((2 ^ i : ℕ) : ℝ) / (nStar : ℝ))) ≤ rate κ i ∧
      rate κ i ≤ Real.exp (-(((2 ^ i : ℕ) : ℝ) / (nStar : ℝ)) / (3 * ρ))) ∧
    (∀ (ε : ℝ) (i : ℕ), 0 < ε → ε < 1 → iStar < i →
      3 * ρ * Real.log (1 / ε) ≤ ((2 ^ i : ℕ) : ℝ) / (nStar : ℝ) →
      rate κ i ≤ ε) := by
  intro ρ iStar nStar
  have hκ1 : 1 ≤ κ := by linarith only [hκ]
  have hκgt1 : 1 < κ := by linarith only [hκ]
  have hκ_pos : 0 < κ := by linarith only [hκ]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hρ_gt1 : 1 < ρ := by simp only [ρ]; linarith only [hsq2_pos]
  have hρ_pos : 0 < ρ := by linarith only [hρ_gt1]
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  have hlog_nn : 0 ≤ Real.log (κ / 3) / Real.log ρ :=
    div_nonneg (Real.log_nonneg (by linarith only [hκ])) hlogρ_pos.le
  have hρ_iStar_le : ρ ^ iStar ≤ κ / 3 := by
    have hfl : (iStar : ℝ) ≤ Real.log (κ / 3) / Real.log ρ := Nat.floor_le hlog_nn
    have hmul : (iStar : ℝ) * Real.log ρ ≤ Real.log (κ / 3) := (le_div_iff₀ hlogρ_pos).mp hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by linarith only [hκ] : 0 < κ / 3),
      show (iStar : ℝ) * Real.log ρ = Real.log (ρ ^ iStar) by rw [Real.log_pow],
      Real.exp_log (pow_pos hρ_pos iStar)] at hexp
    exact hexp
  have hρ_iStar_ge : κ / (3 * ρ) ≤ ρ ^ iStar := by
    have hfl : Real.log (κ / 3) / Real.log ρ < (iStar : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : Real.log (κ / 3) < ((iStar : ℝ) + 1) * Real.log ρ :=
      (div_lt_iff₀ hlogρ_pos).mp hfl
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by linarith only [hκ] : 0 < κ / 3),
      show ((iStar : ℝ) + 1) * Real.log ρ = Real.log (ρ ^ (iStar + 1)) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (pow_pos hρ_pos (iStar + 1)), pow_succ] at hexp
    rw [div_le_iff₀ (by positivity : 0 < 3 * ρ)]
    linarith only [hexp]
  let hseq : ℕ → ℝ := fun i => 2 * silver κ i / (1 + silver κ i)
  let ν : ℝ := 3 * ρ / (2 * Real.sqrt 2)
  have hh0_lo : 1 / κ ≤ hseq 0 := by
    show 1 / κ ≤ 2 * (1 / κ) / (1 + 1 / κ)
    rw [div_le_div_iff₀ hκ_pos (by positivity : 0 < 1 + 1 / κ)]
    have h1k : 1 + 1 / κ ≤ 2 := by linarith only [(div_le_one hκ_pos).mpr hκ1]
    have hcm := div_mul_cancel₀ (1 : ℝ) hκ_pos.ne'
    calc 1 * (1 + 1 / κ) ≤ 1 * 2 := by linarith only [h1k]
      _ = 2 * (1 / κ * κ) := by rw [hcm]; ring
      _ = 2 * (1 / κ) * κ := by ring
  have hh0_hi : hseq 0 ≤ 2 / κ := by
    show 2 * (1 / κ) / (1 + 1 / κ) ≤ 2 / κ
    rw [div_le_div_iff₀ (by positivity : 0 < 1 + 1 / κ) hκ_pos]
    have h1k : 0 ≤ 1 / κ := by positivity
    have hcm := div_mul_cancel₀ (1 : ℝ) hκ_pos.ne'
    calc 2 * (1 / κ) * κ = 2 * (1 / κ * κ) := by ring
      _ = 2 * 1 := by rw [hcm]
      _ ≤ 2 * (1 + 1 / κ) := by linarith only [h1k]
  have hup : ∀ i : ℕ, hseq i ≤ ρ ^ i * hseq 0 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hlo, _, hstr⟩ := silver_bounds_aux κ hκ1 i
      have hacc := (h_step_bounds (silver κ i) (lt_of_lt_of_le (by positivity) hlo) (hstr hκgt1)).2.2.2.2.2.2.2
      calc hseq (i + 1) ≤ ρ * hseq i := hacc
        _ ≤ ρ * (ρ ^ i * hseq 0) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (i + 1) * hseq 0 := by rw [pow_succ']; ring
  have hlo_rec : ∀ i : ℕ, ρ ^ i * hseq 0 - ν * hseq 0 ^ 2 * ρ ^ (i - 1) *
      (∑ t ∈ Finset.range i, ρ ^ t) ≤ hseq i := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hlo, _, hstr⟩ := silver_bounds_aux κ hκ1 i
      have hacc := (h_step_bounds (silver κ i) (lt_of_lt_of_le (by positivity) hlo) (hstr hκgt1)).2.2.2.2.2.2.1
      have hti := hup i
      have hhi_sq : hseq i ^ 2 ≤ (ρ ^ i * hseq 0) ^ 2 :=
        pow_le_pow_left₀ (by
          have := lt_of_lt_of_le (by positivity) hlo; show 0 ≤ 2 * silver κ i / (1 + silver κ i); positivity) hti 2
      have hν_pos : 0 < ν := by positivity
      have hacc' : ρ * hseq i - ν * hseq i ^ 2 ≤ hseq (i + 1) := hacc
      have hstep : ρ * hseq i - ν * (ρ ^ i * hseq 0) ^ 2 ≤ hseq (i + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hhi_sq hν_pos.le
        linarith only [hacc', hmul]
      cases i with
      | zero =>
        have hstep0 : ρ * hseq 0 - ν * hseq 0 ^ 2 ≤ hseq 1 := by simpa using hstep
        simpa [Finset.sum_range_one] using hstep0
      | succ j =>
        have hgeom : ρ * (ν * hseq 0 ^ 2 * ρ ^ j * ∑ t ∈ Finset.range (j + 1), ρ ^ t) +
            ν * (ρ ^ (j + 1) * hseq 0) ^ 2 =
            ν * hseq 0 ^ 2 * ρ ^ (j + 1) * ∑ t ∈ Finset.range (j + 2), ρ ^ t := by
          rw [Finset.sum_range_succ (fun t => ρ ^ t) (j + 1)]
          ring
        have hpow_eq : ρ * (ρ ^ (j + 1) * hseq 0) = ρ ^ (j + 2) * hseq 0 := by rw [pow_succ']; ring
        have ih' : ρ * (ρ ^ (j + 1) * hseq 0 - ν * hseq 0 ^ 2 * ρ ^ j *
            ∑ t ∈ Finset.range (j + 1), ρ ^ t) ≤ ρ * hseq (j + 1) :=
          mul_le_mul_of_nonneg_left ih hρ_pos.le
        simp only [Nat.add_sub_cancel] at ih ⊢
        linarith only [hstep, ih', hgeom, hpow_eq]
  have hacc_part : ∀ i : ℕ, i ≤ iStar →
      Real.exp (-8 * ρ ^ i / κ) ≤ rate κ i ∧ rate κ i ≤ Real.exp (-ρ ^ i / κ) := by
    intro i hi
    have hρi_le : ρ ^ i ≤ κ / 3 := le_trans (pow_le_pow_right₀ hρ_gt1.le hi) hρ_iStar_le
    have hρh0_le : ρ ^ i * hseq 0 ≤ 2 / 3 := by
      calc ρ ^ i * hseq 0 ≤ (κ / 3) * (2 / κ) :=
            mul_le_mul hρi_le hh0_hi (by linarith only [hh0_lo, show 0 < 1 / κ by positivity]) (by positivity)
        _ = 2 / 3 := by field_simp [hκ_pos.ne']
    have hhi_le : hseq i ≤ 2 / 3 := le_trans (hup i) hρh0_le
    have hhi_nn : 0 ≤ hseq i := by
      have := lt_of_lt_of_le (by positivity) (silver_bounds_aux κ hκ1 i).1
      show 0 ≤ 2 * silver κ i / (1 + silver κ i); positivity
    have hlo_h : ρ ^ i / (2 * κ) ≤ hseq i := by
      cases i with
      | zero =>
        simp only [pow_zero]
        have h12 : 1 / (2 * κ) ≤ 1 / κ := by
          rw [div_le_div_iff₀ (by linarith only [hκ_pos]) hκ_pos]; linarith only [hκ_pos]
        linarith only [h12, hh0_lo]
      | succ j =>
        have hgeom : ∑ t ∈ Finset.range (j + 1), ρ ^ t = (ρ ^ (j + 1) - 1) / (ρ - 1) := by
          exact geom_sum_eq hρ_gt1.ne' (j + 1)
        have hgeom_le : ∑ t ∈ Finset.range (j + 1), ρ ^ t ≤ ρ ^ (j + 1) / Real.sqrt 2 := by
          rw [hgeom, show ρ - 1 = Real.sqrt 2 by simp [ρ]]
          exact div_le_div_of_nonneg_right (by norm_num) hsq2_pos.le
        have hν_eq : ν / Real.sqrt 2 = 3 / 4 * ρ := by
          dsimp only [ν]; field_simp [hsq2_pos.ne']; rw [hsq2]; ring
        have hsub_le : ν * hseq 0 ^ 2 * ρ ^ j * ∑ t ∈ Finset.range (j + 1), ρ ^ t ≤
            (3 / 4) * (ρ ^ (j + 1) * hseq 0) ^ 2 := by
          calc ν * hseq 0 ^ 2 * ρ ^ j * ∑ t ∈ Finset.range (j + 1), ρ ^ t
              ≤ ν * hseq 0 ^ 2 * ρ ^ j * (ρ ^ (j + 1) / Real.sqrt 2) :=
                mul_le_mul_of_nonneg_left hgeom_le (by positivity)
            _ = (ν / Real.sqrt 2) * hseq 0 ^ 2 * ρ ^ j * ρ ^ (j + 1) := by ring
            _ = (3 / 4 * ρ) * hseq 0 ^ 2 * ρ ^ j * ρ ^ (j + 1) := by rw [hν_eq]
            _ = (3 / 4) * (ρ ^ (j + 1) * hseq 0) ^ 2 := by rw [pow_succ']; ring
        have hhalf : (1 / 2) * (ρ ^ (j + 1) * hseq 0) ≤ hseq (j + 1) := by
          have hl := hlo_rec (j + 1)
          simp only [Nat.add_sub_cancel] at hl
          have hnn : 0 ≤ ρ ^ (j + 1) * hseq 0 :=
            mul_nonneg (pow_nonneg hρ_pos.le _) (le_trans (by positivity) hh0_lo)
          have hsq_le : (ρ ^ (j + 1) * hseq 0) ^ 2 ≤ (2 / 3) * (ρ ^ (j + 1) * hseq 0) := by
            calc (ρ ^ (j + 1) * hseq 0) ^ 2 = (ρ ^ (j + 1) * hseq 0) * (ρ ^ (j + 1) * hseq 0) := sq _
              _ ≤ (2 / 3) * (ρ ^ (j + 1) * hseq 0) := mul_le_mul_of_nonneg_right hρh0_le hnn
          linarith only [hl, hsub_le, hsq_le]
        have hh0_ge : ρ ^ (j + 1) / κ ≤ ρ ^ (j + 1) * hseq 0 := by
          have := mul_le_mul_of_nonneg_left hh0_lo (pow_nonneg hρ_pos.le (j + 1))
          simpa [div_eq_mul_inv] using this
        calc ρ ^ (j + 1) / (2 * κ) = (1 / 2) * (ρ ^ (j + 1) / κ) := by ring
          _ ≤ (1 / 2) * (ρ ^ (j + 1) * hseq 0) := by linarith only [hh0_ge]
          _ ≤ hseq (j + 1) := hhalf
    rw [rate_eq_one_sub_h_sq κ hκ1 i]
    constructor
    · have he := exp_neg_two_mul_le_one_sub (hseq i) hhi_nn hhi_le
      calc Real.exp (-8 * ρ ^ i / κ)
          ≤ Real.exp (-4 * hseq i) := by
            apply Real.exp_le_exp.mpr
            have h1 : hseq i ≤ ρ ^ i * (2 / κ) := le_trans (hup i)
              (mul_le_mul_of_nonneg_left hh0_hi (pow_nonneg hρ_pos.le i))
            have h2 : -8 * ρ ^ i / κ = -4 * (ρ ^ i * (2 / κ)) := by ring
            linarith only [h1, h2]
        _ = (Real.exp (-2 * hseq i)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - hseq i) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
    · have he : 1 - hseq i ≤ Real.exp (-hseq i) := by
        have h1 := Real.add_one_le_exp (-hseq i); linarith only [h1]
      calc (1 - hseq i) ^ 2
          ≤ (Real.exp (-hseq i)) ^ 2 := pow_le_pow_left₀ (by linarith only [hhi_le]) he 2
        _ = Real.exp (-2 * hseq i) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-ρ ^ i / κ) := by
            apply Real.exp_le_exp.mpr
            have h2 : -ρ ^ i / κ = -2 * (ρ ^ i / (2 * κ)) := by ring
            linarith only [hlo_h, h2]
  have hsat_up_step : ∀ m : ℕ, rate κ (iStar + m) ≤ (rate κ iStar) ^ (2 ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc rate κ (iStar + (m + 1))
          = rate κ ((iStar + m) + 1) := by rw [Nat.add_assoc]
        _ ≤ (rate κ (iStar + m)) ^ 2 := part1 κ hκ1 (iStar + m)
        _ ≤ ((rate κ iStar) ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ih 2
        _ = (rate κ iStar) ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
  have hsat_lo_step : ∀ j : ℕ, iStar ≤ j → (rate κ j) ^ 2 / 64 ≤ rate κ (j + 1) := by
    intro j hj
    have hmono_rate : ∀ k : ℕ, rate κ (iStar + k) ≤ rate κ iStar := by
      intro k
      calc rate κ (iStar + k) ≤ (rate κ iStar) ^ (2 ^ k) := hsat_up_step k
        _ ≤ rate κ iStar := by
          have hr1 : rate κ iStar ≤ 1 := by
            rw [rate_eq_one_sub_h_sq κ hκ1 iStar]
            have hz := silver_bounds_aux κ hκ1 iStar
            have hz0 : 0 < silver κ iStar := lt_of_lt_of_le (by positivity) hz.1
            have h0 : 0 ≤ hseq iStar := by show 0 ≤ 2 * silver κ iStar / (1 + silver κ iStar); positivity
            have h1 : hseq iStar ≤ 1 := (div_le_one (by linarith only [hz0])).mpr (by linarith only [hz.2.1])
            nlinarith only [h0, h1]
          exact pow_le_of_le_one (sq_nonneg _) hr1 (Nat.two_pow_pos k).ne'
    have hrate_j_le : rate κ j ≤ Real.exp (-(1 / (3 * ρ))) := by
      have h1 := hmono_rate (j - iStar)
      have hadd : iStar + (j - iStar) = j := Nat.add_sub_of_le hj
      rw [hadd] at h1
      have h2 := (hacc_part iStar le_rfl).2
      have h3 : -(ρ ^ iStar / κ) ≤ -(1 / (3 * ρ)) := by
        have hdiv : 1 / (3 * ρ) ≤ ρ ^ iStar / κ := by
          rw [div_le_div_iff₀ (by positivity) hκ_pos]
          linarith only [(div_le_iff₀ (by positivity : 0 < 3 * ρ)).mp hρ_iStar_ge]
        linarith only [hdiv]
      calc rate κ j ≤ rate κ iStar := h1
        _ ≤ Real.exp (-ρ ^ iStar / κ) := h2
        _ ≤ Real.exp (-(1 / (3 * ρ))) := by
            apply Real.exp_le_exp.mpr
            rw [show -ρ ^ iStar / κ = -(ρ ^ iStar / κ) by ring]; exact h3
    have h1_sub_ge : (1 : ℝ) / 8 ≤ 1 - rate κ j := by
      have hexp_le : Real.exp (-(1 / (3 * ρ))) ≤ 7 / 8 := by
        have hρ_le : ρ ≤ 2.42 := by
          have hsq2_le : Real.sqrt 2 ≤ 1.42 := by
            rw [show (1.42 : ℝ) = Real.sqrt (1.42 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by norm_num)
          simp only [ρ]; linarith only [hsq2_le]
        have hge : (8 : ℝ) / 7 ≤ 1 + 1 / (3 * ρ) + (1 / (3 * ρ)) ^ 2 / 2 := by
          have hx_ge : (1 : ℝ) / (7.26 : ℝ) ≤ 1 / (3 * ρ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hρ_le])
          have hx2_ge : (1 / (7.26 : ℝ)) ^ 2 ≤ (1 / (3 * ρ)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hx_ge 2
          linarith only [hx_ge, hx2_ge]
        have hle_exp : 1 + 1 / (3 * ρ) + (1 / (3 * ρ)) ^ 2 / 2 ≤ Real.exp (1 / (3 * ρ)) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 1 / (3 * ρ)) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          have heq : ρ⁻¹ * 3⁻¹ = 1 / (3 * ρ) := by field_simp [hρ_pos.ne']
          rw [heq] at hsum
          linarith only [hsum]
        have h87 : (8 : ℝ) / 7 ≤ Real.exp (1 / (3 * ρ)) := le_trans hge hle_exp
        rw [Real.exp_neg]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 7) h87
        simpa using hinv
      linarith only [hrate_j_le, hexp_le]
    obtain ⟨hlo, _, hstr⟩ := silver_bounds_aux κ hκ1 j
    have hsat_lo := (h_step_bounds (silver κ j) (lt_of_lt_of_le (by positivity) hlo) (hstr hκgt1)).2.2.2.2.1
    rw [rate_eq_one_sub_h_sq κ hκ1 j, rate_eq_one_sub_h_sq κ hκ1 (j + 1)]
    have hsq_lo : ((1 - hseq j) ^ 2 - (1 - hseq j) ^ 4) ^ 2 ≤ (1 - hseq (j + 1)) ^ 2 := by
      have hnn : 0 ≤ (1 - hseq j) ^ 2 - (1 - hseq j) ^ 4 := by
        have h1 : (1 - hseq j) ^ 2 = rate κ j := (rate_eq_one_sub_h_sq κ hκ1 j).symm
        nlinarith [sq_nonneg (1 - hseq j), h1_sub_ge]
      exact pow_le_pow_left₀ hnn hsat_lo 2
    have hfact : ((1 - hseq j) ^ 2 - (1 - hseq j) ^ 4) ^ 2 =
        ((1 - hseq j) ^ 2) ^ 2 * (1 - (1 - hseq j) ^ 2) ^ 2 := by ring
    have h1r : (1 : ℝ) / 64 ≤ (1 - (1 - hseq j) ^ 2) ^ 2 := by
      rw [← rate_eq_one_sub_h_sq κ hκ1 j]
      nlinarith [h1_sub_ge]
    rw [hfact] at hsq_lo
    calc ((1 - hseq j) ^ 2) ^ 2 / 64 = ((1 - hseq j) ^ 2) ^ 2 * (1 / 64) := by ring
      _ ≤ ((1 - hseq j) ^ 2) ^ 2 * (1 - (1 - hseq j) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1r (sq_nonneg _)
      _ ≤ (1 - hseq (j + 1)) ^ 2 := hsq_lo
  have hsat_lo_unroll : ∀ m : ℕ, (rate κ iStar / 64) ^ (2 ^ m) ≤ rate κ (iStar + m) := by
    have haux : ∀ m : ℕ, (rate κ iStar / 64) ^ (2 ^ m) ≤ rate κ (iStar + m) / 64 := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero, Nat.add_zero]
        linarith only [show 0 ≤ rate κ iStar from sq_nonneg _]
      | succ m ih =>
        have hstep := hsat_lo_step (iStar + m) (by omega)
        calc (rate κ iStar / 64) ^ (2 ^ (m + 1))
            = ((rate κ iStar / 64) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≤ (rate κ (iStar + m) / 64) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) _) ih 2
          _ = ((rate κ (iStar + m)) ^ 2 / 64) / 64 := by ring
          _ ≤ rate κ (iStar + (m + 1)) / 64 := by
              rw [show iStar + (m + 1) = (iStar + m) + 1 by exact (Nat.add_assoc iStar m 1).symm]
              linarith only [hstep]
    intro m
    have := haux m
    have hnn : 0 ≤ rate κ (iStar + m) := sq_nonneg _
    linarith only [this, hnn]
  have hsat_part : ∀ i : ℕ, iStar < i →
      Real.exp (-8 * (((2 ^ i : ℕ) : ℝ) / (nStar : ℝ))) ≤ rate κ i ∧
      rate κ i ≤ Real.exp (-(((2 ^ i : ℕ) : ℝ) / (nStar : ℝ)) / (3 * ρ)) := by
    intro i hi
    set m := i - iStar
    have hi_eq : i = iStar + m := by omega
    have hratio : ((2 ^ i : ℕ) : ℝ) / (nStar : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
      rw [hi_eq, pow_add]; simp only [nStar, Nat.cast_mul]
      field_simp [(by positivity : ((2 ^ iStar : ℕ) : ℝ) ≠ 0)]
    rw [hratio, hi_eq]
    constructor
    · have hc_ge : Real.exp (-8) ≤ rate κ iStar / 64 := by
        have hacc_lo := (hacc_part iStar le_rfl).1
        have h1 : Real.exp (-8 / 3) ≤ rate κ iStar := by
          refine le_trans (Real.exp_le_exp.mpr ?_) hacc_lo
          have hdiv : ρ ^ iStar / κ ≤ 1 / 3 := by
            rw [div_le_div_iff₀ hκ_pos (by norm_num)]; linarith only [hρ_iStar_le]
          rw [show -8 * ρ ^ iStar / κ = -8 * (ρ ^ iStar / κ) by ring]
          linarith only [hdiv]
        have h64 : (64 : ℝ) ≤ Real.exp (16 / 3) := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3) 5
          norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
          linarith only [hsum]
        have hmul : Real.exp (-8) * 64 ≤ Real.exp (-8 / 3) := by
          calc Real.exp (-8) * 64 ≤ Real.exp (-8) * Real.exp (16 / 3) :=
                mul_le_mul_of_nonneg_left h64 (Real.exp_pos _).le
            _ = Real.exp (-8 / 3) := by rw [← Real.exp_add]; congr 1; norm_num
        linarith only [hmul, h1]
      calc Real.exp (-8 * ((2 ^ m : ℕ) : ℝ))
          = (Real.exp (-8)) ^ (2 ^ m) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (rate κ iStar / 64) ^ (2 ^ m) := pow_le_pow_left₀ (Real.exp_pos _).le hc_ge _
        _ ≤ rate κ (iStar + m) := hsat_lo_unroll m
    · have hr_le : rate κ iStar ≤ Real.exp (-(1 / (3 * ρ))) := by
        refine le_trans (hacc_part iStar le_rfl).2 (Real.exp_le_exp.mpr ?_)
        have hdiv : 1 / (3 * ρ) ≤ ρ ^ iStar / κ := by
          rw [div_le_div_iff₀ (by positivity) hκ_pos]
          linarith only [(div_le_iff₀ (by positivity : 0 < 3 * ρ)).mp hρ_iStar_ge]
        rw [show -ρ ^ iStar / κ = -(ρ ^ iStar / κ) by ring]
        linarith only [hdiv]
      calc rate κ (iStar + m)
          ≤ (rate κ iStar) ^ (2 ^ m) := hsat_up_step m
        _ ≤ (Real.exp (-(1 / (3 * ρ)))) ^ (2 ^ m) := pow_le_pow_left₀ (sq_nonneg _) hr_le _
        _ = Real.exp (-((2 ^ m : ℕ) : ℝ) / (3 * ρ)) := by
            rw [← Real.exp_nat_mul]
            exact congrArg Real.exp (by ring)
  refine ⟨hacc_part, hsat_part, ?_⟩
  intro ε i hε0 _hε1 hi hbig
  refine le_trans (hsat_part i hi).2 ?_
  rw [← Real.exp_log hε0]
  apply Real.exp_le_exp.mpr
  have hlog_eq : -Real.log (1 / ε) = Real.log ε := by rw [one_div, Real.log_inv, neg_neg]
  have hdiv : Real.log (1 / ε) ≤ (((2 ^ i : ℕ) : ℝ) / (nStar : ℝ)) / (3 * ρ) :=
    (le_div_iff₀ (by positivity : 0 < 3 * ρ)).mpr (by linarith only [hbig])
  rw [← hlog_eq, neg_div]
  exact neg_le_neg hdiv

/-! ### Section 3: Co-coercivity certificate, recursive gluing, and Theorem 1 -/

private noncomputable def Pok {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (x g y gy : E) : ℝ :=
  -(1 / κ) * ‖x - y‖ ^ 2 - ‖g - gy‖ ^ 2 - 2 * inner ℝ gy (x - y) + (2 / κ) * inner ℝ g (x - y)

private noncomputable def Pcoco {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (x : E) (fx : ℝ) (g : E) (y : E) (fy : ℝ) (gy : E) : ℝ :=
  2 * (1 - 1 / κ) * (fx - fy) + Pok κ x g y gy

private lemma Pcoco_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (hκ : 1 < κ) (f : E → ℝ) (g : E → E) (hcond : IsKappaConditioned κ f g)
    (x y : E) :
    0 ≤ Pcoco κ x (f x / κ) (κ⁻¹ • g x) y (f y / κ) (κ⁻¹ • g y) := by
  have hκ0 : 0 < κ := by linarith
  set m : ℝ := 1 / κ
  have hm0 : 0 < m := by positivity
  have hm1 : m < 1 := (div_lt_one hκ0).mpr hκ
  have h1m : 0 < 1 - m := by linarith
  let h : E → ℝ := fun u => f u / κ
  let gh : E → E := fun u => κ⁻¹ • g u
  have hh_cond : ∀ u v : E,
      (m / 2) * ‖v‖ ^ 2 ≤ h (u + v) - h u - inner ℝ v (gh u) ∧
      h (u + v) - h u - inner ℝ v (gh u) ≤ (1 / 2) * ‖v‖ ^ 2 := by
    intro u v
    obtain ⟨hlo, hhi⟩ := hcond u v
    have hlo' := div_le_div_of_nonneg_right hlo hκ0.le
    have hhi' := div_le_div_of_nonneg_right hhi hκ0.le
    have hinner : inner ℝ v (g u) / κ = inner ℝ v (gh u) := by
      simp [gh, div_eq_inv_mul, inner_smul_right]
    have hlhs : (f (u + v) - f u - inner ℝ v (g u)) / κ = h (u + v) - h u - inner ℝ v (gh u) := by
      simp only [h, sub_div, hinner]
    rw [hlhs] at hlo' hhi'
    constructor
    · refine le_trans ?_ hlo'; dsimp [m]; field_simp [hκ0.ne']; exact le_rfl
    · refine le_trans hhi' ?_; field_simp [hκ0.ne']; exact le_rfl
  let φ : E → ℝ := fun u => h u - h y - inner ℝ (u - y) (gh y) - (m / 2) * ‖u - y‖ ^ 2
  let gφ : E → E := fun u => gh u - gh y - m • (u - y)
  have hφ_cond : ∀ u v : E,
      0 ≤ φ (u + v) - φ u - inner ℝ v (gφ u) ∧
      φ (u + v) - φ u - inner ℝ v (gφ u) ≤ ((1 - m) / 2) * ‖v‖ ^ 2 := by
    intro u v
    obtain ⟨hlo, hhi⟩ := hh_cond u v
    have hdiff : φ (u + v) - φ u - inner ℝ v (gφ u) =
        (h (u + v) - h u - inner ℝ v (gh u)) - (m / 2) * ‖v‖ ^ 2 := by
      have hnorm : ‖(u + v) - y‖ ^ 2 = ‖u - y‖ ^ 2 + 2 * inner ℝ (u - y) v + ‖v‖ ^ 2 := by
        rw [show (u + v) - y = (u - y) + v by abel, norm_add_sq_real]
      have hin1 : inner ℝ ((u + v) - y) (gh y) = inner ℝ (u - y) (gh y) + inner ℝ v (gh y) := by
        rw [show (u + v) - y = (u - y) + v by abel, inner_add_left]
      have hin2 : inner ℝ v (gφ u) =
          inner ℝ v (gh u) - inner ℝ v (gh y) - m * inner ℝ (u - y) v := by
        simp only [gφ, inner_sub_right, inner_smul_right, real_inner_comm v (u - y)]
      simp only [φ, hnorm, hin1, hin2]
      ring
    rw [hdiff]
    constructor <;> linarith
  have hφ_y : φ y = 0 := by simp [φ]
  have hφ_x_nn : 0 ≤ φ x := by
    have := (hφ_cond y (x - y)).1
    have hgy : gφ y = 0 := by simp [gφ]
    rw [show y + (x - y) = x by abel, hφ_y, hgy] at this
    simpa using this
  let v : E := -(1 - m)⁻¹ • gφ x
  have hstep_hi := (hφ_cond x v).2
  have hstep_lo : 0 ≤ φ (x + v) := by
    have := (hφ_cond y ((x + v) - y)).1
    have hgy : gφ y = 0 := by simp [gφ]
    rw [show y + ((x + v) - y) = x + v by abel, hφ_y, hgy] at this
    simpa using this
  have hnorm_v : ‖v‖ ^ 2 = (1 - m)⁻¹ ^ 2 * ‖gφ x‖ ^ 2 := by
    simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hin_v : inner ℝ v (gφ x) = -(1 - m)⁻¹ * ‖gφ x‖ ^ 2 := by
    simp only [v, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hineq : ‖gφ x‖ ^ 2 / (2 * (1 - m)) ≤ φ x := by
    have hrhs : -inner ℝ v (gφ x) - ((1 - m) / 2) * ‖v‖ ^ 2 =
        ‖gφ x‖ ^ 2 / (2 * (1 - m)) := by
      rw [hnorm_v, hin_v]
      field_simp [h1m.ne']
      ring
    linarith
  have hmul : ‖gφ x‖ ^ 2 ≤ 2 * (1 - m) * φ x := by
    have := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 * (1 - m))
    rwa [mul_div_cancel₀ _ (by positivity : 2 * (1 - m) ≠ 0)] at this
  have hgx_sq : ‖gφ x‖ ^ 2 =
      ‖gh x - gh y‖ ^ 2 - 2 * m * inner ℝ (gh x - gh y) (x - y) + m ^ 2 * ‖x - y‖ ^ 2 := by
    simp only [gφ]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hPcoco_eq : Pcoco κ x (h x) (gh x) y (h y) (gh y) = 2 * (1 - m) * φ x - ‖gφ x‖ ^ 2 := by
    simp only [Pcoco, Pok, φ, hgx_sq, m]
    rw [inner_sub_left (gh x) (gh y) (x - y), real_inner_comm (gh y) (x - y)]
    ring
  change 0 ≤ Pcoco κ x (h x) (gh x) y (h y) (gh y)
  linarith

private lemma sum_fin_two_mul_succ {m : ℕ} (F : Fin (2 * m + 1) → ℝ) :
    ∑ a : Fin (2 * m + 1), F a =
      (∑ a : Fin m, F ⟨a.val, by omega⟩) +
      (∑ a : Fin m, F ⟨m + a.val, by omega⟩) +
      F ⟨2 * m, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  have heq : (∑ i : Fin (2 * m), F i.castSucc) =
      (∑ a : Fin m, F ⟨a.val, by omega⟩) + (∑ a : Fin m, F ⟨m + a.val, by omega⟩) := by
    let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  rw [heq]; rfl

private lemma sum_fin_two_mul_succ_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (F : Fin (2 * m + 1) → E) :
    ∑ a : Fin (2 * m + 1), F a =
      (∑ a : Fin m, F ⟨a.val, by omega⟩) +
      (∑ a : Fin m, F ⟨m + a.val, by omega⟩) +
      F ⟨2 * m, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  have heq : (∑ i : Fin (2 * m), F i.castSucc) =
      (∑ a : Fin m, F ⟨a.val, by omega⟩) + (∑ a : Fin m, F ⟨m + a.val, by omega⟩) := by
    let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  rw [heq]; rfl

private lemma sum_fin_pred_add_last {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 1 ≤ m) (F : Fin m → α) :
    ∑ a : Fin m, F a = (∑ a : Fin (m - 1), F ⟨a.val, by omega⟩) + F ⟨m - 1, by omega⟩ := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact Fin.sum_univ_castSucc F

private lemma sum_fin_pred_add_last_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (F : Fin m → E) :
    ∑ a : Fin m, F a = (∑ a : Fin (m - 1), F ⟨a.val, by omega⟩) + F ⟨m - 1, by omega⟩ := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact Fin.sum_univ_castSucc F

private lemma sum_2m_split {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 1 ≤ m)
    (F : Fin (2 * m - 1) → α) :
    ∑ a : Fin (2 * m - 1), F a =
      (∑ a : Fin (m - 1), F ⟨a.val, by omega⟩) +
      F ⟨m - 1, by omega⟩ +
      (∑ a : Fin (m - 1), F ⟨m + a.val, by omega⟩) := by
  have hsplit : 2 * m - 1 = m + (m - 1) := by omega
  let e : Fin (m + (m - 1)) ≃ Fin (2 * m - 1) := finCongr hsplit.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  rw [sum_fin_pred_add_last (m := m) hm (fun a : Fin m => F (e (Fin.castAdd (m - 1) a)))]
  rfl

private lemma glue_C_block1 (κ t z y₂ τ q axi c p lmid sn bz gz sum_sig : ℝ)
    (hd_k : κ ≠ 0) (hd_t2 : t + 2 ≠ 0) (hd_1t : 1 + t ≠ 0)
    (hd_D1 : 4 + 2 * t - t ^ 2 ≠ 0) (hd_D2 : 4 - t ^ 2 ≠ 0)
    (hz_eq : z = (2 - t ^ 2) / (2 * (1 + t)))
    (h1z : 1 - z = t * (t + 2) / (2 * (1 + t)))
    (hy2_eq' : y₂ = (2 - t ^ 2) / (2 * (1 + t) ^ 2))
    (hτ_eq : τ = t ^ 2 * (t + 2) ^ 2 / (4 + 2 * t - t ^ 2) ^ 2)
    (hq_eq : q = t ^ 2 * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) ^ 2 * (4 - t ^ 2) ^ 2))
    (haxi_eq : axi = t * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) * (4 - t ^ 2) ^ 2))
    (hc_eq : c = (4 + 2 * t - t ^ 2) ^ 2 / (4 - t ^ 2) ^ 2)
    (hp_eq : p = 2 * t ^ 2 * (1 + t) / (4 - t ^ 2) ^ 2)
    (hlmid_eq : lmid = 2 * t ^ 3 * (1 + t) * (1 + κ * ((2 - t ^ 2) / (2 * (1 + t) ^ 2))) /
      ((t + 2) * (4 - t ^ 2) ^ 2))
    (hsn_eq : sn = 2 * t * (t + 2) * (1 + t) / (4 + 2 * t - t ^ 2) ^ 2)
    (hbz_eq : bz = 4 * κ * (1 + t) * (2 - t ^ 2) / (4 + 2 * t - t ^ 2) ^ 2)
    (hgz_eq : gz = (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) /
      (4 + 2 * t - t ^ 2) ^ 2)
    (hψy : psi κ y₂ = (2 * (1 + t) ^ 2 + κ * (2 - t ^ 2)) / (t + 2) ^ 2)
    (hψz : psi κ z = (2 * (1 + t) + κ * (2 - t ^ 2)) / (4 + 2 * t - t ^ 2))
    (hss : sum_sig = sn * (κ * z - 1)) :
    (q * bz / κ + q * gz / κ - lmid / κ - p / κ - κ * y₂ * p / κ - axi * sum_sig / κ +
        2 * axi * sn * (z - 1) - q + c * τ = 0) ∧
    (q * bz + q * gz - lmid - p - κ * y₂ * p - axi * sum_sig +
        2 * axi * sn * (z - 1) * psi κ y₂ - q * psi κ z ^ 2 + c * τ * psi κ y₂ ^ 2 = 0) ∧
    (-q * bz * (2 / κ) - q * gz * 2 + lmid * 2 + p * (2 / κ) + κ * y₂ * p * 2 +
        axi * sum_sig * (2 / κ) + 2 * axi * sn * (z - 1) * (-psi κ y₂ - 1) +
        2 * q * psi κ z - 2 * c * τ * psi κ y₂ = 0) := by
  set D1 : ℝ := 4 + 2 * t - t ^ 2
  set D2 : ℝ := 4 - t ^ 2
  have haxi_sn : axi * sn = 2 * t ^ 2 * (1 + t) / D2 ^ 2 := by
    rw [haxi_eq, hsn_eq]; field_simp [hd_D1, hd_D2, hd_t2]
  have hq_bz : q * bz = 4 * κ * t ^ 2 * (1 + t) * (2 - t ^ 2) / ((t + 2) ^ 2 * D2 ^ 2) := by
    rw [hq_eq, hbz_eq]; field_simp [hd_D1, hd_D2, hd_t2]
  have hq_gz : q * gz = t ^ 2 * (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) +
      κ * (2 - t ^ 2) ^ 2) / ((t + 2) ^ 2 * D2 ^ 2) := by
    rw [hq_eq, hgz_eq]; field_simp [hd_D1, hd_D2, hd_t2]
  have haxi_ss : axi * sum_sig = 2 * t ^ 2 * (1 + t) *
      (κ * ((2 - t ^ 2) / (2 * (1 + t))) - 1) / D2 ^ 2 := by
    rw [hss, ← mul_assoc, haxi_sn, hz_eq]; ring
  have hq_τ : q * τ = t ^ 4 / D2 ^ 2 := by
    rw [hq_eq, hτ_eq]; field_simp [hd_D1, hd_D2, hd_t2]
  have hc_τ : c * τ = t ^ 2 * (t + 2) ^ 2 / D2 ^ 2 := by
    rw [hc_eq, hτ_eq]; field_simp [hd_D1, hd_D2]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc 2 axi sn, show z - 1 = -(1 - z) by ring, hq_bz, hq_gz, hlmid_eq, hp_eq,
      hy2_eq', haxi_ss, haxi_sn, h1z, hq_eq, hc_τ]
    dsimp only [D1]; field_simp [hd_k, hd_1t, hd_D2, hd_t2]; ring
  · have hq_ψz : q * psi κ z ^ 2 = t ^ 2 * (2 * (1 + t) + κ * (2 - t ^ 2)) ^ 2 /
        ((t + 2) ^ 2 * D2 ^ 2) := by
      rw [hq_eq, hψz, div_pow]; field_simp [hd_D1, hd_D2, hd_t2]
    rw [mul_assoc 2 axi sn, show z - 1 = -(1 - z) by ring, hq_bz, hq_gz, hlmid_eq, hp_eq,
      hψy, hy2_eq', haxi_ss, haxi_sn, h1z, hq_ψz, hc_τ]
    field_simp [hd_1t, hd_D2, hd_t2]; ring
  · have hq_ψz : q * psi κ z = t ^ 2 * D1 * (2 * (1 + t) + κ * (2 - t ^ 2)) /
        ((t + 2) ^ 2 * D2 ^ 2) := by
      rw [hq_eq, hψz]; field_simp [hd_D1, hd_D2, hd_t2]
    rw [neg_mul, mul_assoc 2 axi sn, mul_assoc 2 q (psi κ z), mul_assoc 2 c τ,
      show z - 1 = -(1 - z) by ring,
      hq_bz, hq_gz, hlmid_eq, hp_eq, hψy, hy2_eq', haxi_ss, haxi_sn, h1z, hq_ψz, hc_τ]
    dsimp only [D1]; field_simp [hd_k, hd_1t, hd_D2, hd_t2]; ring

private lemma glue_C_block2 (κ t z y₂ r axi c p sn bz gz bz₂ gz₂ sum_sig z₂ : ℝ)
    (hd_k : κ ≠ 0) (hd_t : t ≠ 0) (hd_t2 : t + 2 ≠ 0) (hd_1t : 1 + t ≠ 0)
    (hd_D1 : 4 + 2 * t - t ^ 2 ≠ 0) (hd_D2 : 4 - t ^ 2 ≠ 0)
    (hz_eq : z = (2 - t ^ 2) / (2 * (1 + t)))
    (h1z : 1 - z = t * (t + 2) / (2 * (1 + t)))
    (hy2_eq' : y₂ = (2 - t ^ 2) / (2 * (1 + t) ^ 2))
    (hr_eq : r = (t + 2) / (t * (1 + t)))
    (haxi_eq : axi = t * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) * (4 - t ^ 2) ^ 2))
    (hc_eq : c = (4 + 2 * t - t ^ 2) ^ 2 / (4 - t ^ 2) ^ 2)
    (hp_eq : p = 2 * t ^ 2 * (1 + t) / (4 - t ^ 2) ^ 2)
    (hsn_eq : sn = 2 * t * (t + 2) * (1 + t) / (4 + 2 * t - t ^ 2) ^ 2)
    (hbz_eq : bz = 4 * κ * (1 + t) * (2 - t ^ 2) / (4 + 2 * t - t ^ 2) ^ 2)
    (hgz_eq : gz = (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) /
      (4 + 2 * t - t ^ 2) ^ 2)
    (hbz2_eq : bz₂ = 4 * κ * (2 - t ^ 2) / (4 - t ^ 2) ^ 2)
    (hgz2_eq : gz₂ = (4 + 2 * (κ - 1) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) / (4 - t ^ 2) ^ 2)
    (hψy : psi κ y₂ = (2 * (1 + t) ^ 2 + κ * (2 - t ^ 2)) / (t + 2) ^ 2)
    (hψz : psi κ z = (2 * (1 + t) + κ * (2 - t ^ 2)) / (4 + 2 * t - t ^ 2))
    (hψz2 : psi κ z₂ = (2 + κ * (2 - t ^ 2)) / (4 - t ^ 2))
    (hss : sum_sig = sn * (κ * z - 1)) :
    (c * bz / κ + c * gz / κ - bz₂ / κ - gz₂ / κ - p / κ - κ * y₂ * p / κ -
        r * axi * sum_sig / κ + 2 * r * axi * sn * ((κ - 1) / κ) - c + 1 = 0) ∧
    (c * bz + c * gz - bz₂ - gz₂ - p - κ * y₂ * p - r * axi * sum_sig -
        c * psi κ z ^ 2 + psi κ z₂ ^ 2 = 0) ∧
    (-c * bz * (2 / κ) - c * gz * 2 + bz₂ * (2 / κ) + gz₂ * 2 + p * 2 + κ * y₂ * p * (2 / κ) +
        r * axi * sum_sig * (2 / κ) - 2 * r * axi * sn * ((κ - 1) / κ) +
        2 * c * psi κ z - 2 * psi κ z₂ = 0) ∧
    (p * (2 / κ) + κ * y₂ * p * (2 / κ) + 2 * axi * sn * ((κ - 1) / κ) +
        2 * r * axi * sn * (z - 1) = 0) ∧
    (p * (-2) + κ * y₂ * p * (-(2 / κ)) - 2 * r * axi * sn * (z - 1) = 0) ∧
    (p * (-(2 / κ)) + κ * y₂ * p * (-2) - 2 * axi * sn * ((κ - 1) / κ) -
        2 * r * axi * sn * (z - 1) * psi κ y₂ = 0) ∧
    (p * 2 + κ * y₂ * p * 2 + 2 * r * axi * sn * (z - 1) * psi κ y₂ = 0) := by
  set D1 : ℝ := 4 + 2 * t - t ^ 2
  set D2 : ℝ := 4 - t ^ 2
  have haxi_sn : axi * sn = 2 * t ^ 2 * (1 + t) / D2 ^ 2 := by
    rw [haxi_eq, hsn_eq]; field_simp [hd_D1, hd_D2, hd_t2]
  have hc_bz : c * bz = 4 * κ * (1 + t) * (2 - t ^ 2) / D2 ^ 2 := by
    rw [hc_eq, hbz_eq]; field_simp [hd_D1, hd_D2]
  have hc_gz : c * gz = (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) +
      κ * (2 - t ^ 2) ^ 2) / D2 ^ 2 := by
    rw [hc_eq, hgz_eq]; field_simp [hd_D1, hd_D2]
  have haxi_ss : axi * sum_sig = 2 * t ^ 2 * (1 + t) *
      (κ * ((2 - t ^ 2) / (2 * (1 + t))) - 1) / D2 ^ 2 := by
    rw [hss, ← mul_assoc, haxi_sn, hz_eq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc r axi sum_sig, mul_assoc (2 * r) axi sn, hc_bz, hc_gz, hbz2_eq, hgz2_eq,
      hp_eq, hy2_eq', haxi_ss, haxi_sn, hr_eq, hc_eq]
    dsimp only [D1]; field_simp [hd_k, hd_1t, hd_D2, hd_t]; ring
  · have hc_ψz : c * psi κ z ^ 2 = (2 * (1 + t) + κ * (2 - t ^ 2)) ^ 2 / D2 ^ 2 := by
      rw [hc_eq, hψz, div_pow]; field_simp [hd_D1, hd_D2]
    rw [mul_assoc r axi sum_sig, hc_bz, hc_gz, hbz2_eq, hgz2_eq, hp_eq, hy2_eq',
      haxi_ss, hr_eq, hc_ψz, hψz2]
    field_simp [hd_1t, hd_D2, hd_t]; ring
  · have hc_ψz : c * psi κ z = D1 * (2 * (1 + t) + κ * (2 - t ^ 2)) / D2 ^ 2 := by
      rw [hc_eq, hψz]; field_simp [hd_D1, hd_D2]
    rw [neg_mul, mul_assoc r axi sum_sig, mul_assoc (2 * r) axi sn, mul_assoc 2 c (psi κ z),
      hc_bz, hc_gz, hbz2_eq, hgz2_eq, hp_eq, hy2_eq', haxi_ss, haxi_sn, hr_eq, hc_ψz, hψz2]
    dsimp only [D1]; field_simp [hd_k, hd_1t, hd_D2, hd_t]; ring
  · rw [mul_assoc 2 axi sn, mul_assoc (2 * r) axi sn, show z - 1 = -(1 - z) by ring,
      hp_eq, hy2_eq', haxi_sn, hr_eq, h1z]
    field_simp [hd_k, hd_1t, hd_D2, hd_t]; ring
  · rw [mul_assoc (2 * r) axi sn, show z - 1 = -(1 - z) by ring, hp_eq, hy2_eq', haxi_sn, hr_eq, h1z]
    field_simp [hd_k, hd_1t, hd_D2, hd_t]; ring
  · rw [mul_assoc 2 axi sn, mul_assoc (2 * r) axi sn, show z - 1 = -(1 - z) by ring,
      hp_eq, hψy, hy2_eq', haxi_sn, hr_eq, h1z]
    field_simp [hd_k, hd_1t, hd_D2, hd_t, hd_t2]; ring
  · rw [mul_assoc (2 * r) axi sn, show z - 1 = -(1 - z) by ring,
      hp_eq, hψy, hy2_eq', haxi_sn, hr_eq, h1z]
    field_simp [hd_1t, hd_D2, hd_t, hd_t2]; ring

private lemma glue_flow_ids (κ t z z₂ y₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig : ℝ)
    (hd_k : κ ≠ 0) (hd_t : t ≠ 0) (hd_t2 : t + 2 ≠ 0) (hd_1t : 1 + t ≠ 0)
    (hd_D1 : 4 + 2 * t - t ^ 2 ≠ 0) (hd_D2 : 4 - t ^ 2 ≠ 0)
    (hz_eq : z = (2 - t ^ 2) / (2 * (1 + t)))
    (h1z : 1 - z = t * (t + 2) / (2 * (1 + t)))
    (hz2_eq' : z₂ = (2 - t ^ 2) / 2)
    (h1z2 : 1 - z₂ = t ^ 2 / 2)
    (hy2_eq' : y₂ = (2 - t ^ 2) / (2 * (1 + t) ^ 2))
    (hq_eq : q = t ^ 2 * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) ^ 2 * (4 - t ^ 2) ^ 2))
    (hr_eq : r = (t + 2) / (t * (1 + t)))
    (haxi_eq : axi = t * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) * (4 - t ^ 2) ^ 2))
    (hq_r : q * r = t * (4 + 2 * t - t ^ 2) ^ 2 / ((t + 2) * (1 + t) * (4 - t ^ 2) ^ 2))
    (hc_eq : c = (4 + 2 * t - t ^ 2) ^ 2 / (4 - t ^ 2) ^ 2)
    (hp_eq : p = 2 * t ^ 2 * (1 + t) / (4 - t ^ 2) ^ 2)
    (hlmid_eq : lmid = 2 * t ^ 3 * (1 + t) * (1 + κ * ((2 - t ^ 2) / (2 * (1 + t) ^ 2))) /
      ((t + 2) * (4 - t ^ 2) ^ 2))
    (hsn_eq : sn = 2 * t * (t + 2) * (1 + t) / (4 + 2 * t - t ^ 2) ^ 2)
    (hs2n_eq : s2n = 2 * t ^ 2 / (4 - t ^ 2) ^ 2)
    (hbz_eq : bz = 4 * κ * (1 + t) * (2 - t ^ 2) / (4 + 2 * t - t ^ 2) ^ 2)
    (hgz_eq : gz = (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) /
      (4 + 2 * t - t ^ 2) ^ 2)
    (hbz2_eq : bz₂ = 4 * κ * (2 - t ^ 2) / (4 - t ^ 2) ^ 2)
    (hgz2_eq : gz₂ = (4 + 2 * (κ - 1) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) / (4 - t ^ 2) ^ 2)
    (hψy : psi κ y₂ = (2 * (1 + t) ^ 2 + κ * (2 - t ^ 2)) / (t + 2) ^ 2)
    (hss : sum_sig = sn * (κ * z - 1)) :
    q * sn * (z - 1) = s2n * (z₂ - 1) ∧
    q * sn * ((κ - 1) / κ) + lmid / κ + q * r * sn * (z - 1) = 0 ∧
    -lmid - q * r * sn * (z - 1) * psi κ y₂ = 0 ∧
    q * r * sn * ((κ - 1) / κ) = s2n * ((κ - 1) / κ) ∧
    (1 + r) * q * sum_sig + lmid = s2n * (κ * z₂ - 1) ∧
    (p - q * bz + axi * sum_sig) - (κ * y₂ * p + lmid - q * gz) = 0 ∧
    (κ * y₂ * p + bz₂ - c * bz + r * axi * sum_sig) - (p + gz₂ - c * gz) = 0 ∧
    (lmid - q * gz + gz₂ - c * gz - (1 + r) * axi * sum_sig) - (-q * bz + bz₂ - c * bz) = 0 := by
  set D1 : ℝ := 4 + 2 * t - t ^ 2
  set D2 : ℝ := 4 - t ^ 2
  have hq_sn : q * sn = 2 * t ^ 3 * (1 + t) / ((t + 2) * D2 ^ 2) := by
    rw [hq_eq, hsn_eq]; field_simp [hd_D1, hd_D2, hd_t, hd_t2]
  have hqr_sn : q * r * sn = s2n := by
    rw [hq_r, hsn_eq, hs2n_eq]; field_simp [hd_1t, hd_D1, hd_D2, hd_t, hd_t2]
  have hsum_sig_eq : sum_sig = 2 * t * (t + 2) * (1 + t) *
      (κ * ((2 - t ^ 2) / (2 * (1 + t))) - 1) / D1 ^ 2 := by
    rw [hss, hsn_eq, hz_eq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq_sn, hs2n_eq, show z - 1 = -(1 - z) by ring, h1z, show z₂ - 1 = -(1 - z₂) by ring, h1z2]
    field_simp [hd_1t, hd_D2, hd_t2]
  · rw [hq_sn, hlmid_eq, hqr_sn, hs2n_eq, show z - 1 = -(1 - z) by ring, h1z]
    field_simp [hd_k, hd_1t, hd_D2, hd_t2]; ring
  · rw [hlmid_eq, hqr_sn, hs2n_eq, hψy, show z - 1 = -(1 - z) by ring, h1z]
    field_simp [hd_1t, hd_D2, hd_t2]; ring
  · rw [hqr_sn]
  · rw [hss, show (1 + r) * q * (sn * (κ * z - 1)) = (1 + r) * (q * sn) * (κ * z - 1) by ring,
      hq_sn, hr_eq, hlmid_eq, hs2n_eq, hz_eq, hz2_eq']
    field_simp [hd_1t, hd_D2, hd_t, hd_t2]; ring
  · rw [hp_eq, hq_eq, hbz_eq, hgz_eq, haxi_eq, hsum_sig_eq, hy2_eq', hlmid_eq]
    field_simp [hd_1t, hd_D1, hd_D2, hd_t, hd_t2]; ring
  · rw [hp_eq, hy2_eq', hbz2_eq, hgz2_eq, hc_eq, hbz_eq, hgz_eq, hr_eq, haxi_eq, hsum_sig_eq]
    field_simp [hd_1t, hd_D1, hd_D2, hd_t, hd_t2]; ring
  · rw [hlmid_eq, hq_eq, hgz_eq, hgz2_eq, hc_eq, hr_eq, haxi_eq, hsum_sig_eq, hbz_eq, hbz2_eq]
    field_simp [hd_1t, hd_D1, hd_D2, hd_t, hd_t2]; ring

private lemma silverCert_glue_alg (κ z : ℝ) (hκ : 1 < κ) (hz0 : 0 < z) (hz1 : z < 1)
    (ξ R y₂ z₂ τ τ₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig : ℝ)
    (hξ : ξ = 1 - z)
    (hR : R = ξ + Real.sqrt (1 + ξ ^ 2))
    (hy₂ : y₂ = z / R)
    (hz₂ : z₂ = z * R)
    (hτ : τ = ((1 - z) / (1 + z)) ^ 2)
    (hτ₂ : τ₂ = ((1 - z₂) / (1 + z₂)) ^ 2)
    (hq : q = τ₂ / τ)
    (hr : r = (1 - z) / (1 - z₂))
    (haxi : axi = q * (z₂ + z) / (z₂ - z))
    (hc : c = q * r + (1 + r) * axi)
    (hp : p = τ₂ / (1 - z) * (z₂ + z) / (z₂ - z))
    (hlmid : lmid = τ₂ / (1 - z) * (1 + κ * y₂))
    (hsn : sn = (1 - z) / (1 + z) ^ 2)
    (hs2n : s2n = (1 - z₂) / (1 + z₂) ^ 2)
    (hbz : bz = 2 * κ * z / (1 + z) ^ 2)
    (hgz : gz = (1 + (κ - 1) * z + κ * z ^ 2) / (1 + z) ^ 2)
    (hbz₂ : bz₂ = 2 * κ * z₂ / (1 + z₂) ^ 2)
    (hgz₂ : gz₂ = (1 + (κ - 1) * z₂ + κ * z₂ ^ 2) / (1 + z₂) ^ 2)
    (hss : sum_sig = sn * (κ * z - 1)) :
    0 < q ∧ 0 < r ∧ 0 < axi ∧ 0 < c ∧ 0 < p ∧ 0 < lmid ∧ 0 < bz₂ ∧ 0 < gz₂ ∧ 0 < y₂ ∧
    q * sn * (z - 1) = s2n * (z₂ - 1) ∧
    q * sn * ((κ - 1) / κ) + lmid / κ + q * r * sn * (z - 1) = 0 ∧
    -lmid - q * r * sn * (z - 1) * psi κ y₂ = 0 ∧
    q * r * sn * ((κ - 1) / κ) = s2n * ((κ - 1) / κ) ∧
    (1 + r) * q * sum_sig + lmid = s2n * (κ * z₂ - 1) ∧
    (p - q * bz + axi * sum_sig) - (κ * y₂ * p + lmid - q * gz) = 0 ∧
    (κ * y₂ * p + bz₂ - c * bz + r * axi * sum_sig) - (p + gz₂ - c * gz) = 0 ∧
    (lmid - q * gz + gz₂ - c * gz - (1 + r) * axi * sum_sig) - (-q * bz + bz₂ - c * bz) = 0 ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x₁ g₁ x₂ g₂ : E),
      let xm := x₁ - psi κ y₂ • g₁
      let xmp := x₁ - psi κ z • g₁
      let xn := x₂ - psi κ z₂ • g₂
      let xnp := x₂ - psi κ z • g₂
      let vec := sn • ((z - 1) • xm + ((κ - 1) / κ) • x₂);
      -q * (bz * Pok κ x₁ g₁ 0 0 + gz * Pok κ 0 0 x₁ g₁) -
      c * (bz * Pok κ x₂ g₂ 0 0 + gz * Pok κ 0 0 x₂ g₂) +
      bz₂ * Pok κ x₂ g₂ 0 0 + gz₂ * Pok κ 0 0 x₂ g₂ +
      lmid * Pok κ 0 0 x₁ g₁ +
      p * Pok κ x₁ g₁ x₂ g₂ +
      κ * y₂ * p * Pok κ x₂ g₂ x₁ g₁ +
      axi * (sum_sig * (-(1 / κ) * ‖x₁‖ ^ 2 - ‖g₁‖ ^ 2 + (2 / κ) * inner ℝ g₁ x₁ +
                        r * (-(1 / κ) * ‖x₂‖ ^ 2 - ‖g₂‖ ^ 2 + (2 / κ) * inner ℝ g₂ x₂)) +
             2 * inner ℝ (x₁ - g₁) vec + 2 * r * inner ℝ (x₂ - g₂) vec) =
      q * ‖xmp‖ ^ 2 - c * τ * ‖xm‖ ^ 2 + c * ‖xnp‖ ^ 2 - ‖xn‖ ^ 2) := by
  obtain ⟨ht0, ht_lt, hR_eq, hz_eq, hy_eq, hz2_eq⟩ := silver_t_param z hz0 hz1
  dsimp only [nextSilver] at hz2_eq
  rw [← hξ] at hR_eq hy_eq hz2_eq ht0 ht_lt hz_eq
  rw [← hR] at hR_eq hy_eq hz2_eq ht0 ht_lt hz_eq
  set t := R - 1
  set D1 : ℝ := 4 + 2 * t - t ^ 2
  set D2 : ℝ := 4 - t ^ 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht2_lt : t ^ 2 < 2 := by nlinarith only [ht0, ht_lt, hsq2]
  have h2t2 : 0 < 2 - t ^ 2 := by linarith only [ht2_lt]
  have h1t : 0 < 1 + t := by linarith only [ht0]
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hz2_eq' : z₂ = (2 - t ^ 2) / 2 := by rw [hz₂, hz2_eq]
  have hy2_eq' : y₂ = (2 - t ^ 2) / (2 * (1 + t) ^ 2) := by rw [hy₂, hy_eq]
  have h1z : 1 - z = t * (t + 2) / (2 * (1 + t)) := by rw [hz_eq]; field_simp [h1t.ne']; ring
  have h1z2 : 1 - z₂ = t ^ 2 / 2 := by rw [hz2_eq']; ring
  have h1pz : 1 + z = D1 / (2 * (1 + t)) := by rw [hz_eq]; dsimp only [D1]; field_simp [h1t.ne']; ring
  have h1pz2 : 1 + z₂ = D2 / 2 := by rw [hz2_eq']; dsimp only [D2]; ring
  have h1py2 : 1 + y₂ = (t + 2) ^ 2 / (2 * (1 + t) ^ 2) := by
    rw [hy2_eq']; field_simp [h1t.ne']; ring
  have hD1 : 0 < D1 := by dsimp only [D1]; nlinarith only [ht0, ht2_lt]
  have hD2 : 0 < D2 := by dsimp only [D2]; nlinarith only [ht2_lt]
  have hd_t : t ≠ 0 := ht0.ne'
  have hd_t2 : t + 2 ≠ 0 := by linarith only [ht0]
  have hd_1t : 1 + t ≠ 0 := h1t.ne'
  have hd_D1 : D1 ≠ 0 := hD1.ne'
  have hd_D2 : D2 ≠ 0 := hD2.ne'
  have hd_k : κ ≠ 0 := hκ0.ne'
  have hz2_sub : z₂ - z = t * (2 - t ^ 2) / (2 * (1 + t)) := by
    rw [hz2_eq', hz_eq]; field_simp [hd_1t]; ring
  have hz2_add : z₂ + z = (t + 2) * (2 - t ^ 2) / (2 * (1 + t)) := by
    rw [hz2_eq', hz_eq]; field_simp [hd_1t]; ring
  have hrat_z : (z₂ + z) / (z₂ - z) = (t + 2) / t := by
    rw [hz2_add, hz2_sub]; field_simp [hd_1t, h2t2.ne', hd_t]
  have hτ_eq : τ = t ^ 2 * (t + 2) ^ 2 / D1 ^ 2 := by
    rw [hτ, h1z, h1pz]; field_simp [hd_1t, hd_D1]
  have hτ2_eq : τ₂ = t ^ 4 / D2 ^ 2 := by
    rw [hτ₂, h1z2, h1pz2]; field_simp [hd_D2]
  have hq_eq : q = t ^ 2 * D1 ^ 2 / ((t + 2) ^ 2 * D2 ^ 2) := by
    rw [hq, hτ2_eq, hτ_eq]; field_simp [hd_D1, hd_D2, hd_t, hd_t2]
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hr_eq : r = (t + 2) / (t * (1 + t)) := by
    rw [hr, h1z, h1z2]; field_simp [hd_1t, hd_t]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have haxi_eq : axi = t * D1 ^ 2 / ((t + 2) * D2 ^ 2) := by
    rw [haxi, mul_div_assoc, hq_eq, hrat_z]; field_simp [hd_D2, hd_t, hd_t2]
  have haxi_pos : 0 < axi := by rw [haxi_eq]; positivity
  have hq_r : q * r = t * D1 ^ 2 / ((t + 2) * (1 + t) * D2 ^ 2) := by
    rw [hq_eq, hr_eq]; field_simp [hd_1t, hd_D2, hd_t, hd_t2]
  have hc_eq : c = D1 ^ 2 / D2 ^ 2 := by
    rw [hc, hq_r, hr_eq, haxi_eq]; field_simp [hd_1t, hd_D2, hd_t, hd_t2]; ring
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hτ2_1z : τ₂ / (1 - z) = 2 * t ^ 3 * (1 + t) / ((t + 2) * D2 ^ 2) := by
    rw [hτ2_eq, h1z]; field_simp [hd_1t, hd_D2, hd_t, hd_t2]
  have hp_eq : p = 2 * t ^ 2 * (1 + t) / D2 ^ 2 := by
    rw [hp, mul_div_assoc, hτ2_1z, hrat_z]; field_simp [hd_D2, hd_t, hd_t2]
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hy2_pos : 0 < y₂ := by rw [hy2_eq']; positivity
  have hlmid_eq : lmid = 2 * t ^ 3 * (1 + t) * (1 + κ * ((2 - t ^ 2) / (2 * (1 + t) ^ 2))) /
      ((t + 2) * D2 ^ 2) := by
    rw [hlmid, hτ2_1z, hy2_eq']; ring
  have hlmid_pos : 0 < lmid := by rw [hlmid_eq]; positivity
  have hsn_eq : sn = 2 * t * (t + 2) * (1 + t) / D1 ^ 2 := by
    rw [hsn, h1z, h1pz]; field_simp [hd_1t, hd_D1]
  have hs2n_eq : s2n = 2 * t ^ 2 / D2 ^ 2 := by
    rw [hs2n, h1z2, h1pz2]; field_simp [hd_D2]
  have hbz_eq : bz = 4 * κ * (1 + t) * (2 - t ^ 2) / D1 ^ 2 := by
    rw [hbz, h1pz, hz_eq]; field_simp [hd_1t, hd_D1]; ring
  have hgz_eq : gz = (4 * (1 + t) ^ 2 + 2 * (κ - 1) * (1 + t) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) /
      D1 ^ 2 := by
    rw [hgz, h1pz, hz_eq]; field_simp [hd_1t, hd_D1]; ring
  have hbz2_eq : bz₂ = 4 * κ * (2 - t ^ 2) / D2 ^ 2 := by
    rw [hbz₂, h1pz2, hz2_eq']; field_simp [hd_D2]; ring
  have hgz2_eq : gz₂ = (4 + 2 * (κ - 1) * (2 - t ^ 2) + κ * (2 - t ^ 2) ^ 2) / D2 ^ 2 := by
    rw [hgz₂, h1pz2, hz2_eq']; field_simp [hd_D2]; ring
  have hbz2_pos : 0 < bz₂ := by rw [hbz2_eq]; positivity
  have hgz2_pos : 0 < gz₂ := by
    rw [hgz2_eq]; refine div_pos ?_ (by positivity)
    have hpos1 : 0 ≤ 2 * (κ - 1) * (2 - t ^ 2) := mul_nonneg (by linarith only [hκ]) h2t2.le
    have hpos2 : 0 ≤ κ * (2 - t ^ 2) ^ 2 := by positivity
    linarith only [hpos1, hpos2]
  have hψy : psi κ y₂ = (2 * (1 + t) ^ 2 + κ * (2 - t ^ 2)) / (t + 2) ^ 2 := by
    dsimp only [psi]; rw [h1py2, hy2_eq']; field_simp [hd_1t, hd_t2]
  have hψz : psi κ z = (2 * (1 + t) + κ * (2 - t ^ 2)) / D1 := by
    dsimp only [psi]; rw [h1pz, hz_eq]; field_simp [hd_1t, hd_D1]
  have hψz2 : psi κ z₂ = (2 + κ * (2 - t ^ 2)) / D2 := by
    dsimp only [psi]; rw [h1pz2, hz2_eq']; field_simp [hd_D2]
  obtain ⟨hv1, hv2, hv3, hv4, hsum, hfm1, hfn1, hfn⟩ :=
    glue_flow_ids κ t z z₂ y₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig
      hd_k hd_t hd_t2 hd_1t hd_D1 hd_D2 hz_eq h1z hz2_eq' h1z2 hy2_eq'
      hq_eq hr_eq haxi_eq hq_r hc_eq hp_eq hlmid_eq hsn_eq hs2n_eq hbz_eq hgz_eq hbz2_eq hgz2_eq hψy hss
  refine ⟨hq_pos, hr_pos, haxi_pos, hc_pos, hp_pos, hlmid_pos, hbz2_pos, hgz2_pos, hy2_pos,
    hv1, hv2, hv3, hv4, hsum, hfm1, hfn1, hfn, ?_⟩
  intro E _ _ x₁ g₁ x₂ g₂ xm xmp xn xnp vec
  simp only [Pok, xm, xmp, xn, xnp, vec, sub_zero, zero_sub, norm_neg,
    inner_zero_left, inner_neg_right,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_left, inner_sub_right, inner_add_right, inner_smul_right]
  have hi1 : inner ℝ g₁ x₁ = inner ℝ x₁ g₁ := real_inner_comm x₁ g₁
  have hi2 : inner ℝ g₂ x₂ = inner ℝ x₂ g₂ := real_inner_comm x₂ g₂
  have hi3 : inner ℝ x₂ x₁ = inner ℝ x₁ x₂ := real_inner_comm x₁ x₂
  have hi4 : inner ℝ g₂ x₁ = inner ℝ x₁ g₂ := real_inner_comm x₁ g₂
  have hi5 : inner ℝ g₁ x₂ = inner ℝ x₂ g₁ := real_inner_comm x₂ g₁
  have hi6 : inner ℝ g₂ g₁ = inner ℝ g₁ g₂ := real_inner_comm g₁ g₂
  simp only [hi1, hi2, hi3, hi4, hi5, hi6, real_inner_self_eq_norm_sq]
  obtain ⟨C_x1, C_g1, C_x1g1⟩ := glue_C_block1 κ t z y₂ τ q axi c p lmid sn bz gz sum_sig
    hd_k hd_t2 hd_1t hd_D1 hd_D2 hz_eq h1z hy2_eq' hτ_eq hq_eq haxi_eq hc_eq hp_eq hlmid_eq
    hsn_eq hbz_eq hgz_eq hψy hψz hss
  obtain ⟨C_x2, C_g2, C_x2g2, C_x1x2, C_x1g2, C_g1x2, C_g1g2⟩ :=
    glue_C_block2 κ t z y₂ r axi c p sn bz gz bz₂ gz₂ sum_sig z₂
      hd_k hd_t hd_t2 hd_1t hd_D1 hd_D2 hz_eq h1z hy2_eq' hr_eq haxi_eq hc_eq hp_eq
      hsn_eq hbz_eq hgz_eq hbz2_eq hgz2_eq hψy hψz hψz2 hss
  linear_combination
    C_x1 * ‖x₁‖ ^ 2 + C_g1 * ‖g₁‖ ^ 2 + C_x1g1 * inner ℝ x₁ g₁ +
    C_x2 * ‖x₂‖ ^ 2 + C_g2 * ‖g₂‖ ^ 2 + C_x2g2 * inner ℝ x₂ g₂ +
    C_x1x2 * inner ℝ x₁ x₂ + C_x1g2 * inner ℝ x₁ g₂ +
    C_g1x2 * inner ℝ x₂ g₁ + C_g1g2 * inner ℝ g₁ g₂

private lemma silverSched_last (κ : ℝ) :
    ∀ i : ℕ, (silverSched κ i).getD (2 ^ i - 1) 0 = psi κ (silver κ i)
  | 0 => by simp [silverSched, silver]
  | i + 1 => by
    have hlen : (silverSched κ i).dropLast.length = 2 ^ i - 1 := by
      rw [List.length_dropLast, silverSched_len]
    simp only [silverSched, List.append_assoc]
    have hidx : 2 ^ (i + 1) - 1 =
        (silverSched κ i).dropLast.length + 1 + (silverSched κ i).dropLast.length := by
      rw [hlen, pow_succ]; have := @Nat.one_le_two_pow i; omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [show (silverSched κ i).dropLast.length + 1 + (silverSched κ i).dropLast.length -
      (silverSched κ i).dropLast.length = 1 + (silverSched κ i).dropLast.length by omega]
    rw [show 1 + (silverSched κ i).dropLast.length = (silverSched κ i).dropLast.length + 1 by omega]
    simp

private lemma silverSched_getD_succ_left (κ : ℝ) (i t : ℕ) (ht : t < 2 ^ i - 1) :
    (silverSched κ (i + 1)).getD t 0 = (silverSched κ i).getD t 0 := by
  have hlen : (silverSched κ i).dropLast.length = 2 ^ i - 1 := by
    rw [List.length_dropLast, silverSched_len]
  simp only [silverSched, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]
  have heq : (silverSched κ i).dropLast[t]? = (silverSched κ i)[t]? := by
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by rw [silverSched_len]; exact ht)]
  rw [heq]

private lemma silverSched_getD_succ_mid (κ : ℝ) (i : ℕ) :
    (silverSched κ (i + 1)).getD (2 ^ i - 1) 0 = psi κ (silverY κ (i + 1)) := by
  have hlen : (silverSched κ i).dropLast.length = 2 ^ i - 1 := by
    rw [List.length_dropLast, silverSched_len]
  simp only [silverSched, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private lemma silverSched_getD_succ_right (κ : ℝ) (i t : ℕ) (ht : t < 2 ^ i - 1) :
    (silverSched κ (i + 1)).getD (2 ^ i + t) 0 = (silverSched κ i).getD t 0 := by
  have hlen : (silverSched κ i).dropLast.length = 2 ^ i - 1 := by
    rw [List.length_dropLast, silverSched_len]
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [silverSched, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  rw [show 2 ^ i + t - (silverSched κ i).dropLast.length = t + 1 by omega]
  simp only [List.singleton_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by omega)]
  have heq : (silverSched κ i).dropLast[t]? = (silverSched κ i)[t]? := by
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by rw [silverSched_len]; exact ht)]
  rw [heq]

universe u in
private structure IsSilverCert (κ : ℝ) (i : ℕ) where
  lam : Fin (2 ^ i + 1) → Fin (2 ^ i + 1) → ℝ
  nonneg : ∀ a b, 0 ≤ lam a b
  flow : ∀ a, ∑ b, lam a b = ∑ b, lam b a
  col_zero : ∀ a : Fin (2 ^ i + 1), a.val < 2 ^ i - 1 → lam a ⟨2 ^ i, by omega⟩ = 0
  last_last : lam ⟨2 ^ i, by omega⟩ ⟨2 ^ i, by omega⟩ = 0
  last_col : lam ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩ ⟨2 ^ i, by omega⟩ =
    2 * κ * silver κ i / (1 + silver κ i) ^ 2
  last_row : lam ⟨2 ^ i, by omega⟩ ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩ =
    (1 + (κ - 1) * silver κ i + κ * silver κ i ^ 2) / (1 + silver κ i) ^ 2
  row_sum : ∑ a : Fin (2 ^ i - 1), lam ⟨2 ^ i, by omega⟩ ⟨a.val, by omega⟩ =
    ((1 - silver κ i) / (1 + silver κ i) ^ 2) * (κ * silver κ i - 1)
  vec_inv : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x g : Fin (2 ^ i) → E),
      (∀ t : ℕ, (ht : t + 1 < 2 ^ i) →
        x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g ⟨t, by omega⟩) →
      ∑ a : Fin (2 ^ i - 1),
        lam ⟨2 ^ i, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
      ((1 - silver κ i) / (1 + silver κ i) ^ 2) •
        ((silver κ i - 1) • x ⟨0, by have := @Nat.one_le_two_pow i; omega⟩ +
         ((κ - 1) / κ) • x ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩)
  quad_eq : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x g : Fin (2 ^ i) → E),
      (∀ t : ℕ, (ht : t + 1 < 2 ^ i) →
        x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g ⟨t, by omega⟩) →
      let xn := x ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩ -
                (silverSched κ i).getD (2 ^ i - 1) 0 • g ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩
      let xext : Fin (2 ^ i + 1) → E := fun a => if h : a.val < 2 ^ i then x ⟨a.val, h⟩ else 0
      let gext : Fin (2 ^ i + 1) → E := fun a => if h : a.val < 2 ^ i then g ⟨a.val, h⟩ else 0
      rate κ i * ‖x ⟨0, by have := @Nat.one_le_two_pow i; omega⟩‖ ^ 2 - ‖xn‖ ^ 2 =
        ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1), lam a b * Pok κ (xext a) (gext a) (xext b) (gext b)

private noncomputable def silverCert_zero (κ : ℝ) (hκ : 1 < κ) : IsSilverCert κ 0 := by
  have hκ0 : 0 < κ := by linarith
  let w : ℝ := 2 / (1 + 1 / κ) ^ 2
  have hw_nn : 0 ≤ w := by positivity
  let lam : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 0 else w
  refine ⟨lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; dsimp [lam]; split_ifs <;> linarith
  · intro a; fin_cases a <;> simp [lam, Fin.sum_univ_two]
  · intro a ha; simp at ha
  · simp [lam]
  · simp only [silver, lam, w]; norm_num; field_simp [hκ0.ne']
  · simp only [silver, lam, w]; norm_num; field_simp [hκ0.ne']; ring
  · simp only [silver]; field_simp [hκ0.ne']; ring
  · intro E _ _ x g _
    simp only [silver]
    rw [show (∑ a : Fin (2 ^ 0 - 1),
        lam ⟨2 ^ 0, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩)) = 0
        from Finset.sum_eq_zero fun a _ => Fin.elim0 a]
    have h0 : (⟨2 ^ 0 - 1, by omega⟩ : Fin (2 ^ 0)) = ⟨0, by omega⟩ := rfl
    rw [h0, ← add_smul]
    have hzero : (1 / κ - 1) + (κ - 1) / κ = 0 := by field_simp [hκ0.ne']; ring
    rw [hzero, zero_smul, smul_zero]
  · intro E _ _ x g _
    dsimp only
    have hsum2 : ∀ F : Fin (2 ^ 0 + 1) → ℝ, (∑ a, F a) = F 0 + F 1 := fun F => by
      have hu : (Finset.univ : Finset (Fin (2 ^ 0 + 1))) = {0, 1} := by ext i; fin_cases i <;> simp
      rw [hu, Finset.sum_pair (by decide)]
    rw [hsum2, hsum2, hsum2]
    simp only [silver, silverSched_last, rate, psi, lam, Pok, ↓reduceIte, zero_mul, zero_add, add_zero,
      show ¬(0 : Fin 2) = 1 by decide, show ¬(1 : Fin 2) = 0 by decide]
    have h0lt : (0 : Fin 2).val < 2 ^ 0 := by decide
    have h1lt : ¬(1 : Fin 2).val < 2 ^ 0 := by decide
    simp only [h0lt, h1lt, ↓reduceDIte, sub_zero, zero_sub, norm_neg, inner_zero_left,
      inner_neg_right, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right]
    simp only [show (0 : Fin 2).val = 0 from rfl]
    have hi0 : inner ℝ (g ⟨0, by omega⟩) (x ⟨0, by omega⟩) =
        inner ℝ (x ⟨0, by omega⟩) (g ⟨0, by omega⟩) := real_inner_comm _ _
    rw [hi0]
    dsimp only [w]
    have hpsi_val : (1 + κ * (1 / κ)) / (1 + 1 / κ) = 2 / (1 + 1 / κ) := by field_simp [hκ0.ne']; ring
    have hd : 1 + 1 / κ ≠ 0 := by positivity
    rw [show (⟨2 ^ 0 - 1, _⟩ : Fin (2 ^ 0)) = ⟨0, by omega⟩ by rfl, hpsi_val]
    have hcx : ((1 - 1 / κ) / (1 + 1 / κ)) ^ 2 - 1 + 2 / (1 + 1 / κ) ^ 2 * (2 / κ) = 0 := by
      field_simp [hd, hκ0.ne']; ring
    have hcg : -(2 / (1 + 1 / κ)) ^ 2 + 2 / (1 + 1 / κ) ^ 2 * 2 = 0 := by
      field_simp [hd]; ring
    have hcxg : 2 * (2 / (1 + 1 / κ)) - 2 / (1 + 1 / κ) ^ 2 * (2 + 2 / κ) = 0 := by
      field_simp [hd, hκ0.ne']; ring
    linear_combination hcx * ‖x ⟨0, by omega⟩‖ ^ 2 + hcg * ‖g ⟨0, by omega⟩‖ ^ 2 +
      hcxg * inner ℝ (x ⟨0, by omega⟩) (g ⟨0, by omega⟩)

private lemma glue_delta_flow (m : ℕ) (hm : 1 ≤ m)
    (κ y₂ q r axi c p lmid bz gz bz₂ gz₂ sum_sig : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (delta : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hdef : ∀ a b, delta a b =
      (if a.val = m - 1 ∧ b.val = 2 * m - 1 then p else 0) +
      (if a.val = 2 * m - 1 ∧ b.val = m - 1 then κ * y₂ * p else 0) +
      (if a.val = m - 1 ∧ b.val = 2 * m then -q * bz else 0) +
      (if a.val = 2 * m ∧ b.val = m - 1 then lmid - q * gz else 0) +
      (if a.val = 2 * m - 1 ∧ b.val = 2 * m then bz₂ - c * bz else 0) +
      (if a.val = 2 * m ∧ b.val = 2 * m - 1 then gz₂ - c * gz else 0) +
      (if a.val = m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
      (if a.val = 2 * m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then r * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
      (if a.val = 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0))
    (hsum_mid : ∑ b : Fin m, (if m ≤ m + b.val ∧ m + b.val < 2 * m - 1
        then σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ else 0) = sum_sig)
    (hfm1 : (p - q * bz + axi * sum_sig) - (κ * y₂ * p + lmid - q * gz) = 0)
    (hfn1 : (κ * y₂ * p + bz₂ - c * bz + r * axi * sum_sig) - (p + gz₂ - c * gz) = 0)
    (hfn : (lmid - q * gz + gz₂ - c * gz - (1 + r) * axi * sum_sig) -
        (-q * bz + bz₂ - c * bz) = 0) :
    ∀ a, ∑ b, delta a b = ∑ b, delta b a := by
  intro a
  by_cases h1 : a.val = m - 1
  · have hrow : ∑ b, delta a b = p - q * bz + axi * sum_sig := by
      rw [sum_fin_two_mul_succ]
      have hs1 : ∑ b : Fin m, delta a ⟨b.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun b _ => by
          rw [hdef]
          simp [h1, show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega,
            show ¬(m ≤ b.val) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
            show ¬(m - 1 = 2 * m) by omega]
      have hs2 : ∑ b : Fin m, delta a ⟨m + b.val, by omega⟩ = p + axi * sum_sig := by
        rw [← hsum_mid, Finset.mul_sum]
        have : ∀ b : Fin m, delta a ⟨m + b.val, by omega⟩ =
            (if m + b.val = 2 * m - 1 then p else 0) +
            axi * (if m ≤ m + b.val ∧ m + b.val < 2 * m - 1 then σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ else 0) := by
          intro b; rw [hdef]
          simp [h1, show ¬(m + b.val = m - 1) by omega,
            show ¬(m + b.val = 2 * m) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
            show ¬(m - 1 = 2 * m) by omega]
        simp only [this, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · simp [show m + (m - 1) = 2 * m - 1 by omega]
        · intro b _ hb; simp [show ¬(m + b.val = 2 * m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; omega)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs3 : delta a ⟨2 * m, by omega⟩ = -q * bz := by
        rw [hdef]
        simp [h1, show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
          show ¬(2 * m < 2 * m - 1) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m) by omega]
      rw [hs1, hs2, hs3]; ring
    have hcol : ∑ b, delta b a = κ * y₂ * p + lmid - q * gz := by
      rw [sum_fin_two_mul_succ]
      have hs1 : ∑ b : Fin m, delta ⟨b.val, by omega⟩ a = 0 :=
        Finset.sum_eq_zero fun b _ => by
          rw [hdef]
          simp [h1, show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega,
            show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
            show ¬(m ≤ m - 1) by omega]
      have hs2 : ∑ b : Fin m, delta ⟨m + b.val, by omega⟩ a = κ * y₂ * p := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [hdef]
          simp [h1, show m + (m - 1) = 2 * m - 1 by omega,
            show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
            show ¬(m - 1 = 2 * m) by omega, show ¬(m ≤ m - 1) by omega]
        · intro b _ hb; rw [hdef]
          simp [h1, show ¬(m + b.val = m - 1) by omega,
            show ¬(m + b.val = 2 * m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; omega),
            show ¬(m + b.val = 2 * m) by omega, show ¬(m - 1 = 2 * m) by omega,
            show ¬(m ≤ m - 1) by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs3 : delta ⟨2 * m, by omega⟩ a = lmid - q * gz := by
        rw [hdef]
        simp [h1, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
          show ¬(m ≤ m - 1) by omega]
      rw [hs1, hs2, hs3]; ring
    rw [hrow, hcol]; linarith only [hfm1]
  · by_cases h2 : a.val = 2 * m - 1
    · have hrow : ∑ b, delta a b = κ * y₂ * p + bz₂ - c * bz + r * axi * sum_sig := by
        rw [sum_fin_two_mul_succ]
        have hs1 : ∑ b : Fin m, delta a ⟨b.val, by omega⟩ = κ * y₂ * p := by
          rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · rw [hdef]
            simp [h2, show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
              show ¬(m - 1 = 2 * m) by omega, show ¬(m ≤ m - 1) by omega]
          · intro b _ hb; rw [hdef]
            simp [h2, show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext h,
              show ¬(b.val = 2 * m) by omega,
              show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
              show ¬(m ≤ b.val) by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ b : Fin m, delta a ⟨m + b.val, by omega⟩ = r * axi * sum_sig := by
          rw [← hsum_mid, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hdef]
          simp [h2, show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
            show ¬(m + b.val = m - 1) by omega, show ¬(m + b.val = 2 * m) by omega]
        have hs3 : delta a ⟨2 * m, by omega⟩ = bz₂ - c * bz := by
          rw [hdef]
          simp [h2, show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
            show ¬(2 * m = m - 1) by omega, show ¬(2 * m < 2 * m - 1) by omega]
        rw [hs1, hs2, hs3]; ring
      have hcol : ∑ b, delta b a = p + gz₂ - c * gz := by
        rw [sum_fin_two_mul_succ]
        have hs1 : ∑ b : Fin m, delta ⟨b.val, by omega⟩ a = p := by
          rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · rw [hdef]
            simp [h2, show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
              show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega]
          · intro b _ hb; rw [hdef]
            simp [h2, show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext h,
              show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ b : Fin m, delta ⟨m + b.val, by omega⟩ a = 0 :=
          Finset.sum_eq_zero fun b _ => by
            rw [hdef]
            simp [h2, show ¬(m + b.val = m - 1) by omega,
              show ¬(m + b.val = 2 * m) by omega, show ¬(2 * m - 1 = m - 1) by omega,
              show ¬(2 * m - 1 = 2 * m) by omega]
        have hs3 : delta ⟨2 * m, by omega⟩ a = gz₂ - c * gz := by
          rw [hdef]
          simp [h2, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
            show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega]
        rw [hs1, hs2, hs3]; ring
      rw [hrow, hcol]; linarith only [hfn1]
    · by_cases h3 : a.val = 2 * m
      · have hrow : ∑ b, delta a b = lmid - q * gz + gz₂ - c * gz - (1 + r) * axi * sum_sig := by
          rw [sum_fin_two_mul_succ]
          have hs1 : ∑ b : Fin m, delta a ⟨b.val, by omega⟩ = lmid - q * gz := by
            rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · rw [hdef]
              simp [h3, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
                show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m ≤ m - 1) by omega]
            · intro b _ hb; rw [hdef]
              simp [h3, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
                show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext h,
                show ¬(b.val = 2 * m - 1) by omega, show ¬(m ≤ b.val) by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : ∑ b : Fin m, delta a ⟨m + b.val, by omega⟩ =
              (gz₂ - c * gz) - (1 + r) * axi * sum_sig := by
            rw [← hsum_mid, Finset.mul_sum]
            have : ∀ b : Fin m, delta a ⟨m + b.val, by omega⟩ =
                (if m + b.val = 2 * m - 1 then gz₂ - c * gz else 0) -
                (1 + r) * axi * (if m ≤ m + b.val ∧ m + b.val < 2 * m - 1
                  then σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ else 0) := by
              intro b; rw [hdef]
              simp [h3, show ¬(2 * m = m - 1) by omega,
                show ¬(2 * m = 2 * m - 1) by omega, show ¬(m + b.val = m - 1) by omega]
              split_ifs <;> ring
            simp only [this, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · simp [show m + (m - 1) = 2 * m - 1 by omega]
            · intro b _ hb; simp [show ¬(m + b.val = 2 * m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; omega)]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs3 : delta a ⟨2 * m, by omega⟩ = 0 := by
            rw [hdef]
            simp [h3, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
              show ¬(2 * m < 2 * m - 1) by omega]
          rw [hs1, hs2, hs3]; ring
        have hcol : ∑ b, delta b a = -q * bz + bz₂ - c * bz := by
          rw [sum_fin_two_mul_succ]
          have hs1 : ∑ b : Fin m, delta ⟨b.val, by omega⟩ a = -q * bz := by
            rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · rw [hdef]
              simp [h3, show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
                show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
                show ¬(2 * m < 2 * m - 1) by omega]
            · intro b _ hb; rw [hdef]
              simp [h3, show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext h,
                show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : ∑ b : Fin m, delta ⟨m + b.val, by omega⟩ a = bz₂ - c * bz := by
            rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · rw [hdef]
              simp [h3, show m + (m - 1) = 2 * m - 1 by omega,
                show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
                show ¬(2 * m = m - 1) by omega, show ¬(2 * m < 2 * m - 1) by omega]
            · intro b _ hb; rw [hdef]
              simp [h3, show ¬(m + b.val = m - 1) by omega,
                show ¬(m + b.val = 2 * m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; omega),
                show ¬(m + b.val = 2 * m) by omega, show ¬(2 * m = m - 1) by omega,
                show ¬(2 * m < 2 * m - 1) by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs3 : delta ⟨2 * m, by omega⟩ a = 0 := by
            rw [hdef]
            simp [h3, show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
              show ¬(2 * m < 2 * m - 1) by omega]
          rw [hs1, hs2, hs3]; ring
        rw [hrow, hcol]; linarith only [hfn]
      · have hrow : ∑ b, delta a b = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [hdef]; simp [h1, h2, h3]
        have hcol : ∑ b, delta b a = 0 := by
          by_cases hmid : m ≤ a.val ∧ a.val < 2 * m - 1
          · rw [sum_fin_two_mul_succ]
            have hs1 : ∑ b : Fin m, delta ⟨b.val, by omega⟩ a =
                axi * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
              · rw [hdef]
                simp [h1, h2, h3, hmid, show ¬(m - 1 = 2 * m - 1) by omega,
                  show ¬(m - 1 = 2 * m) by omega]
              · intro b _ hb; rw [hdef]
                simp [h1, h2, h3, hmid,
                  show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext h,
                  show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2 : ∑ b : Fin m, delta ⟨m + b.val, by omega⟩ a =
                r * axi * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
              · rw [hdef]
                simp [h1, h2, h3, hmid, show m + (m - 1) = 2 * m - 1 by omega,
                  show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega]
              · intro b _ hb; rw [hdef]
                simp [h1, h2, h3, hmid, show ¬(m + b.val = m - 1) by omega,
                  show ¬(m + b.val = 2 * m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; omega),
                  show ¬(m + b.val = 2 * m) by omega]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs3 : delta ⟨2 * m, by omega⟩ a =
                -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩ := by
              rw [hdef]
              simp [h1, h2, h3, hmid, show ¬(2 * m = m - 1) by omega,
                show ¬(2 * m = 2 * m - 1) by omega]
            rw [hs1, hs2, hs3]; ring
          · exact Finset.sum_eq_zero fun b _ => by rw [hdef]; simp [h1, h2, h3, hmid]
        rw [hrow, hcol]

private lemma glue_base_flow (m : ℕ) (hm : 1 ≤ m) (q c : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (base : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hdef : ∀ a b, base a b =
      if ha1 : a.val < m then
        if hb1 : b.val < m then q * σ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        else if _hb2 : b.val < 2 * m then 0
        else q * σ ⟨a.val, by omega⟩ ⟨m, by omega⟩
      else if ha2 : a.val < 2 * m then
        if hb1 : b.val < m then 0
        else if hb2 : b.val < 2 * m then c * σ ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
        else c * σ ⟨a.val - m, by omega⟩ ⟨m, by omega⟩
      else
        if hb1 : b.val < m then q * σ ⟨m, by omega⟩ ⟨b.val, by omega⟩
        else if hb2 : b.val < 2 * m then c * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩
        else 0)
    (hflow : ∀ a, ∑ b, σ a b = ∑ b, σ b a)
    (hlast_last : σ ⟨m, by omega⟩ ⟨m, by omega⟩ = 0) :
    ∀ a, ∑ b, base a b = ∑ b, base b a := by
  intro a
  rw [sum_fin_two_mul_succ (fun b => base a b), sum_fin_two_mul_succ (fun b => base b a)]
  by_cases ha1 : a.val < m
  · have hrow : (∑ b : Fin m, base a ⟨b.val, by omega⟩) +
        (∑ b : Fin m, base a ⟨m + b.val, by omega⟩) + base a ⟨2 * m, by omega⟩ =
        q * ∑ b : Fin (m + 1), σ ⟨a.val, by omega⟩ b := by
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      have h1 : ∀ b : Fin m, base a ⟨b.val, by omega⟩ = q * σ ⟨a.val, by omega⟩ b.castSucc :=
        fun b => by rw [hdef]; simp only [ha1, b.isLt, ↓reduceDIte]; rfl
      have h2 : ∀ b : Fin m, base a ⟨m + b.val, by omega⟩ = 0 :=
        fun b => by rw [hdef]; simp only [ha1, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte]
      have h3 : base a ⟨2 * m, by omega⟩ = q * σ ⟨a.val, by omega⟩ ⟨m, by omega⟩ := by
        rw [hdef]; simp only [ha1, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
      simp only [h1, h2, h3, Finset.sum_const_zero, add_zero]; rfl
    have hcol : (∑ b : Fin m, base ⟨b.val, by omega⟩ a) +
        (∑ b : Fin m, base ⟨m + b.val, by omega⟩ a) + base ⟨2 * m, by omega⟩ a =
        q * ∑ b : Fin (m + 1), σ b ⟨a.val, by omega⟩ := by
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      have h1 : ∀ b : Fin m, base ⟨b.val, by omega⟩ a = q * σ b.castSucc ⟨a.val, by omega⟩ :=
        fun b => by rw [hdef]; simp only [ha1, b.isLt, ↓reduceDIte]; rfl
      have h2 : ∀ b : Fin m, base ⟨m + b.val, by omega⟩ a = 0 :=
        fun b => by rw [hdef]; simp only [ha1, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte]
      have h3 : base ⟨2 * m, by omega⟩ a = q * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ := by
        rw [hdef]; simp only [ha1, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
      simp only [h1, h2, h3, Finset.sum_const_zero, add_zero]; rfl
    rw [hrow, hcol, hflow]
  · by_cases ha2 : a.val < 2 * m
    · have hrow : (∑ b : Fin m, base a ⟨b.val, by omega⟩) +
          (∑ b : Fin m, base a ⟨m + b.val, by omega⟩) + base a ⟨2 * m, by omega⟩ =
          c * ∑ b : Fin (m + 1), σ ⟨a.val - m, by omega⟩ b := by
        rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        have h1 : ∀ b : Fin m, base a ⟨b.val, by omega⟩ = 0 :=
          fun b => by rw [hdef]; simp only [ha1, ha2, b.isLt, ↓reduceDIte]
        have h2 : ∀ b : Fin m, base a ⟨m + b.val, by omega⟩ =
            c * σ ⟨a.val - m, by omega⟩ b.castSucc :=
          fun b => by
            rw [hdef]
            simp only [ha1, ha2, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
        have h3 : base a ⟨2 * m, by omega⟩ = c * σ ⟨a.val - m, by omega⟩ ⟨m, by omega⟩ := by
          rw [hdef]; simp only [ha1, ha2, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
        simp only [h1, h2, h3, Finset.sum_const_zero, zero_add]; rfl
      have hcol : (∑ b : Fin m, base ⟨b.val, by omega⟩ a) +
          (∑ b : Fin m, base ⟨m + b.val, by omega⟩ a) + base ⟨2 * m, by omega⟩ a =
          c * ∑ b : Fin (m + 1), σ b ⟨a.val - m, by omega⟩ := by
        rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        have h1 : ∀ b : Fin m, base ⟨b.val, by omega⟩ a = 0 :=
          fun b => by rw [hdef]; simp only [ha1, ha2, b.isLt, ↓reduceDIte]
        have h2 : ∀ b : Fin m, base ⟨m + b.val, by omega⟩ a =
            c * σ b.castSucc ⟨a.val - m, by omega⟩ :=
          fun b => by
            rw [hdef]
            simp only [ha1, ha2, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
        have h3 : base ⟨2 * m, by omega⟩ a = c * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩ := by
          rw [hdef]; simp only [ha1, ha2, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
        simp only [h1, h2, h3, Finset.sum_const_zero, zero_add]; rfl
      rw [hrow, hcol, hflow]
    · have ha_eq : a.val = 2 * m := by omega
      have hf := hflow ⟨m, by omega⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        show (Fin.last m : Fin (m + 1)) = ⟨m, by omega⟩ by rfl, hlast_last, add_zero, add_zero] at hf
      have hrow : (∑ b : Fin m, base a ⟨b.val, by omega⟩) +
          (∑ b : Fin m, base a ⟨m + b.val, by omega⟩) + base a ⟨2 * m, by omega⟩ =
          (q + c) * ∑ b : Fin m, σ ⟨m, by omega⟩ b.castSucc := by
        have h1 : ∀ b : Fin m, base a ⟨b.val, by omega⟩ = q * σ ⟨m, by omega⟩ b.castSucc :=
          fun b => by rw [hdef]; simp only [ha1, ha2, b.isLt, ↓reduceDIte]; rfl
        have h2 : ∀ b : Fin m, base a ⟨m + b.val, by omega⟩ = c * σ ⟨m, by omega⟩ b.castSucc :=
          fun b => by
            rw [hdef]
            simp only [ha1, ha2, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
        have h3 : base a ⟨2 * m, by omega⟩ = 0 := by
          rw [hdef]; simp only [ha1, ha2, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
        simp only [h1, h2, h3, add_zero, ← Finset.mul_sum]; ring
      have hcol : (∑ b : Fin m, base ⟨b.val, by omega⟩ a) +
          (∑ b : Fin m, base ⟨m + b.val, by omega⟩ a) + base ⟨2 * m, by omega⟩ a =
          (q + c) * ∑ b : Fin m, σ b.castSucc ⟨m, by omega⟩ := by
        have h1 : ∀ b : Fin m, base ⟨b.val, by omega⟩ a = q * σ b.castSucc ⟨m, by omega⟩ :=
          fun b => by
            rw [hdef]
            simp only [ha_eq, b.isLt, show ¬(2 * m < m) by omega,
              show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            rfl
        have h2 : ∀ b : Fin m, base ⟨m + b.val, by omega⟩ a = c * σ b.castSucc ⟨m, by omega⟩ :=
          fun b => by
            rw [hdef]
            simp only [ha_eq, show ¬(m + b.val < m) by omega,
              show m + b.val < 2 * m by omega, show ¬(2 * m < m) by omega,
              show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
        have h3 : base ⟨2 * m, by omega⟩ a = 0 := by
          rw [hdef]; simp only [ha_eq, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
        simp only [h1, h2, h3, add_zero, ← Finset.mul_sum]; ring
      rw [hrow, hcol, hf]

private lemma glue_lam_nonneg (m : ℕ) (hm : 1 ≤ m)
    (κ y₂ q r axi c p lmid bz gz bz₂ gz₂ : ℝ)
    (hκ0 : 0 < κ) (hy2_pos : 0 < y₂) (hq_pos : 0 < q) (hr_pos : 0 < r)
    (haxi_pos : 0 < axi) (hc_pos : 0 < c) (hp_pos : 0 < p) (hlmid_pos : 0 < lmid)
    (hbz2_pos : 0 < bz₂) (hgz2_pos : 0 < gz₂)
    (hc_sub : c - (1 + r) * axi = q * r)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hnn : ∀ a b, 0 ≤ σ a b)
    (hcol0 : ∀ a : Fin (m + 1), a.val < m - 1 → σ a ⟨m, by omega⟩ = 0)
    (hlast_col : σ ⟨m - 1, by omega⟩ ⟨m, by omega⟩ = bz)
    (hlast_row : σ ⟨m, by omega⟩ ⟨m - 1, by omega⟩ = gz)
    (lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hdef : ∀ a b, lam' a b =
      (if ha1 : a.val < m then
        if hb1 : b.val < m then q * σ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        else if _hb2 : b.val < 2 * m then 0
        else q * σ ⟨a.val, by omega⟩ ⟨m, by omega⟩
      else if ha2 : a.val < 2 * m then
        if hb1 : b.val < m then 0
        else if hb2 : b.val < 2 * m then c * σ ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
        else c * σ ⟨a.val - m, by omega⟩ ⟨m, by omega⟩
      else
        if hb1 : b.val < m then q * σ ⟨m, by omega⟩ ⟨b.val, by omega⟩
        else if hb2 : b.val < 2 * m then c * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩
        else 0) +
      ((if a.val = m - 1 ∧ b.val = 2 * m - 1 then p else 0) +
       (if a.val = 2 * m - 1 ∧ b.val = m - 1 then κ * y₂ * p else 0) +
       (if a.val = m - 1 ∧ b.val = 2 * m then -q * bz else 0) +
       (if a.val = 2 * m ∧ b.val = m - 1 then lmid - q * gz else 0) +
       (if a.val = 2 * m - 1 ∧ b.val = 2 * m then bz₂ - c * bz else 0) +
       (if a.val = 2 * m ∧ b.val = 2 * m - 1 then gz₂ - c * gz else 0) +
       (if a.val = m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
       (if a.val = 2 * m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then r * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
       (if a.val = 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0))) :
    ∀ a b, 0 ≤ lam' a b := by
  intro a b
  rw [hdef]
  by_cases ha1 : a.val < m
  · by_cases hb1 : b.val < m
    · simp only [ha1, hb1, ↓reduceDIte,
        show ¬a.val = 2 * m - 1 by omega, show ¬a.val = 2 * m by omega,
        show ¬b.val = 2 * m - 1 by omega, show ¬b.val = 2 * m by omega,
        show ¬(m ≤ b.val) by omega, and_false, false_and, ↓reduceIte, add_zero]
      exact mul_nonneg hq_pos.le (hnn _ _)
    · by_cases hb2 : b.val < 2 * m
      · simp only [ha1, hb1, hb2, ↓reduceDIte,
          show ¬a.val = 2 * m - 1 by omega, show ¬a.val = 2 * m by omega,
          show ¬b.val = m - 1 by omega, show ¬b.val = 2 * m by omega,
          and_false, false_and, ↓reduceIte, add_zero, zero_add]
        by_cases ham : a.val = m - 1
        · by_cases hbm : b.val = 2 * m - 1
          · simp only [ham, hbm, true_and, ↓reduceIte, show ¬(2 * m - 1 < 2 * m - 1) by omega,
              and_false, add_zero]; exact hp_pos.le
          · have : m ≤ b.val ∧ b.val < 2 * m - 1 := by omega
            simp only [ham, hbm, this, and_true, ↓reduceIte, zero_add, and_false]
            exact mul_nonneg haxi_pos.le (hnn _ _)
        · simp [ham]
      · have hb_eq : b.val = 2 * m := by omega
        simp only [ha1, hb_eq, ↓reduceDIte,
          show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
          show ¬(2 * m < 2 * m - 1) by omega,
          show ¬a.val = 2 * m - 1 by omega, show ¬a.val = 2 * m by omega,
          and_true, and_false, ↓reduceIte, add_zero, zero_add]
        by_cases ham : a.val = m - 1
        · have : (⟨a.val, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := Fin.ext ham
          rw [if_pos ham, this, hlast_col]
          simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
          linarith
        · rw [if_neg ham, hcol0 _ (by dsimp; omega)]
          simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
          norm_num
  · by_cases ha2 : a.val < 2 * m
    · by_cases hb1 : b.val < m
      · simp only [ha1, ha2, hb1, ↓reduceDIte,
          show ¬a.val = m - 1 by omega, show ¬a.val = 2 * m by omega,
          show ¬b.val = 2 * m - 1 by omega, show ¬b.val = 2 * m by omega,
          show ¬(m ≤ b.val) by omega, and_false, false_and, ↓reduceIte, add_zero, zero_add]
        split_ifs
        · exact mul_nonneg (mul_nonneg hκ0.le hy2_pos.le) hp_pos.le
        · exact le_rfl
      · by_cases hb2 : b.val < 2 * m
        · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte,
            show ¬a.val = m - 1 by omega, show ¬a.val = 2 * m by omega,
            show ¬b.val = m - 1 by omega, show ¬b.val = 2 * m by omega,
            and_false, false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs
          · exact add_nonneg (mul_nonneg hc_pos.le (hnn _ _))
              (mul_nonneg (mul_nonneg hr_pos.le haxi_pos.le) (hnn _ _))
          · simp only [add_zero]; exact mul_nonneg hc_pos.le (hnn _ _)
        · have hb_eq : b.val = 2 * m := by omega
          simp only [ha1, ha2, hb_eq, ↓reduceDIte,
            show ¬a.val = m - 1 by omega, show ¬a.val = 2 * m by omega,
            show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
            show ¬(2 * m < 2 * m - 1) by omega,
            and_true, and_false, ↓reduceIte, add_zero, zero_add]
          by_cases ham : a.val = 2 * m - 1
          · have : (⟨a.val - m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [if_pos ham, this, hlast_col]
            simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            linarith
          · rw [if_neg ham, hcol0 _ (by dsimp; omega)]
            simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            norm_num
    · have ha_eq : a.val = 2 * m := by omega
      by_cases hb1 : b.val < m
      · simp only [ha_eq, hb1, ↓reduceDIte,
          show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬b.val = 2 * m - 1 by omega, show ¬b.val = 2 * m by omega,
          show ¬(m ≤ b.val) by omega,
          true_and, and_false, false_and, ↓reduceIte, add_zero]
        by_cases hbm : b.val = m - 1
        · have : (⟨b.val, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := Fin.ext hbm
          rw [if_pos hbm, this, hlast_row]
          simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
          linarith
        · rw [if_neg hbm, add_zero]
          simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte, add_zero]
          exact mul_nonneg hq_pos.le (hnn _ _)
      · by_cases hb2 : b.val < 2 * m
        · simp only [ha_eq, hb1, hb2, ↓reduceDIte,
            show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
            show ¬b.val = m - 1 by omega, show ¬b.val = 2 * m by omega,
            true_and, and_false, false_and, ↓reduceIte, add_zero]
          by_cases hbm : b.val = 2 * m - 1
          · have : (⟨b.val - m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [if_pos hbm, if_neg (by omega : ¬(m ≤ b.val ∧ b.val < 2 * m - 1)), add_zero,
              this, hlast_row]
            simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            linarith
          · have hcond : m ≤ b.val ∧ b.val < 2 * m - 1 := by omega
            rw [if_neg hbm, if_pos hcond, zero_add]
            simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte]
            have : c * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ +
                -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ =
                q * r * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ := by
              linear_combination hc_sub * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩
            rw [zero_add, this]
            exact mul_nonneg (mul_nonneg hq_pos.le hr_pos.le) (hnn _ _)
        · have hb_eq : b.val = 2 * m := by omega
          simp only [ha_eq, hb_eq, ↓reduceDIte,
            show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
            show ¬(2 * m < 2 * m - 1) by omega,
            show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega,
            and_false, false_and, ↓reduceIte, add_zero]
          exact le_rfl

private lemma glue_base_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (κ q c τ z : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (base : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hdef : ∀ a b, base a b =
      if ha1 : a.val < m then
        if hb1 : b.val < m then q * σ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        else if _hb2 : b.val < 2 * m then 0
        else q * σ ⟨a.val, by omega⟩ ⟨m, by omega⟩
      else if ha2 : a.val < 2 * m then
        if hb1 : b.val < m then 0
        else if hb2 : b.val < 2 * m then c * σ ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
        else c * σ ⟨a.val - m, by omega⟩ ⟨m, by omega⟩
      else
        if hb1 : b.val < m then q * σ ⟨m, by omega⟩ ⟨b.val, by omega⟩
        else if hb2 : b.val < 2 * m then c * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩
        else 0)
    (hlast_last : σ ⟨m, by omega⟩ ⟨m, by omega⟩ = 0)
    (hm : 1 ≤ m)
    (x1 g1 x2 g2 : Fin m → E)
    (xe ge : Fin (2 * m + 1) → E)
    (xe1 ge1 xe2 ge2 : Fin (m + 1) → E)
    (hq1 : τ * ‖x1 ⟨0, by omega⟩‖ ^ 2 - ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2 =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), σ a b * Pok κ (xe1 a) (ge1 a) (xe1 b) (ge1 b))
    (hq2 : τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 - ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2 =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), σ a b * Pok κ (xe2 a) (ge2 a) (xe2 b) (ge2 b))
    (hxe1 : ∀ a : Fin m, xe ⟨a.val, by omega⟩ = xe1 a.castSucc)
    (hge1 : ∀ a : Fin m, ge ⟨a.val, by omega⟩ = ge1 a.castSucc)
    (hxe2 : ∀ a : Fin m, xe ⟨m + a.val, by omega⟩ = xe2 a.castSucc)
    (hge2 : ∀ a : Fin m, ge ⟨m + a.val, by omega⟩ = ge2 a.castSucc)
    (hxe_last : xe ⟨2 * m, by omega⟩ = 0)
    (hge_last : ge ⟨2 * m, by omega⟩ = 0)
    (hxe1_last : xe1 ⟨m, by omega⟩ = 0)
    (hge1_last : ge1 ⟨m, by omega⟩ = 0)
    (hxe2_last : xe2 ⟨m, by omega⟩ = 0)
    (hge2_last : ge2 ⟨m, by omega⟩ = 0) :
    ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      base a b * Pok κ (xe a) (ge a) (xe b) (ge b) =
    q * (τ * ‖x1 ⟨0, by omega⟩‖ ^ 2 - ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2) +
    c * (τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 - ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2) := by
  rw [hq1, hq2, Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hsplit_inner : ∀ a : Fin (2 * m + 1),
      ∑ b : Fin (2 * m + 1), base a b * Pok κ (xe a) (ge a) (xe b) (ge b) =
      (∑ b : Fin m, base a ⟨b.val, by omega⟩ * Pok κ (xe a) (ge a) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩)) +
      (∑ b : Fin m, base a ⟨m + b.val, by omega⟩ * Pok κ (xe a) (ge a) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩)) +
      base a ⟨2 * m, by omega⟩ * Pok κ (xe a) (ge a) 0 0 := fun a => by
    rw [sum_fin_two_mul_succ, hxe_last, hge_last]
  simp_rw [hsplit_inner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fin_two_mul_succ, sum_fin_two_mul_succ, sum_fin_two_mul_succ]
  have hcs : ∀ k : Fin m, (⟨k.val, by omega⟩ : Fin (m + 1)) = k.castSucc := fun _ => rfl
  have h11 : ∑ a : Fin m, ∑ b : Fin m,
      base ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨a.val, by omega⟩) (ge ⟨a.val, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) =
      ∑ a : Fin m, ∑ b : Fin m, q * (σ a.castSucc b.castSucc * Pok κ (xe1 a.castSucc) (ge1 a.castSucc) (xe1 b.castSucc) (ge1 b.castSucc)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdef]; simp only [a.isLt, b.isLt, ↓reduceDIte, hxe1, hge1, hcs]; ring
  have h12 : ∑ a : Fin m, ∑ b : Fin m,
      base ⟨a.val, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨a.val, by omega⟩) (ge ⟨a.val, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [hdef]; simp only [a.isLt, show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte, zero_mul]
  have h13 : ∑ a : Fin m, base ⟨a.val, by omega⟩ ⟨2 * m, by omega⟩ *
        Pok κ (xe ⟨a.val, by omega⟩) (ge ⟨a.val, by omega⟩) 0 0 =
      ∑ a : Fin m, q * (σ a.castSucc ⟨m, by omega⟩ * Pok κ (xe1 a.castSucc) (ge1 a.castSucc) (xe1 ⟨m, by omega⟩) (ge1 ⟨m, by omega⟩)) :=
    Finset.sum_congr rfl fun a _ => by
      rw [hdef]; simp only [a.isLt, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte, hxe1, hge1, hxe1_last, hge1_last, hcs]; ring
  have h21 : ∑ a : Fin m, ∑ b : Fin m,
      base ⟨m + a.val, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨m + a.val, by omega⟩) (ge ⟨m + a.val, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [hdef]; simp only [b.isLt, show ¬(m + a.val < m) by omega, show m + a.val < 2 * m by omega, ↓reduceDIte, zero_mul]
  have h22 : ∑ a : Fin m, ∑ b : Fin m,
      base ⟨m + a.val, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨m + a.val, by omega⟩) (ge ⟨m + a.val, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) =
      ∑ a : Fin m, ∑ b : Fin m, c * (σ a.castSucc b.castSucc * Pok κ (xe2 a.castSucc) (ge2 a.castSucc) (xe2 b.castSucc) (ge2 b.castSucc)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdef]; simp only [show ¬(m + a.val < m) by omega, show m + a.val < 2 * m by omega,
      show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, hxe2, hge2, hcs]
    ring
  have h23 : ∑ a : Fin m, base ⟨m + a.val, by omega⟩ ⟨2 * m, by omega⟩ *
        Pok κ (xe ⟨m + a.val, by omega⟩) (ge ⟨m + a.val, by omega⟩) 0 0 =
      ∑ a : Fin m, c * (σ a.castSucc ⟨m, by omega⟩ * Pok κ (xe2 a.castSucc) (ge2 a.castSucc) (xe2 ⟨m, by omega⟩) (ge2 ⟨m, by omega⟩)) :=
    Finset.sum_congr rfl fun a _ => by
      rw [hdef]; simp only [show ¬(m + a.val < m) by omega, show m + a.val < 2 * m by omega,
        show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, hxe2, hge2, hxe2_last, hge2_last, hcs]; ring
  have h31 : ∑ b : Fin m, base ⟨2 * m, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) =
      ∑ b : Fin m, q * (σ ⟨m, by omega⟩ b.castSucc * Pok κ (xe1 ⟨m, by omega⟩) (ge1 ⟨m, by omega⟩) (xe1 b.castSucc) (ge1 b.castSucc)) :=
    Finset.sum_congr rfl fun b _ => by
      rw [hdef]; simp only [b.isLt, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte,
        hxe_last, hge_last, hxe1, hge1, hxe1_last, hge1_last, hcs]; ring
  have h32 : ∑ b : Fin m, base ⟨2 * m, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) =
      ∑ b : Fin m, c * (σ ⟨m, by omega⟩ b.castSucc * Pok κ (xe2 ⟨m, by omega⟩) (ge2 ⟨m, by omega⟩) (xe2 b.castSucc) (ge2 b.castSucc)) :=
    Finset.sum_congr rfl fun b _ => by
      rw [hdef]; simp only [show ¬(m + b.val < m) by omega, show m + b.val < 2 * m by omega,
        show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, hxe_last, hge_last, hxe2, hge2, hxe2_last, hge2_last, hcs]; ring
  have h33 : base ⟨2 * m, by omega⟩ ⟨2 * m, by omega⟩ *
      Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) 0 0 = 0 := by
    rw [hdef]; simp only [show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte, zero_mul]
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  simp_rw [Fin.sum_univ_castSucc (n := m)]
  simp only [Finset.sum_add_distrib, show (Fin.last m : Fin (m + 1)) = ⟨m, by omega⟩ from rfl,
    hlast_last, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma glue_delta_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (hm : 1 ≤ m) (κ z y₂ z₂ τ q r axi c p lmid sn bz gz bz₂ gz₂ : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (delta : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hdef : ∀ a b, delta a b =
      (if a.val = m - 1 ∧ b.val = 2 * m - 1 then p else 0) +
      (if a.val = 2 * m - 1 ∧ b.val = m - 1 then κ * y₂ * p else 0) +
      (if a.val = m - 1 ∧ b.val = 2 * m then -q * bz else 0) +
      (if a.val = 2 * m ∧ b.val = m - 1 then lmid - q * gz else 0) +
      (if a.val = 2 * m - 1 ∧ b.val = 2 * m then bz₂ - c * bz else 0) +
      (if a.val = 2 * m ∧ b.val = 2 * m - 1 then gz₂ - c * gz else 0) +
      (if a.val = m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
      (if a.val = 2 * m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then r * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
      (if a.val = 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0))
    (x1 g1 x2 g2 : Fin m → E) (xn : E)
    (xe ge : Fin (2 * m + 1) → E)
    (hxe_left : ∀ a : Fin m, xe ⟨a.val, by omega⟩ = x1 a)
    (hge_left : ∀ a : Fin m, ge ⟨a.val, by omega⟩ = g1 a)
    (hxe_right : ∀ a : Fin m, xe ⟨m + a.val, by omega⟩ = x2 a)
    (hge_right : ∀ a : Fin m, ge ⟨m + a.val, by omega⟩ = g2 a)
    (hxe_last : xe ⟨2 * m, by omega⟩ = 0)
    (hge_last : ge ⟨2 * m, by omega⟩ = 0)
    (hrow_sum : ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ = sn * (κ * z - 1))
    (hvec_inv2 : ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ • ((1 / κ) • x2 ⟨j.val, by omega⟩ - g2 ⟨j.val, by omega⟩) =
      sn • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩))
    (hxm_eq : x2 ⟨0, by omega⟩ = x1 ⟨m - 1, by omega⟩ - psi κ y₂ • g1 ⟨m - 1, by omega⟩)
    (hxn_eq : xn = x2 ⟨m - 1, by omega⟩ - psi κ z₂ • g2 ⟨m - 1, by omega⟩)
    (hterm : -q * (bz * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) 0 0 + gz * Pok κ 0 0 (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩)) -
      c * (bz * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) 0 0 + gz * Pok κ 0 0 (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩)) +
      bz₂ * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) 0 0 +
      gz₂ * Pok κ 0 0 (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) +
      lmid * Pok κ 0 0 (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) +
      p * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) +
      κ * y₂ * p * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) +
      axi * (sn * (κ * z - 1) *
          (-(1 / κ) * ‖x1 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g1 ⟨m - 1, by omega⟩‖ ^ 2 +
            (2 / κ) * inner ℝ (g1 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) +
           r * (-(1 / κ) * ‖x2 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g2 ⟨m - 1, by omega⟩‖ ^ 2 +
            (2 / κ) * inner ℝ (g2 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩))) +
        2 * inner ℝ (x1 ⟨m - 1, by omega⟩ - g1 ⟨m - 1, by omega⟩)
          (sn • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩)) +
        2 * r * inner ℝ (x2 ⟨m - 1, by omega⟩ - g2 ⟨m - 1, by omega⟩)
          (sn • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩))) =
      q * ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2 -
      c * τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 +
      c * ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2 -
      ‖xn‖ ^ 2) :
    ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      delta a b * Pok κ (xe a) (ge a) (xe b) (ge b) =
    q * ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2 -
    c * τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 +
    c * ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2 -
    ‖xn‖ ^ 2 := by
  have _ := hxm_eq
  have _ := hxn_eq
  have hPok_diff : ∀ (u gu w gw : E),
      Pok κ u gu w gw - Pok κ 0 0 w gw =
      (-(1 / κ) * ‖u‖ ^ 2 - ‖gu‖ ^ 2 + (2 / κ) * inner ℝ gu u) +
      2 * inner ℝ (u - gu) ((1 / κ) • w - gw) := by
    intro u gu w gw
    simp only [Pok, zero_sub, norm_neg, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      inner_smul_right, inner_neg_right, inner_zero_left, real_inner_comm w u,
      real_inner_comm w gu, real_inner_comm gw u, real_inner_comm gw gu]
    ring
  have hsum_j : ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
      (Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) +
       r * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) -
       (1 + r) * Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)) =
      sn * (κ * z - 1) * (-(1 / κ) * ‖x1 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g1 ⟨m - 1, by omega⟩‖ ^ 2 +
        (2 / κ) * inner ℝ (g1 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) +
        r * (-(1 / κ) * ‖x2 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g2 ⟨m - 1, by omega⟩‖ ^ 2 +
          (2 / κ) * inner ℝ (g2 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩))) +
      2 * inner ℝ (x1 ⟨m - 1, by omega⟩ - g1 ⟨m - 1, by omega⟩)
        (sn • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩)) +
      2 * r * inner ℝ (x2 ⟨m - 1, by omega⟩ - g2 ⟨m - 1, by omega⟩)
        (sn • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩)) := by
    have hrew : ∀ j : Fin (m - 1),
        σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          (Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) +
           r * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) -
           (1 + r) * Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)) =
        σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          (-(1 / κ) * ‖x1 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g1 ⟨m - 1, by omega⟩‖ ^ 2 +
            (2 / κ) * inner ℝ (g1 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) +
            r * (-(1 / κ) * ‖x2 ⟨m - 1, by omega⟩‖ ^ 2 - ‖g2 ⟨m - 1, by omega⟩‖ ^ 2 +
              (2 / κ) * inner ℝ (g2 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩))) +
        2 * inner ℝ (x1 ⟨m - 1, by omega⟩ - g1 ⟨m - 1, by omega⟩)
          (σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ • ((1 / κ) • x2 ⟨j.val, by omega⟩ - g2 ⟨j.val, by omega⟩)) +
        2 * r * inner ℝ (x2 ⟨m - 1, by omega⟩ - g2 ⟨m - 1, by omega⟩)
          (σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ • ((1 / κ) • x2 ⟨j.val, by omega⟩ - g2 ⟨j.val, by omega⟩)) := by
      intro j
      have h1 := hPok_diff (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)
      have h2 := hPok_diff (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)
      simp only [inner_smul_right]
      linear_combination σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ * (h1 + r * h2)
    simp only [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← inner_sum, hrow_sum, hvec_inv2]
  have h2m1_eq : (⟨m + (m - 1), by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hxe_n1 : xe ⟨2 * m - 1, by omega⟩ = x2 ⟨m - 1, by omega⟩ := by
    rw [← h2m1_eq]; exact hxe_right ⟨m - 1, by omega⟩
  have hge_n1 : ge ⟨2 * m - 1, by omega⟩ = g2 ⟨m - 1, by omega⟩ := by
    rw [← h2m1_eq]; exact hge_right ⟨m - 1, by omega⟩
  rw [sum_fin_two_mul_succ]
  have hrow_zero : ∀ (a : Fin (2 * m + 1)),
      a.val ≠ m - 1 → a.val ≠ 2 * m - 1 → a.val ≠ 2 * m →
      ∑ b, delta a b * Pok κ (xe a) (ge a) (xe b) (ge b) = 0 := fun a h1 h2 h3 =>
    Finset.sum_eq_zero fun b _ => by rw [hdef]; simp [h1, h2, h3]
  have hrow_m1 : ∑ b, delta ⟨m - 1, by omega⟩ b *
      Pok κ (xe ⟨m - 1, by omega⟩) (ge ⟨m - 1, by omega⟩) (xe b) (ge b) =
      p * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) -
      q * bz * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) 0 0 +
      axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
    rw [sum_fin_two_mul_succ]
    have hs1 : ∑ b : Fin m, delta ⟨m - 1, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨m - 1, by omega⟩) (ge ⟨m - 1, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [hdef]; simp [show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega,
          show ¬(m ≤ b.val) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m) by omega]
    have hs2 : ∑ b : Fin m, delta ⟨m - 1, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨m - 1, by omega⟩) (ge ⟨m - 1, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) =
        p * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) +
        axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
      rw [sum_fin_pred_add_last hm, add_comm]
      congr 1
      · rw [hdef]; simp only [show m + (m - 1) = 2 * m - 1 by omega, show ¬(2 * m - 1 = m - 1) by omega,
          show ¬(2 * m - 1 = 2 * m) by omega, show ¬(2 * m - 1 < 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
          true_and, and_false, false_and, ↓reduceIte, add_zero]
        rw [hxe_left ⟨m - 1, by omega⟩, hge_left ⟨m - 1, by omega⟩, hxe_n1, hge_n1]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdef]; simp only [show m ≤ m + j.val by omega, show m + j.val < 2 * m - 1 by omega,
          show ¬(m + j.val = 2 * m - 1) by omega, show ¬(m + j.val = m - 1) by omega,
          show ¬(m + j.val = 2 * m) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m) by omega, Nat.add_sub_cancel_left,
          and_true, and_false, ↓reduceIte, add_zero, zero_add]
        rw [hxe_left ⟨m - 1, by omega⟩, hge_left ⟨m - 1, by omega⟩,
          hxe_right ⟨j.val, by omega⟩, hge_right ⟨j.val, by omega⟩]; ring
    have hs3 : delta ⟨m - 1, by omega⟩ ⟨2 * m, by omega⟩ *
        Pok κ (xe ⟨m - 1, by omega⟩) (ge ⟨m - 1, by omega⟩) (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) =
        -q * bz * Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) 0 0 := by
      rw [hdef]; simp only [show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
        show ¬(2 * m < 2 * m - 1) by omega, show ¬(m - 1 = 2 * m - 1) by omega,
        show ¬(m - 1 = 2 * m) by omega, true_and, and_false, false_and, ↓reduceIte, add_zero, zero_add]
      rw [hxe_left ⟨m - 1, by omega⟩, hge_left ⟨m - 1, by omega⟩, hxe_last, hge_last]
    rw [hs1, hs2, hs3]; ring
  have hrow_n1 : ∑ b, delta ⟨2 * m - 1, by omega⟩ b *
      Pok κ (xe ⟨2 * m - 1, by omega⟩) (ge ⟨2 * m - 1, by omega⟩) (xe b) (ge b) =
      κ * y₂ * p * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) +
      (bz₂ - c * bz) * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) 0 0 +
      r * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
    rw [sum_fin_two_mul_succ]
    have hs1 : ∑ b : Fin m, delta ⟨2 * m - 1, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m - 1, by omega⟩) (ge ⟨2 * m - 1, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) =
        κ * y₂ * p * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · rw [hdef]; simp only [show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
          show ¬(m ≤ m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
          true_and, and_false, false_and, ↓reduceIte, add_zero, zero_add]
        rw [hxe_n1, hge_n1, hxe_left ⟨m - 1, by omega⟩, hge_left ⟨m - 1, by omega⟩]
      · intro b _ hb; rw [hdef]; simp [show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; exact h),
          show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
          show ¬(b.val = 2 * m) by omega, show ¬(m ≤ b.val) by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ b : Fin m, delta ⟨2 * m - 1, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m - 1, by omega⟩) (ge ⟨2 * m - 1, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) =
        r * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
      rw [sum_fin_pred_add_last hm]
      have hlast0 : delta ⟨2 * m - 1, by omega⟩ ⟨m + (m - 1), by omega⟩ *
          Pok κ (xe ⟨2 * m - 1, by omega⟩) (ge ⟨2 * m - 1, by omega⟩) (xe ⟨m + (m - 1), by omega⟩) (ge ⟨m + (m - 1), by omega⟩) = 0 := by
        rw [hdef]; simp [show m + (m - 1) = 2 * m - 1 by omega,
          show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega]
      rw [hlast0, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdef]; simp only [show m ≤ m + j.val by omega, show m + j.val < 2 * m - 1 by omega,
        show ¬(m + j.val = m - 1) by omega, show ¬(m + j.val = 2 * m) by omega,
        show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
        Nat.add_sub_cancel_left, and_true, and_false, false_and, ↓reduceIte, add_zero, zero_add]
      rw [hxe_n1, hge_n1, hxe_right ⟨j.val, by omega⟩, hge_right ⟨j.val, by omega⟩]; ring
    have hs3 : delta ⟨2 * m - 1, by omega⟩ ⟨2 * m, by omega⟩ *
        Pok κ (xe ⟨2 * m - 1, by omega⟩) (ge ⟨2 * m - 1, by omega⟩) (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) =
        (bz₂ - c * bz) * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) 0 0 := by
      rw [hdef]; simp only [show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
        show ¬(2 * m = m - 1) by omega, show ¬(2 * m < 2 * m - 1) by omega,
        true_and, and_false, false_and, ↓reduceIte, add_zero, zero_add]
      rw [hxe_n1, hge_n1, hxe_last, hge_last]
    rw [hs1, hs2, hs3]; ring
  have hrow_n : ∑ b, delta ⟨2 * m, by omega⟩ b *
      Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe b) (ge b) =
      (lmid - q * gz) * Pok κ 0 0 (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) +
      (gz₂ - c * gz) * Pok κ 0 0 (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) -
      (1 + r) * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
    rw [sum_fin_two_mul_succ]
    have hs1 : ∑ b : Fin m, delta ⟨2 * m, by omega⟩ ⟨b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe ⟨b.val, by omega⟩) (ge ⟨b.val, by omega⟩) =
        (lmid - q * gz) * Pok κ 0 0 (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · rw [hdef]; simp only [show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m - 1 = 2 * m) by omega,
          show ¬(m ≤ m - 1) by omega, true_and, and_false, false_and, ↓reduceIte, add_zero, zero_add]
        rw [hxe_last, hge_last, hxe_left ⟨m - 1, by omega⟩, hge_left ⟨m - 1, by omega⟩]
      · intro b _ hb; rw [hdef]; simp [show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬(b.val = m - 1) by intro h; apply hb; exact Fin.ext (by dsimp; exact h),
          show ¬(b.val = 2 * m - 1) by omega, show ¬(b.val = 2 * m) by omega, show ¬(m ≤ b.val) by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ b : Fin m, delta ⟨2 * m, by omega⟩ ⟨m + b.val, by omega⟩ *
        Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe ⟨m + b.val, by omega⟩) (ge ⟨m + b.val, by omega⟩) =
        (gz₂ - c * gz) * Pok κ 0 0 (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) -
        (1 + r) * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) := by
      rw [sum_fin_pred_add_last hm, add_comm, sub_eq_add_neg]
      congr 1
      · rw [hdef]; simp only [show m + (m - 1) = 2 * m - 1 by omega,
          show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 < 2 * m - 1) by omega,
          true_and, and_false, false_and, ↓reduceIte, add_zero, zero_add]
        rw [hxe_last, hge_last, hxe_n1, hge_n1]
      · rw [← neg_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdef]; simp only [show m ≤ m + j.val by omega, show m + j.val < 2 * m - 1 by omega,
          show ¬(m + j.val = m - 1) by omega, show ¬(m + j.val = 2 * m - 1) by omega,
          show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          Nat.add_sub_cancel_left, and_true, and_false, false_and, ↓reduceIte, add_zero, zero_add]
        rw [hxe_last, hge_last, hxe_right ⟨j.val, by omega⟩, hge_right ⟨j.val, by omega⟩]; ring
    have hs3 : delta ⟨2 * m, by omega⟩ ⟨2 * m, by omega⟩ *
        Pok κ (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) (xe ⟨2 * m, by omega⟩) (ge ⟨2 * m, by omega⟩) = 0 := by
      rw [hdef]; simp [show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
        show ¬(2 * m < 2 * m - 1) by omega]
    rw [hs1, hs2, hs3]; ring
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)
    (fun a _ ha => hrow_zero ⟨a.val, by omega⟩ (fun h => ha (Fin.ext (by dsimp at h ⊢; exact h))) (by dsimp; omega) (by dsimp; omega))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)
    (fun a _ ha => hrow_zero ⟨m + a.val, by omega⟩ (by dsimp; omega) (fun h => ha (Fin.ext (by dsimp at h ⊢; omega))) (by dsimp; omega))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [h2m1_eq, hrow_m1, hrow_n1, hrow_n]
  have hcomb :
      axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) +
      r * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) -
      (1 + r) * axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) =
      axi * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        (Pok κ (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) +
         r * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) -
         (1 + r) * Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)) := by
    have hmul_r : r * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) =
        ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          (r * Pok κ (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩) (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hmul_1r : (1 + r) * ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
        Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩) =
        ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ *
          ((1 + r) * Pok κ 0 0 (x2 ⟨j.val, by omega⟩) (g2 ⟨j.val, by omega⟩)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← hmul_r, ← hmul_1r]; ring
  linear_combination hcomb + axi * hsum_j + hterm

private lemma silverCert_succ_vec_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (i m : ℕ) (hm_eq : m = 2 ^ i) (hm : 1 ≤ m) (h2m : 2 ^ (i + 1) = 2 * m)
    (z y₂ z₂ q r sn s2n lmid : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hlast_row_val : ∀ a : Fin (2 * m - 1),
      lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ =
        if h1 : a.val < m - 1 then q * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩
        else if a.val = m - 1 then lmid
        else q * r * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩)
    (hv1 : q * sn * (z - 1) = s2n * (z₂ - 1))
    (hv2 : q * sn * ((κ - 1) / κ) + lmid / κ + q * r * sn * (z - 1) = 0)
    (hv3 : -lmid - q * r * sn * (z - 1) * psi κ y₂ = 0)
    (hv4 : q * r * sn * ((κ - 1) / κ) = s2n * ((κ - 1) / κ))
    (hy₂_eq : silverY κ (i + 1) = y₂)
    (hvec_inv : ∀ (x g : Fin m → E),
      (∀ t : ℕ, (ht : t + 1 < m) →
        x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g ⟨t, by omega⟩) →
      ∑ a : Fin (m - 1), σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
      sn • ((z - 1) • x ⟨0, by omega⟩ + ((κ - 1) / κ) • x ⟨m - 1, by omega⟩))
    (x g : Fin (2 ^ (i + 1)) → E)
    (htraj : ∀ t : ℕ, (ht : t + 1 < 2 ^ (i + 1)) →
      x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ (i + 1)).getD t 0 • g ⟨t, by omega⟩) :
    ∑ a : Fin (2 ^ (i + 1) - 1),
      lam' ⟨2 ^ (i + 1), by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
    s2n • ((z₂ - 1) • x ⟨0, by omega⟩ + ((κ - 1) / κ) • x ⟨2 ^ (i + 1) - 1, by omega⟩) := by
  have heq : ∑ a : Fin (2 ^ (i + 1) - 1),
      lam' ⟨2 ^ (i + 1), by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
      ∑ a : Fin (2 * m - 1),
        lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun a => by
      congr 2; exact Fin.ext h2m
  rw [heq, sum_2m_split hm (fun a : Fin (2 * m - 1) =>
    lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩))]
  let x1 : Fin m → E := fun a => x ⟨a.val, by omega⟩
  let g1 : Fin m → E := fun a => g ⟨a.val, by omega⟩
  let x2 : Fin m → E := fun a => x ⟨m + a.val, by omega⟩
  let g2 : Fin m → E := fun a => g ⟨m + a.val, by omega⟩
  have htr1 : ∀ t : ℕ, (ht : t + 1 < m) →
      x1 ⟨t + 1, ht⟩ = x1 ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g1 ⟨t, by omega⟩ := by
    intro t ht
    have h := htraj t (by omega)
    rw [silverSched_getD_succ_left κ i t (by omega)] at h
    exact h
  have htr2 : ∀ t : ℕ, (ht : t + 1 < m) →
      x2 ⟨t + 1, ht⟩ = x2 ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g2 ⟨t, by omega⟩ := by
    intro t ht
    have h := htraj (m + t) (by omega)
    rw [show (silverSched κ (i + 1)).getD (m + t) 0 = (silverSched κ i).getD t 0 by
      rw [hm_eq]; exact silverSched_getD_succ_right κ i t (by omega)] at h
    simpa only [x2, g2, show m + (t + 1) = m + t + 1 by omega] using h
  have hv_b1 := hvec_inv x1 g1 htr1
  have hv_b2 := hvec_inv x2 g2 htr2
  have hxm_eq : x2 ⟨0, by omega⟩ = x1 ⟨m - 1, by omega⟩ - psi κ y₂ • g1 ⟨m - 1, by omega⟩ := by
    have h := htraj (m - 1) (by omega)
    rw [show (silverSched κ (i + 1)).getD (m - 1) 0 = psi κ y₂ by
      rw [hm_eq, silverSched_getD_succ_mid κ i, hy₂_eq]] at h
    simpa only [x2, x1, g1, show m + 0 = m by omega, show m - 1 + 1 = m by omega] using h
  have hs1 : ∑ a : Fin (m - 1),
      lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
      (q * sn) • ((z - 1) • x1 ⟨0, by omega⟩ + ((κ - 1) / κ) • x1 ⟨m - 1, by omega⟩) := by
    have : ∀ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ •
        ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
        q • (σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x1 ⟨a.val, by omega⟩ - g1 ⟨a.val, by omega⟩)) :=
      fun a => by
        have := hlast_row_val ⟨a.val, by omega⟩
        simp only [a.isLt, ↓reduceDIte] at this
        rw [this, mul_smul]
    simp_rw [this]
    rw [← Finset.smul_sum, hv_b1, smul_smul]
  have hsm : lam' ⟨2 * m, by omega⟩ ⟨m - 1, by omega⟩ •
      ((1 / κ) • x ⟨m - 1, by omega⟩ - g ⟨m - 1, by omega⟩) =
      lmid • ((1 / κ) • x1 ⟨m - 1, by omega⟩ - g1 ⟨m - 1, by omega⟩) := by
    have := hlast_row_val ⟨m - 1, by omega⟩; simp only [show ¬(m - 1 < m - 1) by omega,
      ↓reduceDIte, ↓reduceIte] at this; rw [this]
  have hs2 : ∑ a : Fin (m - 1),
      lam' ⟨2 * m, by omega⟩ ⟨m + a.val, by omega⟩ •
        ((1 / κ) • x ⟨m + a.val, by omega⟩ - g ⟨m + a.val, by omega⟩) =
      (q * r * sn) • ((z - 1) • x2 ⟨0, by omega⟩ + ((κ - 1) / κ) • x2 ⟨m - 1, by omega⟩) := by
    have : ∀ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨m + a.val, by omega⟩ •
        ((1 / κ) • x ⟨m + a.val, by omega⟩ - g ⟨m + a.val, by omega⟩) =
        (q * r) • (σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ •
          ((1 / κ) • x2 ⟨a.val, by omega⟩ - g2 ⟨a.val, by omega⟩)) := fun a => by
      have := hlast_row_val ⟨m + a.val, by omega⟩
      simp only [show ¬(m + a.val < m - 1) by omega, show ¬(m + a.val = m - 1) by omega,
        ↓reduceDIte, ↓reduceIte, show m + a.val - m = a.val by omega] at this
      rw [this, mul_smul]
    simp_rw [this]
    rw [← Finset.smul_sum, hv_b2, smul_smul]
  rw [hs1, hsm, hs2, hxm_eq,
    show (⟨0, _⟩ : Fin (2 ^ (i + 1))) = ⟨0, by omega⟩ from rfl,
    show x ⟨2 ^ (i + 1) - 1, by omega⟩ = x2 ⟨m - 1, by omega⟩ by
      congr 1; exact Fin.ext (by dsimp; omega)]
  rw [show x1 ⟨0, by omega⟩ = x ⟨0, by omega⟩ from rfl]
  simp only [smul_add, smul_sub, smul_smul]
  have hx0_c : (q * sn * (z - 1)) • x ⟨0, by omega⟩ = (s2n * (z₂ - 1)) • x ⟨0, by omega⟩ := by
    rw [hv1]
  have hx2_c : (q * r * sn * ((κ - 1) / κ)) • x2 ⟨m - 1, by omega⟩ =
      (s2n * ((κ - 1) / κ)) • x2 ⟨m - 1, by omega⟩ := by rw [hv4]
  have hx1_c : (q * sn * ((κ - 1) / κ) + lmid / κ + q * r * sn * (z - 1)) • x1 ⟨m - 1, by omega⟩ = 0 := by
    rw [hv2, zero_smul]
  have hg1_c : (-lmid - q * r * sn * (z - 1) * psi κ y₂) • g1 ⟨m - 1, by omega⟩ = 0 := by
    rw [hv3, zero_smul]
  rw [show lmid * (1 / κ) = lmid / κ by ring, ← mul_assoc (q * r * sn) (z - 1) (psi κ y₂)]
  calc (q * sn * (z - 1)) • x ⟨0, by omega⟩ + (q * sn * ((κ - 1) / κ)) • x1 ⟨m - 1, by omega⟩ +
        ((lmid / κ) • x1 ⟨m - 1, by omega⟩ - lmid • g1 ⟨m - 1, by omega⟩) +
        ((q * r * sn * (z - 1)) • x1 ⟨m - 1, by omega⟩ -
          (q * r * sn * (z - 1) * psi κ y₂) • g1 ⟨m - 1, by omega⟩ +
          (q * r * sn * ((κ - 1) / κ)) • x2 ⟨m - 1, by omega⟩)
      = (q * sn * (z - 1)) • x ⟨0, by omega⟩ +
        (q * sn * ((κ - 1) / κ) + lmid / κ + q * r * sn * (z - 1)) • x1 ⟨m - 1, by omega⟩ +
        (-lmid - q * r * sn * (z - 1) * psi κ y₂) • g1 ⟨m - 1, by omega⟩ +
        (q * r * sn * ((κ - 1) / κ)) • x2 ⟨m - 1, by omega⟩ := by
          simp only [add_smul, sub_smul, neg_smul]; abel
    _ = (s2n * (z₂ - 1)) • x ⟨0, by omega⟩ + (s2n * ((κ - 1) / κ)) • x2 ⟨m - 1, by omega⟩ := by
          rw [hx0_c, hx1_c, hg1_c, hx2_c, add_zero, add_zero]

private lemma glue_quad_reidx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (i m : ℕ) (h2m : 2 ^ (i + 1) = 2 * m)
    (lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (x g : Fin (2 ^ (i + 1)) → E)
    (xext gext : Fin (2 ^ (i + 1) + 1) → E)
    (xe ge : Fin (2 * m + 1) → E)
    (hxext : ∀ a, xext a = if h : a.val < 2 ^ (i + 1) then x ⟨a.val, h⟩ else 0)
    (hgext : ∀ a, gext a = if h : a.val < 2 ^ (i + 1) then g ⟨a.val, h⟩ else 0)
    (hxe : ∀ a, xe a = if h : a.val < 2 * m then x ⟨a.val, by omega⟩ else 0)
    (hge : ∀ a, ge a = if h : a.val < 2 * m then g ⟨a.val, by omega⟩ else 0) :
    ∑ a : Fin (2 ^ (i + 1) + 1), ∑ b : Fin (2 ^ (i + 1) + 1),
      lam' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * Pok κ (xext a) (gext a) (xext b) (gext b) =
    ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      lam' a b * Pok κ (xe a) (ge a) (xe b) (ge b) := by
  have hx : ∀ a : Fin (2 ^ (i + 1) + 1), xext a = xe ⟨a.val, by omega⟩ := fun a => by
    rw [hxext, hxe]
    by_cases h : a.val < 2 ^ (i + 1)
    · rw [dif_pos h, dif_pos (by dsimp; omega)]
    · rw [dif_neg h, dif_neg (by dsimp; omega)]
  have hg : ∀ a : Fin (2 ^ (i + 1) + 1), gext a = ge ⟨a.val, by omega⟩ := fun a => by
    rw [hgext, hge]
    by_cases h : a.val < 2 ^ (i + 1)
    · rw [dif_pos h, dif_pos (by dsimp; omega)]
    · rw [dif_neg h, dif_neg (by dsimp; omega)]
  refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun a => ?_
  refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun b => ?_
  rw [hx a, hg a, hx b, hg b]; rfl

private def glueBase (m : ℕ) (q c : ℝ) (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (a b : Fin (2 * m + 1)) : ℝ :=
  if ha1 : a.val < m then
    if hb1 : b.val < m then q * σ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    else if _hb2 : b.val < 2 * m then 0
    else q * σ ⟨a.val, by omega⟩ ⟨m, by omega⟩
  else if ha2 : a.val < 2 * m then
    if hb1 : b.val < m then 0
    else if hb2 : b.val < 2 * m then c * σ ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
    else c * σ ⟨a.val - m, by omega⟩ ⟨m, by omega⟩
  else
    if hb1 : b.val < m then q * σ ⟨m, by omega⟩ ⟨b.val, by omega⟩
    else if hb2 : b.val < 2 * m then c * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩
    else 0

private def glueDelta (m : ℕ) (κ y₂ q r axi c p lmid bz gz bz₂ gz₂ : ℝ)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (a b : Fin (2 * m + 1)) : ℝ :=
  (if a.val = m - 1 ∧ b.val = 2 * m - 1 then p else 0) +
  (if a.val = 2 * m - 1 ∧ b.val = m - 1 then κ * y₂ * p else 0) +
  (if a.val = m - 1 ∧ b.val = 2 * m then -q * bz else 0) +
  (if a.val = 2 * m ∧ b.val = m - 1 then lmid - q * gz else 0) +
  (if a.val = 2 * m - 1 ∧ b.val = 2 * m then bz₂ - c * bz else 0) +
  (if a.val = 2 * m ∧ b.val = 2 * m - 1 then gz₂ - c * gz else 0) +
  (if a.val = m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
  (if a.val = 2 * m - 1 ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then r * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0) +
  (if a.val = 2 * m ∧ m ≤ b.val ∧ b.val < 2 * m - 1 then -(1 + r) * axi * σ ⟨m, by omega⟩ ⟨b.val - m, by omega⟩ else 0)

private lemma silverCert_succ_quad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (i m : ℕ) (hm_eq : m = 2 ^ i) (hm : 1 ≤ m) (h2m : 2 ^ (i + 1) = 2 * m)
    (z y₂ z₂ τ τ₂ q r axi c p lmid sn bz gz bz₂ gz₂ : ℝ)
    (hz0 : 0 < z) (hz1 : z < 1) (hq_def : q = τ₂ / τ) (hτ_def : τ = ((1 - z) / (1 + z)) ^ 2)
    (hrate_next : rate κ (i + 1) = τ₂)
    (hz_eq : silver κ i = z) (hy₂_eq : silverY κ (i + 1) = y₂) (hz₂_eq : silver κ (i + 1) = z₂)
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (base : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (delta : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hlam_def : ∀ a b, lam' a b = base a b + delta a b)
    (hbase_def : ∀ a b, base a b = glueBase m q c σ a b)
    (hdelta_def : ∀ a b, delta a b = glueDelta m κ y₂ q r axi c p lmid bz gz bz₂ gz₂ σ a b)
    (hlast_last : σ ⟨m, by omega⟩ ⟨m, by omega⟩ = 0)
    (hrow_sum : ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ = sn * (κ * z - 1))
    (hvec_inv : ∀ (x g : Fin m → E),
      (∀ t : ℕ, (ht : t + 1 < m) →
        x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g ⟨t, by omega⟩) →
      ∑ a : Fin (m - 1), σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ • ((1 / κ) • x ⟨a.val, by omega⟩ - g ⟨a.val, by omega⟩) =
      sn • ((z - 1) • x ⟨0, by omega⟩ + ((κ - 1) / κ) • x ⟨m - 1, by omega⟩))
    (hquad : ∀ (x g : Fin m → E),
      (∀ t : ℕ, (ht : t + 1 < m) →
        x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g ⟨t, by omega⟩) →
      let xn := x ⟨m - 1, by omega⟩ - (silverSched κ i).getD (m - 1) 0 • g ⟨m - 1, by omega⟩
      let xext : Fin (m + 1) → E := fun a => if h : a.val < m then x ⟨a.val, h⟩ else 0
      let gext : Fin (m + 1) → E := fun a => if h : a.val < m then g ⟨a.val, h⟩ else 0
      τ * ‖x ⟨0, by omega⟩‖ ^ 2 - ‖xn‖ ^ 2 =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), σ a b * Pok κ (xext a) (gext a) (xext b) (gext b))
    (hglue_P : ∀ (x₁ g₁ x₂ g₂ : E),
      let xm := x₁ - psi κ y₂ • g₁;
      let xmp := x₁ - psi κ z • g₁;
      let xn := x₂ - psi κ z₂ • g₂;
      let xnp := x₂ - psi κ z • g₂;
      let vec := sn • ((z - 1) • xm + ((κ - 1) / κ) • x₂);
      -q * (bz * Pok κ x₁ g₁ 0 0 + gz * Pok κ 0 0 x₁ g₁) -
      c * (bz * Pok κ x₂ g₂ 0 0 + gz * Pok κ 0 0 x₂ g₂) +
      bz₂ * Pok κ x₂ g₂ 0 0 + gz₂ * Pok κ 0 0 x₂ g₂ +
      lmid * Pok κ 0 0 x₁ g₁ + p * Pok κ x₁ g₁ x₂ g₂ + κ * y₂ * p * Pok κ x₂ g₂ x₁ g₁ +
      axi * (sn * (κ * z - 1) * (-(1 / κ) * ‖x₁‖ ^ 2 - ‖g₁‖ ^ 2 + (2 / κ) * inner ℝ g₁ x₁ +
                        r * (-(1 / κ) * ‖x₂‖ ^ 2 - ‖g₂‖ ^ 2 + (2 / κ) * inner ℝ g₂ x₂)) +
             2 * inner ℝ (x₁ - g₁) vec + 2 * r * inner ℝ (x₂ - g₂) vec) =
      q * ‖xmp‖ ^ 2 - c * τ * ‖xm‖ ^ 2 + c * ‖xnp‖ ^ 2 - ‖xn‖ ^ 2)
    (x g : Fin (2 ^ (i + 1)) → E)
    (htraj : ∀ t : ℕ, (ht : t + 1 < 2 ^ (i + 1)) →
      x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (silverSched κ (i + 1)).getD t 0 • g ⟨t, by omega⟩) :
    let xn := x ⟨2 ^ (i + 1) - 1, by omega⟩ -
              (silverSched κ (i + 1)).getD (2 ^ (i + 1) - 1) 0 • g ⟨2 ^ (i + 1) - 1, by omega⟩;
    let xext : Fin (2 ^ (i + 1) + 1) → E := fun a => if h : a.val < 2 ^ (i + 1) then x ⟨a.val, h⟩ else 0;
    let gext : Fin (2 ^ (i + 1) + 1) → E := fun a => if h : a.val < 2 ^ (i + 1) then g ⟨a.val, h⟩ else 0;
    rate κ (i + 1) * ‖x ⟨0, by omega⟩‖ ^ 2 - ‖xn‖ ^ 2 =
      ∑ a : Fin (2 ^ (i + 1) + 1), ∑ b : Fin (2 ^ (i + 1) + 1),
        lam' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * Pok κ (xext a) (gext a) (xext b) (gext b) := by
  intro xn xext gext
  let x1 : Fin m → E := fun a => x ⟨a.val, by omega⟩
  let g1 : Fin m → E := fun a => g ⟨a.val, by omega⟩
  let x2 : Fin m → E := fun a => x ⟨m + a.val, by omega⟩
  let g2 : Fin m → E := fun a => g ⟨m + a.val, by omega⟩
  have htr1 : ∀ t : ℕ, (ht : t + 1 < m) →
      x1 ⟨t + 1, ht⟩ = x1 ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g1 ⟨t, by omega⟩ := by
    intro t ht; have h := htraj t (by omega)
    rw [silverSched_getD_succ_left κ i t (by omega)] at h; exact h
  have htr2 : ∀ t : ℕ, (ht : t + 1 < m) →
      x2 ⟨t + 1, ht⟩ = x2 ⟨t, by omega⟩ - (silverSched κ i).getD t 0 • g2 ⟨t, by omega⟩ := by
    intro t ht; have h := htraj (m + t) (by omega)
    rw [show (silverSched κ (i + 1)).getD (m + t) 0 = (silverSched κ i).getD t 0 by
      rw [hm_eq]; exact silverSched_getD_succ_right κ i t (by omega)] at h
    simpa only [x2, g2, show m + (t + 1) = m + t + 1 by omega] using h
  have hxm_eq : x2 ⟨0, by omega⟩ = x1 ⟨m - 1, by omega⟩ - psi κ y₂ • g1 ⟨m - 1, by omega⟩ := by
    have h := htraj (m - 1) (by omega)
    rw [show (silverSched κ (i + 1)).getD (m - 1) 0 = psi κ y₂ by
      rw [hm_eq, silverSched_getD_succ_mid κ i, hy₂_eq]] at h
    simpa only [x2, x1, g1, show m + 0 = m by omega, show m - 1 + 1 = m by omega] using h
  have hxn_eq : xn = x2 ⟨m - 1, by omega⟩ - psi κ z₂ • g2 ⟨m - 1, by omega⟩ := by
    dsimp only [xn]
    rw [silverSched_last κ (i + 1), hz₂_eq]
    congr 1
    · exact congrArg x (Fin.ext (by dsimp; omega))
    · congr 1; exact congrArg g (Fin.ext (by dsimp; omega))
  let xe : Fin (2 * m + 1) → E := fun a => if h : a.val < 2 * m then x ⟨a.val, by omega⟩ else 0
  let ge : Fin (2 * m + 1) → E := fun a => if h : a.val < 2 * m then g ⟨a.val, by omega⟩ else 0
  let xe1 : Fin (m + 1) → E := fun a => if h : a.val < m then x1 ⟨a.val, h⟩ else 0
  let ge1 : Fin (m + 1) → E := fun a => if h : a.val < m then g1 ⟨a.val, h⟩ else 0
  let xe2 : Fin (m + 1) → E := fun a => if h : a.val < m then x2 ⟨a.val, h⟩ else 0
  let ge2 : Fin (m + 1) → E := fun a => if h : a.val < m then g2 ⟨a.val, h⟩ else 0
  have hreidx : ∑ a : Fin (2 ^ (i + 1) + 1), ∑ b : Fin (2 ^ (i + 1) + 1),
      lam' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * Pok κ (xext a) (gext a) (xext b) (gext b) =
      ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
        lam' a b * Pok κ (xe a) (ge a) (xe b) (ge b) :=
    glue_quad_reidx κ i m h2m lam' x g xext gext xe ge
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hbase_sum : ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      base a b * Pok κ (xe a) (ge a) (xe b) (ge b) =
      q * (τ * ‖x1 ⟨0, by omega⟩‖ ^ 2 - ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2) +
      c * (τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 - ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2) := by
    have hq1 := hquad x1 g1 htr1
    have hq2 := hquad x2 g2 htr2
    dsimp only at hq1 hq2
    have hlast_i : (silverSched κ i).getD (m - 1) 0 = psi κ z := by
      rw [hm_eq, silverSched_last κ i, hz_eq]
    rw [hlast_i] at hq1 hq2
    exact glue_base_sum m κ q c τ z σ base (fun a b => by rw [hbase_def]; rfl) hlast_last hm
      x1 g1 x2 g2 xe ge xe1 ge1 xe2 ge2 hq1 hq2
      (fun a => by dsimp only [xe, xe1, x1]; rw [dif_pos (by omega), dif_pos (show a.castSucc.val < m from a.isLt)]; rfl)
      (fun a => by dsimp only [ge, ge1, g1]; rw [dif_pos (by omega), dif_pos (show a.castSucc.val < m from a.isLt)]; rfl)
      (fun a => by dsimp only [xe, xe2, x2]; rw [dif_pos (by omega), dif_pos (show a.castSucc.val < m from a.isLt)]; rfl)
      (fun a => by dsimp only [ge, ge2, g2]; rw [dif_pos (by omega), dif_pos (show a.castSucc.val < m from a.isLt)]; rfl)
      (by dsimp only [xe]; rw [dif_neg (by omega)])
      (by dsimp only [ge]; rw [dif_neg (by omega)])
      (by dsimp only [xe1]; rw [dif_neg (by omega)])
      (by dsimp only [ge1]; rw [dif_neg (by omega)])
      (by dsimp only [xe2]; rw [dif_neg (by omega)])
      (by dsimp only [ge2]; rw [dif_neg (by omega)])
  have hdelta_sum : ∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      delta a b * Pok κ (xe a) (ge a) (xe b) (ge b) =
      q * ‖x1 ⟨m - 1, by omega⟩ - psi κ z • g1 ⟨m - 1, by omega⟩‖ ^ 2 -
      c * τ * ‖x2 ⟨0, by omega⟩‖ ^ 2 +
      c * ‖x2 ⟨m - 1, by omega⟩ - psi κ z • g2 ⟨m - 1, by omega⟩‖ ^ 2 -
      ‖xn‖ ^ 2 := by
    have hterm := hglue_P (x1 ⟨m - 1, by omega⟩) (g1 ⟨m - 1, by omega⟩)
      (x2 ⟨m - 1, by omega⟩) (g2 ⟨m - 1, by omega⟩)
    dsimp only at hterm
    rw [← hxm_eq, ← hxn_eq] at hterm
    exact glue_delta_sum m hm κ z y₂ z₂ τ q r axi c p lmid sn bz gz bz₂ gz₂ σ delta
      (fun a b => by rw [hdelta_def]; rfl) x1 g1 x2 g2 xn xe ge
      (fun a => by dsimp only [xe, x1]; rw [dif_pos (by omega)])
      (fun a => by dsimp only [ge, g1]; rw [dif_pos (by omega)])
      (fun a => by dsimp only [xe, x2]; rw [dif_pos (by omega)])
      (fun a => by dsimp only [ge, g2]; rw [dif_pos (by omega)])
      (by dsimp only [xe]; rw [dif_neg (by omega)])
      (by dsimp only [ge]; rw [dif_neg (by omega)])
      hrow_sum (hvec_inv x2 g2 htr2) hxm_eq hxn_eq hterm
  rw [hreidx]
  simp_rw [hlam_def, add_mul, Finset.sum_add_distrib]
  rw [hbase_sum, hdelta_sum, hrate_next]
  have hqτ : q * τ = τ₂ := by
    rw [hq_def]; apply div_mul_cancel₀
    rw [hτ_def]
    have h1 : 0 < 1 - z := by linarith only [hz1]
    have h2 : 0 < 1 + z := by linarith only [hz0]
    positivity
  rw [show x1 ⟨0, by omega⟩ = x ⟨0, by omega⟩ from rfl]
  linear_combination -hqτ * ‖x ⟨0, by omega⟩‖ ^ 2

private lemma glue_entries (i m : ℕ) (hm : 1 ≤ m) (h2m : 2 ^ (i + 1) = 2 * m)
    (κ z z₂ y₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig : ℝ)
    (hc_sub : c - (1 + r) * axi = q * r)
    (hsum_id : (1 + r) * q * sum_sig + lmid = s2n * (κ * z₂ - 1))
    (hss : sum_sig = sn * (κ * z - 1))
    (σ : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hcol0 : ∀ a : Fin (m + 1), a.val < m - 1 → σ a ⟨m, by omega⟩ = 0)
    (hlast_col : σ ⟨m - 1, by omega⟩ ⟨m, by omega⟩ = bz)
    (hlast_row : σ ⟨m, by omega⟩ ⟨m - 1, by omega⟩ = gz)
    (hrow_sum : ∑ j : Fin (m - 1), σ ⟨m, by omega⟩ ⟨j.val, by omega⟩ = sn * (κ * z - 1))
    (base delta lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hlam_def : ∀ a b, lam' a b = base a b + delta a b)
    (hbase_def : ∀ a b, base a b = glueBase m q c σ a b)
    (hdelta_def : ∀ a b, delta a b = glueDelta m κ y₂ q r axi c p lmid bz gz bz₂ gz₂ σ a b) :
    (∀ a : Fin (2 * m - 1),
      lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ =
        if h1 : a.val < m - 1 then q * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩
        else if a.val = m - 1 then lmid
        else q * r * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩) ∧
    (∀ a : Fin (2 ^ (i + 1) + 1), a.val < 2 ^ (i + 1) - 1 →
      lam' ⟨a.val, by omega⟩ ⟨2 ^ (i + 1), by omega⟩ = 0) ∧
    lam' ⟨2 ^ (i + 1), by omega⟩ ⟨2 ^ (i + 1), by omega⟩ = 0 ∧
    lam' ⟨2 ^ (i + 1) - 1, by omega⟩ ⟨2 ^ (i + 1), by omega⟩ = bz₂ ∧
    lam' ⟨2 ^ (i + 1), by omega⟩ ⟨2 ^ (i + 1) - 1, by omega⟩ = gz₂ ∧
    ∑ a : Fin (2 ^ (i + 1) - 1), lam' ⟨2 ^ (i + 1), by omega⟩ ⟨a.val, by omega⟩ = s2n * (κ * z₂ - 1) := by
  have hlast_row_val : ∀ a : Fin (2 * m - 1),
      lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ =
        if h1 : a.val < m - 1 then q * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩
        else if a.val = m - 1 then lmid
        else q * r * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩ := by
    intro a
    rw [hlam_def, hbase_def, hdelta_def, glueBase, glueDelta]
    by_cases h1 : a.val < m - 1
    · simp only [h1, ↓reduceDIte,
        show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, show a.val < m by omega,
        show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
        show ¬(a.val = m - 1) by omega, show ¬(a.val = 2 * m - 1) by omega,
        show ¬(m ≤ a.val) by omega, and_false, false_and, ↓reduceIte, add_zero]
    · by_cases h2 : a.val = m - 1
      · simp only [h2, ↓reduceDIte, ↓reduceIte,
          show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, show m - 1 < m by omega,
          show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
          show ¬(m - 1 = 2 * m - 1) by omega, show ¬(m ≤ m - 1) by omega,
          lt_irrefl, and_true, and_false, false_and, add_zero]
        rw [hlast_row]; ring
      · have hmid : m ≤ a.val ∧ a.val < 2 * m - 1 := by omega
        simp only [h1, h2, hmid, ↓reduceDIte, ↓reduceIte,
          show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, show ¬(a.val < m) by omega,
          show a.val < 2 * m by omega, show ¬(2 * m = m - 1) by omega,
          show ¬(2 * m = 2 * m - 1) by omega, show ¬(a.val = 2 * m - 1) by omega,
          and_true, and_false, false_and, add_zero, zero_add]
        linear_combination hc_sub * σ ⟨m, by omega⟩ ⟨a.val - m, by omega⟩
  refine ⟨hlast_row_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha_val : a.val < 2 * m - 1 := by omega
    have h2m_fin : (⟨2 ^ (i + 1), by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
      Fin.ext (by dsimp; exact h2m)
    rw [h2m_fin, hlam_def, hbase_def, hdelta_def, glueBase, glueDelta]
    by_cases ha1 : a.val < m
    · simp only [ha1, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte,
        show ¬(a.val = 2 * m - 1) by omega, show ¬(a.val = 2 * m) by omega,
        show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
        show ¬(2 * m < 2 * m - 1) by omega,
        and_true, and_false, ↓reduceIte, add_zero, zero_add]
      by_cases ham : a.val = m - 1
      · have : (⟨a.val, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; exact ham)
        rw [if_pos ham, this, hlast_col]; ring
      · rw [if_neg ham, hcol0 _ (by dsimp; omega), mul_zero, add_zero]
    · have ha2 : a.val < 2 * m := by omega
      simp only [ha1, ha2, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega, ↓reduceDIte,
        show ¬(a.val = m - 1) by omega, show ¬(a.val = 2 * m - 1) by omega,
        show ¬(a.val = 2 * m) by omega, show ¬(2 * m = 2 * m - 1) by omega,
        show ¬(2 * m = m - 1) by omega, show ¬(2 * m < 2 * m - 1) by omega,
        and_false, false_and, ↓reduceIte, add_zero]
      rw [hcol0 _ (by dsimp; omega), mul_zero]
  · rw [hlam_def, hbase_def, hdelta_def, glueBase, glueDelta]
    simp only [h2m, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega,
      show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
      show ¬(2 * m < 2 * m - 1) by omega, ↓reduceDIte, ↓reduceIte, and_false, false_and, add_zero]
  · rw [hlam_def, hbase_def, hdelta_def, glueBase, glueDelta]
    simp only [h2m, show ¬(2 * m - 1 < m) by omega,
      show 2 * m - 1 < 2 * m by omega, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega,
      show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
      show ¬(2 * m = 2 * m - 1) by omega, show ¬(2 * m = m - 1) by omega,
      show ¬(2 * m < 2 * m - 1) by omega, ↓reduceDIte, ↓reduceIte, and_true, and_false,
      add_zero, zero_add]
    have : (⟨2 * m - 1 - m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [this, hlast_col]; ring
  · rw [hlam_def, hbase_def, hdelta_def, glueBase, glueDelta]
    simp only [h2m, show ¬(2 * m < m) by omega, show ¬(2 * m < 2 * m) by omega,
      show ¬(2 * m - 1 < m) by omega, show 2 * m - 1 < 2 * m by omega,
      show ¬(2 * m = m - 1) by omega, show ¬(2 * m = 2 * m - 1) by omega,
      show ¬(2 * m - 1 = m - 1) by omega, show ¬(2 * m - 1 = 2 * m) by omega,
      show ¬(2 * m - 1 < 2 * m - 1) by omega, ↓reduceDIte, ↓reduceIte, and_true, and_false,
      add_zero, zero_add]
    have : (⟨2 * m - 1 - m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [this, hlast_row]; ring
  · have heq : ∑ a : Fin (2 ^ (i + 1) - 1), lam' ⟨2 ^ (i + 1), by omega⟩ ⟨a.val, by omega⟩ =
        ∑ a : Fin (2 * m - 1), lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun a => by
        congr 1; exact Fin.ext (by dsimp; exact h2m)
    rw [heq, sum_2m_split hm (fun a : Fin (2 * m - 1) => lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩)]
    have hs1 : ∑ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ =
        q * (sn * (κ * z - 1)) := by
      have : ∀ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨a.val, by omega⟩ =
          q * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ := fun a => by
        have := hlast_row_val ⟨a.val, by omega⟩; simpa [a.isLt] using this
      simp_rw [this]; rw [← Finset.mul_sum]; exact congrArg (q * ·) hrow_sum
    have hsm : lam' ⟨2 * m, by omega⟩ ⟨m - 1, by omega⟩ = lmid := by
      have := hlast_row_val ⟨m - 1, by omega⟩; simpa using this
    have hs2 : ∑ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨m + a.val, by omega⟩ =
        q * r * (sn * (κ * z - 1)) := by
      have : ∀ a : Fin (m - 1), lam' ⟨2 * m, by omega⟩ ⟨m + a.val, by omega⟩ =
          q * r * σ ⟨m, by omega⟩ ⟨a.val, by omega⟩ := fun a => by
        have := hlast_row_val ⟨m + a.val, by omega⟩
        simp only [show ¬(m + a.val < m - 1) by omega, show ¬(m + a.val = m - 1) by omega,
          ↓reduceDIte, ↓reduceIte] at this
        simpa [show m + a.val - m = a.val by omega] using this
      simp_rw [this]; rw [← Finset.mul_sum]; exact congrArg ((q * r) * ·) hrow_sum
    rw [hs1, hsm, hs2]; rw [hss] at hsum_id; linarith only [hsum_id]

private noncomputable def silverCert_succ (κ : ℝ) (hκ : 1 < κ) (i : ℕ)
    (cert : IsSilverCert κ i) : IsSilverCert κ (i + 1) := by
  let m : ℕ := 2 ^ i
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have h2m : 2 ^ (i + 1) = 2 * m := by rw [pow_succ]; ring
  let z := silver κ i
  obtain ⟨hlo, _, hstr⟩ := silver_bounds_aux κ hκ.le i
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hlo
  have hz1 : z < 1 := hstr hκ
  let ξ := 1 - z
  let R := ξ + Real.sqrt (1 + ξ ^ 2)
  let y₂ := z / R
  let z₂ := z * R
  have hy₂_eq : silverY κ (i + 1) = y₂ := rfl
  have hz₂_eq : silver κ (i + 1) = z₂ := rfl
  let τ := ((1 - z) / (1 + z)) ^ 2
  let τ₂ := ((1 - z₂) / (1 + z₂)) ^ 2
  let q := τ₂ / τ
  let r := (1 - z) / (1 - z₂)
  let axi := q * (z₂ + z) / (z₂ - z)
  let c := q * r + (1 + r) * axi
  let p := τ₂ / (1 - z) * (z₂ + z) / (z₂ - z)
  let lmid := τ₂ / (1 - z) * (1 + κ * y₂)
  let sn := (1 - z) / (1 + z) ^ 2
  let s2n := (1 - z₂) / (1 + z₂) ^ 2
  let bz := 2 * κ * z / (1 + z) ^ 2
  let gz := (1 + (κ - 1) * z + κ * z ^ 2) / (1 + z) ^ 2
  let bz₂ := 2 * κ * z₂ / (1 + z₂) ^ 2
  let gz₂ := (1 + (κ - 1) * z₂ + κ * z₂ ^ 2) / (1 + z₂) ^ 2
  let sum_sig := sn * (κ * z - 1)
  obtain ⟨hq_pos, hr_pos, haxi_pos, hc_pos, hp_pos, hlmid_pos, hbz2_pos, hgz2_pos, hy2_pos,
    hv1, hv2, hv3, hv4, hsum_id, hfm1, hfn1, hfn, hglue_P⟩ :=
    silverCert_glue_alg κ z hκ hz0 hz1 ξ R y₂ z₂ τ τ₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let σ := cert.lam
  -- Base matrix `q * Block1 + c * Block2` and sparse delta matrix!
  let base : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := glueBase m q c σ
  let delta : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ :=
    glueDelta m κ y₂ q r axi c p lmid bz gz bz₂ gz₂ σ
  let lam' : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := fun a b => base a b + delta a b
  have hcol0 : ∀ a : Fin (m + 1), a.val < m - 1 → σ a ⟨m, by omega⟩ = 0 := cert.col_zero
  have hlast_col : σ ⟨m - 1, by omega⟩ ⟨m, by omega⟩ = bz := cert.last_col
  have hlast_row : σ ⟨m, by omega⟩ ⟨m - 1, by omega⟩ = gz := cert.last_row
  have hlast_last : σ ⟨m, by omega⟩ ⟨m, by omega⟩ = 0 := cert.last_last
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hc_sub : c - (1 + r) * axi = q * r := by dsimp only [c]; ring
  have hlam_nn : ∀ a b, 0 ≤ lam' a b :=
    glue_lam_nonneg m hm κ y₂ q r axi c p lmid bz gz bz₂ gz₂
      hκ0 hy2_pos hq_pos hr_pos haxi_pos hc_pos hp_pos hlmid_pos hbz2_pos hgz2_pos
      hc_sub σ cert.nonneg hcol0 hlast_col hlast_row lam' (fun _ _ => rfl)
  have hbase_flow : ∀ a, ∑ b, base a b = ∑ b, base b a :=
    glue_base_flow m hm q c σ base (fun _ _ => rfl) cert.flow hlast_last
  have hsum_mid : ∑ b : Fin m, (if m ≤ m + b.val ∧ m + b.val < 2 * m - 1
      then σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ else 0) = sn * (κ * z - 1) := by
    rw [sum_fin_pred_add_last hm]
    simp only [show ¬(m + (m - 1) < 2 * m - 1) by omega, and_false, ↓reduceIte, add_zero]
    have hcongr : ∀ b : Fin (m - 1),
        (if m ≤ m + b.val ∧ m + b.val < 2 * m - 1 then σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ else 0) =
        σ ⟨m, by omega⟩ ⟨b.val, by omega⟩ := fun b => if_pos ⟨by omega, by omega⟩
    simp only [hcongr]
    exact cert.row_sum
  have hdelta_flow : ∀ a, ∑ b, delta a b = ∑ b, delta b a :=
    glue_delta_flow m hm κ y₂ q r axi c p lmid bz gz bz₂ gz₂ sum_sig σ delta
      (fun _ _ => rfl) hsum_mid hfm1 hfn1 hfn
  obtain ⟨hlast_row_val, hcol_z', hlast_last', hlast_col', hlast_row', hrow_sum'⟩ :=
    glue_entries i m hm h2m κ z z₂ y₂ q r axi c p lmid sn s2n bz gz bz₂ gz₂ sum_sig
      hc_sub hsum_id rfl σ hcol0 hlast_col hlast_row cert.row_sum base delta lam'
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨fun a b => lam' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩, ?_, ?_,
    hcol_z', hlast_last', hlast_col', hlast_row', hrow_sum', ?_, ?_⟩
  · intro a b; exact hlam_nn _ _
  · intro a
    have hb := hbase_flow ⟨a.val, by omega⟩
    have hd := hdelta_flow ⟨a.val, by omega⟩
    have heq : ∀ (F : Fin (2 * m + 1) → ℝ),
        ∑ b : Fin (2 ^ (i + 1) + 1), F ⟨b.val, by omega⟩ = ∑ b : Fin (2 * m + 1), F b := fun F =>
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [heq (fun b => lam' ⟨a.val, by omega⟩ b), heq (fun b => lam' b ⟨a.val, by omega⟩)]
    simp only [lam', Finset.sum_add_distrib]
    linarith only [hb, hd]
  · intro E _ _ x g htraj
    exact silverCert_succ_vec_inv κ i m rfl hm h2m z y₂ z₂ q r sn s2n lmid σ lam'
      hlast_row_val hv1 hv2 hv3 hv4 hy₂_eq (cert.vec_inv E) x g htraj
  · intro E _ _ x g htraj
    exact silverCert_succ_quad_eq κ i m rfl hm h2m z y₂ z₂ τ τ₂ q r axi c p lmid sn bz gz bz₂ gz₂
      hz0 hz1 rfl rfl rfl rfl hy₂_eq hz₂_eq σ base delta lam'
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hlast_last cert.row_sum
      (cert.vec_inv E) (cert.quad_eq E) (hglue_P) x g htraj

private lemma silverCert_all.{u} (κ : ℝ) (hκ : 1 < κ) (i : ℕ) : Nonempty (IsSilverCert.{u} κ i) := by
  induction i with
  | zero => exact ⟨silverCert_zero.{u} κ hκ⟩
  | succ i ih => exact ih.elim fun c => ⟨silverCert_succ.{u} κ hκ i c⟩

private lemma part3.{u} (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (i : ℕ) (f : E → ℝ) (g : E → E) (xstar x₀ : E)
    (hκ : 1 ≤ κ) (hcond : IsKappaConditioned κ f g) (hgs : g xstar = 0) :
    (∀ x : E, f xstar ≤ f x ∧ (f x = f xstar → x = xstar)) ∧
    ‖gdRun ((silverSched κ i).map (fun α => α / κ)) g x₀ - xstar‖ ^ 2 ≤
      rate κ i * ‖x₀ - xstar‖ ^ 2 := by
  have hmin : ∀ x : E, f xstar ≤ f x ∧ (f x = f xstar → x = xstar) := by
    intro x
    have hlo := (hcond xstar (x - xstar)).1
    rw [show xstar + (x - xstar) = x by abel, hgs, inner_zero_right, sub_zero] at hlo
    constructor
    · linarith [sq_nonneg ‖x - xstar‖]
    · intro heq
      have h0 : ‖x - xstar‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  refine ⟨hmin, ?_⟩
  by_cases heq : κ = 1
  · subst heq
    have hgid : ∀ u : E, g u = u - xstar := by
      intro u
      have hfval : ∀ w : E, f w - f xstar = (1 / 2 : ℝ) * ‖w - xstar‖ ^ 2 := by
        intro w
        obtain ⟨hlo, hhi⟩ := hcond xstar (w - xstar)
        rw [show xstar + (w - xstar) = w by abel, hgs, inner_zero_right, sub_zero] at hlo hhi
        linarith
      have hzero : ∀ v : E, inner ℝ v (u - xstar - g u) = 0 := by
        intro v
        obtain ⟨hlo, hhi⟩ := hcond u v
        have h1 := hfval (u + v)
        have h2 := hfval u
        have hnorm : ‖(u + v) - xstar‖ ^ 2 = ‖u - xstar‖ ^ 2 + 2 * inner ℝ v (u - xstar) + ‖v‖ ^ 2 := by
          rw [show (u + v) - xstar = (u - xstar) + v by abel, norm_add_sq_real, real_inner_comm]
        rw [inner_sub_right]
        linarith
      have := hzero (u - xstar - g u)
      rw [real_inner_self_eq_norm_sq] at this
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
    have hsil1 : ∀ j : ℕ, silver 1 j = 1 := by
      intro j; induction j with
      | zero => simp [silver]
      | succ j ih => simp [silver, nextSilver, ih]
    have hsch1 : ∀ j : ℕ, ∀ α ∈ silverSched 1 j, α = 1 := by
      intro j α hα
      have hb := silverSched_mem_bounds 1 le_rfl j α hα
      linarith
    have hrun : ∀ s : List ℝ, s ≠ [] → (∀ α ∈ s, α = 1) →
        gdRun (s.map (fun α => α / 1)) g x₀ = xstar := by
      intro s hs hall
      cases s with
      | nil => exact absurd rfl hs
      | cons a tl =>
        have ha : a = 1 := hall a List.mem_cons_self
        have hrest : ∀ u : List ℝ, u.foldl (fun x η => x - η • g x) xstar = xstar := by
          intro u; induction u with
          | nil => rfl
          | cons b bs ih => simp only [List.foldl_cons, hgid xstar, sub_self, smul_zero, sub_zero]; exact ih
        dsimp [gdRun]
        simp only [List.map_cons, List.foldl_cons, ha, div_one, one_smul, hgid x₀,
          show x₀ - (x₀ - xstar) = xstar by abel]
        exact hrest _
    have hne : silverSched 1 i ≠ [] := by
      intro h; have := silverSched_len 1 i; rw [h] at this; simp at this
      exact Nat.ne_of_gt (Nat.two_pow_pos i) this.symm
    rw [hrun _ hne (hsch1 i), sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlt : 1 < κ := lt_of_le_of_ne hκ (Ne.symm heq)
  obtain ⟨cert⟩ := silverCert_all.{u} κ hlt i
  let s := silverSched κ i
  have hslen : s.length = 2 ^ i := silverSched_len κ i
  let xseq : ℕ → E := fun t => gdRun ((s.take t).map (fun α => α / κ)) g x₀ - xstar
  let gseq : ℕ → E := fun t => κ⁻¹ • g (xseq t + xstar)
  let fseq : ℕ → ℝ := fun t => (f (xseq t + xstar) - f xstar) / κ
  have hstep : ∀ t : ℕ, t < 2 ^ i → xseq (t + 1) = xseq t - s.getD t 0 • gseq t := by
    intro t ht
    have hlt_s : t < s.length := by rw [hslen]; exact ht
    have htake : s.take (t + 1) = s.take t ++ [s[t]] := List.take_succ_eq_append_getElem hlt_s
    dsimp only [xseq, gseq, gdRun]
    rw [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hg : s.getD t 0 = s[t] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s]; simp
    rw [hg, show (List.foldl (fun x η => x - η • g x) x₀ (List.map (fun α => α / κ) (s.take t)) - xstar) + xstar =
      List.foldl (fun x η => x - η • g x) x₀ (List.map (fun α => α / κ) (s.take t)) by abel]
    have hsmul : (s[t] / κ) • g (List.foldl (fun x η => x - η • g x) x₀ (List.map (fun α => α / κ) (s.take t))) =
        s[t] • (κ⁻¹ • g (List.foldl (fun x η => x - η • g x) x₀ (List.map (fun α => α / κ) (s.take t)))) := by
      rw [smul_smul, div_eq_mul_inv]
    rw [hsmul]; abel
  let x : Fin (2 ^ i) → E := fun a => xseq a.val
  let gv : Fin (2 ^ i) → E := fun a => gseq a.val
  have htraj : ∀ t : ℕ, (ht : t + 1 < 2 ^ i) →
      x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - s.getD t 0 • gv ⟨t, by omega⟩ :=
    fun t ht => hstep t (by omega)
  have hqeq := cert.quad_eq E x gv htraj
  dsimp only at hqeq
  have hxn_eq : x ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩ -
      s.getD (2 ^ i - 1) 0 • gv ⟨2 ^ i - 1, by have := @Nat.one_le_two_pow i; omega⟩ =
      gdRun (s.map (fun α => α / κ)) g x₀ - xstar := by
    have h := hstep (2 ^ i - 1) (by have := @Nat.one_le_two_pow i; omega)
    rw [show 2 ^ i - 1 + 1 = 2 ^ i by have := @Nat.one_le_two_pow i; omega] at h
    rw [← h]
    simp only [xseq, ← hslen, List.take_length]
  let xext : Fin (2 ^ i + 1) → E := fun a => if h : a.val < 2 ^ i then x ⟨a.val, h⟩ else 0
  let gext : Fin (2 ^ i + 1) → E := fun a => if h : a.val < 2 ^ i then gv ⟨a.val, h⟩ else 0
  let fext : Fin (2 ^ i + 1) → ℝ := fun a => if a.val < 2 ^ i then fseq a.val else 0
  have hf_cancel : ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
      cert.lam a b * (fext a - fext b) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∑ x_1 : Fin (2 ^ i + 1), (∑ b : Fin (2 ^ i + 1), cert.lam x_1 b) * fext x_1 =
        ∑ y : Fin (2 ^ i + 1), (∑ a : Fin (2 ^ i + 1), cert.lam a y) * fext y :=
      Finset.sum_congr rfl fun a _ => by rw [cert.flow a]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => cert.lam a b * fext b)]
    simp_rw [← Finset.sum_mul]
    rw [this, sub_self]
  have hpcoco_nn : ∀ a b : Fin (2 ^ i + 1),
      0 ≤ Pcoco κ (xext a) (fext a) (gext a) (xext b) (fext b) (gext b) := by
    intro a b
    let u : E := xext a + xstar
    let w : E := xext b + xstar
    have hfa : fext a = (f u - f xstar) / κ := by
      dsimp only [fext, fseq, u, xext, x]
      split_ifs <;> simp
    have hfb : fext b = (f w - f xstar) / κ := by
      dsimp only [fext, fseq, w, xext, x]
      split_ifs <;> simp
    have hga : gext a = κ⁻¹ • g u := by
      dsimp only [gext, gv, gseq, u, xext, x]
      split_ifs
      · rfl
      · simp [hgs]
    have hgb : gext b = κ⁻¹ • g w := by
      dsimp only [gext, gv, gseq, w, xext, x]
      split_ifs
      · rfl
      · simp [hgs]
    have hp := Pcoco_nonneg κ hlt f g hcond u w
    have hdiff_x : u - w = xext a - xext b := by dsimp [u, w]; abel
    have hdiff_f : f u / κ - f w / κ = fext a - fext b := by rw [hfa, hfb]; ring
    simp only [Pcoco, Pok] at hp ⊢
    rw [hdiff_x, hdiff_f, ← hga, ← hgb] at hp
    exact hp
  have hsum_nn : 0 ≤ ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
      cert.lam a b * Pok κ (xext a) (gext a) (xext b) (gext b) := by
    have heq_sum : ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
        cert.lam a b * Pcoco κ (xext a) (fext a) (gext a) (xext b) (fext b) (gext b) =
        ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
          cert.lam a b * Pok κ (xext a) (gext a) (xext b) (gext b) := by
      simp only [Pcoco, mul_add, Finset.sum_add_distrib]
      have h0 : ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
          cert.lam a b * (2 * (1 - 1 / κ) * (fext a - fext b)) =
          2 * (1 - 1 / κ) * ∑ a : Fin (2 ^ i + 1), ∑ b : Fin (2 ^ i + 1),
            cert.lam a b * (fext a - fext b) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h0, hf_cancel, mul_zero, zero_add]
    rw [← heq_sum]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (cert.nonneg a b) (hpcoco_nn a b)
  have hx0_eq : x ⟨0, by have := @Nat.one_le_two_pow i; omega⟩ = x₀ - xstar := by
    simp [x, xseq, gdRun]
  rw [hxn_eq, hx0_eq] at hqeq
  linarith

end OMA.P_arxiv_2309_07879_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879_c2.main :=
  ⟨OMA.P_arxiv_2309_07879_c2.part1,
   OMA.P_arxiv_2309_07879_c2.part2,
   OMA.P_arxiv_2309_07879_c2.part3,
   OMA.P_arxiv_2309_07879_c2.part4⟩
