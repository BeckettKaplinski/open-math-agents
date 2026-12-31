import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1

-- Credit: @charlesbreeze with Gemini Neon (Lean proof draft) and OpenAI GPT-6
-- (polynomial elimination, review, corrections and Lean verification).
-- Credit: @KoukiHama for this step, the three linear forms and the suggestion
-- to expand to first order modulo the product of the gcd and the overlap.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421834
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fddfa61cdae116cc22ec58448c3b4a68bb1928c/reductions/Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R3.H3.R1.H3.R1.lean
-- Credit: The Formal Conjectures Authors (Erdős 677), @phase-shift-lab,
-- @Valentinhse, @Ethan-prog-netizen (Ethan Cheung Wang) and @KoukiHama
-- for the statement and preceding reductions.
-- Source: https://www.erdosproblems.com/677
-- Background cited in the reduction: T. Julsgaard, §10.3, and
-- Wang, Erdős 677 Partial Results, §6, equations (44) and (48)–(49).
-- Source: https://aixiv.online/pdf/2612.03214v1

-- For n = b*p - a*q, eliminating the slope gives two polynomials S,T in x².
-- First order in g*t = 4*x-y controls the extra divisor of n*r/d beyond d.
-- The constant remainders force k to divide 540, 18480 or 124560 up to sign.
set_option maxHeartbeats 3200000 in
private lemma overlap_bound
    (x y p q g t n r d e k : ℤ)
    (a b L S T R M lin residual : ℤ)
    (hgx : g ∣ x) (hgy : g ∣ y) (hg_ne : g ≠ 0)
    (ht : g * t = 4 * x - y)
    (hA : (x ^ 2 - 4) * p - (y ^ 2 - 4) * q = 0)
    (hB : y * (y ^ 2 - 1) * (y ^ 2 - 9) * p - 4 * (x * (x ^ 2 - 1) * (x ^ 2 - 9)) * q = 0)
    (hn : n = b * p - a * q)
    (hnr_ne : n * r ≠ 0)
    (hqp : ∃ u v : ℤ, q * u + p * v = 1)
    (hd : d = (Int.gcd (n * r) t : ℤ))
    (hde : n * r = d * e)
    (hkd : k ∣ d) (hke : k ∣ e)
    (hT : T = a * (x ^ 2 - 4) - b * ((4 * x) ^ 2 - 4))
    (hId : 4 * b * (y * (y ^ 2 - 1) * (y ^ 2 - 9) * p -
          4 * (x * (x ^ 2 - 1) * (x ^ 2 - 9)) * q) -
        4 * x * L * b * ((x ^ 2 - 4) * p - (y ^ 2 - 4) * q) =
      n * (4 * (y * (y ^ 2 - 1) * (y ^ 2 - 9)) - 4 * x * L * (x ^ 2 - 4)) +
        q * (g * t * S + (g * t) ^ 2 * R))
    (hRes : M * S - lin * T = residual)
    (hRes_ne : b * r * residual ≠ 0)
    (hRes_le : |b * r * residual| ≤ 2 ^ 61) :
    k ≤ 2 ^ 61 := by
  have hd_nr : d ∣ n * r := by
    rw [hd]
    apply Int.gcd_dvd_left
  have hd_t : d ∣ t := by
    rw [hd]
    apply Int.gcd_dvd_right
  have hd_ne : d ≠ 0 := by
    intro hd0
    obtain ⟨z, hz⟩ := hd_nr
    rw [hd0, zero_mul] at hz
    exact hnr_ne hz
  have hkd_nr : k * d ∣ n * r := by
    obtain ⟨z, hz⟩ := hke
    refine ⟨z, ?_⟩
    rw [hde, hz]
    ring
  have hkd_t2 : k * d ∣ t ^ 2 := by
    have hkt : k ∣ t := dvd_trans hkd hd_t
    rw [sq]
    exact mul_dvd_mul hkt hd_t
  have hk_nr : k ∣ n * r := dvd_trans hkd hd_nr
  have hk_t : k ∣ t := dvd_trans hkd hd_t
  have hId0 : n * (4 * (y * (y ^ 2 - 1) * (y ^ 2 - 9)) - 4 * x * L * (x ^ 2 - 4)) +
      q * (g * t * S + (g * t) ^ 2 * R) = 0 := by
    rw [hA, hB] at hId
    simpa only [mul_zero, sub_self] using hId.symm
  have hgW : g ∣ 4 * (y * (y ^ 2 - 1) * (y ^ 2 - 9)) - 4 * x * L * (x ^ 2 - 4) := by
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hgy _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgx _) _) _
  obtain ⟨W, hW⟩ := hgW
  have hmul_g : g * (n * r * W + t * (q * r * S) + t ^ 2 * (g * q * r * R)) = 0 := by
    calc
      g * (n * r * W + t * (q * r * S) + t ^ 2 * (g * q * r * R))
        = r * (n * (g * W) + q * (g * t * S + (g * t) ^ 2 * R)) := by ring
      _ = r * (n * (4 * (y * (y ^ 2 - 1) * (y ^ 2 - 9)) - 4 * x * L * (x ^ 2 - 4)) +
            q * (g * t * S + (g * t) ^ 2 * R)) := by rw [← hW]
      _ = r * 0 := by rw [hId0]
      _ = 0 := mul_zero r
  have hcancel_g : n * r * W + t * (q * r * S) + t ^ 2 * (g * q * r * R) = 0 :=
    (mul_eq_zero.mp hmul_g).resolve_left hg_ne
  have hkd_tS : k * d ∣ t * (q * r * S) := by
    have heq : t * (q * r * S) = -(n * r * W) - t ^ 2 * (g * q * r * R) := by
      linarith [hcancel_g]
    rw [heq]
    apply dvd_sub
    · exact dvd_neg.mpr (dvd_mul_of_dvd_left hkd_nr W)
    · exact dvd_mul_of_dvd_left hkd_t2 (g * q * r * R)
  have hkd_dS : k * d ∣ d * (q * r * S) := by
    have hgcd : d = (n * r) * Int.gcdA (n * r) t + t * Int.gcdB (n * r) t := by
      rw [hd]
      exact Int.gcd_eq_gcd_ab (n * r) t
    have heq : d * (q * r * S) =
        (n * r) * (Int.gcdA (n * r) t * (q * r * S)) +
        (t * (q * r * S)) * Int.gcdB (n * r) t := by
      calc
        d * (q * r * S)
          = ((n * r) * Int.gcdA (n * r) t + t * Int.gcdB (n * r) t) * (q * r * S) := by
              rw [← hgcd]
        _ = (n * r) * (Int.gcdA (n * r) t * (q * r * S)) +
              (t * (q * r * S)) * Int.gcdB (n * r) t := by ring
    rw [heq]
    apply Int.dvd_add
    · exact dvd_mul_of_dvd_left hkd_nr _
    · exact dvd_mul_of_dvd_left hkd_tS _
  have hk_S : k ∣ q * r * S := by
    have h' : d * k ∣ d * (q * r * S) := by
      rwa [mul_comm] at hkd_dS
    exact (mul_dvd_mul_iff_left hd_ne).mp h'
  have hk_T : k ∣ q * r * T := by
    have hy_eq : y = 4 * x - g * t := by linarith [ht]
    have heq : q * r * T = -(n * r) * (x ^ 2 - 4) - t * (q * r * b * g * (8 * x - g * t)) := by
      have hAb : r * (b * ((x ^ 2 - 4) * p - (y ^ 2 - 4) * q)) = 0 := by
        rw [hA, mul_zero, mul_zero]
      have hpol : r * (b * ((x ^ 2 - 4) * p - (y ^ 2 - 4) * q)) =
          (n * r) * (x ^ 2 - 4) + q * r * T + t * (q * r * b * g * (8 * x - g * t)) := by
        rw [hy_eq, hn, hT]
        ring
      linarith [hAb, hpol]
    rw [heq]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left (dvd_neg.mpr hk_nr) _
    · exact dvd_mul_of_dvd_left hk_t _
  have hk_qres : k ∣ q * r * residual := by
    have heq : q * r * residual = M * (q * r * S) - lin * (q * r * T) := by
      rw [← hRes]
      ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hk_S M) (dvd_mul_of_dvd_right hk_T lin)
  have hk_pres : k ∣ b * p * r * residual := by
    have heq : b * p * r * residual = (n * r) * residual + a * (q * r * residual) := by
      rw [hn]
      ring
    rw [heq]
    exact Int.dvd_add (dvd_mul_of_dvd_left hk_nr residual) (dvd_mul_of_dvd_right hk_qres a)
  have hk_res : k ∣ b * r * residual := by
    obtain ⟨u, v, huv⟩ := hqp
    have heq : b * r * residual =
        (b * u) * (q * r * residual) + v * (b * p * r * residual) := by
      calc
        b * r * residual = 1 * (b * r * residual) := (one_mul _).symm
        _ = (q * u + p * v) * (b * r * residual) := by rw [huv]
        _ = (b * u) * (q * r * residual) + v * (b * p * r * residual) := by ring
    rw [heq]
    exact Int.dvd_add (dvd_mul_of_dvd_right hk_qres _) (dvd_mul_of_dvd_right hk_pres _)
  exact (Int.le_of_dvd (abs_pos.mpr hRes_ne) ((dvd_abs _ _).mpr hk_res)).trans hRes_le

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1.H2 := by
  intro x y p q hx4 hxy hqp hZ hQ t ht n r hnr d e hd hde k hkd hke
  have hx1 : 1 ≤ x ^ 2 := by nlinarith
  have hx4' : 4 ≤ x ^ 2 := by nlinarith
  have hx9 : 9 ≤ x ^ 2 := by nlinarith
  have hy1 : 1 ≤ y ^ 2 := by nlinarith
  have hy4 : 4 ≤ y ^ 2 := by nlinarith
  have hy9 : 9 ≤ y ^ 2 := by nlinarith
  have hZ_z : (((x ^ 2 - 4 : ℕ) * p : ℕ) : ℤ) = (((y ^ 2 - 4 : ℕ) * q : ℕ) : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) hZ
  have hA : ((x : ℤ) ^ 2 - 4) * (p : ℤ) - ((y : ℤ) ^ 2 - 4) * (q : ℤ) = 0 := by
    push_cast [Nat.cast_sub hx4', Nat.cast_sub hy4] at hZ_z
    linarith
  have hQ_z : (((y * (y ^ 2 - 1) * (y ^ 2 - 9) * p : ℕ) : ℤ)) =
      (((4 * (x * (x ^ 2 - 1) * (x ^ 2 - 9)) * q : ℕ) : ℤ)) :=
    congrArg (Nat.cast : ℕ → ℤ) hQ
  have hB : (y : ℤ) * ((y : ℤ) ^ 2 - 1) * ((y : ℤ) ^ 2 - 9) * (p : ℤ) -
      4 * ((x : ℤ) * ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9)) * (q : ℤ) = 0 := by
    push_cast [Nat.cast_sub hx1, Nat.cast_sub hx9, Nat.cast_sub hy1, Nat.cast_sub hy9] at hQ_z
    linarith
  set g : ℤ := (Nat.gcd x y : ℤ) with hg_def
  have hgx_nat : Nat.gcd x y ∣ x := by apply Nat.gcd_dvd_left
  obtain ⟨cx, hcx⟩ := hgx_nat
  have hgx : g ∣ (x : ℤ) := ⟨(cx : ℤ), by rw [hg_def]; exact_mod_cast hcx⟩
  have hgy_nat : Nat.gcd x y ∣ y := by apply Nat.gcd_dvd_right
  obtain ⟨cy, hcy⟩ := hgy_nat
  have hgy : g ∣ (y : ℤ) := ⟨(cy : ℤ), by rw [hg_def]; exact_mod_cast hcy⟩
  have hg_ne : g ≠ 0 := by
    intro hg0
    obtain ⟨z, hz⟩ := hgx
    rw [hg0, zero_mul] at hz
    omega
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hp0, hq0⟩
    rw [hp0, hq0] at hqp
    norm_num at hqp
  have hqp_z : ∃ u v : ℤ, (q : ℤ) * u + (p : ℤ) * v = 1 := by
    refine ⟨Int.gcdA (q : ℤ) (p : ℤ), Int.gcdB (q : ℤ) (p : ℤ), ?_⟩
    have h1 := Int.gcd_eq_gcd_ab (q : ℤ) (p : ℤ)
    have h2 : (Int.gcd (q : ℤ) (p : ℤ) : ℤ) = 1 := by
      simp [Int.gcd, hqp]
    linarith
  have hy_eq : (y : ℤ) = 4 * (x : ℤ) - g * t := by linarith [ht]
  rcases hnr with ⟨hn1, hr1⟩ | ⟨hn2, hr2⟩ | ⟨hn3, hr3⟩
  · subst hr1
    let L : ℤ := -68 * (x : ℤ) ^ 2 + 40
    let S : ℤ := -2944 * (x : ℤ) ^ 4 + 640 * (x : ℤ) ^ 2 - 36
    let T : ℤ := -15 * (x : ℤ) ^ 2
    let R : ℤ := 4 * 1 * (640 * (x : ℤ) ^ 3 - 120 * (x : ℤ) -
        (160 * (x : ℤ) ^ 2 - 10) * (g * t) + 20 * (x : ℤ) * (g * t) ^ 2 - (g * t) ^ 3) +
        4 * (x : ℤ) * L * 1
    have hnr_ne : n * 1 ≠ 0 := by
      intro h0
      have hpq_eq : (p : ℤ) = (q : ℤ) := by linarith [hn1, h0]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by
        rcases hpq_ne with hp0 | hq0 <;> omega
      have hxy_sq : ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) * (p : ℤ) = 0 := by
        rw [← hpq_eq] at hA
        linarith
      have hxy_lt : (x : ℤ) ^ 2 < (y : ℤ) ^ 2 := by nlinarith
      exact (ne_of_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hxy_lt) hp_pos)) hxy_sq
    exact overlap_bound (x : ℤ) (y : ℤ) (p : ℤ) (q : ℤ) g t n 1 d e k
      1 1 L S T R 15 (2944 * (x : ℤ) ^ 2 - 640) (-540)
      hgx hgy hg_ne ht hA hB (by linarith [hn1]) hnr_ne hqp_z hd hde hkd hke
      (by dsimp only [T]; ring)
      (by dsimp only [L, S, R]; rw [hy_eq, hn1]; ring)
      (by dsimp only [S, T]; ring)
      (by norm_num) (by norm_num)
  · subst hr2
    let L : ℤ := 23 * (x : ℤ) ^ 2 - 9
    let S : ℤ := 12384 * (x : ℤ) ^ 4 - 4512 * (x : ℤ) ^ 2 + 144
    let T : ℤ := -180 * (x : ℤ) ^ 2 + 60
    let R : ℤ := 4 * (-4) * (640 * (x : ℤ) ^ 3 - 120 * (x : ℤ) -
        (160 * (x : ℤ) ^ 2 - 10) * (g * t) + 20 * (x : ℤ) * (g * t) ^ 2 - (g * t) ^ 3) +
        4 * (x : ℤ) * L * 11
    have hnr_ne : n * 7 ≠ 0 := by
      rcases hpq_ne with hp0 | hq0 <;> omega
    exact overlap_bound (x : ℤ) (y : ℤ) (p : ℤ) (q : ℤ) g t n 7 d e k
      (-4) 11 L S T R 15 (-1032 * (x : ℤ) ^ 2 + 32) 240
      hgx hgy hg_ne ht hA hB (by linarith [hn2]) hnr_ne hqp_z hd hde hkd hke
      (by dsimp only [T]; ring)
      (by dsimp only [L, S, R]; rw [hy_eq, hn2]; ring)
      (by dsimp only [S, T]; ring)
      (by norm_num) (by norm_num)
  · subst hr3
    let L : ℤ := 79 * (x : ℤ) ^ 2 - 9
    let S : ℤ := 12896 * (x : ℤ) ^ 4 - 6816 * (x : ℤ) ^ 2 + 144
    let T : ℤ := -52 * (x : ℤ) ^ 2 + 28
    let R : ℤ := 4 * (-4) * (640 * (x : ℤ) ^ 3 - 120 * (x : ℤ) -
        (160 * (x : ℤ) ^ 2 - 10) * (g * t) + 20 * (x : ℤ) * (g * t) ^ 2 - (g * t) ^ 3) +
        4 * (x : ℤ) * L * 3
    have hnr_ne : n * 15 ≠ 0 := by
      rcases hpq_ne with hp0 | hq0 <;> omega
    exact overlap_bound (x : ℤ) (y : ℤ) (p : ℤ) (q : ℤ) g t n 15 d e k
      (-4) 3 L S T R 13 (-3224 * (x : ℤ) ^ 2 - 32) 2768
      hgx hgy hg_ne ht hA hB (by linarith [hn3]) hnr_ne hqp_z hd hde hkd hke
      (by dsimp only [T]; ring)
      (by dsimp only [L, S, R]; rw [hy_eq, hn3]; ring)
      (by dsimp only [S, T]; ring)
      (by norm_num) (by norm_num)
