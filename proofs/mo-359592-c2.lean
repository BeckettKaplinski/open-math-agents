import OMAStatements.S_mo_359592_c2

open OMA.S_mo_359592_c2
open Set Filter Asymptotics

private theorem fracGap (a b : ℤ) (q s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (h : (a : ℝ) / q < (b : ℝ) / s) :
    (a : ℝ) / q + 1 / ((q : ℝ) * s) ≤ (b : ℝ) / s := by
  have Q : (0 : ℝ) < q := by exact_mod_cast hq
  have S : (0 : ℝ) < s := by exact_mod_cast hs
  have hcross : (a : ℝ) * s < (b : ℝ) * q := (div_lt_div_iff₀ Q S).mp h
  have hi : a * (s : ℤ) + 1 ≤ b * (q : ℤ) := by
    have : a * (s : ℤ) < b * (q : ℤ) := by exact_mod_cast hcross
    omega
  have hr : (a : ℝ) * s + 1 ≤ (b : ℝ) * q := by exact_mod_cast hi
  calc
    _ = ((a : ℝ) * s + 1) / ((q : ℝ) * s) := by field_simp
    _ ≤ ((b : ℝ) * q) / ((q : ℝ) * s) := div_le_div_of_nonneg_right hr (by positivity)
    _ = _ := by field_simp

private def windows (k : ℕ) : Set ℝ :=
  ⋃ a : ℤ, ⋃ q : ℕ, ⋃ (_ : 0 < q), ⋃ n : ℕ, ⋃ (_ : k ≤ n),
    ⋃ (_ : (4 * (q : ℝ) * (k + 1)) ^ (k + 1) < (n : ℝ)),
      Ioo ((a : ℝ) / q + 1 / (4 * q * (n : ℝ)^2))
        ((a : ℝ) / q + 1 / (2 * q * (n : ℝ)^2))

private theorem windowsOpen (k : ℕ) : IsOpen (windows k) := by
  unfold windows
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

private theorem ratCast (r : ℚ) : (r : ℝ) = (r.num : ℝ) / r.den := by
  exact_mod_cast (Rat.num_div_den r).symm

private theorem windowsDense (k : ℕ) : Dense (windows k) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r, hxr, hrx⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
  let q := r.den
  have hq : (0 : ℝ) < q := by exact_mod_cast r.den_pos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (max (k : ℝ) 1) (max ((4 * (q : ℝ) * (k + 1)) ^ (k + 1)) (2 / ε)))
  have hn₁ : max (k : ℝ) 1 < (n : ℝ) := lt_of_le_of_lt (le_max_left ..) hn
  have hn₂ : max ((4 * (q : ℝ) * (k + 1)) ^ (k + 1)) (2 / ε) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right ..) hn
  have hnpos : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right ..) hn₁
  have hkn : k ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hn₁).le
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast r.den_pos
  have hsmall : 1 / (3 * (q : ℝ) * (n : ℝ)^2) < ε / 2 := by
    have he : 2 / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right ..) hn₂
    have hen : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp he
    have hlarge : (n : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ)^2 := by
      have hmul := mul_le_mul_of_nonneg_right hq₁ (sq_nonneg (n : ℝ))
      simp only [one_mul] at hmul
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ) - 1 by linarith)]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlarge hε.le]
  let y := (r : ℝ) + 1 / (3 * (q : ℝ) * (n : ℝ)^2)
  have hy : y ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [y]
    have : 0 < 1 / (3 * (q : ℝ) * (n : ℝ)^2) := by positivity
    constructor <;> linarith)
  have hyw : y ∈ windows k := by
    unfold windows
    refine mem_iUnion.2 ⟨r.num, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨r.den_pos,
      mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hkn, mem_iUnion.2 ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · exact lt_of_le_of_lt (le_max_left ..) hn₂
    · rw [mem_Ioo]
      dsimp [y]
      rw [ratCast]
      change (r.num : ℝ) / q + _ < (r.num : ℝ) / q + _ ∧
        (r.num : ℝ) / q + _ < (r.num : ℝ) / q + _
      constructor <;> apply add_lt_add_right <;> apply one_div_lt_one_div_of_lt
      all_goals first | positivity | (nlinarith [show 0 < (q : ℝ) * (n : ℝ)^2 by positivity])
  exact ⟨y, hy, hyw⟩

theorem OMA.solution : type_of% @OMA.S_mo_359592_c2.main := by
  have hd : Dense (⋂ k : ℕ, windows k) :=
    dense_iInter_of_isOpen_nat windowsOpen windowsDense
  rw [dense_iff_inter_open] at hd
  obtain ⟨α, h01, hα⟩ := hd (Ioo 0 1) isOpen_Ioo ⟨1 / 2, by norm_num⟩
  have get : ∀ k : ℕ, α ∈ windows k := mem_iInter.mp hα
  simp only [windows, mem_iUnion, mem_Ioo] at get
  refine ⟨α, h01.1, h01.2, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := h
    have he : α = (r : ℝ) := hr.symm
    obtain ⟨a, q, hq, n, hn, hpower, hlo, hhi⟩ := get r.den
    have Q : (0 : ℝ) < q := by exact_mod_cast hq
    have N : (1 : ℝ) ≤ n := by exact_mod_cast (r.den_pos.trans_le hn)
    have H : (r.den : ℝ) ≤ n := by exact_mod_cast hn
    have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hg := fracGap a r.num q r.den hq r.den_pos (by
      rw [← ratCast, ← he]
      have : 0 < 1 / (4 * (q : ℝ) * (n : ℝ)^2) := by positivity
      linarith)
    rw [← ratCast, ← he] at hg
    have hh : 1 / (2 * (q : ℝ) * (n : ℝ)^2) ≤ 1 / ((q : ℝ) * r.den) := by
      apply one_div_le_one_div_of_le (by positivity)
      have ht : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr N)]
      calc
        (q : ℝ) * r.den ≤ (q : ℝ) * (n : ℝ)^2 := mul_le_mul_of_nonneg_left (H.trans ht) Q.le
        _ ≤ _ := by nlinarith [mul_nonneg Q.le (sq_nonneg (n : ℝ))]
    linarith
  · intro c hc hO
    obtain ⟨C, _, hC⟩ := hO.exists_nonneg
    obtain ⟨m, hm⟩ := eventually_atTop.1 hC.bound
    obtain ⟨k, hk⟩ := exists_nat_gt (max (max (m : ℝ) C) (1 / (c - 2)))
    have hk₁ : max (m : ℝ) C < (k : ℝ) := lt_of_le_of_lt (le_max_left ..) hk
    have hk₂ : 1 / (c - 2) < (k : ℝ) := lt_of_le_of_lt (le_max_right ..) hk
    obtain ⟨a, q, hq, n, hkn, hpower, hlo, hhi⟩ := get k
    have hmk : m ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hk₁).le
    have hkp : 0 < k := by
      exact_mod_cast (lt_trans (show 0 < 1 / (c - 2) by positivity) hk₂)
    have HN : (1 : ℝ) ≤ n := by exact_mod_cast (hkp.trans_le hkn)
    have N : (0 : ℝ) < n := by positivity
    have Q : (0 : ℝ) < q := by exact_mod_cast hq
    have hD : D n α ≤ (a : ℝ) / q := by
      apply csSup_le
      · exact ⟨0, ⟨⟨0, 1, 0, 1, by omega, by omega, by omega, by omega, by simp⟩, h01.1.le⟩⟩
      · rintro z ⟨⟨p, u, r, s, hpu, hu, hrs, hs, rfl⟩, hz⟩
        have U : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
        have S : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
        rw [div_mul_div_comm] at hz ⊢
        by_contra! hlt
        have hg := fracGap a ((p * r : ℕ) : ℤ) q (u * s) hq (Nat.mul_pos (by omega) (by omega)) (by push_cast; exact hlt)
        push_cast at hg
        have hden : (q : ℝ) * ((u : ℝ) * s) ≤ 2 * q * (n : ℝ)^2 := by
          have hprod : (u : ℝ) * s ≤ (n : ℝ) * n :=
            mul_le_mul (by exact_mod_cast hu) (by exact_mod_cast hs) S.le N.le
          have hh := mul_le_mul_of_nonneg_left hprod Q.le
          nlinarith [mul_nonneg Q.le (sq_nonneg (n : ℝ))]
        have hh := one_div_le_one_div_of_le (show 0 < (q : ℝ) * ((u : ℝ) * s) by positivity) hden
        linarith
    have hb := hm n (hmk.trans hkn)
    have hΔ : 0 < α - D n α := by
      have : 0 < 1 / (4 * (q : ℝ) * (n : ℝ)^2) := by positivity
      linarith
    simp only [Real.norm_eq_abs, abs_of_pos hΔ, abs_of_pos (Real.rpow_pos_of_pos N (-c))] at hb
    let K : ℝ := (k : ℝ) + 1
    have Kpos : 0 < K := by dsimp [K]; positivity
    have hCK : C < K := by dsimp [K]; have := lt_of_le_of_lt (le_max_right (m : ℝ) C) hk₁; linarith
    have hpow : 4 * (q : ℝ) * K < (n : ℝ) ^ (1 / K) := by
      have hp : (4 * (q : ℝ) * K) ^ K < (n : ℝ) := by
        rw [show K = ((k + 1 : ℕ) : ℝ) by simp [K], Real.rpow_natCast]
        simpa only [Nat.cast_add, Nat.cast_one] using hpower
      have hh := Real.rpow_lt_rpow (show 0 ≤ (4 * (q : ℝ) * K) ^ K by positivity) hp
        (one_div_pos.mpr Kpos)
      rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * (q : ℝ) * K),
        mul_one_div_cancel Kpos.ne', Real.rpow_one] at hh
      exact hh
    have hexp : 1 / K ≤ c - 2 := by
      have hprod := (div_lt_iff₀ (sub_pos.mpr hc)).mp hk₂
      apply (div_le_iff₀ Kpos).mpr
      dsimp [K]
      nlinarith
    have hnc := hpow.trans_le (Real.rpow_le_rpow_of_exponent_le HN hexp)
    have heq : (n : ℝ) ^ (c - 2) * (n : ℝ) ^ (-c) = 1 / (n : ℝ)^2 := by
      rw [← Real.rpow_add N, show c - 2 + -c = -(2 : ℝ) by ring, Real.rpow_neg N.le]
      norm_num [Real.rpow_natCast, one_div]
    have hmul := mul_lt_mul_of_pos_right hnc (Real.rpow_pos_of_pos N (-c))
    rw [heq] at hmul
    have hsmall : C * (n : ℝ) ^ (-c) < 1 / (4 * (q : ℝ) * (n : ℝ)^2) := by
      calc
        _ < K * (n : ℝ) ^ (-c) :=
          mul_lt_mul_of_pos_right hCK (Real.rpow_pos_of_pos N (-c))
        _ < _ := by
          apply (lt_div_iff₀ (by positivity)).mpr
          have hh := mul_lt_mul_of_pos_right hmul (show 0 < (n : ℝ)^2 by positivity)
          rw [one_div_mul_cancel (by positivity : (n : ℝ)^2 ≠ 0)] at hh
          convert hh using 1 <;> ring
    linarith
