import OMAStatements.S_oeis_a147800_c2

open OMA.S_oeis_a147800_c2 UniqueFactorizationMonoid Filter
open scoped Topology

namespace A147800Proof

private lemma five_pow_gt_one {n : ℕ} (hn : 1 ≤ n) : 1 < (5 : ℕ) ^ n :=
  one_lt_pow₀ (by decide) (Nat.ne_of_gt hn)

private lemma minimum {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m < 5 ^ n ∧ m.Coprime 5 ∧ radical (m * (5 ^ n - m)) = a n := by
  unfold a
  apply Nat.sInf_mem (s := {r : ℕ | ∃ m : ℕ, 0 < m ∧ m < 5 ^ n ∧ m.Coprime 5 ∧
    radical (m * (5 ^ n - m)) = r})
  exact ⟨_, 1, by decide, five_pow_gt_one hn, by decide, rfl⟩

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨_, _, _, _, h⟩ := minimum hn
  rw [← h]
  exact Nat.radical_pos _

private lemma one_bound {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ radical (5 ^ n - 1) := by
  unfold a
  exact Nat.sInf_le ⟨1, by decide, five_pow_gt_one hn, by decide, by rw [one_mul]⟩

/- A147803 中的逐项等式。两个加数都与和互素。 -/
private lemma split_radical {n m : ℕ} (hn : 1 ≤ n) (hlt : m < 5 ^ n)
    (hm : m.Coprime 5) :
    m.Coprime (5 ^ n - m) ∧
    radical (m * (5 ^ n - m) * 5 ^ n) = 5 * radical (m * (5 ^ n - m)) := by
  have h₁ := hm.pow_right n
  have h₂ := (Nat.coprime_self_sub_left hlt.le).mpr h₁
  have hp := Nat.coprime_mul_iff_left.mpr ⟨h₁, h₂⟩
  refine ⟨(Nat.coprime_sub_self_right hlt.le).mpr h₁, ?_⟩
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp hp),
    radical_pow_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 5)) (Nat.ne_of_gt hn)]
  simp [mul_comm]

private lemma least_radical {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (abcRadicals (5 ^ n)) (5 * a n) := by
  constructor
  · obtain ⟨m, hm, hlt, hcop, ha⟩ := minimum hn
    obtain ⟨hc, hr⟩ := split_radical hn hlt hcop
    exact ⟨m, 5 ^ n - m, hm, Nat.sub_pos_of_lt hlt, hc, Nat.add_sub_of_le hlt.le,
      hr.trans (congrArg (5 * ·) ha)⟩
  · rintro r ⟨x, y, hx, hy, hc, hsum, rfl⟩
    have hlt : x < 5 ^ n := by omega
    have hx5 : x.Coprime 5 := by
      rw [← Nat.coprime_pow_right_iff hn, ← hsum, Nat.coprime_self_add_right]
      exact hc
    have hy' : y = 5 ^ n - x := by omega
    rw [hy', (split_radical hn hlt hx5).2]
    apply Nat.mul_le_mul_left
    unfold a
    exact Nat.sInf_le ⟨x, hx, hlt, hx5, rfl⟩

/- 取对数，把固定和的全部不等式化成关于最小值的一个不等式。 -/
private lemma bound_iff {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → x + y = 5 ^ n →
      ((5 ^ n : ℕ) : ℝ) ≤ ((radical (x * y * 5 ^ n) : ℕ) : ℝ) ^ (1 + ε)) ↔
    Real.log 5 ≤ (1 + ε) * (Real.log 5 / n + Real.log (a n) / n) := by
  have ha : 0 < (a n : ℝ) := by exact_mod_cast a_pos hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hmin := least_radical hn
  have hpos : 0 < ((5 * a n : ℕ) : ℝ) := by push_cast; positivity
  calc
    _ ↔ ((5 ^ n : ℕ) : ℝ) ≤ ((5 * a n : ℕ) : ℝ) ^ (1 + ε) := by
      constructor
      · intro h
        obtain ⟨x, y, hx, hy, hc, he, hr⟩ := hmin.1
        rw [← hr]
        exact h x y hx hy hc he
      · intro h x y hx hy hc he
        have hr := hmin.2 (show radical (x * y * 5 ^ n) ∈ abcRadicals (5 ^ n) from
          ⟨x, y, hx, hy, hc, he, rfl⟩)
        exact h.trans (Real.rpow_le_rpow hpos.le (by exact_mod_cast hr) (by positivity))
    _ ↔ _ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hpos]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) ha.ne', ← add_div, ← mul_div_assoc,
        le_div_iff₀ hn', mul_comm (Real.log 5)]

private lemma upper_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log (a n) / n ≤ Real.log 5 := by
  have hlt := five_pow_gt_one hn
  have hle : a n ≤ 5 ^ n :=
    (one_bound hn).trans ((Nat.radical_le_self_iff.mpr (by omega)).trans (Nat.sub_le _ _))
  have h : (a n : ℝ) ≤ (5 : ℝ) ^ n := by exact_mod_cast hle
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [div_le_iff₀ hn', mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast a_pos hn) h

private lemma growth_iff :
    abcOn (Set.range (fun n : ℕ => (5 : ℕ) ^ n)) ↔
    Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (Real.log 5)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  have hz : Tendsto (fun n : ℕ => Real.log 5 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · intro habc
    have ht : Tendsto (fun n : ℕ => Real.log 5 / n + Real.log (a n) / n)
        atTop (𝓝 (Real.log 5)) := by
      apply tendsto_order.mpr
      constructor
      · intro b hb
        let ε := (Real.log 5 - b) / Real.log 5
        have he : 0 < ε := div_pos (sub_pos.mpr hb) hL
        have heq : ε * Real.log 5 = Real.log 5 - b := div_mul_cancel₀ _ hL.ne'
        have hsmall : (1 + ε) * b < Real.log 5 := by
          linarith [mul_lt_mul_of_pos_left hb he]
        have hp := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (5 : ℕ))
        filter_upwards [eventually_ge_atTop 1, hp.eventually (habc ε he)] with n hn hc
        have h := (bound_iff hn he).mp (hc ⟨n, rfl⟩)
        exact lt_of_mul_lt_mul_left (hsmall.trans_le h) (by positivity)
      · intro b hb
        have hgap : 0 < b - Real.log 5 := sub_pos.mpr hb
        filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hz).2 _ hgap] with n hn h
        linarith [upper_bound hn]
    simpa only [add_sub_cancel_left, sub_zero] using ht.sub hz
  · intro ht ε he
    have hlim : Tendsto (fun n : ℕ => (1 + ε) * (Real.log 5 / n + Real.log (a n) / n))
        atTop (𝓝 ((1 + ε) * (0 + Real.log 5))) :=
      tendsto_const_nhds.mul (hz.add ht)
    have hgap : Real.log 5 < (1 + ε) * (0 + Real.log 5) := by
      linarith [mul_pos he hL]
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.mp hlim).1 _ hgap)
    filter_upwards [eventually_ge_atTop ((5 : ℕ) ^ (N + 1))] with c hc hmem
    obtain ⟨n, rfl⟩ := hmem
    have hn := (pow_le_pow_iff_right₀ (by decide : 1 < (5 : ℕ))).mp hc
    exact (bound_iff (n := n) (by omega) he).mpr (hN n (by omega)).le

/- n = 2^k 时，每次平方至少又贡献一个因子 2。 -/
private lemma power_factor (k : ℕ) :
    ∃ t : ℕ, 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * t := by
  induction k with
  | zero => exact ⟨1, by decide⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2 ^ (k + 1) * t ^ 2, ?_⟩
    rw [pow_succ 2 k, pow_mul, ht]
    ring

private lemma endpoint (K N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ K * (5 * a n) < 5 ^ n := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    (eventually_ge_atTop (max N (K * 5)))).exists
  obtain ⟨hN, hK⟩ := max_le_iff.mp hk
  have hn : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
  refine ⟨2 ^ k, hN, hn, ?_⟩
  obtain ⟨t, ht⟩ := power_factor k
  have htpos : 0 < t := by
    by_contra! h
    have hzero : t = 0 := by omega
    rw [hzero, mul_zero, add_zero] at ht
    exact (five_pow_gt_one hn).ne' ht
  have hrad : a (2 ^ k) ≤ 2 * t := by
    have h := one_bound hn
    rw [ht, Nat.add_sub_cancel_left] at h
    apply h.trans
    have hd : radical (2 ^ (k + 2) * t) ∣ radical (2 ^ (k + 2)) * radical t :=
      radical_mul_dvd
    rw [radical_pow_of_prime (Nat.prime_iff.mp Nat.prime_two) (by omega),
      show normalize (2 : ℕ) = 2 by simp] at hd
    exact (Nat.le_of_dvd (by positivity) hd).trans
      (Nat.mul_le_mul_left 2 (Nat.radical_le_self_iff.mpr htpos.ne'))
  calc
    K * (5 * a (2 ^ k)) = K * 5 * a (2 ^ k) := (mul_assoc _ _ _).symm
    _ ≤ 2 ^ k * (2 * t) := Nat.mul_le_mul hK hrad
    _ ≤ 2 ^ (k + 2) * t := by rw [pow_add]; ring_nf; omega
    _ < 5 ^ (2 ^ k) := by rw [ht]; omega

end A147800Proof

open A147800Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a147800_c2.main := by
  refine ⟨fun _ hn => ⟨fun _ _ hlt hc => split_radical hn hlt hc, least_radical hn⟩,
    growth_iff, ?_, endpoint⟩
  intro habc
  apply growth_iff.mp
  intro ε he
  filter_upwards [habc ε he] with c hc _
  exact hc (Set.mem_univ c)
