import OMAStatements.S_oeis_a259663_c2

namespace OMA.SolA259663C2

open OMA.S_oeis_a259663_c2

/- 前四个辅助引理和首次下降的分类沿用原版 proofs/oeis-a259663.lean 的论证。
   设 S + 1 = 2^m q，q 为奇数。在到达第 m 步以前，每一步只除一次 2。
   最后一步的除法次数则等于 1 + v₂(3^m q - 1)。 -/

lemma v2 (a o : ℕ) (ho : o % 2 = 1) : padicValNat 2 (2 ^ a * o) = a := by
  have h1 : padicValNat 2 (2 ^ a * o) = padicValNat 2 (2 ^ a) + padicValNat 2 o :=
    padicValNat.mul (by positivity) (by omega)
  rw [h1, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), Nat.add_zero]

lemma red_eq (x a o : ℕ) (ho : o % 2 = 1) (h : 3 * x + 1 = 2 ^ a * o) :
    red x = o ∧ padicValNat 2 (3 * x + 1) = a := by
  have hv : padicValNat 2 (3 * x + 1) = a := by rw [h, v2 a o ho]
  refine ⟨?_, hv⟩
  unfold red
  rw [hv, h, Nat.mul_div_cancel_left _ (by positivity)]

lemma R_succ (S i : ℕ) : R S (i + 1) = red (R S i) := by
  unfold R
  exact Function.iterate_succ_apply' _ _ _

lemma chain (S m q : ℕ) (hq : q % 2 = 1) (hSq : S + 1 = 2 ^ m * q) :
    ∀ j, j < m → R S j + 1 = 3 ^ j * 2 ^ (m - j) * q := by
  intro j
  induction j with
  | zero =>
    intro _
    show S + 1 = _
    simp [hSq]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, m - j = e + 2 := ⟨m - j - 2, by omega⟩
    have he' : m - (j + 1) = e + 1 := by omega
    rw [he] at ih'
    rw [he']
    obtain ⟨N, hN⟩ : ∃ N, N = 3 ^ j * 2 ^ e * q := ⟨_, rfl⟩
    have hpos : 0 < N := by
      have : 0 < q := by omega
      rw [hN]; positivity
    have hx : R S j + 1 = 4 * N := by rw [ih', hN]; ring
    have hred := red_eq (R S j) 1 (6 * N - 1) (by omega) (by rw [pow_one]; omega)
    rw [R_succ, hred.1]
    have : 3 ^ (j + 1) * 2 ^ (e + 1) * q = 6 * N := by rw [hN]; ring
    omega

lemma classify (S m q : ℕ) (hq : q % 2 = 1) (hm : 1 ≤ m) (hSq : S + 1 = 2 ^ m * q)
    (hS1 : 1 < S) :
    ∃ b o, o % 2 = 1 ∧ 1 ≤ b ∧ 3 ^ m * q - 1 = 2 ^ b * o ∧
      ∀ n k, InClass n k S ↔ (k = m ∧ n = b + 1) := by
  have hc := chain S m q hq hSq
  obtain ⟨M, hM⟩ : ∃ M, M = 3 ^ (m - 1) * q := ⟨_, rfl⟩
  have hP : R S (m - 1) + 1 = 2 * M := by
    rw [hc (m - 1) (by omega), hM]
    have : m - (m - 1) = 1 := by omega
    rw [this]; ring
  have hXM : 3 ^ m * q = 3 * M := by
    rw [hM]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hModd : M % 2 = 1 := by
    rw [hM, Nat.mul_mod, Nat.pow_mod]; norm_num [hq]
  have hM2 : 2 ≤ M := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have h1 : m = 1 := by omega
      subst h1
      simp only [Nat.sub_self, pow_zero, one_mul] at hM
      simp only [pow_one] at hSq
      omega
    · have h3 : 3 ≤ 3 ^ (m - 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ q := by omega
      rw [hM]; nlinarith
  obtain ⟨b, o, hoodd, hbo⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * M - 1) (by omega)
  have ho : o % 2 = 1 := Nat.odd_iff.mp hoodd
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp only [pow_zero, one_mul] at hbo; omega
    · exact h
  have h3P : 3 * R S (m - 1) + 1 = 2 ^ (b + 1) * o := by
    have e : 2 ^ (b + 1) * o = 2 * (2 ^ b * o) := by ring
    rw [e, ← hbo]; omega
  have hred := red_eq _ (b + 1) o ho h3P
  have hRm : R S m = o := by
    have := R_succ S (m - 1)
    rw [Nat.sub_add_cancel hm] at this
    rw [this, hred.1]
  have hdrop : o < R S (m - 1) := by
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    have : 2 * o ≤ 2 ^ b * o := Nat.mul_le_mul_right _ h2b
    omega
  have mono : ∀ i, 1 ≤ i → i < m → R S (i - 1) ≤ R S i := by
    intro i hi1 him
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h1 := hc i' (by omega)
    have h2 := hc (i' + 1) him
    have e : m - i' = (m - (i' + 1)) + 1 := by omega
    rw [e, pow_succ] at h1
    rw [pow_succ] at h2
    simp only [Nat.add_sub_cancel]
    obtain ⟨A, hA⟩ : ∃ A, A = 3 ^ i' * 2 ^ (m - (i' + 1)) * q := ⟨_, rfl⟩
    have e1 : R S i' + 1 = 2 * A := by rw [h1, hA]; ring
    have e2 : R S (i' + 1) + 1 = 3 * A := by rw [h2, hA]; ring
    omega
  refine ⟨b, o, ho, hb1, by rw [hXM, hbo], fun n k => ⟨?_, ?_⟩⟩
  · rintro ⟨hk1, hmono, hdr, hv⟩
    have hkm : k = m := by
      rcases lt_trichotomy k m with h | h | h
      · have := mono k hk1 h; omega
      · exact h
      · have := hmono m hm h; omega
    refine ⟨hkm, ?_⟩
    rw [← hv, hkm, hred.2]
  · rintro ⟨rfl, rfl⟩
    exact ⟨hm, mono, by omega, hred.2⟩

lemma decompose (S : ℕ) (hS : Odd S) :
    ∃ m q : ℕ, q % 2 = 1 ∧ 1 ≤ m ∧ S + 1 = 2 ^ m * q := by
  obtain ⟨m, q, hq, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := S + 1) (by omega)
  rw [Nat.odd_iff] at hS hq
  refine ⟨m, q, hq, ?_, h⟩
  by_contra! hm
  rw [show m = 0 by omega, pow_zero, one_mul] at h
  omega

/-- 模数多保留至少一个二进制位，因而同余先确定二进赋值，再确定奇数部分的余数。 -/
lemma split_pow {n k m q c : ℕ} (hn : 1 ≤ n) (hq : q % 2 = 1) (hc : c % 2 = 1) :
    2 ^ m * q ≡ 2 ^ k * c [MOD 2 ^ (n + k)] ↔ k = m ∧ q ≡ c [MOD 2 ^ n] := by
  rw [Nat.add_comm n k, pow_add]
  constructor
  · intro h
    have hd : 2 ∣ 2 ^ n := by simpa using Nat.pow_dvd_pow 2 hn
    have hlow : (2 ^ m * q) % (2 ^ k * 2) = (2 ^ k * c) % (2 ^ k * 2) :=
      h.of_dvd (Nat.mul_dvd_mul_left _ hd)
    rw [Nat.mul_mod_mul_left, hc, mul_one] at hlow
    let t := (2 ^ m * q) / (2 ^ k * 2)
    have he : 2 ^ m * q = 2 ^ k * (2 * t + 1) := by
      have e := Nat.div_add_mod (2 ^ m * q) (2 ^ k * 2)
      rw [hlow] at e
      exact e.symm.trans (by dsimp [t]; ring)
    have hmk := congrArg (padicValNat 2) he
    rw [v2 m q hq, v2 k _ (by omega)] at hmk
    subst m
    exact ⟨rfl, Nat.ModEq.mul_left_cancel' (by positivity) h⟩
  · rintro ⟨rfl, h⟩
    unfold Nat.ModEq at *
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

lemma residue_iff {n k m q c S : ℕ} (hn : 1 ≤ n) (hq : q % 2 = 1) (hc : c % 2 = 1)
    (hS : S + 1 = 2 ^ m * q) :
    S % 2 ^ (n + k) = (2 ^ k * c - 1) % 2 ^ (n + k) ↔ k = m ∧ q ≡ c [MOD 2 ^ n] := by
  have hcpos : 0 < c := by omega
  have he : 2 ^ k * c - 1 + 1 = 2 ^ k * c := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  rw [← split_pow hn hq hc, ← hS]
  change S ≡ 2 ^ k * c - 1 [MOD 2 ^ (n + k)] ↔ _
  constructor
  · intro h
    simpa only [he] using h.add_right 1
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rwa [he]

lemma cancel_three {n k a b : ℕ} (h : 3 ^ k * a ≡ 3 ^ k * b [MOD 2 ^ n]) :
    a ≡ b [MOD 2 ^ n] :=
  Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow n k) h

/-- 第 d+1 行的奇数系数 c 由 3^k c ≡ 2^d + 1 (mod 2^(d+1)) 唯一确定到同余。 -/
lemma class_iff {d k c S : ℕ} (hc : c % 2 = 1)
    (hck : 3 ^ k * c ≡ 2 ^ d + 1 [MOD 2 ^ (d + 1)]) (hS : Odd S) (hS1 : 1 < S) :
    InClass (d + 1) k S ↔ S % 2 ^ (d + 1 + k) = (2 ^ k * c - 1) % 2 ^ (d + 1 + k) := by
  obtain ⟨m, q, hq, hm, hSq⟩ := decompose S hS
  obtain ⟨b, o, ho, _, hbo, hcl⟩ := classify S m q hq hm hSq hS1
  rw [hcl, residue_iff (by omega) hq hc hSq]
  apply and_congr_right
  intro hkm
  subst m
  have hqpos : 0 < q := by omega
  have hX : 3 ^ k * q = 2 ^ b * o + 1 := by
    rw [← hbo, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))]
  have hv : 2 ^ b * o ≡ 2 ^ d * 1 [MOD 2 ^ (1 + d)] ↔ d = b := by
    rw [split_pow (by decide) ho (by decide)]
    simp [Nat.ModEq, ho]
  rw [Nat.add_comm 1 d, mul_one] at hv
  rw [Nat.succ.injEq, ← hv]
  constructor
  · intro h
    apply cancel_three (k := k)
    rw [hX]
    exact (h.add_right 1).trans hck.symm
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [← hX]
    exact (h.mul_left _).trans hck

/-- 从 3² = 9 开始逐次平方，每一步都能确定 3 的幂减 1 的最低非零位。 -/
lemma pow_witness (r : ℕ) :
    ∃ t : ℕ, 3 ^ (2 ^ (r + 1)) = 2 ^ (r + 3) + 1 + 2 ^ (r + 4) * t := by
  induction r with
  | zero => exact ⟨0, by norm_num⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2 * 2 ^ r * (1 + 2 * t) ^ 2, ?_⟩
    rw [pow_succ (2 : ℕ) (r + 1), pow_mul, ht]
    ring

lemma anchor {n j : ℕ} (hn : 4 ≤ n) (hj : j % 2 ^ (n - 2) = 2 ^ (n - 3)) :
    3 ^ j ≡ 2 ^ (n - 1) + 1 [MOD 2 ^ n] := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
  change j % 2 ^ (r + 2) = 2 ^ (r + 1) at hj
  change 3 ^ j ≡ 2 ^ (r + 3) + 1 [MOD 2 ^ (r + 4)]
  have hstart : 3 ^ (2 ^ (r + 1)) ≡ 2 ^ (r + 3) + 1 [MOD 2 ^ (r + 4)] := by
    obtain ⟨t, ht⟩ := pow_witness r
    rw [ht]
    exact Nat.add_mul_mod_self_left _ _ _
  have hperiod : 3 ^ (2 ^ (r + 2)) ≡ 1 [MOD 2 ^ (r + 4)] := by
    obtain ⟨t, ht⟩ := pow_witness (r + 1)
    have e : 3 ^ (2 ^ (r + 2)) = 1 + 2 ^ (r + 4) * (1 + 2 * t) := by
      rw [ht]
      ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  have hj' := Nat.div_add_mod j (2 ^ (r + 2))
  rw [hj] at hj'
  rw [← hj', pow_add (3 : ℕ), pow_mul (3 : ℕ)]
  simpa only [one_pow, one_mul] using (hperiod.pow (j / 2 ^ (r + 2))).mul hstart

lemma offset_spec (n k : ℕ) (hn : 4 ≤ n) :
    (k + offset n k) % 2 ^ (n - 2) = 2 ^ (n - 3) := by
  have hlt : 2 ^ (n - 3) < (2 : ℕ) ^ (n - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hk := Nat.mod_lt k (show 0 < 2 ^ (n - 2) by positivity)
  unfold offset
  dsimp only
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
    Nat.add_sub_of_le (hk.le.trans (Nat.le_add_left _ _)),
    Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

lemma three_odd (i : ℕ) : (3 ^ i : ℕ) % 2 = 1 := by
  rw [Nat.pow_mod]
  norm_num

/-- 任意合法的偏移量 i 和定义所用的最小偏移量给出相同的最小余数。 -/
lemma any_offset {n k i : ℕ} (hn : 4 ≤ n)
    (hj : (k + i) % 2 ^ (n - 2) = 2 ^ (n - 3)) :
    T n k = (2 ^ k * 3 ^ i - 1) % 2 ^ (n + k) := by
  rw [T, if_neg (by omega), if_neg (by omega)]
  have he : 2 ^ k * 3 ^ offset n k - 1 + 1 = (2 : ℕ) ^ k * 3 ^ offset n k :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  rw [residue_iff (by omega) (three_odd _) (three_odd _) he]
  refine ⟨rfl, cancel_three (k := k) ?_⟩
  rw [← pow_add, ← pow_add]
  exact (anchor hn (offset_spec n k hn)).trans (anchor hn hj).symm

lemma small_pow (k N : ℕ) (hN : N ∣ 8) :
    3 ^ k ≡ (if k % 2 = 1 then 3 else 1) [MOD N] := by
  apply Nat.ModEq.of_dvd hN
  unfold Nat.ModEq
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [if_neg (by omega), pow_mul, Nat.pow_mod]
    norm_num
  · rw [if_pos (by omega), pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

lemma small_value {c n k : ℕ} (hc : c < 2 ^ n) :
    (2 ^ k * c - 1) % 2 ^ (n + k) = c * 2 ^ k - 1 := by
  rw [pow_add, Nat.mul_comm (2 ^ k) c]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_right hc
    (by positivity)))

/-- 前两行的四种系数和一般行的 3^i 满足同一判据。 -/
lemma coefficient (n k : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℕ, c % 2 = 1 ∧ 3 ^ k * c ≡ 2 ^ (n - 1) + 1 [MOD 2 ^ n] ∧
      T n k = (2 ^ k * c - 1) % 2 ^ (n + k) := by
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl | rfl | h
  · have h4 := small_pow k 4 (by decide)
    by_cases hk : k % 2 = 1
    · rw [if_pos hk] at h4
      refine ⟨1, by decide, ?_, ?_⟩
      · rw [mul_one]
        exact h4
      · rw [small_value (by decide)]
        simp [T, hk]
    · rw [if_neg hk] at h4
      refine ⟨3, by decide, (h4.mul_right 3).trans (by decide), ?_⟩
      rw [small_value (by decide)]
      simp [T, hk]
  · have h8 := small_pow k 8 (by decide)
    by_cases hk : k % 2 = 1
    · rw [if_pos hk] at h8
      refine ⟨7, by decide, (h8.mul_right 7).trans (by decide), ?_⟩
      rw [small_value (by decide)]
      simp [T, hk]
    · rw [if_neg hk] at h8
      refine ⟨5, by decide, (h8.mul_right 5).trans (by decide), ?_⟩
      rw [small_value (by decide)]
      simp [T, hk]
  · refine ⟨3 ^ offset n k, three_odd _, ?_, ?_⟩
    · rw [← pow_add]
      exact anchor h (offset_spec n k h)
    · rw [T, if_neg (by omega), if_neg (by omega)]

end OMA.SolA259663C2

open OMA.S_oeis_a259663_c2 OMA.SolA259663C2

theorem OMA.solution : type_of% @OMA.S_oeis_a259663_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS hS1
    obtain ⟨m, q, hq, hm, hSq⟩ := decompose S hS
    obtain ⟨b, _, _, hb, _, hcl⟩ := classify S m q hq hm hSq hS1
    exact ⟨b + 1, m, by omega, hm, (hcl _ _).mpr ⟨rfl, rfl⟩⟩
  · intro n k hn _
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    obtain ⟨c, hc, hck, ht⟩ := coefficient (d + 1) k hn
    rw [ht]
    exact ⟨Nat.mod_lt _ (by positivity), fun _ hS hS1 => class_iff hc hck hS hS1⟩
  · intro n j hn hj
    constructor
    · have h := any_offset (k := j) (i := 0) hn hj
      rw [pow_zero, mul_one] at h
      have hlt : (2 : ℕ) ^ j < 2 ^ (n + j) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact h.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt))
    · intro i _ hij
      apply any_offset hn
      rwa [Nat.sub_add_cancel hij.le]
