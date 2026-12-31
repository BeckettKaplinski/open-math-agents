import OMAStatements.S_oeis_a290278_c2

/-!
若 x + y + 1 = i * b^k 且 i ≤ b，最低 k 位逐位互补，剩余两位之和为 i - 1。
把 i - 1 加到 i 的倍数上不会产生进位，因为 i 整除 b。
由此得到两种求和项的反对称性，再把任意前缀与反向后缀配对。
-/

open Finset OMA.S_oeis_a290278_c2

namespace DigitReflection

variable {b i j k : ℕ}

private theorem split_digit (hb : 2 ≤ b) (n : ℕ) :
    d b n = n % b + d b (n / b) := by
  by_cases hn : n = 0
  · simp [hn, d]
  simp only [d, Nat.digits_eq_cons_digits_div hb hn, List.sum_cons]

private theorem low_digit (hb : 2 ≤ b) {r : ℕ} (hr : r < b) (q : ℕ) :
    d b (r + b * q) = r + d b q := by
  by_cases h : r ≠ 0 ∨ q ≠ 0
  · simp only [d, Nat.digits_add b hb r q hr h, List.sum_cons]
  push Not at h
  simp [h.1, h.2, d]

private theorem small_digit (hb : 2 ≤ b) {r : ℕ} (hr : r < b) : d b r = r := by
  simpa [d] using low_digit hb hr 0

private theorem complement (hb : 2 ≤ b) (hi : i ≤ b) (k x y : ℕ)
    (h : x + y + 1 = i * b ^ k) : d b x + d b y + 1 = i + k * (b - 1) := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, mul_one] at h
    rw [small_digit hb (show x < b by omega), small_digit hb (show y < b by omega)]
    simpa using h
  | succ k ih =>
    rw [pow_succ', mul_left_comm i b] at h
    have hx := Nat.mod_add_div x b
    have hy := Nat.mod_add_div y b
    have rx := Nat.mod_lt x (show 0 < b by omega)
    have ry := Nat.mod_lt y (show 0 < b by omega)
    have hq : x / b + y / b + 1 = i * b ^ k := by
      apply le_antisymm
      · by_contra! bad
        have hle := Nat.mul_le_mul_left b (show i * b ^ k ≤ x / b + y / b by omega)
        rw [mul_add] at hle
        omega
      · by_contra! bad
        have hle := Nat.mul_le_mul_left b (show x / b + y / b + 1 + 1 ≤ i * b ^ k by omega)
        simp only [mul_add, mul_one] at hle
        omega
    have hr : x % b + y % b + 1 = b := by
      rw [← hq, mul_add, mul_add, mul_one] at h
      omega
    have hrec := ih _ _ hq
    rw [split_digit hb x, split_digit hb y, Nat.succ_mul]
    omega

private theorem no_carry (hb : 2 ≤ b) (hi : i ∣ b) (m : ℕ) :
    d b (i * m + (i - 1)) = d b (i * m) + (i - 1) := by
  have hip := Nat.pos_of_dvd_of_pos hi (show 0 < b by omega)
  obtain ⟨c, hc⟩ := hi
  have hcp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ (show 0 < b by omega) : 0 < i * c)
  have hr : i * (m % c) + i ≤ b := by
    rw [← Nat.mul_succ, hc]
    exact Nat.mul_le_mul_left i (Nat.mod_lt m hcp)
  have he : i * m = i * (m % c) + b * (m / c) := by
    rw [hc, mul_assoc, ← mul_add, Nat.mod_add_div]
  rw [he, add_right_comm, low_digit hb (show i * (m % c) + (i - 1) < b by omega),
    low_digit hb (show i * (m % c) < b by omega)]
  omega

private theorem scaled (hb : 2 ≤ b) (hi : i ∣ b) {n m : ℕ}
    (h : n + m + 1 = b ^ k) : d b (i * n) + d b (i * m) = k * (b - 1) := by
  have hb0 : 0 < b := by omega
  have hip := Nat.pos_of_dvd_of_pos hi hb0
  have he : i * n + (i * m + (i - 1)) + 1 = i * b ^ k := by
    rw [← h, mul_add, mul_add, mul_one]
    omega
  have hc := complement hb (Nat.le_of_dvd hb0 hi) k _ _ he
  rw [no_carry hb hi] at hc
  omega

private theorem reflect_sum (f : ℕ → ℤ) {N : ℕ} (hf : ∀ t < N, f t = -f (N - 1 - t))
    {m n : ℕ} (h : m + n = N) :
    ∑ t ∈ range m, f t = ∑ t ∈ range n, f t := by
  have cut (u v : ℕ) (huv : u + v = N) :
      ∑ t ∈ range N, f t = (∑ t ∈ range u, f t) - ∑ t ∈ range v, f t := by
    have tail : ∑ t ∈ range v, f (u + t) = ∑ t ∈ range v, -f (v - 1 - t) := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      rw [hf (u + t) (by omega), show N - 1 - (u + t) = v - 1 - t by omega]
    rw [← huv, sum_range_add, tail, sum_neg_distrib, sum_range_reflect, sub_eq_add_neg]
  have h₁ := cut m n h
  have h₂ := cut n m (by omega)
  omega

private theorem block (hb : 2 ≤ b) (hi : i ∣ b) (hj : j ∣ b) (hk : 0 < k) :
    (∀ n ≤ b ^ k - 1, diff b i j n = -diff b i j (b ^ k - 1 - n)) ∧
    (∀ n ≤ b ^ k - 2,
      G b i j n = G b i j (b ^ k - 2 - n) ∧ F b i j n = F b i j (b ^ k - 2 - n)) ∧
    G b i j (b ^ k - 2) = 0 ∧ F b i j (b ^ k - 2) = 0 := by
  have hpow : 2 ≤ b ^ k := hb.trans (Nat.le_self_pow hk.ne' b)
  have anti (n : ℕ) (hn : n < b ^ k) :
      diff b i j n = -diff b i j (b ^ k - 1 - n) := by
    have he : n + (b ^ k - 1 - n) + 1 = b ^ k := by omega
    have hi' := scaled hb hi he
    have hj' := scaled hb hj he
    unfold diff
    omega
  have signs (n : ℕ) (hn : n < b ^ k) :
      (diff b i j n).sign = -(diff b i j (b ^ k - 1 - n)).sign := by
    rw [anti n hn, Int.sign_neg]
  have symm (n : ℕ) (hn : n ≤ b ^ k - 2) :
      G b i j n = G b i j (b ^ k - 2 - n) ∧ F b i j n = F b i j (b ^ k - 2 - n) := by
    have he : (n + 1) + (b ^ k - 2 - n + 1) = b ^ k := by omega
    exact ⟨reflect_sum _ anti he, reflect_sum _ signs he⟩
  refine ⟨fun n hn => anti n (by omega), symm, ?_⟩
  simpa [G, F, diff, d] using symm (b ^ k - 2) le_rfl

/- 在低位留出足够的空间，在高位连续写 e 个 1。对 r < b，
乘以 r 后高位贡献 e * r。即使低位变化，高位也能决定差的符号。 -/
private theorem ones (hb : 2 ≤ b) (e : ℕ) :
    ∃ p : ℕ, ∀ r < b, d b (r * p) = e * r := by
  induction e with
  | zero => exact ⟨0, fun _ _ => by simp [d]⟩
  | succ e ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨1 + b * p, fun r hr => ?_⟩
    rw [mul_add, mul_one, mul_left_comm r b, low_digit hb hr, hp r hr, Nat.succ_mul, add_comm]

private theorem join_digits (hb : 2 ≤ b) {e x : ℕ} (hx : x < b ^ e) (y : ℕ) :
    d b (x + b ^ e * y) = d b x + d b y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [d]
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff hb x).mpr hx)
  unfold d
  rw [hl, ← Nat.digits_append_zeroes_append_digits hb hy]
  simp

private theorem descending_run (hb : 2 ≤ b) (hij : i < j) (hj : j < b) (L : ℕ) :
    ∃ u : ℕ, F b i j (u + L) = F b i j u - (L : ℤ) := by
  let e := b * L + 1
  obtain ⟨p, hp⟩ := ones hb e
  let u := b ^ e * p
  refine ⟨u, ?_⟩
  have steps : ∑ t ∈ range L, (diff b i j (u + 1 + t)).sign = ∑ _t ∈ range L, (-1 : ℤ) := by
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    have bound (r : ℕ) (hr : r < b) : r * (1 + t) < e :=
      Nat.lt_succ_of_le (Nat.mul_le_mul hr.le (by omega))
    have digits (r : ℕ) (hr : r < b) :
        d b (r * (u + 1 + t)) = d b (r * (1 + t)) + e * r := by
      have h : r * (1 + t) < b ^ e := (bound r hr).trans (Nat.lt_pow_self hb)
      rw [show r * (u + 1 + t) = r * (1 + t) + b ^ e * (r * p) by unfold u; ring,
        join_digits hb h, hp r hr]
    have hi := hij.trans hj
    have hlow : d b (i * (1 + t)) < e := (Nat.digit_sum_le _ _).trans_lt (bound i hi)
    have hgap := Nat.mul_le_mul_left e hij
    rw [Nat.mul_succ] at hgap
    apply Int.sign_eq_neg_one_of_neg
    unfold diff
    rw [digits i hi, digits j hj]
    omega
  unfold F
  rw [show u + L + 1 = u + 1 + L by omega, sum_range_add, steps]
  simp [sub_eq_add_neg]

private theorem unbounded (hb : 2 ≤ b) (hij : i < j) (hj : j < b) (M : ℕ) :
    ∃ n, M < (F b i j n).natAbs := by
  obtain ⟨u, hu⟩ := descending_run hb hij hj (2 * M + 1)
  by_contra! h
  have h₁ := h u
  have h₂ := h (u + (2 * M + 1))
  omega

end DigitReflection

open DigitReflection

theorem OMA.solution : type_of% @OMA.S_oeis_a290278_c2.main := by
  refine ⟨fun _ _ _ _ hb hi hj hk => block hb hi hj hk, ?_, ?_⟩
  · intro k hk m t ht
    have he : 2 ∣ 10 ^ k := dvd_pow (by decide : 2 ∣ (10 : ℕ)) hk.ne'
    have hp : 10 ≤ 10 ^ k := Nat.le_self_pow hk.ne' 10
    have h : 10 ^ k - 2 - (m - t) = m + t := by unfold m at *; omega
    have hn : m - t ≤ 10 ^ k - 2 := by unfold m; omega
    have hs := (block (by decide : 2 ≤ (10 : ℕ)) (by decide : 5 ∣ (10 : ℕ))
      (by decide : 1 ∣ (10 : ℕ)) hk).2.1 (m - t) hn
    rw [h] at hs
    exact hs
  · intro b i j hb hi hj hib hjb hne
    constructor
    · intro N
      have hp : N + 2 < b ^ (N + 2) := Nat.lt_pow_self hb
      exact ⟨b ^ (N + 2) - 2, by omega, (block hb hi hj (show 0 < N + 2 by omega)).2.2.2⟩
    · intro M
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact unbounded hb hij hjb M
      obtain ⟨n, hn⟩ := unbounded hb hji hib M
      have flip : F b i j n = -F b j i n := by
        unfold F
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun t _ => ?_
        unfold diff
        rw [← Int.sign_neg, neg_sub]
      exact ⟨n, by simpa only [flip, Int.natAbs_neg] using hn⟩
