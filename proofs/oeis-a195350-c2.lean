import OMAStatements.S_oeis_a195350_c2

/-!
两个取整数列的误差区间分别为 [-1, 0] 和 [1, 2]。
利用公比的三次方程，消去中间一步误差后，剩下两个误差的系数均为正。
由此直接证明整数递推，再在 ℚ⟦X⟧ 中比较生成函数。
-/

namespace OMA.A195350C2

open S_oeis_a195350_c2 PowerSeries

noncomputable section

private def u : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
private def b : ℝ := 1 / (u - 1)

private lemma cube : u ^ 3 = 2 := by
  unfold u
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma root_bounds : 1.2599 < u ∧ u < 1.25993 := by
  have hu : 0 < u := by unfold u; positivity
  constructor
  · by_contra! h
    have hc := pow_le_pow_left₀ hu.le h 3
    rw [cube] at hc
    norm_num at hc
  · by_contra! h
    have hc := pow_le_pow_left₀ (by norm_num) h 3
    rw [cube] at hc
    norm_num at hc

private lemma bounds : 3.847 < b ∧ b < 3.848 := by
  obtain ⟨hl, hh⟩ := root_bounds
  have hp : 0 < u - 1 := by linarith
  unfold b
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

private lemma cubic : b ^ 3 = 3 * b ^ 2 + 3 * b + 1 := by
  have hn : u - 1 ≠ 0 := by linarith [root_bounds.1]
  unfold b
  field_simp
  linear_combination -cube

/-- 若 z 满足当前的三阶递推，候选下一项的误差可由前两个误差表示。 -/
private lemma next_error (w x y z d : ℝ) (hz : z = 3 * y + 3 * x + w + d) :
    (3 * z + 3 * y + x + d) - b * z =
      (4 - b) * d + (12 - 3 * b) * (y - b * x) + (10 + 9 * b - 3 * b ^ 2) * (x - b * w) := by
  rw [hz]
  linear_combination -3 * w * cubic

private lemma interior (s w x y z : ℝ) (hs : s = -1 ∨ s = 1)
    (hx : s ≤ x - b * w ∧ x - b * w ≤ s + 1)
    (hy : s ≤ y - b * x ∧ y - b * x ≤ s + 1)
    (hz : z = 3 * y + 3 * x + w + (1 + 2 * s)) :
    s < (3 * z + 3 * y + x + (1 + 2 * s)) - b * z ∧
      (3 * z + 3 * y + x + (1 + 2 * s)) - b * z < s + 1 := by
  rw [next_error w x y z _ hz]
  obtain ⟨hl, hu⟩ := bounds
  have hl2 := pow_le_pow_left₀ (by norm_num) hl.le 2
  have hu2 := pow_le_pow_left₀ (by linarith) hu.le 2
  have ha : 0 ≤ 12 - 3 * b := by linarith
  have hb : 0 ≤ 10 + 9 * b - 3 * b ^ 2 := by linarith
  have hlow := add_le_add (mul_le_mul_of_nonneg_left hy.1 ha) (mul_le_mul_of_nonneg_left hx.1 hb)
  have hupp := add_le_add (mul_le_mul_of_nonneg_left hy.2 ha) (mul_le_mul_of_nonneg_left hx.2 hb)
  rcases hs with rfl | rfl <;> constructor <;> linarith only [hl, hu, hl2, hu2, hlow, hupp]

private def Rounded (s : ℤ) (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (s : ℝ) ≤ (f (n + 2) : ℝ) - b * f (n + 1) ∧
    (f (n + 2) : ℝ) - b * f (n + 1) ≤ (s : ℝ) + 1

private lemma floor_rounded : Rounded (-1) a301483 := by
  intro n
  have h := Int.floor_eq_iff.mp (show
    ⌊(a301483 (n + 1) : ℝ) / (u - 1)⌋ = a301483 (n + 2) from rfl)
  rw [show b * (a301483 (n + 1) : ℝ) = (a301483 (n + 1) : ℝ) / (u - 1) by unfold b; ring]
  push_cast
  constructor <;> linarith [h.1, h.2]

private lemma ceil_rounded : Rounded 1 a303647 := by
  intro n
  have h := Int.ceil_eq_iff.mp (show
    ⌈(a303647 (n + 1) : ℝ) / (u - 1) + 1⌉ = a303647 (n + 2) from rfl)
  rw [show b * (a303647 (n + 1) : ℝ) = (a303647 (n + 1) : ℝ) / (u - 1) by unfold b; ring]
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- 若候选整数的误差严格在区间内部，任何满足闭区间约束的整数都与它相等。 -/
private lemma unique_term {s : ℤ} {f : ℕ → ℤ} (h : Rounded s f) (n : ℕ) (m : ℤ)
    (hm : (s : ℝ) < m - b * f (n + 1) ∧ (m : ℝ) - b * f (n + 1) < (s : ℝ) + 1) :
    f (n + 2) = m := by
  obtain ⟨hl, hu⟩ := h n
  have h₁ : (m : ℝ) < (f (n + 2) : ℝ) + 1 := by linarith [hm.2]
  have h₂ : (f (n + 2) : ℝ) < (m : ℝ) + 1 := by linarith [hm.1]
  have h₃ : m < f (n + 2) + 1 := by exact_mod_cast h₁
  have h₄ : f (n + 2) < m + 1 := by exact_mod_cast h₂
  omega

private lemma recurrence {s : ℤ} {f : ℕ → ℤ} (hs : s = -1 ∨ s = 1)
    (h : Rounded s f) (h1 : f 1 = 1) :
    f 2 = 4 + s ∧ f 3 = 16 + 5 * s ∧
    ∀ n : ℕ, f (n + 4) = 3 * f (n + 3) + 3 * f (n + 2) + f (n + 1) + (1 + 2 * s) := by
  obtain ⟨hl, hu⟩ := bounds
  have h2 : f 2 = 4 + s := by
    apply unique_term h 0
    rw [show 0 + 1 = (1 : ℕ) by rfl, h1]
    rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have h3 : f 3 = 16 + 5 * s := by
    apply unique_term h 1
    rw [show 1 + 1 = (2 : ℕ) by rfl, h2]
    rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith
  refine ⟨h2, h3, ?_⟩
  intro n
  induction n with
  | zero =>
    apply unique_term h 2
    change (s : ℝ) < ((3 * f 3 + 3 * f 2 + f 1 + (1 + 2 * s) : ℤ) : ℝ) - b * f 3 ∧
      ((3 * f 3 + 3 * f 2 + f 1 + (1 + 2 * s) : ℤ) : ℝ) - b * f 3 < (s : ℝ) + 1
    rw [h1, h2, h3]
    rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith
  | succ n ih =>
    apply unique_term h (n + 3)
    push_cast
    have hs' : (s : ℝ) = -1 ∨ (s : ℝ) = 1 := by exact_mod_cast hs
    have hz := congrArg (fun v : ℤ => (v : ℝ)) ih
    push_cast at hz
    exact interior s (f (n + 1)) (f (n + 2)) (f (n + 3)) (f (n + 4)) hs'
      (h n) (h (n + 1)) hz

private def D : ℚ⟦X⟧ := 1 - 4 * X + 2 * X ^ 3 + X ^ 4

private def series (f : ℕ → ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (f n : ℚ)

/-- 相邻两次递推相减消去常数项，所得四阶递推由分母 D 编码。 -/
private lemma generating_function {s : ℤ} {f : ℕ → ℤ} (hs : s = -1 ∨ s = 1)
    (h : Rounded s f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    D * series f = X ^ 1 + C (s : ℚ) * X ^ 2 + C (s : ℚ) * X ^ 3 := by
  obtain ⟨h2, h3, hr⟩ := recurrence hs h h1
  have hd (n : ℕ) : f (n + 4) - 4 * f (n + 3) + 2 * f (n + 1) + f n = 0 := by
    cases n with
    | zero =>
      have h4 : f 4 = 3 * f 3 + 3 * f 2 + f 1 + (1 + 2 * s) := hr 0
      change f 4 - 4 * f 3 + 2 * f 1 + f 0 = 0
      linarith
    | succ n =>
      change f (n + 5) - 4 * f (n + 4) + 2 * f (n + 2) + f (n + 1) = 0
      have hnext := hr (n + 1)
      simp only [Nat.add_assoc] at hnext
      linear_combination hnext - hr n
  have hmul : D * series f = series f - C 4 * (X ^ 1 * series f) +
      C 2 * (X ^ 3 * series f) + X ^ 4 * series f := by
    unfold D
    simp only [map_ofNat]
    ring
  rw [hmul]
  apply PowerSeries.ext
  intro k
  simp only [series, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [h0, h1, h2, h3]
    ring
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  have hq := congrArg (fun m : ℤ => (m : ℚ)) (hd n)
  push_cast at hq
  simp (disch := omega) only [if_pos, if_neg, show n + 4 - 1 = n + 3 by omega,
    show n + 4 - 3 = n + 1 by omega, Nat.add_sub_cancel, mul_zero, add_zero]
  exact hq

/-- 常数 1 补回 A195350 的第 0 项。最后的 X^5 决定了修订后的偏移量。 -/
private lemma identity :
    (1 - 3 * X - X ^ 2) * D⁻¹ =
      1 + series a301483 - X ^ 2 * series a303647 + X ^ 5 * D⁻¹ := by
  have hf := generating_function (Or.inl rfl) floor_rounded rfl rfl
  have hg := generating_function (Or.inr rfl) ceil_rounded rfl rfl
  have hinv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by simp [D])
  have hn : (1 - 3 * X - X ^ 2 : ℚ⟦X⟧) =
      D * (1 + series a301483 - X ^ 2 * series a303647) + X ^ 5 := by
    rw [mul_sub, mul_add, mul_one, hf, mul_left_comm D (X ^ 2), hg]
    simp only [D, Int.cast_neg, Int.cast_one, map_neg, map_one]
    ring
  rw [hn, add_mul, mul_right_comm D _ D⁻¹, hinv, one_mul]

end
end OMA.A195350C2

open OMA.A195350C2 OMA.S_oeis_a195350_c2 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a195350_c2.main := by
  intro n hn
  change coeff n ((1 - 3 * X - X ^ 2) * D⁻¹) =
    (a301483 n : ℚ) - (a303647 (n - 2) : ℚ) + coeff (n - 5) D⁻¹
  rw [identity]
  simp (disch := omega) only [map_add, map_sub, coeff_one, coeff_X_pow_mul',
    series, coeff_mk, if_pos, if_neg, zero_add]
