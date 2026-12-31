import OMAStatements.S_oeis_a072834_c2

open OMA.S_oeis_a072834_c2
open Filter

namespace OMAaux

lemma shell_finite (m : ℕ) : (shell m).Finite := by
  let B : ℤ := 8 * (m : ℤ) + 1
  have box : {y : Fin 8 → ℤ | ∀ i, y i ∈ Set.Icc (-B) B}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin 8 => Set.Icc (-B) B) (fun _ => Set.finite_Icc _ _)
  apply box.subset
  rintro y ⟨_, _, hy⟩ i
  have h : y i ^ 2 ≤ 8 * (m : ℤ) := by
    rw [← hy]
    exact Finset.single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  rw [Set.mem_Icc]
  dsimp [B]
  constructor <;> nlinarith [sq_nonneg (2 * y i - 1), sq_nonneg (2 * y i + 1)]

lemma center_sum (x : Fin 8 → ℤ) (s : ℤ) :
    (∑ i, (8 * x i - s)) = 8 * (∑ i, x i) - 8 * s := by
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma center_norm (x : Fin 8 → ℤ) (s : ℤ) (hx : (∑ i, x i) = s) :
    (∑ i, (8 * x i - s) ^ 2) = 8 * (8 * (∑ i, x i ^ 2) - s ^ 2) := by
  have h (z : ℤ) : (8 * z - s) ^ 2 = 64 * z ^ 2 - (16 * s) * z + s ^ 2 := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- 取公共余数的相反数 s，令 yᵢ = 8xᵢ − s，得到整系数二次型。 -/
lemma coeff_iff (m : ℕ) :
    PowerSeries.coeff m F8q2 ≠ 0 ↔
      ∃ (x : Fin 8 → ℤ) (s : ℤ), 0 ≤ s ∧ s < 8 ∧ (∑ i, x i) = s ∧
        8 * (∑ i, x i ^ 2) - s ^ 2 = (m : ℤ) := by
  rw [F8q2, PowerSeries.coeff_mk, ← Nat.pos_iff_ne_zero, Set.ncard_pos (shell_finite m)]
  constructor
  · rintro ⟨y, hy, hr, hn⟩
    let s := (-y 0) % 8
    let x : Fin 8 → ℤ := fun i => (y i + s) / 8
    have he (i : Fin 8) : 8 * x i - s = y i := by
      have hi := hr i
      dsimp [x, s]
      omega
    have hsum := center_sum x s
    simp only [he, hy] at hsum
    have hx : (∑ i, x i) = s := by omega
    have hsq := center_norm x s hx
    simp only [he, hn] at hsq
    exact ⟨x, s, by dsimp [s]; omega, by dsimp [s]; omega, hx, by omega⟩
  · rintro ⟨x, s, _, _, hx, hm⟩
    refine ⟨fun i => 8 * x i - s, ?_, ?_, ?_⟩
    · simp only [center_sum, hx, sub_self]
    · intro i
      dsimp
      omega
    · rw [center_norm x s hx, hm]

/-- 任一整数与它的平方同奇偶，求和后仍然成立。 -/
lemma parity_sum (x : Fin 8 → ℤ) : 2 ∣ (∑ i, x i ^ 2) - ∑ i, x i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, x i = 2 * k ∨ x i = 2 * k + 1 :=
    ⟨x i / 2, by omega⟩
  · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩

def b (n : ℕ) := 4 * n + pa (n % 4)

lemma in_range (m : ℕ) (hm : m % 16 = 0 ∨ m % 16 = 7 ∨ m % 16 = 12 ∨ m % 16 = 15) :
    m ∈ Set.range b := by
  rcases hm with h | h | h | h
  · exact ⟨4 * (m / 16), by unfold b pa; split_ifs <;> omega⟩
  · exact ⟨4 * (m / 16) + 1, by unfold b pa; split_ifs <;> omega⟩
  · exact ⟨4 * (m / 16) + 2, by unfold b pa; split_ifs <;> omega⟩
  · exact ⟨4 * (m / 16) + 3, by unfold b pa; split_ifs <;> omega⟩

lemma necessary (m : ℕ) (hm : PowerSeries.coeff m F8q2 ≠ 0) : m ∈ Set.range b := by
  obtain ⟨x, s, hs, hlt, hx, h⟩ := (coeff_iff m).mp hm
  obtain ⟨t, ht⟩ := parity_sum x
  rw [hx] at ht
  apply in_range
  interval_cases s <;> norm_num at h <;> omega

/-- 把 z 拆成差为 z 的一对整数。和为 0 或 1，恰为 z² 除以 4 的余数。 -/
lemma split_square (z : ℤ) :
    ∃ u v : ℤ, 0 ≤ u + v ∧ u + v ≤ 1 ∧ z ^ 2 % 4 = u + v ∧
      2 * (u ^ 2 + v ^ 2) = z ^ 2 + (u + v) := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
  · refine ⟨k, -k, by omega, by omega, ?_, by rw [hk]; ring⟩
    rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
    omega
  · refine ⟨k + 1, -k, by omega, by omega, ?_, by rw [hk]; ring⟩
    rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]
    omega

lemma correction (s : ℤ) (n : ℕ) (hs : 0 ≤ s) (hu : s ≤ 4)
    (hr : (n : ℤ) % 4 = s % 4) : (pa (n % 4) : ℤ) = 4 * s - s ^ 2 := by
  unfold pa
  interval_cases s <;> norm_num at hr ⊢ <;> split_ifs <;> omega

/-- 四平方表示给出四对坐标。奇数的个数 s 决定范数中的修正项。 -/
lemma sufficient (n : ℕ) : PowerSeries.coeff (b n) F8q2 ≠ 0 := by
  obtain ⟨w, x, y, z, h⟩ := Nat.sum_four_squares n
  have hn : (w : ℤ) ^ 2 + (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = (n : ℤ) := by
    exact_mod_cast h
  obtain ⟨u₁, v₁, l₁, r₁, e₁, q₁⟩ := split_square w
  obtain ⟨u₂, v₂, l₂, r₂, e₂, q₂⟩ := split_square x
  obtain ⟨u₃, v₃, l₃, r₃, e₃, q₃⟩ := split_square y
  obtain ⟨u₄, v₄, l₄, r₄, e₄, q₄⟩ := split_square z
  let s := (u₁ + v₁) + (u₂ + v₂) + (u₃ + v₃) + (u₄ + v₄)
  have hs : 0 ≤ s := by dsimp [s]; omega
  have hu : s ≤ 4 := by dsimp [s]; omega
  have hr : (n : ℤ) % 4 = s % 4 := by dsimp [s]; omega
  have hp := correction s n hs hu hr
  apply (coeff_iff (b n)).mpr
  refine ⟨![u₁, v₁, u₂, v₂, u₃, v₃, u₄, v₄], s, hs, by omega, ?_, ?_⟩
  · simp [Fin.sum_univ_succ, s]
    ring
  · simp [Fin.sum_univ_succ, b]
    have hq : 2 * ((u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2) +
        (u₃ ^ 2 + v₃ ^ 2) + (u₄ ^ 2 + v₄ ^ 2)) = (n : ℤ) + s := by
      dsimp [s]
      linarith only [q₁, q₂, q₃, q₄, hn]
    linarith only [hq, hp]

lemma b_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold b pa
  split_ifs <;> omega

lemma support_eq :
    Set.ofPred (fun m => PowerSeries.coeff m F8q2 ≠ 0) = Set.range b := by
  ext m
  constructor
  · exact necessary m
  · rintro ⟨n, rfl⟩
    exact sufficient n

lemma ratio_bounds (n : ℕ) (hn : 0 < n) :
    (4 : ℝ) ≤ (b n : ℝ) / n ∧ (b n : ℝ) / n ≤ 4 + 4 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : pa (n % 4) ≤ 4 := by unfold pa; split_ifs <;> omega
  unfold b
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast hp) hn'.le) _⟩

lemma ratio_limit : Tendsto (fun n : ℕ => (b n : ℝ) / n) atTop (nhds 4) := by
  have ht : Tendsto (fun n : ℕ => (4 : ℝ) + 4 / n) atTop (nhds 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (ratio_bounds n hn).1
  · exact (eventually_gt_atTop 0).mono fun n hn => (ratio_bounds n hn).2

end OMAaux

open OMAaux

theorem OMA.solution : type_of% @OMA.S_oeis_a072834_c2.main := by
  have hi : (Set.ofPred (fun m => PowerSeries.coeff m F8q2 ≠ 0)).Infinite := by
    rw [support_eq]
    exact Set.infinite_range_of_injective b_strict.injective
  have ha : StrictMono a := Nat.nth_strictMono hi
  have hr : Set.range a = Set.ofPred (fun m => PowerSeries.coeff m F8q2 ≠ 0) :=
    Nat.range_nth_of_infinite hi
  have hab : a = b := (ha.range_inj b_strict).mp (hr.trans support_eq)
  refine ⟨ha, ?_, ?_⟩
  · intro m
    exact (Set.ext_iff.mp hr m).symm
  · rw [hab]
    refine ⟨fun _ => rfl, ratio_limit, fun n hn => (ratio_bounds n hn).1, ?_⟩
    intro n
    unfold b
    rw [show (n + 4) % 4 = n % 4 by omega]
    omega
