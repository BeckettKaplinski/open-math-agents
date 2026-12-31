import OMAStatements.S_oeis_a288307_c2

open Filter OMA.S_oeis_a288307_c2

/-! 评审 #122261 中 chalu72 指出了正确起点和前缀增长性质。
这里直接在二进制串上归纳，逐个处理一轮替换产生的 0。 -/

-- 后缀以 1 开头时，任何一对 00 都不会跨越拼接处。
private theorem step_append_one (xs ys : List Bool) :
    step (xs ++ true :: ys) = step xs ++ step (true :: ys) := by
  match xs with
  | [] => rfl
  | [false] => rfl
  | true :: zs => simp [step, step_append_one zs ys]
  | false :: false :: zs => simp [step, step_append_one zs ys]
  | false :: true :: zs => simp [step, step_append_one zs ys]

private theorem word_growth (t : ℕ) :
    ∃ xs, word (t + 1) = word t ++ true :: xs ∧ false ∈ xs := by
  induction t with
  | zero => exact ⟨[false], rfl, by simp⟩
  | succ t ih =>
    obtain ⟨xs, hx, _⟩ := ih
    refine ⟨true :: false :: step xs, ?_, by simp⟩
    change step (word (t + 1)) = step (word t) ++ step (true :: xs)
    rw [hx, step_append_one]

private theorem places_append (xs ys : List Bool) (p : ℕ) :
    places false p (xs ++ ys) =
      places false p xs ++ places false (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [places]
  | cons b xs ih =>
    cases b <;> simp [places, ih, Nat.add_right_comm p 1, Nat.add_assoc]

private theorem has_zero (xs : List Bool) (p : ℕ) (h : false ∈ xs) :
    0 < (places false p xs).length := by
  induction xs generalizing p with
  | nil => simp at h
  | cons b xs ih =>
    cases b with
    | false => simp [places]
    | true => simpa [places] using ih (p + 1) (by simpa using h)

private theorem places_growth (t : ℕ) :
    ∃ ys, places false 1 (word (t + 1)) = places false 1 (word t) ++ ys ∧
      0 < ys.length := by
  obtain ⟨xs, hx, hz⟩ := word_growth t
  rw [hx, places_append]
  exact ⟨_, rfl, has_zero (true :: xs) _ (by simp [hz])⟩

private theorem enough_zeros (t : ℕ) :
    t + 2 ≤ (places false 1 (word t)).length := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    obtain ⟨ys, he, hy⟩ := places_growth t
    rw [he, List.length_append]
    omega

-- 第 n 轮已经有足够多的 0，以后只能在位置表的右端追加新项。
private theorem position_exists (n : ℕ) : ∃ p, isPosition n p := by
  have hn : n - 1 < (places false 1 (word n)).length := by
    have := enough_zeros n
    omega
  refine ⟨(places false 1 (word n))[n - 1], eventually_atTop.2 ⟨n, ?_⟩⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact List.getElem?_eq_getElem hn
  | succ t ht ih =>
    obtain ⟨ys, he, _⟩ := places_growth t
    have := enough_zeros t
    rw [he, List.getElem?_append_left (by omega)]
    exact ih

-- 一轮替换后，从 p 起算的第 i + 1 个 0 至迟出现在 p + 3i + 2。
private theorem step_bounds (xs : List Bool) (p i q : ℕ)
    (h : (places false p (step xs))[i]? = some q) :
    p + i ≤ q ∧ q ≤ p + 3 * i + 2 := by
  match xs with
  | [] => simp [step, places] at h
  | [false] =>
    cases i <;> simp [step, places] at h
    omega
  | true :: zs =>
    match i with
    | 0 => simp [step, places] at h; omega
    | j + 1 =>
      have := step_bounds zs (p + 3) j q (by simpa [step, places] using h)
      omega
  | false :: true :: zs =>
    match i with
    | 0 => simp [step, places] at h; omega
    | j + 1 =>
      have := step_bounds (true :: zs) (p + 1) j q (by simpa [step, places] using h)
      omega
  | false :: false :: zs =>
    match i with
    | 0 | 1 | 2 => simp [step, places] at h; omega
    | j + 3 =>
      have := step_bounds zs (p + 4) j q (by simpa [step, places] using h)
      omega

private theorem starts_two (t : ℕ) : ∃ xs, word t = false :: false :: xs := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ t ih =>
    obtain ⟨xs, hx⟩ := ih
    exact ⟨true :: false :: step xs, by rw [word, hx]; rfl⟩

-- 去掉固定前缀 0010，剩余部分正好是一轮替换的像。
private theorem position_bounds (n q : ℕ) (hn : 3 ≤ n) (hq : isPosition n q) :
    n < q ∧ q < 3 * n := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 hq
  have h := ht (t + 1) (by omega)
  obtain ⟨xs, hx⟩ := starts_two t
  rw [word, hx] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  cases k with
  | zero => simp [step, places] at h; omega
  | succ j =>
    have hj : 3 + j.succ - 1 = j + 3 := by omega
    rw [hj] at h
    have := step_bounds xs 5 j q (by simpa [step, places] using h)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288307_c2.main := by
  choose a ha using position_exists
  refine ⟨a, fun n _ => ha n, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := position_bounds n (a n) hn (ha n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' : (1 : ℝ) < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hn', one_mul]
    exact_mod_cast hl
  have hu' : (a n : ℝ) / n < 3 := by
    rw [div_lt_iff₀ hn']
    exact_mod_cast hu
  constructor <;> linarith
