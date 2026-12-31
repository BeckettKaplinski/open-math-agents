import OMAStatements.S_oeis_a233574_c2

open OMA.S_oeis_a233574_c2

private lemma negDigits {w : List ℤ} (h : digits w) : digits (negate w) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  specialize h x hx
  omega

private lemma negValue (w : List ℤ) : value (negate w) = -value w := by
  induction w with
  | nil => simp [negate, value]
  | cons d w ih =>
    change (-d) + 3 * value (negate w) = -(d + 3 * value w)
    rw [ih]
    ring

private lemma appendValue (w v : List ℤ) :
    value (w ++ v) = value w + 3 ^ w.length * value v := by
  induction w with
  | nil => simp [value]
  | cons d w ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

private lemma powerOdd (n : ℕ) : ∃ t : ℤ, (3 : ℤ)^n = 2*t+1 ∧ (n : ℤ) ≤ t := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht, hn⟩ := ih
    refine ⟨3*t+1, ?_, by omega⟩
    rw [pow_succ, ht]
    ring

/- 逐位取平衡余数。3^k 为奇数，商不会落在开区间的端点。 -/
private lemma expand (k : ℕ) (z : ℤ) (lo : -(3 : ℤ)^k < 2*z)
    (hi : 2*z < (3 : ℤ)^k) :
    ∃ w, digits w ∧ List.length w = k ∧ value w = z := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero] at lo hi
    exact ⟨[], by simp [digits], rfl, by change 0 = z; omega⟩
  | succ k ih =>
    rw [pow_succ] at lo hi
    obtain ⟨t, ht, _⟩ := powerOdd k
    let q := (z+1)/3
    let d := z - 3*q
    have hd : -1 ≤ d ∧ d ≤ 1 := by unfold d q; omega
    obtain ⟨w, hw, hl, hv⟩ := ih q (by omega) (by omega)
    refine ⟨d :: w, ?_, by simp [hl], ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hd
      · exact hw x h
    · rw [value, hv]
      unfold d
      ring

private lemma splitNumber (n : ℕ) :
    ∃ (w : List ℤ) (c : ℤ), digits w ∧ (0 ≤ c ∧ c ≤ 1) ∧
      2 * value w + 3 ^ w.length * c = (n : ℤ) := by
  obtain ⟨t, ht, hn⟩ := powerOdd n
  by_cases h : (n : ℤ) % 2 = 0
  · obtain ⟨w, hw, hl, hv⟩ := expand n ((n : ℤ)/2) (by omega) (by omega)
    exact ⟨w, 0, hw, by norm_num, by rw [hv, mul_zero]; omega⟩
  · obtain ⟨w, hw, hl, hv⟩ := expand n ((n : ℤ)/2 - t) (by omega) (by omega)
    exact ⟨w, 1, hw, by norm_num, by rw [hl, hv, mul_one]; omega⟩

private lemma palAbs {w : List ℤ} (hw : digits w) (hr : w.reverse = w) :
    palindrome (value w).natAbs := by
  by_cases h : 0 ≤ value w
  · exact ⟨w, hw, hr, by omega⟩
  · refine ⟨negate w, negDigits hw, ?_, by rw [negValue]; omega⟩
    rw [negate, ← List.map_reverse, hr]

private lemma antiAbs {w : List ℤ} (hw : digits w) (hr : w.reverse = negate w) :
    antipalindrome (value w).natAbs := by
  by_cases h : 0 ≤ value w
  · exact ⟨w, hw, hr, by omega⟩
  · refine ⟨negate w, negDigits hw, ?_, by rw [negValue]; omega⟩
    unfold negate at *
    rw [← List.map_reverse, hr]

/- 两个数的高位互相抵消，低位之和为两倍的原字值，中心位补足奇偶性。 -/
private lemma candidate (n : ℕ) : ∃ a, program n a := by
  obtain ⟨w, c, hw, hc, he⟩ := splitNumber n
  let p := w ++ (c :: w.reverse)
  let b := w ++ (0 :: negate w.reverse)
  have hr : digits w.reverse := by simpa [digits] using hw
  have hp : palindrome (value p).natAbs := by
    apply palAbs
    · intro x hx
      simp only [p, List.mem_append, List.mem_cons] at hx
      rcases hx with h | rfl | h
      · exact hw x h
      · omega
      · exact hr x h
    · simp [p, List.append_assoc]
  have hb : antipalindrome (value b).natAbs := by
    apply antiAbs
    · have hd := negDigits hr
      intro x hx
      simp only [b, List.mem_append, List.mem_cons] at hx
      rcases hx with h | rfl | h
      · exact hw x h
      · norm_num
      · exact hd x h
    · simp [b, negate, List.map_map, List.append_assoc]
  have eq : value p + value b = (n : ℤ) := by
    unfold p b
    rw [appendValue, appendValue, value, value, negValue]
    linear_combination he
  by_cases h : value b ≤ value p
  · refine ⟨(value p).natAbs, by omega, Or.inl ⟨hp, ?_⟩⟩
    rwa [show Nat.dist n (value p).natAbs = (value b).natAbs by unfold Nat.dist; omega]
  · refine ⟨(value b).natAbs, by omega, Or.inr ⟨hb, ?_⟩⟩
    rwa [show Nat.dist n (value b).natAbs = (value p).natAbs by unfold Nat.dist; omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a233574_c2.main := by
  classical
  intro n
  have h := candidate n
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hx => Nat.find_min' h hx⟩
