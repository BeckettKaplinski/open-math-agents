import OMAStatements.S_oeis_a267058

open OMA.S_oeis_a267058 PowerSeries

-- Once the window has swallowed two background cells it is synchronized.
private theorem tail (w : List Bool) (b : Bool) (u : List Bool) (l c : Bool) :
    scan l c (w ++ b :: b :: u) = scan l c (w ++ [b,b]) ++ scan b b u := by
  induction w generalizing l c with
  | nil => rfl
  | cons x w ih => simp only [List.cons_append,scan,ih]

private theorem bg (n : ℕ) : background n = decide (n%2=1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [background,ih]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with h|h
    · rw [h,show (n+1)%2 = 1 by omega]; rfl
    · rw [h,show (n+1)%2 = 0 by omega]; rfl

private theorem longer (n : ℕ) :
    row (n+4) = row n ++ List.replicate 8 (background n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : background (n+4) = background n := by simp [bg]; omega
    rw [show n.succ+4 = n+4+1 by omega, row, ih, h, row, List.append_assoc]
    change scan (background n) (background n) (row n ++ background n :: background n :: List.replicate 8 (background n)) = _
    rw [tail, background]
    cases background n <;> rfl

private theorem jump (n : ℕ) : (a (n+4) : ℚ) =
    256*a n + (if n%2 = 1 then 255 else 0) := by
  unfold a
  rw [longer, List.map_append, List.reverse_append, Nat.ofDigits_append]
  rw [bg]
  split_ifs with h
  · rw [decide_eq_true h]
    change ((255 + 256 * a n : ℕ) : ℚ) = 256*(a n : ℚ)+255
    push_cast
    ring
  · rw [decide_eq_false h]
    change ((0 + 256 * a n : ℕ) : ℚ) = 256*(a n : ℚ)+0
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267058.main := by
  have recn (n : ℕ) (hn : 5 < n) : (a n : ℚ) =
      (a (n-2) : ℚ) + 256 * a (n-4) - 256 * a (n-6) := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
    have h := jump (k+2)
    rw [Nat.add_mod_right] at h
    simp only [Nat.reduceSubDiff]
    linear_combination h - jump k
  have val (n : ℕ) : (a n : ℚ) = 256^(n/4) * (if n/2%2 = 0 then 1 else 20) - ((n%2:ℕ):ℚ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 4
      · interval_cases n <;> norm_num [show a 0 = 1 by rfl, show a 1 = 0 by rfl,
          show a 2 = 20 by rfl, show a 3 = 19 by rfl]
      obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
      rw [jump, ih k (by omega), show (k+4)/4 = k/4+1 by omega, pow_succ,
        show (k+4)/2%2 = k/2%2 by omega, show (k+4)%2 = k%2 by omega]
      rcases show k%2 = 0 ∨ k%2 = 1 by omega with h|h <;>
        by_cases e : k/2%2 = 0 <;> norm_num [h,e] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    qify
    exact recn n hn
  · rw [show ((1-X)*(1+X)*(1-4*X)*(1+4*X)*(1+16*X^2) : ℚ⟦X⟧) =
        1-X^2-256*X^4+256*X^6 by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      ← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_C]
    by_cases h : n < 6
    · interval_cases n <;> norm_num [val]
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recn n (by omega)]
  all_goals
    intro n h
    have hf : ⌊(n:ℚ)/4⌋ = (n:ℤ)/4 := Rat.floor_natCast_div_natCast n 4
    rw [val, hf, show ((n:ℤ)/4).toNat = n/4 by omega]
    simp only [Nat.even_iff, Nat.odd_iff] at h
    rw [h]
    try rw [show (n-1)/2 = n/2 by omega]
    obtain ⟨u,v⟩ | ⟨u,v⟩ : (n/2%2=0 ∧ (n/2+1)%2=1) ∨ (n/2%2=1 ∧ (n/2+1)%2=0) := by omega
    all_goals norm_num [u,v] <;> ring
