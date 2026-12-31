import OMAStatements.S_oeis_a294527

open OMA.S_oeis_a294527 Finset

private def c (a b : ℕ) : ℚ := a.choose b

-- Shift the upper or lower argument only in directions that
-- keep denominators positive, including outside the support.
private lemma lower (a b : ℕ) :
    c a (b+1) = ((a:ℚ)-b)/(b+1) * c a b := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm _ (c _ _)]
  by_cases h : b ≤ a
  · simpa only [c,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq a b)
  simp [c,Nat.choose_eq_zero_of_lt (show a < b+1 by omega),Nat.choose_eq_zero_of_lt (show a < b by omega)]

private lemma both (a b : ℕ) :
    c (a+1) (b+1) = ((a:ℚ)+1)/(b+1)*c a b := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold c
  exact_mod_cast (Nat.add_one_mul_choose_eq a b).symm

-- Reflect the summation index so the denominator cancels against a
-- binomial factor. The resulting cubic also vanishes at the next two
-- indices, which puts all three sums on a common range.
private def T (m k : ℕ) : ℚ :=
  let i := (m:ℚ)-k
  i*(i+1)*(i+2)*c (2*k+1) m/(m+1)

private lemma row (m b : ℕ) (h : m < b) (t : b ≤ m+3) :
    a (m+3) = ∑ k ∈ range b, T m k := by
  trans ∑ k ∈ range (m+1), T m k
  · rw [a,if_pos (by omega),show m+3-2=m+1 by omega]
    let f (i : ℕ) := (i:ℚ)*c (i+2) i*c (2*(m+3)-2*i-4) (m+1)/((↑(m+3:ℕ):ℚ)-i-2)
    change ∑ i ∈ range ((m+1)/2+1), f i = _
    rw [sum_subset (f:=f) (range_mono (show (m+1)/2+1 ≤ m+1 by omega)) (by
      intro i _ hi
      simp only [mem_range] at hi
      simp [f,c,Nat.choose_eq_zero_of_lt (show 2*(m+3)-2*i-4 < m+1 by omega)])]
    conv_lhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have l := mem_range.mp hk
    have u (i : ℕ) : c (i+2) i = ((i:ℚ)+2)/2*((i:ℚ)+1) := by
      rw [show c (i+2) i = c (i+2) 2 by unfold c; exact_mod_cast (Nat.choose_symm_add (a:=i) (b:=2)),both (i+1) 1]
      rw [show c (i+1) 1 = (↑(i+1:ℕ):ℚ) by simp [c]]; push_cast
      ring
    dsimp only [T,f]
    rw [Nat.add_sub_cancel,u,show 2*(m+3)-2*(m-k)-4=2*k+2 by omega,both (2*k+1) m,
      Nat.cast_sub (by omega)]
    push_cast
    rw [show (m:ℚ)+3-(m-k)-2=k+1 by ring]
    field_simp
    ring
  · apply sum_subset (range_mono h)
    intro k hk hn
    simp only [mem_range] at hk hn
    obtain rfl|rfl : k=m+1 ∨ k=m+2 := by omega
    all_goals simp [T]

private def P (m k : ℚ) :=
  -(k-m-3)*(k-m-2)*((6*m+20)*k^2-(21*m^2+145*m+246)*k+15*m^3+152*m^2+513*m+586)
private def G (m k : ℕ) := P m k * c (2*k+1) (m+2)

set_option maxHeartbeats 1000000 in
private lemma step (m k : ℕ) :
    let n : ℚ := m+5
    2*(3*n-5)*(n-2)*(n+1)*T (m+2) k
      - (n-3)*(21*n^2-35*n+10)*T (m+1) k
      - 2*(n-1)*(2*n-1)*(3*n-2)*T m k = G m (k+1)-G m k := by
  dsimp only [G,T]
  rw [show 2*(k+1)+1=2*k+3 by omega,both (2*k+2) (m+1),both (2*k+1) m,
    lower (2*k+1) (m+1),lower (2*k+1) m]
  push_cast
  field_simp
  unfold P
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a294527.main := by
  intro n hn
  by_cases h : n < 5
  · interval_cases n <;> decide +kernel
  obtain ⟨m,rfl⟩ : ∃ m,n=m+5 := ⟨n-5,by omega⟩
  have e := sum_congr (rfl : range (m+3) = range (m+3)) (fun k _ => step m k)
  rw [sum_range_sub,show G m 0=0 by simp [G,c,Nat.choose_eq_zero_of_lt (show 1 < m+2 by omega)],
    show G m (m+3)=0 by unfold G P; push_cast; ring] at e
  simp only [sum_sub_distrib,← mul_sum] at e
  simp only [Nat.reduceSubDiff]
  rw [row (m+2) (m+3) (by omega) (by omega),row (m+1) (m+3) (by omega) (by omega),
    row m (m+3) (by omega) (by omega)]
  push_cast
  linear_combination (3*((m:ℚ)+5)+11)*e
