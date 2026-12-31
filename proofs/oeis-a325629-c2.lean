import OMAStatements.S_oeis_a325629_c2

open Real OMA.S_oeis_a325629_c2

namespace SphereDegrees

noncomputable def r (x : ℝ) := Gamma (x + 1/2) ^ 2 / Gamma x ^ 2

lemma upper {x : ℝ} (hx : 0 < x) : r x ≤ x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx
    (show 0 < x + 1 by linarith) (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [show 1/2*x + 1/2*(x+1) = x+1/2 by ring,
      ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  have t := pow_le_pow_left₀ (Gamma_pos_of_pos (by linarith : 0 < x+1/2)).le h 2
  rw [mul_pow, sq_sqrt (Gamma_pos_of_pos hx).le,
    sq_sqrt (Gamma_pos_of_pos (by linarith : 0 < x+1)).le, Gamma_add_one hx.ne'] at t
  unfold r
  apply (div_le_iff₀ (pow_pos (Gamma_pos_of_pos hx) 2)).2
  convert t using 1; ring

lemma product {x : ℝ} (hx : 0 < x) : r x * r (x+1/2) = x^2 := by
  have g := Gamma_pos_of_pos hx
  have f := Gamma_pos_of_pos (show 0 < x+1/2 by linarith)
  unfold r
  rw [show x+1/2+1/2 = x+1 by ring, Gamma_add_one hx.ne']
  field_simp

lemma coarse {x : ℝ} (hx : 0 < x) : x - 1/2 ≤ r x := by
  have p : 0 ≤ r x := by unfold r; positivity
  have h := mul_le_mul_of_nonneg_left (upper (show 0 < x+1/2 by linarith)) p
  rw [product hx] at h
  apply le_of_mul_le_mul_right _ (show 0 < x+1/2 by linarith)
  nlinarith

lemma step {x : ℝ} (hx : 0 < x) : r (x+1) * x^2 = r x * (x+1/2)^2 := by
  have h := product (show 0 < x+1/2 by linarith)
  rw [show x+1/2+1/2 = x+1 by ring] at h
  rw [← h, ← product hx]
  ring

/-- Any proportional shortfall from x - 1/4 would persist under all
integer shifts, contradicting the uniform additive bound from convexity. -/
lemma lower {x : ℝ} (hx : 1/4 < x) : x - 1/4 ≤ r x := by
  by_contra! h
  let c := r x / (x-1/4)
  have hd : 0 < x-1/4 := by linarith
  have hc : c < 1 := (div_lt_one hd).2 h
  have cp : 0 ≤ c := by unfold c r; positivity
  have bound (n : ℕ) : r (x+n) ≤ c * (x+n-1/4) := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, show c * (x-1/4) = r x from div_mul_cancel₀ _ hd.ne']
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have hy : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      apply le_of_mul_le_mul_right _ (pow_pos hy 2)
      rw [step hy]
      refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
      rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ cp
      linarith only
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1-c))
  have hn' := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp hn
  have xp : 0 < x := by linarith
  have t := coarse (show 0 < x+n by positivity)
  nlinarith [bound n, mul_pos xp (show 0 < 1-c by linarith)]

lemma pos (n : ℕ) : 0 < degrees n := by
  have g := Gamma_pos_of_pos (show 0 < ((n:ℝ)+1)/2 by positivity)
  unfold degrees
  positivity

lemma ratio (n : ℕ) :
    degrees (n+1)^2 * r (((n:ℝ)+1)/2) = degrees n ^ 2 * (32400 / π) := by
  have g := Gamma_pos_of_pos (show 0 < ((n:ℝ)+1)/2 by positivity)
  have f := Gamma_pos_of_pos (show 0 < ((n:ℝ)+1)/2 + 1/2 by positivity)
  have p := pi_pos
  unfold degrees r
  rw [Nat.cast_succ, show ((n:ℝ)+1+1)/2 = ((n:ℝ)+1)/2 + 1/2 by ring,
    pow_succ (√π) (n+1), pow_succ (π / 180) n]
  simp only [div_pow, mul_pow, sq_sqrt pi_pos.le]
  field_simp
  ring

lemma rising (n : ℕ) (hn : n < 20626) : degrees n ≤ degrees (n+1) := by
  have hn' : (n:ℝ) ≤ 20625 := by exact_mod_cast (show n ≤ 20625 by omega)
  have h : r (((n:ℝ)+1)/2) ≤ 32400 / π := by
    refine (upper (by positivity)).trans ?_
    apply (le_div_iff₀ pi_pos).2
    nlinarith [pi_lt_d4, mul_le_mul_of_nonneg_right hn' pi_pos.le]
  apply le_of_sq_le_sq _ (pos _).le
  apply le_of_mul_le_mul_right _ (show 0 < (32400:ℝ)/π by positivity)
  rw [← ratio n]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma falling (n : ℕ) (hn : 20626 ≤ n) : degrees (n+1) ≤ degrees n := by
  have hn' : (20626:ℝ) ≤ n := by exact_mod_cast hn
  have h : 32400 / π ≤ r (((n:ℝ)+1)/2) := by
    refine le_trans ?_ (lower (by linarith))
    apply (div_le_iff₀ pi_pos).2
    nlinarith [pi_gt_d6, mul_le_mul_of_nonneg_right hn' pi_pos.le]
  apply le_of_sq_le_sq _ (pos _).le
  apply le_of_mul_le_mul_right _ (show 0 < (32400:ℝ)/π by positivity)
  rw [← ratio n]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma peak (n : ℕ) : degrees n ≤ degrees 20626 := by
  rcases le_total n 20626 with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ n hn ih => exact (rising n hn).trans ih
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (falling n hn).trans ih

end SphereDegrees

theorem OMA.solution : type_of% @OMA.S_oeis_a325629_c2.main := by
  intro n
  exact Nat.floor_mono (SphereDegrees.peak n)
