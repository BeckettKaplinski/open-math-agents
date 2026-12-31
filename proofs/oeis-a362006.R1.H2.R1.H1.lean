import OMAReductions.R_oeis_a362006_R1_H2_R1

/-!
# A two-sided separation estimate for powers of e

Source: https://oeis.org/A362006
Credit: @BAIPIAOKER. The factorial scaling of the partial sums follows
proofs/oeis-a362006.R1.H1.lean. The tail estimate is from the first reduction.

We check how far the numerator lies from *both* adjacent multiples of the
denominator. Thus we can keep a uniform margin after adding the entire tail.
-/

namespace ExpSeparation

private def numerator (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (j + 1) * numerator n j + n ^ (j + 1)

private theorem scaled (n m : ℕ) :
    (numerator n m : ℝ) / m.factorial =
      ∑ j ∈ Finset.range (m + 1), (n : ℝ)^j / j.factorial := by
  induction m with
  | zero => simp [numerator]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, numerator, Nat.factorial_succ]
    have hm : (0 : ℝ) < m.factorial := by positivity
    push_cast
    field_simp

private def check (n : ℕ) : Bool :=
  let d := (3*n).factorial
  let q := numerator n (3*n)
  let z := q / d
  decide (z*d*400 + d ≤ q*400 ∧ q*400 + d ≤ (z+1)*d*400)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem certified : ∀ n < 226, 100 < n → check n = true := by
  decide +kernel

private theorem small (n : ℕ) (hn : 100 < n) :
    (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3*n) ≤ 1 / 2000 := by
  have h : Real.exp 1 / 3 ≤ (19 / 20 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have h₁ := pow_le_pow_left₀ (by positivity) h (3*n)
  have h₂ : (19 / 20 : ℝ) ^ (3*n) ≤ (19 / 20 : ℝ) ^ 200 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₃ : (19 / 20 : ℝ) ^ 200 ≤ 1 / 1000 := by norm_num
  linarith only [h₁, h₂, h₃]

private theorem bridge (n : ℕ) (hn : 100 < n) (ok : check n = true) :
    1 / 500 ≤ Int.fract (Real.exp (n : ℝ)) ∧
    Int.fract (Real.exp (n : ℝ)) ≤ 499 / 500 := by
  let q := numerator n (3*n)
  let d := (3*n).factorial
  let z := q / d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.factorial_pos _
  have nat : z*d*400 + d ≤ q*400 ∧ q*400 + d ≤ (z+1)*d*400 :=
    of_decide_eq_true ok
  have lo : (z : ℝ)*d*400 + d ≤ (q : ℝ)*400 := by exact_mod_cast nat.1
  have hi : (q : ℝ)*400 + d ≤ ((z : ℝ)+1)*d*400 := by exact_mod_cast nat.2
  have low : (z : ℝ) + 1/400 ≤ (q : ℝ)/d := by
    rw [le_div_iff₀ hd]
    linarith only [lo]
  have high : (q : ℝ)/d ≤ (z : ℝ) + 1 - 1/400 := by
    rw [div_le_iff₀ hd]
    linarith only [hi]
  have below : (q : ℝ)/d ≤ Real.exp n := by
    rw [scaled]
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  have above : Real.exp n - (q : ℝ)/d ≤ 1/2000 := by
    rw [scaled]
    exact (OMA.R_oeis_a362006_R1.exp_sub_taylor_3n_le n (by omega)).trans (small n hn)
  have hz : ⌊Real.exp n⌋ = (z : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · linarith only [low, below]
    · linarith only [high, above]
  rw [Int.fract, hz, Int.cast_natCast]
  constructor
  · linarith only [low, below]
  · linarith only [high, above]

theorem separation (n : ℕ) (hn : 100 < n) (hn' : n ≤ 225) :
    1 / 500 ≤ Int.fract (Real.exp (n : ℝ)) ∧
    Int.fract (Real.exp (n : ℝ)) ≤ 499 / 500 :=
  bridge n hn (certified n (by omega) hn)

theorem interval (n : ℕ) (hn : 100 < n) (hn' : n ≤ 225) :
    (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3*n) ≤ Int.fract (Real.exp (n : ℝ)) :=
  (small n hn).trans ((by norm_num : (1 / 2000 : ℝ) ≤ 1 / 500).trans
    (separation n hn hn').1)

end ExpSeparation

theorem OMA.solution : OMA.R_oeis_a362006_R1_H2_R1.H1 := by
  intro n hn h
  exact ExpSeparation.interval n hn (by omega)
