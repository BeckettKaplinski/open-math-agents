import OMAStatements.S_arxiv_2012_00610_c2
import Mathlib

/-!
Disproof of the conjecture of arXiv:2012.00610 on `π((x+1)²) - π(x²)`: the upper bound fails for
arbitrarily large `x`.

Suppose the upper bound holds for all `x ≥ x₀`. Every prime `p > x²` has `log p / p ≤ 2 log x / x²`,
so summing over `x` bounds `S(N²) = ∑_{p ≤ N²} log p / p` from above by
`2 log N - ½ log log N + O(1)`. The term `½ log log N` comes from the difference between
`½ x² / log x` and the logarithmic integral. But Legendre's formula for `N!` gives
`S(n) ≥ log n - O(1)` (the lower half of Mertens' first theorem), a contradiction. The lower bound of
the conjecture is not addressed.
-/

open Filter OMA.S_arxiv_2012_00610_c2

namespace SquareGaps

/-- `∑_{p ≤ n} log p / p`. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / p

/-- The convergent sum `∑ 1 / x^(3/2)`. -/
noncomputable def R : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)

theorem summ : Summable fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
  Real.summable_one_div_nat_rpow.2 (by norm_num)

theorem sum_le_R (s : Finset ℕ) : ∑ n ∈ s, 1 / (n : ℝ) ^ (3 / 2 : ℝ) ≤ R :=
  summ.sum_le_tsum s fun _ _ => by positivity

theorem half_div (x : ℝ) (hx : 0 < x) : x ^ (1 / 2 : ℝ) / x ^ 2 = 1 / x ^ (3 / 2 : ℝ) := by
  have h : x ^ 2 = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_natCast]
    norm_num
  have h1 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [h]
  field_simp

theorem log_le_half (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
  linarith

theorem log_pow_four (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 4 ≤ 4096 * x ^ (1 / 2 : ℝ) := by
  have h0 : 0 < x := by linarith
  have h := Real.log_le_rpow_div h0.le (by norm_num : (0 : ℝ) < 1 / 8)
  have h1 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have h2 : (x ^ (1 / 8 : ℝ)) ^ 4 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  calc Real.log x ^ 4 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg hx) h1 4
    _ = 4096 * x ^ (1 / 2 : ℝ) := by rw [mul_pow, h2]; norm_num

/-! ### The lower half of Mertens' first theorem -/

theorem log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hsub : n.factorial.factorization.support ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((hp.1.dvd_factorial).1 hp.2.1), hp.1⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  · refine Finset.sum_le_sum fun p hp => ?_
    have pp := (Finset.mem_filter.1 hp).2
    have : Fact p.Prime := ⟨pp⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
    have h := sub_one_mul_padicValNat_factorial (p := p) n
    have h1 : (p - 1) * padicValNat p n.factorial ≤ n := h ▸ Nat.sub_le _ _
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
    rw [Nat.factorization_def _ pp, le_div_iff₀ (by linarith)]
    have h3 : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub pp.one_le, Nat.cast_one] at h3
    linarith

theorem mertens_lower (n : ℕ) (hn : 1 ≤ n) : Real.log n - (1 + 4 * R) ≤ S n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (log_factorial_ge n).trans (log_factorial_le n)
  have h1 : Real.log n - 1 ≤
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) := by
    have e : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
        n * ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e, show (n : ℝ) * Real.log n - n = n * (Real.log n - 1) by ring] at h
    exact le_of_mul_le_mul_left h hn'
  have h2 : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        (Real.log p / p + 4 * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have pp := (Finset.mem_filter.1 hp).2
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
    have p0 : (0 : ℝ) < p := by linarith
    have p1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have l0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have e : Real.log p / ((p : ℝ) - 1) = Real.log p / p + Real.log p / (p * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [e]
    have b1 : Real.log p / (p * ((p : ℝ) - 1)) ≤ 2 * (Real.log p / (p : ℝ) ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (p : ℝ) ^ 2 ≤ 2 * (p * ((p : ℝ) - 1)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this l0]
    have b2 : Real.log p / (p : ℝ) ^ 2 ≤ 2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [← half_div p p0, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (log_le_half p p0) (by positivity)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 := sum_le_R ((Finset.range (n + 1)).filter Nat.Prime)
  unfold S
  linarith

/-! ### Blocks between consecutive squares -/

theorem S_succ (n : ℕ) :
    S (n + 1) = S n + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold S
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · rw [add_zero]

theorem pi_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

theorem S_block (n : ℕ) (hn : 3 ≤ n) (d : ℕ) : S (n + d) - S n ≤
    ((Nat.primeCounting (n + d) : ℝ) - Nat.primeCounting n) * (Real.log n / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, S_succ, pi_succ]
    split_ifs with h
    · have hm : Real.log ((n + d + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ) ≤ Real.log n / n := by
        have hle : (n : ℝ) ≤ ((n + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + d + 1)
        exact Real.log_div_self_antitoneOn (Set.mem_Ici.2 he) (Set.mem_Ici.2 (he.trans hle)) hle
      have hc : ((Nat.primeCounting (n + d) + 1 : ℕ) : ℝ) = Nat.primeCounting (n + d) + 1 := by
        push_cast
        rfl
      rw [hc]
      linarith
    · simpa using ih

/-- The comparison function. -/
noncomputable def phi (x : ℕ) : ℝ :=
  2 * Real.log ((x : ℝ) - 1) - 1 / 2 * Real.log (Real.log x)

theorem mainTerm_le (x : ℕ) (hx : 3 ≤ x) : mainTerm x * (2 * Real.log x / (x : ℝ) ^ 2) ≤
    (2 * x + 1) / (x : ℝ) ^ 2 - ((x : ℝ) - 1) / (Real.log x * (x : ℝ) ^ 2) := by
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have x0 : (0 : ℝ) < x := by linarith
  have a1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt x0]
    linarith [Real.exp_one_lt_d9]
  unfold mainTerm
  generalize (x : ℝ) = y at *
  set a := Real.log y with ha
  set b := Real.log (y + 1) with hb
  have a0 : 0 < a := by linarith
  have hd1 : 1 / (y + 1) ≤ b - a := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (y + 1) / y) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : 1 - ((y + 1) / y)⁻¹ = 1 / (y + 1) := by
      field_simp
      ring
    rw [e] at h
    exact h
  have hd2 : b - a ≤ 1 / y := by
    have h := Real.log_le_sub_one_of_pos (x := (y + 1) / y) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (y + 1) / y - 1 = 1 / y := by
      field_simp
      ring
    rw [e] at h
    exact h
  have b0 : 0 < b := by
    have : 0 < 1 / (y + 1) := by positivity
    linarith
  -- `(y+1)² a / b ≤ (y+1)² - (y-1)/a`
  have k1 : y + 1 ≤ (y + 1) ^ 2 * (b - a) := by
    have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ (y + 1) ^ 2)
    have e : (y + 1) ^ 2 * (1 / (y + 1)) = y + 1 := by
      field_simp
    linarith
  have k2 : (y - 1) * b ≤ (y + 1) * a := by
    have h1 : b ≤ a + 1 / y := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ y - 1)
    have e : (y - 1) * (a + 1 / y) = (y - 1) * a + 1 - 1 / y := by
      field_simp
      ring
    have h3 : 0 < 1 / y := by positivity
    nlinarith
  have key : (y + 1) ^ 2 * a / b ≤ (y + 1) ^ 2 - (y - 1) / a := by
    have e1 : (y + 1) ^ 2 * a / b = (y + 1) ^ 2 - (y + 1) ^ 2 * (b - a) / b := by
      field_simp
      ring
    have h1 : (y - 1) / a ≤ (y + 1) / b := by
      rw [div_le_div_iff₀ a0 b0]
      exact k2
    have h2 : (y + 1) / b ≤ (y + 1) ^ 2 * (b - a) / b := div_le_div_of_nonneg_right k1 b0.le
    linarith
  have e2 : 1 / 2 * ((y + 1) ^ 2 / b - y ^ 2 / a) * (2 * a / y ^ 2) =
      ((y + 1) ^ 2 * a / b - y ^ 2) / y ^ 2 := by
    field_simp
  have e3 : (2 * y + 1) / y ^ 2 - (y - 1) / (a * y ^ 2) =
      ((y + 1) ^ 2 - (y - 1) / a - y ^ 2) / y ^ 2 := by
    field_simp
    ring
  rw [e2, e3]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem error_le (x : ℕ) (hx : 3 ≤ x) :
    Real.log x ^ 2 * Real.log (Real.log x) * (2 * Real.log x / (x : ℝ) ^ 2) ≤
      8192 * (1 / (x : ℝ) ^ (3 / 2 : ℝ)) := by
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have x0 : (0 : ℝ) < x := by linarith
  have a1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt x0]
    linarith [Real.exp_one_lt_d9]
  have h1 : Real.log (Real.log x) ≤ Real.log x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)]
  have h2 := log_pow_four x (by linarith)
  rw [← half_div x x0]
  have e1 : Real.log x ^ 2 * Real.log (Real.log x) * (2 * Real.log x / (x : ℝ) ^ 2) =
      2 * Real.log x ^ 3 * Real.log (Real.log x) / (x : ℝ) ^ 2 := by ring
  rw [e1, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 2 * Real.log x ^ 3 * Real.log (Real.log x) ≤ 2 * Real.log x ^ 3 * Real.log x :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

theorem step_le (x : ℕ) (hx : 3 ≤ x) :
    (2 * x + 1) / (x : ℝ) ^ 2 - ((x : ℝ) - 1) / (Real.log x * (x : ℝ) ^ 2) ≤
      phi (x + 1) - phi x + 1 / (x : ℝ) ^ (3 / 2 : ℝ) := by
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have x0 : (0 : ℝ) < x := by linarith
  have a1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt x0]
    linarith [Real.exp_one_lt_d9]
  have a0 : 0 < Real.log x := by linarith
  have h1 : 1 / (x : ℝ) ≤ Real.log x - Real.log ((x : ℝ) - 1) := by
    have p1 : (0 : ℝ) < (x : ℝ) - 1 := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (x := (x : ℝ) / ((x : ℝ) - 1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : 1 - ((x : ℝ) / ((x : ℝ) - 1))⁻¹ = 1 / (x : ℝ) := by
      field_simp
      ring
    rw [e] at h
    exact h
  have h2 : Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log x) ≤ 1 / (x * Real.log x) := by
    have hb : Real.log x ≤ Real.log ((x : ℝ) + 1) := Real.log_le_log x0 (by linarith)
    have b0 : 0 < Real.log ((x : ℝ) + 1) := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos b0 a0)
    rw [Real.log_div b0.ne' a0.ne'] at h
    have hd : Real.log ((x : ℝ) + 1) - Real.log x ≤ 1 / x := by
      have h := Real.log_le_sub_one_of_pos (x := ((x : ℝ) + 1) / x) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have e : ((x : ℝ) + 1) / x - 1 = 1 / x := by
        field_simp
        ring
      rw [e] at h
      exact h
    have e : Real.log ((x : ℝ) + 1) / Real.log x - 1 =
        (Real.log ((x : ℝ) + 1) - Real.log x) / Real.log x := by
      field_simp
    have e2 : 1 / ((x : ℝ) * Real.log x) = 1 / x / Real.log x := by
      field_simp
    rw [e2]
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_right hd a0.le)
  have h3 : 1 / 2 * (1 / ((x : ℝ) * Real.log x)) ≤ ((x : ℝ) - 1) / (Real.log x * (x : ℝ) ^ 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (x : ℝ) * Real.log x := by positivity
    nlinarith
  have h4 : 1 / (x : ℝ) ^ 2 ≤ 1 / (x : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← half_div x x0]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow (by linarith) (by norm_num)) (by positivity)
  have e : (2 * (x : ℝ) + 1) / (x : ℝ) ^ 2 = 2 * (1 / (x : ℝ)) + 1 / (x : ℝ) ^ 2 := by
    field_simp
  unfold phi
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, e]
  linarith

theorem block_le (x : ℕ) (hx : 3 ≤ x)
    (h : (Nat.primeCounting ((x + 1) ^ 2) : ℤ) - (Nat.primeCounting (x ^ 2) : ℤ) ≤
      ⌊mainTerm x + Real.log x ^ 2 * Real.log (Real.log x)⌋) :
    S ((x + 1) ^ 2) - S (x ^ 2) ≤
      phi (x + 1) - phi x + 8193 * (1 / (x : ℝ) ^ (3 / 2 : ℝ)) := by
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (Nat.primeCounting ((x + 1) ^ 2) : ℝ) - Nat.primeCounting (x ^ 2) ≤
      mainTerm x + Real.log x ^ 2 * Real.log (Real.log x) := by
    have := Int.le_floor.1 h
    push_cast at this
    exact this
  have h2 := S_block (x ^ 2) (by nlinarith) (2 * x + 1)
  rw [show x ^ 2 + (2 * x + 1) = (x + 1) ^ 2 by ring] at h2
  have e : Real.log ((x ^ 2 : ℕ) : ℝ) / ((x ^ 2 : ℕ) : ℝ) = 2 * Real.log x / (x : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [e] at h2
  have l0 : 0 ≤ 2 * Real.log x / (x : ℝ) ^ 2 := by
    have := Real.log_natCast_nonneg x
    positivity
  have h3 := mul_le_mul_of_nonneg_right h1 l0
  rw [add_mul] at h3
  have h4 := mainTerm_le x hx
  have h5 := error_le x hx
  have h6 := step_le x hx
  linarith

theorem sum_blocks (x0 : ℕ) (h3 : 3 ≤ x0)
    (h : ∀ x, x0 ≤ x → (Nat.primeCounting ((x + 1) ^ 2) : ℤ) - (Nat.primeCounting (x ^ 2) : ℤ) ≤
      ⌊mainTerm x + Real.log x ^ 2 * Real.log (Real.log x)⌋) (N : ℕ) (hN : x0 ≤ N) :
    S (N ^ 2) - S (x0 ^ 2) ≤
      phi N - phi x0 + 8193 * ∑ x ∈ Finset.Ico x0 N, 1 / (x : ℝ) ^ (3 / 2 : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, mul_add]
    have := block_le N (h3.trans hN) (h N hN)
    linarith

end SquareGaps

open SquareGaps in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_00610_c2.main) := by
  intro hmain
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 hmain
  set x0 := max x1 3 with hx0
  have h3 : 3 ≤ x0 := le_max_right _ _
  have hub := sum_blocks x0 h3 fun x hx => (hx1 x ((le_max_left _ _).trans hx)).2
  -- `log log N` would be bounded
  have hbd : ∀ N : ℕ, x0 ≤ N →
      Real.log (Real.log N) ≤ 2 * (S (x0 ^ 2) - phi x0 + 8193 * R + (1 + 4 * R)) := by
    intro N hN
    have N3 : (3 : ℝ) ≤ N := by exact_mod_cast h3.trans hN
    have h1 := hub N hN
    have h2 := mertens_lower (N ^ 2) (Nat.one_le_pow _ _ (by omega))
    have h4 := sum_le_R (Finset.Ico x0 N)
    rw [Nat.cast_pow, Real.log_pow] at h2
    have h5 : Real.log ((N : ℝ) - 1) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
    have h6 : phi N = 2 * Real.log ((N : ℝ) - 1) - 1 / 2 * Real.log (Real.log N) := rfl
    push_cast at h2
    linarith
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN1, hN2⟩ := ((ht.eventually_gt_atTop
    (2 * (S (x0 ^ 2) - phi x0 + 8193 * R + (1 + 4 * R)))).and (eventually_ge_atTop x0)).exists
  exact absurd (hbd N hN2) (not_le.2 hN1)
