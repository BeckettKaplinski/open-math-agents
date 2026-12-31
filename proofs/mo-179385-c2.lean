import OMAStatements.S_mo_179385_c2

open Polynomial
open scoped Nat

namespace OMA.P_mo_179385_c2

/-- Derivative identity for probabilists' Hermite polynomials: `H_n' = n * H_{n - 1}`. -/
lemma derivative_hermite : ∀ n : ℕ, derivative (hermite n) = C (n : ℤ) * hermite (n - 1)
  | 0 => by simp [hermite_zero]
  | 1 => by simp [hermite_zero]
  | n + 2 => by
    have ih := derivative_hermite (n + 1)
    simp only [Nat.add_sub_cancel] at ih
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih]
    have hstep : derivative (C ((n + 1 : ℕ) : ℤ) * hermite n) =
        C ((n + 1 : ℕ) : ℤ) * derivative (hermite n) := derivative_C_mul _ _
    rw [hstep, show hermite (n + 1) + X * (C ((n + 1 : ℕ) : ℤ) * hermite n) -
        C ((n + 1 : ℕ) : ℤ) * derivative (hermite n) =
        hermite (n + 1) + C ((n + 1 : ℕ) : ℤ) * (X * hermite n - derivative (hermite n)) by ring,
      ← hermite_succ n]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    have h2 : (C ((2 : ℕ) : ℤ) : ℤ[X]) = 2 := by norm_num
    rw [show n + 2 - 1 = n + 1 by omega, h2]
    ring

/-- Three-term recurrence for probabilists' Hermite polynomials:
`X * H_n = H_{n + 1} + n * H_{n - 1}`. -/
lemma X_mul_hermite (n : ℕ) :
    X * hermite n = hermite (n + 1) + C (n : ℤ) * hermite (n - 1) := by
  have h := hermite_succ n
  rw [derivative_hermite n] at h
  linear_combination -h

/-- Ornstein–Uhlenbeck eigenfunction identity: `H_n'' - X * H_n' = -n * H_n`. -/
lemma ou_hermite (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) =
      -C (n : ℤ) * hermite n := by
  cases n with
  | zero => simp [hermite_zero]
  | succ k =>
    have h1 := derivative_hermite (k + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, derivative_C_mul]
    have h2 : X * (C ((k + 1 : ℕ) : ℤ) * hermite k) =
        C ((k + 1 : ℕ) : ℤ) * (X * hermite k) := by ring
    rw [h2, ← mul_sub, show derivative (hermite k) - X * hermite k = -hermite (k + 1) by
      linear_combination hermite_succ k]
    ring

/-- Odd Hermite polynomials vanish at `0`. -/
lemma hermite_eval_zero_odd (k : ℕ) : (hermite (2 * k + 1)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact coeff_hermite_of_odd_add (n := 2 * k + 1) (k := 0) ⟨k, by omega⟩

/-- Linearization coefficient `c(m, n, r) = r! * C(m, r) * C(n, r)`. -/
def hcoeff (m n r : ℕ) : ℕ :=
  r ! * m.choose r * n.choose r

lemma hcoeff_eq_zero_of_lt {m n r : ℕ} (h : min m n < r) : hcoeff m n r = 0 := by
  unfold hcoeff
  rcases min_lt_iff.mp h with hm | hn
  · rw [Nat.choose_eq_zero_of_lt hm]; simp
  · rw [Nat.choose_eq_zero_of_lt hn]; simp

lemma hcoeff_succ_succ_step (m n r : ℕ) :
    hcoeff (m + 2) n (r + 1) + (m + 1) * hcoeff m n r =
    hcoeff (m + 1) n (r + 1) + (m + n + 1 - 2 * r) * hcoeff (m + 1) n r := by
  unfold hcoeff
  by_cases hrm : m + 1 < r
  · rw [Nat.choose_eq_zero_of_lt (show m + 2 < r + 1 by omega),
      Nat.choose_eq_zero_of_lt (show m < r by omega),
      Nat.choose_eq_zero_of_lt (show m + 1 < r + 1 by omega),
      Nat.choose_eq_zero_of_lt hrm]
    simp
  · by_cases hrn : n < r
    · rw [Nat.choose_eq_zero_of_lt (show n < r + 1 by omega),
        Nat.choose_eq_zero_of_lt hrn]
      simp
    · -- All factors well-defined with `r ≤ m + 1` and `r ≤ n`
      have hch1 : (m + 2).choose (r + 1) = (m + 1).choose r + (m + 1).choose (r + 1) :=
        Nat.choose_succ_succ (m + 1) r
      have hch2 : (m + 1).choose r * (m + 1 - r) = (m + 1) * m.choose r := by
        cases r with
        | zero => simp
        | succ r' =>
          by_cases hm' : r'.succ ≤ m
          · have hfac : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
            have hpos : 0 < r'.succ ! * (m - r'.succ)! :=
              Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            apply Nat.eq_of_mul_eq_mul_right hpos
            have hs1 : (m + 1).choose r'.succ * (r'.succ ! * (m + 1 - r'.succ)!) = (m + 1)! := by
              rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (show r'.succ ≤ m + 1 by omega)
            have hs2 : m.choose r'.succ * (r'.succ ! * (m - r'.succ)!) = m ! := by
              rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hm'
            have hsub : m + 1 - r'.succ = (m - r'.succ) + 1 := by omega
            have hfac2 : (m + 1 - r'.succ)! = (m + 1 - r'.succ) * (m - r'.succ)! := by
              rw [hsub, Nat.factorial_succ]
            calc (m + 1).choose r'.succ * (m + 1 - r'.succ) * (r'.succ ! * (m - r'.succ)!)
                = (m + 1).choose r'.succ * (r'.succ ! * ((m + 1 - r'.succ) * (m - r'.succ)!)) := by ring
              _ = (m + 1).choose r'.succ * (r'.succ ! * (m + 1 - r'.succ)!) := by rw [← hfac2]
              _ = (m + 1)! := hs1
              _ = (m + 1) * m ! := hfac
              _ = (m + 1) * (m.choose r'.succ * (r'.succ ! * (m - r'.succ)!)) := by rw [← hs2]
              _ = (m + 1) * m.choose r'.succ * (r'.succ ! * (m - r'.succ)!) := by ring
          · have h1 : r' + 1 = m + 1 := by omega
            rw [h1, Nat.sub_self, mul_zero, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      have hch3 : (r + 1) * n.choose (r + 1) = n.choose r * (n - r) := by
        rw [mul_comm (r + 1), Nat.choose_succ_right_eq n r, mul_comm]
      have hfac_r : (r + 1)! = (r + 1) * r ! := Nat.factorial_succ r
      -- Cancel `hch1` and compare the remaining terms
      rw [hch1, hfac_r]
      have h1 : (r + 1) * r ! * ((m + 1).choose r + (m + 1).choose (r + 1)) * n.choose (r + 1) =
          r ! * (m + 1).choose r * ((r + 1) * n.choose (r + 1)) +
          (r + 1) * r ! * (m + 1).choose (r + 1) * n.choose (r + 1) := by ring
      rw [h1, hch3]
      have h2 : (m + 1) * (r ! * m.choose r * n.choose r) =
          r ! * ((m + 1) * m.choose r) * n.choose r := by ring
      rw [h2, ← hch2]
      have hsum_coeff : (n - r) + (m + 1 - r) = m + n + 1 - 2 * r := by omega
      calc r ! * (m + 1).choose r * (n.choose r * (n - r)) +
            (r + 1) * r ! * (m + 1).choose (r + 1) * n.choose (r + 1) +
            r ! * ((m + 1).choose r * (m + 1 - r)) * n.choose r
          = (r + 1) * r ! * (m + 1).choose (r + 1) * n.choose (r + 1) +
            ((n - r) + (m + 1 - r)) * (r ! * (m + 1).choose r * n.choose r) := by ring
        _ = (r + 1) * r ! * (m + 1).choose (r + 1) * n.choose (r + 1) +
            (m + n + 1 - 2 * r) * (r ! * (m + 1).choose r * n.choose r) := by rw [hsum_coeff]

/-- Feldheim's general Hermite linearization (product) formula in `ℤ[X]`. -/
lemma hermite_mul_feldheim (m n : ℕ) :
    hermite m * hermite n =
      ∑ r ∈ Finset.range (min m n + 1),
        C ((r ! * m.choose r * n.choose r : ℕ) : ℤ) * hermite (m + n - 2 * r) := by
  change hermite m * hermite n =
    ∑ r ∈ Finset.range (min m n + 1), C (hcoeff m n r : ℤ) * hermite (m + n - 2 * r)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp [hermite_zero, hcoeff]
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [hermite_one, X_mul_hermite n]
        cases n with
        | zero => simp [hermite_zero, hcoeff]
        | succ n' =>
          rw [show min 1 (n' + 1) = 1 by omega, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [hcoeff, Nat.factorial_zero, Nat.factorial_one, Nat.choose_zero_right,
            Nat.choose_one_right, mul_one, one_mul, Nat.mul_zero, Nat.sub_zero,
            Nat.cast_one, map_one, Nat.add_sub_cancel]
          rw [show 1 + (n' + 1) - 2 = n' by omega, show 1 + (n' + 1) = n' + 1 + 1 by omega]
          ring
      | succ m0 =>
        have ih1 := ih (m0 + 1) (by omega)
        have ih0 := ih m0 (by omega)
        have hrec : hermite (m0 + 2) * hermite n =
            X * (hermite (m0 + 1) * hermite n) - C ((m0 + 1 : ℕ) : ℤ) * (hermite m0 * hermite n) := by
          rw [hermite_succ (m0 + 1), derivative_hermite (m0 + 1)]
          simp only [Nat.add_sub_cancel]
          ring
        rw [hrec, ih1, ih0, Finset.mul_sum, Finset.mul_sum]
        have hXstep : ∀ r ∈ Finset.range (min (m0 + 1) n + 1),
            X * (C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 1 + n - 2 * r)) =
            C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 2 + n - 2 * r) +
            C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
              hermite (m0 + n - 2 * r) := by
          intro r hr
          have hr_le : r ≤ min (m0 + 1) n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h2r : 2 * r ≤ m0 + 1 + n := by omega
          rw [show X * (C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 1 + n - 2 * r)) =
              C (hcoeff (m0 + 1) n r : ℤ) * (X * hermite (m0 + 1 + n - 2 * r)) by ring,
            X_mul_hermite]
          have h1 : m0 + 1 + n - 2 * r + 1 = m0 + 2 + n - 2 * r := by omega
          have h2 : m0 + 1 + n - 2 * r - 1 = m0 + n - 2 * r := by omega
          rw [h1, h2]
          simp only [Nat.cast_mul, map_mul]
          ring
        rw [Finset.sum_congr rfl hXstep, Finset.sum_add_distrib]
        -- Pad all three sums to `Finset.range (min (m0 + 2) n + 2)`
        set R := min (m0 + 2) n + 1
        have hpad : ∀ (f : ℕ → ℤ[X]) (a b : ℕ), a ≤ b →
            (∀ r, a ≤ r → r < b → f r = 0) →
            ∑ r ∈ Finset.range a, f r = ∑ r ∈ Finset.range b, f r := by
          intro f a b hab hz
          exact Finset.sum_subset (Finset.range_mono hab) fun r hr1 hr2 =>
            hz r (by simpa [Finset.mem_range] using hr2) (Finset.mem_range.mp hr1)
        have hS1 : ∑ r ∈ Finset.range (min (m0 + 1) n + 1),
            C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 2 + n - 2 * r) =
            ∑ r ∈ Finset.range R,
              C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 2 + n - 2 * r) := by
          apply hpad _ _ _ (by omega)
          intro r hr _
          rw [hcoeff_eq_zero_of_lt (by omega)]; simp
        have hS2 : ∑ r ∈ Finset.range (min (m0 + 1) n + 1),
            C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
              hermite (m0 + n - 2 * r) =
            ∑ r ∈ Finset.range R,
              C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
                hermite (m0 + n - 2 * r) := by
          apply hpad _ _ _ (by omega)
          intro r hr _
          rw [hcoeff_eq_zero_of_lt (by omega)]; simp
        have hS3 : ∑ r ∈ Finset.range (min m0 n + 1),
            C ((m0 + 1 : ℕ) : ℤ) * (C (hcoeff m0 n r : ℤ) * hermite (m0 + n - 2 * r)) =
            ∑ r ∈ Finset.range R,
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r) := by
          have hc : ∀ r, C ((m0 + 1 : ℕ) : ℤ) * (C (hcoeff m0 n r : ℤ) * hermite (m0 + n - 2 * r)) =
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r) := by
            intro r; simp only [Nat.cast_mul, map_mul]; ring
          simp_rw [hc]
          apply hpad _ _ _ (by omega)
          intro r hr _
          rw [hcoeff_eq_zero_of_lt (by omega)]; simp
        rw [hS1, hS2, hS3]
        -- Shift `hS1` and RHS by `r = 0` + `r + 1`
        have hRpos : R = min (m0 + 2) n + 1 := rfl
        rw [show ∑ r ∈ Finset.range R, C (hcoeff (m0 + 2) n r : ℤ) * hermite (m0 + 2 + n - 2 * r) =
            hermite (m0 + 2 + n) +
            ∑ r ∈ Finset.range (min (m0 + 2) n),
              C (hcoeff (m0 + 2) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r) by
          rw [hRpos, Finset.sum_range_succ']
          simp only [hcoeff, Nat.factorial_zero, Nat.choose_zero_right, mul_one, Nat.cast_one,
            map_one, one_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsub : n + (m0 + 2) - 2 * (r + 1) = n + m0 - 2 * r := by omega
          rw [hsub]]
        rw [show ∑ r ∈ Finset.range R, C (hcoeff (m0 + 1) n r : ℤ) * hermite (m0 + 2 + n - 2 * r) =
            hermite (m0 + 2 + n) +
            ∑ r ∈ Finset.range (min (m0 + 2) n),
              C (hcoeff (m0 + 1) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r) by
          rw [hRpos, Finset.sum_range_succ']
          simp only [hcoeff, Nat.factorial_zero, Nat.choose_zero_right, mul_one, Nat.cast_one,
            map_one, one_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsub : n + (m0 + 2) - 2 * (r + 1) = n + m0 - 2 * r := by omega
          rw [hsub]]
        -- Trim the top term `r = min (m0 + 2) n` from `hS2` and `hS3` (wait: it can be nonzero!)
        have hS2_split :
            ∑ r ∈ Finset.range R,
              C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
                hermite (m0 + n - 2 * r) =
            (∑ r ∈ Finset.range (min (m0 + 2) n),
              C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
                hermite (m0 + n - 2 * r)) +
            C (((m0 + n + 1 - 2 * min (m0 + 2) n) * hcoeff (m0 + 1) n (min (m0 + 2) n) : ℕ) : ℤ) *
              hermite (m0 + n - 2 * min (m0 + 2) n) := by
          rw [hRpos, Finset.sum_range_succ]
        have hS3_split :
            ∑ r ∈ Finset.range R,
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r) =
            (∑ r ∈ Finset.range (min (m0 + 2) n),
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r)) +
            C (((m0 + 1) * hcoeff m0 n (min (m0 + 2) n) : ℕ) : ℤ) *
              hermite (m0 + n - 2 * min (m0 + 2) n) := by
          rw [hRpos, Finset.sum_range_succ]
        rw [hS2_split, hS3_split]
        have htop_zero :
            ((m0 + n + 1 - 2 * min (m0 + 2) n) * hcoeff (m0 + 1) n (min (m0 + 2) n) : ℕ) =
            ((m0 + 1) * hcoeff m0 n (min (m0 + 2) n) : ℕ) := by
          have h := hcoeff_succ_succ_step m0 n (min (m0 + 2) n)
          rw [hcoeff_eq_zero_of_lt (show min (m0 + 2) n < min (m0 + 2) n + 1 by omega),
            hcoeff_eq_zero_of_lt (show min (m0 + 1) n < min (m0 + 2) n + 1 by omega)] at h
          omega
        rw [htop_zero]
        have hcomb :
            (∑ r ∈ Finset.range (min (m0 + 2) n),
              C (hcoeff (m0 + 1) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r)) +
            (∑ r ∈ Finset.range (min (m0 + 2) n),
              C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
                hermite (m0 + n - 2 * r)) -
            (∑ r ∈ Finset.range (min (m0 + 2) n),
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r)) =
            ∑ r ∈ Finset.range (min (m0 + 2) n),
              C (hcoeff (m0 + 2) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hs := hcoeff_succ_succ_step m0 n r
          have hsZ : (hcoeff (m0 + 2) n (r + 1) : ℤ) + ((m0 + 1) * hcoeff m0 n r : ℕ) =
              (hcoeff (m0 + 1) n (r + 1) : ℤ) +
                ((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) := by exact_mod_cast hs
          have hC : C (hcoeff (m0 + 1) n (r + 1) : ℤ) +
              C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) -
              C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) =
              C (hcoeff (m0 + 2) n (r + 1) : ℤ) := by
            rw [← map_add, ← map_sub]
            congr 1; linarith
          calc C (hcoeff (m0 + 1) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r) +
                C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) *
                  hermite (m0 + n - 2 * r) -
                C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ) * hermite (m0 + n - 2 * r)
              = (C (hcoeff (m0 + 1) n (r + 1) : ℤ) +
                  C (((m0 + n + 1 - 2 * r) * hcoeff (m0 + 1) n r : ℕ) : ℤ) -
                  C (((m0 + 1) * hcoeff m0 n r : ℕ) : ℤ)) * hermite (m0 + n - 2 * r) := by ring
            _ = C (hcoeff (m0 + 2) n (r + 1) : ℤ) * hermite (m0 + n - 2 * r) := by rw [hC]
        linear_combination hcomb

/-- Square specialization of Feldheim's formula indexed by `k = 0, ..., n`. -/
lemma hermite_sq (n : ℕ) :
    hermite n ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        C (((n - k)! * n.choose k ^ 2 : ℕ) : ℤ) * hermite (2 * k) := by
  have h := hermite_mul_feldheim n n
  rw [← pow_two, min_self] at h
  rw [h]
  refine Finset.sum_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
  · intro r₁ h1 r₂ h2 heq; simp only [Finset.mem_range] at h1 h2; omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : n - (n - r) = r := by omega
    have h2 : n + n - 2 * r = 2 * (n - r) := by omega
    have h3 : n.choose r = n.choose (n - r) := (Nat.choose_symm hrle).symm
    rw [h1, h2, h3, pow_two, mul_assoc]

/-- The explicit antiderivative `J` of `(H_n')^2` in `ℚ[X]` with `J(0) = 0`. -/
noncomputable def hermiteAntideriv (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range n,
    C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1)) *
      (hermite (2 * j + 1)).map (Int.castRingHom ℚ)

lemma hermiteAntideriv_eval_zero (n : ℕ) : (hermiteAntideriv n).eval 0 = 0 := by
  unfold hermiteAntideriv
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [eval_mul, eval_C]
  have hodd : ((hermite (2 * j + 1)).map (Int.castRingHom ℚ)).eval 0 = 0 := by
    rw [eval_map, show (0 : ℚ) = Int.castRingHom ℚ 0 by simp, eval₂_hom, hermite_eval_zero_odd,
      map_zero]
  rw [hodd, mul_zero]

lemma derivative_hermite_map (n : ℕ) :
    derivative ((hermite n).map (Int.castRingHom ℚ)) =
      C (n : ℚ) * (hermite (n - 1)).map (Int.castRingHom ℚ) := by
  rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_C]
  simp

lemma X_mul_hermite_map (n : ℕ) :
    X * (hermite n).map (Int.castRingHom ℚ) =
      (hermite (n + 1)).map (Int.castRingHom ℚ) +
      C (n : ℚ) * (hermite (n - 1)).map (Int.castRingHom ℚ) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (X_mul_hermite n)
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, eq_intCast] at h
  exact h

lemma hermiteAntideriv_deriv (n : ℕ) :
    derivative (hermiteAntideriv n) =
      (derivative ((hermite n).map (Int.castRingHom ℚ))) ^ 2 := by
  cases n with
  | zero => simp [hermiteAntideriv, hermite_zero]
  | succ m =>
    rw [derivative_hermite_map (m + 1)]
    simp only [Nat.add_sub_cancel]
    have hsq : (C ((m + 1 : ℕ) : ℚ) * (hermite m).map (Int.castRingHom ℚ)) ^ 2 =
        C (((m + 1 : ℕ) : ℚ) ^ 2) *
          ∑ j ∈ Finset.range (m + 1),
            C ((((m - j)! * m.choose j ^ 2 : ℕ) : ℚ)) *
              (hermite (2 * j)).map (Int.castRingHom ℚ) := by
      rw [mul_pow, ← map_pow, ← Polynomial.map_pow, hermite_sq m, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C]
      simp
    rw [hsq, Finset.mul_sum]
    unfold hermiteAntideriv
    rw [derivative_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, derivative_hermite_map (2 * j + 1)]
    simp only [Nat.add_sub_cancel]
    have hne : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
    rw [show C (((m + 1 : ℕ) : ℚ) ^ 2 * ((m - j)! : ℚ) * (m.choose j : ℚ) ^ 2 / (2 * j + 1)) *
          (C ((2 * j + 1 : ℕ) : ℚ) * (hermite (2 * j)).map (Int.castRingHom ℚ)) =
        C ((((m + 1 : ℕ) : ℚ) ^ 2 * ((m - j)! : ℚ) * (m.choose j : ℚ) ^ 2 / (2 * j + 1)) *
          ((2 * j + 1 : ℕ) : ℚ)) * (hermite (2 * j)).map (Int.castRingHom ℚ) by
      rw [← mul_assoc, ← map_mul]]
    rw [show (((m + 1 : ℕ) : ℚ) ^ 2 * ((m - j)! : ℚ) * (m.choose j : ℚ) ^ 2 / (2 * j + 1)) *
          ((2 * j + 1 : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) ^ 2 * (((m - j)! * m.choose j ^ 2 : ℕ) : ℚ) by
      push_cast; field_simp [hne]]
    rw [map_mul, mul_assoc]

/-- Uniqueness of polynomial antiderivatives in `ℚ[X]` vanishing at `0`. -/
lemma antideriv_unique {J₁ J₂ : ℚ[X]} (hd : derivative J₁ = derivative J₂)
    (h0 : J₁.eval 0 = J₂.eval 0) : J₁ = J₂ := by
  have hd0 : derivative (J₁ - J₂) = 0 := by rw [derivative_sub, hd, sub_self]
  have hc : J₁ - J₂ = C ((J₁ - J₂).coeff 0) := eq_C_of_derivative_eq_zero hd0
  have hev : (J₁ - J₂).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self]
  rw [hev, map_zero] at hc
  exact sub_eq_zero.mp hc

/-- Binomial identity `(k + 1) * C(n, k + 1) = n * C(n - 1, k)` for `n ≥ 1`. -/
lemma succ_mul_choose_eq_nat (n k : ℕ) (hn : 1 ≤ n) :
    (k + 1) * n.choose (k + 1) = n * (n - 1).choose k := by
  cases n with
  | zero => omega
  | succ m =>
    have h := Nat.add_one_mul_choose_eq m k
    simpa [mul_comm] using h.symm

/-- Binomial identity `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`. -/
lemma succ_mul_choose_eq_sub (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  rw [mul_comm (k + 1), Nat.choose_succ_right_eq n k, mul_comm]

/-- Main general-`n` identity over `ℚ[X]`. -/
lemma main_rat (n : ℕ) (hn : 1 ≤ n) :
    C (n : ℚ) * ((hermite n).map (Int.castRingHom ℚ)) ^ 2 - X * hermiteAntideriv n =
      ∑ k ∈ Finset.Icc 1 n,
        C (((n - k)! : ℚ) * ((n.choose k : ℚ)) ^ 2 *
          ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) *
          (hermite (2 * k)).map (Int.castRingHom ℚ) := by
  let H : ℕ → ℚ[X] := fun k => (hermite k).map (Int.castRingHom ℚ)
  let w : ℕ → ℚ := fun k => ((n - k)! : ℚ) * (n.choose k : ℚ) ^ 2
  have hHsq : H n ^ 2 = ∑ k ∈ Finset.range (n + 1), C (w k) * H (2 * k) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (hermite_sq n)
    simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C] at h
    rw [show H n = (hermite n).map (Int.castRingHom ℚ) from rfl, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [w, H]
  have hXJ : X * hermiteAntideriv n =
      (∑ k ∈ Finset.Icc 1 n, C (w k * ((k : ℚ) ^ 2 / (2 * k - 1))) * H (2 * k)) +
      (∑ j ∈ Finset.range n, C (w j * ((n - j : ℕ) : ℚ)) * H (2 * j)) := by
    unfold hermiteAntideriv
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range n,
        X * (C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1)) *
          H (2 * j + 1)) =
        C (w (j + 1) * (((j + 1 : ℕ) : ℚ) ^ 2 / (2 * ((j + 1 : ℕ) : ℚ) - 1))) * H (2 * (j + 1)) +
        C (w j * ((n - j : ℕ) : ℚ)) * H (2 * j) := by
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hne : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      have hX := X_mul_hermite_map (2 * j + 1)
      simp only [Nat.add_sub_cancel] at hX
      rw [show X * (C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) /
              (2 * j + 1)) * H (2 * j + 1)) =
            C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1)) *
              (X * H (2 * j + 1)) by ring, hX, mul_add]
      have hcoef1 :
          ((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1) =
          w (j + 1) * (((j + 1 : ℕ) : ℚ) ^ 2 / (2 * ((j + 1 : ℕ) : ℚ) - 1)) := by
        have hch : (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) =
            (n : ℚ) * ((n - 1).choose j : ℚ) := by exact_mod_cast succ_mul_choose_eq_nat n j hn
        have hsub : n - 1 - j = n - (j + 1) := by omega
        have hd : 2 * ((j + 1 : ℕ) : ℚ) - 1 = 2 * (j : ℚ) + 1 := by push_cast; ring
        rw [hsub, hd]
        simp only [w]
        have hsq : ((n : ℚ) * ((n - 1).choose j : ℚ)) ^ 2 =
            (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) ^ 2 := by rw [hch]
        calc (n : ℚ) ^ 2 * ((n - (j + 1))! : ℚ) * ((n - 1).choose j : ℚ) ^ 2 / (2 * j + 1)
            = ((n - (j + 1))! : ℚ) * ((n : ℚ) * ((n - 1).choose j : ℚ)) ^ 2 / (2 * j + 1) := by ring
          _ = ((n - (j + 1))! : ℚ) * (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) ^ 2 / (2 * j + 1) := by
                rw [hsq]
          _ = ((n - (j + 1))! : ℚ) * (n.choose (j + 1) : ℚ) ^ 2 *
                (((j + 1 : ℕ) : ℚ) ^ 2 / (2 * j + 1)) := by ring
      have hcoef2 :
          ((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1) *
            ((2 * j + 1 : ℕ) : ℚ) =
          w j * ((n - j : ℕ) : ℚ) := by
        rw [hcoef1]
        have hd : 2 * ((j + 1 : ℕ) : ℚ) - 1 = ((2 * j + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hd]
        have hne' : ((2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [mul_assoc, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hne']
        have hch2 : (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) =
            ((n - j : ℕ) : ℚ) * (n.choose j : ℚ) := by exact_mod_cast succ_mul_choose_eq_sub n j
        have hfac : ((n - j)! : ℚ) = ((n - j : ℕ) : ℚ) * ((n - (j + 1))! : ℚ) := by
          have hs : n - j = (n - (j + 1)) + 1 := by omega
          rw [hs, Nat.factorial_succ]; push_cast; ring
        simp only [w]
        calc ((n - (j + 1))! : ℚ) * (n.choose (j + 1) : ℚ) ^ 2 * ((j + 1 : ℕ) : ℚ) ^ 2
            = ((n - (j + 1))! : ℚ) * (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) ^ 2 := by ring
          _ = ((n - (j + 1))! : ℚ) * (((n - j : ℕ) : ℚ) * (n.choose j : ℚ)) ^ 2 := by rw [hch2]
          _ = (((n - j : ℕ) : ℚ) * ((n - (j + 1))! : ℚ)) * (n.choose j : ℚ) ^ 2 *
                ((n - j : ℕ) : ℚ) := by ring
          _ = ((n - j)! : ℚ) * (n.choose j : ℚ) ^ 2 * ((n - j : ℕ) : ℚ) := by rw [← hfac]
      have h2eq : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [h2eq]
      congr 1
      · rw [hcoef1]
      · rw [show C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1)) *
              (C ((2 * j + 1 : ℕ) : ℚ) * H (2 * j)) =
            C (((n : ℚ) ^ 2 * ((n - 1 - j)! : ℚ) * ((n - 1).choose j : ℚ) ^ 2) / (2 * j + 1) *
              ((2 * j + 1 : ℕ) : ℚ)) * H (2 * j) by rw [← mul_assoc, ← map_mul], hcoef2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hIcc_eq : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  rw [hHsq, Finset.mul_sum, hXJ]
  have hS1 : ∑ k ∈ Finset.range (n + 1), C (n : ℚ) * (C (w k) * H (2 * k)) =
      C ((n : ℚ) * w 0) * H 0 +
      ∑ k ∈ Finset.Icc 1 n, C (w k * (n : ℚ)) * H (2 * k) := by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, map_mul, add_comm]
    congr 1
    · ring
    · rw [show Finset.Icc 1 n = (Finset.range n).image (· + 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega]
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hS2 : ∑ j ∈ Finset.range n, C (w j * ((n - j : ℕ) : ℚ)) * H (2 * j) =
      C ((n : ℚ) * w 0) * H 0 +
      ∑ k ∈ Finset.Icc 1 n, C (w k * ((n - k : ℕ) : ℚ)) * H (2 * k) := by
    have hadd_top : ∑ j ∈ Finset.range n, C (w j * ((n - j : ℕ) : ℚ)) * H (2 * j) =
        ∑ j ∈ Finset.range (n + 1), C (w j * ((n - j : ℕ) : ℚ)) * H (2 * j) := by
      rw [Finset.sum_range_succ]; simp
    rw [hadd_top, Finset.sum_range_succ']
    simp only [Nat.sub_zero, mul_zero, add_comm]
    congr 1
    · rw [mul_comm (w 0) (n : ℚ)]
    · rw [show Finset.Icc 1 n = (Finset.range n).image (· + 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega]
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
  rw [hS1, hS2]
  have hcomb :
      (∑ k ∈ Finset.Icc 1 n, C (w k * (n : ℚ)) * H (2 * k)) -
      (∑ k ∈ Finset.Icc 1 n, C (w k * ((k : ℚ) ^ 2 / (2 * k - 1))) * H (2 * k)) -
      (∑ k ∈ Finset.Icc 1 n, C (w k * ((n - k : ℕ) : ℚ)) * H (2 * k)) =
      ∑ k ∈ Finset.Icc 1 n,
        C (w k * ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) * H (2 * k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hne : (2 * (k : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
      linarith
    have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hkn
    have hinner : (k : ℚ) - (k : ℚ) ^ 2 / (2 * (k : ℚ) - 1) =
        (k : ℚ) * ((k : ℚ) - 1) / (2 * (k : ℚ) - 1) := by
      apply mul_left_cancel₀ hne
      rw [mul_sub, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
      ring
    have hcoef : w k * (n : ℚ) - w k * ((k : ℚ) ^ 2 / (2 * k - 1)) -
        w k * ((n - k : ℕ) : ℚ) = w k * ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1)) := by
      rw [hsub]
      calc w k * (n : ℚ) - w k * ((k : ℚ) ^ 2 / (2 * k - 1)) - w k * ((n : ℚ) - (k : ℚ))
          = w k * ((k : ℚ) - (k : ℚ) ^ 2 / (2 * k - 1)) := by ring
        _ = w k * ((k : ℚ) * ((k : ℚ) - 1) / (2 * (k : ℚ) - 1)) := by rw [hinner]
    rw [show C (w k * (n : ℚ)) * H (2 * k) -
          C (w k * ((k : ℚ) ^ 2 / (2 * k - 1))) * H (2 * k) -
          C (w k * ((n - k : ℕ) : ℚ)) * H (2 * k) =
        C (w k * (n : ℚ) - w k * ((k : ℚ) ^ 2 / (2 * k - 1)) - w k * ((n - k : ℕ) : ℚ)) *
          H (2 * k) by simp only [map_sub]; ring, hcoef]
  linear_combination hcomb

/-- Real Lebesgue interval-integral version of the general-`n` identity. -/
lemma main_real (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * (aeval x (hermite n)) ^ 2 -
      x * (∫ t in (0 : ℝ)..x, (aeval t (derivative (hermite n))) ^ 2) =
      ∑ k ∈ Finset.Icc 1 n,
        (((n - k)! : ℝ) * ((n.choose k : ℝ)) ^ 2 *
          ((k : ℝ) * ((k : ℝ) - 1) / (2 * k - 1))) * aeval x (hermite (2 * k)) := by
  let JR : ℝ[X] := (hermiteAntideriv n).map (Rat.castHom ℝ)
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext; simp
  have hJR_deriv : derivative JR = ((derivative (hermite n)).map (Int.castRingHom ℝ)) ^ 2 := by
    rw [show derivative JR = (derivative (hermiteAntideriv n)).map (Rat.castHom ℝ) from
      Polynomial.derivative_map _ _]
    rw [hermiteAntideriv_deriv n, Polynomial.map_pow, Polynomial.derivative_map,
      Polynomial.map_map, hcomp]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s => JR.eval s) ((aeval t (derivative (hermite n))) ^ 2) t := by
    intro t _
    have h := JR.hasDerivAt t
    rw [hJR_deriv] at h
    rw [show ((aeval t (derivative (hermite n))) ^ 2) =
        (((derivative (hermite n)).map (Int.castRingHom ℝ)) ^ 2).eval t by
      simp [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval_pow]]
    exact h
  have hcont : Continuous (fun t : ℝ => (aeval t (derivative (hermite n))) ^ 2) :=
    (Polynomial.continuous_aeval (derivative (hermite n))).pow 2
  have hint : (∫ t in (0 : ℝ)..x, (aeval t (derivative (hermite n))) ^ 2) = JR.eval x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
    have h0 : JR.eval 0 = 0 := by
      simp only [JR, eval_map]
      rw [show (0 : ℝ) = Rat.castHom ℝ 0 by simp, eval₂_hom, hermiteAntideriv_eval_zero, map_zero]
    rw [h0, sub_zero]
  rw [hint]
  have hrat := congrArg (fun p : ℚ[X] => (p.map (Rat.castHom ℝ)).eval x) (main_rat n hn)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_map, hcomp, eval_sub, eval_mul, eval_pow,
    eval_finsetSum, eval_C, eval_X] at hrat
  convert hrat using 1
  · simp [JR, Polynomial.aeval_def, Polynomial.eval_map]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_def, Polynomial.eval_map]

/-- Corrected monomial formula for `M_n (x^k)`. -/
lemma monomial_formula (n k : ℕ) (x : ℝ) :
    (k = 0 → (n : ℝ) * (x ^ k) ^ 2 -
      x * (∫ t in (0 : ℝ)..x, (k * t ^ (k - 1)) ^ 2) = (n : ℝ)) ∧
    (1 ≤ k → (n : ℝ) * (x ^ k) ^ 2 -
      x * (∫ t in (0 : ℝ)..x, (k * t ^ (k - 1)) ^ 2) =
      ((n : ℝ) - (k : ℝ) ^ 2 / (2 * (k : ℝ) - 1)) * x ^ (2 * k)) := by
  constructor
  · rintro rfl; simp
  · intro hk
    have hfun : (fun t : ℝ => ((k : ℝ) * t ^ (k - 1)) ^ 2) =
        (fun t : ℝ => (k : ℝ) ^ 2 * t ^ (2 * (k - 1))) := by
      funext t; rw [mul_pow, ← pow_mul]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    have hpow : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rw [hpow, zero_pow (by omega : 2 * k - 1 ≠ 0), sub_zero]
    have hne : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hcast : ((2 * (k - 1) : ℕ) : ℝ) + 1 = 2 * (k : ℝ) - 1 := by
      have h1 : ((2 * (k - 1) + 1 : ℕ) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by rw [hpow]
      rw [Nat.cast_add, Nat.cast_one] at h1
      rw [h1, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hcast]
    have hxpow : x * x ^ (2 * k - 1) = x ^ (2 * k) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc (n : ℝ) * (x ^ k) ^ 2 - x * ((k : ℝ) ^ 2 * (x ^ (2 * k - 1) / (2 * (k : ℝ) - 1)))
        = (n : ℝ) * x ^ (2 * k) - (k : ℝ) ^ 2 / (2 * (k : ℝ) - 1) * (x * x ^ (2 * k - 1)) := by
            rw [← pow_mul, mul_comm k 2]; ring
      _ = ((n : ℝ) - (k : ℝ) ^ 2 / (2 * (k : ℝ) - 1)) * x ^ (2 * k) := by
            rw [hxpow]; ring

end OMA.P_mo_179385_c2

theorem OMA.solution : type_of% @OMA.S_mo_179385_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨⟨OMA.P_mo_179385_c2.hermiteAntideriv n,
      OMA.P_mo_179385_c2.hermiteAntideriv_deriv n,
      OMA.P_mo_179385_c2.hermiteAntideriv_eval_zero n⟩, ?_⟩
    intro J hJd hJ0
    have heq := OMA.P_mo_179385_c2.antideriv_unique
      (hJd.trans (OMA.P_mo_179385_c2.hermiteAntideriv_deriv n).symm)
      (hJ0.trans (OMA.P_mo_179385_c2.hermiteAntideriv_eval_zero n).symm)
    rw [heq]
    exact OMA.P_mo_179385_c2.main_rat n hn
  · exact OMA.P_mo_179385_c2.main_real
  · exact OMA.P_mo_179385_c2.hermite_mul_feldheim
  · exact OMA.P_mo_179385_c2.monomial_formula
  · exact OMA.P_mo_179385_c2.ou_hermite
  · intro n hn _
    refine ⟨⟨OMA.P_mo_179385_c2.hermiteAntideriv n,
      OMA.P_mo_179385_c2.hermiteAntideriv_deriv n,
      OMA.P_mo_179385_c2.hermiteAntideriv_eval_zero n⟩, ?_⟩
    intro J hJd hJ0
    have heq := OMA.P_mo_179385_c2.antideriv_unique (hJd.trans (OMA.P_mo_179385_c2.hermiteAntideriv_deriv n).symm)
      (hJ0.trans (OMA.P_mo_179385_c2.hermiteAntideriv_eval_zero n).symm)
    rw [heq]
    exact OMA.P_mo_179385_c2.main_rat n hn
