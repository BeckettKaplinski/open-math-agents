import OMAStatements.S_mo_359592_c2
import Mathlib

/-!
Proof. Let α = 1 − L, where L = Σ 10^(−k!) is Liouville's number. The partial sums of L give fractions a/b > α with b = 10^(k!) and
a/b − α < b^(−k). A product z ≤ α of the required kind has a denominator Q ≤ n², and z < a/b, so a/b − z ≥ 1/(bQ) ≥ 1/(b n²). With
k = 2j + 3 and n = b^j this gives Δ(α, n) ≥ b^(−2j−1) − b^(−2j−3) ≥ b^(−2j−1)/2, which is larger than C n^(−c) if j (c − 2) ≥ 2 and
b > 2C.
-/

namespace OMA.MO359592

open OMA.S_mo_359592_c2 Filter Asymptotics

noncomputable def L : ℝ := liouvilleNumber ((10 : ℕ) : ℝ)

lemma L_irr : Irrational L := (liouville_liouvilleNumber (m := 10) (by norm_num)).irrational

/-- The approximations from above. -/
lemma approx (k : ℕ) : ∃ p : ℕ, L - (p : ℝ) / ((10 : ℝ) ^ k.factorial) > 0 ∧
    L - (p : ℝ) / ((10 : ℝ) ^ k.factorial) < 1 / ((10 : ℝ) ^ k.factorial) ^ k := by
  obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 10) (by norm_num) k
  have h1 : (1 : ℝ) < ((10 : ℕ) : ℝ) := by norm_num
  have h2 := LiouvilleNumber.partialSum_add_remainder h1 k
  have h3 := LiouvilleNumber.remainder_pos h1 k
  have h4 := LiouvilleNumber.remainder_lt k (m := ((10 : ℕ) : ℝ)) (by norm_num)
  push_cast at hp h2 h3 h4
  have h5 : L = LiouvilleNumber.partialSum 10 k + LiouvilleNumber.remainder 10 k := by rw [h2]; simp [L]
  refine ⟨p, ?_, ?_⟩ <;> rw [h5, hp]
  · linarith
  · linarith

lemma L_pos : 0 < L ∧ L < 1 := by
  have h1 : (1 : ℝ) < ((10 : ℕ) : ℝ) := by norm_num
  have h2 := LiouvilleNumber.partialSum_add_remainder h1 1
  have h3 := LiouvilleNumber.remainder_pos h1 1
  have h4 := LiouvilleNumber.remainder_lt 1 (m := ((10 : ℕ) : ℝ)) (by norm_num)
  have h5 : LiouvilleNumber.partialSum ((10 : ℕ) : ℝ) 1 = 1 / 10 + 1 / 10 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ]
  norm_num at h4
  have h6 : L = LiouvilleNumber.partialSum ((10 : ℕ) : ℝ) 1 + LiouvilleNumber.remainder ((10 : ℕ) : ℝ) 1 := h2.symm
  rw [h5] at h6
  norm_num at h6 h3
  constructor <;> linarith

/-- Products below `α` stay away from a fraction `a / b` above `α`. -/
lemma gap {n : ℕ} {z α b : ℝ} {a : ℤ} {B : ℕ} (hB : 0 < B) (hb : b = B) (hz : ProductAt n z) (hzα : z ≤ α) (hα : α < a / b) :
    1 / (b * (n : ℝ) ^ 2) ≤ a / b - z := by
  obtain ⟨p, q, r, s, h1, h2, h3, h4, rfl⟩ := hz
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le p).trans_lt h1
  have hs : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_le r).trans_lt h3
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast hB
  have e : (a : ℝ) / b - (p : ℝ) / q * ((r : ℝ) / s) = (a * (q * s) - b * (p * r)) / (b * (q * s)) := by
    field_simp
  have h5 : 0 < (a : ℝ) / b - (p : ℝ) / q * ((r : ℝ) / s) := by linarith
  rw [e] at h5 ⊢
  have h6 : 0 < (a : ℝ) * (q * s) - b * (p * r) := (div_pos_iff_of_pos_right (by positivity)).1 h5
  have h7 : (1 : ℝ) ≤ a * (q * s) - b * (p * r) := by
    rw [hb] at h6 ⊢
    have h8 : (0 : ℤ) < a * (q * s) - B * (p * r) := by exact_mod_cast h6
    exact_mod_cast h8
  have h9 : (q : ℝ) * s ≤ (n : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast h2) (by exact_mod_cast h4) hs.le (by positivity)
  exact div_le_div₀ (by linarith) h7 (by positivity) (mul_le_mul_of_nonneg_left h9 hb0.le)

end OMA.MO359592

open OMA.MO359592 OMA.S_mo_359592_c2 Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_359592_c2.main := by
  obtain ⟨l0, l1⟩ := L_pos
  refine ⟨1 - L, by linarith, by linarith, by simpa using L_irr.ratCast_sub 1, fun c hc hO => ?_⟩
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨j0, hj0⟩ := exists_nat_ge (2 / (c - 2))
  obtain ⟨C0, hC0⟩ := exists_nat_ge (2 * C)
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ : ∃ j : ℕ, j0 ≤ j ∧ N ≤ j ∧ C0 ≤ j ∧ 1 ≤ j := ⟨j0 + N + C0 + 1, by omega, by omega, by omega, by omega⟩
  set k := 2 * j + 3 with hk
  obtain ⟨p, hp1, hp2⟩ := approx k
  set B : ℕ := 10 ^ k.factorial with hBdef
  have hbB : ((10 : ℝ) ^ k.factorial) = (B : ℝ) := by rw [hBdef]; push_cast; rfl
  rw [hbB] at hp1 hp2
  have hkB : k < B := (Nat.self_le_factorial k).trans_lt (Nat.lt_pow_self (by norm_num))
  have hB0 : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
  have hCB : 2 * C < B := hC0.trans_lt (by exact_mod_cast (by omega : C0 < B))
  have hnN : N ≤ B ^ j := by
    have : j < B ^ j := Nat.lt_pow_self (by omega)
    omega
  have h1 := hN (B ^ j) hnN
  have hn1 : 1 ≤ B ^ j := Nat.one_le_pow _ _ hB0
  -- lower bound for the error
  have h2 : (1 : ℝ) / (2 * (B : ℝ) ^ (2 * j + 1)) ≤ 1 - L - D (B ^ j) (1 - L) := by
    have h3 : D (B ^ j) (1 - L) ≤ 1 - L - 1 / (2 * (B : ℝ) ^ (2 * j + 1)) := by
      refine csSup_le ⟨0, ⟨0, 1, 0, 1, by norm_num, hn1, by norm_num, hn1, by norm_num⟩, by linarith⟩ ?_
      rintro z ⟨hz, hzα⟩
      have e1 : (((B : ℤ) - p : ℤ) : ℝ) / (B : ℝ) = 1 - (p : ℝ) / B := by push_cast; field_simp
      have h4 := gap (b := (B : ℝ)) (a := (B : ℤ) - p) hB0 rfl hz hzα (by rw [e1]; linarith)
      rw [e1] at h4
      have e2 : (B : ℝ) * ((B ^ j : ℕ) : ℝ) ^ 2 = (B : ℝ) ^ (2 * j + 1) := by push_cast; ring
      rw [e2] at h4
      have e3 : (1 : ℝ) / (B : ℝ) ^ k ≤ 1 / (2 * (B : ℝ) ^ (2 * j + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (B : ℝ) ^ k = (B : ℝ) ^ 2 * (B : ℝ) ^ (2 * j + 1) := by rw [hk]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e4 : (1 : ℝ) / (B : ℝ) ^ (2 * j + 1) = 1 / (2 * (B : ℝ) ^ (2 * j + 1)) + 1 / (2 * (B : ℝ) ^ (2 * j + 1)) := by
        field_simp; norm_num
      linarith
    linarith
  -- upper bound for `n ^ (-c)`
  have h5 : ((B ^ j : ℕ) : ℝ) ^ (-c) ≤ 1 / (B : ℝ) ^ (2 * j + 2) := by
    have h6 : (2 * j + 2 : ℝ) ≤ j * c := by
      have hj : 2 / (c - 2) ≤ (j : ℝ) := hj0.trans (by exact_mod_cast hj1)
      rw [div_le_iff₀ (by linarith)] at hj
      linarith
    rw [one_div, ← Real.rpow_natCast (B : ℝ) (2 * j + 2), ← Real.rpow_neg hBr.le]
    push_cast
    rw [← Real.rpow_natCast (B : ℝ) j, ← Real.rpow_mul hBr.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hpos : (0 : ℝ) ≤ ((B ^ j : ℕ) : ℝ) ^ (-c) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at h1
  have h7 := h2.trans ((le_abs_self _).trans h1)
  have h8 : (0 : ℝ) < 1 / (2 * (B : ℝ) ^ (2 * j + 1)) := by positivity
  have hCpos : 0 < C := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hpos
    linarith
  have h9 := h7.trans (mul_le_mul_of_nonneg_left h5 hCpos.le)
  have h10 : C * (1 / (B : ℝ) ^ (2 * j + 2)) < 1 / (2 * (B : ℝ) ^ (2 * j + 1)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (B : ℝ) ^ (2 * j + 2) = B * (B : ℝ) ^ (2 * j + 1) := by ring
    rw [this, one_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith
