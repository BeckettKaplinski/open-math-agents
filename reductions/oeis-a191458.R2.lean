import OMAStatements.S_oeis_a191458

-- Credit: @antanairesis. Statement by @chmillera-hub.
-- Sieve to the cube root. In this range minus Liouville is +1 on primes
-- and -1 on semiprimes. A degree-nine polynomial separates the all-plus row.
-- Both signed estimates are open. No order-ten, eleven or twelve sum is needed.
namespace OMA.R_oeis_a191458_R2
open Finset ArithmeticFunction

/-- A positive linear and cubic expression at arbitrarily large sieve levels. -/
def H1 : Prop := ∀ B : ℕ, ∃ z : ℕ, B < z ∧
  let S := (Icc (max 2 (z ^ 3 / 2)) (z ^ 3 - 132)).filter fun n =>
    ∀ i ∈ range 12, z < (i ^ 2 + i + n).minFac
  let K (n j : ℕ) := ∑ t ∈ (range 12).powersetCard j,
    ∏ i ∈ t, -liouville (i ^ 2 + i + n)
  0 < ∑ n ∈ S, (2 * K n 1 + 4 * K n 3 - 9)

/-- Eventual nonnegativity for one combination of orders four through nine. -/
def H2 : Prop := ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
  let S := (Icc (max 2 (z ^ 3 / 2)) (z ^ 3 - 132)).filter fun n =>
    ∀ i ∈ range 12, z < (i ^ 2 + i + n).minFac
  let K (n j : ℕ) := ∑ t ∈ (range 12).powersetCard j,
    ∏ i ∈ t, -liouville (i ^ 2 + i + n)
  0 ≤ ∑ n ∈ S, (7 * K n 4 + 17 * K n 5 + 10 * K n 6 + 16 * K n 7 + 8 * K n 8 + 12 * K n 9)

/-- The rows of the Krawtchouk transform, indexed by the number of minus
signs. The entry of order j is the coefficient of degree 12-j in
(X-1)^b (X+1)^(12-b). Only thirteen rows need checking. -/
lemma signTable : ∀ b : Fin 13,
  let K (j : ℕ) : ℤ := ∑ i ∈ range (12 - j + 1),
    (-1 : ℤ) ^ (b.val - i) * (b.val.choose i : ℤ) *
      ((12 - b.val).choose (12 - j - i) : ℤ)
  3 * (2 * K 1 + 4 * K 3 - 9) +
    (7 * K 4 + 17 * K 5 + 10 * K 6 + 16 * K 7 + 8 * K 8 + 12 * K 9) ≤
      if b.val = 0 then 48126 else 0 := by
  decide +kernel

open Polynomial

lemma row (r : ℕ → ℤ) (h : ∀ i ∈ range 12, r i = -1 ∨ r i = 1) :
  let K (j : ℕ) := ∑ t ∈ (range 12).powersetCard j, ∏ i ∈ t, r i
  3 * (2 * K 1 + 4 * K 3 - 9) +
    (7 * K 4 + 17 * K 5 + 10 * K 6 + 16 * K 7 + 8 * K 8 + 12 * K 9) ≤
      if ∀ i ∈ range 12, r i = 1 then 48126 else 0 := by
  let b := ((range 12).filter fun i => r i = -1).card
  have hb : b ≤ 12 := (card_filter_le _ _).trans_eq (card_range 12)
  have hb0 : (∀ i ∈ range 12, r i = 1) ↔ b = 0 := by
    simp only [b, card_filter_eq_zero_iff]
    exact ⟨fun e i hi => by rw [e i hi]; decide, fun e i hi => (h i hi).resolve_left (e i hi)⟩
  have hpoly : (∏ i ∈ range 12, (X + C (r i))) =
      (X + C (-1 : ℤ)) ^ b * (X + 1) ^ (12 - b) := by
    rw [← prod_filter_mul_prod_filter_not (range 12) (fun i => r i = -1)]
    have hsize := card_filter_add_card_filter_not (s := range 12) (fun i => r i = -1)
    rw [card_range] at hsize
    rw [show 12 - b = ((range 12).filter fun i => ¬r i = -1).card by omega]
    refine congrArg₂ (· * ·) (prod_eq_pow_card ?_) (prod_eq_pow_card ?_)
    · exact fun i hi => by rw [(mem_filter.mp hi).2]
    · exact fun i hi => by rw [(h i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2, C_1]
  intro K
  have hk (j : ℕ) (hj : j ≤ 12) :
      K j = ∑ i ∈ range (12 - j + 1), (-1 : ℤ) ^ (b - i) * (b.choose i : ℤ) *
        ((12 - b).choose (12 - j - i) : ℤ) := by
    have hv := prod_X_add_C_coeff (range 12) r (k := 12 - j) (by simp)
    rw [card_range, Nat.sub_sub_self hj, hpoly, coeff_mul] at hv
    simp only [coeff_X_add_C_pow, coeff_X_add_one_pow] at hv
    exact hv.symm.trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (-1 : ℤ) ^ (b - x) * (b.choose x : ℤ) * ((12 - b).choose y : ℤ)) _)
  simp only [hb0, hk 1 (by decide), hk 3 (by decide), hk 4 (by decide), hk 5 (by decide),
    hk 6 (by decide), hk 7 (by decide), hk 8 (by decide), hk 9 (by decide)]
  exact signTable ⟨b, Nat.lt_succ_of_le hb⟩

lemma block (S : Finset ℕ) (r : ℕ → ℕ → ℤ)
    (h : ∀ n ∈ S, ∀ i ∈ range 12, r n i = -1 ∨ r n i = 1) :
  let K (n j : ℕ) := ∑ t ∈ (range 12).powersetCard j, ∏ i ∈ t, r n i
  3 * (∑ n ∈ S, (2 * K n 1 + 4 * K n 3 - 9)) +
    (∑ n ∈ S, (7 * K n 4 + 17 * K n 5 + 10 * K n 6 + 16 * K n 7 + 8 * K n 8 + 12 * K n 9)) ≤
      48126 * ((S.filter fun n => ∀ i ∈ range 12, r n i = 1).card : ℤ) := by
  intro K
  rw [mul_sum, ← sum_add_distrib]
  refine (sum_le_sum (s := S) (fun n hn => row (r n) (h n hn))).trans ?_
  simp [← sum_filter, mul_comm]

lemma rough {z m : ℕ} (hm : 2 ≤ m) (hu : m ≤ z ^ 3) (hz : z < m.minFac) :
    (m.Prime ∧ -liouville m = 1) ∨ (¬ m.Prime ∧ -liouville m = -1) := by
  have sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  by_cases hp : m.Prime
  · exact Or.inl ⟨hp, by rw [sign hp, neg_neg]⟩
  let q := m / m.minFac
  have hd : m.minFac * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq : 2 ≤ q := hf.two_le.trans (Nat.minFac_le_div (by omega) hp)
  have pq : q.Prime := by
    by_contra hnq
    have hmin : m.minFac ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd q).trans ⟨m.minFac, hd.symm.trans (mul_comm _ _)⟩)
    have hsq : m.minFac ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hnq)
    have hcube : m.minFac ^ 3 ≤ m := by
      simpa only [pow_succ', hd] using Nat.mul_le_mul_left m.minFac hsq
    exact (Nat.not_le_of_lt hz) ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hcube.trans hu))
  refine Or.inr ⟨hp, ?_⟩
  rw [← hd, liouville_apply_mul, sign hf, sign pq, neg_mul_neg, one_mul]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191458.main := by
  rintro h₁ ⟨Z, h₂⟩
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨z, hz, hlow⟩ := h₁ (max B Z)
  have hhigh := h₂ z (by omega)
  let S := (Icc (max 2 (z ^ 3 / 2)) (z ^ 3 - 132)).filter fun n =>
    ∀ i ∈ range 12, z < (i ^ 2 + i + n).minFac
  let r (n i : ℕ) := -liouville (i ^ 2 + i + n)
  have signed (n : ℕ) (hn : n ∈ S) (i : ℕ) (hi : i ∈ range 12) :
      ((i ^ 2 + i + n).Prime ∧ r n i = 1) ∨
      (¬ (i ^ 2 + i + n).Prime ∧ r n i = -1) := by
    obtain ⟨hmin, hmax⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have hi' : i ≤ 11 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hs : i ^ 2 ≤ 121 := Nat.pow_le_pow_left hi' 2
    exact rough (by omega) (by omega) ((mem_filter.mp hn).2 i hi)
  have hbound := block S r fun n hn i hi =>
    (signed n hn i hi).symm.imp And.right And.right
  have hpos := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg (mul_pos (show (0 : ℤ) < 3 by decide) hlow) hhigh) hbound
  obtain ⟨n, hn⟩ : (S.filter fun n => ∀ i ∈ range 12, r n i = 1).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨hnS, hnplus⟩ := mem_filter.mp hn
  have primes (i : ℕ) (hi : i ∈ range 12) : (i ^ 2 + i + n).Prime := by
    exact ((signed n hnS i hi).resolve_right (fun h => by have := hnplus i hi; omega)).1
  have hp : n.Prime := by simpa using primes 0 (by simp)
  have hnz : z < n := by simpa [hp.minFac_eq] using (mem_filter.mp hnS).2 0 (by simp)
  exact ⟨n, ⟨hp, fun i _ hi => primes i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩, by omega⟩

end OMA.R_oeis_a191458_R2
