import OMAStatements.S_oeis_a215692

-- Reduction oeis-a215692.R1 of A215692: Smallest prime whose decimal expansion consists of the concatenation of a 1-digit cube, a 2-digit cube, a 3-digit cube, ..., and a
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a215692_R1

open Finset ArithmeticFunction
open OMA.S_oeis_a215692 (T)

-- The two estimates give mean von Mangoldt weight above 1/2 by
-- Vaughan's identity. We bound the contribution of proper prime powers
-- separately by counting extensions of each prefix by three cubes.
--
-- R j lists the roots for a block of length j+1. P j lists all prefixes
-- through length j. Only the final number is restricted to end in 7.
-- The Type I sum uses divisor conditions modulo d and dv with d,v at most D.
-- Its required mean is greater than 3/2.
def H1 : Prop :=
  ∀ (R P : ℕ → Finset ℕ),
    (∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1)) →
    P 0 = {0} →
    (∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3) →
    ∀ n : ℕ, 7 ≤ n →
    let S := (P n).filter (fun x => x%10 = 7)
    let D : ℕ := 10^(4 + (n*(n+1)/2)/32)
    3 * (S.card : ℝ) < 2 * ∑ x ∈ S, ∑ z ∈ x.divisorsAntidiagonal with z.1 ≤ D,
      (moebius z.1 : ℝ) * (Real.log z.2 - ∑ v ∈ z.2.divisors with v ≤ D, vonMangoldt v)

-- The Type II estimate is one-sided. Only products d*b with d,b above D
-- contribute, with a signed coefficient on d and a nonnegative one on b.
-- If the full power of a prime p in x is at most D, moving one p from
-- b to a divisor d coprime to p reverses the sign without changing the
-- weight on b. This cancels paired terms away from the cutoff.
def H2 : Prop :=
  ∀ (R P : ℕ → Finset ℕ),
    (∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1)) →
    P 0 = {0} →
    (∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3) →
    ∀ n : ℕ, 7 ≤ n →
    let S := (P n).filter (fun x => x%10 = 7)
    let D : ℕ := 10^(4 + (n*(n+1)/2)/32)
    (-(S.card : ℝ)) ≤ ∑ x ∈ S, ∑ z ∈ x.divisorsAntidiagonal with D < z.1 ∧ D < z.2,
      (moebius z.1 : ℝ) * (∑ v ∈ z.2.divisors with D < v, vonMangoldt v)

lemma stepT (m : ℕ) : T (m + 1) = T m + (m + 1) := by
  unfold T
  have h : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma monoT : Monotone T := by
  apply monotone_nat_of_le_succ
  intro m
  rw [stepT]
  omega

lemma append_eq (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), f k * 10^(T (n+1) - T k)) =
    (∑ k ∈ Icc 1 n, f k * 10^(T n - T k)) * 10^(n+1) + f (n+1) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, add_comm, sum_mul]
  refine congrArg (· + f (n+1)) (sum_congr rfl ?_)
  intro k hk
  have ht := monoT (mem_Icc.mp hk).2
  rw [stepT, show T n + (n+1) - T k = T n - T k + (n+1) by omega, pow_add, mul_assoc]

-- Vaughan's identity for Dirichlet convolution. Below, U and V are
-- the restrictions of the Moebius and von Mangoldt functions to [1,D].
lemma vaughan (U V : ArithmeticFunction ℝ) :
    U * (ArithmeticFunction.log - V * (↑zeta : ArithmeticFunction ℝ)) +
    ((↑moebius : ArithmeticFunction ℝ) - U) *
      ((vonMangoldt - V) * (↑zeta : ArithmeticFunction ℝ)) + V = vonMangoldt := by
  rw [← vonMangoldt_mul_zeta, ← sub_mul, ← add_mul, add_sub_cancel,
    mul_left_comm, coe_moebius_mul_coe_zeta, mul_one, sub_add_cancel]

lemma mass_lower (S : Finset ℕ) (U V : ArithmeticFunction ℝ)
    (hv : ∀ m, 0 ≤ V m)
    (hi : 3 * (S.card : ℝ) <
      2 * ∑ m ∈ S, (U * (ArithmeticFunction.log - V * (↑zeta : ArithmeticFunction ℝ))) m)
    (hii : -(S.card : ℝ) ≤ ∑ m ∈ S,
      (((↑moebius : ArithmeticFunction ℝ) - U) *
        ((vonMangoldt - V) * (↑zeta : ArithmeticFunction ℝ))) m) :
    (S.card : ℝ) < 2 * ∑ m ∈ S, vonMangoldt m := by
  rw [← vaughan U V]
  simp only [ArithmeticFunction.add_apply, sum_add_distrib]
  have hV : 0 ≤ ∑ m ∈ S, V m := sum_nonneg fun m _ => hv m
  linarith

-- Type I involves only small-divisor information and the ordinary logarithm.
lemma eval_low (D x : ℕ) (U V : ArithmeticFunction ℝ)
    (hU : ∀ d, U d = if d ≤ D then (moebius d : ℝ) else 0)
    (hV : ∀ d, V d = if d ≤ D then vonMangoldt d else 0) :
    (U * (ArithmeticFunction.log - V * (↑zeta : ArithmeticFunction ℝ))) x =
    ∑ z ∈ x.divisorsAntidiagonal with z.1 ≤ D,
      (moebius z.1 : ℝ) * (Real.log z.2 - ∑ v ∈ z.2.divisors with v ≤ D, vonMangoldt v) := by
  rw [ArithmeticFunction.mul_apply, sum_filter]
  refine sum_congr rfl ?_
  intro z _
  change U z.1 * (Real.log z.2 - (V * (↑zeta : ArithmeticFunction ℝ)) z.2) = _
  rw [hU, coe_mul_zeta_apply]
  by_cases h : z.1 ≤ D <;> simp [h, sum_filter, hV]

-- Type II is a signed bilinear sum on proper factorizations, both sides above D.
lemma eval_high (D x : ℕ) (U V : ArithmeticFunction ℝ)
    (hU : ∀ d, U d = if d ≤ D then (moebius d : ℝ) else 0)
    (hV : ∀ d, V d = if d ≤ D then vonMangoldt d else 0) :
    (((↑moebius : ArithmeticFunction ℝ) - U) *
        ((vonMangoldt - V) * (↑zeta : ArithmeticFunction ℝ))) x =
    ∑ z ∈ x.divisorsAntidiagonal with D < z.1 ∧ D < z.2,
      (moebius z.1 : ℝ) * (∑ v ∈ z.2.divisors with D < v, vonMangoldt v) := by
  rw [ArithmeticFunction.mul_apply, sum_filter]
  refine sum_congr rfl ?_
  intro z _
  change ((moebius z.1 : ℝ) - U z.1) *
    ((vonMangoldt - V) * (↑zeta : ArithmeticFunction ℝ)) z.2 = _
  rw [hU, coe_mul_zeta_apply]
  have hv : ∀ v, (vonMangoldt - V) v = if D < v then vonMangoldt v else 0 := by
    intro v
    change vonMangoldt v - V v = _
    rw [hV]
    split_ifs <;> first | omega | simp_all only [sub_self, sub_zero]
  by_cases h : D < z.1
  · by_cases g : D < z.2
    · simp [h, g, not_le.mpr h, sum_filter, hv]
    · have hzero : ∑ v ∈ z.2.divisors, (vonMangoldt - V) v = 0 := by
        apply sum_eq_zero
        intro v hv'
        have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv').2)
          (Nat.dvd_of_mem_divisors hv')
        rw [hv, if_neg (by omega)]
      rw [hzero, mul_zero, if_neg (by simp [g])]
  · simp [h, le_of_not_gt h]

lemma detect (S : Finset ℕ) (D : ℕ)
    (hi : 3 * (S.card : ℝ) < 2 * ∑ x ∈ S, ∑ z ∈ x.divisorsAntidiagonal with z.1 ≤ D,
      (moebius z.1 : ℝ) * (Real.log z.2 - ∑ v ∈ z.2.divisors with v ≤ D, vonMangoldt v))
    (hii : -(S.card : ℝ) ≤ ∑ x ∈ S, ∑ z ∈ x.divisorsAntidiagonal with D < z.1 ∧ D < z.2,
      (moebius z.1 : ℝ) * (∑ v ∈ z.2.divisors with D < v, vonMangoldt v)) :
    (S.card : ℝ) < 2 * ∑ x ∈ S, vonMangoldt x := by
  let U : ArithmeticFunction ℝ := ⟨fun d => if d ≤ D then (moebius d : ℝ) else 0, by simp⟩
  let V : ArithmeticFunction ℝ := ⟨fun d => if d ≤ D then vonMangoldt d else 0, by simp⟩
  have hU : ∀ d, U d = if d ≤ D then (moebius d : ℝ) else 0 := fun _ => rfl
  have hV : ∀ d, V d = if d ≤ D then vonMangoldt d else 0 := fun _ => rfl
  apply mass_lower S U V
  · intro d
    rw [hV]
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  · simp_rw [eval_low D _ U V hU hV]
    exact hi
  · simp_rw [eval_high D _ U V hU hV]
    exact hii

-- Two distinct e-th powers in a common suffix interval would be too close.
lemma pow_gap {x y e W : ℕ} (he : 3 ≤ e) (hl : W^3 ≤ (x^e)^2) (hxy : x < y) :
    x^e + W ≤ y^e := by
  have hw : W ≤ x^(e-1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    rw [← pow_mul] at hl
    by_cases hx : x = 0
    · subst x
      simpa [zero_pow (show e*2 ≠ 0 by omega), zero_pow (show (e-1)*3 ≠ 0 by omega)] using hl
    exact hl.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hx : x^(e-1) * x = x^e := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    x^e + W ≤ x^e + x^(e-1) := Nat.add_le_add_left hw _
    _ = x^(e-1) * (x+1) := by rw [mul_add, mul_one, hx]
    _ ≤ y^(e-1) * y := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _) hxy
    _ = y^e := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

lemma nonsquare {p : ℕ} (h : p^2 % 10 = 7) : False := by
  rw [Nat.pow_mod] at h
  have hp := Nat.mod_lt p (by decide : 0 < 10)
  generalize p % 10 = z at h hp
  interval_cases z <;> norm_num at h

lemma power_info {t m : ℕ} (hu : m < 10^t) (h7 : m % 10 = 7)
    (hc : ¬ m.Prime) (hm : vonMangoldt m ≠ 0) :
    ∃ e : ℕ, e ∈ range (4*t) ∧ 3 ≤ e ∧ (∃ p : ℕ, p^e = m) ∧ vonMangoldt m ≤ (t : ℝ) := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hm)
  have he3 : 3 ≤ e := by
    by_contra! h
    interval_cases e
    · exact hc (by simpa using hp)
    · exact nonsquare h7
  have hu' : p^e < 2^(4*t) :=
    hu.trans_le (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) t)
  have hlt : 2^e < 2^(4*t) := (Nat.pow_le_pow_left hp.two_le e).trans_lt hu'
  refine ⟨e, mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt),
    he3, ⟨p,rfl⟩, ?_⟩
  rw [vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp]
  have h3 : (p : ℝ)^3 ≤ 2^(4*t) := by
    exact_mod_cast (Nat.pow_le_pow_right hp.pos he3).trans hu'.le
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) t)]

-- A composite candidate of positive weight has exponent at least three
-- since its last digit rules out squares. In a short enough interval
-- its exponent determines the number. There are fewer than 4t exponents
-- and each logarithmic weight is at most t.
lemma power_mass (S : Finset ℕ) (t W A : ℕ)
    (hS : ∀ m ∈ S, A ≤ m ∧ m < A+W ∧ W^3 ≤ m^2 ∧ m < 10^t ∧ m % 10 = 7)
    (hc : ∀ m ∈ S, ¬ m.Prime) :
    (∑ m ∈ S, vonMangoldt m) ≤ 4 * (t : ℝ)^2 := by
  classical
  let R := S.filter (fun m => vonMangoldt m ≠ 0)
  have hr : ∀ m ∈ R, ∃ e : ℕ, e ∈ range (4*t) ∧ 3 ≤ e ∧
      (∃ p : ℕ, p^e = m) ∧ vonMangoldt m ≤ (t : ℝ) := by
    intro m hm
    obtain ⟨hm', hz⟩ := mem_filter.mp hm
    obtain ⟨_, _, _, hu, h7⟩ := hS m hm'
    exact power_info hu h7 (hc m hm') hz
  choose! E hE he3 heq hb using hr
  have haux : ∀ x ∈ R, ∀ y ∈ R, E x = E y → ¬ x < y := by
    intro x hx y hy he hxy
    obtain ⟨hl, _, hw, _⟩ := hS x (mem_filter.mp hx).1
    have hu := (hS y (mem_filter.mp hy).1).2.1
    obtain ⟨p, hp⟩ := heq x hx
    obtain ⟨q, hq⟩ := heq y hy
    rw [← he] at hq
    rw [← hp, ← hq] at hxy
    have he' := he3 x hx
    rw [← hp] at hw
    have hgap := pow_gap he' hw ((Nat.pow_lt_pow_iff_left (by omega : E x ≠ 0)).mp hxy)
    rw [hp, hq] at hgap
    omega
  have hcard : R.card ≤ 4*t := by
    rw [← card_range (4*t)]
    apply card_le_card_of_injOn E (fun x hx => hE x hx)
    intro x hx y hy hxy
    exact le_antisymm (not_lt.mp (haux y hy x hx hxy.symm)) (not_lt.mp (haux x hx y hy hxy))
  have hreal : (R.card : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hcard
  rw [← sum_filter_of_ne (p := fun m => vonMangoldt m ≠ 0) (fun _ _ h => h)]
  calc
    _ ≤ R.card • (t : ℝ) := sum_le_card_nsmul R _ _ hb
    _ = (R.card : ℝ) * (t : ℝ) := nsmul_eq_mul _ _
    _ ≤ 4 * (t : ℝ)^2 := by nlinarith

-- A short interval of consecutive roots in every block from five digits on.
lemma root_interval (j : ℕ) (hj : 4 ≤ j) :
    ∃ a : ℕ, 10^j ≤ a^3 ∧ (a + 20*2^(j-4))^3 ≤ 10^(j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < 7
    · interval_cases j
      · exact ⟨22, by decide⟩
      · exact ⟨47, by decide⟩
      · exact ⟨100, by decide⟩
    obtain ⟨a,ha,hb⟩ := ih (j-3) (by omega) (by omega)
    refine ⟨a*10, ?_, ?_⟩
    · rw [mul_pow, ← Nat.sub_add_cancel (show 3 ≤ j by omega), pow_add]
      exact Nat.mul_le_mul_right _ ha
    have hpow : 2^(j-4) = 2^(j-3-4) * 8 := by
      rw [show j-4 = (j-3-4)+3 by omega, pow_add]
      norm_num
    calc
      _ ≤ ((a + 20*2^(j-3-4))*10)^3 := by
        rw [hpow]
        apply Nat.pow_le_pow_left
        omega
      _ ≤ 10^(j+1) := by
        rw [mul_pow, show j+1 = (j-3+1)+3 by omega, pow_add]
        exact Nat.mul_le_mul_right _ hb

lemma growth (m : ℕ) (hm : 4 ≤ m) :
    8 * (T (m+3))^2 ≤ (20*2^(m-4)) * (40*2^(m-4)) * (8*2^(m-4)) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have ht : m+4 ≤ T (m+3) := by rw [show m+3 = (m+2)+1 by rfl, stepT, stepT]; omega
    have hpow : 2^(m+1-4) = 2^(m-4)*2 := by rw [show m+1-4 = m-4+1 by omega, pow_succ]
    rw [hpow, show m+1+3 = m+3+1 by rfl, stepT]
    calc
      _ ≤ 8 * (2*T (m+3))^2 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by nlinarith

lemma width_bound (m : ℕ) (hm : 4 ≤ m) :
    3 * ((m+1)+(m+2)+(m+3)) ≤ (T (m+3)-1)*2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m+1+3 = m+3+1 by rfl, stepT]
    omega

lemma dig {j a : ℕ} (h : 10^j ≤ a ∧ a < 10^(j+1)) : (Nat.digits 10 a).length = j+1 := by
  have ha : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) h.1)
  rw [Nat.length_digits 10 a (by decide) ha, Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2]

lemma prefix_spec (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3)
    (hz : P 0 = {0}) (n p : ℕ) (h : p ∈ P n) :
    (n ≠ 0 → 10^(T n - 1) ≤ p) ∧ p < 10^(T n) ∧
    ∃ f : ℕ → ℕ, (∀ k ∈ Icc 1 n, ∃ c : ℕ, f k = c^3 ∧ (Nat.digits 10 (f k)).length = k) ∧
      (∑ k ∈ Icc 1 n, f k * 10^(T n - T k)) = p := by
  induction n generalizing p with
  | zero =>
    rw [hz, mem_singleton] at h
    subst p
    refine ⟨by simp, by decide, fun _ => 0, ?_, ?_⟩ <;> simp
  | succ n ih =>
    rw [hp, mem_biUnion] at h
    obtain ⟨q,hq,hh⟩ := h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    have hd := (hr n a).mp ha
    obtain ⟨hl,hu,f,hf,hs⟩ := ih q hq
    refine ⟨?_, ?_, Function.update f (n+1) (a^3), ?_, ?_⟩
    · intro _
      by_cases h0 : n = 0
      · subst n
        exact hd.1.trans (Nat.le_add_left _ _)
      have ht : 1 ≤ T n := by
        have ht := monoT (show 1 ≤ n by omega)
        exact ht
      rw [stepT, show T n + (n+1) - 1 = T n - 1 + (n+1) by omega, pow_add]
      exact (Nat.mul_le_mul_right _ (hl h0)).trans (Nat.le_add_right _ _)
    · rw [stepT, pow_add (10 : ℕ) (T n) (n+1)]
      calc
        _ < (q+1) * 10^(n+1) := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hd.2 _
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr hu)
    · intro k hk
      by_cases hkn : k = n+1
      · subst k
        rw [Function.update_self]
        exact ⟨a, rfl, dig hd⟩
      rw [Function.update_of_ne hkn]
      exact hf k (mem_Icc.mpr (by have := mem_Icc.mp hk; omega))
    · rw [append_eq, Function.update_self, ← hs]
      congr 2
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ n+1 by have := mem_Icc.mp hk; omega)]

lemma roots_many (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (j : ℕ) (hj : 4 ≤ j) :
    20*2^(j-4) ≤ (R j).card ∧
    2*2^(j-4) ≤ ((R j).filter (fun r => r%10 = 3)).card := by
  obtain ⟨a, ha, hb⟩ := root_interval j hj
  have good : ∀ r : ℕ, a ≤ r → r < a + 20*2^(j-4) → r ∈ R j := by
    intro r hl hu
    exact (hr j r).mpr ⟨ha.trans (Nat.pow_le_pow_left hl _),
      ((Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mpr hu).trans_le hb⟩
  constructor
  · rw [← card_range (20 * _)]
    apply card_le_card_of_injOn (fun i => a + i)
    · intro i hi
      have hi' := mem_range.mp hi
      exact good (a+i) (by omega) (by omega)
    · intro i _ k _ h
      exact Nat.add_left_cancel h
  · rw [← card_range (2 * _)]
    apply card_le_card_of_injOn (fun i => 10 * ((a+6)/10 + i) + 3)
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨good (10 * ((a+6)/10 + i) + 3) (by omega) (by omega), by rw [Nat.mul_add_mod]⟩
    · intro i _ k _ h
      dsimp at h
      omega

lemma split_block {j x a : ℕ} (ha : a^3 < 10^(j+1)) :
    (x*10^(j+1)+a^3) / 10^(j+1) = x := by
  rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ha, add_zero]

lemma block_inj {j x y a b : ℕ} (ha : a^3 < 10^(j+1)) (hb : b^3 < 10^(j+1))
    (h : x*10^(j+1)+a^3 = y*10^(j+1)+b^3) : x = y ∧ a = b := by
  have eq := congrArg (fun z => z / 10^(j+1)) h
  rw [split_block ha, split_block hb] at eq
  subst y
  exact ⟨rfl, Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_left_cancel h)⟩

lemma peel (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3)
    (j x : ℕ) (hx : x ∈ P (j+1)) : x / 10^(j+1) ∈ P j := by
  rw [hp, mem_biUnion] at hx
  obtain ⟨p, h, hs⟩ := hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
  rw [split_block ((hr j a).mp ha).2]
  exact h

lemma push_block (R : ℕ → Finset ℕ)
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3)
    {j p a : ℕ} (hx : p ∈ P j) (ha : a ∈ R j) :
    p * 10^(j+1) + a^3 ∈ P (j+1) := by
  rw [hp]
  exact mem_biUnion.mpr ⟨p,hx,mem_image_of_mem _ ha⟩

lemma decode_three (m x : ℕ) :
    x / 10^((m+1)+(m+2)+(m+3)) =
    x / 10^(m+3) / 10^(m+2) / 10^(m+1) := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
    show m+3+((m+2)+(m+1)) = m+1+(m+2)+(m+3) by omega]

-- Keep all but the last three blocks fixed. Choose the last root in
-- residue class 3 mod 10 to force the last digit 7. At seven blocks the
-- lower bound uses 20 * 40 * 8 = 6400 endings, against 8 * 28^2 = 6272.
lemma fiber_card (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3)
    (m : ℕ) (hm : 4 ≤ m) (p : ℕ) (hx : p ∈ P m) :
    8 * (T (m+3))^2 ≤
      (((P (m+3)).filter (fun x => x%10 = 7)).filter
         (fun x => x / 10^((m+1)+(m+2)+(m+3)) = p)).card := by
  let L := (R m ×ˢ R (m+1)) ×ˢ ((R (m+2)).filter (fun c => c%10 = 3))
  have hL : 8 * (T (m+3))^2 ≤ L.card := by
    dsimp only [L]
    rw [card_product, card_product]
    have hb := (roots_many R hr (m+1) (by omega)).1
    have hc := (roots_many R hr (m+2) (by omega)).2
    rw [show m+1-4 = m-4+1 by omega, pow_succ, ← mul_assoc, mul_right_comm 20 _ 2] at hb
    rw [show m+2-4 = m-4+2 by omega, pow_add, ← mul_assoc, mul_right_comm 2 _ (2^2)] at hc
    exact (growth m hm).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (roots_many R hr m hm).1 hb) hc)
  apply hL.trans
  apply card_le_card_of_injOn (fun t =>
    ((p*10^(m+1) + t.1.1^3)*10^(m+2) + t.1.2^3)*10^(m+3) + t.2^3)
  · rintro ⟨⟨a,b⟩,c⟩ ht
    simp only [L, Finset.mem_coe, mem_product, mem_filter] at ht
    obtain ⟨⟨ha,hb⟩,hc,hc3⟩ := ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩, ?_⟩
    · exact push_block R P hp (push_block R P hp (push_block R P hp hx ha) hb) hc
    · change ((_ * 10^(m+2+1) + c^3) % 10 = 7)
      rw [pow_succ (10 : ℕ) (m+2), ← mul_assoc _ _ 10, Nat.add_mod, Nat.mul_mod_left, Nat.pow_mod, hc3]
    · simp only [decode_three, split_block ((hr _ _).mp hc).2, split_block ((hr _ _).mp hb).2,
        split_block ((hr _ _).mp ha).2]
  · rintro ⟨⟨a,b⟩,c⟩ ht ⟨⟨d,e⟩,f⟩ ht' heq
    simp only [L, Finset.mem_coe, mem_product, mem_filter] at ht ht'
    obtain ⟨⟨ha,hb⟩,hc,_⟩ := ht
    obtain ⟨⟨hd,he⟩,hf,_⟩ := ht'
    obtain ⟨h₂,rfl⟩ := block_inj ((hr _ _).mp hc).2 ((hr _ _).mp hf).2 heq
    obtain ⟨h₁,rfl⟩ := block_inj ((hr _ _).mp hb).2 ((hr _ _).mp he).2 h₂
    obtain ⟨_,rfl⟩ := block_inj ((hr _ _).mp ha).2 ((hr _ _).mp hd).2 h₁
    rfl

-- Summing over prefixes, proper powers alone cannot attain the mass
-- forced by the two estimates.
lemma most_mass (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3)
    (hz : P 0 = {0}) (m : ℕ) (hm : 4 ≤ m)
    (hc : ∀ x ∈ (P (m+3)).filter (fun x => x%10 = 7), ¬ x.Prime) :
    let S := (P (m+3)).filter (fun x => x%10 = 7)
    2 * (∑ x ∈ S, vonMangoldt x) ≤ (S.card : ℝ) := by
  intro S
  let W : ℕ := 10^((m+1)+(m+2)+(m+3))
  have hall : ∀ x ∈ S, x / W ∈ P m := by
    intro x hx
    dsimp only [W]
    rw [decode_three]
    exact peel R hr P hp m _ (peel R hr P hp (m+1) _
      (peel R hr P hp (m+2) _ (mem_filter.mp hx).1))
  have hc' : (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
  rw [hc', ← sum_fiberwise_of_maps_to hall, ← sum_fiberwise_of_maps_to hall, mul_sum]
  refine sum_le_sum ?_
  intro p hp'
  let A := S.filter (fun x => x / W = p)
  have hU : (∑ x ∈ A, vonMangoldt x) ≤ 4 * (T (m+3) : ℝ)^2 := by
    apply power_mass A _ W (p*W) _ (fun x hx => hc x (mem_filter.mp hx).1)
    intro x hx
    obtain ⟨hx',hdiv⟩ := mem_filter.mp hx
    obtain ⟨hP,h7⟩ := mem_filter.mp hx'
    obtain ⟨hl,hu,_⟩ := prefix_spec R hr P hp hz _ _ hP
    refine ⟨?_, ?_, ?_, hu, h7⟩
    · rw [← hdiv]
      exact Nat.div_mul_le_self _ _
    · rw [← hdiv]
      exact Nat.lt_div_mul_add (by dsimp [W]; positivity)
    · apply le_trans _ (Nat.pow_le_pow_left (hl (by omega)) 2)
      dsimp only [W]
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by
        rw [mul_comm _ 3]
        exact width_bound m hm)
  have hL : 8 * (T (m+3) : ℝ)^2 ≤ (A.card : ℝ) := by
    exact_mod_cast (show 8 * T (m+3)^2 ≤ A.card from fiber_card R hr P hp m hm p hp')
  change 2 * (∑ x ∈ A, vonMangoldt x) ≤ ∑ _x ∈ A, (1 : ℝ)
  rw [sum_const, nsmul_eq_mul, mul_one]
  linarith

lemma from_tables (R : ℕ → Finset ℕ)
    (hr : ∀ j a : ℕ, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
    (P : ℕ → Finset ℕ)
    (hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3) (hz : P 0 = {0})
    (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 7 ≤ n) :
    ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, ∃ c : ℕ, f k = c ^ 3 ∧
      (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime := by
  obtain ⟨m,hm,rfl⟩ : ∃ m, 4 ≤ m ∧ n = m+3 := ⟨n-3, by omega, by omega⟩
  let S := (P (m+3)).filter (fun x => x%10 = 7)
  have h := detect S (10^(4 + T (m+3)/32))
    (h₁ R P hr hz hp _ hn) (h₂ R P hr hz hp _ hn)
  by_contra hno
  refine (not_le.mpr h) ?_
  apply most_mass R hr P hp hz m hm
  intro x hx hxpr
  obtain ⟨_, _, f, hf, hs⟩ := prefix_spec R hr P hp hz _ x (mem_filter.mp hx).1
  exact hno ⟨f,hf,by rw [hs]; exact hxpr⟩

lemma many_blocks (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 7 ≤ n) :
    ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, ∃ c : ℕ, f k = c ^ 3 ∧
      (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime := by
  let R : ℕ → Finset ℕ := fun j =>
    (range (10^(j+1))).filter (fun a => 10^j ≤ a^3 ∧ a^3 < 10^(j+1))
  let P : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0} (fun j A =>
    A.biUnion fun p => (R j).image fun a => p * 10^(j+1) + a^3)
  have hr : ∀ j a, a ∈ R j ↔ 10^j ≤ a^3 ∧ a^3 < 10^(j+1) := by
    intro j a
    dsimp only [R]
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨mem_range.mpr
      ((Nat.le_self_pow (by decide : 3 ≠ 0) a).trans_lt h.2), h⟩⟩
  have hz : P 0 = {0} := rfl
  have hp : ∀ j, P (j+1) = (P j).biUnion fun p =>
      (R j).image fun a => p * 10^(j+1) + a^3 := fun _ => rfl
  exact from_tables R hr P hp hz h₁ h₂ n hn

-- Explicit certificates handle the remaining lengths through six.
lemma lucas_cert (p : ℕ) (a : ZMod p) (s : List ℕ)
    (hf : s.prod = p-1) (hs : ∀ q ∈ s, Nat.Prime q)
    (h₁ : a^(p-1) = 1) (h₂ : ∀ q ∈ s, a^((p-1)/q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a h₁
  intro q hq hd
  rw [← hf] at hd
  obtain ⟨r,hr,hqr⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).mp hqr
  exact h₂ q (eq.symm ▸ hr)

set_option maxHeartbeats 1200000 in
lemma prime_four : Nat.Prime 8271259261 := by
  apply lucas_cert _ 7 [2,2,3,5,11,157,79823] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h <;> subst q <;> norm_num
  · norm_num
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h <;> subst q <;> norm_num <;> reduce_mod_char <;> decide

set_option maxHeartbeats 1200000 in
lemma prime_five : Nat.Prime 127125100019683 := by
  apply lucas_cert _ 3 [2,3,3,3,19,41,59,10069,5087] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num
  · norm_num
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num <;> reduce_mod_char <;> decide

set_option maxHeartbeats 1200000 in
lemma prime_six : Nat.Prime 127125337591125117649 := by
  apply lucas_cert _ 7 [2,2,2,2,3,3,17,23,181,457,673,2069,19603] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num
  · norm_num
    reduce_mod_char
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num <;> reduce_mod_char <;> decide

lemma by_roots (n : ℕ) (v : List ℕ) (p : ℕ)
    (hv : ∀ k ∈ Icc 1 n, (Nat.digits 10 ((v[k]?.getD 0)^3)).length = k)
    (hs : (∑ k ∈ Icc 1 n, (v[k]?.getD 0)^3 * 10^(T n - T k)) = p)
    (hp : p.Prime) :
    ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, ∃ c : ℕ, f k = c ^ 3 ∧
      (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime := by
  refine ⟨fun k => (v[k]?.getD 0)^3, fun k hk => ⟨_,rfl,hv k hk⟩, ?_⟩
  rw [hs]
  exact hp

lemma small_blocks (n : ℕ) (hn : 2 ≤ n) (hu : n < 7) :
    ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, ∃ c : ℕ, f k = c ^ 3 ∧
      (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime := by
  interval_cases n
  · exact by_roots 2 [0,1,3] 127 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact by_roots 3 [0,1,3,7] 127343 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact by_roots 4 [0,2,3,5,21] 8271259261 (by decide +kernel) (by decide +kernel) prime_four
  · exact by_roots 5 [0,1,3,5,10,27] 127125100019683
      (by decide +kernel) (by decide +kernel) prime_five
  · exact by_roots 6 [0,1,3,5,15,45,49] 127125337591125117649
      (by decide +kernel) (by decide +kernel) prime_six


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215692.main := by
  intro h₁ h₂ n hn
  by_cases h : 7 ≤ n
  · exact many_blocks h₁ h₂ n h
  · exact small_blocks n hn (by omega)

end OMA.R_oeis_a215692_R1
