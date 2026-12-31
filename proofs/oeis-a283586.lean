import OMAStatements.S_oeis_a283586
import Mathlib

-- Problem: A283586: x-axis of Rule 654 from the origin to the right edge, base 2 read in base 10
-- Upstream: open-math-agents statements/oeis-a283586.lean (declaration OMA.S_oeis_a283586.main)
-- Credit: @raghad-dev1 (shorter proof; the first proof on main keeps its credit)

/-!
For `n ≥ 8` the region `n ≤ x - |y| + 11` contains its own past, so one finite comparison of stages
8 and 16 shows that the front moves 8 cells every 8 stages. Behind it the axis, the rows next to it
and a few cells of the rows `y = ±2` near multiples of 8 are frozen: `(x, y)` is ON iff `x + y` is
odd or `y = 0` and `8 ∣ x`. These cells keep each other fixed whatever happens outside.
Hence `a (n + 8) = a n + 11010101 * 10 ^ (n + 1)`.
-/

namespace OMA.A283586
open OMA.S_oeis_a283586 PowerSeries

def L : List ℕ := [1, 1048579, 1099512676359, 0x100003000040000d, 0x10000100003000040001d,
  0x10000300000000030001400035, 0x1000010000700000000120001400071,
  0x100003000040000d000150003a00045000db, 0x10000100003000040000d000150003a00045001db,
  0x1000030000000003000040000d000150003a001450035b,
  0x100001000070000000002000040000d000150013a001450071b,
  0x100003000040000d0000500002000050000d00115003ba0044500dbb,
  0x10000100003000040001d0000500002000050010c00115003ba0044501dab,
  0x100003000000000300014000350001500002001050038e00015003ba01455035ab,
  0x1000010000700000000120001400071000150011200105007ce00015012ba01455071ab,
  0x100003000040000d000150003a00045000db00145003ba0045500d6e0155503aba045550dbab,
  0x10000100003000040000d000150003a00045000db00145003ba0045500d6e0155503aba045551dbab,
  0x1000030000000003000040000d000150003a00045000db00145003ba0045500d6e0155503aba1455535bab,
  0x100001000070000000002000040000d000150003a00045000db00145003ba0045500d6e0155513aba1455571bab]

def b (n : ℕ) (x y : ℤ) : Bool := (L.getD n 0).testBit (x.natAbs + 20 * y.natAbs)

theorem rule : ∀ c l r d u : Bool,
    Nat.testBit 654 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) =
      bif c then (l ^^ r ^^ d ^^ u) || (l && r && d && u) || !(l || r || d || u)
      else (l ^^ r ^^ d ^^ u) && !(l && r || d && u) := by decide

theorem cs (n : ℕ) (x y : ℤ) : cell 654 (n + 1) x y = Nat.testBit 654 ((cell 654 n x y).toNat +
    2 * ((cell 654 n (x + 1) y).toNat + (cell 654 n (x - 1) y).toNat +
      (cell 654 n x (y + 1)).toNat + (cell 654 n x (y - 1)).toNat)) := rfl

theorem cone (n : ℕ) : ∀ x y : ℤ, n < x.natAbs + y.natAbs → cell 654 n x y = false := by
  induction n with
  | zero => intro x y h; simp only [cell, decide_eq_false_iff_not]; omega
  | succ n ih => intro x y h; rw [cs, ih, ih, ih, ih, ih] <;> first | rfl | omega

theorem symm (n : ℕ) : ∀ x y, cell 654 n (-x) y = cell 654 n x y := by
  induction n with
  | zero => simp [cell]
  | succ n ih =>
    intro x y
    rw [cs, cs, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, ih, ih, ih, ih, ih,
      Nat.add_comm (cell 654 n (x - 1) y).toNat]

theorem chk : (∀ x ∈ Finset.Icc (-19 : ℤ) 19, ∀ y ∈ Finset.Icc (-19 : ℤ) 19,
    cell 654 0 x y = b 0 x y) ∧
    ∀ n < 18, ∀ x ∈ Finset.Icc (-19 : ℤ) 19, ∀ y ∈ Finset.Icc (-19 : ℤ) 19,
    b (n + 1) x y = if x.natAbs < 19 ∧ y.natAbs < 19 then Nat.testBit 654 ((b n x y).toNat +
      2 * ((b n (x + 1) y).toNat + (b n (x - 1) y).toNat + (b n x (y + 1)).toNat +
        (b n x (y - 1)).toNat)) else false := by
  decide +kernel

theorem tab (n : ℕ) (hn : n ≤ 18) : ∀ x ∈ Finset.Icc (-19 : ℤ) 19, ∀ y ∈ Finset.Icc (-19 : ℤ) 19,
    cell 654 n x y = b n x y := by
  induction n with
  | zero => exact chk.1
  | succ n ih =>
    intro x hx y hy
    rw [chk.2 n (by omega) x hx y hy]
    rw [Finset.mem_Icc] at hx hy
    split_ifs with h
    · have ih := ih (by omega)
      rw [cs, ih, ih, ih, ih, ih] <;> rw [Finset.mem_Icc] <;> omega
    · exact cone _ _ _ (by omega)

theorem front (n : ℕ) (hn : 8 ≤ n) : ∀ x y : ℤ, n ≤ x - y.natAbs + 11 →
    cell 654 (n + 8) (x + 8) y = cell 654 n x y := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∀ x ∈ Finset.Icc (-3 : ℤ) 8, ∀ y ∈ Finset.Icc (-11 : ℤ) 11, 8 ≤ x - y.natAbs + 11 →
      b 16 (x + 8) y = b 8 x y := by decide +kernel
    intro x y h
    by_cases hx : x ≤ 8
    · rw [tab 16 (by simp), tab 8 (by simp), this _ _ _ _ (by omega)] <;>
        rw [Finset.mem_Icc] <;> omega
    · rw [cone, cone] <;> omega
  | succ n _ ih =>
    intro x y h
    rw [show n + 1 + 8 = n + 8 + 1 by ring, cs (n + 8), cs n, show x + 8 + 1 = x + 1 + 8 by ring,
      show x + 8 - 1 = x - 1 + 8 by ring, ih, ih, ih, ih, ih] <;> omega

/-- The frozen cells: where they are, and which are ON. -/
def K (x y : ℤ) : Prop := y.natAbs ≤ 1 ∨ y.natAbs = 2 ∧ (x + 2) % 8 ≤ 4

theorem keep (n : ℕ) (x y : ℤ) (h : x - y.natAbs + 11 ≤ n) (k : K x y) (S : ∀ u v : ℤ,
    x ≤ u + 1 → u - v.natAbs + 10 ≤ n → K u v →
      cell 654 n u v = decide ((u + v) % 2 = 1 ∨ v = 0 ∧ u % 8 = 0)) :
    cell 654 (n + 1) x y = decide ((x + y) % 2 = 1 ∨ y = 0 ∧ x % 8 = 0) := by
  unfold K at *
  have T : ∀ u v : ℤ, x ≤ u + 1 → u - v.natAbs + 10 ≤ n →
      (v.natAbs ≤ 1 ∨ v.natAbs = 2 ∧ (u + 2) % 8 ≤ 4) →
      ((u + v) % 2 = 1 ∨ v = 0 ∧ u % 8 = 0) → cell 654 n u v = true := fun u v a c d e => by
    rw [S u v a c d, decide_eq_true e]
  have F : ∀ u v : ℤ, x ≤ u + 1 → u - v.natAbs + 10 ≤ n →
      (v.natAbs ≤ 1 ∨ v.natAbs = 2 ∧ (u + 2) % 8 ≤ 4) →
      ((u + v) % 2 = 0 ∧ (v = 0 → u % 8 ≠ 0)) → cell 654 n u v = false := fun u v a c d e => by
    rw [S u v a c d, decide_eq_false (by omega)]
  clear S
  rw [cs, rule]
  have hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2 := by omega
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 7 ∨ x % 8 = 2 ∨ x % 8 = 6 ∨ x % 8 = 4 ∨
    x % 8 = 3 ∨ x % 8 = 5 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    first
    | (exfalso; omega)
    | (first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
       simp (disch := omega) [T, F] <;> grind only)

theorem pat (n : ℕ) : ∀ x y : ℤ, (x.natAbs : ℤ) - y.natAbs + 10 ≤ n → K x y →
    cell 654 n x y = decide ((x + y) % 2 = 1 ∨ y = 0 ∧ x % 8 = 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y h k
    wlog hx : 0 ≤ x generalizing x
    · rw [← symm, this (-x) (by omega) (by unfold K at *; omega) (by omega)]
      congr 1
      rw [eq_iff_iff]
      omega
    by_cases hn : n ≤ 18
    · have : ∀ n : ℕ, n < 19 → ∀ x ∈ Finset.Icc (0 : ℤ) 10, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
        x - y.natAbs + 10 ≤ n → (y.natAbs ≤ 1 ∨ y.natAbs = 2 ∧ (x + 2) % 8 ≤ 4) →
        b n x y = decide ((x + y) % 2 = 1 ∨ y = 0 ∧ x % 8 = 0) := by decide +kernel
      unfold K at k
      rw [tab n hn, this n (by omega) x _ y _ (by omega) k] <;> rw [Finset.mem_Icc] <;> omega
    by_cases h' : n ≤ x - y.natAbs + 11
    · have := front (n - 8) (by omega) (x - 8) y (by omega)
      rw [Nat.sub_add_cancel (by omega), sub_add_cancel] at this
      unfold K at *
      rw [this, ih (n - 8) (by omega) _ _ (by omega) (by omega)]
      congr 1
      rw [eq_iff_iff]
      omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact keep n x y (by omega) k fun u v a c d => ih n (by omega) u v (by omega) d

theorem rec8 (n : ℕ) (hn : 9 ≤ n) : a (n + 8) = a n + 11010101 * 10 ^ (n + 1) := by
  have h : ∀ i ∈ Finset.range (n + 1),
      (if cell 654 (n + 8) (8 + i : ℕ) 0 then (10 : ℤ) ^ (n + 8 - (8 + i)) else 0) =
        if cell 654 n i 0 then 10 ^ (n - i) else 0 := by
    intro i hi
    rw [show n + 8 - (8 + i) = n - i by omega, show ((8 + i : ℕ) : ℤ) = i + 8 by push_cast; ring]
    by_cases h : n ≤ i + 11
    · rw [front n (by omega) _ _ (by omega)]
    · rw [pat _ _ _ (by omega) (.inl (by simp)), pat _ _ _ (by omega) (.inl (by simp))]
      simp only [decide_eq_true_eq]
      refine if_congr ?_ rfl rfl
      grind
  have p : ∀ i ∈ Finset.range 8, (if cell 654 (n + 8) i 0 then (10 : ℤ) ^ (n + 8 - i) else 0) =
      (if i % 2 = 1 ∨ i = 0 then 10 ^ (7 - i) else 0) * 10 ^ (n + 1) := fun i hi => by
    rw [Finset.mem_range] at hi
    rw [pat _ _ _ (by omega) (.inl (by simp)), ite_mul, zero_mul, ← pow_add,
      show 7 - i + (n + 1) = n + 8 - i by omega]
    simp only [decide_eq_true_eq]
    refine if_congr ?_ rfl rfl
    grind
  rw [a, show n + 8 + 1 = 8 + (n + 1) by ring, Finset.sum_range_add, Finset.sum_congr rfl h,
    Finset.sum_congr rfl p, ← Finset.sum_mul, add_comm]
  rfl

theorem vals (n : ℕ) (hn : n ≤ 17) : a n = ([1, 11, 111, 1011, 10111, 101011, 1000111, 11011011, 110110111, 
    1101101011, 11011000111, 110111011011, 1101010110111, 11010101101011, 
    110101011000111, 1101010111011011, 11010101110110111, 110101011101101011] : List ℤ).getD n 0 := by
  have : a n = ∑ k ∈ Finset.range (n + 1), if b n k 0 then (10 : ℤ) ^ (n - k) else 0 :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      rw [tab n (by omega)] <;> rw [Finset.mem_Icc] <;> omega
  rw [this]
  interval_cases n <;> decide +kernel

theorem rec9 (n : ℕ) (hn : 13 ≤ n) : a n = 10 * a (n - 1) + a (n - 8) - 10 * a (n - 9) := by
  by_cases h : n ≤ 17
  · interval_cases n <;> simp [vals]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 9 ≤ n by omega)
    have h1 := rec8 m (by omega)
    have h2 := rec8 (m + 1) (by omega)
    rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 8 = m + 1 by omega, Nat.add_sub_cancel,
      show m + 9 = m + 1 + 8 by ring, h1, h2]
    ring

end OMA.A283586

theorem OMA.solution : type_of% @OMA.S_oeis_a283586.main := by
  have r : ∀ n : ℕ, 13 ≤ n → _ := fun n hn => congrArg (Int.cast (R := ℚ)) (OMA.A283586.rec9 n hn)
  push_cast at r
  refine ⟨?_, r⟩
  open PowerSeries OMA.S_oeis_a283586 in
  rw [show ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2) * (1 + X ^ 4) : ℚ⟦X⟧) =
      1 - C 10 * X ^ 1 - X ^ 8 + C 10 * X ^ 9 by simp only [map_ofNat]; ring,
    show (1 + X + X ^ 2 - 99 * X ^ 3 + X ^ 4 - 99 * X ^ 5 - 9999 * X ^ 6 + 1009901 * X ^ 7
      - 100 * X ^ 9 - 10000 * X ^ 10 + 1010000 * X ^ 11 - 100000000 * X ^ 12 : ℚ⟦X⟧) =
      1 + X ^ 1 + X ^ 2 - X ^ 3 * C 99 + X ^ 4 - X ^ 5 * C 99 - X ^ 6 * C 9999 + X ^ 7 * C 1009901
      - X ^ 9 * C 100 - X ^ 10 * C 10000 + X ^ 11 * C 1010000 - X ^ 12 * C 100000000 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (PowerSeries.C _), map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : 13 ≤ n
  · simp only [show 1 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, if_true, r n h]
    repeat rw [if_neg (by omega)]
    ring
  · interval_cases n <;> norm_num [OMA.A283586.vals]
