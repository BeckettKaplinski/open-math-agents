import OMAReductions.R_oeis_a291191_R1
import Mathlib

/-!
# Reduction oeis-a291191.R1.H1.R1: positivity and the list of 
` with `a n = 1`

Step `oeis-a291191.R1.H1` joins two independent claims of Sun about A291191: the count `a n` is
positive for every 
 > 0`, and `a n = 1` holds exactly for the fifteen listed 
`. The second claim
is an equivalence, and its backward direction is a finite computation, proved below as
`listed_one`: for each listed 
` every representation of `2n + 1` with `x ≤ y`, `z ≤ w`,
`x + y < z + w` has all coordinates below `⌊√(2n+1)⌋ + 1`, the candidates are enumerated by the
kernel, and exactly one of the values `2^(x+y) + 2^(z+w) + 1` (all at most `524305`) is prime.

What remains are two strictly weaker open claims:
* `H1`: positivity, `0 < a n` for every 
 > 0`;
* `H2`: `a n = 1` forces 
` into the list (no further 
` with a unique representation).
-/

namespace OMA.R_oeis_a291191_R1_H1_R1

open OMA.S_oeis_a291191 Finset

/-- Positivity of the count. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 0 < a n

/-- A unique representation only occurs at the fifteen listed 
`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → a n = 1 →
  n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)

lemma coord_lt {c n B : ℕ} (hc : c ^ 2 ≤ 2 * n + 1) (hB : 2 * n + 1 < B ^ 2) :
    c < B ∧ c < 2 * n + 2 := by
  have h := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) c
  refine ⟨?_, by omega⟩
  by_contra hcon
  have : B ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Any box containing all coordinates gives the same count. -/
lemma a_eq (n B : ℕ) (hB : 2 * n + 1 < B ^ 2) :
    a n = (((range B ×ˢ range B ×ˢ range B ×ˢ range B).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 2 * n + 1 ∧
        q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ q.1 + q.2.1 < q.2.2.1 + q.2.2.2)).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => (2 ^ (q.1 + q.2.1) + 2 ^ (q.2.2.1 + q.2.2.2) + 1).Prime)).card := by
  unfold a
  rw [Finset.filter_filter]
  congr 1
  ext ⟨x, y, z, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, hs, h1, h2, h3, hp⟩
    refine ⟨⟨(coord_lt (by omega) hB).1, (coord_lt (by omega) hB).1,
      (coord_lt (by omega) hB).1, (coord_lt (by omega) hB).1⟩, ⟨hs, h1, h2, h3⟩, hp⟩
  · rintro ⟨-, ⟨hs, h1, h2, h3⟩, hp⟩
    refine ⟨⟨(coord_lt (by omega) hB).2, (coord_lt (by omega) hB).2,
      (coord_lt (by omega) hB).2, (coord_lt (by omega) hB).2⟩, hs, h1, h2, h3, hp⟩

lemma one_of (n B : ℕ) (hB : 2 * n + 1 < B ^ 2) (L : Finset (ℕ × ℕ × ℕ × ℕ))
    (hL : (range B ×ˢ range B ×ˢ range B ×ˢ range B).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 2 * n + 1 ∧
        q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ q.1 + q.2.1 < q.2.2.1 + q.2.2.2) = L)
    (hc : (L.filter (fun q : ℕ × ℕ × ℕ × ℕ => (2 ^ (q.1 + q.2.1) + 2 ^ (q.2.2.1 + q.2.2.2) + 1).Prime)).card = 1) :
    a n = 1 := by
  rw [a_eq n B hB, hL, hc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_1 : a 1 = 1 :=
  one_of 1 2 (by norm_num) {(0, 1, 1, 1)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_2 : a 2 = 1 :=
  one_of 2 3 (by norm_num) {(0, 0, 1, 2), (0, 1, 0, 2)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_3 : a 3 = 1 :=
  one_of 3 3 (by norm_num) {(1, 1, 1, 2)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_6 : a 6 = 1 :=
  one_of 6 4 (by norm_num) {(0, 0, 2, 3), (0, 2, 0, 3), (1, 2, 2, 2)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_7 : a 7 = 1 :=
  one_of 7 4 (by norm_num) {(1, 1, 2, 3), (1, 2, 1, 3)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_11 : a 11 = 1 :=
  one_of 11 5 (by norm_num) {(1, 2, 3, 3), (1, 3, 2, 3)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_12 : a 12 = 1 :=
  one_of 12 6 (by norm_num) {(0, 0, 0, 5), (0, 0, 3, 4), (0, 3, 0, 4), (1, 2, 2, 4), (2, 2, 1, 4)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_16 : a 16 = 1 :=
  one_of 16 6 (by norm_num) {(0, 1, 4, 4), (0, 2, 2, 5), (0, 4, 1, 4), (2, 2, 0, 5), (2, 2, 3, 4), (2, 3, 2, 4)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_19 : a 19 = 1 :=
  one_of 19 7 (by norm_num) {(1, 1, 1, 6), (1, 2, 3, 5), (1, 3, 2, 5), (2, 3, 1, 5)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_20 : a 20 = 1 :=
  one_of 20 7 (by norm_num) {(0, 0, 4, 5), (0, 1, 2, 6), (0, 2, 1, 6), (0, 3, 4, 4), (0, 4, 0, 5), (0, 4, 3, 4), (1, 2, 0, 6)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_23 : a 23 = 1 :=
  one_of 23 7 (by norm_num) {(1, 1, 3, 6), (1, 3, 1, 6), (2, 3, 3, 5), (3, 3, 2, 5)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_26 : a 26 = 1 :=
  one_of 26 8 (by norm_num) {(0, 0, 2, 7), (0, 1, 4, 6), (0, 2, 0, 7), (0, 4, 1, 6), (1, 4, 0, 6), (2, 2, 3, 6), (2, 3, 2, 6)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_63 : a 63 = 1 :=
  one_of 63 12 (by norm_num) {(1, 1, 2, 11), (1, 1, 5, 10), (1, 2, 1, 11), (1, 3, 6, 9), (1, 5, 1, 10), (1, 6, 3, 9), (2, 5, 7, 7), (2, 7, 5, 7), (3, 3, 3, 10), (3, 6, 1, 9)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_75 : a 75 = 1 :=
  one_of 75 13 (by norm_num) {(1, 1, 7, 10), (1, 2, 5, 11), (1, 5, 2, 11), (1, 5, 5, 10), (1, 7, 1, 10), (2, 5, 1, 11), (2, 7, 7, 7), (3, 5, 6, 9), (3, 6, 5, 9), (5, 5, 1, 10), (5, 6, 3, 9)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_98 : a 98 = 1 :=
  one_of 98 15 (by norm_num) {(0, 0, 1, 14), (0, 1, 0, 14), (0, 2, 7, 12), (0, 4, 9, 10), (0, 7, 2, 12), (0, 9, 4, 10), (0, 10, 4, 9), (1, 4, 6, 12), (1, 6, 4, 12), (2, 6, 6, 11), (2, 7, 0, 12), (4, 6, 1, 12), (4, 6, 8, 9), (4, 8, 6, 9), (4, 9, 6, 8), (5, 6, 6, 10), (6, 6, 2, 11), (6, 6, 5, 10)} (by decide) (by norm_num [Finset.filter_insert, Finset.filter_singleton])



theorem listed_one : ∀ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ), a n = 1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_1, one_2, one_3, one_6, one_7, one_11, one_12, one_16, one_19, one_20, one_23, one_26,
    one_63, one_75, one_98]

theorem main : H1 → H2 → OMA.R_oeis_a291191_R1.H1 :=
  fun h1 h2 => ⟨h1, fun n hn => ⟨h2 n hn, listed_one n⟩⟩

end OMA.R_oeis_a291191_R1_H1_R1
