import OMAReductions.R_oeis_a100380_c2_R1
import Mathlib

/-!
Threshold split of `oeis-a100380-c2.R1.H2` at `q = 3000`.

`H1` is the finite range `q ≤ 3000`, proved below as `H1_holds`. The first eight primes are pinned
down through `Nat.nth_count` (`n0`–`n7`), which evaluates the primorials `P0`–`P8`; every odd
prime `q ≤ 3000` then gets an explicit prime `q + P_k` or `P_k - q`. `H2` is the open range `q > 3000`.
-/

namespace OMA.R_oeis_a100380_c2_R1_H2_R1

open OMA.S_oeis_a100380_c2

private theorem np (i v : ℕ) (hv : v.Prime) (hc : Nat.count Nat.Prime v = i) :
    Nat.nth Nat.Prime i = v := by
  rw [← hc]
  exact Nat.nth_count hv

private theorem n0 : Nat.nth Nat.Prime 0 = 2 := np 0 2 (by norm_num) (by decide)
private theorem n1 : Nat.nth Nat.Prime 1 = 3 := np 1 3 (by norm_num) (by decide)
private theorem n2 : Nat.nth Nat.Prime 2 = 5 := np 2 5 (by norm_num) (by decide)
private theorem n3 : Nat.nth Nat.Prime 3 = 7 := np 3 7 (by norm_num) (by decide)
private theorem n4 : Nat.nth Nat.Prime 4 = 11 := np 4 11 (by norm_num) (by decide)
private theorem n5 : Nat.nth Nat.Prime 5 = 13 := np 5 13 (by norm_num) (by decide)
private theorem n6 : Nat.nth Nat.Prime 6 = 17 := np 6 17 (by norm_num) (by decide)
private theorem n7 : Nat.nth Nat.Prime 7 = 19 := np 7 19 (by norm_num) (by decide)

private theorem P0 : primePrimorial 0 = 1 := by
  simp only [primePrimorial, Finset.prod_range_zero]
private theorem P1 : primePrimorial 1 = 2 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0]
  norm_num
private theorem P2 : primePrimorial 2 = 6 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1]
  norm_num
private theorem P3 : primePrimorial 3 = 30 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2]
  norm_num
private theorem P4 : primePrimorial 4 = 210 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2, n3]
  norm_num
private theorem P5 : primePrimorial 5 = 2310 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2, n3, n4]
  norm_num
private theorem P6 : primePrimorial 6 = 30030 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2, n3, n4, n5]
  norm_num
private theorem P7 : primePrimorial 7 = 510510 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2, n3, n4, n5, n6]
  norm_num
private theorem P8 : primePrimorial 8 = 9699690 := by
  simp only [primePrimorial, Finset.prod_range_succ, Finset.prod_range_zero, n0, n1, n2, n3, n4, n5, n6, n7]
  norm_num

private theorem blk_3 (q : ℕ) (hlo : 3 ≤ q) (hhi : q ≤ 52) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨1, 5, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨1, 7, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 13, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 13, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 19, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 19, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 11, by norm_num, Or.inr (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 29, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 31, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 37, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 43, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 43, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 73, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 53, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_53 (q : ℕ) (hlo : 53 ≤ q) (hhi : q ≤ 102) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 59, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 61, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 67, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 73, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 73, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 79, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 109, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 89, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 2399, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 103, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 103, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem blk_103 (q : ℕ) (hlo : 103 ≤ q) (hhi : q ≤ 152) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 109, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 109, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 139, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 97, by norm_num, Or.inr (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 157, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 137, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 139, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 349, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 151, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 157, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_153 (q : ℕ) (hlo : 153 ≤ q) (hhi : q ≤ 202) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 163, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 193, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 173, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 179, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 181, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 211, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 193, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 199, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 199, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 229, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_203 (q : ℕ) (hlo : 203 ≤ q) (hhi : q ≤ 252) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 241, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 229, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 229, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 439, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 239, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 241, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 271, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 257, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_253 (q : ℕ) (hlo : 253 ≤ q) (hhi : q ≤ 302) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 263, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 269, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 271, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 277, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 283, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 283, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 313, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 503, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_303 (q : ℕ) (hlo : 303 ≤ q) (hhi : q ≤ 352) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 313, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 313, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 523, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 347, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 337, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 367, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 349, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 379, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_353 (q : ℕ) (hlo : 353 ≤ q) (hhi : q ≤ 402) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 359, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 389, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 373, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 379, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 409, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 389, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 419, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 607, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 431, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)

private theorem blk_403 (q : ℕ) (hlo : 403 ≤ q) (hhi : q ≤ 452) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 439, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 421, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 631, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 433, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 439, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 2749, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 449, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 479, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_453 (q : ℕ) (hlo : 453 ≤ q) (hhi : q ≤ 502) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 463, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 463, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 673, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 677, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 509, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 2797, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 521, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 709, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_503 (q : ℕ) (hlo : 503 ≤ q) (hhi : q ≤ 552) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 509, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 719, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 523, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 733, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 547, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 577, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_553 (q : ℕ) (hlo : 553 ≤ q) (hhi : q ≤ 602) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 563, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 569, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 571, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 577, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 607, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 593, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 599, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 601, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 607, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_603 (q : ℕ) (hlo : 603 ≤ q) (hhi : q ≤ 652) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 613, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 619, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 619, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 829, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 661, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 643, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 673, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 653, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_653 (q : ℕ) (hlo : 653 ≤ q) (hhi : q ≤ 702) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 659, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 661, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 691, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 883, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 683, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 1627, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3001, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 911, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)

private theorem blk_703 (q : ℕ) (hlo : 703 ≤ q) (hhi : q ≤ 752) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 739, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 929, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 733, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 739, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 769, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 773, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 757, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_753 (q : ℕ) (hlo : 753 ≤ q) (hhi : q ≤ 802) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 787, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 971, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3079, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 983, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 997, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 827, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_803 (q : ℕ) (hlo : 803 ≤ q) (hhi : q ≤ 852) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 811, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1021, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 823, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 829, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 829, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 859, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1049, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_853 (q : ℕ) (hlo : 853 ≤ q) (hhi : q ≤ 902) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 859, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 859, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1069, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 1447, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 883, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 883, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1093, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1097, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_903 (q : ℕ) (hlo : 903 ≤ q) (hhi : q ≤ 952) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 937, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 941, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1129, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 1381, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 967, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 947, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 953, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_953 (q : ℕ) (hlo : 953 ≤ q) (hhi : q ≤ 1002) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨3, 983, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 997, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 977, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 983, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1013, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 997, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3307, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1003 (q : ℕ) (hlo : 1003 ≤ q) (hhi : q ≤ 1052) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1039, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1019, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1021, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 1051, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1033, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1039, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1069, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1051, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨5, 3361, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)

private theorem blk_1053 (q : ℕ) (hlo : 1053 ≤ q) (hhi : q ≤ 1102) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1063, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1069, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1279, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1093, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1093, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 1123, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1103, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1103 (q : ℕ) (hlo : 1103 ≤ q) (hhi : q ≤ 1152) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 1109, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1319, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1123, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1129, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 1181, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1153, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem blk_1153 (q : ℕ) (hlo : 1153 ≤ q) (hhi : q ≤ 1202) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨5, 3463, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1193, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1201, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1187, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1193, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1223, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1231, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)

private theorem blk_1203 (q : ℕ) (hlo : 1203 ≤ q) (hhi : q ≤ 1252) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1423, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1223, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1229, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1231, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1237, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1447, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1279, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1253 (q : ℕ) (hlo : 1253 ≤ q) (hhi : q ≤ 1302) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1289, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1279, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1489, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1289, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1291, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1297, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1303, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1303, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem blk_1303 (q : ℕ) (hlo : 1303 ≤ q) (hhi : q ≤ 1352) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨5, 3613, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3617, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1321, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1327, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3637, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1353 (q : ℕ) (hlo : 1353 ≤ q) (hhi : q ≤ 1402) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1367, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1373, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1583, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 3691, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1429, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1403 (q : ℕ) (hlo : 1403 ≤ q) (hhi : q ≤ 1452) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1439, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1429, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1429, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 1459, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1439, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨6, 31469, by norm_num, Or.inl (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1453, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1453, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem blk_1453 (q : ℕ) (hlo : 1453 ≤ q) (hhi : q ≤ 1502) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 1459, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1489, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 839, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1483, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1489, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1489, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1699, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1499, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1709, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1503 (q : ℕ) (hlo : 1503 ≤ q) (hhi : q ≤ 1552) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1721, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1553, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 1741, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1549, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1579, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1553 (q : ℕ) (hlo : 1553 ≤ q) (hhi : q ≤ 1602) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 1559, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 751, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1597, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1601, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1609, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1613, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1627, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1607, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_1603 (q : ℕ) (hlo : 1603 ≤ q) (hhi : q ≤ 1652) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1609, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨5, 3919, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1619, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1621, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1627, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1657, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1667, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1653 (q : ℕ) (hlo : 1653 ≤ q) (hhi : q ≤ 1702) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1663, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1669, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1669, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 1699, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1699, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1699, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨6, 31729, by norm_num, Or.inl (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1703 (q : ℕ) (hlo : 1703 ≤ q) (hhi : q ≤ 1752) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4019, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1723, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 1753, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 577, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1747, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1753, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1753 (q : ℕ) (hlo : 1753 ≤ q) (hhi : q ≤ 1802) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 1759, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1789, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1783, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1789, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1789, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 1999, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1831, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)

private theorem blk_1803 (q : ℕ) (hlo : 1803 ≤ q) (hhi : q ≤ 1852) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 499, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4133, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1861, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 1877, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_1853 (q : ℕ) (hlo : 1853 ≤ q) (hhi : q ≤ 1902) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1867, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1873, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1873, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 1879, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1879, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 2089, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2099, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1907, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_1903 (q : ℕ) (hlo : 1903 ≤ q) (hhi : q ≤ 1952) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1913, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 397, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1933, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 2143, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1951, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 2161, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)

private theorem blk_1953 (q : ℕ) (hlo : 1953 ≤ q) (hhi : q ≤ 2002) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1979, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4289, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1993, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 1999, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 1999, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2029, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2003 (q : ℕ) (hlo : 2003 ≤ q) (hhi : q ≤ 2052) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨4, 2213, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2017, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4327, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2029, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 2239, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2069, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2053 (q : ℕ) (hlo : 2053 ≤ q) (hhi : q ≤ 2102) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨3, 2083, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2069, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2099, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2083, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2089, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2089, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨6, 32119, by norm_num, Or.inl (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2129, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2103 (q : ℕ) (hlo : 2103 ≤ q) (hhi : q ≤ 2152) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2113, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2143, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2131, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2137, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2143, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2143, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨5, 167, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2153 (q : ℕ) (hlo : 2153 ≤ q) (hhi : q ≤ 2202) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨5, 4463, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2371, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2389, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2203 (q : ℕ) (hlo : 2203 ≤ q) (hhi : q ≤ 2252) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨5, 4513, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2213, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2243, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2251, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2239, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2269, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2273, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2281, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)

private theorem blk_2253 (q : ℕ) (hlo : 2253 ≤ q) (hhi : q ≤ 2302) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2269, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨5, 41, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4583, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2287, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2293, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2503, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 13, by norm_num, Or.inr (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2303 (q : ℕ) (hlo : 2303 ≤ q) (hhi : q ≤ 2352) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2311, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2341, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2339, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2341, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2347, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2377, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2357, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_2353 (q : ℕ) (hlo : 2353 ≤ q) (hhi : q ≤ 2402) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨6, 27673, by norm_num, Or.inr (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2377, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2383, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2383, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2389, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨7, 512899, by norm_num, Or.inl (by rw [P7])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2399, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2609, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2403 (q : ℕ) (hlo : 2403 ≤ q) (hhi : q ≤ 2452) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2417, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2423, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2633, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2467, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2447, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2477, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2453 (q : ℕ) (hlo : 2453 ≤ q) (hhi : q ≤ 2502) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨8, 9702149, by norm_num, Or.inl (by rw [P8])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2473, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2503, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2687, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2503 (q : ℕ) (hlo : 2503 ≤ q) (hhi : q ≤ 2552) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨4, 2713, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2551, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2741, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2749, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2549, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2551, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2557, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_2553 (q : ℕ) (hlo : 2553 ≤ q) (hhi : q ≤ 2602) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2767, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2609, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2593, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨4, 2803, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2603 (q : ℕ) (hlo : 2603 ≤ q) (hhi : q ≤ 2652) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨4, 2819, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2647, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 4931, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2663, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2677, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2653 (q : ℕ) (hlo : 2653 ≤ q) (hhi : q ≤ 2702) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2659, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2689, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2693, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2677, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2683, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2689, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2689, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 2719, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2699, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2729, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2703 (q : ℕ) (hlo : 2703 ≤ q) (hhi : q ≤ 2752) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2713, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2713, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2719, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2749, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2731, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨6, 27299, by norm_num, Or.inr (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5051, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5059, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2753 (q : ℕ) (hlo : 2753 ≤ q) (hhi : q ≤ 2802) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨4, 2963, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2797, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5087, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2791, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2797, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2803, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2803, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem blk_2803 (q : ℕ) (hlo : 2803 ≤ q) (hhi : q ≤ 2852) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨3, 2833, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨6, 27211, by norm_num, Or.inr (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨6, 27197, by norm_num, Or.inr (by rw [P6])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2843, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5153, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2857, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)

private theorem blk_2853 (q : ℕ) (hlo : 2853 ≤ q) (hhi : q ≤ 2902) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2887, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5171, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2909, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2917, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2903, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2903 (q : ℕ) (hlo : 2903 ≤ q) (hhi : q ≤ 2952) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨2, 2909, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2939, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨5, 5227, by norm_num, Or.inl (by rw [P5])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2957, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨3, 2969, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)

private theorem blk_2953 (q : ℕ) (hlo : 2953 ≤ q) (hhi : q ≤ 3000) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  interval_cases q
  · exact ⟨4, 3163, by norm_num, Or.inl (by rw [P4])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2963, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨2, 2969, by norm_num, Or.inl (by rw [P2])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 2971, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3001, by norm_num, Or.inl (by rw [P3])⟩
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd ho (by decide)
  · exact ⟨1, 3001, by norm_num, Or.inl (by rw [P1])⟩
  · exact absurd ho (by decide)

private theorem grp_3 (q : ℕ) (hlo : 3 ≤ q) (hhi : q ≤ 1002) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  rcases Nat.lt_or_ge q 53 with g52 | g52
  · exact blk_3 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 103 with g102 | g102
  · exact blk_53 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 153 with g152 | g152
  · exact blk_103 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 203 with g202 | g202
  · exact blk_153 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 253 with g252 | g252
  · exact blk_203 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 303 with g302 | g302
  · exact blk_253 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 353 with g352 | g352
  · exact blk_303 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 403 with g402 | g402
  · exact blk_353 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 453 with g452 | g452
  · exact blk_403 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 503 with g502 | g502
  · exact blk_453 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 553 with g552 | g552
  · exact blk_503 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 603 with g602 | g602
  · exact blk_553 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 653 with g652 | g652
  · exact blk_603 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 703 with g702 | g702
  · exact blk_653 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 753 with g752 | g752
  · exact blk_703 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 803 with g802 | g802
  · exact blk_753 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 853 with g852 | g852
  · exact blk_803 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 903 with g902 | g902
  · exact blk_853 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 953 with g952 | g952
  · exact blk_903 q (by omega) (by omega) ho hp
  exact blk_953 q (by omega) (by omega) ho hp

private theorem grp_1003 (q : ℕ) (hlo : 1003 ≤ q) (hhi : q ≤ 2002) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  rcases Nat.lt_or_ge q 1053 with g1052 | g1052
  · exact blk_1003 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1103 with g1102 | g1102
  · exact blk_1053 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1153 with g1152 | g1152
  · exact blk_1103 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1203 with g1202 | g1202
  · exact blk_1153 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1253 with g1252 | g1252
  · exact blk_1203 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1303 with g1302 | g1302
  · exact blk_1253 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1353 with g1352 | g1352
  · exact blk_1303 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1403 with g1402 | g1402
  · exact blk_1353 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1453 with g1452 | g1452
  · exact blk_1403 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1503 with g1502 | g1502
  · exact blk_1453 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1553 with g1552 | g1552
  · exact blk_1503 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1603 with g1602 | g1602
  · exact blk_1553 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1653 with g1652 | g1652
  · exact blk_1603 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1703 with g1702 | g1702
  · exact blk_1653 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1753 with g1752 | g1752
  · exact blk_1703 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1803 with g1802 | g1802
  · exact blk_1753 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1853 with g1852 | g1852
  · exact blk_1803 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1903 with g1902 | g1902
  · exact blk_1853 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 1953 with g1952 | g1952
  · exact blk_1903 q (by omega) (by omega) ho hp
  exact blk_1953 q (by omega) (by omega) ho hp

private theorem grp_2003 (q : ℕ) (hlo : 2003 ≤ q) (hhi : q ≤ 3000) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  rcases Nat.lt_or_ge q 2053 with g2052 | g2052
  · exact blk_2003 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2103 with g2102 | g2102
  · exact blk_2053 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2153 with g2152 | g2152
  · exact blk_2103 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2203 with g2202 | g2202
  · exact blk_2153 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2253 with g2252 | g2252
  · exact blk_2203 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2303 with g2302 | g2302
  · exact blk_2253 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2353 with g2352 | g2352
  · exact blk_2303 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2403 with g2402 | g2402
  · exact blk_2353 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2453 with g2452 | g2452
  · exact blk_2403 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2503 with g2502 | g2502
  · exact blk_2453 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2553 with g2552 | g2552
  · exact blk_2503 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2603 with g2602 | g2602
  · exact blk_2553 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2653 with g2652 | g2652
  · exact blk_2603 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2703 with g2702 | g2702
  · exact blk_2653 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2753 with g2752 | g2752
  · exact blk_2703 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2803 with g2802 | g2802
  · exact blk_2753 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2853 with g2852 | g2852
  · exact blk_2803 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2903 with g2902 | g2902
  · exact blk_2853 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2953 with g2952 | g2952
  · exact blk_2903 q (by omega) (by omega) ho hp
  exact blk_2953 q (by omega) (by omega) ho hp

private theorem small (q : ℕ) (hlo : 3 ≤ q) (hhi : q ≤ 3000) (ho : q % 2 ≠ 0) (hp : q.Prime) :
    ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  rcases Nat.lt_or_ge q 1003 with g1002 | g1002
  · exact grp_3 q (by omega) (by omega) ho hp
  rcases Nat.lt_or_ge q 2003 with g2002 | g2002
  · exact grp_1003 q (by omega) (by omega) ho hp
  exact grp_2003 q (by omega) (by omega) ho hp

/-- The finite range `q ≤ 3000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ (q : ℕ), q ≤ 3000 → q % 2 ≠ 0 → q.Prime → ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k)

/-- The open range `q > 3000`. -/
def H2 : Prop :=
  ∀ (q : ℕ), 3000 < q → q % 2 ≠ 0 → q.Prime → ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k)

theorem H1_holds : H1 := fun q hle ho hp => small q (by have := hp.two_le; omega) hle ho hp

theorem main : H1 → H2 → OMA.R_oeis_a100380_c2_R1.H2 := by
  intro h1 h2 q ho hp
  by_cases hle : q ≤ 3000
  · exact h1 q hle ho hp
  · exact h2 q (by omega) ho hp

end OMA.R_oeis_a100380_c2_R1_H2_R1
