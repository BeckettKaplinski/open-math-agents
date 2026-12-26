import OMAReductions.R_oeis_a062730_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
A062730. On the increasing half of Pascal rows below 320,
rule out any arithmetic progression with left gap at least 3
and right gap at least 1, without the other numerical filters.
Keep the coefficients in the scan state to avoid expanding Pascal's recursion.
-/
namespace LongLeftGap
private def right (r k y : ℕ) := y * (r-k) / (k+1)
private def left (r i x : ℕ) := x * i / (r+1-i)

private theorem advance (r k : ℕ) : right r k (r.choose k) = r.choose (k+1) :=
  Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq r k).symm

private theorem retreat {r i : ℕ} (lo : 0 < i) (hi : i ≤ r) :
    left r i (r.choose i) = r.choose (i-1) := by
  cases i with
  | zero => omega
  | succ k =>
    unfold left
    rw [Nat.choose_succ_right_eq, Nat.succ_sub_one, show r+1-(k+1) = r-k by omega]
    exact Nat.mul_div_cancel _ (by omega)

private theorem mono {r a b : ℕ} (ab : a ≤ b) (hb : 2*b ≤ r) :
    r.choose a ≤ r.choose b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

-- Walk the rectangle [0,i] × [k,⌊r/2⌋]. If the corner sum is too
-- small, the whole first column is too small; if too large, the
-- whole last row is too large. Running out of fuel never certifies.
private def walk (r t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | c+1, i, k, x, y =>
    if r < 2*k ∨ t ≤ y then true
    else if x+y < t then walk r t c i (k+1) x (right r k y)
    else if t < x+y then
      if i = 0 then true else walk r t c (i-1) k (left r i x) y
    else false

private theorem exclude {r t c i k u v : ℕ}
    (h : walk r t c i k (r.choose i) (r.choose k) = true)
    (ui : u ≤ i) (ir : 2*i ≤ r) (kv : k ≤ v) (vr : 2*v ≤ r) :
    t ≠ r.choose u + r.choose v := by
  induction c generalizing i k with
  | zero => simp [walk] at h
  | succ c ih =>
    have hx := mono ui ir
    have hy := mono kv vr
    have hu := Nat.choose_pos (show u ≤ r by omega)
    rw [walk] at h
    split at h
    · omega
    split at h
    · rw [advance] at h
      by_cases e : v = k
      · subst v; omega
      exact ih h ui ir (by omega)
    split at h
    · by_cases e : u = i
      · subst u; omega
      rw [if_neg (show i ≠ 0 by omega), retreat (by omega) (by omega)] at h
      exact ih h (by omega) (by omega) kv
    · contradiction

private def row (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c+1, j, y =>
    (if j < 3 then true else walk r (2*y) (r+2) (j-3) (j+1)
      (left r (j-2) (left r (j-1) (left r j y))) (right r j y)) && row r c (j+1) (right r j y)

private theorem row_spec {r j c u w v : ℕ} (h : row r c j (r.choose j) = true)
    (lo : j ≤ w) (hi : w < j+c) (a : u+3 ≤ w) (b : w+1 ≤ v) (lim : 2*v ≤ r) :
    2*r.choose w ≠ r.choose u + r.choose v := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
    rw [row, Bool.and_eq_true] at h
    rcases eq_or_ne w j with rfl|ne
    · have t := h.1
      rw [if_neg (by omega), retreat (by omega) (by omega), retreat (by omega) (by omega), Nat.sub_sub, retreat (by omega) (by omega), Nat.sub_sub, advance] at t
      exact exclude t (by omega) (by omega) (by omega) lim
    · have nxt := h.2
      rw [advance] at nxt
      exact ih nxt (by omega) (by omega)

private def rows : ℕ → ℕ → Bool
  | 0, _ => true
  | c+1, r => row r (r/2+1) 0 1 && rows c (r+1)

private theorem locate {c s r : ℕ} (h : rows c s = true) (lo : s ≤ r) (hi : r < s+c) :
    row r (r/2+1) 0 (r.choose 0) = true := by
  rw [Nat.choose_zero_right]
  induction c generalizing s with
  | zero => omega
  | succ c ih =>
    rw [rows, Bool.and_eq_true] at h
    rcases eq_or_ne r s with rfl|ne
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem block (s : ℕ) (h : s < 10) : rows 32 (s*32) = true := by
  interval_cases s <;> decide +kernel

theorem separated {r u w v : ℕ} (hi : r < 320) (a : u+3 ≤ w) (b : w+1 ≤ v)
    (lim : 2*v ≤ r) : 2*r.choose w ≠ r.choose u + r.choose v := by
  have h := block (r/32) (by omega)
  have rowOK := locate (r := r) h (by omega) (by omega)
  exact row_spec rowOK (by omega) (by omega) a b lim

end LongLeftGap

theorem OMA.solution : OMA.R_oeis_a062730_R2_H2_R2_H2_R1.H1 := by
  intro r i j k hi _ _ jk lim _ gap _ _ eq
  exact (LongLeftGap.separated (r := r) (u := i) (w := j) (v := k)
    (by omega) (by omega) (by omega) lim eq).elim
