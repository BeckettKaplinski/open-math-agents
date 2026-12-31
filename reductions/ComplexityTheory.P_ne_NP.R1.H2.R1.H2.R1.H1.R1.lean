import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1
-- Credit: @Zauberio

/-!
# From integer factoring hardness to equal-length NP search hardness

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1` (existence of a polynomial-time
equal-length search relation `R : List Bool × List Bool → Bool` with no polynomial-time selector)
to two independent obligations:
- `H1`: worst-case hardness of factoring balanced `2n`-bit products `p * q` (`2 ≤ p, q < 2^n`).
- `H2`: polynomial-time computability of the balanced binary multiplication verifier.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1

open ComplexityTheory

/-- Worst-case hardness of integer factoring for balanced products: no polynomial-time algorithm
can factor every product `p * q` of two `n`-bit integers `2 ≤ p, q < 2^n` into two nontrivial
`n`-bit factors `2 ≤ a, b < 2^n` with `a * b = p * q`. -/
def H1 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ S : List Bool → List Bool, IsPolyTime S →
    ∃ (n p q : ℕ), 2 ≤ p ∧ p < 2 ^ n ∧ 2 ≤ q ∧ q < 2 ^ n ∧
      let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
      let a := val ((S y).take n)
      let b := val ((S y).drop n)
      ¬ ((S y).length = 2 * n ∧ 2 ≤ a ∧ 2 ≤ b ∧ a * b = p * q)

/-- Polynomial-time verification of balanced binary multiplication: given `(y, w)` with
`y.length = 2 * n` and `w.length = y.length`, check that the two `n`-bit halves of `w` decode
to integers `a, b ≥ 2` whose product equals the integer decoded from `y`. -/
def H2 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  IsPolyTime (fun z : List Bool × List Bool =>
    let n := z.1.length / 2
    let a := val (z.2.take n)
    let b := val (z.2.drop n)
    decide (z.1.length = 2 * n) && decide (z.2.length = z.1.length) &&
    decide (2 ≤ a) && decide (2 ≤ b) && decide (a * b = val z.1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  have val_ofFn_testBit : ∀ (k m : ℕ), m < 2 ^ k →
      (List.ofFn (fun i : Fin k => m.testBit i.val)).foldr
        (fun b (v : ℕ) => b.toNat + 2 * v) 0 = m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      simp only [pow_zero] at hm
      simp [show m = 0 by omega]
    | succ k ih =>
      intro m hm
      rw [List.ofFn_succ, List.foldr_cons]
      have hshift : (fun i : Fin k => m.testBit i.succ.val) =
          (fun i : Fin k => (m / 2).testBit i.val) := by
        funext i
        exact Nat.testBit_succ m i.val
      rw [hshift, ih (m / 2) (by rw [pow_succ'] at hm; omega)]
      have hbit0 : (m.testBit 0).toNat = m % 2 := by
        rw [Nat.testBit_zero]
        by_cases h : m % 2 = 1
        · simp [h]
        · have h0 : m % 2 = 0 := by omega
          simp [h0]
      simp only [Fin.val_zero, hbit0]
      omega
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let R : List Bool × List Bool → Bool := fun z =>
    let n := z.1.length / 2
    let a := val (z.2.take n)
    let b := val (z.2.drop n)
    decide (z.1.length = 2 * n) && decide (z.2.length = z.1.length) &&
    decide (2 ≤ a) && decide (2 ≤ b) && decide (a * b = val z.1)
  refine ⟨R, h2, ?_⟩
  intro S hS
  obtain ⟨n, p, q, hp2, hplt, hq2, hqlt, hfail⟩ := h1 S hS
  let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
  let wp := List.ofFn (fun i : Fin n => p.testBit i.val)
  let wq := List.ofFn (fun i : Fin n => q.testBit i.val)
  let w := wp ++ wq
  have hy_len : y.length = 2 * n := List.length_ofFn
  have hwp_len : wp.length = n := List.length_ofFn
  have hwq_len : wq.length = n := List.length_ofFn
  have hw_len : w.length = 2 * n := by simp [w, hwp_len, hwq_len]; omega
  have hpq_lt : p * q < 2 ^ (2 * n) := by
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul'' hplt hqlt
  have hval_y : val y = p * q := val_ofFn_testBit (2 * n) (p * q) hpq_lt
  have hval_wp : val wp = p := val_ofFn_testBit n p hplt
  have hval_wq : val wq = q := val_ofFn_testBit n q hqlt
  have hw_take : w.take n = wp := by simp [w, hwp_len]
  have hw_drop : w.drop n = wq := by simp [w, hwp_len]
  have h2n_div : 2 * n / 2 = n := by omega
  refine ⟨y, ⟨w, hw_len.trans hy_len.symm, ?_⟩, ?_⟩
  · simp only [R, hy_len, h2n_div, hw_len, hw_take, hw_drop, hval_wp, hval_wq, hval_y,
      decide_true, hp2, hq2, Bool.and_self]
  · rintro ⟨hSlen, hR⟩
    rw [hy_len] at hSlen
    simp only [R, hy_len, h2n_div, hSlen, hval_y, decide_true, Bool.and_eq_true,
      decide_eq_true_eq] at hR
    exact hfail ⟨hSlen, hR.1.1.2, hR.1.2, hR.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1
