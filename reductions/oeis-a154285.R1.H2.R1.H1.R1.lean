import OMAReductions.R_oeis_a154285_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a154285_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a154285
open scoped Classical
noncomputable section

-- Keep the periodic pre-sieve of @minimumnz. Neither moment
-- estimate uses the cubic cutoff defining the target survivor set.

/-- Lower bound for the total second moment. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, 300 < n →
    let L := n.log2 + 1
    let p (a : ℕ × ℕ) := n - (lucas a.1 + lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let t (a : ℕ × ℕ) := (p a).minFac.log2
    L * W.card ≤ A * ∑ a ∈ W, (t a)^2

/-- A fourth-to-second moment comparison. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    let L := n.log2 + 1
    let p (a : ℕ × ℕ) := n - (lucas a.1 + lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let t (a : ℕ × ℕ) := (p a).minFac.log2
    L^2 * (∑ a ∈ W, (t a)^2) ≤ 4 * ∑ a ∈ W, (t a)^4

lemma pointwise (n x : ℕ) (hx : 0 < x) (hn : x ≤ n) :
    let L := n.log2 + 1
    let t := x.minFac.log2
    9 * t^4 ≤ L^2 * t^2 + (if x < x.minFac^3 then 9 * L^4 else 0) := by
  intro L t
  have hle : x.minFac ≤ n := (Nat.minFac_le hx).trans hn
  have hp : 2^t ≤ x.minFac := Nat.log2_self_le (Nat.minFac_pos _).ne'
  have hu : n < 2^L := Nat.lt_log2_self
  split
  · have ht : t ≤ L := by
      by_contra! h
      have hv := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h.le
      omega
    have : 9*t^4 ≤ 9*L^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    omega
  · rename_i h
    have ht : 3*t ≤ L := by
      by_contra! hh
      have hv := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hh.le
      have h3 : 2^(3*t) ≤ n := by
        rw [Nat.mul_comm, pow_mul]
        exact (Nat.pow_le_pow_left hp _).trans ((not_lt.mp h).trans hn)
      omega
    rw [add_zero,show 9*t^4 = (3*t)^2*t^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
theorem main : H1 → H2 → OMA.R_oeis_a154285_R1_H2_R1.H1 := by
  rintro ⟨A,low⟩ high
  refine ⟨8*A,?_⟩
  intro n hn
  let L := n.log2 + 1
  let p (a : ℕ × ℕ) := n - (lucas a.1 + lucas a.2)
  let W := (range n ×ˢ range n).filter fun a =>
    let x := lucas a.1
    let y := lucas a.2
    x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
    n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
  let t (a : ℕ × ℕ) := (p a).minFac.log2
  let R := W.filter fun a => p a < (p a).minFac ^ 3
  let u := ∑ a ∈ W, (t a)^2
  let v := ∑ a ∈ W, (t a)^4
  have hlo : L * W.card ≤ A * u := low n hn
  have hhi : L^2*u ≤ 4*v := high n hn
  have bound : 9*v ≤ L^2*u + R.card * (9 * L^4) := by
    have hc : (∑ _a ∈ R, 9 * L^4) = R.card * (9 * L^4) := by simp [sum_const]
    rw [← hc]
    unfold v u R
    rw [mul_sum,mul_sum, sum_filter (fun a : ℕ × ℕ => p a < (p a).minFac ^ 3),← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have hh : lucas a.1 + lucas a.2 + 11 ≤ n := (mem_filter.mp ha).2.1
    exact pointwise n (p a) (by unfold p; omega) (Nat.sub_le _ _)
  have key : L^2*u ≤ 8*L^4*R.card := by
    have h : 9*v ≤ L^2*u + 9*(L^4*R.card) := by nlinarith only [bound]
    rw [mul_assoc]
    omega
  have total := (Nat.mul_le_mul_left (L^2) hlo).trans
    ((show L^2*(A*u) = A*(L^2*u) by ring).le.trans (Nat.mul_le_mul_left _ key))
  change W.card ≤ 8*A*L*R.card
  have pos : 0 < L := Nat.succ_pos _
  apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
  convert total using 1 <;> ring

end
end OMA.R_oeis_a154285_R1_H2_R1_H1_R1
