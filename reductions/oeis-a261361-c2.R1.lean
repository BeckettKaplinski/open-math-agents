import OMAStatements.S_oeis_a261361_c2

-- Reduction oeis-a261361-c2.R1 of A261361: Primes p such that 2*prime(p) + 1 = prime(q) for some prime q.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a261361_c2_R1

open Finset ZMod AddChar

/- A general finite Fourier criterion. We use opposite signs in the two sums. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37e557420506c39c722ca1385e6efced2ea3e971/proofs/mo-498708.lean#L320-L324 (via LTS Wiki)
private lemma orthogonal {p : ℕ} [NeZero p] (s : ZMod p) :
    ∑ u : ZMod p, stdAddChar (s*u) = if s=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

private lemma half_bound {ι : Type*} (K : Finset ι) (F G : ι → ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 2 * (∑ k ∈ K, ‖F k‖ ^ 2) < a ^ 2)
    (hg : 2 * (∑ k ∈ K, ‖G k‖ ^ 2) < b ^ 2) :
    -(a * b) < 2 * (∑ k ∈ K, (F k * G k).re) := by
  have hu := sum_mul_sq_le_sq_mul_sq K (fun k => ‖F k‖) (fun k => ‖G k‖)
  have hv := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hf.le hg
    (by positivity) (lt_of_le_of_lt (by positivity) hf)
  have hw : (2 * (∑ k ∈ K, ‖F k‖ * ‖G k‖)) ^ 2 < (a * b) ^ 2 := by
    nlinarith only [hu, hv]
  have hx : 2 * (∑ k ∈ K, ‖F k‖ * ‖G k‖) < a * b :=
    lt_of_not_ge fun h => (not_le_of_gt hw) (pow_le_pow_left₀ (mul_nonneg ha hb) h 2)
  have hy : -(∑ k ∈ K, ‖F k‖ * ‖G k‖) ≤ ∑ k ∈ K, (F k * G k).re := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro k _
    rw [← Complex.norm_mul]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  linarith only [hx, hy]

private lemma vanish {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) :
    (∑ k : ZMod N, ((∑ x ∈ A, stdAddChar (x*k)) *
      (∑ y ∈ B, stdAddChar (-(y*k)))).re) = 0 := by
  rw [← Complex.re_sum]
  simp only [sum_mul_sum, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  rw [sum_comm]
  suffices (∑ x ∈ A, ∑ k : ZMod N, ∑ y ∈ B, stdAddChar ((x-y)*k)) = 0 by
    rw [this, Complex.zero_re]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [orthogonal, if_neg (sub_ne_zero.mpr (h x hx y hy))]

private lemma meet {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) (P : ZMod N → Prop)
    [DecidablePred P]
    (hA : 2 * (∑ k ∈ (univ.erase 0).filter P, ‖∑ x ∈ A, stdAddChar (x*k)‖ ^ 2) <
      (A.card : ℝ) ^ 2)
    (hB : 2 * (∑ k ∈ (univ.erase 0).filter P, ‖∑ y ∈ B, stdAddChar (-(y*k))‖ ^ 2) <
      (B.card : ℝ) ^ 2)
    (ht : -((A.card : ℝ) * B.card) ≤ 2 *
      ∑ k ∈ (univ.erase 0).filter (fun k => ¬ P k),
        ((∑ x ∈ A, stdAddChar (x*k)) * (∑ y ∈ B, stdAddChar (-(y*k)))).re) :
    ∃ x ∈ A, x ∈ B := by
  let F := fun k : ZMod N => ∑ x ∈ A, stdAddChar (x*k)
  let G := fun k : ZMod N => ∑ y ∈ B, stdAddChar (-(y*k))
  let H := fun k => (F k * G k).re
  have h0 : H 0 = (A.card : ℝ) * B.card := by simp [H, F, G]
  have hL := half_bound ((univ.erase 0).filter P) F G A.card B.card
    (by positivity) (by positivity) hA hB
  by_contra hn
  have hall : (∑ k, H k) = 0 := by
    apply vanish A B
    intro x hx y hy hxy
    exact hn ⟨x, hx, hxy.symm ▸ hy⟩
  rw [← sum_erase_add univ H (mem_univ 0), h0,
    ← sum_filter_add_sum_filter_not _ P] at hall
  change -((A.card : ℝ) * B.card) < 2 * ∑ k ∈ (univ.erase 0).filter P, H k at hL
  change -((A.card : ℝ) * B.card) ≤ 2 *
    ∑ k ∈ (univ.erase 0).filter (fun k => ¬ P k), H k at ht
  linarith only [hall, hL, ht]

private lemma recover_rank {x : ℕ} (hx : x.Prime) :
    OMA.S_oeis_a261361_c2.prime (Nat.primeCounting x) = x := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (x+1) - 1) = x
  rw [Nat.count_succ, if_pos hx, Nat.add_sub_cancel]
  exact Nat.nth_count hx

/- Write N = 4^m and use t = N + u.val for u modulo N.
The numbers 6t-1 and 12t-1 are coprime to 6, and the latter equals
twice the former plus one. Characters killed by 2^m detect the
distribution of u modulo 2^m. The first two hypotheses involve
one sequence each, without any restriction on the other sequence. -/

/-- The nonconstant Fourier energy on the subgroup for 6t-1. -/
def H1 : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let A := univ.filter fun u : ZMod (4 ^ m) =>
      let x := 6 * (4 ^ m + u.val) - 1
      x.Prime ∧ (Nat.primeCounting x).Prime
    2 * (∑ k ∈ (univ.erase 0).filter (fun k : ZMod (4 ^ m) => 2 ^ m * k = 0),
      ‖∑ x ∈ A, stdAddChar (x*k)‖ ^ 2) < (A.card : ℝ) ^ 2

/-- The corresponding single-set estimate for 12t-1. -/
def H2 : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let B := univ.filter fun u : ZMod (4 ^ m) =>
      let x := 12 * (4 ^ m + u.val) - 1
      x.Prime ∧ (Nat.primeCounting x).Prime
    2 * (∑ k ∈ (univ.erase 0).filter (fun k : ZMod (4 ^ m) => 2 ^ m * k = 0),
      ‖∑ y ∈ B, stdAddChar (-(y*k))‖ ^ 2) < (B.card : ℝ) ^ 2

/-- On arbitrarily large blocks, bound the remaining signed cross term
from below. We do not require a bound on the sum of absolute values. -/
def H3 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M,
    let A := univ.filter fun u : ZMod (4 ^ m) =>
      let x := 6 * (4 ^ m + u.val) - 1
      x.Prime ∧ (Nat.primeCounting x).Prime
    let B := univ.filter fun u : ZMod (4 ^ m) =>
      let x := 12 * (4 ^ m + u.val) - 1
      x.Prime ∧ (Nat.primeCounting x).Prime
    (-((A.card : ℝ) * B.card)) ≤ 2 *
      ∑ k ∈ (univ.erase 0).filter (fun k : ZMod (4 ^ m) => ¬ 2 ^ m * k = 0),
        ((∑ x ∈ A, stdAddChar (x*k)) * (∑ y ∈ B, stdAddChar (-(y*k)))).re

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261361_c2.main := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hc
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Nat.tendsto_primeCounting.eventually (Filter.eventually_ge_atTop (L+1)))
  obtain ⟨m, hm, htail⟩ := hc (max T (max a b))
  have hmA : a ≤ m := by omega
  have hmB : b ≤ m := by omega
  let A := univ.filter fun u : ZMod (4 ^ m) =>
    let x := 6 * (4 ^ m + u.val) - 1
    x.Prime ∧ (Nat.primeCounting x).Prime
  let B := univ.filter fun u : ZMod (4 ^ m) =>
    let x := 12 * (4 ^ m + u.val) - 1
    x.Prime ∧ (Nat.primeCounting x).Prime
  obtain ⟨u, hu, hv⟩ := meet A B (fun k => 2 ^ m * k = 0) (ha m hmA) (hb m hmB) htail
  let t := 4 ^ m + u.val
  have h₁ : (6*t-1).Prime ∧ (Nat.primeCounting (6*t-1)).Prime :=
    (mem_filter.mp hu).2
  have h₂ : (12*t-1).Prime ∧ (Nat.primeCounting (12*t-1)).Prime :=
    (mem_filter.mp hv).2
  have htm : m < t := by
    have h4 : m < 4 ^ m :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m)
    unfold t
    omega
  refine ⟨Nat.primeCounting (6*t-1),
    ⟨h₁.2, Nat.primeCounting (12*t-1), h₂.2, ?_⟩, hT _ (by omega)⟩
  rw [recover_rank h₁.1, recover_rank h₂.1]
  omega

end OMA.R_oeis_a261361_c2_R1
