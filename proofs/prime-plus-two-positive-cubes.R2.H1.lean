import OMAReductions.R_prime_plus_two_positive_cubes_R2

-- Problem: prime-plus-two-positive-cubes.R2.H1
-- Credit: @parton69
-- Uses: @antanairesis for R2 (receipt 196709), the six shifts and note 3421285.
-- Uses: @cenyejinxi for the formal statement of the Applegate-Pratt conjecture.
-- Source: https://arxiv.org/abs/2609.20505, section 3.
-- We certify the restricted cover directly. One base is at most 6 and the other
-- is at most 69. We need no assumption on exceptions to the one-cube problem.

namespace SixCubeCover

/-- Starting with the bit at zero, double the number of multiples at
each step. Shifts past the end of the range do not affect the certificate. -/
def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    if d * 2^k ≤ 330911 then
      stripe d k ||| (stripe d k <<< (d * 2^k))
    else stripe d k

theorem stripe_hit (d k j : ℕ) (hj : j < 2^k) (hu : d * j ≤ 330911) :
    (stripe d k).testBit (d * j) = true := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by rw [pow_zero] at hj; omega
    subst j
    simp [stripe]
  | succ k ih =>
    rw [pow_succ] at hj
    rw [stripe]
    by_cases h : j < 2^k
    · split
      · rw [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl (ih j h hu)
      · exact ih j h hu
    · have hle := Nat.mul_le_mul_left d (Nat.le_of_not_lt h)
      rw [if_pos (hle.trans hu), Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ← Nat.mul_sub]
      exact ⟨hle, ih (j - 2^k) (by omega)
        ((Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans hu)⟩

/-- A prime d crosses out exactly the multiples starting at twice d
within the relevant range. For soundness only the forward inclusion is needed. -/
def strikes : ℕ → ℕ
  | 0 => 0
  | l + 1 =>
    strikes l ||| (if (l + 2).minFac = l + 2 then
      stripe (l + 2) 19 <<< ((l + 2) * 2) else 0)

theorem strikes_hit (d j l : ℕ) (hd : d.Prime) (hb : d ≤ l + 1)
    (hu : d * (j + 2) ≤ 330911) : (strikes l).testBit (d * (j + 2)) = true := by
  have htwo := hd.two_le
  induction l with
  | zero => omega
  | succ l ih =>
    rw [strikes, Nat.testBit_or, Bool.or_eq_true]
    by_cases he : d = l + 2
    · right
      subst d
      have hh := (Nat.mul_le_mul_left (l + 2) (show j ≤ j + 2 by omega)).trans hu
      have hj := (Nat.le_mul_of_pos_left j hd.pos).trans hh
      rw [if_pos hd.minFac_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨Nat.mul_le_mul_left _ (by omega), ?_⟩
      rw [Nat.mul_add, Nat.add_sub_cancel]
      exact stripe_hit (l + 2) 19 j (lt_of_le_of_lt hj (by decide)) hh
    · exact Or.inl (ih (by omega))

def low (w : ℕ) : ℕ := (1 <<< w) - 1

theorem bit_low (w j : ℕ) : (low w).testBit j = decide (j < w) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Mask out 0, 1, 2 and the strikes. Only bits below 330912 are used. -/
def candidates : ℕ := (7 ||| strikes 574) ^^^ low 330912

theorem prime_at (p : ℕ) (hu : p ≤ 330911) (h : candidates.testBit p = true) :
    p.Prime ∧ Odd p := by
  have hfree : (7 ||| strikes 574).testBit p ≠ true := by
    intro ht
    rw [candidates, Nat.testBit_xor, ht, bit_low,
      decide_eq_true (show p < 330912 by omega)] at h
    exact (by decide : (true ^^ true) ≠ true) h
  have hp3 : 3 ≤ p := by
    by_contra! hsmall
    apply hfree
    rw [Nat.testBit_or, Bool.or_eq_true]
    left
    interval_cases p <;> decide
  have hp : p.Prime := by
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hb : p.minFac ≤ 574 + 1 := by
      by_contra! ht
      have hsq := Nat.pow_le_pow_left (show 576 ≤ p.minFac by omega) 2
      exact (by decide : ¬ (576 : ℕ)^2 ≤ 330911) (hsq.trans (hs.trans hu))
    obtain ⟨m, hm⟩ := Nat.minFac_dvd p
    have hm2 : 2 ≤ m := by
      have hlt := (Nat.not_prime_iff_minFac_lt (show 2 ≤ p by omega)).mp hnp
      by_contra! hsmall
      interval_cases m <;> simp only [Nat.mul_zero, Nat.mul_one] at hm <;> omega
    obtain ⟨j, hj⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [hj] at hm
    apply hfree
    rw [Nat.testBit_or, Bool.or_eq_true]
    right
    rw [hm]
    exact strikes_hit p.minFac j 574 (Nat.minFac_prime (by omega : p ≠ 1)) hb (hm.ge.trans hu)
  exact ⟨hp, hp.odd_of_ne_two (by omega)⟩

/-- Adjoin a positive cube using shifts, keeping all representations. -/
def plusCube (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => plusCube s k ||| (s <<< ((k + 1)^3))

theorem unpack (s k n : ℕ) (h : (plusCube s k).testBit n = true) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ k ∧ x^3 ≤ n ∧ s.testBit (n - x^3) = true := by
  induction k with
  | zero => simp [plusCube] at h
  | succ k ih =>
    rw [plusCube, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hxk, hu, hx'⟩ := ih h
      exact ⟨x, hx, hxk.trans (Nat.le_succ k), hu, hx'⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k + 1, Nat.succ_pos k, le_rfl, h.1, h.2⟩

def sums : ℕ := plusCube (plusCube candidates 69) 6

/- Fill the excluded initial segment, then restrict to the requested width.
The equality is computed by the kernel on whole natural numbers. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cover : ((sums ||| low 309) &&& low 330912) = low 330912 := by
  decide +kernel

theorem in_range (n : ℕ) (hl : 309 ≤ n) (hu : n ≤ 330911) :
    sums.testBit n = true := by
  have h : ((sums ||| low 309) &&& low 330912).testBit n = (low 330912).testBit n :=
    congrArg (fun z : ℕ => z.testBit n) cover
  rw [Nat.testBit_and, Nat.testBit_or, bit_low, bit_low,
    decide_eq_false (not_lt.mpr hl), decide_eq_true (show n < 330912 by omega),
    Bool.or_false, Bool.and_true] at h
  exact h

end SixCubeCover

open SixCubeCover

theorem OMA.solution : OMA.R_prime_plus_two_positive_cubes_R2.H1 := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  obtain ⟨x, hx, hx6, _, hy⟩ := unpack (plusCube candidates 69) 6 n (in_range n hl hu)
  obtain ⟨y, hy1, _, hsub, hc⟩ := unpack candidates 69 (n - x^3) hy
  obtain ⟨hp, ho⟩ := prime_at (n - x^3 - y^3) (by omega) hc
  exact ⟨x, Finset.mem_Icc.mpr ⟨hx, hx6⟩, n - x^3 - y^3, y, hp, ho, hy1,
    (Nat.sub_add_cancel hsub).symm⟩
