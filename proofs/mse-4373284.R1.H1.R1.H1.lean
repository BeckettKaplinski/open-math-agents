import OMAReductions.R_mse_4373284_R1_H1_R1

/-!
# Sharp two-sided windows at the squares up to 1000²

This proves the finite Oppermann step of the reduction of
https://math.stackexchange.com/questions/4373284. Much larger computational
ranges are known, including the work of Sorenson and Webster (arXiv:2401.13753).
The point here is an explicit kernel certificate for the given interval.

The two primes may each be required to have distance at most 58 from
the square. Neither side can be uniformly shortened to 57. The lower
window at 729 and the upper window at 873 would then both be empty.

A sieve marks the proper multiples of small numbers, skipping redundant
rows using a preliminary mask. Each square needs two slices of this bit
vector, both truncated to stay strictly inside the requested intervals.
We locate a prime by taking the top set bit of a nonzero slice.
-/

namespace SquareWindows

def strip (d b : Nat) : Nat :=
  (2^(d*b) - 1) / (2^d - 1)

def strike (d : Nat) : Nat :=
  strip d (1000058 / d + 1) <<< (2 * d)

def seed : Nat → Nat
  | 0 => 3
  | k+1 => seed k ||| strike (k+2)

def strikes : Nat → Nat
  | 0 => 3
  | k+1 => if (seed 29).testBit (k+2) then strikes k else strikes k ||| strike (k+2)

def flags : Nat := (2^1000059 - 1) ^^^ strikes 1000

def part (n k : Nat) : Nat := (flags >>> n) % 2^k

abbrev filled (m : Nat) : Prop :=
  let w := min 58 (m-1)
  part (m*m-w) w ≠ 0 ∧ part (m*m+1) w ≠ 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem run0 : ∀ i : Fin 250, filled (i.val+2) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem run1 : ∀ i : Fin 250, filled (i.val+252) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem run2 : ∀ i : Fin 250, filled (i.val+502) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem run3 : ∀ i : Fin 249, filled (i.val+752) := by
  decide +kernel

theorem windows : ∀ i : Fin 999, filled (i.val+2) := by
  intro i
  by_cases h0 : i.val < 250
  · exact run0 ⟨i.val, h0⟩
  by_cases h1 : i.val < 500
  · have h := run1 ⟨i.val - 250, by omega⟩
    change filled (i.val - 250 + 252) at h
    rw [show i.val - 250 + 252 = i.val + 2 by omega] at h
    exact h
  by_cases h2 : i.val < 750
  · have h := run2 ⟨i.val - 500, by omega⟩
    change filled (i.val - 500 + 502) at h
    rw [show i.val - 500 + 502 = i.val + 2 by omega] at h
    exact h
  have h := run3 ⟨i.val - 750, by omega⟩
  change filled (i.val - 750 + 752) at h
  rw [show i.val - 750 + 752 = i.val + 2 by omega] at h
  exact h

theorem hit {n k : Nat} (h : part n k ≠ 0) :
    ∃ p : Nat, n ≤ p ∧ p < n+k ∧ flags.testBit p = true := by
  have ht := Nat.testBit_log2 h
  let t := (part n k).log2
  change ((flags >>> n) % 2^k).testBit t = true at ht
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at ht
  exact ⟨n+t, by omega, by omega, ht.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem endpoints :
    part (729*729-57) 57 = 0 ∧ part (873*873+1) 57 = 0 := by
  decide +kernel

private theorem strip_eq {d : Nat} (hd : 0 < d) (b : Nat) :
    2^(d*b) = strip d b * (2^d-1) + 1 ∧
    strip d (b+1) = 2^d * strip d b + 1 := by
  have ht := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
  have step (c a : Nat) (h : 2^(d*c) = a * (2^d-1) + 1) :
      2^(d*(c+1)) = (2^d*a + 1) * (2^d-1) + 1 := by
    rw [Nat.mul_succ, Nat.pow_add, h, Nat.mul_comm _ (2^d), Nat.mul_add, Nat.mul_one,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have next (c : Nat) (h : 2^(d*c) = strip d c * (2^d-1) + 1) :
      strip d (c+1) = 2^d * strip d c + 1 := by
    unfold strip at *
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [step c _ h, Nat.add_sub_cancel]
  have first : 2^(d*b) = strip d b * (2^d-1) + 1 := by
    induction b with
    | zero => simp [strip]
    | succ k ih => rw [next k ih, step k _ ih]
  exact ⟨first, next b first⟩

private theorem strip_bit {d : Nat} (hd : 0 < d) (b i : Nat) :
    (strip d b).testBit i = true ↔ d ∣ i ∧ i < d*b := by
  induction b generalizing i with
  | zero => simp [strip]
  | succ b ih =>
    rw [(strip_eq hd b).2, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega)) i,
        Nat.mul_succ]
    by_cases hi : i < d
    · rw [if_pos hi, show (1 : Nat) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨Nat.dvd_zero _, by omega⟩
      · rintro ⟨h, _⟩
        apply Classical.byContradiction
        intro hne
        have := Nat.le_of_dvd (by omega : 0 < i) h
        omega
    · rw [if_neg hi, ih, Nat.dvd_sub_iff_left (by omega : d ≤ i) (Nat.dvd_refl d)]
      exact and_congr_right' (by omega)

private theorem strike_bit {d i : Nat} (hd : 0 < d) (hi : i ≤ 1000058) :
    (strike d).testBit i = true ↔ 2*d ≤ i ∧ d ∣ i := by
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      strip_bit hd]
  have : i - 2*d < d*(1000058/d+1) :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_mul_div_succ 1000058 hd)
  rw [and_iff_left this]
  exact and_congr_right fun h => Nat.dvd_sub_iff_left h (Nat.dvd_mul_left _ _)

private theorem bits_small (i : Nat) :
    (3 : Nat).testBit i = true ↔ i < 2 := by
  rw [show (3 : Nat) = 2^2-1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private theorem strikes_small {i : Nat} (h : i < 2) (k : Nat) :
    (strikes k).testBit i = true := by
  induction k with
  | zero => exact (bits_small _).mpr h
  | succ k ih =>
    rw [strikes]
    split
    · exact ih
    · rw [Nat.testBit_or, ih, Bool.true_or]

private theorem strikes_divisor {i p : Nat} (hi : i ≤ 1000058)
    (hp : 2 ≤ p) (hs : (seed 29).testBit p = false)
    (hd : 2*p ≤ i) (hv : p ∣ i) (k : Nat) (hk : p ≤ k+1) :
    (strikes k).testBit i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [strikes]
    by_cases e : p = k+2
    · subst p
      rw [hs, if_neg (by decide : ¬false = true), Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr ((strike_bit (by omega) hi).mpr ⟨hd,hv⟩)
    · have h := ih (by omega)
      split
      · exact h
      · rw [Nat.testBit_or, h, Bool.true_or]

private theorem strike_prime {i d : Nat} (hi : i ≤ 1000058) (hp : i.Prime)
    (hd : 2 ≤ d) : (strike d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hle, hdvd⟩ := (strike_bit (by omega : 0 < d) hi).mp he
  exact (Nat.prime_def_lt'.mp hp).2 d hd (by omega) hdvd

private theorem base_prime {i : Nat} (hp : i.Prime) : (3 : Nat).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact Nat.not_lt_of_le hp.two_le ((bits_small i).mp he)

private theorem seed_prime {i : Nat} (hi : i ≤ 1000058) (hp : i.Prime) (k : Nat) :
    (seed k).testBit i = false := by
  induction k with
  | zero => exact base_prime hp
  | succ k ih =>
    rw [seed, Nat.testBit_or, ih, strike_prime hi hp (by omega)]
    rfl

private theorem strikes_prime {i : Nat} (hi : i ≤ 1000058) (hp : i.Prime) (k : Nat) :
    (strikes k).testBit i = false := by
  induction k with
  | zero => exact base_prime hp
  | succ k ih =>
    rw [strikes]
    split
    · exact ih
    · rw [Nat.testBit_or, ih, strike_prime hi hp (by omega)]
      rfl

private theorem strikes_nonprime {i : Nat} (hi : i ≤ 1000058) (hp : ¬i.Prime) :
    (strikes 1000).testBit i = true := by
  by_cases h : i < 2
  · exact strikes_small h _
  have hf := Nat.minFac_prime (show i ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hp
  rw [Nat.pow_two] at hs
  have hu : i.minFac ≤ 1001 := by
    by_contra hg
    have ht := Nat.mul_self_le_mul_self (by omega : 1002 ≤ i.minFac)
    omega
  have hd := Nat.le_trans (Nat.mul_le_mul_right i.minFac hf.two_le) hs
  exact strikes_divisor hi hf.two_le (seed_prime (by omega) hf 29) hd
    (Nat.minFac_dvd i) 1000 hu

private theorem flag_prime {i : Nat} (hi : i ≤ 1000058) :
    flags.testBit i = true ↔ i.Prime := by
  rw [flags, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show i < 1000059 by omega)]
  by_cases hp : i.Prime
  · rw [strikes_prime hi hp 1000]
    exact iff_of_true rfl hp
  · rw [strikes_nonprime hi hp]
    exact iff_of_false (by decide) hp


private theorem clear {p n k : Nat} (h : part n k = 0) (hp : p.Prime)
    (lo : n ≤ p) (hi : p < n+k) (u : p ≤ 1000058) : False := by
  have ht : (part n k).testBit (p-n) = true := by
    rw [part, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight, Nat.add_sub_of_le lo]
    exact ⟨by omega, (flag_prime u).mpr hp⟩
  rw [h] at ht
  simp at ht

/-- Empty distance-57 windows, one on each side. -/
theorem sharp :
    (∀ p : Nat, p.Prime → p < 729^2 → p+58 ≤ 729^2) ∧
    (∀ p : Nat, p.Prime → 873^2 < p → 873^2+58 ≤ p) := by
  constructor
  · intro p hp h
    by_contra e
    exact clear endpoints.1 hp (by omega) (by omega) (by omega)
  · intro p hp h
    by_contra e
    exact clear endpoints.2 hp (by omega) (by omega) (by omega)

/-- Both witnesses may be chosen at distance at most 58 from the square. -/
theorem close_both (m : Nat) (hm : 2 ≤ m) (hu : m ≤ 1000) :
    (∃ p ∈ Finset.Ioo (m*(m-1)) (m^2), p.Prime ∧ m^2 ≤ p+58) ∧
    (∃ p ∈ Finset.Ioo (m^2) (m*(m+1)), p.Prime ∧ p ≤ m^2+58) := by
  have h := windows ⟨m-2, by omega⟩
  change filled (m-2+2) at h
  rw [Nat.sub_add_cancel hm] at h
  obtain ⟨p, hp, hp', ep⟩ := hit h.1
  obtain ⟨q, hq, hq', eq⟩ := hit h.2
  have hmin := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  rw [Nat.mul_one] at hmin
  have hmax := Nat.mul_self_le_mul_self hu
  rw [Nat.pow_two, Nat.mul_sub, Nat.mul_one, Nat.mul_succ]
  exact ⟨⟨p, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      (flag_prime (by omega)).mp ep, by omega⟩,
    ⟨q, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      (flag_prime (by omega)).mp eq, by omega⟩⟩

end SquareWindows

theorem OMA.solution : OMA.R_mse_4373284_R1_H1_R1.H1 := by
  intro m hm hu
  obtain ⟨⟨p, hp, hpr, _⟩, ⟨q, hq, hqr, _⟩⟩ := SquareWindows.close_both m hm hu
  exact ⟨⟨p, hp, hpr⟩, ⟨q, hq, hqr⟩⟩
