import OMAReductions.R_prime_plus_two_positive_cubes_R2

-- Credit: @antanairesis
-- Extends the prime-plus-cube window reduction by @antanairesis,
-- for the statement by @cenyejinxi after Applegate and Pratt (arXiv:2609.20505).
-- The geometric masks adapt the A198469 sieve by @antanairesis.
--
-- The 2+2 split fails near the initial threshold. The first window
-- already contains four even exceptions. A finite sieve discharges
-- this range, leaving two independent polynomial prime tests.
namespace OMA.R_prime_plus_two_positive_cubes_R2_H2_R1

open Finset
open scoped Classical

/-- Even targets. Subtract an odd cube. -/
def H1 : Prop := ∀ b : ℕ, 500000 ≤ b →
  ((Ico b (b + 108)).filter fun t ↦
    (¬ ∃ z : ℕ, t = 4 * z ^ 3) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t - (2 * u + 1) ^ 3)).card ≤ 2

/-- Odd targets. Subtract a positive even cube. -/
def H2 : Prop := ∀ b : ℕ, 500000 ≤ b →
  ((Ico b (b + 108)).filter fun t ↦
    (¬ ∃ z : ℕ, t = 4 * z ^ 3 + 6 * z ^ 2 + 3 * z) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t + 1 - 8 * (u + 1) ^ 3)).card ≤ 2

/-- Bit i of layer j records at least j+1 hits in the interval beginning at base+i.
Only the direction from actual hits to a set bit is needed. -/
lemma layers {B base a : ℕ} (p : ℕ → Prop) [DecidablePred p] (ha : base ≤ a)
    (w : ℕ) (hB : ∀ m ∈ Ico a (a + w), p m → B.testBit (m - base) = true)
    (j : ℕ) (hc : j < ((Ico a (a + w)).filter p).card) :
    (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
      (fun i f j ↦ f j ||| ((B >>> i) &&& (if j = 0 then B >>> i else f (j - 1)))) w j).testBit (a - base) = true := by
  induction w generalizing j
  · simp at hc
  rename_i w ih
  rw [← Nat.add_assoc, Ico_add_one_right_eq_Icc, ← Ico_insert_right (Nat.le_add_right _ _)] at hB hc
  specialize ih (fun m hm ↦ hB m (mem_insert_of_mem hm))
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
  rw [filter_insert] at hc
  by_cases hx : ¬ p (a + w)
  · exact .inl (ih j (by simpa only [if_neg hx] using hc))
  rw [if_pos (not_not.mp hx), card_insert_of_notMem (by simp)] at hc
  have hb : (B >>> w).testBit (a - base) = true := by
    simpa only [Nat.testBit_shiftRight, show w + (a - base) = a + w - base by omega]
      using hB _ (mem_insert_self _ _) (not_not.mp hx)
  refine .inr ⟨hb, ?_⟩
  split <;> first | exact hb | exact ih (j - 1) (by omega)

lemma stripe_succ {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (2 ^ (d * (t + 1)) - 1) / (2 ^ d - 1) = 2 ^ d * ((2 ^ (d * t) - 1) / (2 ^ d - 1) : ℕ) + 1 := by
  have h : 2 ≤ 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  simp only [pow_mul, ← Nat.geomSum_eq h]
  simp only [sum_range_succ', Finset.mul_sum, pow_succ', pow_zero]

lemma stripe_bit {d : ℕ} (hd : 0 < d) (t i : ℕ) (hi : i < t) :
    ((2 ^ (d * t) - 1) / (2 ^ d - 1) : ℕ).testBit (d * i) = true := by
  induction t generalizing i
  · omega
  rename_i t ih
  rw [stripe_succ hd, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_pow hd.ne' (by decide))]
  cases i
  · simp [hd]
  simpa [Nat.mul_succ] using ih _ (Nat.lt_of_succ_lt_succ hi)

/-- Each proper multiple is marked by its divisor's round of the sieve. -/
lemma marked {L x d : ℕ} (hx : x ≤ L) (hd : 2 ≤ d) (hdiv : d ∣ x) (hm : 2 * d ≤ x)
    (k : ℕ) (hk : d ≤ k + 1) :
    (Nat.rec (motive := fun _ ↦ ℕ) 6 (fun i t ↦
      let d := i + 2
      t ||| (((2 ^ (d * (L / d + 1)) - 1) / (2 ^ d - 1)) <<< (2 * d))) k).testBit x = true := by
  induction k
  · omega
  rename_i k ih
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rcases lt_or_eq_of_le hk with h | h
  · exact .inl (ih (Nat.le_of_lt_succ h))
  refine .inr ?_
  rw [← show d = k + 2 from h, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    and_iff_right hm]
  obtain ⟨i, hi⟩ := Nat.dvd_sub hdiv (dvd_mul_left d 2)
  rw [hi]
  exact stripe_bit (by omega) _ _ (Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← hi]; omega)))

lemma seed (k L x : ℕ) (hx : x = 1 ∨ x = 2) :
    (Nat.rec (motive := fun _ ↦ ℕ) 6 (fun i t ↦
      let d := i + 2
      t ||| (((2 ^ (d * (L / d + 1)) - 1) / (2 ^ d - 1)) <<< (2 * d))) k).testBit x = true := by
  induction k
  · change (6 : ℕ).testBit x = true
    rcases hx with rfl | rfl <;> decide
  simp_all only [Nat.testBit_or, Bool.or_eq_true, true_or]

/-- Bit zero is the cube case. Every other surviving index in range is an odd prime. -/
lemma survivor {L k x : ℕ} (hk : L ≤ (k + 1) ^ 2) (hx : x ≤ L)
    (h : ((2 ^ (L + 1) - 1) ^^^ Nat.rec (motive := fun _ ↦ ℕ) 6 (fun i t ↦
      let d := i + 2
      t ||| (((2 ^ (d * (L / d + 1)) - 1) / (2 ^ d - 1)) <<< (2 * d))) k).testBit x = true) :
    x = 0 ∨ x.Prime ∧ Odd x := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.lt_succ_of_le hx)] at h
  simp only [Bool.true_xor, Bool.not_eq_true'] at h
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  have h12 : ¬ (x = 1 ∨ x = 2) := fun e ↦ Bool.false_ne_true (h.symm.trans (seed k L x e))
  refine .inr ((fun hp : x.Prime ↦ ⟨hp, hp.odd_of_ne_two (by omega)⟩) ?_)
  by_contra hn
  have hd := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hn
  exact Bool.false_ne_true (h.symm.trans
    (marked hx hd (Nat.minFac_dvd x) (by nlinarith) k (by nlinarith)))

/-- A shifted surviving bit is a cube or a desired representation. -/
lemma cubeShift {P L m : ℕ} (hP : ∀ x ≤ L, P.testBit x = true → x = 0 ∨ x.Prime ∧ Odd x)
    (hm : m ≤ L) (r : ℕ)
    (h : (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i t ↦ t ||| (P <<< ((i + 1) ^ 3))) r).testBit m = true) :
    (∃ z : ℕ, m = z ^ 3) ∨ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3 := by
  induction r
  · simp at h
  rename_i r ih
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨hle, hb⟩
  · exact ih h
  exact (hP _ ((Nat.sub_le _ _).trans hm) hb).elim
    (fun hz ↦ .inl ⟨r + 1, by omega⟩)
    (fun hp ↦ .inr ⟨_, r + 1, hp.1, hp.2, Nat.succ_pos _, (Nat.sub_add_cancel hle).symm⟩)

/-- The certificate checks every starting point at once. Truncation occurs
only outside the part of the bit vector that any required window can read. -/
lemma finiteCheck {L k r a base w : ℕ} (hk : L ≤ (k + 1) ^ 2) (ha : base ≤ a)
    (hu : a + w ≤ L + 1)
    (hv :
      let M : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 6 (fun i t ↦
          let d := i + 2
          t ||| (((2 ^ (d * (L / d + 1)) - 1) / (2 ^ d - 1)) <<< (2 * d))) k
      let P := (2 ^ (L + 1) - 1) ^^^ M
      let C : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i t ↦ t ||| (P <<< ((i + 1) ^ 3))) r
      let B := (((2 ^ (L + 1) - 1) ^^^ C) % (2 ^ (L + 1))) >>> base
      let X : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
          (fun i f j ↦ f j ||| ((B >>> i) &&& (if j = 0 then B >>> i else f (j - 1)))) w
      X 4 = 0) :
    ((Ico a (a + w)).filter fun m ↦
    (¬ ∃ z : ℕ, m = z ^ 3) ∧
    ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3).card ≤ 4 := by
  let M : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 6 (fun i t ↦
      let d := i + 2
      t ||| (((2 ^ (d * (L / d + 1)) - 1) / (2 ^ d - 1)) <<< (2 * d))) k
  let P := (2 ^ (L + 1) - 1) ^^^ M
  let C : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i t ↦ t ||| (P <<< ((i + 1) ^ 3))) r
  let B := (((2 ^ (L + 1) - 1) ^^^ C) % (2 ^ (L + 1))) >>> base
  let X : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
      (fun i f j ↦ f j ||| ((B >>> i) &&& (if j = 0 then B >>> i else f (j - 1)))) w
  change X 4 = 0 at hv
  have hP : ∀ x ≤ L, P.testBit x = true → x = 0 ∨ x.Prime ∧ Odd x := fun _ hx ↦ survivor hk hx
  apply le_of_not_gt
  intro hc
  let E := fun m : ℕ ↦ (¬ ∃ z : ℕ, m = z ^ 3) ∧
    ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3
  have hB : ∀ m ∈ Ico a (a + w), E m → B.testBit (m - base) = true := by
    intro m hm hE
    obtain ⟨hl, hr⟩ := mem_Ico.mp hm
    have hmL : m ≤ L := by omega
    have hC : C.testBit m = false := Bool.eq_false_iff.mpr fun h ↦
      (cubeShift hP hmL r h).elim hE.1 hE.2
    simp [B, Nat.add_sub_of_le (ha.trans hl), Nat.testBit_two_pow_sub_one, hC,
      Nat.lt_succ_of_le hmL]
  have hbit : (X 4).testBit (a - base) = true := layers E ha w hB 4 hc
  simp [hv] at hbit

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- Every window from 330696 to just below one million. Its last possible entry is 1000214. -/
lemma small {a : ℕ} (ha : 330696 ≤ a) (hu : a < 1000000) :
    ((Ico a (a + 216)).filter fun m ↦
    (¬ ∃ z : ℕ, m = z ^ 3) ∧
    ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3).card ≤ 4 := by
  exact finiteCheck (L := 1000214) (k := 1000) (r := 100) (by decide) ha
    (by omega) (by decide +kernel)

lemma evenTarget {t : ℕ} (hc : ¬ ∃ z : ℕ, 2 * t = z ^ 3)
    (hp : ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ 2 * t = p + y ^ 3) :
    (¬ ∃ z : ℕ, t = 4 * z ^ 3) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t - (2 * u + 1) ^ 3) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact hc ⟨2 * z, by ring⟩
  rintro ⟨u, h⟩
  have hd : Odd ((2 * u + 1) ^ 3) := Odd.pow ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hd
  have hpos := h.pos
  exact hp ⟨_, 2 * u + 1, h, h.odd_of_ne_two (by omega), by omega, by omega⟩

lemma oddTarget {t : ℕ} (hc : ¬ ∃ z : ℕ, 2 * t + 1 = z ^ 3)
    (hp : ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ 2 * t + 1 = p + y ^ 3) :
    (¬ ∃ z : ℕ, t = 4 * z ^ 3 + 6 * z ^ 2 + 3 * z) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t + 1 - 8 * (u + 1) ^ 3) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact hc ⟨2 * z + 1, by ring⟩
  rintro ⟨u, h⟩
  have hpos := h.pos
  have hcub : (2 * (u + 1)) ^ 3 = 8 * (u + 1) ^ 3 := by ring
  exact hp ⟨_, 2 * (u + 1), h, h.odd_of_ne_two (by omega), by omega, by omega⟩

lemma large (he : H1) (ho : H2) {a : ℕ} (ha : 1000000 ≤ a) :
    ((Ico a (a + 216)).filter fun m ↦
    (¬ ∃ z : ℕ, m = z ^ 3) ∧
    ¬ ∃ p y : ℕ, p.Prime ∧ Odd p ∧ 0 < y ∧ m = p + y ^ 3).card ≤ 4 := by
  let E := (Ico ((a + 1) / 2) ((a + 1) / 2 + 108)).filter fun t ↦
    (¬ ∃ z : ℕ, t = 4 * z ^ 3) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t - (2 * u + 1) ^ 3)
  let O := (Ico (a / 2) (a / 2 + 108)).filter fun t ↦
    (¬ ∃ z : ℕ, t = 4 * z ^ 3 + 6 * z ^ 2 + 3 * z) ∧
    ¬ ∃ u : ℕ, Nat.Prime (2 * t + 1 - 8 * (u + 1) ^ 3)
  have hE : E.card ≤ 2 := he _ (by omega)
  have hO : O.card ≤ 2 := ho _ (by omega)
  refine (card_le_card (t := E.image (fun t ↦ 2 * t) ∪ O.image (fun t ↦ 2 * t + 1)) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hE) (card_image_le.trans hO)))
  intro m hm
  obtain ⟨hm, hc, hp⟩ := mem_filter.mp hm
  obtain ⟨hl, hr⟩ := mem_Ico.mp hm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 := ⟨m / 2, by omega⟩
  · exact mem_union.mpr (.inl (mem_image.mpr
      ⟨t, mem_filter.mpr ⟨mem_Ico.mpr (by omega), evenTarget hc hp⟩, rfl⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr
      ⟨t, mem_filter.mpr ⟨mem_Ico.mpr (by omega), oddTarget hc hp⟩, rfl⟩))

theorem main : H1 → H2 → OMA.R_prime_plus_two_positive_cubes_R2.H2 := by
  intro he ho a ha
  exact (lt_or_ge a 1000000).elim (small ha) (large he ho)

end OMA.R_prime_plus_two_positive_cubes_R2_H2_R1
