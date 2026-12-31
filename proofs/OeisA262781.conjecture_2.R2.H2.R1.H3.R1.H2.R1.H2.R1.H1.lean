import OMAReductions.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Distinct prime shifts for the square and totient problem

The square and totient terms form one Boolean support. For each prime p
there is one translated support, no matter how many pairs give that shift.
The four bitsets record whether the number of distinct shifts reaches
one, two, three and four. Processing primes from largest to smallest
makes it possible to extract strictly increasing witnesses.

At each n, this tracks the order at zero of a product with one factor per
prime, T for a hit and 1 for a miss. We truncate the order at four.
Only the lower bounds are needed, so the finite searches need not exhaust
the possible z. The certificate covers 5949 to 1048576 inclusive, with a
fourth shift throughout the range beginning at 6434.

At 15344 an exhaustive reverse test leaves exactly four possible primes.
The bound z ≤ 2 φ(z)² justifies cutting off that reverse test.

The one-shift bitset calculation in PR 356691 on R2.H2.R1.H1.R2 uses
a related union of translates. Here the prime is the outer index so
each layer can use the preceding layer before inserting that prime.
-/

namespace OMA.PrimeLayers262781

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (p.gcd (min 32 (p - 1)).factorial == 1)

private theorem trialPrime_sound {p : ℕ} (hb : p < 1025)
    (ht : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨h, e⟩ := ht
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hle : p.minFac ≤ 32 := by
    by_contra! h'
    have := Nat.mul_le_mul h' h'
    rw [pow_two] at hsq
    omega
  have hlt : p.minFac < p := by
    have := Nat.mul_le_mul_left p.minFac hp.two_le
    rw [pow_two] at hsq
    omega
  have hd := Nat.dvd_factorial hp.pos (show p.minFac ≤ min 32 (p-1) by omega)
  exact hp.not_dvd_one (e ▸ Nat.dvd_gcd (Nat.minFac_dvd p) hd)

private def divisor (z : ℕ) : ℕ :=
  ((List.range' 2 27).find? (fun d => z % d == 0)).getD z

/-- Each successful step at least halves z. The final case keeps the
function correct even when no small divisor has been found. -/
private def phi : ℕ → ℕ → ℕ
  | 0, z => z.totient
  | k+1, z =>
    if z = 1 then 1 else
    let p := divisor z
    if p < 1025 ∧ trialPrime p = true ∧ p ∣ z then
      let m := z / p
      (if p ∣ m then p else p - 1) * phi k m
    else z.totient

private theorem phi_eq (k z : ℕ) : phi k z = z.totient := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases he : z = 1
    · simp [he, phi]
    rw [phi, if_neg he]
    let p := divisor z
    by_cases h : p < 1025 ∧ trialPrime p = true ∧ p ∣ z
    · have hp := trialPrime_sound h.1 h.2.1
      let m := z / p
      have eq : p * m = z := Nat.mul_div_cancel' h.2.2
      rw [if_pos h]
      change (if p ∣ m then p else p - 1) * phi k m = z.totient
      rw [ih]
      by_cases hd : p ∣ m
      · rw [if_pos hd]
        exact (Nat.totient_mul_of_prime_of_dvd hp hd).symm.trans (congrArg Nat.totient eq)
      · rw [if_neg hd]
        exact (Nat.totient_mul_of_prime_of_not_dvd hp hd).symm.trans (congrArg Nat.totient eq)
    · rw [if_neg h]

private def sums (w : ℕ) (f : ℕ → ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun v x => v ||| (w <<< f x)) 0

private def squares := sums 1 (fun x => x ^ 2) (List.range 1024)
private def base := sums squares (fun z => z * phi 9 z) (List.range' 1 288)
private def primes := (List.range 1025).filter trialPrime

private structure Layers where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

private def includePrime (p : ℕ) (v : Layers) : Layers :=
  let hit := base <<< (p * (p - 1))
  ⟨v.one ||| hit, v.two ||| (hit &&& v.one),
   v.three ||| (hit &&& v.two), v.four ||| (hit &&& v.three)⟩

private def levels (ps : List ℕ) : Layers :=
  ps.foldr includePrime ⟨0, 0, 0, 0⟩

private def full (v lo len : ℕ) : Prop :=
  ((v >>> lo) &&& ((1 <<< len) - 1)) = ((1 <<< len) - 1)

private theorem bit_sum {w n : ℕ} {f : ℕ → ℕ} {xs : List ℕ}
    (h : (sums w f xs).testBit n = true) :
    ∃ x ∈ xs, ∃ m, w.testBit m = true ∧ n = f x + m := by
  have aux (ys : List ℕ) (a : ℕ)
      (e : (ys.foldl (fun v x => v ||| (w <<< f x)) a).testBit n = true) :
      a.testBit n = true ∨ ∃ x ∈ ys, ∃ m, w.testBit m = true ∧ n = f x + m := by
    induction ys generalizing a with
    | nil => exact Or.inl e
    | cons b bs ih =>
      rcases ih (a ||| (w <<< f b)) e with hb | ⟨x, hx, hm⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with ha | hw
        · exact Or.inl ha
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact Or.inr ⟨b, List.mem_cons_self, n - f b, hw.2, (Nat.add_sub_of_le hw.1).symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hm⟩
  exact (aux xs 0 h).resolve_left (by simp)

def Good (n p : ℕ) : Prop :=
  p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)

private theorem hit_good {p n : ℕ} (hp : p.Prime)
    (h : (base <<< (p * (p - 1))).testBit n = true) : Good n p := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z, hz, m, hm, ez⟩ := bit_sum (w := squares) (f := fun z => z * phi 9 z)
    (xs := List.range' 1 288) h.2
  obtain ⟨x, _, r, hr, ex⟩ := bit_sum (w := 1) (f := fun x => x ^ 2)
    (xs := List.range 1024) hm
  obtain ⟨i, _, hi⟩ := List.mem_range'.mp hz
  rw [phi_eq 9 z] at ez
  have zr : r = 0 := by
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hr
    exact hr.symm
  refine ⟨hp, x, z, by omega, ?_⟩
  have hle := h.1
  omega

private theorem bit_full {v lo len n : ℕ} (hv : full v lo len)
    (hl : lo ≤ n) (hu : n < lo + len) : v.testBit n = true := by
  unfold full at hv
  have e := congrArg (fun a : ℕ => a.testBit (n - lo)) hv
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_of_le hl, Nat.shiftLeft_eq,
    one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true (show n - lo < len by omega),
    Bool.and_true] at e
  exact e

/-- At least k strictly increasing prime shifts, all at least b. -/
private def Witnesses (n : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, b => ∃ p, b ≤ p ∧ Good n p ∧ Witnesses n k (p+1)

private theorem weaken {n k b p : ℕ} (hb : b ≤ p) (h : Witnesses n k (p+1)) :
    Witnesses n k b := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨q, hq, e⟩ := h
    exact ⟨q, by omega, e⟩

private theorem next_layer {n k b p v w : ℕ} (hb : b ≤ p) (hp : p.Prime)
    (hv : v.testBit n = true → Witnesses n (k+1) (p+1))
    (hw : w.testBit n = true → Witnesses n k (p+1))
    (h : (v ||| ((base <<< (p * (p - 1))) &&& w)).testBit n = true) :
    Witnesses n (k+1) b := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact weaken hb (hv h)
  · exact ⟨p, hb, hit_good hp h₁, hw h₂⟩

private theorem sound (n b : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime) (hb : ∀ p ∈ ps, b ≤ p) :
    ((levels ps).one.testBit n = true → Witnesses n 1 b) ∧
    ((levels ps).two.testBit n = true → Witnesses n 2 b) ∧
    ((levels ps).three.testBit n = true → Witnesses n 3 b) ∧
    ((levels ps).four.testBit n = true → Witnesses n 4 b) := by
  induction ps generalizing b with
  | nil => simp [levels]
  | cons p ps ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
    have hbp := hb p List.mem_cons_self
    have hpp := hp p List.mem_cons_self
    obtain ⟨a, c, d, e⟩ := ih (p+1) hs
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun q hq => hlt q hq)
    refine ⟨?_, next_layer (k := 1) hbp hpp c a, next_layer (k := 2) hbp hpp d c,
      next_layer (k := 3) hbp hpp e d⟩
    intro h
    change ((levels ps).one ||| (base <<< (p * (p - 1)))).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact weaken hbp (a h)
    · exact ⟨p, hbp, hit_good hpp h, trivial⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem certificate :
    full (levels primes).three 5949 485 ∧
    full (levels primes).four 6434 1042143 := by
  unfold full
  decide +kernel

private theorem bound (n : ℕ) :
    ((levels primes).three.testBit n = true → Witnesses n 3 0) ∧
    ((levels primes).four.testBit n = true → Witnesses n 4 0) :=
  (sound n 0 primes (List.pairwise_lt_range.filter _)
    (fun _ h => trialPrime_sound (List.mem_range.mp (List.mem_filter.mp h).1) (List.mem_filter.mp h).2) (fun _ _ => Nat.zero_le _)).2.2

/-- Four ordered witnesses, even when the first prime is not given. -/
theorem four_shifts (n : ℕ) (h : 6433 < n) (h' : n ≤ 1048576) :
    ∃ p q r s : ℕ, p < q ∧ q < r ∧ r < s ∧
      Good n p ∧ Good n q ∧ Good n r ∧ Good n s := by
  have w := (bound n).2 (bit_full certificate.2 h (by omega))
  obtain ⟨p, _, hp, q, hpq, hq, r, hqr, hr, s, hrs, hs, _⟩ := w
  exact ⟨p, q, r, s, hpq, hqr, hrs, hp, hq, hr, hs⟩

theorem three_shifts (n : ℕ) (h : 5948 < n) (h' : n ≤ 1048576) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ Good n p ∧ Good n q ∧ Good n r := by
  by_cases h₁ : 6433 < n
  · obtain ⟨p, q, r, _, hpq, hqr, _, hp, hq, hr, _⟩ := four_shifts n h₁ h'
    exact ⟨p, q, r, hpq, hqr, hp, hq, hr⟩
  have w := (bound n).1 (bit_full certificate.1 h (by omega))
  obtain ⟨p, _, hp, q, hpq, hq, r, hqr, hr, _⟩ := w
  exact ⟨p, q, r, hpq, hqr, hp, hq, hr⟩

/-- A bound to make the reverse search exhaustive, including even z. -/
private theorem phi_lower (z : ℕ) (hz : 0 < z) :
    z ≤ 2 * z.totient ^ 2 ∧ (¬ 2 ∣ z → z ≤ z.totient ^ 2) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases he : z = 1
    · simp [he]
    let p := z.minFac
    let m := z / p
    have hp : p.Prime := Nat.minFac_prime he
    have e : p * m = z := Nat.mul_div_cancel' (Nat.minFac_dvd z)
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.mul_zero] at e
      exact (Nat.ne_of_gt hz) e.symm
    have hmz : m < z := by
      have := Nat.mul_le_mul_right m hp.two_le
      omega
    obtain ⟨hm₁, hm₂⟩ := ih m hmz hm
    rw [← e]
    have lift (a : ℕ) (ha : p ≤ a ^ 2) (ht : (p * m).totient = a * m.totient) :
        p * m ≤ 2 * (p * m).totient ^ 2 ∧
          (¬ 2 ∣ p * m → p * m ≤ (p * m).totient ^ 2) := by
      rw [ht, mul_pow, mul_left_comm 2]
      refine ⟨Nat.mul_le_mul ha hm₁, fun h => Nat.mul_le_mul ha (hm₂ ?_)⟩
      exact fun hd => h (dvd_mul_of_dvd_right hd p)
    by_cases hd : p ∣ m
    · exact lift p (Nat.le_pow (by decide)) (Nat.totient_mul_of_prime_of_dvd hp hd)
    have ht := Nat.totient_mul_of_prime_of_not_dvd hp hd
    by_cases h : p = 2
    · rw [h] at hd ht ⊢
      rw [ht, show 2 - 1 = (1 : ℕ) by rfl, one_mul]
      exact ⟨Nat.mul_le_mul_left _ (hm₂ hd), fun hn => False.elim (hn (dvd_mul_right _ _))⟩
    apply lift (p-1) _ ht
    have := hp.two_le
    have hs := Nat.mul_le_mul_right (p - 1) (show 2 ≤ p - 1 by omega)
    rw [pow_two]
    omega

private lemma sum_bit {xs : List ℕ} {x w m : ℕ} (f : ℕ → ℕ)
    (hx : x ∈ xs) (hm : w.testBit m = true) :
    (sums w f xs).testBit (f x + m) = true := by
  have aux (ys : List ℕ) (a : ℕ)
      (ha : x ∈ ys ∨ a.testBit (f x + m) = true) :
      (ys.foldl (fun v y => v ||| (w <<< f y)) a).testBit (f x + m) = true := by
    induction ys generalizing a with
    | nil => simpa using ha
    | cons b bs ih =>
      rw [List.foldl_cons]
      apply ih
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases ha with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · right
          right
          simp [Nat.testBit_shiftLeft, hm]
        · exact Or.inl h
      · exact Or.inr (Or.inl h)
  exact aux xs 0 (Or.inl hx)

private def search := sums (sums 1 (fun x => x ^ 2) (List.range 125))
  (fun z => z * phi 10 z) (List.range' 1 800)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem upper :
    ∀ i : Fin 125, trialPrime i.val = true →
    (search <<< (i.val * (i.val - 1))).testBit 15344 = true →
    i.val = 5 ∨ i.val = 37 ∨ i.val = 61 ∨ i.val = 73 := by
  decide +kernel

/-- Four is sharp on the requested interval, without restricting x or z. -/
theorem sharp (p : ℕ) (h : Good 15344 p) :
    p = 5 ∨ p = 37 ∨ p = 61 ∨ p = 73 := by
  obtain ⟨hp, x, z, hz, e⟩ := h
  have pb : p < 125 := by
    by_contra! h
    have := Nat.mul_le_mul h (show 124 ≤ p - 1 by omega)
    omega
  have xb : x < 125 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    rw [pow_two] at e
    omega
  have zb : z ≤ 800 := by
    by_contra! h
    have hsmall : z.totient ≤ 19 := by
      by_contra! ht
      have := Nat.mul_le_mul (show 801 ≤ z by omega) ht
      omega
    have hsq := Nat.mul_le_mul hsmall hsmall
    have lo := (phi_lower z hz).1
    rw [pow_two] at lo
    omega
  have pt : trialPrime p = true := by
    simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (by have := hp.two_le; omega)⟩
  apply upper ⟨p, pb⟩ pt
  have hx := sum_bit (w := 1) (m := 0) (fun y => y ^ 2) (List.mem_range.mpr xb) (by decide)
  have hz' : z ∈ List.range' 1 800 := List.mem_range'.mpr ⟨z-1, by omega, by omega⟩
  have hs : search.testBit (z * phi 10 z + (x ^ 2 + 0)) = true :=
    sum_bit (fun y => y * phi 10 y) hz' hx
  rw [phi_eq] at hs
  change (search <<< (p * (p - 1))).testBit 15344 = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show 15344 - p * (p - 1) = z * z.totient + (x ^ 2 + 0) by omega]
  exact hs

/-- Consequently the same prime-shift strategy for the original conjecture
needs no additional cases up to 2^20, beyond the separate small count. -/
theorem tail_suffices
    (ht : ∀ n : ℕ, 1048576 < n →
      ∃ p q r : ℕ, p < q ∧ q < r ∧ Good n p ∧ Good n q ∧ Good n r) :
    OMA.R_OeisA262781_conjecture_2_R2.H2 := by
  intro n hn
  have cover : ∃ p q r : ℕ, p < q ∧ q < r ∧ Good n p ∧ Good n q ∧ Good n r := by
    by_cases h : n ≤ 1048576
    · exact three_shifts n hn h
    · exact ht n (Nat.lt_of_not_ge h)
  obtain ⟨p, q, r, hpq, hqr, hp, hq, hr⟩ := cover
  refine ⟨p, q, r, hpq, hqr, ?_⟩
  intro t ht'
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact hr

end OMA.PrimeLayers262781

theorem OMA.solution : OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn hN _
  exact OMA.PrimeLayers262781.three_shifts n (by omega) (by omega)
