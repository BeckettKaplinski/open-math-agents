import OMAReductions.R_oeis_a350694_R1_H2_R1_H2_R1_H2_R1

/-!
# A350694. The sieve loss for 10300 < n ≤ 20600

For each prime d the three forbidden classes are zero and at most two
other residues. A constant nonzero form can be represented by repeating
zero. We count distinct residues for the density and remove their periodic
bit masks from the interval. This uses the same n, p and q in all three
forms, including when two forbidden residues agree.

For a prime above z, q is already below d². Either remaining type of
hit implies q ≤ (n+p-d²)/(p-1). The union of the two residue masks below
that cutoff therefore suffices for an upper bound. Each bit is counted
at most once for a fixed d, while different primes contribute separately.

The kernel checks both inequalities defining z, the cutoff for q and
the cross-multiplied integer bounds. The final interval is partitioned
by n/2. No estimate for the infinite tail is used.
-/

namespace A350694

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]

def rep (d : ℕ) := (2^(d*(8192/d+1))-1) / (2^d-1)

theorem rep_bit {d i : ℕ} (hd : 0 < d) (hi : i < 8192) :
    (rep d).testBit i = true ↔ d ∣ i := by
  let m := d*(8192/d+1)
  have hm : 8192 < m := by
    unfold m
    rw [Nat.mul_comm]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd
  have hpow : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hrep : 2^m + rep d = 2^d * rep d + 1 := by
    have hu : (2^d-1)*rep d = 2^m-1 :=
      Nat.mul_div_cancel' (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right d _))
    have hh : 1 ≤ (2:ℕ)^m := Nat.one_le_pow m 2 (by decide)
    calc
      _ = ((2^m-1)+1)+rep d := by rw [Nat.sub_add_cancel hh]
      _ = (2^d-1)*rep d + rep d + 1 := by rw [hu, Nat.add_right_comm]
      _ = ((2^d-1)+1)*rep d + 1 := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hpow.le]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← Nat.testBit_two_pow_add_gt (hi.trans hm), hrep, Nat.testBit_two_pow_mul_add _ hpow]
    by_cases h : i < d
    · rw [if_pos h, Nat.testBit_one_eq_true_iff_self_eq_zero,
        Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h]
    · have hrec := ih (i-d) (Nat.sub_lt (by omega) hd) (lt_of_le_of_lt (Nat.sub_le _ _) hi)
      rw [if_neg h]
      exact Iff.trans hrec (Nat.dvd_sub_iff_left (Nat.le_of_not_lt h) (dvd_refl d))

def stripe (d r : ℕ) := rep d <<< r

theorem stripe_bit {d i r : ℕ} (hd : 0 < d) (hi : i < 8192) (hr : r < d) :
    (stripe d r).testBit i = true ↔ i % d = r := by
  rw [stripe, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      rep_bit hd (by omega)]
  constructor
  · rintro ⟨hle, ⟨a, ha⟩⟩
    have he : i = d*a+r := by omega
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rintro rfl
    exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod _⟩

def cost (r s : ℕ) : ℕ := 1 + (if r = 0 then 0 else 1) + (if s = 0 ∨ s = r then 0 else 1)

theorem cost_card (r s : ℕ) : ({s, r, 0} : Finset ℕ).card = cost r s := by
  by_cases hr : r = 0
  · subst r
    by_cases hs : s = 0 <;> simp [cost, hs]
  by_cases hs : s = 0
  · subst s
    simp [cost, hr]
  by_cases he : s = r
  · subst s
    simp [cost, hr]
  simp [cost, hr, hs, he]

theorem cost_exact {d r s : ℕ} (good : ℕ → Prop) [DecidablePred good]
    (hr : r < d) (hs : s < d)
    (h : ∀ q : ℕ, q < d → (good q ↔ q ≠ 0 ∧ q ≠ r ∧ q ≠ s)) :
    ((Finset.range d).filter good).card = d - cost r s := by
  have hsub : ({s, r, 0} : Finset ℕ) ⊆ Finset.range d := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    exact Finset.mem_range.mpr (by omega)
  have heq : (Finset.range d).filter good = Finset.range d \ {s, r, 0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hq : q < d
    · simp only [h q hq]
      tauto
    · simp [hq]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_range, cost_card]

def pc : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 0 else 8192
  | k+1, x => if x = 0 then 0 else 1 + pc k (x &&& (x-1))

private theorem above_bit {x i j : ℕ} (hj : j < i) (hx : x.testBit j = true) :
    (x - 1).testBit i = x.testBit i := by
  induction i generalizing x j with
  | zero => omega
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    by_cases h : (x - 1) / 2 = x / 2
    · rw [h]
    cases j with
    | zero =>
      simp [Nat.testBit_zero] at hx
      omega
    | succ j =>
      rw [Nat.testBit_succ] at hx
      rw [show (x-1)/2 = x/2 - 1 by omega]
      exact ih (Nat.lt_of_succ_lt_succ hj) hx

theorem pc_bound (k x : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < 8192 ∧ x.testBit i = true) : s.card ≤ pc k x := by
  induction k generalizing x s with
  | zero =>
    rw [pc]
    split
    · subst x
      have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        simpa using (hs i hi).2
      simp [h]
    · have h : s ⊆ Finset.range 8192 :=
        fun i hi => Finset.mem_range.mpr (hs i hi).1
      simpa using Finset.card_le_card h
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    let j := s.min' hn
    have hj : j ∈ s := s.min'_mem hn
    have hx : x ≠ 0 := by
      rintro rfl
      simpa using (hs j hj).2
    rw [pc, if_neg hx]
    have h := ih (x &&& (x-1)) (s.erase j) (by
      intro i hi
      obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
      have hlt : j < i := lt_of_le_of_ne (s.min'_le i his) hij.symm
      exact ⟨(hs i his).1, by simp [above_bit hlt (hs j hj).2, (hs i his).2]⟩)
    rw [Finset.card_erase_of_mem hj] at h
    omega

abbrev Hit (n p d q : ℕ) :=
  let r := n-p*q
  (d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ r ∧ d ∣ r) ∨ (d^2 ≤ r+p+q ∧ d ∣ r+p+q)

theorem hit_bound {n p d q : ℕ} (hp : 3 ≤ p) (hq : p*q ≤ n) (hd : q < d^2)
    (hit : Hit n p d q) :
    q ≤ (n+p-d*d)/(p-1) ∧
      ¬ ((n : ZMod d) - (p : ZMod d)*q ≠ 0 ∧ (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0) := by
  have hmax : d^2 ≤ n-p*q+p+q := by
    rcases hit with h | h | h <;> omega
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm q, Nat.sub_mul, one_mul]
    rw [pow_two] at hmax
    omega
  · rintro ⟨h₁, h₂⟩
    rcases hit with h | h | h
    · exact hd.not_ge h.1
    · have he := (ZMod.natCast_eq_zero_iff _ _).mpr h.2
      rw [Nat.cast_sub hq, Nat.cast_mul] at he
      exact h₁ he
    · have he := (ZMod.natCast_eq_zero_iff _ _).mpr h.2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hq, Nat.cast_mul] at he
      exact h₂ (by linear_combination he)

def pick (n : ℕ) : ℕ :=
  if n % 3 ≠ 0 then 3 else if n % 5 ≠ 0 then 5 else
    if n % 7 ≠ 0 then 7 else if n % 11 ≠ 0 then 11 else 13

theorem pick_eq {n p : ℕ} (hlo : 10300 < n) (hhi : n ≤ 20600) (he : Even n)
    (hp : p.Prime) (hnp : ¬ p ∣ n) (hp3 : 3 ≤ p)
    (hmin : ∀ d : ℕ, d.Prime → d < p → d ∣ n) : p = pick n := by
  have hu : p ≤ 13 := by
    by_contra! h
    have h2 : 2 ∣ n := even_iff_two_dvd.mp he
    have h6 : 6 ∣ n := Nat.lcm_dvd h2 (hmin 3 (by decide) (by omega))
    have h30 : 30 ∣ n := Nat.lcm_dvd h6 (hmin 5 (by decide) (by omega))
    have h210 : 210 ∣ n := Nat.lcm_dvd h30 (hmin 7 (by decide) (by omega))
    have h2310 : 2310 ∣ n := Nat.lcm_dvd h210 (hmin 11 (by decide) (by omega))
    have h30030 : 30030 ∣ n := Nat.lcm_dvd h2310 (hmin 13 (by decide) h)
    have := Nat.le_of_dvd (by omega : 0 < n) h30030
    omega
  have options : ∀ k ≤ 13, 3 ≤ k → Nat.Prime k →
      k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 := by decide
  have h3 : 3 < p → 3 ∣ n := hmin 3 (by decide)
  have h5 : 5 < p → 5 ∣ n := hmin 5 (by decide)
  have h7 : 7 < p → 7 ∣ n := hmin 7 (by decide)
  have h11 : 11 < p → 11 ∣ n := hmin 11 (by decide)
  unfold pick
  rcases options p hu hp3 hp with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem z_eq {n z : ℕ} (h1 : z^11 ≤ n^5) (h2 : n^5 < (z+1)^11) :
    Nat.nthRoot 11 (n^5) = z :=
  Nat.nthRoot_eq_of_le_of_lt h1 h2

def res (d b c : ℕ) : ℕ :=
  if b % d = 0 then 0 else (c * (b ^ (d-2))) % d

def first (n p d : ℕ) := res d p n
def second (n p d : ℕ) := res d (p-1) (n+p)

theorem res_iff {b c d q : ℕ} (hd : d.Prime)
    (hzero : d ∣ b → ¬ d ∣ c ∧ q % d ≠ 0) :
    (c : ZMod d) - (b : ZMod d)*q ≠ 0 ↔ q % d ≠ res d b c := by
  let _ : Fact d.Prime := ⟨hd⟩
  rw [res, sub_ne_zero]
  split
  next hb =>
    have hdv := Nat.dvd_iff_mod_eq_zero.mpr hb
    rw [(ZMod.natCast_eq_zero_iff b d).mpr hdv, zero_mul]
    exact iff_of_true (mt (ZMod.natCast_eq_zero_iff c d).mp (hzero hdv).1) (hzero hdv).2
  next hb =>
    have hb' : (b : ZMod d) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff b d).mp (mt Nat.dvd_iff_mod_eq_zero.mp hb)
    have hu : (b : ZMod d) ^ (d-2) * b = 1 := by
      have hd2 := hd.two_le
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega, ZMod.pow_card_sub_one_eq_one hb']
    apply not_congr
    change _ ↔ q ≡ c * b ^ (d-2) [MOD d]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow]
    have hinv : (b : ZMod d) * ((c : ZMod d) * (b : ZMod d) ^ (d-2)) = c := by
      rw [mul_comm, mul_assoc, hu, mul_one]
    constructor
    · intro h
      exact mul_left_cancel₀ hb' (h.symm.trans hinv.symm)
    · intro h
      rw [h, hinv]

theorem res_pair_of {n p d q : ℕ} (hd : d.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hnp : ¬ p ∣ n) (hc : Nat.Coprime (p-1) (n+1)) (h : q % d ≠ 0 ∨ p < d) :
    ((n : ZMod d) - (p : ZMod d)*q ≠ 0 ∧ (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0) ↔
      q % d ≠ first n p d ∧ q % d ≠ second n p d := by
  have ha : d ∣ p → ¬ d ∣ n ∧ q % d ≠ 0 := by
    intro hdp
    have he := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdp
    subst d
    exact ⟨hnp, h.resolve_right (lt_irrefl _)⟩
  have hb : d ∣ p-1 → ¬ d ∣ n+p ∧ q % d ≠ 0 := by
    intro hdp
    have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) hdp
    refine ⟨?_, h.resolve_right (by omega)⟩
    intro hdn
    rw [show n+p = (n+1)+(p-1) by omega] at hdn
    have hg := Nat.dvd_gcd hdp ((Nat.dvd_add_iff_left hdp).mpr hdn)
    rw [hc.gcd_eq_one] at hg
    exact hd.not_dvd_one hg
  have h₂ := res_iff hd hb
  rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at h₂
  exact and_congr (res_iff hd ha) h₂

theorem res_pair {n p d q : ℕ} (hd : d.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hnp : ¬ p ∣ n) (hc : Nat.Coprime (p-1) (n+1)) (hpd : p < d) :
    ((n : ZMod d) - (p : ZMod d)*q ≠ 0 ∧ (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0) ↔
      q % d ≠ first n p d ∧ q % d ≠ second n p d :=
  res_pair_of hd hp hp3 hnp hc (Or.inr hpd)

theorem res_good {n p d q : ℕ} (hd : d.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hnp : ¬ p ∣ n) (hc : Nat.Coprime (p-1) (n+1)) :
    ((q : ZMod d) ≠ 0 ∧ (n : ZMod d) - (p : ZMod d)*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0) ↔
      q % d ≠ 0 ∧ q % d ≠ first n p d ∧ q % d ≠ second n p d := by
  have hq : (q : ZMod d) ≠ 0 ↔ q % d ≠ 0 :=
    not_congr ((ZMod.natCast_eq_zero_iff q d).trans Nat.dvd_iff_mod_eq_zero)
  rw [hq]
  exact and_congr_right fun h => res_pair_of hd hp hp3 hnp hc (Or.inl h)

def bands (n p d : ℕ) := stripe d (first n p d) ||| stripe d (second n p d)

def mask (z u : ℕ) := (2^(u+1) - 1) ^^^ (2^(z+1) - 1)

def dropBad (n p d x : ℕ) := x ^^^ (x &&& (rep d ||| bands n p d))

def upper (n p d x : ℕ) :=
  pc 10 (x &&& bands n p d &&& (2^((n+p-d*d)/(p-1)+1)-1))

def scan (n p z : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, a, b, h => decide (2*h*b ≤ a)
  | d::ds, x, a, b, h =>
    if d ≤ z then scan n p z ds (dropBad n p d x) (a*(d-cost (first n p d) (second n p d))) (b*d) h
    else scan n p z ds x a b (h + upper n p d x)

def check (n z : ℕ) : Bool :=
  let p := pick n
  let u := (n-z-1)/p
  decide (p ≤ z) && decide (z < 144) && decide (z^11 ≤ n^5) && decide (n^5 < (z+1)^11) && decide (u < (z+1)^2) &&
    scan n p z primes (mask z u) (u-z) 1 0

def block (l z : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => block l z k && check (l + 2*k) z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem plist : primes.toFinset = (Finset.range 144).filter Nat.Prime := by decide +kernel
theorem nodup : primes.Nodup := by decide +kernel

abbrev Good (n p d q : ℕ) := d.Prime →
  (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧ (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0

abbrev localA (n p d : ℕ) : ℚ :=
  if d.Prime then (((Finset.range d).filter (Good n p d)).card : ℚ) / d else 1

abbrev survivors (n p z : ℕ) :=
  let I := Finset.Icc (z+1) ((n-z-1)/p)
  let good := fun d q : ℕ => d.Prime →
    (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧ (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
  let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
  S (z+1)

def weight (n p z d : ℕ) : ℚ := if d ≤ z then localA n p d else 1
def score (n p z d : ℕ) : ℕ :=
  if d ≤ z then 0 else ((survivors n p z).filter (Hit n p d)).card

def Covers (n p z x : ℕ) := ∀ q ∈ survivors n p z, q < 8192 ∧ x.testBit q = true

theorem res_lt {d : ℕ} (hd : d.Prime) (b c : ℕ) : res d b c < d := by
  unfold res
  split
  · exact hd.pos
  · exact Nat.mod_lt _ hd.pos

theorem bands_bit {d q : ℕ} (n p : ℕ) (hd : d.Prime) (hq : q < 8192) :
    (bands n p d).testBit q = true ↔ q % d = first n p d ∨ q % d = second n p d := by
  unfold bands first second
  rw [Nat.testBit_or, Bool.or_eq_true, stripe_bit hd.pos hq (res_lt hd p n),
    stripe_bit hd.pos hq (res_lt hd (p-1) (n+p))]

structure Setup (n p z : ℕ) : Prop where
  hi : n ≤ 20600
  prime : p.Prime
  ge : 3 ≤ p
  nd : ¬ p ∣ n
  cop : Nat.Coprime (p-1) (n+1)
  pz : p ≤ z
  zlt : z < 144
  cut : (n-z-1)/p < (z+1)^2

variable {n p z d x : ℕ}

theorem start_cover (H : Setup n p z) : Covers n p z (mask z ((n-z-1)/p)) := by
  intro q hq
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hpq := (Nat.le_div_iff_mul_le H.prime.pos).mp hu
  have ht := Nat.mul_le_mul_left q H.ge
  have hi := H.hi
  refine ⟨by omega, ?_⟩
  rw [mask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true (Nat.lt_succ_of_le hu), decide_eq_false (not_lt.mpr hl)]
  rfl

theorem local_eq (H : Setup n p z) (hd : d.Prime) :
    localA n p d = ((d-cost (first n p d) (second n p d) : ℕ) : ℚ) / d := by
  have c : ((Finset.range d).filter (Good n p d)).card =
      d-cost (first n p d) (second n p d) := by
    apply cost_exact _ (res_lt hd p n) (res_lt hd (p-1) (n+p))
    intro q hq
    rw [Good, imp_iff_right hd, res_good hd H.prime H.ge H.nd H.cop, Nat.mod_eq_of_lt hq]
    rfl
  rw [localA, if_pos hd, c]

theorem next_cover (H : Setup n p z) (hd : d.Prime) (hz : d ≤ z) (hx : Covers n p z x) :
    Covers n p z (dropBad n p d x) := by
  intro q hq
  obtain ⟨hq8, hbit⟩ := hx q hq
  have hg := (Finset.mem_filter.mp hq).2 d (Finset.mem_range.mpr (Nat.lt_succ_of_le hz)) hd
  obtain ⟨h0, h1, h2⟩ := (res_good hd H.prime H.ge H.nd H.cop).mp hg
  have h3 : (rep d).testBit q = false := by
    rw [← Bool.not_eq_true, rep_bit hd.pos hq8, Nat.dvd_iff_mod_eq_zero]
    exact h0
  have h4 : (bands n p d).testBit q = false := by
    rw [← Bool.not_eq_true, bands_bit n p hd hq8]
    exact not_or.mpr ⟨h1,h2⟩
  refine ⟨hq8, ?_⟩
  rw [dropBad, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hbit, h3, h4]
  rfl

theorem score_le (H : Setup n p z) (hd : d.Prime) (hz : ¬d ≤ z) (hx : Covers n p z x) :
    score n p z d ≤ upper n p d x := by
  rw [score, if_neg hz, upper]
  apply pc_bound
  intro q hq
  obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq8, hbit⟩ := hx q hm
  have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hpq : p*q ≤ n := by
    rw [Nat.mul_comm]
    exact ((Nat.le_div_iff_mul_le H.prime.pos).mp hu).trans (by omega)
  have hqd := lt_of_le_of_lt hu (H.cut.trans_le (Nat.pow_le_pow_left (by omega : z+1 ≤ d) 2))
  obtain ⟨hlim, hne⟩ := hit_bound H.ge hpq hqd hh
  have hb : (bands n p d).testBit q = true := by
    rw [bands_bit n p hd hq8]
    by_contra h
    exact hne ((res_pair hd H.prime H.ge H.nd H.cop (H.pz.trans_lt (by omega))).mpr
      (not_or.mp h))
  refine ⟨hq8, ?_⟩
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hbit, hb,
    decide_eq_true (Nat.lt_succ_of_le hlim)]
  rfl

/-- At each small prime the two accumulators record the local density exactly.
At each larger prime the new hit count is an upper bound, even if the list is
not sorted. Every intermediate mask still contains all final survivors. -/
theorem scan_sound (H : Setup n p z) (ds : List ℕ) (hn : ds.Nodup)
    (hp : ∀ d ∈ ds, Nat.Prime d) (a b h x : ℕ) (hb : 0 < b) (hx : Covers n p z x)
    (hcheck : scan n p z ds x a b h = true) :
    2 * ((↑(h + ∑ d ∈ ds.toFinset, score n p z d)) : ℚ) ≤
      (a : ℚ) / b * ∏ d ∈ ds.toFinset, weight n p z d := by
  induction ds generalizing a b h x with
  | nil =>
    simp only [scan, decide_eq_true_eq] at hcheck
    simp only [List.toFinset_nil, Finset.sum_empty, add_zero, Finset.prod_empty, mul_one]
    rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℚ) < b)]
    exact_mod_cast hcheck
  | cons d ds ih =>
    obtain ⟨hdn, hn'⟩ := List.nodup_cons.mp hn
    have hd := hp d List.mem_cons_self
    have hds : ∀ k ∈ ds, Nat.Prime k := fun k hk => hp k (List.mem_cons_of_mem _ hk)
    have hnot : d ∉ ds.toFinset := by simpa using hdn
    rw [List.toFinset_cons, Finset.sum_insert hnot, Finset.prod_insert hnot]
    by_cases hz : d ≤ z
    · rw [scan, if_pos hz] at hcheck
      have he := ih hn' hds _ _ _ _ (Nat.mul_pos hb hd.pos) (next_cover H hd hz hx) hcheck
      rw [show score n p z d = 0 by simp [score, hz], zero_add, weight, if_pos hz,
        local_eq H hd, ← mul_assoc, div_mul_div_comm]
      simpa only [Nat.cast_mul] using he
    · rw [scan, if_neg hz] at hcheck
      have he := ih hn' hds _ _ _ _ hb hx hcheck
      rw [weight, if_neg hz, one_mul]
      refine le_trans ?_ he
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Nat.cast_le.mpr
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add_left (score_le H hd hz hx) h) _

theorem weight_prod (H : Setup n p z) :
    (∏ d ∈ primes.toFinset, weight n p z d) =
      ∏ d ∈ Finset.range (z+1), localA n p d := by
  rw [plist]
  let f := fun d : ℕ => (((Finset.range d).filter (Good n p d)).card : ℚ) / d
  calc
    _ = ∏ d ∈ (Finset.range (z+1)).filter Nat.Prime, weight n p z d := by
      symm
      apply Finset.prod_subset
      · exact Finset.filter_subset_filter _ (Finset.range_mono H.zlt)
      · intro d hd hn
        apply if_neg
        intro hle
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
          (Finset.mem_filter.mp hd).2⟩)
    _ = ∏ d ∈ (Finset.range (z+1)).filter Nat.Prime, f d := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hz, hp⟩ := Finset.mem_filter.mp hd
      rw [weight, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hz)), localA, if_pos hp]
    _ = _ := by rw [Finset.prod_filter]

theorem sum_bound (H : Setup n p z) :
    (∑ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ((survivors n p z).filter (Hit n p d)).card) ≤ ∑ d ∈ primes.toFinset, score n p z d := by
  have hsq : n.sqrt < 144 := Nat.sqrt_lt.mpr (H.hi.trans_lt (by decide))
  let s := (Finset.Ioc z n.sqrt).filter Nat.Prime
  calc
    _ = ∑ d ∈ s, score n p z d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (if_neg (not_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · rw [plist]
        intro d hd
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.mem_Ioc.mp hm).2.trans_lt hsq), hp⟩
      · exact fun _ _ _ => Nat.zero_le _

theorem bound (H : Setup n p z)
    (hs : scan n p z primes (mask z ((n-z-1)/p)) ((n-z-1)/p-z) 1 0 = true) :
    2 * (↑(∑ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ((survivors n p z).filter (Hit n p d)).card) : ℚ) ≤
      ((Finset.Icc (z+1) ((n-z-1)/p)).card : ℚ) * ∏ d ∈ Finset.range (z+1), localA n p d := by
  have hall : ∀ d ∈ primes, Nat.Prime d := by
    intro d hd
    have hm := List.mem_toFinset.mpr hd
    rw [plist] at hm
    exact (Finset.mem_filter.mp hm).2
  have h := scan_sound H primes nodup hall _ _ _ _ (by decide : 0 < 1) (start_cover H) hs
  rw [zero_add, Nat.cast_one, div_one, weight_prod H] at h
  rw [Nat.card_Icc, Nat.add_sub_add_right]
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_bound H)) (by norm_num)) h

def Span (l r : ℕ) : Prop := ∀ j : ℕ, l ≤ j → j < r → ∃ z, check (2*j) z = true

theorem Span.join {l m r : ℕ} (a : Span l m) (b : Span m r) : Span l r := by
  intro j hj hj'
  by_cases h : j < m
  · exact a j hj h
  · exact b j (le_of_not_gt h) hj'

theorem block_span (l z k : ℕ) (h : block (2*l) z k = true) : Span l (l+k) := by
  induction k with
  | zero => intro j hl hr; omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    intro j hl hr
    by_cases hj : j < l + k
    · exact ih h.1 j hl hj
    · refine ⟨z, ?_⟩
      rw [show j = l+k by omega, Nat.mul_add]
      exact h.2

theorem from_span (proved : Span 5151 10301) :
    OMA.R_oeis_a350694_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hlo hhi he hp hnp hp3 hmin _hsq hc
  have hn : n = 2*(n/2) := by obtain ⟨m, hm⟩ := he; omega
  obtain ⟨z, hz⟩ := proved (n/2) (by omega) (by omega)
  rw [← hn] at hz
  simp only [check, ← pick_eq hlo hhi he hp hnp hp3 hmin, Bool.and_eq_true,
    decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨hpz, hzlt⟩, h1⟩, h2⟩, hcut⟩, hscan⟩ := hz
  rw [z_eq h1 h2]
  exact bound ⟨hhi, hp, hp3, hnp, hc, hpz, hzlt, hcut⟩ hscan

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab0 : Span 5151 5204 := by
  apply block_span 5151 66 53
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab1 : Span 5204 5284 := by
  apply block_span 5204 67 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab2 : Span 5284 5364 := by
  apply block_span 5284 67 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab3 : Span 5364 5377 := by
  apply block_span 5364 67 13
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab4 : Span 5377 5457 := by
  apply block_span 5377 68 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab5 : Span 5457 5537 := by
  apply block_span 5457 68 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab6 : Span 5537 5552 := by
  apply block_span 5537 68 15
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab7 : Span 5552 5632 := by
  apply block_span 5552 69 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab8 : Span 5632 5712 := by
  apply block_span 5632 69 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab9 : Span 5712 5731 := by
  apply block_span 5712 69 19
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab10 : Span 5731 5811 := by
  apply block_span 5731 70 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab11 : Span 5811 5891 := by
  apply block_span 5811 70 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab12 : Span 5891 5913 := by
  apply block_span 5891 70 22
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab13 : Span 5913 5993 := by
  apply block_span 5913 71 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab14 : Span 5993 6073 := by
  apply block_span 5993 71 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab15 : Span 6073 6097 := by
  apply block_span 6073 71 24
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab16 : Span 6097 6177 := by
  apply block_span 6097 72 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab17 : Span 6177 6257 := by
  apply block_span 6177 72 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab18 : Span 6257 6285 := by
  apply block_span 6257 72 28
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab19 : Span 6285 6365 := by
  apply block_span 6285 73 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab20 : Span 6365 6445 := by
  apply block_span 6365 73 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab21 : Span 6445 6476 := by
  apply block_span 6445 73 31
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab22 : Span 6476 6556 := by
  apply block_span 6476 74 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab23 : Span 6556 6636 := by
  apply block_span 6556 74 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab24 : Span 6636 6670 := by
  apply block_span 6636 74 34
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab25 : Span 6670 6750 := by
  apply block_span 6670 75 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab26 : Span 6750 6830 := by
  apply block_span 6750 75 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab27 : Span 6830 6867 := by
  apply block_span 6830 75 37
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab28 : Span 6867 6947 := by
  apply block_span 6867 76 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab29 : Span 6947 7027 := by
  apply block_span 6947 76 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab30 : Span 7027 7068 := by
  apply block_span 7027 76 41
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab31 : Span 7068 7148 := by
  apply block_span 7068 77 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab32 : Span 7148 7228 := by
  apply block_span 7148 77 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab33 : Span 7228 7271 := by
  apply block_span 7228 77 43
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab34 : Span 7271 7351 := by
  apply block_span 7271 78 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab35 : Span 7351 7431 := by
  apply block_span 7351 78 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab36 : Span 7431 7478 := by
  apply block_span 7431 78 47
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab37 : Span 7478 7558 := by
  apply block_span 7478 79 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab38 : Span 7558 7638 := by
  apply block_span 7558 79 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab39 : Span 7638 7688 := by
  apply block_span 7638 79 50
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab40 : Span 7688 7768 := by
  apply block_span 7688 80 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab41 : Span 7768 7848 := by
  apply block_span 7768 80 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab42 : Span 7848 7901 := by
  apply block_span 7848 80 53
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab43 : Span 7901 7981 := by
  apply block_span 7901 81 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab44 : Span 7981 8061 := by
  apply block_span 7981 81 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab45 : Span 8061 8117 := by
  apply block_span 8061 81 56
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab46 : Span 8117 8197 := by
  apply block_span 8117 82 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab47 : Span 8197 8277 := by
  apply block_span 8197 82 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab48 : Span 8277 8336 := by
  apply block_span 8277 82 59
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab49 : Span 8336 8416 := by
  apply block_span 8336 83 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab50 : Span 8416 8496 := by
  apply block_span 8416 83 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab51 : Span 8496 8559 := by
  apply block_span 8496 83 63
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab52 : Span 8559 8639 := by
  apply block_span 8559 84 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab53 : Span 8639 8719 := by
  apply block_span 8639 84 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab54 : Span 8719 8784 := by
  apply block_span 8719 84 65
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab55 : Span 8784 8864 := by
  apply block_span 8784 85 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab56 : Span 8864 8944 := by
  apply block_span 8864 85 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab57 : Span 8944 9013 := by
  apply block_span 8944 85 69
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab58 : Span 9013 9093 := by
  apply block_span 9013 86 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab59 : Span 9093 9173 := by
  apply block_span 9093 86 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab60 : Span 9173 9246 := by
  apply block_span 9173 86 73
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab61 : Span 9246 9326 := by
  apply block_span 9246 87 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab62 : Span 9326 9406 := by
  apply block_span 9326 87 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab63 : Span 9406 9481 := by
  apply block_span 9406 87 75
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab64 : Span 9481 9561 := by
  apply block_span 9481 88 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab65 : Span 9561 9641 := by
  apply block_span 9561 88 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab66 : Span 9641 9720 := by
  apply block_span 9641 88 79
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab67 : Span 9720 9800 := by
  apply block_span 9720 89 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab68 : Span 9800 9880 := by
  apply block_span 9800 89 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab69 : Span 9880 9960 := by
  apply block_span 9880 89 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab70 : Span 9960 9962 := by
  apply block_span 9960 89 2
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab71 : Span 9962 10042 := by
  apply block_span 9962 90 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab72 : Span 10042 10122 := by
  apply block_span 10042 90 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab73 : Span 10122 10202 := by
  apply block_span 10122 90 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab74 : Span 10202 10207 := by
  apply block_span 10202 90 5
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab75 : Span 10207 10287 := by
  apply block_span 10207 91 80
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem slab76 : Span 10287 10301 := by
  apply block_span 10287 91 14
  decide +kernel

theorem all_checked : Span 5151 10301 :=
  (Span.join (Span.join (Span.join (Span.join (Span.join
    (Span.join (Span.join slab0 slab1) (Span.join slab2 slab3))
    (Span.join (Span.join slab4 slab5) (Span.join slab6 slab7))) (Span.join
    (Span.join (Span.join slab8 slab9) (Span.join slab10 slab11))
    (Span.join (Span.join slab12 slab13) (Span.join slab14 slab15)))) (Span.join (Span.join
    (Span.join (Span.join slab16 slab17) (Span.join slab18 slab19))
    (Span.join (Span.join slab20 slab21) (Span.join slab22 slab23))) (Span.join
    (Span.join (Span.join slab24 slab25) (Span.join slab26 slab27))
    (Span.join (Span.join slab28 slab29) (Span.join slab30 slab31))))) (Span.join (Span.join (Span.join
    (Span.join (Span.join slab32 slab33) (Span.join slab34 slab35))
    (Span.join (Span.join slab36 slab37) (Span.join slab38 slab39))) (Span.join
    (Span.join (Span.join slab40 slab41) (Span.join slab42 slab43))
    (Span.join (Span.join slab44 slab45) (Span.join slab46 slab47)))) (Span.join (Span.join
    (Span.join (Span.join slab48 slab49) (Span.join slab50 slab51))
    (Span.join (Span.join slab52 slab53) (Span.join slab54 slab55))) (Span.join
    (Span.join (Span.join slab56 slab57) (Span.join slab58 slab59))
    (Span.join (Span.join slab60 slab61) (Span.join slab62 slab63)))))) (Span.join (Span.join
    (Span.join (Span.join slab64 slab65) (Span.join slab66 slab67))
    (Span.join (Span.join slab68 slab69) (Span.join slab70 slab71))) (Span.join
    (Span.join (Span.join slab72 slab73) (Span.join slab74 slab75)) slab76)))

end A350694

theorem OMA.solution : OMA.R_oeis_a350694_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact A350694.from_span A350694.all_checked
