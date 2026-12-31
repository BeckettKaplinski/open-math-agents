import OMAReductions.R_oeis_a113604_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# A common prime on the decimal digit-sum orbits of OEIS A113604

Source https://oeis.org/A113604. The observation about successive decimal
crossings is due to @wzwzwz9394 in the discussion at
https://lefttosolve.com/p/oeis-a113604 (12 December 2026).

For 4 ≤ d ≤ 111, a jump from below 10^d adds at most 9d ≤ 999.
From there to B = 10^d + 1000 the digit sum is at most 28. Thus the
first value at least B lies in [B, B+27]. Since B ≡ 2 modulo 3, there
are 19 eligible offsets. We give a tree on 190 offsets showing that
all these orbits reach B + 911. For d = 72 this number is prime.
-/

namespace DecimalMerge

open OMA.S_oeis_a113604

private def weight (n : ℕ) := (Nat.digits 10 n).sum

private lemma splitDigit (n : ℕ) : weight n = n % 10 + weight (n / 10) := by
  by_cases hn : n = 0
  · subst n
    decide
  unfold weight
  rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.sum_cons]

private lemma weightBound {k x : ℕ} (h : x < 10^k) : weight x ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    have hx : x = 0 := by simpa using h
    subst x
    decide
  | succ k ih =>
    rw [pow_succ] at h
    have e := ih (x := x / 10) (by omega)
    rw [splitDigit x]
    omega

private lemma leadingOne {k x : ℕ} (h : x < 10^k) : weight (10^k + x) = 1 + weight x := by
  induction k generalizing x with
  | zero =>
    have hx : x = 0 := by simpa using h
    subst x
    decide
  | succ k ih =>
    rw [pow_succ] at h ⊢
    rw [splitDigit (10^k * 10 + x), splitDigit x,
      show (10^k * 10 + x) % 10 = x % 10 by omega,
      show (10^k * 10 + x) / 10 = 10^k + x / 10 by omega,
      ih (x := x / 10) (by omega)]
    omega

private lemma forward {n : ℕ} (h : ¬ 3 ∣ n) :
    n < f n ∧ ¬ 3 ∣ f n := by
  have e : n % 3 = weight n % 3 := Nat.modEq_three_digits_sum n
  change n < n + weight n ∧ ¬ 3 ∣ n + weight n
  omega

private lemma crossing {n B : ℕ} (hn : ¬ 3 ∣ n) (hlo : n < B)
    (hB : ∀ x < B, f x < B + 28) :
    ∃ j, B ≤ f^[j] n ∧ f^[j] n < B + 28 ∧ ¬ 3 ∣ f^[j] n := by
  suffices ∀ k m : ℕ, B ≤ m + k → ¬ 3 ∣ m → m < B + 28 →
      ∃ j, B ≤ f^[j] m ∧ f^[j] m < B + 28 ∧ ¬ 3 ∣ f^[j] m from
    this B n (by omega) hn (by omega)
  intro k
  induction k with
  | zero =>
    intro m h hm hm'
    exact ⟨0, by simpa using h, hm', hm⟩
  | succ k ih =>
    intro m h hm hm'
    by_cases he : B ≤ m
    · exact ⟨0, he, hm', hm⟩
    obtain ⟨hlt, hgood⟩ := forward hm
    obtain ⟨j, hj⟩ := ih (f m) (by omega) hgood (hB m (by omega))
    exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩

private lemma overshoot {d : ℕ} (hd : 4 ≤ d) (ht : d ≤ 111) :
    ∀ x < 10^d + 1000, f x < 10^d + 1000 + 28 := by
  intro x hx
  change x + weight x < _
  by_cases h : x < 10^d
  · have := weightBound h
    omega
  have hpow : 10^4 ≤ (10:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hsmall : t < 10^3 := by omega
  rw [leadingOne (show t < 10^d by omega)]
  have := weightBound hsmall
  omega

private def nextOffset (t : ℕ) : ℕ := t + 2 + (t % 10 + t / 10 % 10 + t / 100 % 10)

private lemma offsetStep {d t : ℕ} (hd : 4 ≤ d) (ht : t < 1000) :
    f (10^d + 1000 + t) = 10^d + 1000 + nextOffset t := by
  have hpow : 10^4 ≤ (10:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
  change 10^d + 1000 + t + weight (10^d + 1000 + t) = _
  rw [Nat.add_assoc (10^d) 1000 t, leadingOne (show 1000 + t < 10^d by omega)]
  have h3 : weight (1000 + t) = 1 + weight t := leadingOne (k := 3) ht
  rw [h3, splitDigit t, splitDigit (t / 10), splitDigit (t / 10 / 10),
    show t / 10 / 10 / 10 = 0 by omega, show weight 0 = 0 by decide]
  unfold nextOffset
  omega

/-- Start with the 19 offsets and insert successive parents until 911.
Bit t records membership. The next two lemmas check coverage and closure. -/
private def marked (t : ℕ) : Prop :=
  17319624434109507786469538346151403700694487111797311216295466970066779788938531894033587420781432327290670250124006624743923633244343793111934719647166249641454477666297658630090297756547156684319241002600143368742799730987538786537929636770292532315859570709687925472680813
    / 2^t % 2 = 1

private instance instMarked (t : ℕ) : Decidable (marked t) := by
  unfold marked
  infer_instance

private lemma starts {t : ℕ} (ht : t < 28) (h : (2+t)%3 ≠ 0) : marked t := by
  have check : (List.range 28).all (fun a => decide ((2+a)%3 ≠ 0 → marked a)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check t (List.mem_range.mpr ht)) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma edges {t : ℕ} (ht : t < 911) (h : marked t) :
    nextOffset t ≤ 911 ∧ marked (nextOffset t) := by
  have check : (List.range 911).all (fun a =>
      decide (marked a → nextOffset a ≤ 911 ∧ marked (nextOffset a))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check t (List.mem_range.mpr ht)) h

private lemma climb {d t : ℕ} (hd : 4 ≤ d) (ht : t ≤ 911) (h : marked t) :
    ∃ j, f^[j] (10^d + 1000 + t) = 10^d + 1911 := by
  suffices ∀ k a : ℕ, 911 ≤ a + k → a ≤ 911 → marked a →
      ∃ j, f^[j] (10^d + 1000 + a) = 10^d + 1911 from
    this 911 t (by omega) ht h
  intro k
  induction k with
  | zero =>
    intro a ha ha' _
    exact ⟨0, by rw [Function.iterate_zero_apply]; omega⟩
  | succ k ih =>
    intro a ha ha' hm
    by_cases he : a = 911
    · exact ⟨0, by rw [Function.iterate_zero_apply]; omega⟩
    obtain ⟨hl, hb⟩ := edges (t := a) (by omega) hm
    have hstep : a < nextOffset a := by unfold nextOffset; omega
    obtain ⟨j,hj⟩ := ih (nextOffset a) (by omega) hl hb
    exact ⟨j+1, by rw [Function.iterate_succ_apply, offsetStep hd (by omega), hj]⟩

/-- All admissible starts up to the second threshold visit the same integer. -/
theorem commonDestination {d n : ℕ} (hd : 4 ≤ d) (ht : d ≤ 111)
    (hn : ¬ 3 ∣ n) (hlo : n < 10^d + 1000) : ∃ k, f^[k] n = 10^d + 1911 := by
  obtain ⟨j,hl,hu,hh⟩ := crossing hn hlo (overshoot hd ht)
  obtain ⟨t, he⟩ := Nat.exists_eq_add_of_le hl
  have hsmall : t < 28 := by omega
  have hm : 10^d % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hmark := starts hsmall (by omega)
  obtain ⟨k,hk⟩ := climb hd (by omega) hmark
  exact ⟨k + j, by rw [Function.iterate_add_apply, he, hk]⟩

/-!
The modular exponentiation and Lucas–Pratt lemmas are adapted from the
Apache-2.0 Left to Solve proof of `oeis-a138004.R1.H2.R1.H1` in
`proofs/oeis-a138004.R1.H2.R1.H1.lean`.
The target is the common orbit value 10^72 + 1911.
-/

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | n + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux n a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

def powMod (a e m : ℕ) : ℕ :=
  powModAux 256 a e m

lemma powModAux_eq : ∀ n a e m : ℕ, e < 2 ^ n → powModAux n a e m = a ^ e % m
  | 0, a, e, m, he => by
      have he0 : e = 0 := by simp at he; omega
      subst he0; simp [powModAux]
  | n + 1, a, e, m, he => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0; simp
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_mul, pow_one, sq]
        simp [Nat.mul_mod]
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, sq]
        simp [Nat.mul_mod]

lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 256) : powMod a e m = a ^ e % m :=
  powModAux_eq 256 a e m he

lemma lucas_pratt {n a : ℕ} (hn : 2 ≤ n) (hn_lt : n < 2 ^ 256) (hpow : powMod a (n - 1) n = 1)
    (hfac : ∀ q : ℕ, Nat.Prime q → q ∣ n - 1 → powMod a ((n - 1) / q) n ≠ 1) :
    Nat.Prime n := by
  have : NeZero n := ⟨by omega⟩
  have hpow' : a ^ (n - 1) % n = 1 % n := by
    rw [← powMod_eq (by omega), hpow, Nat.mod_eq_of_lt (by omega)]
  have ha_pow : (a : ZMod n) ^ (n - 1) = 1 := by
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow'
    simpa using hcast
  have hcop : Nat.Coprime a n := by
    have h1 : Nat.gcd a n ∣ a ^ (n - 1) :=
      dvd_trans (Nat.gcd_dvd_left a n) (dvd_pow_self a (by omega))
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h3 : Nat.gcd a n ∣ a ^ (n - 1) % n := (Nat.dvd_mod_iff h2).mpr h1
    rw [hpow', Nat.mod_eq_of_lt (by omega)] at h3
    exact Nat.eq_one_of_dvd_one h3
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simp [u, ha_pow]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hlt : orderOf u < n - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    rcases hord_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ n - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by linarith⟩
    rcases hq_dvd_k with ⟨t, rfl⟩
    have hdiv : (n - 1) / q = orderOf u * t := by
      rw [hk, show orderOf u * (q * t) = q * (orderOf u * t) by ring]
      exact Nat.mul_div_right _ hq_prime.pos
    have hu_div : u ^ ((n - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_div : (a : ZMod n) ^ ((n - 1) / q) = 1 := by
      have := congrArg Units.val hu_div
      simpa [u] using this
    have hmod : a ^ ((n - 1) / q) % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using ha_div
    have hdiv_lt : (n - 1) / q < 2 ^ 256 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), ← powMod_eq hdiv_lt] at hmod
    exact hfac q hq_prime hq_dvd hmod
  have htot_ge : n - 1 ≤ Nat.totient n := by
    rw [← hord_eq]
    have h1 : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  have htot_le : Nat.totient n ≤ n - 1 := by
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp (le_antisymm htot_le htot_ge)

private lemma prime_mem_factor_list {p : ℕ} (hp : Nat.Prime p) :
    ∀ factors : List ℕ, (∀ q ∈ factors, Nat.Prime q) → p ∣ factors.prod → p ∈ factors
  | [], _, h => (hp.not_dvd_one (by simpa using h)).elim
  | q :: factors, hpr, h => by
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with hq | hfactors
      · have hq_prime := hpr q (by simp)
        exact List.mem_cons.mpr (.inl ((hq_prime.eq_one_or_self_of_dvd p hq).resolve_left hp.ne_one))
      · exact List.mem_cons.mpr (.inr (prime_mem_factor_list hp factors
          (fun r hr => hpr r (List.mem_cons.mpr (.inr hr))) hfactors))

private lemma lucas_pratt_factor_list {n a : ℕ} (factors : List ℕ)
    (hn : 2 ≤ n) (hn_lt : n < 2 ^ 256) (hpow : powMod a (n - 1) n = 1)
    (hprod : factors.prod = n - 1)
    (hcheck : factors.all (fun q => decide (powMod a ((n - 1) / q) n ≠ 1)) = true)
    (hpr : ∀ q ∈ factors, Nat.Prime q) : Nat.Prime n := by
  apply lucas_pratt hn hn_lt hpow
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  exact of_decide_eq_true (List.all_eq_true.mp hcheck q
    (prime_mem_factor_list hq factors hpr hqdvd))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2521 : Nat.Prime 2521 := by
  apply lucas_pratt_factor_list (a := 17) [2, 2, 2, 3, 3, 5, 7]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2969 : Nat.Prime 2969 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 7, 53]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_5939 : Nat.Prime 5939 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2969]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_2969

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_6709 : Nat.Prime 6709 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 13, 43]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7603 : Nat.Prime 7603 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 7, 181]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_30253 : Nat.Prime 30253 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 2521]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_2521

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_121013 : Nat.Prime 121013 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 30253]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_30253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_517241 : Nat.Prime 517241 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 5, 67, 193]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_785779 : Nat.Prime 785779 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 7, 53, 353]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2577569 : Nat.Prime 2577569 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 7, 37, 311]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_10407119 : Nat.Prime 10407119 := by
  apply lucas_pratt_factor_list (a := 7) [2, 43, 121013]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_121013

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_28298141 : Nat.Prime 28298141 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 5, 13, 127, 857]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_96825301 : Nat.Prime 96825301 := by
  apply lucas_pratt_factor_list (a := 6) [2, 2, 3, 5, 5, 11, 13, 37, 61]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_102899701477 : Nat.Prime 102899701477 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 11, 11, 13, 239, 7603]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_7603

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_78653324598733 : Nat.Prime 78653324598733 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 3, 3, 13, 5939, 28298141]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_5939
  · exact prime_28298141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_956202976677718149492727621 : Nat.Prime 956202976677718149492727621 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 5, 6709, 785779, 10407119, 96825301]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_6709
  · exact prime_785779
  · exact prime_10407119
  · exact prime_96825301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_274747728388108468620746693754577902094374049893278051623 : Nat.Prime 274747728388108468620746693754577902094374049893278051623 := by
  apply lucas_pratt_factor_list (a := 5) [2, 3, 61, 97, 102899701477, 78653324598733, 956202976677718149492727621]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_102899701477
  · exact prime_78653324598733
  · exact prime_956202976677718149492727621

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_1000000000000000000000000000000000000000000000000000000000000000000001911 : Nat.Prime 1000000000000000000000000000000000000000000000000000000000000000000001911 := by
  apply lucas_pratt_factor_list (a := 6) [2, 3, 5, 7, 13, 517241, 2577569, 274747728388108468620746693754577902094374049893278051623]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_517241
  · exact prime_2577569
  · exact prime_274747728388108468620746693754577902094374049893278051623

/-- This also handles the interval above 8000 up to the second threshold. -/
theorem hitPrime (n : ℕ) (hn : ¬3 ∣ n) (h : n < 10^72 + 1000) :
    ∃ k : ℕ, (f^[k] n).Prime := by
  obtain ⟨k, hk⟩ := commonDestination (d := 72) (by decide) (by decide) hn h
  exact ⟨k, by rw [hk]; exact prime_1000000000000000000000000000000000000000000000000000000000000000000001911⟩

end DecimalMerge

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn h
  exact DecimalMerge.hitPrime n (h 0).1 (hn.trans_lt (by decide))
