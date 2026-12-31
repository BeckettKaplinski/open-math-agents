import OMAReductions.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Hasler's conjecture, exclusion for the cofactor interval 33 through 75.
Based on the reduction of @anuragbhatnagar (in particular the Lucas argument),
and the earlier reductions by @thepigeonslastflight and @DavidHallgren.
We check all numerical certificates in the kernel.
-/

namespace HaslerInterval

open OMA.R_oeis_a000215_R2

/-- Read three bits of the exponent at each step. -/
private def power (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => if n = 0 then 1 else (power m a k (n/8) ^ 8 * a ^ (n%8)) % m

private theorem power_cast (m a k n : ℕ) (h : n < 8^k) :
    (power m a k n : ZMod m) = (a : ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [power, this]
  | succ k ih =>
    rw [power]
    split
    · rename_i hn
      simp [hn]
    · have hn : n / 8 < 8^k := by rw [pow_succ] at h; omega
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hn, Nat.cast_pow,
        ← pow_mul, ← pow_add]
      congr 1
      omega

private def cert (n a : ℕ) (fs : List ℕ) : Bool :=
  n - 1 == fs.prod && power n a 52 (n-1) == 1 &&
    fs.all (fun q => power n a 52 ((n-1)/q) != 1)

private theorem lucas (n a : ℕ) (fs : List ℕ) (primes : ∀ q ∈ fs, Nat.Prime q)
    (hn : 1 < n ∧ n < 8^52) (test : cert n a fs = true) : Nat.Prime n := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at test
  obtain ⟨⟨fac, full⟩, proper⟩ := test
  have n1 := hn.1
  have n2 := hn.2
  apply lucas_primality n a
  · rw [← power_cast n a 52 (n-1) (by omega), full, Nat.cast_one]
  intro q hq hd
  rw [fac] at hd
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd (s := (fs : Multiset ℕ)) hd
  have hmem : q ∈ fs := (Nat.dvd_prime (primes r hr)).mp hqr |>.resolve_left hq.ne_one ▸ hr
  specialize proper q hmem
  have he : (n-1)/q < 8^52 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← power_cast n a 52 _ he]
  intro h
  apply proper
  have hpos : (n-1)/q ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) (fac.symm ▸ hd)) hq.pos).ne'
  rw [← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff] at h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt n1] at h
  change power n a (51+1) _ = 1
  rw [power, if_neg hpos] at h ⊢
  simpa using h

private def finish (m c w x : ℕ) : Bool :=
  let p := x / m
  let y := (x+1) * (x^2+1)
  x % (2*m) != m || decide (p ≤ m/4) ||
    (decide (2000 < p) && (Nat.gcd w p != 1 || Nat.gcd c y != 1)) ||
    power (x+1) 2 101 x % (x+1) != 1 ||
    power (x^2+1) 2 101 x % (x^2+1) != 1

private def scan (m c w : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], d => finish m c w (d+1)
  | (q,g)::qs, d =>
    (d+1) % g != m % g || (scan m c w qs d && scan m c w qs (d*q))

/-- A small prime factor of y must already divide the small Mersenne number.
Indeed the congruence returned by small_divisor is an equality below p. -/
private theorem sieve {p B C m y : ℕ} (hp : p.Prime) (hB : B < p)
    (hC : C ∣ B.factorial) (hc : Nat.gcd C (2^m - 1) = 1)
    (hy : y ∣ 2^(m*p) - 1) : Nat.gcd C y = 1 := by
  change Nat.Coprime C y
  apply Nat.coprime_of_dvd'
  intro q hq qC qy
  have hqp : q < p := lt_of_le_of_lt ((Nat.Prime.dvd_factorial hq).mp (qC.trans hC)) hB
  have hn : ¬ p ∣ q := fun h => (not_le.mpr hqp) (Nat.le_of_dvd hq.pos h)
  obtain ⟨d, hd, hdq, he⟩ := small_divisor m p 1 q hp hn
    (by simpa only [pow_one] using qy.trans hy)
  have hdp := lt_of_le_of_lt (Nat.le_of_dvd hq.pos hdq) hqp
  change q % p = d % p at he
  rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt hdp] at he
  rw [← he] at hd
  exact hc ▸ Nat.dvd_gcd qC hd

private theorem residue {x y : ℕ} (hx : x < 8^101) (hy : 1 < y)
    (h : y ∣ 2^x - 1) : power y 2 101 x % y = 1 := by
  have eq := (mersenne_dvd_iff y x).mp h
  have hc := power_cast y 2 101 x hx
  rw [Nat.cast_ofNat, eq, ← Nat.cast_one (R := ZMod y), ZMod.natCast_eq_natCast_iff] at hc
  unfold Nat.ModEq at hc
  exact hc.trans (Nat.mod_eq_of_lt hy)

private theorem finish_false {m p c w : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hlt : m/4 < p) (hmod : m*p % (2*m) = m)
    (hw : w ∣ Nat.factorial 2000) (hc : c ∣ w) (co : Nat.gcd c (2^m-1) = 1)
    (hx : m*p < 8^101)
    (hy : (m*p+1) * ((m*p)^2+1) ∣ 2^(m*p) - 1) :
    finish m c w (m*p) = false := by
  have pos := Nat.mul_pos hm hp.pos
  have h1 := residue hx (Nat.succ_lt_succ pos) ((dvd_mul_right _ _).trans hy)
  have h2 := residue hx (Nat.succ_lt_succ (Nat.pow_pos (n := 2) pos)) ((dvd_mul_left _ _).trans hy)
  unfold finish
  by_cases hb : 2000 < p
  · have hpw : Nat.Coprime p (Nat.factorial 2000) :=
      hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le.mpr hb))
    have hw' := Nat.coprime_iff_gcd_eq_one.mp (hpw.of_dvd_right hw).symm
    have hc' := sieve hp hb (hc.trans hw) co hy
    simp [Nat.mul_div_cancel_left _ hm, hmod, hw', hc', h1, h2, not_le.mpr hlt]
  · simp [Nat.mul_div_cancel_left _ hm, hmod, hb, h1, h2, not_le.mpr hlt]

/-- Each pair contains a prime and a modulus. Every prime from that
position onward is one modulo the modulus. -/
private def valid (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q,g)::qs => (2*m) % g == 0 && ((q,g)::qs).all (fun r => r.1 % g == 1) && valid m qs

private theorem suffix (qs : List (ℕ × ℕ)) (g d : ℕ)
    (pr : ∀ q ∈ qs.map Prod.fst, Nat.Prime q)
    (ones : ∀ r ∈ qs, r.1 % g = 1)
    (hd : d ∣ (qs.map Prod.fst).prod) : d ≡ 1 [MOD g] := by
  induction qs generalizing d with
  | nil =>
    have h : d ∣ 1 := hd
    rw [Nat.dvd_one.mp h]
  | cons r qs ih =>
    simp only [List.map_cons, List.forall_mem_cons, List.prod_cons] at pr ones hd
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hq : r.1 ≡ 1 [MOD g] := by
      change r.1 % g = 1 % g
      exact (Nat.mod_mod _ _).symm.trans (congrArg (· % g) ones.1)
    have h := ih b pr.2 ones.2 hb
    rcases (Nat.dvd_prime pr.1).mp ha with e | e
    · simpa only [hab, e, one_mul] using h
    · simpa only [hab, e, one_mul] using hq.mul h

private theorem scan_false (m c w x : ℕ) (hx : x % (2*m) = m)
    (hf : finish m c w x = false) (qs : List (ℕ × ℕ)) (d a : ℕ)
    (pr : ∀ q ∈ qs.map Prod.fst, Nat.Prime q) (ok : valid m qs = true)
    (hd : d ∣ (qs.map Prod.fst).prod) (he : a*d + 1 = x) :
    scan m c w qs a = false := by
  induction qs generalizing a d with
  | nil =>
    have h : d ∣ 1 := hd
    rw [Nat.dvd_one.mp h, mul_one] at he
    rw [scan, he, hf]
  | cons r qs ih =>
    rcases r with ⟨q,g⟩
    rw [valid] at ok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    have hg := Nat.dvd_of_mod_eq_zero ok.1.1
    have h1 := suffix _ g d pr ok.1.2 hd
    have h2 := (h1.mul_left a).add_right 1
    rw [he, mul_one] at h2
    have ha : (a+1) % g = m % g :=
      h2.symm.trans (show x % g = m % g from
        (Nat.mod_mod_of_dvd x hg).symm.trans (congrArg (· % g) hx))
    simp only [List.map_cons, List.forall_mem_cons, List.prod_cons] at pr hd
    obtain ⟨u,b,hu,hb,hub⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [scan, ha]
    rcases (Nat.dvd_prime pr.1).mp hu with e | e
    · rw [hub, e, one_mul] at he
      simp [ih b a pr.2 ok.2 hb he]
    · rw [hub, e, ← mul_assoc] at he
      simp [ih b (a*q) pr.2 ok.2 hb he]

private theorem mem_products {d : ℕ} (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (hd : d ∣ ps.prod) : d ∈ (ps.foldr (fun p ds => ds ++ ds.map (p * ·)) [1]) := by
  induction ps generalizing d with
  | nil => simpa [List.foldr] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    have hp := prime p (by simp)
    have tail : ∀ q ∈ ps, Nat.Prime q := fun q h => prime q (by simp [h])
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ p * ps.prod from hd)
    have mem := ih tail hb
    rcases (Nat.dvd_prime hp).mp ha with h | h
    · simp only [List.foldr_cons, List.mem_append]
      exact Or.inl (by simpa [hab, h] using mem)
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨b, mem, by simpa [h] using hab.symm⟩

private def Row (s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → s < p → 4*s*p-1 ∣ 2^(4*s)-1 →
    ¬ (4*s*p+1) * ((4*s*p)^2+1) ∣ 2^(4*s*p)-1

private theorem cancel (m p d a b : ℕ) (pos : 1 ≤ m*p) (hd : d ∣ m*p - 1)
    (h : d ∣ a*b) (ha : a ∣ m^32) : d ∣ b := by
  have cop : Nat.Coprime (m*p - 1) (m*p) :=
    (Nat.coprime_self_sub_left pos).mpr (by simp)
  have co := (cop.of_dvd_left hd).of_dvd_right (dvd_mul_right m p)
  exact ((co.pow_right 32).of_dvd_right ha).dvd_of_dvd_mul_left h

private theorem of_scan (s drop c w : ℕ) (qs : List (ℕ × ℕ))
    (pr : ∀ q ∈ qs.map Prod.fst, Nat.Prime q) (hw : w ∣ Nat.factorial 2000)
    (bound : 0 < s ∧ 2^(4*s) < 8^101)
    (fac : drop * (qs.map Prod.fst).prod = 2^(4*s) - 1)
    (supp : drop ∣ (4*s)^32)
    (wheel : c ∣ w ∧ Nat.gcd c (2^(4*s)-1) = 1)
    (ok : valid (4*s) qs = true)
    (test : scan (4*s) c w qs 1 = true) : Row s := by
  intro p hp ho hs hd hy
  have hm : 0 < 4*s := by have := bound.1; omega
  have hp' : 1 ≤ 4*s*p := Nat.mul_pos hm hp.pos
  have hx : 4*s*p < 8^101 := by
    have hg : 1 < 2^(4*s) := Nat.one_lt_pow hm.ne' (by decide)
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hg) hd
    have := bound.2
    omega
  have hmod : 4*s*p % (2*(4*s)) = 4*s := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho
    rw [show 4*s*p = 4*s + 2*(4*s)*k from by rw [hk]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hf := finish_false hm hp (by omega) hmod hw wheel.1 wheel.2 hx hy
  rw [← fac] at hd
  have dvd := cancel _ _ _ _ _ hp' dvd_rfl hd supp
  have bad := scan_false _ _ _ _ hmod hf qs _ 1 pr ok dvd (by rw [one_mul, Nat.sub_add_cancel hp'])
  exact Bool.noConfusion (test.symm.trans bad)

/-- A prime power dividing s may give a much shorter test. Only the
divisors of the Mersenne number with the reduced exponent are needed. -/
private theorem of_small (s q k t drop : ℕ) (ps : List ℕ)
    (hq : Nat.Prime q) (pr : ∀ r ∈ ps, Nat.Prime r)
    (bound : 0 < s ∧ q ∣ 4*s) (size : 4*s = t*q^k)
    (fac : drop * ps.prod = 2^t - 1) (supp : drop ∣ (4*s)^32)
    (test : (ps.foldr (fun r ds => ds ++ ds.map (r * ·)) [1]).all
      (fun d => (d+1) % q != 0) = true) : Row s := by
  intro p hp _ _ hd _
  have pos : 1 ≤ 4*s*p := Nat.mul_pos (by have := bound.1; omega) hp.pos
  have qx := dvd_mul_of_dvd_left bound.2 p
  have hn : ¬ q ∣ 4*s*p-1 := by
    intro h
    have hc := Nat.dvd_sub qx h
    rw [show 4*s*p-(4*s*p-1) = 1 by omega] at hc
    exact hq.not_dvd_one hc
  obtain ⟨d,h,j,e⟩ := small_divisor t q k (4*s*p-1) hq hn (by rw [← size]; exact hd)
  have hq0 := e.symm.add_right 1
  rw [Nat.sub_add_cancel pos] at hq0
  have hz := hq0.trans (Nat.modEq_zero_iff_dvd.mpr qx)
  rw [← fac] at h
  have dv := cancel _ _ _ _ _ pos j h supp
  have hr := List.all_eq_true.mp test d (mem_products ps pr dv)
  exact (bne_iff_ne.mp hr) (show (d+1)%q = 0 from by unfold Nat.ModEq at hz; simpa using hz)

private theorem all_nil (P : ℕ → Prop) : (∀ x ∈ ([] : List ℕ), P x) ↔ True := by simp

/-- Product of the primes up to 2000. Only the displayed divisibility
is needed, so no completeness or primality assertion is assumed. -/
private def wheel : ℕ :=
  289374641962945601852615669686352438557198389101635505921978687533534603184099103356713220245045689382193979028466556623300928386426868641265517885761774500699854169800840685305650571905326393891147443503522793860584071591452879655775734323993447280229950516208168456242859704539545043029470723016883062129865188983307445759944131787563777752236534042838736571825768147309875879568648761848492474692269075737993820510968847059797750137738579680583507041487685017149524627916063644375086068999495298981349776540320796738483271972712449573928869390146878678278551706732964746955815021418849063826580384371871911662113251288424597019051505811657455462629184223235168202635751562718522606516698622396025118884934399326179006093117580004591816199377853876305166538715269486496913965338299018641563718412655206993166415109405802877992948356769154670

set_option maxRecDepth 12000 in
private theorem wheel_dvd : wheel ∣ Nat.factorial 2000 := by decide +kernel

-- Primality certificates in increasing order.

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 :=
  lucas 101 2 [2, 2, 5, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p5, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p103 : Nat.Prime 103 :=
  lucas 103 5 [2, 3, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p109 : Nat.Prime 109 :=
  lucas 109 6 [2, 2, 3, 3, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p113 : Nat.Prime 113 :=
  lucas 113 3 [2, 2, 2, 2, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p127 : Nat.Prime 127 :=
  lucas 127 3 [2, 3, 3, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p137 : Nat.Prime 137 :=
  lucas 137 3 [2, 2, 2, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p139 : Nat.Prime 139 :=
  lucas 139 2 [2, 3, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p149 : Nat.Prime 149 :=
  lucas 149 2 [2, 2, 37]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p37⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p151 : Nat.Prime 151 :=
  lucas 151 6 [2, 3, 5, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p157 : Nat.Prime 157 :=
  lucas 157 5 [2, 2, 3, 13]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p13⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p167 : Nat.Prime 167 :=
  lucas 167 5 [2, 83]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p83⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p173 : Nat.Prime 173 :=
  lucas 173 2 [2, 2, 43]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p43⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p179 : Nat.Prime 179 :=
  lucas 179 2 [2, 89]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p89⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p181 : Nat.Prime 181 :=
  lucas 181 2 [2, 2, 3, 3, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p193 : Nat.Prime 193 :=
  lucas 193 5 [2, 2, 2, 2, 2, 2, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p197 : Nat.Prime 197 :=
  lucas 197 2 [2, 2, 7, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p7, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p199 : Nat.Prime 199 :=
  lucas 199 3 [2, 3, 3, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p229 : Nat.Prime 229 :=
  lucas 229 6 [2, 2, 3, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p239 : Nat.Prime 239 :=
  lucas 239 7 [2, 7, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p7, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p241 : Nat.Prime 241 :=
  lucas 241 7 [2, 2, 2, 2, 3, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p257 : Nat.Prime 257 :=
  lucas 257 3 [2, 2, 2, 2, 2, 2, 2, 2]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p269 : Nat.Prime 269 :=
  lucas 269 2 [2, 2, 67]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p67⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p271 : Nat.Prime 271 :=
  lucas 271 6 [2, 3, 3, 3, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p277 : Nat.Prime 277 :=
  lucas 277 5 [2, 2, 3, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p281 : Nat.Prime 281 :=
  lucas 281 3 [2, 2, 2, 5, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p5, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p283 : Nat.Prime 283 :=
  lucas 283 3 [2, 3, 47]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p47⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p293 : Nat.Prime 293 :=
  lucas 293 2 [2, 2, 73]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p73⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p307 : Nat.Prime 307 :=
  lucas 307 5 [2, 3, 3, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 :=
  lucas 317 2 [2, 2, 79]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p79⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p331 : Nat.Prime 331 :=
  lucas 331 3 [2, 3, 5, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p337 : Nat.Prime 337 :=
  lucas 337 10 [2, 2, 2, 2, 3, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p347 : Nat.Prime 347 :=
  lucas 347 2 [2, 173]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p173⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p353 : Nat.Prime 353 :=
  lucas 353 3 [2, 2, 2, 2, 2, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p367 : Nat.Prime 367 :=
  lucas 367 6 [2, 3, 61]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p61⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p373 : Nat.Prime 373 :=
  lucas 373 2 [2, 2, 3, 31]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p31⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p397 : Nat.Prime 397 :=
  lucas 397 5 [2, 2, 3, 3, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p431 : Nat.Prime 431 :=
  lucas 431 7 [2, 5, 43]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p43⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p433 : Nat.Prime 433 :=
  lucas 433 5 [2, 2, 2, 2, 3, 3, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p439 : Nat.Prime 439 :=
  lucas 439 15 [2, 3, 73]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p73⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p443 : Nat.Prime 443 :=
  lucas 443 2 [2, 13, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p13, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p449 : Nat.Prime 449 :=
  lucas 449 3 [2, 2, 2, 2, 2, 2, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p457 : Nat.Prime 457 :=
  lucas 457 13 [2, 2, 2, 3, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p491 : Nat.Prime 491 :=
  lucas 491 2 [2, 5, 7, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p7, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p571 : Nat.Prime 571 :=
  lucas 571 3 [2, 3, 5, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p577 : Nat.Prime 577 :=
  lucas 577 5 [2, 2, 2, 2, 2, 2, 3, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p631 : Nat.Prime 631 :=
  lucas 631 3 [2, 3, 3, 5, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p5, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p641 : Nat.Prime 641 :=
  lucas 641 3 [2, 2, 2, 2, 2, 2, 2, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p661 : Nat.Prime 661 :=
  lucas 661 2 [2, 2, 3, 5, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p5, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p673 : Nat.Prime 673 :=
  lucas 673 5 [2, 2, 2, 2, 2, 3, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p683 : Nat.Prime 683 :=
  lucas 683 5 [2, 11, 31]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p11, p31⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p701 : Nat.Prime 701 :=
  lucas 701 2 [2, 2, 5, 5, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p5, p5, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p727 : Nat.Prime 727 :=
  lucas 727 5 [2, 3, 11, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p11, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p733 : Nat.Prime 733 :=
  lucas 733 6 [2, 2, 3, 61]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p61⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p797 : Nat.Prime 797 :=
  lucas 797 2 [2, 2, 199]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p199⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p823 : Nat.Prime 823 :=
  lucas 823 3 [2, 3, 137]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p137⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p983 : Nat.Prime 983 :=
  lucas 983 5 [2, 491]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p491⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1013 : Nat.Prime 1013 :=
  lucas 1013 3 [2, 2, 11, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p11, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1021 : Nat.Prime 1021 :=
  lucas 1021 10 [2, 2, 3, 5, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p5, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1091 : Nat.Prime 1091 :=
  lucas 1091 2 [2, 5, 109]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p109⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1103 : Nat.Prime 1103 :=
  lucas 1103 5 [2, 19, 29]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p19, p29⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1153 : Nat.Prime 1153 :=
  lucas 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1231 : Nat.Prime 1231 :=
  lucas 1231 3 [2, 3, 5, 41]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p41⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1237 : Nat.Prime 1237 :=
  lucas 1237 2 [2, 2, 3, 103]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p103⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1289 : Nat.Prime 1289 :=
  lucas 1289 6 [2, 2, 2, 7, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p7, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1297 : Nat.Prime 1297 :=
  lucas 1297 10 [2, 2, 2, 2, 3, 3, 3, 3]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p3, p3⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1321 : Nat.Prime 1321 :=
  lucas 1321 13 [2, 2, 2, 3, 5, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p5, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1423 : Nat.Prime 1423 :=
  lucas 1423 3 [2, 3, 3, 79]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p79⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1429 : Nat.Prime 1429 :=
  lucas 1429 6 [2, 2, 3, 7, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p7, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1451 : Nat.Prime 1451 :=
  lucas 1451 2 [2, 5, 5, 29]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p5, p29⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1613 : Nat.Prime 1613 :=
  lucas 1613 3 [2, 2, 13, 31]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p13, p31⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1657 : Nat.Prime 1657 :=
  lucas 1657 11 [2, 2, 2, 3, 3, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p3, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1709 : Nat.Prime 1709 :=
  lucas 1709 3 [2, 2, 7, 61]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p7, p61⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1783 : Nat.Prime 1783 :=
  lucas 1783 10 [2, 3, 3, 3, 3, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p3, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1913 : Nat.Prime 1913 :=
  lucas 1913 3 [2, 2, 2, 239]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p239⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1951 : Nat.Prime 1951 :=
  lucas 1951 3 [2, 3, 5, 5, 13]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p5, p13⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2017 : Nat.Prime 2017 :=
  lucas 2017 5 [2, 2, 2, 2, 2, 3, 3, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p3, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2113 : Nat.Prime 2113 :=
  lucas 2113 5 [2, 2, 2, 2, 2, 2, 3, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2203 : Nat.Prime 2203 :=
  lucas 2203 5 [2, 3, 367]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p367⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2663 : Nat.Prime 2663 :=
  lucas 2663 5 [2, 11, 11, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p11, p11, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2689 : Nat.Prime 2689 :=
  lucas 2689 19 [2, 2, 2, 2, 2, 2, 2, 3, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2731 : Nat.Prime 2731 :=
  lucas 2731 3 [2, 3, 5, 7, 13]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p5, p7, p13⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p3361 : Nat.Prime 3361 :=
  lucas 3361 22 [2, 2, 2, 2, 2, 3, 5, 7]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p5, p7⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p4951 : Nat.Prime 4951 :=
  lucas 4951 6 [2, 3, 3, 5, 5, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p5, p5, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5153 : Nat.Prime 5153 :=
  lucas 5153 5 [2, 2, 2, 2, 2, 7, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p7, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5419 : Nat.Prime 5419 :=
  lucas 5419 3 [2, 3, 3, 7, 43]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p7, p43⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5693 : Nat.Prime 5693 :=
  lucas 5693 2 [2, 2, 1423]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p1423⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p6337 : Nat.Prime 6337 :=
  lucas 6337 10 [2, 2, 2, 2, 2, 2, 3, 3, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p6619 : Nat.Prime 6619 :=
  lucas 6619 2 [2, 3, 1103]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p1103⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p7331 : Nat.Prime 7331 :=
  lucas 7331 2 [2, 5, 733]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p733⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p7393 : Nat.Prime 7393 :=
  lucas 7393 5 [2, 2, 2, 2, 2, 3, 7, 11]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p7, p11⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p8191 : Nat.Prime 8191 :=
  lucas 8191 17 [2, 3, 3, 5, 7, 13]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p5, p7, p13⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p8707 : Nat.Prime 8707 :=
  lucas 8707 5 [2, 3, 1451]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p1451⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p9463 : Nat.Prime 9463 :=
  lucas 9463 3 [2, 3, 19, 83]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p19, p83⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p10639 : Nat.Prime 10639 :=
  lucas 10639 6 [2, 3, 3, 3, 197]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p197⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p12253 : Nat.Prime 12253 :=
  lucas 12253 2 [2, 2, 3, 1021]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p1021⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p12497 : Nat.Prime 12497 :=
  lucas 12497 3 [2, 2, 2, 2, 11, 71]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p11, p71⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p14449 : Nat.Prime 14449 :=
  lucas 14449 22 [2, 2, 2, 2, 3, 7, 43]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p7, p43⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p16657 : Nat.Prime 16657 :=
  lucas 16657 5 [2, 2, 2, 2, 3, 347]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p347⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p17029 : Nat.Prime 17029 :=
  lucas 17029 10 [2, 2, 3, 3, 11, 43]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p11, p43⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p17291 : Nat.Prime 17291 :=
  lucas 17291 6 [2, 5, 7, 13, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p7, p13, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p17449 : Nat.Prime 17449 :=
  lucas 17449 14 [2, 2, 2, 3, 727]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p727⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p20857 : Nat.Prime 20857 :=
  lucas 20857 10 [2, 2, 2, 3, 11, 79]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p11, p79⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p23311 : Nat.Prime 23311 :=
  lucas 23311 3 [2, 3, 3, 5, 7, 37]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p5, p7, p37⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p28751 : Nat.Prime 28751 :=
  lucas 28751 14 [2, 5, 5, 5, 5, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p5, p5, p5, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p30269 : Nat.Prime 30269 :=
  lucas 30269 3 [2, 2, 7, 23, 47]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p7, p23, p47⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p32377 : Nat.Prime 32377 :=
  lucas 32377 5 [2, 2, 2, 3, 19, 71]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p19, p71⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p37853 : Nat.Prime 37853 :=
  lucas 37853 2 [2, 2, 9463]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p9463⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p38737 : Nat.Prime 38737 :=
  lucas 38737 5 [2, 2, 2, 2, 3, 3, 269]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p269⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p43987 : Nat.Prime 43987 :=
  lucas 43987 2 [2, 3, 7331]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p7331⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p45697 : Nat.Prime 45697 :=
  lucas 45697 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p49481 : Nat.Prime 49481 :=
  lucas 49481 3 [2, 2, 2, 5, 1237]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p5, p1237⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p52673 : Nat.Prime 52673 :=
  lucas 52673 3 [2, 2, 2, 2, 2, 2, 823]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p823⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p54001 : Nat.Prime 54001 :=
  lucas 54001 11 [2, 2, 2, 2, 3, 3, 3, 5, 5, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p3, p5, p5, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p61681 : Nat.Prime 61681 :=
  lucas 61681 29 [2, 2, 2, 2, 3, 5, 257]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p5, p257⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p63913 : Nat.Prime 63913 :=
  lucas 63913 13 [2, 2, 2, 3, 2663]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p2663⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p65537 : Nat.Prime 65537 :=
  lucas 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p74713 : Nat.Prime 74713 :=
  lucas 74713 10 [2, 2, 2, 3, 11, 283]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p11, p283⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p75707 : Nat.Prime 75707 :=
  lucas 75707 2 [2, 37853]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p37853⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p86171 : Nat.Prime 86171 :=
  lucas 86171 7 [2, 5, 7, 1231]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p7, p1231⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p87211 : Nat.Prime 87211 :=
  lucas 87211 13 [2, 3, 3, 3, 5, 17, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p5, p17, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p92737 : Nat.Prime 92737 :=
  lucas 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p7, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p108943 : Nat.Prime 108943 :=
  lucas 108943 3 [2, 3, 67, 271]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p67, p271⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p115903 : Nat.Prime 115903 :=
  lucas 115903 3 [2, 3, 3, 47, 137]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p47, p137⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p122921 : Nat.Prime 122921 :=
  lucas 122921 3 [2, 2, 2, 5, 7, 439]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p5, p7, p439⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p131101 : Nat.Prime 131101 :=
  lucas 131101 17 [2, 2, 3, 5, 5, 19, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p5, p5, p19, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p160969 : Nat.Prime 160969 :=
  lucas 160969 11 [2, 2, 2, 3, 19, 353]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p19, p353⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p166571 : Nat.Prime 166571 :=
  lucas 166571 2 [2, 5, 16657]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p16657⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p174763 : Nat.Prime 174763 :=
  lucas 174763 17 [2, 3, 3, 7, 19, 73]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p7, p19, p73⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p175949 : Nat.Prime 175949 :=
  lucas 175949 2 [2, 2, 43987]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p43987⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p178481 : Nat.Prime 178481 :=
  lucas 178481 3 [2, 2, 2, 2, 5, 23, 97]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p5, p23, p97⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p201701 : Nat.Prime 201701 :=
  lucas 201701 2 [2, 2, 5, 5, 2017]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p5, p5, p2017⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p229153 : Nat.Prime 229153 :=
  lucas 229153 15 [2, 2, 2, 2, 2, 3, 7, 11, 31]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p7, p11, p31⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p246241 : Nat.Prime 246241 :=
  lucas 246241 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p5, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p262657 : Nat.Prime 262657 :=
  lucas 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p274177 : Nat.Prime 274177 :=
  lucas 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p7, p17⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p279073 : Nat.Prime 279073 :=
  lucas 279073 10 [2, 2, 2, 2, 2, 3, 3, 3, 17, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p3, p3, p17, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p312709 : Nat.Prime 312709 :=
  lucas 312709 7 [2, 2, 3, 11, 23, 103]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p11, p23, p103⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p411233 : Nat.Prime 411233 :=
  lucas 411233 3 [2, 2, 2, 2, 2, 71, 181]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p71, p181⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p414721 : Nat.Prime 414721 :=
  lucas 414721 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p5⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p524287 : Nat.Prime 524287 :=
  lucas 524287 3 [2, 3, 3, 3, 7, 19, 73]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p7, p19, p73⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p525313 : Nat.Prime 525313 :=
  lucas 525313 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p19⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p587897 : Nat.Prime 587897 :=
  lucas 587897 3 [2, 2, 2, 43, 1709]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p43, p1709⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p599479 : Nat.Prime 599479 :=
  lucas 599479 6 [2, 3, 11, 31, 293]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p11, p31, p293⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p649657 : Nat.Prime 649657 :=
  lucas 649657 5 [2, 2, 2, 3, 3, 7, 1289]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p3, p7, p1289⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p660071 : Nat.Prime 660071 :=
  lucas 660071 11 [2, 5, 149, 443]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p5, p149, p443⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p699053 : Nat.Prime 699053 :=
  lucas 699053 2 [2, 2, 174763]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p174763⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p790333 : Nat.Prime 790333 :=
  lucas 790333 2 [2, 2, 3, 67, 983]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p67, p983⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p858001 : Nat.Prime 858001 :=
  lucas 858001 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p5, p5, p5, p11, p13⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1212847 : Nat.Prime 1212847 :=
  lucas 1212847 5 [2, 3, 19, 10639]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p19, p10639⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1896229 : Nat.Prime 1896229 :=
  lucas 1896229 2 [2, 2, 3, 3, 52673]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p52673⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2796203 : Nat.Prime 2796203 :=
  lucas 2796203 5 [2, 23, 89, 683]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p23, p89, p683⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2998279 : Nat.Prime 2998279 :=
  lucas 2998279 3 [2, 3, 3, 166571]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p166571⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p4327489 : Nat.Prime 4327489 :=
  lucas 4327489 7 [2, 2, 2, 2, 2, 2, 3, 3, 11, 683]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p11, p683⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5429251 : Nat.Prime 5429251 :=
  lucas 5429251 2 [2, 3, 3, 5, 5, 5, 19, 127]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p5, p5, p5, p19, p127⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p6096383 : Nat.Prime 6096383 :=
  lucas 6096383 5 [2, 179, 17029]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p179, p17029⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p6700417 : Nat.Prime 6700417 :=
  lucas 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p17449⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p6939437 : Nat.Prime 6939437 :=
  lucas 6939437 2 [2, 2, 7, 139, 1783]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p7, p139, p1783⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p7416361 : Nat.Prime 7416361 :=
  lucas 7416361 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p3, p3, p3, p3, p5, p7, p109⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p12968821 : Nat.Prime 12968821 :=
  lucas 12968821 2 [2, 2, 3, 3, 5, 109, 661]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p5, p109, p661⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p15285323 : Nat.Prime 15285323 :=
  lucas 15285323 2 [2, 13, 587897]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p13, p587897⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p15790321 : Nat.Prime 15790321 :=
  lucas 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p5, p7, p13, p241⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p18837001 : Nat.Prime 18837001 :=
  lucas 18837001 19 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p3, p5, p5, p5, p7, p13, p23⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p22253377 : Nat.Prime 22253377 :=
  lucas 22253377 5 [2, 2, 2, 2, 2, 2, 3, 115903]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p115903⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p29247661 : Nat.Prime 29247661 :=
  lucas 29247661 14 [2, 2, 3, 3, 5, 13, 29, 431]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p5, p13, p29, p431⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p33885769 : Nat.Prime 33885769 :=
  lucas 33885769 13 [2, 2, 2, 3, 7, 201701]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p7, p201701⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p33975937 : Nat.Prime 33975937 :=
  lucas 33975937 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 29, 113]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p29, p113⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p47392381 : Nat.Prime 47392381 :=
  lucas 47392381 6 [2, 2, 3, 3, 5, 7, 29, 1297]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p5, p7, p29, p1297⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p55515497 : Nat.Prime 55515497 :=
  lucas 55515497 3 [2, 2, 2, 6939437]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p6939437⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p119782433 : Nat.Prime 119782433 :=
  lucas 119782433 3 [2, 2, 2, 2, 2, 7, 11, 173, 281]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p7, p11, p173, p281⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p160465489 : Nat.Prime 160465489 :=
  lucas 160465489 17 [2, 2, 2, 2, 3, 19, 175949]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p19, p175949⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p183076097 : Nat.Prime 183076097 :=
  lucas 183076097 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 19, 19, 283]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p7, p19, p19, p283⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p242906129 : Nat.Prime 242906129 :=
  lucas 242906129 3 [2, 2, 2, 2, 23, 660071]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p23, p660071⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p308761441 : Nat.Prime 308761441 :=
  lucas 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p5, p13, p49481⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p394783681 : Nat.Prime 394783681 :=
  lucas 394783681 7 [2, 2, 2, 2, 2, 2, 3, 5, 411233]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p5, p411233⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p509081623 : Nat.Prime 509081623 :=
  lucas 509081623 10 [2, 3, 7, 701, 17291]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p7, p701, p17291⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p1761345169 : Nat.Prime 1761345169 :=
  lucas 1761345169 14 [2, 2, 2, 2, 3, 11, 73, 45697]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p11, p73, p45697⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p2931542417 : Nat.Prime 2931542417 :=
  lucas 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p11, p1913, p8707⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p4278255361 : Nat.Prime 4278255361 :=
  lucas 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p17, p65537⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p4562284561 : Nat.Prime 4562284561 :=
  lucas 4562284561 11 [2, 2, 2, 2, 3, 5, 17, 19, 229, 257]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p5, p17, p19, p229, p257⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p18533742247 : Nat.Prime 18533742247 :=
  lucas 18533742247 6 [2, 3, 3, 3, 181, 1896229]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p3, p3, p181, p1896229⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p38941695937 : Nat.Prime 38941695937 :=
  lucas 38941695937 17 [2, 2, 2, 2, 2, 2, 3, 3, 11, 13, 19, 149, 167]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p11, p13, p19, p149, p167⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p40388473189 : Nat.Prime 40388473189 :=
  lucas 40388473189 10 [2, 2, 3, 3, 7, 29, 73, 75707]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p7, p29, p73, p75707⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p43872038849 : Nat.Prime 43872038849 :=
  lucas 43872038849 3 [2, 2, 2, 2, 2, 2, 11, 41, 307, 4951]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p11, p41, p307, p4951⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p46908728641 : Nat.Prime 46908728641 :=
  lucas 46908728641 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5429251]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p5, p5429251⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p54410972897 : Nat.Prime 54410972897 :=
  lucas 54410972897 3 [2, 2, 2, 2, 2, 7, 242906129]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p7, p242906129⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p77158673929 : Nat.Prime 77158673929 :=
  lucas 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p3, p3, p3, p7, p73, p699053⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p88959882481 : Nat.Prime 88959882481 :=
  lucas 88959882481 26 [2, 2, 2, 2, 3, 5, 7, 67, 790333]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p5, p7, p67, p790333⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p98618273953 : Nat.Prime 98618273953 :=
  lucas 98618273953 5 [2, 2, 2, 2, 2, 3, 11, 151, 317, 1951]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p11, p151, p317, p1951⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p118750098349 : Nat.Prime 118750098349 :=
  lucas 118750098349 6 [2, 2, 3, 3, 7, 73, 101, 63913]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p3, p7, p73, p101, p63913⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p168749965921 : Nat.Prime 168749965921 :=
  lucas 168749965921 17 [2, 2, 2, 2, 2, 3, 5, 23, 15285323]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p3, p5, p23, p15285323⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p275415303169 : Nat.Prime 275415303169 :=
  lucas 275415303169 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p19, p174763⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p278452876033 : Nat.Prime 278452876033 :=
  lucas 278452876033 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 23, 347, 797]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p19, p23, p347, p797⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p487824887233 : Nat.Prime 487824887233 :=
  lucas 487824887233 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1091, 28751]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p3, p1091, p28751⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p733803839347 : Nat.Prime 733803839347 :=
  lucas 733803839347 2 [2, 3, 2203, 55515497]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p2203, p55515497⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5415624023749 : Nat.Prime 5415624023749 :=
  lucas 5415624023749 6 [2, 2, 3, 17, 23, 89, 12968821]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p17, p23, p89, p12968821⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p10052678938039 : Nat.Prime 10052678938039 :=
  lucas 10052678938039 6 [2, 3, 11, 23, 89, 683, 108943]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p3, p11, p23, p89, p683, p108943⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p44479210368001 : Nat.Prime 44479210368001 :=
  lucas 44479210368001 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 19, 6096383]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p5, p19, p6096383⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p67280421310721 : Nat.Prime 67280421310721 :=
  lucas 67280421310721 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p5, p47, p373, p2998279⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p70334392823809 : Nat.Prime 70334392823809 :=
  lucas 70334392823809 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 89, 2796203]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p23, p89, p2796203⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p116503103764643 : Nat.Prime 116503103764643 :=
  lucas 116503103764643 2 [2, 7, 449, 18533742247]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p7, p449, p18533742247⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p138991501037953 : Nat.Prime 138991501037953 :=
  lucas 138991501037953 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 79, 509081623]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p79, p509081623⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p184349833435309 : Nat.Prime 184349833435309 :=
  lucas 184349833435309 7 [2, 2, 3, 37, 12253, 33885769]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p3, p37, p12253, p33885769⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p358429848460993 : Nat.Prime 358429848460993 :=
  lucas 358429848460993 15 [2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 19, 5693, 74713]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p3, p3, p7, p11, p19, p5693, p74713⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p59649589127497217 : Nat.Prime 59649589127497217 :=
  lucas 59649589127497217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 116503103764643]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p116503103764643⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p18446744069414584321 : Nat.Prime 18446744069414584321 :=
  lucas 18446744069414584321 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 257, 65537]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p17, p257, p65537⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  lucas 5704689200685129054721 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p3, p5, p12497, p733803839347⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 :=
  lucas 78919881726271091143763623681 47 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p7, p13, p17, p97, p193, p241, p673, p65537, p22253377⟩)
    (by decide +kernel) (by decide +kernel)

private theorem p84179842077657862011867889681 : Nat.Prime 84179842077657862011867889681 :=
  lucas 84179842077657862011867889681 29 [2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 241, 257, 6619, 184349833435309]
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p2, p2, p2, p2, p3, p3, p5, p7, p13, p17, p241, p257, p6619, p184349833435309⟩)
    (by decide +kernel) (by decide +kernel)

-- Exact exclusion rows.

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row33 : Row 33 :=
  of_scan 33 9
    5700644568053808159941484855949204430075338197887413606339057487373241796623540418801900148186122346576473795104801820859874417855876825583552439728868448924580389494275222791997870058002597329666725998773293839678098334315166710089028706203125321082160430494533323168293794659294497364660344124920033702785877483749443730974027454017263659167633190973692393545152558689163940679048731307058960528374100904322989963034566644565379385022132142453699835680236082519306679771247139003450420798622002170873418984015210648402861863373590240604984225975564289193886081985941349826635015428107980121037886607200317101082177453195149793004636491831997870419760439742616945546672058368870001800017685176647942030574313659500762434246230866883949420534147073301294458572198932074793388043804213334067651523063772125688980188535000170128242
    wheel [(5, 2), (7, 2), (13, 2), (23, 22), (89, 22), (683, 22), (67, 66), (599479, 66), (397, 132), (312709, 132), (2113, 264), (20857, 264), (4327489, 264)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7, p13, p23, p89, p683, p67, p599479, p397, p312709, p2113, p20857, p4327489⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row34 : Row 34 :=
  of_small 34 17 1 8 17 [3, 5] p17
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row35 : Row 35 :=
  of_scan 35 25
    3864716930492047393021800178448909365096042888095759060514118151087250073080284462474084228886198882942103984729718105976587258173444789008474684899728693189247246920289246054277900402674344182849187171033332647796964973024300407444124083641278003364523424697432575390296751841178601882773107630697931003855892995930235504254561796949520054557638370423398066158435169545613719823139819993440542068274438383339006678477416427701092164312941723239003170883582669584481692241664688647233842196893010158098268434706814718360876684087917075386621400511028752162480325455949490902255098851063462673139832231425314073122169741587566226127855086024230302515735908960102526162838022699332057736924939534642681513402782643847196664035979550935815398200820389434034979580679784784683162478607549979257841337067946838787556873105575902054
    wheel [(3, 2), (11, 2), (31, 2), (41, 2), (29, 14), (43, 14), (113, 14), (127, 14), (71, 70), (86171, 70), (47392381, 140), (281, 280), (122921, 280), (7416361, 280)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p11, p31, p41, p29, p43, p113, p127, p71, p86171, p47392381, p281, p122921, p7416361⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row36 : Row 36 :=
  of_scan 36 27
    2206853690101199948989336640889570988611932788685355735156474197049932519891051772375706138759425030825087925054796586214691194746483444903365831804916114570686037775427213770043929332232411109181169503298620686578381840098937692638963941456613176778625642384804378671739644405621777498708281086972816658525233678222742302163308372427451668728712065575558502721698155345836405633680942436709355290650168002588093983364549112780174819394699887757376841080817614610712184221102538512534950332174147761559240571402361188527274575167302936714953666142789918783520719618397828116297007208841676758139702658786235583240361719429948488017602199702277257579372705218377411596428465231970497933924012061837107803430860596004220214326237997653371826125473425983749741495700254025629524791717542661537382907334493604174742432322
    wheel [(7, 2), (19, 2), (5, 4), (13, 4), (37, 4), (109, 4), (73, 8), (17, 16), (257, 16), (97, 48), (241, 48), (673, 48), (433, 144), (38737, 144), (577, 288), (487824887233, 288)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p19, p5, p13, p37, p109, p73, p17, p257, p97, p241, p673, p433, p38737, p577, p487824887233⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row37 : Row 37 :=
  of_small 37 37 1 4 1 [3, 5] p37
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row38 : Row 38 :=
  of_small 38 19 1 8 1 [3, 5, 17] p19
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row39 : Row 39 :=
  of_small 39 13 1 12 117 [5, 7] p13
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row40 : Row 40 :=
  of_scan 40 25
    315826764756546324053892941930038207044515988023698388348326883101648920273694206807412147916823661420360398570177540616969402492104491526291133620154895062191378322804778141320327957870918196107645663839974381804383182789186341940771468931656730463566488226051684598301566092363887697145349499314648864710779176161257646554639657845998965715573757141931104661371180495996876074688758012860713670153752163566623347471278074991601726341779137756976831461743175902486287552077784585137755312966643134180777975725582995224724264855160083466040896579948391936396074425601498476065968788155677913127423397013607079882871319311092866372394345679075457448695123310828997145327156537497450238305243622351251910615064366857990534913211903677025165658235720233342615829005212876858306072020912421996423825311555733891985775951911153614298899002
    wheel [(3, 2), (11, 2), (31, 2), (41, 4), (17, 16), (61681, 16), (257, 32), (65537, 32), (414721, 320), (4278255361, 320), (44479210368001, 320)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p11, p31, p41, p17, p61681, p257, p65537, p414721, p4278255361, p44479210368001⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row41 : Row 41 :=
  of_small 41 41 1 4 1 [3, 5] p41
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row42 : Row 42 :=
  of_scan 42 441
    6004144118053994855462904833910724470353608052583998185355167529813617646924647649174797204712378464277694313165664770312357427420372178789581885431135735676008442369434978581526832814270221019321181341060810009036077429258261715315434811523104739099298865742716732267912562936818768987210531171824915126622093296227249347751421970137082893152438931212207031215247820040909843421316904615737812040454290299816566519651201789002799597261938097265256238976511156637467463941745511624287656915810775423590326492992920404828110758293066435159216162240056145597500760231105620843332166454253322526172113916604353741811781404014024178122402419109343651543856120490153751676602838588598252248180999592372007852629705521081552036217659543762446799546201109738462977103666511751769923142381243723965205836288094297938194328184734494
    wheel [(5, 2), (13, 2), (17, 2), (241, 2), (43, 14), (127, 14), (5419, 14), (29, 28), (1429, 28), (113, 56), (337, 336), (3361, 336), (14449, 336), (15790321, 336), (88959882481, 336)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p13, p17, p241, p43, p127, p5419, p29, p1429, p113, p337, p3361, p14449, p15790321, p88959882481⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row43 : Row 43 :=
  of_small 43 43 1 4 1 [3, 5] p43
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row44 : Row 44 :=
  of_scan 44 1
    22536341174930033289628922525054059997892268923091002834060233476336729373907024531861541366640441863500545453030186733976668172468843393534877277280577058877454687997263772096875562077942804551367267851285987056967396189039551405124313277048154155006546992313972101509078750193851316889684480686187480741462347078612940922134667170998903898601244517202128130035911751626241635680797762486497699372735473538883123762525800065692759449611796005814989264527507020632885975920546190747739978232679992527714405281052859104100191330620499499738752248018984819790166905949063229988901777761536731425416123670763260186400863106558004462258410038469393243765001164598854482098677159432572133551481903808523808003731926898030709902175363506465809276272822691625320756472297994990468700678988189839832447728309755540306001016366206175282
    wheel [(3, 2), (5, 2), (17, 2), (257, 2), (23, 22), (683, 22), (397, 44), (89, 88), (2931542417, 176), (353, 352), (2113, 352), (229153, 352), (119782433, 352), (43872038849, 352)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17, p257, p23, p683, p397, p89, p2931542417, p353, p2113, p229153, p119782433, p43872038849⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row45 : Row 45 :=
  of_scan 45 675
    5893039784109452934713313442906523206095937388651660843877406834336145393114943526180041025447168111188625952285335269343854998152504481092577401232108132405724964456451594319901134446430650785724021320295560188120047677567022055518981217487464215585529547031633790575476014251898387832652399895456739440271423269932614122192419376513138661258165316292457225767706922434540309976592331023903507239539462777066533616169082170152412502565485506894205311548461772354477766781974738936711640030883305127563229972150761815804459305749981317057398382888917382504135540436159385277850404545275214028832701704270596942968391161181303349068922067307005091578688862055548176477437472021379669915767200242676272071315268195387021229899555309726293293965701162322872072988540738240748045438300598569679342055664282721554001998
    wheel [(7, 2), (13, 2), (19, 2), (37, 2), (73, 2), (109, 2), (11, 10), (41, 10), (31, 30), (61, 30), (151, 30), (331, 30), (1321, 30), (631, 90), (23311, 90), (181, 180), (29247661, 180), (54001, 360), (18837001, 360)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p13, p19, p37, p73, p109, p11, p41, p31, p61, p151, p331, p1321, p631, p23311, p181, p29247661, p54001, p18837001⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row46 : Row 46 :=
  of_small 46 23 1 8 1 [3, 5, 17] p23
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row47 : Row 47 :=
  of_small 47 47 1 4 1 [3, 5] p47
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row48 : Row 48 :=
  of_scan 48 9
    24930247802569445356183022203763693918240785600561278870496771914513933337126074917525321732785989599632441805817592244003952965498989376380894419633523568338860598910109964651406644770342896522085545337309652371023609601329943005829143761745882730462010643833259751840704722087202022186570162155365999830861812808149101631171889191314322087315542723811737382455060439032522577530933534165477883788949892800557244911599724178726566245920893173750283056424367276795887679078996216206421273690848611320913848976483685932432587618979857641408369622052225107296119043931700192347112253461793286456333956698075397720090518930987495834250715458848294771072794226539660042209763321737782960395095721662747694292757543606817168119638876038439499283818923363772617388882119335939632798330097813266350092964329507882255915718211943734
    wheel [(7, 2), (5, 4), (13, 4), (17, 8), (241, 8), (97, 32), (673, 32), (193, 64), (22253377, 64), (257, 128), (641, 128), (65537, 128), (6700417, 384), (18446744069414584321, 384)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p5, p13, p17, p241, p97, p673, p193, p22253377, p257, p641, p65537, p6700417, p18446744069414584321⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row49 : Row 49 :=
  of_small 49 7 2 4 1 [3, 5] p7
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row50 : Row 50 :=
  of_small 50 5 2 8 5 [3, 17] p5
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row51 : Row 51 :=
  of_small 51 17 1 12 9 [5, 7, 13] p17
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7, p13⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row52 : Row 52 :=
  of_scan 52 1
    328985894640095176441851402279256561162923708258165830065667043589856090871639589298256589500143655411103937788968133745508079762793849667184532113856014988816876900774108099861285478378550084238572208466547737918610401068146082240693975910149333371315628113247676172801774813010137624424815659594161350927437355847885607697315180069347882702936243862963467961396044659266128580793575169078305662181859952394140552145825947619407937832387280352625028054537306084126201975372367442424406747945047026125494513922965010378052880714045240292673536878045729700744716554536762780437302108089932150054579712654001865762624946442499762494302753215924153283638943901725964899631291301883279636881476916953732786444027544873659066400662239281538202223193135853390093239195885761989565550909285723423574627709830937801127551001173230889951194
    wheel [(3, 2), (5, 2), (17, 2), (257, 2), (2731, 26), (8191, 26), (53, 52), (157, 52), (1613, 52), (858001, 104), (308761441, 416), (78919881726271091143763623681, 416)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17, p257, p2731, p8191, p53, p157, p1613, p858001, p308761441, p78919881726271091143763623681⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row53 : Row 53 :=
  of_small 53 53 1 4 1 [3, 5] p53
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row54 : Row 54 :=
  of_scan 54 81
    21363346092987342682144409181417368980912675831854259503057779914431914645345308351331314420300814078070677146891782168660838753818834352163607364762686268187723882400667368313364513819107803488091210861749572009282166292394926363135606804472900618031507661059308345154471870038564639249432071711541098090605914093059897358499148339230264053688934394349999315198000863545137883541997991374529794533050837187211037294548925440200059022165237360732726212039924986519608660230755455564253559202701176819374078792275552400017097672477004592900333850651951464290701310068628129024865904928934751787950959613255705083044729465538121921483183280195568425019215655810957878239171345622238968088280506450177798508109019097081302155537312723519315417258355388682040150664713479484774527144651934197016620776150855581416965350462402543298
    wheel [(5, 2), (17, 2), (7, 6), (13, 6), (241, 6), (19, 18), (87211, 18), (37, 36), (109, 36), (73, 72), (38737, 144), (433, 432), (246241, 432), (262657, 432), (279073, 432), (33975937, 432), (138991501037953, 432)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p17, p7, p13, p241, p19, p87211, p37, p109, p73, p38737, p433, p246241, p262657, p279073, p33975937, p138991501037953⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row55 : Row 55 :=
  of_small 55 11 1 20 275 [3, 31, 41] p11
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p31, p41⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row56 : Row 56 :=
  of_scan 56 1
    549531014645771170552839995020308715218385930925584371229129695908442643892862348159859209357974151896120139806323746592860946542322124878809778270652855868748716412939128914534028929089306778275004655169860869740438800579681454565598911151159698554607558168663534638733169431902167719852405597864434057526837567761110762245745562743050672816401389612787696047133325492360411448915923584529165575043408056417132743534569247660078591512723557998824704923580001525907219112685485179778289698506148656601883587114532571144735342278164465760074669976753187558760853762621351169892379924370764786605638050643400233085634907734751784690224177936253521219982210247236161174093503798943162150694824572025078734817730687083942484036041607966684009034029161453965082029607935592999293862168306635759502898057327105573676505027208587917554
    wheel [(3, 2), (5, 2), (17, 2), (257, 2), (65537, 2), (43, 14), (127, 14), (29, 28), (113, 56), (15790321, 56), (5153, 224), (54410972897, 224), (449, 448), (2689, 448), (183076097, 448), (358429848460993, 448)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17, p257, p65537, p43, p127, p29, p113, p15790321, p5153, p54410972897, p449, p2689, p183076097, p358429848460993⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row57 : Row 57 :=
  of_scan 57 9
    3547643970168391303369995936441765375037918810102068310224946333623381317345289368371103855637581446471302504010489357414785212691811703988616930032698059195914566347851908475378947866398255421599143927919466200019245296201992868546822407582427724005377801363947829016511069308011990537400049805046173937163734226025983790505918632817951873259185573083035511953836494144428566444193202962822539187509288514852583249318462432912698344986972378172540022712677827514825262555281586331947661225421844416080054692701394314405908489205819264089898037252696805687511825823546938720267515734765225826350517410535627396905141151754295750428163422426863797136566313923265947759786259890383322390356183458196326611040799450361022223718863920866558865606175297612432875143416130579523664113911728835169672084238888132914392554379859121549086666
    wheel [(5, 2), (7, 6), (13, 6), (571, 114), (174763, 114), (524287, 114), (1212847, 114), (229, 228), (131101, 228), (457, 456), (32377, 456), (160969, 456), (525313, 456), (160465489, 456), (275415303169, 456)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7, p13, p571, p174763, p524287, p1212847, p229, p131101, p457, p32377, p160969, p525313, p160465489, p275415303169⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row58 : Row 58 :=
  of_small 58 29 1 8 1 [3, 5, 17] p29
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row59 : Row 59 :=
  of_small 59 59 1 4 1 [3, 5] p59
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row60 : Row 60 :=
  of_scan 60 225
    54772946514740637550397580291948417984290550596772019716365735633830249554676108825675107379649667908381877889094862562075853883421812409225183359101727195281451228645141816699160546966173537338019855561705533444768463866215635481421396979926255961734175872807329753219710152237997046192695092837091207274494552720941263134821612825108923726178614590358006245316400533217834925894701280603426238689961493048786484973668925201199458018370292376962941235111842083733808540842639355130602308208501784222424239781832378451184267233714031771104932396559902876769143258894587597366443803070029921264620106473204374564765091183373730278597891109261660044005268239879502063597887075500164313470462852283175161799480625055426500534337961547517970614833183012341723068506602988731675576188109521095598866088575199537237016462
    wheel [(7, 2), (13, 2), (17, 2), (97, 2), (257, 2), (673, 2), (11, 10), (41, 10), (31, 30), (151, 30), (331, 30), (61, 60), (1321, 120), (241, 240), (61681, 240), (4562284561, 240), (394783681, 480), (4278255361, 480), (46908728641, 480)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p13, p17, p97, p257, p673, p11, p41, p31, p151, p331, p61, p1321, p241, p61681, p4562284561, p394783681, p4278255361, p46908728641⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row61 : Row 61 :=
  of_small 61 61 1 4 1 [3, 5] p61
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row62 : Row 62 :=
  of_small 62 31 1 8 1 [3, 5, 17] p31
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row63 : Row 63 :=
  of_scan 63 1323
    4397566230663932599820679306416411782863247743147983813674196060161631840032472087017710261593943436037283900438492845697424578185496835051151894600505295812897343918364750228158327189308446040454441190804224664724531845810473515567107845996941976367968487259830703134189399307219851606474692333841817491951443173959577640510770964998679533582183164304797641320831746367094331980543243227275091513353197218539778090846224082027038638153431805573691667228916987975321871376095188938679565249288314968640934289550286362917032137484121746286594252195434891509316454797101942248821391859458648269606880710048380114274050262737866290516269384479804579124740452486910872936886731633720264819707055460430560380863625543460953030144378658117170784742669291717248134969007794321040560136325916012129464776314997939431696821799258
    wheel [(5, 2), (13, 2), (19, 2), (37, 2), (73, 2), (109, 2), (29, 14), (113, 14), (43, 42), (337, 42), (1429, 42), (14449, 42), (127, 126), (5419, 126), (40388473189, 252), (118750098349, 252), (92737, 504), (649657, 504), (77158673929, 504)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p13, p19, p37, p73, p109, p29, p113, p43, p337, p1429, p14449, p127, p5419, p40388473189, p118750098349, p92737, p649657, p77158673929⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row64 : Row 64 :=
  of_scan 64 1
    6888570979814780275503084588336761579858624069515330994536596181972158431117813892939827207527475211104615807191345078573867732046977996925236098507621821941494009876963499522308120404045721216507010961227272748841000434595342038492864129693436425290363606690216228344546326891325294686098488845426062055415606336833920680936688075421078845038122774729077650968222269133435763494888495753206923279905786269617723901709732864988430165342299726958335539261515354590734455952573332737614597551617219436788544272417123020650343130951627343118124454109607593857649791800833931659716551680506291581021071004129860505214389883445225218022535642650786225569744959451950404194725390874807881094766943968943608365536996744214611027490820008281573855019958821501346508432639440298527265511582490751843996102466241365903047010270935785774591118482
    wheel [(3, 2), (5, 4), (17, 8), (641, 32), (6700417, 32), (257, 256), (274177, 256), (67280421310721, 256), (65537, 512), (59649589127497217, 512), (5704689200685129054721, 512)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17, p641, p6700417, p257, p274177, p67280421310721, p65537, p59649589127497217, p5704689200685129054721⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row65 : Row 65 :=
  of_small 65 13 1 20 25 [3, 11, 31, 41] p13
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p11, p31, p41⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row66 : Row 66 :=
  of_scan 66 9
    3941697523479010870208689185238977756871322412991620073237487726715839059066601222619120982039730823961202728386763907854828080420812869766209393682566355762684358619535210792667245678972313279506476443949033279846234710753717195190171421086198856955486969664484220242887454206660229771290085210500901096557128088437157936314920856217783660653814399518263134252972055618091272947626800309947623202753967633556917528292011251627757327459346085786324572239506474038079877261982711735769087447128108089089867445339477063921477722850887397470396860534008017470038591068806201612756805697050477839473425665017322217446592547988301944838126212596654271604636045958188811924618413092195562012152666932169632883160077510940958273376450305919932722509005811134724059525486369197660271036296311150124807361334502427803512822921629362
    wheel [(5, 2), (7, 2), (13, 2), (17, 2), (241, 2), (23, 22), (67, 22), (683, 22), (599479, 22), (397, 44), (312709, 44), (89, 88), (20857, 88), (353, 176), (2931542417, 176), (2113, 528), (7393, 528), (4327489, 528), (1761345169, 528), (98618273953, 528)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7, p13, p17, p241, p23, p67, p683, p599479, p397, p312709, p89, p20857, p353, p2931542417, p2113, p7393, p4327489, p1761345169, p98618273953⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row67 : Row 67 :=
  of_small 67 67 1 4 1 [3, 5] p67
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row68 : Row 68 :=
  of_small 68 17 1 16 17 [3, 5, 257] p17
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p257⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row69 : Row 69 :=
  of_scan 69 9
    69791645606317254448925890606897524984597733035707368569089501407171234960736267922448614791521044153111730556618765323823150884379771188265828100767948286808239741260671476784480341590862624651612896462271053846740911911435790569707522768166335877557276730491149674310115915191397550797263005685635435824807983367739362953324629266392250307629136620157895642031595349417194250133049838115615935673040843255181951679832312219117731425992782621938345835704274066893253204763022116533289001782778151495364767703963921602845522737319519156937047097107212208908888655982299069944690998747125661176206863836277306716908445404878504879608589755887100842588233187101486175237400830853788984070051891920275327164572030200435362215316012595648696663900498344030070332701890661746336180924754016031289287437669483180121812016618422874718
    wheel [(5, 2), (7, 2), (13, 2), (47, 46), (139, 46), (2796203, 46), (10052678938039, 46), (1013, 92), (30269, 92), (178481, 92), (277, 276), (5415624023749, 276), (1657, 552), (168749965921, 552), (70334392823809, 552)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p5, p7, p13, p47, p139, p2796203, p10052678938039, p1013, p30269, p178481, p277, p5415624023749, p1657, p168749965921, p70334392823809⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row70 : Row 70 :=
  of_scan 70 25
    227336290028943964295400010496994668535061346358574062383183420652191180769428497792593189934482287231888469689983417998622779892555575824027922641160511364073367465899367414957523553098490834285246304178431332223350880766135318084948475508310470786148436746907798552370397167128153051927829860629290059050346646819425617897327164526442356150449315907258709774025598208565512930772930587849443651074966963725823922263377436923593656724290689602294304169622509975557746602450864038072578952758412362241074613806283218727110393181642180905095376500648750127204725026820558288367946991239027216067048954789724357242480573034562719183991475648484135442102112291770736833108118982313650455113231737331922441964869567285129215531528208878577376364754140554943234092981163810863715439918091175250461255121643931693385698417975053062
    wheel [(3, 2), (11, 2), (17, 2), (31, 2), (41, 2), (61681, 2), (29, 14), (43, 14), (113, 14), (127, 14), (71, 70), (86171, 70), (47392381, 140), (281, 280), (122921, 280), (7416361, 280), (15790321, 560), (84179842077657862011867889681, 560)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p11, p17, p31, p41, p61681, p29, p43, p113, p127, p71, p86171, p47392381, p281, p122921, p7416361, p15790321, p84179842077657862011867889681⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row71 : Row 71 :=
  of_small 71 71 1 4 1 [3, 5] p71
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem row72 : Row 72 :=
  of_scan 72 27
    9917150978529539740839785560037437765917847959975354830860131475223150779858138815056492137022253417869526781025379102115639735704036080256352348704735628033586803407318658557059661132851947877270690576502930793642095367789985541834834747186268651630239844626113354536890222872622343598849053772644539177029662103468502092596058816727040829414197994758249498814528242817054881088221950562440649491303012203299767595974228584949264228009382542308538846985415899099497972044553916624507144381964363123724281201112489556539932211834425790413625487656844360885640611418726674349397189619517801087227744063857904287712440713030429687895070753485061531662716792950030834616739684409539870910865604311514938742504844743850105893282394643634635603114530807147606565866472477859647618026043988251137527725979506510049218
    wheel [(7, 2), (19, 2), (5, 4), (13, 4), (37, 4), (109, 4), (73, 8), (17, 16), (257, 16), (65537, 16), (241, 48), (433, 48), (38737, 48), (97, 96), (673, 96), (193, 192), (22253377, 192), (577, 576), (1153, 576), (6337, 576), (38941695937, 576), (278452876033, 576), (487824887233, 576)]
    (by
      simp only [List.map_cons, List.map_nil, List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p19, p5, p13, p37, p109, p73, p17, p257, p65537, p241, p433, p38737, p97, p673, p193, p22253377, p577, p1153, p6337, p38941695937, p278452876033, p487824887233⟩)
    wheel_dvd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row73 : Row 73 :=
  of_small 73 73 1 4 1 [3, 5] p73
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row74 : Row 74 :=
  of_small 74 37 1 8 1 [3, 5, 17] p37
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p3, p5, p17⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row75 : Row 75 :=
  of_small 75 5 2 12 45 [7, 13] p5
    (by
      simp only [List.forall_mem_cons, all_nil, and_true]
      exact ⟨p7, p13⟩)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem interval (s : ℕ) (hhi : s ≤ 75) (hlo : 33 ≤ s) : Row s := by
  interval_cases s
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75

end HaslerInterval

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro s p hhi hlo hp ho hs _ hd
  exact HaslerInterval.interval s hhi hlo p hp ho hs hd
