import OMAReductions.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Sharp finite and unbounded families of partition gcd witnesses

For every prime q > 11 properly dividing M ≤ 2601 we certify a
partition number with gcd exactly q by index 7270. Both endpoints are
sharp for this uniform statement. We also allow M = qd of unbounded size
for q ≤ 619 when d has at most two distinct prime factors.

We compute all partition numbers at once. Split Euler's pentagonal
series by sign and use a single base-2^308 congruence. The digit bounds
rule out carries, so the congruence proves all the recurrence rows.
The geometric lifting used to guess the table is outside the soundness
argument. Only the final congruence and the digit bounds are needed.
-/

-- Step mo-327108.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1
-- Euler recurrence and uniqueness via check_table by @Eloitor in
-- reductions/mo-327108.R1.H2.R2.lean. The earlier finite witness
-- strategy is due to @PythonProgrammer77, see
-- proofs/mo-327108.R1.H2.R2.H2.R1.H1.lean and board entry 3250787
-- on the use of pairwise coprime cofactors.

namespace PartitionGCD

open Finset

private def lane (b n x : ℕ) : ℕ := x / b^n % b

private lemma splitSum (b : ℕ) (s : Finset ℕ) (u : ℕ → ℕ) :
    (∑ k ∈ s, u k) = (∑ k ∈ s, u k % b) + b * ∑ k ∈ s, u k / b := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun k _ => (Nat.mod_add_div (u k) b).symm)

private lemma lane_succ (b n x : ℕ) : lane b (n+1) x = lane b n (x/b) := by
  rw [lane, lane, Nat.div_div_eq_div_mul, pow_succ']

/-- Equality of the low N digits implies equality of the corresponding
sums of digits if neither column sum has a carry. -/
private lemma columns {b : ℕ} (hb : 1 < b) (s : Finset ℕ) (N a : ℕ) (u v : ℕ → ℕ)
    (h : (∑ k ∈ s, u k) ≡ a + ∑ k ∈ s, v k [MOD b ^ N])
    (hu : ∀ n < N, (∑ k ∈ s, lane b n (u k)) < b)
    (hv : ∀ n < N, lane b n a + (∑ k ∈ s, lane b n (v k)) < b) :
    ∀ n < N, (∑ k ∈ s, lane b n (u k)) = lane b n a + ∑ k ∈ s, lane b n (v k) := by
  induction N generalizing a u v with
  | zero => intro n hn; omega
  | succ N ih =>
    have h0 := hu 0 (by omega)
    have h1 := hv 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at h0 h1
    have ha : a + ∑ k ∈ s, v k =
        (a % b + ∑ k ∈ s, v k % b) + b * (a / b + ∑ k ∈ s, v k / b) := by
      calc
        _ = a % b + b * (a / b) + ((∑ k ∈ s, v k % b) + b * ∑ k ∈ s, v k / b) :=
          congrArg₂ (· + ·) (Nat.mod_add_div a b).symm (splitSum b s v)
        _ = _ := by ring
    rw [pow_succ', splitSum b s u, ha] at h
    have e := h.of_dvd (dvd_mul_right b (b^N))
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1] at e
    intro n hn
    cases n with
    | zero => simpa only [lane, pow_zero, Nat.div_one] using e
    | succ n =>
      rw [e] at h
      have hh := Nat.ModEq.mul_left_cancel' (by omega : b ≠ 0)
        (Nat.ModEq.add_left_cancel' _ h)
      simp only [lane_succ]
      apply ih (a / b) (fun k => u k / b) (fun k => v k / b) hh _ _ n (by omega)
      · intro i hi
        simpa only [lane_succ] using hu (i+1) (by omega)
      · intro i hi
        simpa only [lane_succ] using hv (i+1) (by omega)

private lemma lane_shift {b : ℕ} (hb : 1 < b) (n j t : ℕ) :
    lane b n (b^j * t) = if j ≤ n then lane b (n-j) t else 0 := by
  unfold lane
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_div_mul_left _ _ (pow_pos (by omega : 0 < b) j)]
  · have hj : n + 1 ≤ j := by omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj
    rw [hi, pow_add, pow_succ, mul_assoc, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < b) n)]
    simp

private lemma lane_one {b : ℕ} (hb : 1 < b) (n : ℕ) :
    lane b n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [lane, Nat.mod_eq_of_lt hb]
  | succ n =>
    have h : 1 < b ^ (n+1) := one_lt_pow₀ hb (by omega)
    simp [lane, Nat.div_eq_of_lt h]

private def plusOff (k : ℕ) := if k % 2 = 0 then k * (3*k+1)/2 else (k+1)*(3*k+2)/2
private def minusOff (k : ℕ) := if k % 2 = 0 then (k+1)*(3*k+2)/2 else k*(3*k+1)/2

private def evalMask (w K : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range K).map (fun k => (1 : ℕ) <<< (w*f k))).sum

private def width : ℕ := 308
private def count : ℕ := 7271
private def terms : ℕ := 70
private def plus : ℕ := evalMask width terms plusOff
private def minus : ℕ := evalMask width terms minusOff
private def radix : ℕ := 2 ^ width

private def refineTable (depth : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i x =>
    let m := radix ^ min count (2^(i+1))
    let a := (m + (minus % m) - (plus % m)) % m
    (x * ((2+a*x) % m)) % m) depth

private def full : ℕ := refineTable 13

private def cell (x n : ℕ) : ℕ :=
  (x >>> (width * n)) % radix

private def entry (i : ℕ) := cell full i

set_option maxHeartbeats 4000000 in
private theorem packed : evalMask width terms plusOff * full ≡
    1 + evalMask width terms minusOff * full [MOD (2 ^ width) ^ count] := by
  rw [Nat.ModEq]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65000 in
private theorem checks : ∀ i : Fin count, entry i.val < 2 ^ 300 ∧
    (i.val < 7270 → (entry i.val).gcd 1438 ≠ 719) ∧
    (entry i.val).gcd 2602 ≠ 1301 := by decide +kernel

private lemma mask_eval (w K : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    evalMask w K f * t = ∑ k ∈ range K, (2 ^ w) ^ f k * t := by
  unfold evalMask
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_mul]
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]

private lemma bound_sum {K b n x U : ℕ}
    (hb : 1 < b) (f : ℕ → ℕ) (h : ∀ i ≤ n, lane b i x < U) :
    (∑ k ∈ range K, lane b n (b^(f k) * x)) ≤ K * U := by
  calc
    _ ≤ ∑ _k ∈ range K, U := by
      refine sum_le_sum ?_
      intro k _
      rw [lane_shift hb]
      split
      · exact (h _ (Nat.sub_le _ _)).le
      · exact Nat.zero_le _
    _ = _ := by simp

private lemma residue_rows {K N b U x : ℕ} (hb : 1 < b) (hlim : 1 + K * U < b)
    (hu : ∀ i < N, lane b i x < U)
    (hh : (∑ k ∈ range K, b ^ (plusOff k) * x) ≡
      1 + (∑ k ∈ range K, b ^ (minusOff k) * x) [MOD b^N]) :
    ∀ i < N, (∑ k ∈ range K, (-1:ℤ)^k *
      ((if k * (3 * k + 1) / 2 ≤ i then
        (lane b (i - k * (3 * k + 1) / 2) x : ℤ) else 0) -
       (if (k+1) * (3 * k + 2) / 2 ≤ i then
        (lane b (i - (k+1) * (3 * k + 2) / 2) x : ℤ) else 0))) =
      if i = 0 then 1 else 0 := by
  have hc := columns hb (range K) N 1 (fun k => b ^ plusOff k * x)
    (fun k => b ^ minusOff k * x) hh
  have hmax (f : ℕ → ℕ) (n : ℕ) (hn : n < N) :=
    bound_sum (K := K) (n := n) hb f (fun i hi => hu i (lt_of_le_of_lt hi hn))
  specialize hc (fun n hn => (hmax plusOff n hn).trans_lt (by omega))
    (fun n hn => by
      have := hmax minusOff n hn
      rw [lane_one hb]
      split <;> omega)
  intro i hi
  have h := congrArg (fun z : ℕ => (z : ℤ)) (hc i hi)
  simp only [lane_one hb, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [← sub_eq_iff_eq_add.mpr h, ← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k _
  rw [lane_shift hb, lane_shift hb]
  by_cases hpar : k % 2 = 0
  · have hsgn := (Nat.even_iff.mpr hpar).neg_one_pow (α := ℤ)
    simp only [plusOff, minusOff, hpar, if_true, hsgn, one_mul, Nat.cast_ite, Nat.cast_zero]
  · have ho : Odd k := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hpar)
    rw [ho.neg_one_pow]
    simp only [plusOff, minusOff, if_neg hpar, neg_one_mul, neg_sub, Nat.cast_ite, Nat.cast_zero]

private lemma entry_eq (n : ℕ) : entry n = lane radix n full := by
  rw [entry, cell, Nat.shiftRight_eq_div_pow, pow_mul, lane]
  rfl

private theorem counts : ∀ i ≤ 7270, Fintype.card (Nat.Partition i) = entry i := by
  have h : (∑ k ∈ range terms, radix ^ (plusOff k) * full) ≡
      1 + ∑ k ∈ range terms, radix ^ (minusOff k) * full [MOD radix ^ count] := by
    rw [radix, ← mask_eval, ← mask_eval]
    exact packed
  have hc : ∀ i < count, lane radix i full < 2 ^ 300 := by
    intro i hi
    rw [← entry_eq]
    exact (checks ⟨i, hi⟩).1
  have hr := residue_rows (by decide +kernel : 1 < radix) (by decide +kernel : 1 + terms * 2^300 < radix) hc h
  refine OMA.R_mo_327108_R1_H2_R2.check_table (K := 69) (by decide) ?_
  intro i
  dsimp only
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [entry_eq]
  exact hr i.val i.isLt

private lemma triple {q d a b c : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hs : d.primeFactors.card ≤ 2) (hab : a.Coprime b) (hac : a.Coprime c)
    (hbc : b.Coprime c) :
    (q*a).gcd (q*d) = q ∨ (q*b).gcd (q*d) = q ∨ (q*c).gcd (q*d) = q := by
  have scale (x : ℕ) : (q*x).gcd (q*d) = q ↔ x.gcd d = 1 := by
    rw [Nat.gcd_mul_left]
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hq
      simpa using h
    · intro h
      rw [h, Nat.mul_one]
  have extract (x : ℕ) (hx : (q*x).gcd (q*d) ≠ q) :
      ∃ r ∈ d.primeFactors, r.Prime ∧ r ∣ x := by
    have hne : x.gcd d ≠ 1 := fun h => hx ((scale x).mpr h)
    let r := (x.gcd d).minFac
    have hr : r.Prime := Nat.minFac_prime hne
    have hrg : r ∣ x.gcd d := Nat.minFac_dvd _
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrg.trans (Nat.gcd_dvd_right _ _), hd.ne'⟩,
      hr, hrg.trans (Nat.gcd_dvd_left _ _)⟩
  have incompatible {x y r : ℕ} (hxy : x.Coprime y) (hr : r.Prime)
      (hrx : r ∣ x) (hry : r ∣ y) : False := by
    have hdiv := Nat.dvd_gcd hrx hry
    change x.gcd y = 1 at hxy
    rw [hxy] at hdiv
    exact hr.not_dvd_one hdiv
  by_contra h
  obtain ⟨r, hrd, hr, hra⟩ := extract a (fun ha => h (Or.inl ha))
  obtain ⟨s, hsd, hsPrime, hsb⟩ := extract b (fun hb => h (Or.inr (Or.inl hb)))
  obtain ⟨t, htd, _, htc⟩ := extract c (fun hc => h (Or.inr (Or.inr hc)))
  have hrs : r ≠ s := by
    intro he
    subst s
    exact incompatible hab hr hra hsb
  have hrt : r ≠ t := by
    intro he
    subst t
    exact incompatible hac hr hra htc
  have hst : s ≠ t := by
    intro he
    subst t
    exact incompatible hbc hsPrime hsb htc
  have hsub : ({r, s, t} : Finset ℕ) ⊆ d.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrd
    · exact hsd
    · exact htd
  have hrNot : r ∉ ({s, t} : Finset ℕ) := by simp [hrs, hrt]
  have hsNot : s ∉ ({t} : Finset ℕ) := by simp [hst]
  have hcard : ({r, s, t} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hrNot, Finset.card_insert_of_notMem hsNot,
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

/- Thirteen bits per index. In the finite interval only six primes
require a second candidate. Both the choice and the gcd are checked. -/
private def first (q : ℕ) : ℕ :=
  ((0x1e4c000000000000000096980006a8000000000000000056f0000000000644800014c000000000000000000000000000000000000000000000000000000006f0000000000000000000000000000002600000000000000000000000000000000000002de00000000000000003ec00025440000000000000000b0d8000000000000000081a0000000002aa400000000000000000000000000000000000193400000000000000000000000eee000000000000000009300000000000000000086000000000000000000000000000004c2000000000000000000000000e7000000000000000000000000000000b3200010f0000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000d8380000000000000000af20000000000000000000000008a00000000000000004c18000000000000000051e00000000009d000006900000000000290000000000000000000000000000000000000000000000000000000029600000000000000003c1000119a000000000000000000000000000003350000eb400000000000000000000000000000789000000000000000002960006ed8000000000000000000000000000005c800001c0000000000000000028a0000000001ede0000000000000000000000000000000000009b6000000000000000025c0000000000000000000000011b80000000000000001d5c000000000000000001e800000000018e0000000000000000000000000000000000000000000f2c000000000000000011f00000000000000000a38000000000217e0000000000000000000000060000000000000000000000000000000ca000000000000000000000000262000000000041a0000000000000000000000000000000000000000000000000000000000000007d80000000001c980010b8000000000149400000000000000000000000000000000000000000017e000000000016500003a600000000007280000000000000000000000000000000000000000001a70000000000000000000000000000029da00003b000000000078e00015460000000000000000000000000000032d000168e000000000000000000000000000000000000142000000000000000000000000000004b88000000000000000000000000000000000000000002e5200000000010d40000000000000000000000048c0000000001776000000000000000004c0000000000000000000000029d00000000008ea800000000000000025d4000000000000000019d80000000000000000000000e330000000000000000000000000000005200000000000000000000000028c0000000000000000000000000000017d8000000000000000000000017d800000000000000001da00000000020f400000000000000000000000000000000000080a00035600000000000000000c960000000000000000203800000000007f000008a0000000000000000000000000000001880000000000000000000000000000000000056b0000f500000000001b0a00000000000000003a3800000000000000011700000b780000000000000000c84000000000000000065280000000000000000000000000000210200000000000000000cb8001188000000000000000049100000000000000000a72000000000000000000000000000002518000000000000000054200000000000000000000000000000000000000000000000000000000ae8000184000000000000000000000000000000000000a66000000000000000006000000000006e88000000000000000000000051d8000000000222800000000000000000000001c8800000000000000000000000000000000000501800000000004e00000f20000000000c8600000000000000000000001d8400000000000000002f6800000000045b800000000000000014a40000bc00000000000000000000000000000042000041500000000000000000000000000000007800000000000000000000000c8e000000000091e00000000000000000000000c9600000000000000001f400000000000e7000000000000000000b600000000000000009d18000000000000000000000013600000000000000002c20000000000020a000074800000000000000000000000000000a880000000000000000209000000000000000000000000000000000000000000017c00000000037ca0001ae0000000000074800000000000000000000000000000000000000000016e0000000000000000000000000000002f800004a00000000009d0000000000000000022380007c8000000000000000079e000000000000000005b4000000000000000029c00000000000000000000000000000080e0001b9000000000000000006e40000000000ec40005f38000000000123800000000000000000000000000000000000140000000000000000000000000000000000000600000134e00000000025fa0006078000000000000000000000000000004ec0000b80000000000000000137e000000000000000008a000000000024e0000000000000000277a0000000000000000065800029a0000000000000000000000000000060780014340000000000000000024800000000016d00000000000000000000000000000000000000000002b2000000000154c0001728000000000056000001a000000000084e000000000000000000000004d800000000000000001f5000000000003d8000000000000000023e0000c880000000002838000000000000000016e00002e800000000000000001b4000000000000000032c80000000000c080005f600000000003da00000000000000001a180000b60000000000000000024800000000004d800056e000000000028c000000000000000000000000000000000000000000 : ℕ) >>> (13*q)) % 8192

private def chooseIndex (q d : ℕ) : ℕ :=
  if (entry (first q)).gcd (q*d) = q then first q
  else if q = 281 then 538 else if q = 491 then 86 else if q = 727 then 3737
  else if q = 809 then 5375 else if q = 811 then 2127 else 2705

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem finite_check : ∀ q : Fin 1301, 11 < q.val → q.val.Prime →
    ∀ d : Fin (2601 / q.val + 1), 2 ≤ d.val →
      chooseIndex q.val d.val ≤ 7270 ∧
      (entry (chooseIndex q.val d.val)).gcd (q.val * d.val) = q.val := by
  decide +kernel

/-- No restriction on the exponents of the prime factors of M is needed. -/
theorem through2601 {q M : ℕ} (hq : q.Prime) (hl : 11 < q) (hd : q ∣ M)
    (hlt : q < M) (hu : M ≤ 2601) :
    ∃ i ≤ 7270, (Fintype.card (Nat.Partition i)).gcd M = q := by
  obtain ⟨d, rfl⟩ := hd
  have hd2 : 2 ≤ d := by
    by_contra! h
    have : q * d ≤ q * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq2 : q * 2 ≤ q * d := Nat.mul_le_mul_left _ hd2
  have hd' : d ≤ 2601 / q := (Nat.le_div_iff_mul_le hq.pos).mpr (Nat.mul_comm q d ▸ hu)
  have hx : chooseIndex q d ≤ 7270 ∧ (entry (chooseIndex q d)).gcd (q*d) = q :=
    finite_check ⟨q, by omega⟩ hl hq ⟨d, by change d < 2601 / q + 1; omega⟩ hd2
  refine ⟨chooseIndex q d, hx.1, ?_⟩
  rw [counts _ hx.1]
  exact hx.2

set_option maxRecDepth 16000 in
/-- At q = 719 the witness 7270 cannot be lowered. Raising the modulus
bound even by one would also require a new index bound. -/
theorem sharp :
    (∀ i < 7270, (Fintype.card (Nat.Partition i)).gcd 1438 ≠ 719) ∧
    (Fintype.card (Nat.Partition 7270)).gcd 1438 = 719 ∧
    (∀ i ≤ 7270, (Fintype.card (Nat.Partition i)).gcd 2602 ≠ 1301) := by
  have lo : ∀ i < 7270, (Fintype.card (Nat.Partition i)).gcd 1438 ≠ 719 := by
    intro i hi
    rw [counts i hi.le]
    exact (checks ⟨i, by change i < 7271; omega⟩).2.1 hi
  refine ⟨lo, ?_, ?_⟩
  · obtain ⟨i, hi, hg⟩ := through2601 (q := 719) (M := 1438)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    have he := hi.eq_of_not_lt (fun h => lo i h hg)
    rw [← he]
    exact hg
  · intro i hi
    rw [counts i hi]
    exact (checks ⟨i, by change i < 7271; omega⟩).2.2

/- The next certificate packs three indices per prime, in fields of
thirteen bits. Their quotients by q have disjoint prime supports. -/
private def idx (q r : ℕ) : ℕ :=
  ((0x7a406202340000000000ffa7a80980000000000000000000000000000025a0c6751e000000000000000000000000000000000000000000000000040d9d1c26600000000000000000000000000000000000000000000000011707390fa000000000039110bc2de0000000000000000000000000000000000000000000000001cd0a8f32100000000000000000000000000000000000000000000000006e3b5b84620000000000000000000000000000000000000000000000000000000000000000000000000000000000000002102b4137c00000000000000000000000000000000000000000000000001ee0cf832e00000000034448c404380000000000000000000000000000000000000000000000008e73efd244000000000000000000000000000000000000000000000000179253909e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000894928c23c00000000000000000000000000000000000000000000000011082a10de800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b95e029200000000013ee6e5061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c865331ca00000000000000000000000000000000000000000000000003f8830014e000000000000000000000000000001dd84441aa000000000000000000000000000000000000000000000000000000000000000000006a728ec0ac000000000000000000000000000004f611141a4000000000000000000000000000000000000000000000000000000000000000000004669b60722000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cfa80c03c00000000000000000000000000000176052c138000000000051e12703c8000000000000000000000000000011e464313c00000000000000000000000000000000000000000000000000000000000000000000227aec20718000000000000000000000000000000000000000000000000a6e17b41400000000000000000000000000000047f22dc08c0000000000000000000000000000000000000000000000002cb67ca03e80000000000bc03d80b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004342100e68000000000415042420e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000008940d501e0000000000000000000000000000000000000000000000000000000000000000000024066470b300000000000000000000000000000149648f215800000000000000000000000000000000000000000000000000000000000000000001d7e3fa08c00000000000000000000000000000000000000000000000005cf0fa03b2000000000000000000000000000000e701f80e60000000000000000000000000000000000000000000000000cf811702d80000000000000000000000000000000000000000000000009d1b14c1000000000000000000000000000000000000000000000000000000000000000000000048109b03140000000000000000000000000000000000000000000000002bd826806f80000000000000000000000000000294415e082800000000011a868c1d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2254411f00000000000000000000000000000000000000000000000003f7904855400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009980be04000000000000000000000000000000045c21405280000000003a8111403e000000000000000000000000000002e586b81d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006161d905b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab051c0be0000000002ab621a012800000000000000000000000000000dd04e80598000000000000000000000000000000000000000000000000336111c6ce0000000000894330060800000000000000000000000000000000000000000000000079e04841d800000000000000000000000000000000000000000000000005b41a906280000000000000000000000000000000000000000000000002e194e002e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096840701700000000001b909982c200000000000000000000000000000000000000000000000006e422009e000000000000000000000000000000ec428403980000000005f3834c06e000000000000000000000000000001238374080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002378a000c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000b4c07600000000006c40d103b000000000000000000000000000000dea0720148000000000834b03c09600000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec1ea09b000000000026b86b02e00000000000000000000000000000000000000000000000000a0006b02780000000000000000000000000000000000000000000000000e5845002c000000000000000000000000000003fa927078000000000000000000000000000000000000000000000000013bc60303a00000000000000000000000000000000000000000000000000d2853019600000000003f81980a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b01200780000000000a7205802100000000000000000000000000000000000000000000000005db0184092000000000000000000000000000002150b6805000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b815901f8000000000000000000000000000007141540a000000000001878b940c0000000000000000000000000000000d202b009c00000000002e01640068000000000000000000000000000005040460160000000000000000000000000000000000000000000000000000000000000000000004d808600c8000000000000000000000000000000000000000000000000048816003a0000000000000000000000000000004f022c0f6000000000000000000000000000000000000000000000000012809101700000000000c880dc0560000000000000000000000000000003f81cc05e000000000000000000000000000000000000000000000000029c0b70398000000000032017406c00000000000000000000000000000000000000000000000001b404201a000000000000000000000000000000000000000000000000006481e0070000000000000000000000000000000c081a4036000000000027202d0118000000000000000000000000000002320a602b00000000000000000000000000000000000000000000000000790194058000000000029805b00d000000000000000000000000000000000000000000000000002b01240400000000000000000000000000000004d80bc028000000000011203c01b00000000000000000000000000000028c13700e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) >>> (39*q + 13*r)) % 8192

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem disjoint_check : ∀ q : Fin 620, 11 < q.val → q.val.Prime →
    let i := idx q.val 0
    let j := idx q.val 1
    let k := idx q.val 2
    let a := entry i / q.val
    let b := entry j / q.val
    let c := entry k / q.val
    i ≤ 7270 ∧ j ≤ 7270 ∧ k ≤ 7270 ∧
    entry i = q.val * a ∧ entry j = q.val * b ∧ entry k = q.val * c ∧
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  decide +kernel

/-- Arbitrarily large cofactor d supported on at most two primes. The
index bound is independent of the primes in d and of their powers. -/
theorem unbounded {q d : ℕ} (hq : q.Prime) (hl : 11 < q) (hu : q ≤ 619)
    (hd : 0 < d) (hs : d.primeFactors.card ≤ 2) :
    ∃ i ≤ 7270, (Fintype.card (Nat.Partition i)).gcd (q*d) = q := by
  obtain ⟨hi, hj, hk, ha, hb, hc, hab, hac, hbc⟩ :=
    disjoint_check ⟨q, by omega⟩ hl hq
  rcases triple hq.pos hd hs hab hac hbc with e | e | e
  · refine ⟨idx q 0, hi, ?_⟩
    rw [counts _ hi, ha]
    exact e
  · refine ⟨idx q 1, hj, ?_⟩
    rw [counts _ hj, hb]
    exact e
  · refine ⟨idx q 2, hk, ?_⟩
    rw [counts _ hk, hc]
    exact e

end PartitionGCD

theorem OMA.solution : OMA.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro M hm hu hpow _ _ q hq hd hl
  have hlt : q < M := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ?_
    rintro rfl
    exact hpow hq.isPrimePow
  obtain ⟨i, _, hi⟩ := PartitionGCD.through2601 hq hl hd hlt (hu.trans (by decide))
  exact ⟨i, hi⟩
