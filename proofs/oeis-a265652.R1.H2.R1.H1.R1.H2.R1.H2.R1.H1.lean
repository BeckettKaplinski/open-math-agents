import OMAReductions.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A uniform noncoprime representation by sums of divisors

Every m from 10493 to 20984, of either parity, admits indices n = a*p and k
with 1 < a ≤ 9, a ∣ k, a < k, k ≤ 909, and p a prime above k.
Their gcd is a. Thus T(n,k) = σ(a)*p + σ(k). Both bounds on a and k are
sharp in this family with the other bound held fixed.

We sieve the multiples s*p of primes in parallel, with stride s = σ(a).
Shifting removes p ≤ k and adds σ(k). The union of the resulting masks
certifies existence and the two obstructions to improving the bounds.
No hypothesis excluding another kind of representation is needed.

Both indices can also be multiplied by any d coprime to 6994!, multiplying
the represented value by σ(d). Even powers of 8191 give an unbounded
sequence of odd multipliers common to all m in the interval.
-/

namespace UnionSums

open ArithmeticFunction Finset

private def pairs (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    (if n % (k+1) = 0 then
      (k+1) + (if k+1 < n / (k+1) then n / (k+1) else 0)
     else 0) + pairs n k

def divSum (n : ℕ) : ℕ := pairs n n.sqrt

private lemma pairs_eq (n m : ℕ) :
    pairs n m = ∑ d ∈ Icc 1 m,
      if d ∣ n then d + (if d < n / d then n / d else 0) else 0 := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    have h : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [pairs, h, sum_insert (by simp), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

theorem divSum_eq {n : ℕ} (hn : 0 < n) : divSum n = sigma 1 n := by
  have cut : (Icc 1 n.sqrt).filter (· ∣ n) =
      n.divisors.filter (· ≤ n.sqrt) := by
    ext i
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hn.ne'⟩, h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩⟩
  let g (d : ℕ) := if n.sqrt < d then d else 0
  have split : (∑ d ∈ n.divisors, d) =
      ∑ d ∈ n.divisors, ((if d ≤ n.sqrt then d else 0) + g (n / d)) := by
    rw [sum_add_distrib, Nat.sum_div_divisors n g, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases le_or_gt d n.sqrt with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  rw [divSum, pairs_eq, ← sum_filter, cut, sum_filter, sigma_one_apply, split]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have he : n.sqrt < n / d ↔ d < n / d := by
    rw [Nat.sqrt_lt]
    conv_lhs => lhs; rw [← Nat.mul_div_cancel' hdvd]
    exact Nat.mul_lt_mul_right (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp)
  by_cases h : d ≤ n.sqrt
  · simp [g, he, h]
  · have hlt : n / d < d := (Nat.div_lt_iff_lt_mul hp).mpr (Nat.sqrt_lt.mp (not_le.mp h))
    simp [g, he, h, not_lt.mpr hlt.le]

def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let w := multiples d t
    w ||| (w <<< (d * 2^t))

theorem stride_iff {d t i : ℕ} (hd : 0 < d) :
    (multiples d t).testBit i = true ↔ ∃ j : ℕ, j < 2^t ∧ i = d*j := by
  induction t generalizing i with
  | zero =>
    rw [multiples, Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp
  | succ t ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, Nat.pow_succ]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨hi, j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨2^t + j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge (d*j) (d*2^t) with h | h
      · exact Or.inl ⟨j, (Nat.mul_lt_mul_left hd).mp h, rfl⟩
      · have hle : 2^t ≤ j := Nat.le_of_mul_le_mul_left h hd
        exact Or.inr ⟨h, j - 2^t, by omega, (Nat.mul_sub d j (2^t)).symm⟩

def bound : ℕ := 8192

def strike (s d : ℕ) := multiples (s*d) (13 - d.log2) <<< (s*(2*d))

def union (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun i r => f i ||| r) 0

def bad (s : ℕ) := multiples s 1 ||| union (List.range 90) (fun i => strike s (i+2))

private theorem prime_of_avoids {n : ℕ} (lo : 2 ≤ n) (hi : n < bound)
    (h : ∀ d : ℕ, 2 ≤ d → d ≤ 91 → ¬ ∃ j : ℕ, n = 2*d+d*j) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro d hd hs hdvd
  have hn : n.sqrt < 91 := Nat.sqrt_lt.mpr (by unfold bound at hi; omega)
  have ds : d < n := lt_of_le_of_lt hs (Nat.sqrt_lt_self lo)
  obtain ⟨c,hc⟩ := hdvd
  have hc2 : 2 ≤ c := by
    by_contra! bad
    interval_cases c <;> simp_all
  refine h d hd (by omega) ⟨c-2,?_⟩
  rw [mul_comm 2,← Nat.mul_add,Nat.add_sub_of_le hc2,hc]

private theorem bit_union (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (union l f).testBit i = true ↔ ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [union]
  | cons x l ih =>
    change (f x ||| union l f).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

private theorem capacity (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 91) :
    bound ≤ d*2^(13-d.log2) := by
  have tab : ∀ i : Fin 90, bound ≤ (i.val+2)*2^(13-(i.val+2).log2) := by
    decide +kernel
  have h := tab ⟨d-2,by omega⟩
  change bound ≤ (d-2+2)*2^(13-(d-2+2).log2) at h
  rwa [Nat.sub_add_cancel hd] at h

private theorem stride_scale {s d t n : ℕ} (hs : 0 < s) (hd : 0 < d) :
    (multiples (s*d) t).testBit (s*n) = true ↔ ∃ j : ℕ, j < 2^t ∧ n = d*j := by
  rw [stride_iff (Nat.mul_pos hs hd)]
  simp only [Nat.mul_assoc, Nat.mul_right_inj hs.ne']

theorem hit {s d n : ℕ} (hs : 0 < s) (hd : 2 ≤ d) (hu : d ≤ 91) (hn : n < bound) :
    (strike s d).testBit (s*n) = true ↔ ∃ j : ℕ, n = 2*d+d*j := by
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      ge_iff_le, Nat.mul_le_mul_left_iff hs, ← Nat.mul_sub, stride_scale hs (by omega : 0 < d)]
  constructor
  · rintro ⟨_,j,_,h⟩
    exact ⟨j,by omega⟩
  · rintro ⟨j,h⟩
    have hl : d*j < d*2^(13-d.log2) := lt_of_lt_of_le (by omega) (capacity d hd hu)
    exact ⟨by omega,j,(Nat.mul_lt_mul_left (by omega : 0 < d)).mp hl,by omega⟩

theorem unmarked {s n : ℕ} (hs : 0 < s) (h : n < bound) :
    (bad s).testBit (s*n) = false ↔
      2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d ≤ 91 → ¬ ∃ j : ℕ, n = 2*d+d*j := by
  have two : (multiples s 1).testBit (s*n) = false ↔ 2 ≤ n := by
    rw [← Bool.not_eq_true, stride_iff hs]
    simp only [Nat.mul_right_inj hs.ne', pow_one]
    constructor
    · intro hn; by_contra! hlt; exact hn ⟨n,hlt,rfl⟩
    · rintro hn ⟨i,hi,rfl⟩; omega
  rw [bad,Nat.testBit_or,Bool.or_eq_false_iff,two]
  refine and_congr_right fun _ => ?_
  rw [← Bool.not_eq_true,bit_union]
  constructor
  · intro no d hd hu ex
    apply no
    refine ⟨d-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact (hit hs hd hu h).mpr ex
  · rintro no ⟨i,hi,t⟩
    have := List.mem_range.mp hi
    exact no (i+2) (by omega) (by omega) ((hit hs (by omega) (by omega) h).mp t)

def primes (s : ℕ) :=
  let x := multiples s 13
  x ^^^ (x &&& bad s)

theorem primes_iff {s b : ℕ} (hs : 0 < s) :
    (primes s).testBit b = true ↔ ∃ p, p < bound ∧ p.Prime ∧ b = s*p := by
  have test : (primes s).testBit b = true ↔
      (multiples s 13).testBit b = true ∧ (bad s).testBit b = false := by
    simp only [primes, Nat.testBit_xor, Nat.testBit_and]
    cases (multiples s 13).testBit b <;> cases (bad s).testBit b <;> decide
  rw [test, stride_iff hs]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ok⟩
    obtain ⟨lo, no⟩ := (unmarked hs hp).mp ok
    exact ⟨p, hp, prime_of_avoids lo hp no, rfl⟩
  · rintro ⟨p, hp, pr, rfl⟩
    refine ⟨⟨p,hp,rfl⟩, (unmarked hs hp).mpr ⟨pr.two_le,?_⟩⟩
    rintro d hd _ ⟨j,h⟩
    have hdv : d ∣ p := by
      rw [h]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
    rcases (Nat.dvd_prime pr).mp hdv with a|a <;> omega

def line (s k : ℕ) : ℕ :=
  let start := s*(k+1)
  (primes s >>> start) <<< (start + divSum k)

def block (K a : ℕ) :=
  union (List.range (K/a-1)) fun i => line (divSum a) (a*(i+2))

def cover (A K : ℕ) :=
  union (List.range (A-1)) fun i => block K (i+2)

theorem sigma_lower {a : ℕ} (ha : 1 < a) : 3 ≤ sigma 1 a := by
  have h : ({1,a} : Finset ℕ) ⊆ a.divisors := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    have han : a ≠ 0 := by omega
    rcases hz with rfl | rfl <;> simp [Nat.mem_divisors, han]
  rw [sigma_one_apply]
  have v := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) h
  rw [sum_insert (by simp [ha.ne]), sum_singleton] at v
  omega

theorem line_iff {s k m : ℕ} (hs : 0 < s) :
    (line s k).testBit m = true ↔
      ∃ p, p < bound ∧ p.Prime ∧ k < p ∧ m = s*p + divSum k := by
  unfold line
  dsimp only
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight, primes_iff hs]
  constructor
  · rintro ⟨h, p, hp, prime, eq⟩
    have hle : s*(k+1) ≤ s*p := by omega
    exact ⟨p, hp, prime, (Nat.le_of_mul_le_mul_left hle hs), by omega⟩
  · rintro ⟨p, hp, prime, hlt, rfl⟩
    have hle := Nat.mul_le_mul_left s (show k+1 ≤ p from hlt)
    exact ⟨by omega, p, hp, prime, by omega⟩

def Has (A K m : ℕ) : Prop :=
  ∃ a k p : ℕ, 1 < a ∧ a ≤ A ∧ a ∣ k ∧ a < k ∧ k ≤ K ∧
    p.Prime ∧ k < p ∧ m = sigma 1 a * p + sigma 1 k

theorem prime_bound {m a k p : ℕ} (ha : 1 < a)
    (h : m = sigma 1 a * p + sigma 1 k) (hi : m ≤ 20984) : p ≤ 6994 := by
  have := Nat.mul_le_mul_right p (sigma_lower ha)
  omega

theorem cover_iff {m A K : ℕ} (hi : m ≤ 20984) :
    (cover A K).testBit m = true ↔ Has A K m := by
  rw [cover, bit_union]
  constructor
  · rintro ⟨i, hi', h⟩
    rw [List.mem_range] at hi'
    let a := i+2
    have ha : 1 < a := by unfold a; omega
    have hs : 0 < divSum a := by
      rw [divSum_eq (by omega : 0 < a)]
      exact lt_of_lt_of_le (by decide : 0 < 3) (sigma_lower ha)
    change (block K a).testBit m = true at h
    rw [block, bit_union] at h
    obtain ⟨j,hj,h⟩ := h
    rw [List.mem_range] at hj
    have hk : a < a*(j+2) := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < j+2 by omega) (show 0 < a by omega)
    have hK : a*(j+2) ≤ K := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le (by omega : 0 < a)]
      omega
    obtain ⟨p,_,hp,hlt,he⟩ := (line_iff hs).mp h
    rw [divSum_eq (by omega : 0 < a), divSum_eq (by omega : 0 < a*(j+2))] at he
    exact ⟨a, a*(j+2), p, ha, by unfold a; omega, dvd_mul_right _ _, hk, hK, hp, hlt, he⟩
  · rintro ⟨a,k,p,ha,hA,⟨c,rfl⟩,hk,hK,hp,hl,he⟩
    have ha' : 0 < a := by omega
    have hc : 1 < c := by
      apply (Nat.mul_lt_mul_left ha').mp
      simpa only [Nat.mul_one] using hk
    have hb : p < bound := by
      have := prime_bound ha he hi
      unfold bound
      omega
    refine ⟨a-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel (by omega : 2 ≤ a), block, bit_union]
    rw [mul_comm a c, ← Nat.le_div_iff_mul_le ha'] at hK
    refine ⟨c-2,List.mem_range.mpr (by omega),?_⟩
    have hs : 0 < divSum a := by
      rw [divSum_eq ha']
      exact lt_of_lt_of_le (by decide : 0 < 3) (sigma_lower ha)
    rw [Nat.sub_add_cancel hc, line_iff hs, divSum_eq ha', divSum_eq (by omega : 0 < a*c)]
    exact ⟨p,hb,hp,hl,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run : ((cover 9 909 >>> 10493) &&& (2^10492-1)) = (2^10492-1) ∧
    (cover 9 908).testBit 20018 = false ∧
    (cover 8 909).testBit 14725 = false := by
  decide +kernel

theorem product_eq {a k p : ℕ} (ha : 1 < a) (hdiv : a ∣ k) (hk : a < k)
    (hp : p.Prime) (hlt : k < p) :
    (a*p).gcd k = a ∧
      sigma 1 (a*p) + sigma 1 k = (sigma 1 a * p + sigma 1 k) + sigma 1 a := by
  have hpk : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le.mpr hlt) (Nat.le_of_dvd (by omega) hd)
  have hap : a.Coprime p := (hpk.of_dvd_right hdiv).symm
  constructor
  · rw [hpk.gcd_mul_right_cancel, Nat.gcd_eq_left hdiv]
  · have hs : sigma 1 p = 1 + p := by
      rw [sigma_one_apply, hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm),
        Finset.sum_singleton]
    rw [isMultiplicative_sigma.map_mul_of_coprime hap, hs]
    ring

theorem scale_eq {n k m d : ℕ}
    (h : sigma 1 n + sigma 1 k = m + sigma 1 (n.gcd k)) (hc : d.Coprime (n*k)) :
    sigma 1 (d*n) + sigma 1 (d*k) = sigma 1 d * m + sigma 1 ((d*n).gcd (d*k)) := by
  have hn : d.Coprime n := hc.of_dvd_right (Nat.dvd_mul_right n k)
  have hk : d.Coprime k := hc.of_dvd_right (Nat.dvd_mul_left k n)
  have hg : d.Coprime (n.gcd k) := hn.of_dvd_right (Nat.gcd_dvd_left n k)
  rw [Nat.gcd_mul_left, isMultiplicative_sigma.map_mul_of_coprime hn,
    isMultiplicative_sigma.map_mul_of_coprime hk,
    isMultiplicative_sigma.map_mul_of_coprime hg, ← mul_add, h, mul_add]

theorem sum_union {n k m : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : sigma 1 n + sigma 1 k = m + sigma 1 (n.gcd k)) :
    (∑ i ∈ n.divisors ∪ k.divisors, i) = m := by
  have hi : n.divisors ∩ k.divisors = (n.gcd k).divisors := by
    ext i
    simp [Nat.mem_divisors, hn.ne', hk.ne', (Nat.gcd_pos_of_pos_left k hn).ne',
      Nat.dvd_gcd_iff]
  apply Nat.add_right_cancel (m := ∑ i ∈ n.divisors ∩ k.divisors, i)
  rw [Finset.sum_union_inter, hi, ← sigma_one_apply, ← sigma_one_apply, ← sigma_one_apply]
  exact h

private theorem test_interval {x lo w m : ℕ}
    (h : ((x >>> lo) &&& (2^w - 1)) = 2^w - 1)
    (hlo : lo ≤ m) (hhi : m-lo < w) : x.testBit m = true := by
  have hh := congrArg (fun z : ℕ => z.testBit (m-lo)) h
  change ((x >>> lo) &&& (2^w-1)).testBit (m-lo) = (2^w-1).testBit (m-lo) at hh
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hhi,
    Bool.and_true, Nat.testBit_shiftRight, Nat.add_sub_of_le hlo] at hh
  exact hh

theorem uniform {m : ℕ} (lo : 10492 < m) (hi : m ≤ 20984) : Has 9 909 m := by
  apply (cover_iff hi).mp
  exact test_interval (lo := 10493) (w := 10492) run.1 (by omega) (by omega)

/-- Neither bound can be reduced with the other fixed. -/
theorem sharp : ¬ Has 9 908 20018 ∧ ¬ Has 8 909 14725 := by
  rw [← cover_iff (by decide : 20018 ≤ 20984), ← cover_iff (by decide : 14725 ≤ 20984),
    run.2.1, run.2.2]
  decide

/-- Both indices are composite, and their gcd is between two and nine. -/
theorem representation {m : ℕ} (lo : 10492 < m) (hi : m ≤ 20984) :
    ∃ n k : ℕ, 1 ≤ k ∧ k < n ∧ k ≤ 909 ∧
      1 < n.gcd k ∧ n.gcd k ≤ 9 ∧ n.gcd k < k ∧
      sigma 1 n + sigma 1 k = m + sigma 1 (n.gcd k) ∧
      ∀ d : ℕ, 0 < d → d.Coprime (Nat.factorial 6994) →
        (∑ i ∈ (d*n).divisors ∪ (d*k).divisors, i) = sigma 1 d * m := by
  obtain ⟨a,k,p,ha,hA,hd,hk,hK,hp,hl,he⟩ := uniform lo hi
  obtain ⟨hg,hs⟩ := product_eq ha hd hk hp hl
  have hkp : k < a*p := lt_of_lt_of_le hl (Nat.le_mul_of_pos_left p (by omega))
  have eq : sigma 1 (a*p) + sigma 1 k = m + sigma 1 ((a*p).gcd k) := by
    rw [hg,hs,he]
  refine ⟨a*p,k,by omega,hkp,hK,by omega,by omega,by omega,eq,?_⟩
  intro d hpos hc
  have of_small : ∀ z : ℕ, 0 < z → z ≤ 6994 → d.Coprime z :=
    fun _ hz hb => hc.of_dvd_right (Nat.dvd_factorial hz hb)
  have hprod : d.Coprime (a*p*k) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr
      ⟨of_small a (by omega) (by omega), of_small p hp.pos (prime_bound ha he hi)⟩,
      of_small k (by omega) (by omega)⟩
  exact sum_union (Nat.mul_pos hpos (by omega)) (Nat.mul_pos hpos (by omega))
    (scale_eq eq hprod)

/-- An arbitrarily large odd multiplier works simultaneously for the entire interval. -/
theorem odd_multipliers (t : ℕ) :
    ∃ u : ℕ, t < u ∧ Odd u ∧ ∀ m : ℕ, 10492 < m → m ≤ 20984 →
      ∃ n k : ℕ, 1 ≤ k ∧ k < n ∧ 1 < n.gcd k ∧
        (∑ i ∈ n.divisors ∪ k.divisors, i) = u*m := by
  have hp : Nat.Prime 8191 := by
    obtain ⟨p, _, pr, e⟩ := (primes_iff (s := 1) (b := 8191) (by decide)).mp (by decide +kernel)
    rw [one_mul] at e
    exact e.symm ▸ pr
  have cop : Nat.Coprime 8191 (Nat.factorial 6994) :=
    hp.coprime_iff_not_dvd.mpr fun h => (by decide : ¬ 8191 ≤ 6994) (hp.dvd_factorial.mp h)
  let d := 8191^(2*t)
  have dp : 0 < d := by unfold d; positivity
  have hsum : t < sigma 1 d ∧ Odd (sigma 1 d) := by
    clear dp
    unfold d
    clear d
    rw [sigma_one_apply_prime_pow hp, Nat.odd_iff]
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [show 2*(t+1)+1 = (2*t+1)+1+1 by omega, sum_range_succ, sum_range_succ]
      constructor
      · exact lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_lt_of_le ih.1 (Nat.le_add_right _ _)))
          (Nat.lt_add_of_pos_right (by positivity))
      · have hp2 (i : ℕ) : 8191^i % 2 = 1 := by
          rw [Nat.pow_mod]
          norm_num
        rw [Nat.add_mod, hp2, Nat.add_mod (∑ k ∈ range (2*t+1), 8191^k),
          hp2, ih.2]
  refine ⟨sigma 1 d, hsum.1, hsum.2, ?_⟩
  intro m lo hi
  obtain ⟨n,k,hk,hkn,_,hg,_,_,_,lift⟩ := representation lo hi
  refine ⟨d*n, d*k, Nat.mul_pos dp hk, Nat.mul_lt_mul_of_pos_left hkn dp, ?_, ?_⟩
  · rw [Nat.gcd_mul_left]
    exact hg.trans_le (Nat.le_mul_of_pos_left _ dp)
  · exact lift d dp (cop.pow_left _)

end UnionSums

theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ _ _
  obtain ⟨n,k,hk,hkn,_,hg,_,_,he,_⟩ := UnionSums.representation lo hi
  refine ⟨n,k,hk,hkn.le,hg,?_⟩
  simpa only [ArithmeticFunction.sigma_one_apply] using he
