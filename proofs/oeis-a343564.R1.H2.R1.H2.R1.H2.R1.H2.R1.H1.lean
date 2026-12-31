import OMAReductions.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Five disjoint families of prime pairs for A343564

On 18625 ≤ n < 262144 we prove 5*n + 10919 ≤ a(n) directly.
A centered pair n-d, n+d contributes exactly n+d provided 0 < 3d < n.
We find a pair in each of five disjoint intervals of offsets and prove
that each successive right endpoint is the least one that works uniformly.

The prime sieve marks every proper multiple 2d,3d,... by doubling
a mask of equally spaced bits. The mirrors below intersect the sieve
with shifts of itself. All finite checks use kernel reduction.
-/

namespace PrimeRun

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

def bound : ℕ := 270336

def strike (d : ℕ) := multiples d (19 - d.log2) <<< (2*d)

def union (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun i r => f i ||| r) 0

def bad := 3 ||| union (List.range 519) (fun i => strike (i+2))

def low := 2^bound-1
def P := low ^^^ (bad &&& low)

def mirror (d : ℕ) := (P <<< d) &&& (P >>> d)

def window (a b : ℕ) := union (List.range (b-a)) (fun i => mirror (a+1+i))

abbrev Covers (a b : ℕ) :=
  ((window a b ||| (2^18625-1)) % 2^262144 = 2^262144-1)

private theorem prime_of_avoids {n : ℕ} (lo : 2 ≤ n) (hi : n < bound)
    (h : ∀ d : ℕ, 2 ≤ d → d ≤ 520 → ¬ ∃ j : ℕ, n = 2*d+d*j) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro d hd hs hdvd
  have hn : n.sqrt < 520 := Nat.sqrt_lt.mpr (by unfold bound at hi; omega)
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

private theorem capacity (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 520) :
    bound ≤ d*2^(19-d.log2) := by
  have tab : ∀ i : Fin 519, bound ≤ (i.val+2)*2^(19-(i.val+2).log2) := by
    decide +kernel
  have h := tab ⟨d-2,by omega⟩
  change bound ≤ (d-2+2)*2^(19-(d-2+2).log2) at h
  rwa [Nat.sub_add_cancel hd] at h

theorem hit {d n : ℕ} (hd : 2 ≤ d) (hu : d ≤ 520) (hn : n < bound) :
    (strike d).testBit n = true ↔ ∃ j : ℕ, n = 2*d+d*j := by
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    stride_iff (by omega : 0 < d)]
  constructor
  · rintro ⟨_,j,_,h⟩
    exact ⟨j,by omega⟩
  · rintro ⟨j,h⟩
    have hl : d*j < d*2^(19-d.log2) := lt_of_lt_of_le (by omega) (capacity d hd hu)
    exact ⟨by omega,j,(Nat.mul_lt_mul_left (by omega : 0 < d)).mp hl,by omega⟩

theorem unmarked {n : ℕ} (h : n < bound) :
    bad.testBit n = false ↔
      2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d ≤ 520 → ¬ ∃ j : ℕ, n = 2*d+d*j := by
  have three : (3 : ℕ).testBit n = decide (n < 2) := Nat.testBit_two_pow_sub_one 2 n
  rw [bad,Nat.testBit_or,Bool.or_eq_false_iff,three,decide_eq_false_iff_not,not_lt]
  refine and_congr_right fun _ => ?_
  rw [← Bool.not_eq_true,bit_union]
  constructor
  · intro no d hd hu ex
    apply no
    refine ⟨d-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact (hit hd hu h).mpr ex
  · rintro no ⟨i,hi,t⟩
    have := List.mem_range.mp hi
    exact no (i+2) (by omega) (by omega) ((hit (by omega) (by omega) h).mp t)

theorem bit_P {n : ℕ} (hn : n < bound) :
    P.testBit n = true ↔ n.Prime := by
  have e : low.testBit n = true := by
    rw [low,Nat.testBit_two_pow_sub_one,decide_eq_true hn]
  rw [P,Nat.testBit_xor,Nat.testBit_and,e,Bool.and_true,Bool.true_xor,Bool.not_eq_true',
    unmarked hn]
  constructor
  · rintro ⟨h,hh⟩
    exact prime_of_avoids h hn hh
  · intro hp
    refine ⟨hp.two_le,?_⟩
    rintro d hd _ ⟨j,h⟩
    have hdv : d ∣ n := by
      rw [h]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
    rcases (Nat.dvd_prime hp).mp hdv with a|a <;> omega

/- Verify the whole interval and exhibit, for each successive window,
a center where deleting its right endpoint would lose coverage. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem sweep :
    Covers 0 1086 ∧
    Covers 1086 2112 ∧
    Covers 2112 3261 ∧
    Covers 3261 4455 ∧
    Covers 4455 5529 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem blockers :
    (window 0 1085).testBit 181267 = false ∧
    (window 1086 2111).testBit 213751 = false ∧
    (window 2112 3260).testBit 259282 = false ∧
    (window 3261 4454).testBit 220568 = false ∧
    (window 4455 5528).testBit 259262 = false := by
  decide +kernel

def PairAt (n d : ℕ) : Prop := (n-d).Prime ∧ (n+d).Prime

theorem mirror_iff {n d : ℕ} (lo : 18625 ≤ n) (hi : n < 262144) (hd : d ≤ 5529) :
    (mirror d).testBit n = true ↔ PairAt n d := by
  have h₁ : n-d < bound := by unfold bound; omega
  have h₂ : d+n < bound := by unfold bound; omega
  rw [mirror,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    decide_eq_true (by omega : n ≥ d),Bool.true_and,Bool.and_eq_true,
    bit_P h₁,bit_P h₂,add_comm d n]
  rfl

theorem window_iff {n a b : ℕ} (lo : 18625 ≤ n) (hi : n < 262144) (hb : b ≤ 5529) :
    (window a b).testBit n = true ↔ ∃ d, a < d ∧ d ≤ b ∧ PairAt n d := by
  rw [window,bit_union]
  constructor
  · rintro ⟨i,hi',h⟩
    have := List.mem_range.mp hi'
    exact ⟨a+1+i,by omega,by omega,(mirror_iff lo hi (by omega)).mp h⟩
  · rintro ⟨d,hd,hu,h⟩
    refine ⟨d-(a+1),List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le (by omega : a+1 ≤ d)]
    exact (mirror_iff lo hi (by omega)).mpr h

private theorem extract {x l r n : ℕ} (lo : l ≤ n) (hi : n < r)
    (h : (x ||| (2^l-1)) % 2^r = 2^r-1) : x.testBit n = true := by
  have f := congrArg (fun m : ℕ => m.testBit n) h
  change ((x ||| (2^l-1)) % 2^r).testBit n = (2^r-1).testBit n at f
  rwa [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,decide_eq_false (not_lt.mpr lo),
    Bool.true_and,Bool.or_false] at f

def Uniform (a b : ℕ) : Prop :=
  ∀ n, 18625 ≤ n → n < 262144 → ∃ d, a < d ∧ d ≤ b ∧ PairAt n d

private theorem covered {a b : ℕ} (hb : b ≤ 5529) (h : Covers a b) : Uniform a b := by
  intro n lo hi
  exact (window_iff lo hi hb).mp (extract lo hi h)

private theorem optimal {a b m : ℕ} (hb : b ≤ 5529) (h : Covers a b)
    (lo : 18625 ≤ m) (hi : m < 262144) (fail : (window a (b-1)).testBit m = false)
    (k : ℕ) : Uniform a k ↔ b ≤ k := by
  constructor
  · intro hk
    by_contra! hs
    obtain ⟨d,hd,hu,f⟩ := hk m lo hi
    have t := (window_iff (a := a) lo hi (by omega : b-1 ≤ 5529)).mpr ⟨d,hd,by omega,f⟩
    rw [fail] at t
    contradiction
  · intro hbk n hn hu
    obtain ⟨d,hd,ht,f⟩ := covered hb h n hn hu
    exact ⟨d,hd,by omega,f⟩

/-- The least successive endpoints of five disjoint windows, uniformly
over the entire range of centers. -/
theorem sharp (k : ℕ) :
    (Uniform 0 k ↔ 1086 ≤ k) ∧
    (Uniform 1086 k ↔ 2112 ≤ k) ∧
    (Uniform 2112 k ↔ 3261 ≤ k) ∧
    (Uniform 3261 k ↔ 4455 ≤ k) ∧
    (Uniform 4455 k ↔ 5529 ≤ k) :=
  ⟨optimal (m := 181267) (by decide) sweep.1 (by decide) (by decide) blockers.1 k,
   optimal (m := 213751) (by decide) sweep.2.1 (by decide) (by decide) blockers.2.1 k,
   optimal (m := 259282) (by decide) sweep.2.2.1 (by decide) (by decide) blockers.2.2.1 k,
   optimal (m := 220568) (by decide) sweep.2.2.2.1 (by decide) (by decide) blockers.2.2.2.1 k,
   optimal (m := 259262) (by decide) sweep.2.2.2.2 (by decide) (by decide) blockers.2.2.2.2 k⟩

theorem pairs_lower (n : ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ 3*d < n ∧ (n-d).Prime ∧ (n+d).Prime) :
    (∑ d ∈ s, (n+d)) ≤ ∑ p ∈ (Finset.range (2*n)).filter
      (fun p => p.Prime ∧ (2*n-p).Prime), 2*n % p := by
  have hlow : Set.InjOn (fun d => n-d) (↑s : Set ℕ) := by
    intro a ha b hb he
    have := (hs a ha).2.1
    have := (hs b hb).2.1
    change n-a = n-b at he
    omega
  have hhigh : Set.InjOn (fun d => n+d) (↑s : Set ℕ) := by
    intro a _ b _ he
    exact Nat.add_left_cancel he
  have hsep : Disjoint (s.image fun d => n-d) (s.image fun d => n+d) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hl hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp hu
    have := (hs e he).1
    change n+e = n-d at eq
    omega
  calc
    _ = ∑ p ∈ (s.image fun d => n-d) ∪ (s.image fun d => n+d), 2*n % p := by
      rw [Finset.sum_union hsep, Finset.sum_image hlow, Finset.sum_image hhigh,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro d hd
      obtain ⟨hpos, hbound, _, _⟩ := hs d hd
      rw [Nat.mod_eq_sub_mod (by omega : 2*n ≥ n-d),
        Nat.mod_eq_sub_mod (by omega : 2*n-(n-d) ≥ n-d),
        Nat.mod_eq_of_lt (by omega : 2*n-(n-d)-(n-d) < n-d),
        Nat.mod_eq_sub_mod (by omega : 2*n ≥ n+d),
        Nat.mod_eq_of_lt (by omega : 2*n-(n+d) < n+d)]
      omega
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
      intro p hp
      rcases Finset.mem_union.mp hp with hl | hu
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨_, hb, hlp, hup⟩ := hs d hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlp, ?_⟩
        rwa [show 2*n-(n-d) = n+d by omega]
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨_, hb, hlp, hup⟩ := hs d hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hup, ?_⟩
        rwa [show 2*n-(n+d) = n-d by omega]

/- Each of five pairs contributes n+d to the actual remainder sum. -/
set_option maxHeartbeats 1200000 in
theorem lower (n : ℕ) (lo : 18625 ≤ n) (hi : n < 262144) :
    5*n + 10919 ≤ ∑ p ∈ (Finset.range (2*n)).filter
      (fun p => p.Prime ∧ (2*n-p).Prime), 2*n % p := by
  obtain ⟨a,ha,ha',pa⟩ := covered (by decide) sweep.1 n lo hi
  obtain ⟨b,hb,hb',pb⟩ := covered (by decide) sweep.2.1 n lo hi
  obtain ⟨c,hc,hc',pc⟩ := covered (by decide) sweep.2.2.1 n lo hi
  obtain ⟨d,hd,hd',pd⟩ := covered (by decide) sweep.2.2.2.1 n lo hi
  obtain ⟨e,he,he',pe⟩ := covered (by decide) sweep.2.2.2.2 n lo hi
  have valid : ∀ t ∈ ({a,b,c,d,e} : Finset ℕ),
      0 < t ∧ 3*t < n ∧ (n-t).Prime ∧ (n+t).Prime := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by omega,by omega,pa⟩
    · exact ⟨by omega,by omega,pb⟩
    · exact ⟨by omega,by omega,pc⟩
    · exact ⟨by omega,by omega,pd⟩
    · exact ⟨by omega,by omega,pe⟩
  refine le_trans ?_ (pairs_lower n {a,b,c,d,e} valid)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  omega

end PrimeRun

theorem OMA.solution : OMA.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  change n < ∑ p ∈ (Finset.range (2*n)).filter
    (fun p => p.Prime ∧ (2*n-p).Prime), 2*n % p
  exact lt_of_lt_of_le (by omega : n < 5*n + 10919) (PrimeRun.lower n lo (by omega))
