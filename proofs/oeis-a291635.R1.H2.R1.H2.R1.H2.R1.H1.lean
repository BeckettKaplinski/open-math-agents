import OMAReductions.R_oeis_a291635_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a291635.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: Zhi-Wei Sun for A291635 and the reported numerical verification below 10^7.
-- Source: https://oeis.org/A291635
-- Credit: @gblacher2 for the seven prime patterns in the first reduction.

/-!
For each admissible p enumerate z and y. This fixes x, so the set of
three-square sums is a bit mask. Shifting it by w² gives the four-square
sums. Both directions matter: the absence of a bit rules out every witness
for those p. The computations below are evaluated in the kernel.

We determine the first failures for all bounds below 643, and find exactly
three exceptions to the initial seven seeds among the eligible n < 2^18.
Prime 643 handles all three. The same three-square mask gives an infinite
family in the remaining tail where 643 is the least possible prime.
-/

namespace FourSquares291635

def Pattern (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p-2) ∧ Nat.Prime (p+4) ∧ Nat.Prime (p+10)

def Rep (n p : ℕ) : Prop :=
  ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ x + 2*y + 5*z = p

def seeds : List ℕ := [7,13,19,43,103,229,349]

def translate (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => translate s k ||| (s <<< (k*k))

def row (p z : ℕ) : ℕ → ℕ
  | 0 => 0
  | y+1 =>
    let x := p - (2*y + 5*z)
    row p z y ||| (1 <<< (x*x + y*y + z*z))

def block (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | z+1 => block p z ||| row p z ((p - 5*z)/2 + 1)

def mask : List ℕ → ℕ
  | [] => 0
  | p :: ps => block p (p/5 + 1) ||| mask ps

def fours : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := fours k; m ||| (m <<< (4*2^k))

def full (b : ℕ) := (1 <<< b) - 1

def holes := (1 <<< 208993) ||| (1 <<< 253693) ||| (1 <<< 259571)

def union (ps : List ℕ) := translate (mask ps) 512 ||| fours 16 ||| (1 <<< 1)

lemma row_iff (p z y n : ℕ) :
    (row p z y).testBit n = true ↔
      ∃ j < y, (p - (2*j + 5*z))^2 + j^2 + z^2 = n := by
  induction y with
  | zero => simp [row]
  | succ y ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [sq]
    constructor
    · rintro (⟨j,hj,e⟩ | e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨y,by omega,e⟩
    · rintro ⟨j,hj,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact .inl ⟨j,h,e⟩
      · exact .inr e

def Base (n p : ℕ) : Prop :=
  ∃ x y z : ℕ, x^2 + y^2 + z^2 = n ∧ x + 2*y + 5*z = p

lemma block_iff (p k n : ℕ) (hk : k ≤ p/5 + 1) :
    (block p k).testBit n = true ↔
      ∃ x y z : ℕ, z < k ∧ x^2 + y^2 + z^2 = n ∧ x + 2*y + 5*z = p := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Nat.testBit_or, Bool.or_eq_true, ih (by omega), row_iff]
    constructor
    · rintro (⟨x,y,z,hz,e,r⟩ | ⟨y,hy,e⟩)
      · exact ⟨x,y,z,by omega,e,r⟩
      · exact ⟨p-(2*y+5*k),y,k,by omega,e,by omega⟩
    · rintro ⟨x,y,z,hz,e,r⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with h | rfl
      · exact .inl ⟨x,y,z,h,e,r⟩
      · exact .inr ⟨y,by omega,by rwa [show p - (2*y + 5*z) = x by omega]⟩

lemma mask_iff (ps : List ℕ) (n : ℕ) :
    (mask ps).testBit n = true ↔ ∃ p ∈ ps, Base n p := by
  induction ps with
  | nil => simp [mask]
  | cons p ps ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, block_iff _ _ _ le_rfl, ih]
    constructor
    · rintro (⟨x,y,z,_,e,r⟩ | ⟨q,hq,h⟩)
      · exact ⟨p,by simp,x,y,z,e,r⟩
      · exact ⟨q,List.mem_cons_of_mem _ hq,h⟩
    · rintro ⟨q,hq,x,y,z,e,r⟩
      rcases List.mem_cons.mp hq with rfl | h
      · exact .inl ⟨x,y,z,by omega,e,r⟩
      · exact .inr ⟨q,h,x,y,z,e,r⟩

lemma translate_iff (s k n : ℕ) :
    (translate s k).testBit n = true ↔
      ∃ w < k, w^2 ≤ n ∧ s.testBit (n-w^2) = true := by
  induction k with
  | zero => simp [translate]
  | succ k ih =>
    rw [translate, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ← sq]
    constructor
    · rintro (⟨w,hw,h⟩ | h)
      · exact ⟨w,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨w,hw,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with h' | rfl
      · exact .inl ⟨w,h',h⟩
      · exact .inr h

lemma fours_dvd (k n : ℕ) (h : (fours k).testBit n = true) : 4 ∣ n := by
  induction k generalizing n with
  | zero =>
    rw [fours, ← pow_zero (2 : ℕ), Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [fours, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨le,h⟩
    · exact ih _ h
    have := ih _ h
    omega

lemma union_iff (ps : List ℕ) (n : ℕ) (hn : 1 < n) (h4 : ¬4 ∣ n) (hi : n < 262144) :
    (union ps).testBit n = true ↔ ∃ p ∈ ps, Rep n p := by
  have hf : (fours 16).testBit n ≠ true := fun h => h4 (fours_dvd _ _ h)
  rw [union, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
    decide_eq_true_eq, or_iff_left (by omega), Nat.testBit_or, Bool.or_eq_true,
    or_iff_left hf, translate_iff]
  constructor
  · rintro ⟨w,_,hw,h⟩
    obtain ⟨p, hp, x, y, z, e, r⟩ := (mask_iff _ _).mp h
    exact ⟨p,hp,x,y,z,w,by omega,r⟩
  · rintro ⟨p,hp,x,y,z,w,e,r⟩
    have hw : w < 512 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    exact ⟨w,hw,by omega,(mask_iff _ _).mpr ⟨p,hp,x,y,z,by omega,r⟩⟩

def sieve (p : ℕ) : Bool :=
  Nat.ble 2 p && (List.range 24).all fun i =>
    Nat.ble p (i+2) || !(Nat.beq (p%(i+2)) 0)

lemma sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  simp only [sieve, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le,List.all_eq_true.mpr ?_⟩
  intro i _
  simp only [Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
  by_cases h : i+2 ∣ p
  · have := (Nat.dvd_prime hp).mp h
    exact Or.inl (by omega)
  exact Or.inr h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem screen :
    (List.range 643).all (fun p =>
      !(sieve p && sieve (p-2) && sieve (p+4) && sieve (p+10)) ||
        seeds.contains p) = true := by
  decide +kernel

lemma small {p : ℕ} (hp : Pattern p) (hl : p < 643) : p ∈ seeds := by
  obtain ⟨a,b,c,d⟩ := hp
  have e := List.all_eq_true.mp screen p (List.mem_range.mpr hl)
  simpa only [sieve_prime a,sieve_prime b,sieve_prime c,sieve_prime d,
    Bool.and_self,Bool.not_true,Bool.false_or,List.contains_iff_mem] using e

lemma prime_of_seed {p : ℕ} (hp : p ∈ seeds) : Pattern p :=
  OMA.R_oeis_a291635_R1.primes_of_mem _ hp

def Has (B n : ℕ) : Prop := ∃ p ≤ B, Pattern p ∧ Rep n p

/-- Below 643, filtering the seven seeds is exact, in both directions. -/
lemma filtered (B n : ℕ) (hb : B < 643) (hn : 1 < n) (h4 : ¬4 ∣ n)
    (hi : n < 262144) :
    (union (seeds.filter (fun p => Nat.ble p B))).testBit n = true ↔ Has B n := by
  rw [union_iff _ _ hn h4 hi]
  simp only [List.mem_filter,Nat.ble_eq]
  constructor
  · rintro ⟨p,⟨hp,hle⟩,r⟩
    exact ⟨p,hle,prime_of_seed hp,r⟩
  · rintro ⟨p,hle,hp,r⟩
    exact ⟨p,⟨small hp (by omega),hle⟩,r⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem coverage :
    union seeds &&& full 262144 = full 262144 ^^^ holes := by
  decide +kernel

def Exception (n : ℕ) := n = 208993 ∨ n = 253693 ∨ n = 259571

theorem seven (n : ℕ) (hn : 1 < n) (h4 : ¬4 ∣ n) (hi : n < 262144) :
    (∃ p ∈ seeds, Rep n p) ↔ ¬ Exception n := by
  rw [← union_iff seeds n hn h4 hi]
  have h := congrArg (fun s : ℕ => s.testBit n) coverage
  simp only [Nat.testBit_and,full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi,
    decide_true,Bool.and_true,Nat.testBit_xor,holes,Nat.testBit_or,
    Nat.testBit_two_pow] at h
  rw [h]
  simp [Exception]
  omega

lemma pattern643 : Pattern 643 := by
  unfold Pattern
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num

theorem least_large (n : ℕ) (he : Exception n) :
    IsLeast {p | Pattern p ∧ Rep n p} 643 := by
  constructor
  · refine ⟨pattern643,?_⟩
    rcases he with rfl | rfl | rfl
    · exact ⟨346,136,5,266,by decide⟩
    · exact ⟨424,102,3,252,by decide⟩
    · exact ⟨469,87,0,179,by decide⟩
  · rintro p ⟨h,r⟩
    by_contra! lt
    have hn : 1 < n ∧ ¬4 ∣ n ∧ n < 262144 := by unfold Exception at he; omega
    exact (seven _ hn.1 hn.2.1 hn.2.2).mp ⟨p,small h lt,r⟩ he

theorem extended (n : ℕ) (hn : 1 < n) (h4 : ¬4 ∣ n) (hi : n < 262144) :
    Has 643 n := by
  by_cases e : Exception n
  · exact ⟨643,le_rfl,(least_large n e).1⟩
  obtain ⟨p,hp,r⟩ := (seven n hn h4 hi).mpr e
  refine ⟨p,?_,prime_of_seed hp,r⟩
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- In each triple (L,U,t), t is the first failure for every L ≤ B < U. -/
def edges : List (ℕ × ℕ × ℕ) :=
  [(0,7,2), (7,13,7), (13,19,61), (19,43,93), (43,103,487),
   (103,229,4413), (229,349,41935), (349,643,208993)]

def checkEdge (e : ℕ × ℕ × ℕ) : Bool :=
  let (l,u,t) := e
  Nat.ble 2 t && !(Nat.beq (t%4) 0) && Nat.ble t 262143 && Nat.ble u 643 &&
    (seeds.all fun p => Nat.ble u p || Nat.ble p l) &&
    Nat.beq (union (seeds.filter (fun p => Nat.ble p l)) &&& full (t+1)) (full t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked : edges.all checkEdge = true := by decide +kernel

theorem first_failure {l u t B : ℕ} (h : (l,u,t) ∈ edges) (lo : l ≤ B) (hi : B < u) :
    IsLeast {n | 1 < n ∧ ¬4 ∣ n ∧ ¬Has B n} t := by
  have e := List.all_eq_true.mp checked _ h
  simp only [checkEdge,Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true',
    ← Bool.not_eq_true,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero] at e
  obtain ⟨⟨⟨⟨⟨ht,h4⟩,ht'⟩,hu⟩,gap⟩,bits⟩ := e
  have main (n : ℕ) (hn : 1 < n) (h4' : ¬4 ∣ n) (hn' : n ≤ t) :
      Has l n ↔ n < t := by
    rw [← filtered l n (by omega) hn h4' (by omega)]
    have r := congrArg (fun s : ℕ => s.testBit n) bits
    have hlt : n < t+1 := by omega
    simp only [Nat.testBit_and,full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      hlt,decide_true,Bool.and_true] at r
    rw [r,decide_eq_true_eq]
  constructor
  · refine ⟨ht,h4,?_⟩
    rintro ⟨p,hp,hq,r⟩
    have hgap := List.all_eq_true.mp gap p (small hq (by omega))
    rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at hgap
    exact lt_irrefl t ((main t ht h4 le_rfl).mp ⟨p,by omega,hq,r⟩)
  · rintro n ⟨hn,h4',no⟩
    by_contra! hlt
    obtain ⟨p,hp,hq,r⟩ := (main n hn h4' hlt.le).mpr hlt
    exact no ⟨p,hp.trans lo,hq,r⟩

lemma bounds {k p : ℕ} (h : Base k p) : k ≤ p^2 ∧ p^2 ≤ 30*k := by
  obtain ⟨x,y,z,rfl,rfl⟩ := h
  constructor
  · nlinarith [Nat.zero_le (x*y),Nat.zero_le (x*z),Nat.zero_le (y*z),
      Nat.zero_le (y^2),Nat.zero_le (z^2)]
  · zify
    nlinarith [sq_nonneg (2*(x:ℤ)-y), sq_nonneg (5*(x:ℤ)-z),
      sq_nonneg (5*(y:ℤ)-2*z)]

/-- Once the gaps between consecutive squares exceed p², the last square
is forced. Thus the same finite mask also describes infinite families. -/
lemma isolate {t k p : ℕ} (gap : p^2 + 1 < 2*t) (hk : k ≤ 2*t) :
    Rep (t^2 + k) p ↔ Base k p := by
  constructor
  · rintro ⟨x,y,z,w,e,r⟩
    have b := (bounds (k := x^2+y^2+z^2) (p := p) ⟨x,y,z,rfl,r⟩).1
    have hw : w = t := by
      rcases lt_trichotomy w t with h|h|h
      · have hsq := Nat.pow_le_pow_left (show w ≤ t-1 by omega) 2
        have hc : w^2 + 2*t ≤ t^2 + 1 := by
          have ha : t^2+1 = (t-1)^2 + 2*t := by
            calc
              _ = ((t-1)+1)^2 + 1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
              _ = _ := by nlinarith [show t-1+1=t by omega]
          omega
        omega
      · exact h
      · have := Nat.pow_le_pow_left (show t+1 ≤ w from h) 2
        nlinarith
    subst w
    exact ⟨x,y,z,by omega,r⟩
  · rintro ⟨x,y,z,rfl,r⟩
    exact ⟨x,y,z,t,add_comm _ _,r⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem missing : (mask seeds).testBit 13782 = false := by
  decide +kernel

lemma seed_bound {p : ℕ} (hp : p ∈ seeds) : p ≤ 349 := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The eighth admissible prime is genuinely needed infinitely often.
Both parities of t give inputs in the domain of the conjecture. -/
theorem infinite_family (t : ℕ) (ht : 60902 ≤ t) :
    ¬4 ∣ t^2 + 13782 ∧ IsLeast {p | Pattern p ∧ Rep (t^2 + 13782) p} 643 := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    have h : t%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases t%4 <;> decide
  constructor
  · exact ⟨pattern643,22,43,107,t,by rw [add_comm (t^2)]; rfl,by decide⟩
  · rintro p ⟨hp,r⟩
    by_contra! h
    have m := small hp h
    have := Nat.pow_le_pow_left (seed_bound m) 2
    have b := (isolate (p := p) (k := 13782) (t := t) (by omega) (by omega)).mp r
    have bit := (mask_iff seeds _).mpr ⟨p,m,b⟩
    rw [missing] at bit
    contradiction

/-- For all sufficiently large square intervals this is the *first*
offset even representable with p = 643. -/
theorem first_offset (t : ℕ) (ht : 206726 ≤ t) :
    IsLeast {k | Rep (t^2 + k) 643} 13782 := by
  refine ⟨(infinite_family t (by omega)).2.1.2,?_⟩
  intro k h
  by_contra! lt
  have := (bounds ((isolate (t := t) (k := k) (p := 643) (by omega) (by omega)).mp h)).2
  omega

/-- A uniform version with no hypothesis excluding the original seven seeds. -/
theorem uniform (n : ℕ) (hn : 1 < n) (h4 : ¬4 ∣ n)
    (hi : n < 262144 ∨ ∃ t ≥ 60902, n = t^2 + 13782) :
    Has (if n < 41935 then 229 else 643) n := by
  split
  · rename_i lt
    have hf := first_failure (l := 229) (u := 349) (t := 41935) (B := 229)
      (by decide) le_rfl (by decide)
    by_contra no
    exact (not_le_of_gt lt) (hf.2 ⟨hn,h4,no⟩)
  · rcases hi with hi | ⟨t,ht,rfl⟩
    · exact extended _ hn h4 hi
    · exact ⟨643,le_rfl,(infinite_family t ht).2.1⟩

end FourSquares291635

open FourSquares291635

theorem OMA.solution : OMA.R_oeis_a291635_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hi h4 _
  obtain ⟨p,_,hp,x,y,z,w,e,rfl⟩ := uniform n (by omega) h4 (.inl (by omega))
  exact ⟨x,y,z,w,e,hp⟩
