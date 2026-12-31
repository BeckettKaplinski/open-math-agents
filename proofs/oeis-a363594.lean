import OMAStatements.S_oeis_a363594

/-!
# Primes, doubled primes and powers of two all occur in A363594

Credit: @ksepehr with Codex
Source: https://oeis.org/A363594
This file adapts our finite proof of the two A363593 conjectures, including
the signed graph inequalities and the residue calculations, to the prefix
and sequence definitions of A363594.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290022
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/289657

We prove more than the subset assertion. If q is any prime greater than
11 then both q and 2q occur. In particular there are infinitely many terms
outside the proposed union of powers of two and primes. The theorem
rough_values gives a whole class of other guaranteed terms.

A term v is supplied when the selector is 2 and its output is 2v.
This is equivalent to the two preceding terms being odd. The selectors
through time n cover the used integers by their initial segments of
multiples plus the seed 1. Thus it suffices to drive the cutoff for 2 to
2v while all odd prime divisors of v still have smaller cutoffs.

For small primes Replay.small checks four snapshots during 82000 updates.
For q at least 15000, let A = 2 to the number of primes below q. A
primorial bound prevents any selector at least q in the first 2^1655 A^4
updates. If 2 is selected at most 3A times, there is a long alternating
interval with controlled growth and rank comparisons. Signed inequalities
on a graph of divisibility patterns leave four possible configurations near
a multiple of the primes up to 130. All fail exhaustive residue checks.
Every calculation used here is verified by the Lean kernel.
-/

namespace PrimeTrack
open OMA.S_oeis_a363594

noncomputable def leastPrimeNotDvd (x : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x}
noncomputable abbrev a := OMA.S_oeis_a363594.b
noncomputable def back (n : ℕ) := (st n).dropLast.getLastD 0
noncomputable def last (n : ℕ) := (st n).getLastD 0
noncomputable def pick (n : ℕ) := leastPrimeNotDvd (back n * last n)
noncomputable def nextVal (n : ℕ) :=
  sInf {m : ℕ | 0 < m ∧ pick n ∣ m ∧ m ∉ st n}

theorem step (n : ℕ) : st (n+1) = st n ++ [nextVal n] := by
  have prev (l : List ℕ) (h : 2 ≤ l.length) :
      l.getD (l.length-2) 0 = l.dropLast.getLastD 0 := by
    induction l with
    | nil => simp at h
    | cons x t ih =>
      match t with
      | [] => simp at h
      | [y] => rfl
      | y::z::zs =>
        rw [List.length_cons, show (y::z::zs).length+1-2 = (y::z::zs).length-2+1 by
          simp, List.getD_cons_succ]
        rw [ih (by simp)]
        cases zs <;> simp [List.getLastD, List.dropLast]
  have hs : (st n).length = n+2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st, List.length_append, ih]; rfl
  rw [st, OMA.S_oeis_a363594.next, prev _ (by omega)]
  rfl

theorem last_step (n : ℕ) : last (n+1) = nextVal n := by
  unfold last
  rw [step]
  cases st n <;> simp [List.getLastD]

theorem back_step (n : ℕ) : back (n+1) = last n := by
  unfold back last
  rw [step,List.dropLast_concat]

theorem size (n : ℕ) : (st n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,List.length_append,ih]; rfl

-- The nonemptiness argument for the prime is also used in A351495 by @npnelson.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a351495.lean
theorem prime_choice {x : ℕ} (hx : 0 < x) :
    (leastPrimeNotDvd x).Prime ∧ ¬ leastPrimeNotDvd x ∣ x := by
  apply Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ x})
  obtain ⟨q,hq,h⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨q,h,Nat.not_dvd_of_pos_of_lt hx hq⟩

theorem val_choice {n : ℕ} (hp : 0 < pick n) :
    0 < nextVal n ∧ pick n ∣ nextVal n ∧ nextVal n ∉ st n := by
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ pick n ∣ m ∧ m ∉ st n}) ?_
  have bound (l : List ℕ) : ∃ b, ∀ x ∈ l, x < b := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨a+b+1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · omega
      have := hb x hx
      omega
  obtain ⟨b,h⟩ := bound (st n)
  have hl := Nat.le_mul_of_pos_left (b+1) hp
  refine ⟨pick n*(b+1),by omega,Nat.dvd_mul_right _ _,?_⟩
  intro hmem
  have := h _ hmem
  omega

theorem pair_pos (n : ℕ) : 0 < back n ∧ 0 < last n := by
  induction n with
  | zero => exact ⟨by decide,by decide⟩
  | succ n ih =>
    have h := prime_choice (Nat.mul_pos ih.1 ih.2)
    rw [back_step,last_step]
    exact ⟨ih.2,(val_choice (n := n) h.1.pos).1⟩

theorem pick_spec (n : ℕ) : (pick n).Prime ∧ ¬ pick n ∣ back n * last n :=
  prime_choice (Nat.mul_pos (pair_pos n).1 (pair_pos n).2)

theorem covered (n p : ℕ) (hp : p.Prime) (hlt : p < pick n) : p ∣ back n * last n := by
  by_contra h
  exact Nat.not_le_of_lt hlt
    (Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬ q ∣ back n * last n}) ⟨hp,h⟩)

theorem spec (n : ℕ) :
    0 < nextVal n ∧ pick n ∣ nextVal n ∧ nextVal n ∉ st n :=
  val_choice (pick_spec n).1.pos

theorem pref (n m : ℕ) (hm : 0 < m) (hd : pick n ∣ m) (hl : m < nextVal n) :
    m ∈ st n := by
  by_contra h
  exact Nat.not_le_of_lt hl
    (Nat.sInf_le (s := {x : ℕ | 0 < x ∧ pick n ∣ x ∧ x ∉ st n}) ⟨hm,hd,h⟩)

theorem prime_value (n : ℕ) : (nextVal n).Prime ↔ pick n ∉ st n := by
  constructor
  · intro hp
    have h := (Nat.prime_dvd_prime_iff_eq (pick_spec n).1 hp).mp (spec n).2.1
    rw [h]
    exact (spec n).2.2
  intro h
  have hp := (pick_spec n).1
  have hi := Nat.le_of_dvd (spec n).1 (spec n).2.1
  have he : nextVal n = pick n := by
    by_contra he
    exact h (pref n (pick n) hp.pos dvd_rfl (by omega))
  rwa [he]

theorem mono {n m x : ℕ} (h : n ≤ m) (hx : x ∈ st n) : x ∈ st m := by
  induction m, h using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => rw [step]; exact List.mem_append_left _ ih

theorem val_eq (n : ℕ) : a (n+3) = nextVal n := by
  unfold a OMA.S_oeis_a363594.b
  rw [List.getD_eq_getElem?_getD,step (n+2),List.getElem?_append_left (by rw [size];omega),
    step (n+1),List.getElem?_append_left (by rw [size]; omega), step,
    List.getElem?_append_right (by rw [size]; omega),size]
  simp

theorem init₁ : a 1 = 1 := by
  unfold a OMA.S_oeis_a363594.b
  rw [step 0]
  rfl

theorem init₂ : a 2 = 2 := by
  unfold a OMA.S_oeis_a363594.b
  rw [step 1,step 0]
  rfl

theorem past {i n : ℕ} (hi : 1 ≤ i) (h : i ≤ n+2) : a i ∈ st n := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => rw [init₁]; exact mono (Nat.zero_le _) (by simp [st])
    | succ i =>
      cases i with
      | zero => rw [init₂]; exact mono (Nat.zero_le _) (by simp [st])
      | succ i =>
        rw [val_eq]
        apply mono (n := i+1) (by omega)
        rw [step]
        simp

theorem index_lt {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i ≤ j := by
  by_contra hu
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by
    by_cases he : i=2
    · have e : j=1 := by omega
      rw [he,e,init₁,init₂] at h
      omega
    omega⟩
  rw [val_eq] at h
  exact (spec n).2.2 (h.symm ▸ past hj (show j ≤ n+2 by omega))

theorem inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i=j :=
  Nat.le_antisymm (index_lt hi hj h) (index_lt hj hi h.symm)

end PrimeTrack

namespace PrimeTrack
open OMA.S_oeis_a363594

/-- For each prime, retain only the last value generated by that prime.
    The initial 2 is treated as generated by 2. -/
noncomputable def cap : ℕ → ℕ → ℕ
  | 0, p => if p=2 then 2 else 0
  | n+1,p => if p=pick n then nextVal n else cap n p

def Seen (c : ℕ → ℕ) (x : ℕ) : Prop :=
  x = 1 ∨ 0 < x ∧ ∃ p, Nat.Prime p ∧ p ∣ x ∧ x ≤ c p

theorem band (n p x : ℕ) (hp : p.Prime) (hx : 0 < x) (hd : p ∣ x)
    (hc : x ≤ cap n p) : x ∈ st n := by
  induction n with
  | zero =>
    rw [cap] at hc
    split at hc
    · subst p
      have h := Nat.le_of_dvd hx hd
      simp [st,show x=2 by omega]
    omega
  | succ n ih =>
    rw [step,List.mem_append,List.mem_singleton,or_comm]
    rw [cap] at hc
    split at hc
    · subst p
      rcases Nat.eq_or_lt_of_le hc with e|e
      · exact .inl e
      exact .inr (pref n x hx hd e)
    exact .inr (ih hc)

theorem advance (n : ℕ) : cap n (pick n) < nextVal n := by
  by_contra! h
  exact (spec n).2.2 (band n _ _ (pick_spec n).1 (spec n).1 (spec n).2.1 h)

theorem cap_step (n p : ℕ) : cap n p ≤ cap (n+1) p := by
  rw [cap]
  split
  · subst p; exact Nat.le_of_lt (advance _)
  exact le_rfl

theorem cap_mono {n m : ℕ} (h : n ≤ m) (p : ℕ) : cap n p ≤ cap m p := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (cap_step _ _)

theorem compressed (n x : ℕ) : x ∈ st n ↔ Seen (cap n) x := by
  constructor
  · induction n with
    | zero =>
      intro h
      simp [st] at h
      rcases h with rfl|rfl
      · exact .inl rfl
      exact .inr ⟨by decide,2,Nat.prime_two,dvd_rfl,by rw [cap]; simp⟩
    | succ n ih =>
      rw [step,List.mem_append,List.mem_singleton]
      rintro (h|rfl)
      · rcases ih h with h|⟨hx,p,hp,hd,hc⟩
        · exact .inl h
        exact .inr ⟨hx,p,hp,hd,le_trans hc (cap_step _ _)⟩
      exact .inr ⟨(spec n).1,pick n,(pick_spec n).1,(spec n).2.1,by rw [cap];simp⟩
  rintro (rfl|⟨hx,p,hp,hd,hc⟩)
  · exact mono (Nat.zero_le _) (by simp [st])
  exact band n p x hp hx hd hc

theorem selected (n p : ℕ) (hp : p.Prime) : p ∈ st n ↔ p ≤ cap n p := by
  constructor
  · intro h
    rcases (compressed n p).mp h with h|⟨_,q,hq,hd,hc⟩
    · exact (hp.ne_one h).elim
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd] at hc
  exact band n p p hp hp.pos dvd_rfl

/-- Every divisor obtained by retaining one selected prime is already used. -/
theorem prior_divisor (n x : ℕ) (h : x ∈ st n) (hx : x ≠ 1) :
    ∃ p, Nat.Prime p ∧ p ∣ x ∧ ∀ d, 0 < d → d ≤ x → p ∣ d → d ∈ st n := by
  obtain ⟨_,p,hp,hd,hc⟩ := ((compressed n x).mp h).resolve_left hx
  exact ⟨p,hp,hd,fun d hd he hq => band n p d hp hd hq (le_trans he hc)⟩

theorem strip_unseen {n x b : ℕ} (h : x*b ∈ st n) (hb : 1 < b)
    (hu : ∀ p, Nat.Prime p → p ∣ b → p ∉ st n) : x ∈ st n := by
  have hx : 0 < x := by
    by_contra! h0
    rw [show x=0 by omega,zero_mul,compressed] at h
    simp [Seen] at h
  have hm := Nat.le_mul_of_pos_left b hx
  obtain ⟨p,hp,hd,ha⟩ := prior_divisor n _ h (by omega)
  apply ha x hx (Nat.le_mul_of_pos_right x (by omega))
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact hd
  exact (hu p hp hd (ha p hp.pos (le_trans (Nat.le_of_dvd (by omega) hd) hm) dvd_rfl)).elim

/-- Each cap increase produces the corresponding prime as a term exactly once,
    at the first increase of that cap. -/
theorem first_hit (n : ℕ) : (nextVal n).Prime ↔ cap n (pick n) = 0 := by
  rw [prime_value]
  have h : ∀ m p, 0 < cap m p → p ≤ cap m p := by
    intro m
    induction m with
    | zero =>
      intro p
      rw [cap]
      split <;> omega
    | succ m ih =>
      intro p
      rw [cap]
      split
      · intro _
        subst p
        exact Nat.le_of_dvd (spec m).1 (spec m).2.1
      exact ih p
  rw [selected n _ (pick_spec n).1]
  have ha := (pick_spec n).1.pos
  specialize h n (pick n)
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

/-- Positive multiples of a up to and including b. -/
def slab (a b : ℕ) : Finset ℕ := (Ioc 0 b).filter (a ∣ ·)

theorem inSlab {a b x : ℕ} : x ∈ slab a b ↔ 0 < x ∧ x ≤ b ∧ a ∣ x := by
  rw [slab,mem_filter,mem_Ioc,and_assoc]

theorem sizeSlab (a b : ℕ) : (slab a b).card = b/a := Nat.Ioc_filter_dvd_card_eq_div _ _

theorem common (a b c d : ℕ) :
    slab a b ∩ slab c d = slab (a.lcm c) (min b d) := by
  ext x
  simp only [mem_inter,inSlab,Nat.lcm_dvd_iff,le_min_iff]
  exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.2.2.1⟩,h.1.2.2,h.2.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.1,h.2.1.2,h.2.2.2⟩⟩

def marked (p : ℕ) (s : Finset ℕ) := s.filter (p ∣ ·)

theorem markSlab (p a b : ℕ) : marked p (slab a b) = slab (a.lcm p) b := by
  ext x
  simp only [marked,mem_filter,inSlab,Nat.lcm_dvd_iff,and_assoc]

theorem mark_cap (s : Finset ℕ) (p : ℕ) : (marked p s).card ≤ s.card :=
  card_le_card (filter_subset _ _)

theorem merge (p : ℕ) (s t : Finset ℕ) :
    (marked p (s ∪ t)).card + (marked p (s ∩ t)).card =
      (marked p s).card + (marked p t).card := by
  unfold marked
  rw [filter_union,filter_inter_distrib,card_union_add_card_inter]

theorem one_slab {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (b : ℕ) :
    (slab a b).card ≤ p * (marked p (slab a b)).card + p ∧
    p * (marked p (slab a b)).card ≤ (slab a b).card := by
  have hc := (hp.coprime_iff_not_dvd.mpr ha).symm
  rw [markSlab,hc.lcm_eq_mul,sizeSlab,sizeSlab,← Nat.div_div_eq_div_mul]
  have ht := Nat.div_add_mod (b/a) p
  have hu := Nat.mod_lt (b/a) hp.pos
  omega

theorem miss_lcm {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a.lcm b := by
  intro h
  have h1 := Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  exact (hp.dvd_mul.mp (dvd_trans h h1)).elim ha hb

def net (s : Finset ℕ) (u v : ℕ → ℕ) : Finset ℕ :=
  s.biUnion fun i => slab (u i) (v i)

/-- Inclusion-exclusion with explicit error. All endpoints may vary.
    Each intersection is again a truncated progression. -/
theorem uniform {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (u v : ℕ → ℕ)
    (hs : ∀ i ∈ s, ¬ p ∣ u i) :
    (net s u v).card + p ≤ p * (marked p (net s u v)).card + p * 2^s.card ∧
    p * (marked p (net s u v)).card + p ≤ (net s u v).card + p * 2^s.card := by
  induction s using Finset.induction_on generalizing u v with
  | empty => simp [net,marked]
  | @insert i s hi ih =>
    have hsub := fun j hj => hs j (mem_insert.mpr (.inr hj))
    have hn := hs i (mem_insert_self _ _)
    have h1 := one_slab hp hn (v i)
    have h2 := ih u v hsub
    have h3 := ih (fun j => (u i).lcm (u j)) (fun j => min (v i) (v j))
      (fun j hj => miss_lcm hp hn (hsub j hj))
    have he : slab (u i) (v i) ∩ net s u v =
        net s (fun j => (u i).lcm (u j)) (fun j => min (v i) (v j)) := by
      simp only [net,inter_biUnion,common]
    rw [←he] at h3
    have h4 := card_union_add_card_inter (slab (u i) (v i)) (net s u v)
    have h5 := congrArg (p * ·) (merge p (slab (u i) (v i)) (net s u v))
    simp only [Nat.mul_add] at h5
    have eq : net (insert i s) u v = slab (u i) (v i) ∪ net s u v :=
      Finset.biUnion_insert
    rw [eq,card_insert_of_notMem hi,Nat.pow_succ,←Nat.mul_assoc]
    omega

end PrimeTrack

namespace PrimeTrack
open OMA.S_oeis_a363594 Finset

noncomputable def hist (n : ℕ) := (st n).toFinset
noncomputable def active (n : ℕ) := insert 2 ((range n).image pick)
noncomputable def used (n p : ℕ) := (range n).filter fun i => pick i = p
noncomputable def err (n : ℕ) := 2^(active n).card
noncomputable def hits (n p : ℕ) := (marked p (hist n)).card

theorem hist_mem {n x : ℕ} : x ∈ hist n ↔ x ∈ st n := List.mem_toFinset

theorem hist_step (n : ℕ) : hist (n+1) = insert (nextVal n) (hist n) := by
  ext x
  rw [hist_mem,step,List.mem_append,List.mem_singleton,mem_insert,hist_mem,or_comm]

theorem hist_card (n : ℕ) : (hist n).card = n+2 := by
  induction n with
  | zero => change (List.toFinset [1,2]).card = 2; decide
  | succ n ih =>
    rw [hist_step,card_insert_of_notMem,ih]
    exact fun h => (spec n).2.2 (hist_mem.mp h)

theorem hist_form {n x : ℕ} : x ∈ hist n ↔ x=1 ∨ x=2 ∨ ∃ i < n, x=nextVal i := by
  induction n with
  | zero => simp [hist_mem,st]
  | succ n ih =>
    rw [hist_step,mem_insert,ih]
    constructor
    · rintro (e|e|e|⟨i,hi,h⟩)
      · exact .inr (.inr ⟨n,by omega,e⟩)
      · exact .inl e
      · exact .inr (.inl e)
      exact .inr (.inr ⟨i,by omega,h⟩)
    rintro (e|e|⟨i,hi,h⟩)
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    rcases (show i=n ∨ i < n by omega) with rfl|h'
    · exact .inl h
    exact .inr (.inr (.inr ⟨i,h',h⟩))

theorem active_mem {n p : ℕ} : p ∈ active n ↔ p=2 ∨ ∃ i < n, pick i=p := by
  simp [active]

theorem active_prime {n p : ℕ} (hp : p ∈ active n) : p.Prime := by
  rcases active_mem.mp hp with rfl|⟨i,_,rfl⟩
  · exact Nat.prime_two
  exact (pick_spec i).1

theorem cap_seen {i n : ℕ} (hi : i < n) : nextVal i ≤ cap n (pick i) := by
  apply le_trans _ (cap_mono (show i+1 ≤ n by omega) _)
  rw [cap]
  simp

theorem rank_bound (i : ℕ) : nextVal i / pick i ≤ i+3 := by
  have hu : slab (pick i) (nextVal i) ⊆ hist (i+1) := by
    intro x hx
    obtain ⟨hx,hc,hd⟩ := inSlab.mp hx
    exact hist_mem.mpr (band _ _ _ (pick_spec i).1 hx hd
      (le_trans hc (cap_seen (show i < i+1 by omega))))
  have ht := card_le_card hu
  rw [sizeSlab,hist_card] at ht
  exact ht

theorem pair_factor {n x : ℕ} (h : x ∈ hist n) :
    ∃ p k : ℕ, (p=1 ∨ p.Prime) ∧ 0 < k ∧ k ≤ n+2 ∧ x=p*k := by
  rcases hist_form.mp h with rfl|rfl|⟨i,hi,rfl⟩
  · exact ⟨1,1,.inl rfl,by omega,by omega,rfl⟩
  · exact ⟨2,1,.inr Nat.prime_two,by omega,by omega,rfl⟩
  have hl := rank_bound i
  have he := Nat.mul_div_cancel' (spec i).2.1
  have hpos := (spec i).1
  refine ⟨pick i,nextVal i/pick i,.inr (pick_spec i).1,?_,by omega,he.symm⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,mul_zero] at he
  omega

theorem pair_hist (n : ℕ) : back n ∈ hist n ∧ last n ∈ hist n := by
  rw [hist_mem,hist_mem]
  cases n with
  | zero => change 1 ∈ [1,2] ∧ 2 ∈ [1,2]; simp
  | succ n =>
    rw [back_step,last_step,step]
    refine ⟨List.mem_append_left _ ?_,by simp⟩
    cases n with
    | zero => change 2 ∈ [1,2];simp
    | succ n => rw [last_step,step];simp

end PrimeTrack



namespace PrimeTrack
open Finset OMA.S_oeis_a363594

/-- Prefix of the multiples of d covered by selectors other than p. -/
noncomputable def rest (n p d : ℕ) :=
  net ((active n).erase p) (Nat.lcm d) (cap n)

theorem rest_mk {n p d x q : ℕ} (hq : q ∈ active n) (h : q ≠ p)
    (hpos : 0 < x) (hd : d ∣ x) (hu : q ∣ x) (hl : x ≤ cap n q) :
    x ∈ rest n p d :=
  mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨h,hq⟩,inSlab.mpr ⟨hpos,hl,Nat.lcm_dvd hd hu⟩⟩

theorem rest_sub (n p d : ℕ) : rest n p d ⊆ marked d (hist n) := by
  intro x hx
  obtain ⟨q,hq,hm⟩ := mem_biUnion.mp hx
  have h := active_prime (mem_erase.mp hq).2
  obtain ⟨hp,ha,hb⟩ := inSlab.mp hm
  obtain ⟨hd,hq'⟩ := Nat.lcm_dvd_iff.mp hb
  exact mem_filter.mpr ⟨hist_mem.mpr (band _ _ _ h hp hq' ha),hd⟩

theorem removed {n p d x : ℕ} (h : x ∈ marked d (hist n) \ rest n p d) :
    x = 1 ∨ (p ∣ x ∧ (x = 2 ∨ x ∈ (used n p).image nextVal)) := by
  obtain ⟨hx,hno⟩ := mem_sdiff.mp h
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  rcases hist_form.mp hx with rfl|rfl|⟨i,hi,rfl⟩
  · exact .inl rfl
  · have he : 2=p := by
      by_contra hne
      have ht : 2 ≤ cap n 2 := by
        apply le_trans _ (cap_mono (Nat.zero_le _) _)
        simp [cap]
      exact hno (rest_mk (active_mem.mpr (.inl rfl)) hne (by decide) hd dvd_rfl ht)
    exact .inr ⟨he ▸ dvd_refl 2,.inl rfl⟩
  have he : pick i = p := by
    by_contra hne
    exact hno (rest_mk (active_mem.mpr (.inr ⟨i,hi,rfl⟩)) hne
      (spec i).1 hd (spec i).2.1 (cap_seen hi))
  subst p
  exact .inr ⟨(spec i).2.1,.inr (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩,rfl⟩)⟩

theorem removed_low (n p d : ℕ) :
    let s := marked d (hist n)
    let t := rest n p d
    (s \ t).card ≤ (marked p s \ marked p t).card + 1 := by
  intro s t
  apply le_trans _ (card_insert_le 1 _)
  apply card_le_card
  intro x hx
  rcases removed hx with h|⟨h,_⟩
  · exact mem_insert.mpr (.inl h)
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hx
  exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,h⟩,
    fun h' => ht (mem_filter.mp h').1⟩))

theorem removed_high {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    (marked p (marked d (hist n)) \ marked p (rest n p d)).card ≤
      (used n p).card+1 := by
  apply le_trans _ (Nat.succ_le_succ (card_image_le (f := nextVal)))
  apply le_trans _ (card_insert_le 2 _)
  apply card_le_card
  intro x hx
  obtain ⟨h,h'⟩ := mem_sdiff.mp hx
  obtain ⟨hs,hd⟩ := mem_filter.mp h
  have ht : x ∉ rest n p d := fun hh => h' (mem_filter.mpr ⟨hh,hd⟩)
  rcases removed (mem_sdiff.mpr ⟨hs,ht⟩) with rfl|⟨_,he⟩
  · exact (hp.not_dvd_one hd).elim
  exact mem_insert.mpr he

theorem marked_mul {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (s : Finset ℕ) :
    marked p (marked d s) = marked (p*d) s := by
  ext x
  simp only [marked,mem_filter,← (hp.coprime_iff_not_dvd.mpr hd).lcm_eq_mul,
    Nat.lcm_dvd_iff]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

/-- The extra weight placed on p-multiples is bounded by actual selections
    of p. In the other direction we get a uniform lower bound for free. -/
theorem bias {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (n : ℕ) :
    hits n d ≤ p * hits n (p*d) + p * err n + 1 ∧
    p * hits n (p*d) ≤ hits n d + p * (err n + (used n p).card + 1) := by
  let s := marked d (hist n)
  let t := rest n p d
  have hsub : t ⊆ s := rest_sub _ _ _
  have hs : marked p t ⊆ marked p s := filter_subset_filter _ hsub
  have he : t.card + p ≤ p * (marked p t).card + p * 2^((active n).erase p).card ∧
      p * (marked p t).card + p ≤ t.card + p * 2^((active n).erase p).card := by
    apply uniform hp
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    exact miss_lcm hp hd (fun hh =>
      hne ((Nat.prime_dvd_prime_iff_eq hp (active_prime hm)).mp hh).symm)
  have h1 := removed_low n p d
  change (s \ t).card ≤ (marked p s \ marked p t).card + 1 at h1
  have h2 := Nat.mul_le_mul_left p (removed_high hp n d)
  change p * (marked p s \ marked p t).card ≤ p * ((used n p).card+1) at h2
  have h3 := card_sdiff_add_card_eq_card hsub
  have h4 := congrArg (p * ·) (card_sdiff_add_card_eq_card hs)
  have h5 := Nat.mul_le_mul_left p (show 2^((active n).erase p).card ≤ err n from
    Nat.pow_le_pow_right (by decide) card_erase_le)
  have h6 := Nat.le_mul_of_pos_left (marked p s \ marked p t).card hp.pos
  have h7 := card_le_card hsub
  unfold hits
  rw [← marked_mul hp hd]
  change s.card ≤ p * (marked p s).card + p * err n + 1 ∧
    p * (marked p s).card ≤ s.card + p * (err n + (used n p).card + 1)
  simp only [Nat.mul_add,mul_one] at h2 h4 ⊢
  omega

theorem hits_one (n : ℕ) : hits n 1 = n+2 := by simp [hits,marked,hist_card]

theorem prime_bias {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n+2 ≤ p * hits n p + p * err n + 1 ∧
    p * hits n p ≤ n+2 + p * (err n + (used n p).card + 1) := by
  simpa only [hits_one,mul_one] using bias hp hp.not_dvd_one n

end PrimeTrack

namespace PrimeTrack
open Finset OMA.S_oeis_a363594

theorem err_pos (n : ℕ) : 0 < err n := Nat.two_pow_pos _

def below (t : ℕ) := (range (t+1)).filter Nat.Prime
def base (t : ℕ) := ∏ p ∈ below t, p

theorem below_prime {t p : ℕ} (h : p ∈ below t) : p.Prime := (mem_filter.mp h).2

theorem base_pos (t : ℕ) : 0 < base t := by
  have h : 1 ≤ base t := by
    unfold base
    rw [← one_pow (below t).card,←prod_const]
    exact prod_le_prod' (fun p hp => (below_prime hp).pos)
  exact h

theorem low_divides {q t : ℕ} (hp : q.Prime) (hl : q ≤ t) : q ∣ base t :=
  dvd_prod_of_mem (fun p => p) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)

theorem first_large {t n : ℕ} (hd : base t ∣ last n) : t < pick n := by
  by_contra! h
  have hu := dvd_trans (low_divides (pick_spec n).1 h) hd
  exact (pick_spec n).2 (dvd_mul_of_dvd_right hu _)

end PrimeTrack

namespace PrimeTrack
open OMA.S_oeis_a363594 Finset

theorem last_eq (n : ℕ) : last n = a (n+2) := by
  cases n with
  | zero => exact init₂.symm
  | succ n => rw [last_step];exact (val_eq n).symm

theorem back_eq (n : ℕ) : back n = a (n+1) := by
  cases n with
  | zero => exact init₁.symm
  | succ n => rw [back_step,last_eq]

noncomputable def atIndex (f : ℕ → ℕ) (n d : ℕ) := (range n).filter (fun i => d ∣ f i)

theorem index_upper (f : ℕ → ℕ) (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ hist i) (n d : ℕ) :
    (atIndex f n d).card ≤ hits n d := by
  apply card_le_card_of_injOn f _ hf.injOn
  intro i hi
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have hn := le_of_lt (mem_range.mp hi)
  exact mem_filter.mpr ⟨hist_mem.mpr (mono hn (hist_mem.mp (hm i))),hd⟩

theorem back_upper (n d : ℕ) : (atIndex back n d).card ≤ hits n d := by
  apply index_upper _ _ (fun i => (pair_hist i).1)
  intro i j h
  rw [back_eq,back_eq] at h
  have := inj (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) h
  omega

theorem last_upper (n d : ℕ) : (atIndex last n d).card ≤ hits n d := by
  apply index_upper _ _ (fun i => (pair_hist i).2)
  intro i j h
  rw [last_eq,last_eq] at h
  have := inj (by omega : 1 ≤ i+2) (by omega : 1 ≤ j+2) h
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

/-- Score contribution measuring excess divisibility by p amongst d-multiples. -/
def z (p d x : ℕ) : ℤ := if d ∣ x then (if p ∣ x then (p:ℤ) else 0) - 1 else 0

noncomputable def table (n : ℕ) (s : Finset ℕ) := net s id (cap n)
noncomputable def poolLess (n q : ℕ) := table n ((active n).erase q)

theorem table_aux (s : Finset ℕ) (n d : ℕ) :
    marked d (table n s) = net s (Nat.lcm d) (cap n) := by
  ext x
  simp only [marked,mem_filter,net,table,mem_biUnion,inSlab,id_eq,Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨⟨a,hm,hx,ha,hd⟩,ht⟩
    exact ⟨a,hm,hx,ha,ht,hd⟩
  rintro ⟨a,hm,hx,ha,ht,hd⟩
  exact ⟨⟨a,hm,hx,ha,hd⟩,ht⟩

theorem table_iff (n q : ℕ) : poolLess n q = rest n q 1 := by
  have h := table_aux ((active n).erase q) n 1
  rw [← show marked 1 (poolLess n q) = poolLess n q by simp [marked]]
  exact h

theorem zsum (s : Finset ℕ) (p d : ℕ) :
    (∑ x ∈ s, z p d x) = (p:ℤ)*(marked p (marked d s)).card - (marked d s).card := by
  unfold z marked
  rw [←sum_filter,sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_comm]

theorem z_unbiased {n p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) {s : Finset ℕ}
    (hs : s ⊆ active n) (ha : p ∉ s) :
    let b := ∑ x ∈ table n s, z p d x;
    -((p:ℤ)*err n) ≤ b ∧ b ≤ (p:ℤ)*err n := by
  intro b
  have h := uniform hp s (Nat.lcm d) (cap n) (by
    intro i hi
    apply miss_lcm hp hd
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq hp (active_prime (hs hi))).mp hh
    exact ha (he.symm ▸ hi))
  have hc := Nat.mul_le_mul_left p
    (show 2^s.card ≤ err n from Nat.pow_le_pow_right (by decide) (card_le_card hs))
  unfold b
  rw [zsum,table_aux,←Int.natCast_mul,←Int.natCast_mul]
  omega

theorem erase_table (s : Finset ℕ) (p n : ℕ) :
    table n (s.erase p) ⊆ table n s := by
  intro x hx
  obtain ⟨i,h,hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,(mem_erase.mp h).2,hi⟩

theorem erase_dvd {s : Finset ℕ} {p n x : ℕ}
    (h : x ∈ table n s \ table n (s.erase p)) : p ∣ x := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp h
  obtain ⟨i,h,hi⟩ := mem_biUnion.mp hx
  by_cases he : i=p
  · subst p;exact (inSlab.mp hi).2.2
  exact (hn (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨he,h⟩,hi⟩)).elim

theorem z_pos {p d x : ℕ} (hp : p.Prime) (hx : p ∣ x) : 0 ≤ z p d x := by
  have ht := hp.pos
  simp only [z,if_pos hx]
  split <;> omega

theorem z_lower (n q : ℕ) {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    -((p:ℤ)*err n) ≤ ∑ x ∈ poolLess n q, z p d x := by
  let s := (active n).erase q
  have hs : s.erase p ⊆ active n := (erase_subset p s).trans (erase_subset _ _)
  have ha := (z_unbiased hp hd hs (notMem_erase _ _)).1
  unfold poolLess
  rw [←sum_sdiff (erase_table s p n)]
  exact le_trans ha (le_add_of_nonneg_left (sum_nonneg (fun _ h => z_pos hp (erase_dvd h))))

theorem z_upper (n : ℕ) {q d : ℕ} (hp : q.Prime) (hd : ¬ q ∣ d) :
    (∑ x ∈ poolLess n q, z q d x) ≤ (q:ℤ)*err n :=
  (z_unbiased hp hd (erase_subset _ _) (notMem_erase _ _)).2

theorem z_diff (n q : ℕ) {p d e : ℕ} (hp : p.Prime) (hde : d ∣ e) (he : ¬ p ∣ e) :
    -(2*((p:ℤ)*err n)) ≤
      (∑ x ∈ poolLess n q, z p d x) - (∑ x ∈ poolLess n q, z p e x) := by
  let s := (active n).erase q
  have hs : s.erase p ⊆ active n := (erase_subset p s).trans (erase_subset _ _)
  have ha := (z_unbiased (d:=d) hp (fun h => he (dvd_trans h hde)) hs (notMem_erase _ _)).1
  have hb := (z_unbiased hp he hs (notMem_erase _ _)).2
  have hc : ∑ x ∈ table n s \ table n (s.erase p), z p e x ≤
      ∑ x ∈ table n s \ table n (s.erase p), z p d x := by
    apply sum_le_sum
    intro x hx
    by_cases h : e ∣ x
    · simp [z,h,dvd_trans hde h]
    simpa only [z,if_neg h] using (z_pos (d:=d) hp (erase_dvd hx))
  unfold poolLess
  rw [←sum_sdiff (f := z p d) (erase_table s p n),←sum_sdiff (f := z p e) (erase_table s p n)]
  omega

end PrimeTrack

namespace PrimeTrack
open Finset OMA.S_oeis_a363594

/-- Divisibility bits in ascending prime order, least significant first. -/
def bits : List ℕ → ℕ → ℕ
  | [],_ => 0
  | p::ps,x => (if p ∣ x then 1 else 0) + 2*bits ps x

theorem bits_bound (l : List ℕ) (x : ℕ) : bits l x < 2^l.length := by
  induction l with
  | nil => simp [bits]
  | cons p ps ih =>
    rw [bits,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem bits_rem (p x : ℕ) (ps : List ℕ) :
    bits (p::ps) x % 2 = if p ∣ x then 1 else 0 := by rw [bits]; split <;> omega

theorem bits_div (p x : ℕ) (ps : List ℕ) :
    bits (p::ps) x / 2 = bits ps x := by rw [bits]; split <;> omega

/-- The first missing bit is necessarily present in the new term.
    Return 2 if the triple is impossible, 1 if q was chosen, 0 otherwise. -/
def charge (q : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [],_,_,_ => 0
  | p::ps,a,b,c =>
    if a%2==1 || b%2==1 then charge q ps (a/2) (b/2) (c/2)
    else if c%2==1 then (if p==q then 1 else 0) else 2

theorem charge_real (q n : ℕ) (l : List ℕ)
    (ht : l.Pairwise (· < ·))
    (hp : ∀ p ∈ l, Nat.Prime p)
    (ha : ∀ p ∈ l, pick n < p → pick n ∈ l) :
    charge q l (bits l (back n)) (bits l (last n)) (bits l (nextVal n)) ≤
      if pick n=q then 1 else 0 := by
  induction l with
  | nil => simp [charge]
  | cons p ps ih =>
    obtain ⟨hl,ht'⟩ := List.pairwise_cons.mp ht
    have hpr := hp _ List.mem_cons_self
    rw [charge,bits_div,bits_div,bits_div,bits_rem,bits_rem,bits_rem]
    by_cases hd : p ∣ back n * last n
    · have he : pick n ≠ p := fun h => (pick_spec n).2 (h.symm ▸ hd)
      have hx : ((if p ∣ back n then 1 else 0 : ℕ)==1 ||
          (if p ∣ last n then 1 else 0 : ℕ)==1) = true := by
        rcases hpr.dvd_mul.mp hd with h|h <;> simp [h]
      rw [if_pos hx]
      apply ih ht' (fun r h => hp r (List.mem_cons_of_mem _ h))
      intro r hr h
      exact (List.mem_cons.mp (ha r (List.mem_cons_of_mem _ hr) h)).resolve_left he
    have he : pick n=p := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h|h
      · have hh := (List.mem_cons.mp (ha _ List.mem_cons_self h)).resolve_left hne
        exact Nat.not_lt_of_ge (Nat.le_of_lt h) (hl _ hh)
      exact hd (covered n p hpr h)
    have h1 := (not_or.mp (mt hpr.dvd_mul.mpr hd))
    have h2 : p ∣ nextVal n := he ▸ (spec n).2.1
    simp [h1.1,h1.2,h2,he]

/-- Each field of the table takes ten bits. -/
def field (b i : ℕ) : ℕ := (b >>> (10*i)) % 1024

structure Rule where
  labels : List ℕ
  q : ℕ
  cost : ℕ
  bonus : ℕ
  w : ℕ
  v : ℕ
  init : ℕ

namespace Rule

def points (r : Rule) (x : ℕ) : ℤ := (field r.w (bits r.labels x) : ℤ) - r.cost
def pot (r : Rule) (a b : ℕ) : ℕ :=
  field r.v (bits r.labels a * 2^r.labels.length + bits r.labels b)

def localCheck (r : Rule) : Prop :=
  let N := 2^r.labels.length
  ∀ a < N, ∀ b < N, ∀ c < N,
    let k := charge r.q r.labels a b c
    let t := field r.w c + field r.v (b*N+c)
    let s := r.cost + field r.v (a*N+b)
    (k=2 ∨ t ≤ s + r.cost*k) ∧
    (r.bonus=0 ∨ t ≤ s+r.bonus)

theorem next_bound (r : Rule) (hh : r.localCheck)
    (hp : r.labels.Pairwise (· < ·))
    (hle : ∀ p ∈ r.labels, Nat.Prime p ∧ ∀ k < p, Nat.Prime k →
      k ∈ r.labels ∨ (k = 2 ∧ r.bonus ≠ 0)) (n : ℕ) :
    r.points (nextVal n) + r.pot (last n) (nextVal n) ≤
      (r.pot (back n) (last n) : ℤ) +
        (if pick n = r.q then (r.cost:ℤ) else 0) +
        (if pick n = 2 then (r.bonus:ℤ) else 0) := by
  have h := hh _ (bits_bound _ (back n)) _ (bits_bound _ (last n)) _
    (bits_bound _ (nextVal n))
  unfold points pot
  by_cases he : pick n=2 ∧ r.bonus≠0
  · have h' := h.2.resolve_left he.2
    rw [if_pos he.1]
    split <;> omega
  have hx := charge_real r.q n r.labels hp (fun p h => (hle p h).1)
    (fun p h ht => ((hle _ h).2 _ ht (pick_spec n).1).resolve_right he)
  have hc := h.1.resolve_left (by split at hx <;> omega)
  have hu := Nat.mul_le_mul_left r.cost hx
  split at hu
  · rename_i he'
    rw [if_pos he']
    simp only [mul_one] at hu
    split <;> omega
  rename_i he'
  rw [if_neg he']
  simp only [mul_zero] at hu
  split <;> omega

end Rule

end PrimeTrack

namespace PrimeTrack
open Finset

theorem used_succ (p n : ℕ) : (used (n+1) p).card =
    (used n p).card + if pick n=p then 1 else 0 := by
  unfold used
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem]
    simp
  simp

namespace Rule

def Legal (r : Rule) : Prop :=
  r.labels.Pairwise (· < ·) ∧
  (∀ p ∈ r.labels, Nat.Prime p ∧ ∀ k < p, Nat.Prime k →
    k ∈ r.labels ∨ (k = 2 ∧ r.bonus ≠ 0)) ∧
  r.points 1 + r.points 2 + r.pot 1 2 ≤ (r.init:ℤ)

theorem local_sum (r : Rule) (h : r.localCheck) (hl : r.Legal) (n : ℕ) :
    (∑ x ∈ hist n, r.points x) + (r.pot (back n) (last n):ℤ) ≤
      (r.init:ℤ) + r.cost*((used n r.q).card:ℤ) + r.bonus*((used n 2).card:ℤ) := by
  induction n with
  | zero =>
    have hc : hist 0 = {1,2} := by ext x; simp [hist_mem,OMA.S_oeis_a363594.st]
    change (∑ x ∈ hist 0, r.points x) + (r.pot 1 2:ℤ) ≤ _
    rw [hc]
    simpa [used] using hl.2.2
  | succ n ih =>
    have hs := next_bound r h hl.1 hl.2.1 n
    rw [hist_step,sum_insert (show nextVal n ∉ hist n from
      fun hx => (spec n).2.2 (hist_mem.mp hx)),back_step,last_step,used_succ,used_succ]
    split <;> split <;> simp_all only [ite_true,ite_false,Int.natCast_add,
      Int.natCast_one,mul_add,mul_one,add_zero] <;> omega

theorem upper (r : Rule) (h : r.localCheck) (hl : r.Legal) (n : ℕ) :
    (∑ x ∈ hist n, r.points x) ≤
      (r.init:ℤ) + r.cost*((used n r.q).card:ℤ) + r.bonus*((used n 2).card:ℤ) := by
  have := r.local_sum h hl n
  omega

theorem floor_score (r : Rule) (x : ℕ) : -(r.cost:ℤ) ≤ r.points x := by
  unfold points
  omega

end Rule

theorem less_sub (n q : ℕ) : poolLess n q ⊆ hist n := by
  rw [table_iff]
  simpa only [marked,one_dvd,filter_true_of_mem (fun _ _ => True.intro)] using rest_sub n q 1

theorem less_lost (n q : ℕ) : (hist n \ poolLess n q).card ≤ (used n q).card + 2 := by
  have h : hist n \ poolLess n q ⊆ insert 1 (insert 2 ((used n q).image nextVal)) := by
    rw [table_iff]
    intro x hx
    obtain ⟨hm,ht⟩ := mem_sdiff.mp hx
    have hh := removed (n:=n) (p:=q) (d:=1) (x:=x)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,one_dvd x⟩,ht⟩)
    rw [mem_insert,mem_insert]
    exact hh.imp_right And.right
  exact (card_le_card h).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))

theorem global_bound (r : Rule) (h : r.localCheck) (hl : r.Legal)
    (s g l : ℕ) (n : ℕ)
    (hlo : (g:ℤ)*(poolLess n r.q).card - l*(err n:ℤ) ≤
      (s:ℤ)*(∑ x ∈ poolLess n r.q, r.points x)) :
    (g:ℤ)*(n+2:ℕ) ≤
      (g+2*(s:ℤ)*r.cost)*(used n r.q).card +
      (s:ℤ)*r.bonus*(used n 2).card + l*(err n:ℤ) + 2*g + (s:ℤ)*(r.init + 2*(r.cost:ℤ)) := by
  let D := hist n \ poolLess n r.q
  have hc : D.card + (poolLess n r.q).card = n+2 := by
    rw [←hist_card n]
    exact card_sdiff_add_card_eq_card (less_sub _ _)
  have hs : (D.card:ℤ) * (-(r.cost:ℤ)) ≤ ∑ x ∈ D, r.points x := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun x _ => r.floor_score x)
  have he := r.upper h hl n
  rw [← sum_sdiff (less_sub n r.q)] at he
  have hu : (D.card:ℤ) ≤ (used n r.q).card+(2:ℤ) := by
    have := less_lost n r.q
    unfold D
    omega
  rw [← hc, Int.natCast_add]
  have hh : (D.card:ℤ) * (-(r.cost:ℤ)) + (∑ x ∈ poolLess n r.q, r.points x) ≤
      (r.init:ℤ) + r.cost*((used n r.q).card:ℤ) + r.bonus*((used n 2).card:ℤ) :=
    le_trans (add_le_add_left hs _) he
  have ht := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg s)
  have hk := mul_le_mul_of_nonneg_left hu (show (0:ℤ) ≤ g+s*(r.cost:ℤ) from
    add_nonneg (Int.natCast_nonneg g) (mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg _)))
  linarith only [ht,hk,hlo]

end PrimeTrack

namespace PrimeTrack
open Finset

def rule3 : Rule := ⟨[2, 3],3,2,0,
  4099,
  5714568683375288904820221530808718454555672578, 3⟩

theorem legal3 : rule3.Legal := by
  unfold Rule.Legal rule3
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem local3 : rule3.localCheck := by
  unfold Rule.localCheck rule3
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem eval3 (x : ℕ) : 3 * rule3.points x =
      1 + 1*z 2 1 x
      - 3*z 3 1 x
      - 1*z 3 2 x := by
  simp only [z,Rule.points,rule3,bits,one_dvd]
  by_cases h2 : 2 ∣ x <;> by_cases h3 : 3 ∣ x <;>
    simp only [h2,h3,↓reduceIte] <;> decide +kernel

theorem lower3 (n : ℕ) :
    (1:ℤ)*(poolLess n 3).card - 14*(err n:ℤ) ≤
      3*(∑ x ∈ poolLess n 3, rule3.points x) := by
  have ee := Int.natCast_nonneg (err n)
  have h0 := z_lower n 3 (p:=2) (d:=1) Nat.prime_two (by decide)
  have h1 := z_upper n (q:=3) (d:=1) Nat.prime_three (by decide)
  have h2 := z_upper n (q:=3) (d:=2) Nat.prime_three (by decide)
  rw [mul_sum]
  simp only [eval3,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  omega

theorem frequency3 (n : ℕ) :
    1 * (n+2) ≤ 13 * (used n 3).card +
      0 * (used n 2).card + 14 * err n + 23 := by
  have h := global_bound rule3 local3 legal3 3 1 14 n (lower3 n)
  simp only [rule3] at h
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

def rule5 : Rule := ⟨[2, 3, 5],5,4,0,
  8595183621,
  35678910010714541387765712578414573441543885684008320685192853119378595847548383582090893933774388881248976481252632364068532905897218812132089517739233043505980096786067369229914668007428102, 7⟩

theorem legal5 : rule5.Legal := by
  unfold Rule.Legal rule5
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem local5 : rule5.localCheck := by
  unfold Rule.localCheck rule5
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem eval5 (x : ℕ) : 15 * rule5.points x =
      10 + 10*z 2 1 x
      + 8*z 3 2 x
      - 15*z 5 1 x
      - 3*z 5 2 x
      - 6*z 5 6 x := by
  have d6 : 6 ∣ x ↔ 2 ∣ x ∧ 3 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 2 3 = 6 by decide]
  simp only [z,Rule.points,rule5,bits,one_dvd,d6]
  by_cases h2 : 2 ∣ x <;> by_cases h3 : 3 ∣ x <;> by_cases h5 : 5 ∣ x <;>
    simp only [h2,h3,h5,↓reduceIte] <;> decide +kernel

theorem lower5 (n : ℕ) :
    (10:ℤ)*(poolLess n 5).card - 164*(err n:ℤ) ≤
      15*(∑ x ∈ poolLess n 5, rule5.points x) := by
  have ee := Int.natCast_nonneg (err n)
  have h0 := z_lower n 5 (p:=2) (d:=1) Nat.prime_two (by decide)
  have h1 := z_lower n 5 (p:=3) (d:=2) Nat.prime_three (by decide)
  have h2 := z_upper n (q:=5) (d:=1) Nat.prime_five (by decide)
  have h3 := z_upper n (q:=5) (d:=2) Nat.prime_five (by decide)
  have h4 := z_upper n (q:=5) (d:=6) Nat.prime_five (by decide)
  rw [mul_sum]
  simp only [eval5,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  omega

theorem frequency5 (n : ℕ) :
    10 * (n+2) ≤ 130 * (used n 5).card +
      0 * (used n 2).card + 164 * err n + 245 := by
  have h := global_bound rule5 local5 legal5 15 10 164 n (lower5 n)
  simp only [rule5] at h
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

def rule7 : Rule := ⟨[2, 3, 5, 7],7,362,0,
  81784609036342524825022411180,
  278701406022386921583785923474876290125950292673220087940476358403899461720126388670657878709250034094545110554848890660963218019495676216688825739695223640074216039319580606536111535995740590047873146334834213403269491723631694920674387824192852274980172869098909483224560701639698341588343958801705631406632607588399443925335213931423737937107500555395218514698053962053626993938938958293716177460392197156637454976056878735100796991427117627700238273131838664635141782734043477971169593489124991708584246883422591865186213529889710365439897487561686485144400210064944167421248357328802272117422392134193116199143496325530378029293503767727126673272321414927580166446134109065851733732355183640934965502769983581743244825591419458147238671573757178185067627005603150336, 578⟩

theorem legal7 : rule7.Legal := by
  unfold Rule.Legal rule7
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem local7 : rule7.localCheck := by
  unfold Rule.localCheck rule7
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem eval7 (x : ℕ) : 7 * rule7.points x =
      100 + 438*z 2 3 x
      + 210*z 2 5 x
      + 333*z 3 5 x
      + 339*z 2 5 x
      - 339*z 2 15 x
      - 362*z 7 1 x
      - 4*z 7 3 x
      - 146*z 7 6 x
      + 70*z 7 5 x
      - 183*z 7 10 x
      - 146*z 7 15 x
      + 113*z 7 30 x := by
  have d30 : 30 ∣ x ↔ 2 ∣ x ∧ 15 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 2 15 = 30 by decide]
  have d15 : 15 ∣ x ↔ 3 ∣ x ∧ 5 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 3 5 = 15 by decide]
  have d10 : 10 ∣ x ↔ 2 ∣ x ∧ 5 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 2 5 = 10 by decide]
  have d6 : 6 ∣ x ↔ 2 ∣ x ∧ 3 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 2 3 = 6 by decide]
  simp only [z,Rule.points,rule7,bits,one_dvd,d30,d15,d10,d6]
  by_cases h2 : 2 ∣ x <;> by_cases h3 : 3 ∣ x <;> by_cases h5 : 5 ∣ x <;> by_cases h7 : 7 ∣ x <;>
    simp only [h2,h3,h5,h7,↓reduceIte] <;> decide +kernel

theorem lower7 (n : ℕ) :
    (100:ℤ)*(poolLess n 7).card - 10819*(err n:ℤ) ≤
      7*(∑ x ∈ poolLess n 7, rule7.points x) := by
  have ee := Int.natCast_nonneg (err n)
  have h0 := z_lower n 7 (p:=2) (d:=3) Nat.prime_two (by decide)
  have h1 := z_lower n 7 (p:=2) (d:=5) Nat.prime_two (by decide)
  have h2 := z_lower n 7 (p:=3) (d:=5) Nat.prime_three (by decide)
  have h4 := z_diff n 7 (p:=2) (d:=5) (e:=15) Nat.prime_two (by decide) (by decide)
  have h5 := z_upper n (q:=7) (d:=1) Nat.prime_seven (by decide)
  have h6 := z_upper n (q:=7) (d:=3) Nat.prime_seven (by decide)
  have h7 := z_upper n (q:=7) (d:=6) Nat.prime_seven (by decide)
  have h8 := z_lower n 7 (p:=7) (d:=5) Nat.prime_seven (by decide)
  have h9 := z_upper n (q:=7) (d:=10) Nat.prime_seven (by decide)
  have h10 := z_upper n (q:=7) (d:=15) Nat.prime_seven (by decide)
  have h11 := z_lower n 7 (p:=7) (d:=30) Nat.prime_seven (by decide)
  rw [mul_sum]
  simp only [eval7,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  omega

theorem frequency7 (n : ℕ) :
    100 * (n+2) ≤ 5168 * (used n 7).card +
      0 * (used n 2).card + 10819 * err n + 9314 := by
  have h := global_bound rule7 local7 legal7 7 100 10819 n (lower7 n)
  simp only [rule7] at h
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

def rule11 : Rule := ⟨[3, 5, 7, 11],11,454,772,
  1072658114919072514183684,
  384590997976181344677929495473424473615390509608835378042590739631689176405542532990530568030831331405620194825852313774287198122011082646641212741397748490326615855891416474794308789760498939910325832193769523338311191430295141033215888953645313316127730826325534000700586763786227400995792883066622214385468690638736463041798940526773115960556798878481968426929020981802493994168951756857011035271300850799445614824605569726396859939814871605109459295383235928833215862635848039537614224213566657397951534501502401507375023339217607978917460343435545738301835082085679035662119579152170317169716980698000407701970182704154120650916581427720481153580129855953080117796892558337117466434409665578292449920220355498038549843949224395995125105331795924204329159419647107782, 834⟩

theorem legal11 : rule11.Legal := by
  unfold Rule.Legal rule11
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem local11 : rule11.localCheck := by
  unfold Rule.localCheck rule11
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem eval11 (x : ℕ) : 11 * rule11.points x =
      166 + 660*z 3 5 x
      + 680*z 3 7 x
      + 310*z 5 7 x
      + 210*z 5 7 x
      - 210*z 5 21 x
      - 516*z 11 1 x
      + 66*z 11 5 x
      - 198*z 11 15 x
      + 120*z 11 7 x
      - 225*z 11 21 x
      - 260*z 11 35 x
      + 105*z 11 105 x := by
  have d105 : 105 ∣ x ↔ 3 ∣ x ∧ 35 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 3 35 = 105 by decide]
  have d35 : 35 ∣ x ↔ 5 ∣ x ∧ 7 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 5 7 = 35 by decide]
  have d21 : 21 ∣ x ↔ 3 ∣ x ∧ 7 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 3 7 = 21 by decide]
  have d15 : 15 ∣ x ↔ 3 ∣ x ∧ 5 ∣ x := by
    rw [←Nat.lcm_dvd_iff,show Nat.lcm 3 5 = 15 by decide]
  simp only [z,Rule.points,rule11,bits,one_dvd,d105,d35,d21,d15]
  by_cases h3 : 3 ∣ x <;> by_cases h5 : 5 ∣ x <;> by_cases h7 : 7 ∣ x <;> by_cases h11 : 11 ∣ x <;>
    simp only [h3,h5,h7,h11,↓reduceIte] <;> decide +kernel

theorem lower11 (n : ℕ) :
    (166:ℤ)*(poolLess n 11).card - 24060*(err n:ℤ) ≤
      11*(∑ x ∈ poolLess n 11, rule11.points x) := by
  have ee := Int.natCast_nonneg (err n)
  have h0 := z_lower n 11 (p:=3) (d:=5) Nat.prime_three (by decide)
  have h1 := z_lower n 11 (p:=3) (d:=7) Nat.prime_three (by decide)
  have h2 := z_lower n 11 (p:=5) (d:=7) Nat.prime_five (by decide)
  have h4 := z_diff n 11 (p:=5) (d:=7) (e:=21) Nat.prime_five (by decide) (by decide)
  have h5 := z_upper n (q:=11) (d:=1) Nat.prime_eleven (by decide)
  have h6 := z_lower n 11 (p:=11) (d:=5) Nat.prime_eleven (by decide)
  have h7 := z_upper n (q:=11) (d:=15) Nat.prime_eleven (by decide)
  have h8 := z_lower n 11 (p:=11) (d:=7) Nat.prime_eleven (by decide)
  have h9 := z_upper n (q:=11) (d:=21) Nat.prime_eleven (by decide)
  have h10 := z_upper n (q:=11) (d:=35) Nat.prime_eleven (by decide)
  have h11 := z_lower n 11 (p:=11) (d:=105) Nat.prime_eleven (by decide)
  rw [mul_sum]
  simp only [eval11,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  omega

theorem frequency11 (n : ℕ) :
    166 * (n+2) ≤ 10154 * (used n 11).card +
      8492 * (used n 2).card + 24060 * err n + 19494 := by
  have h := global_bound rule11 local11 legal11 11 166 24060 n (lower11 n)
  simp only [rule11] at h
  omega

end PrimeTrack

/- Counting defects and adjacent odd pairs -/

namespace PrimeTrack
open OMA.S_oeis_a363594 Finset

theorem two_exact (n : ℕ) :
    pick n = 2 ↔ ¬ 2 ∣ back n ∧ ¬ 2 ∣ last n := by
  have hp := (pick_spec n).1.two_le
  constructor
  · intro he
    have h := (pick_spec n).2
    rw [he,Nat.prime_two.dvd_mul] at h
    exact not_or.mp h
  rintro ⟨h1,h2⟩
  by_contra hn
  exact (Nat.prime_two.dvd_mul.mp (covered n _ Nat.prime_two (by omega))).elim h1 h2

theorem odd_exact (n : ℕ) : pick n = 2 ↔ Odd (b (n+1)) ∧ Odd (b (n+2)) := by
  rw [two_exact,back_eq,last_eq]
  simp only [a, ← even_iff_two_dvd, Nat.not_even_iff_odd]

noncomputable def defects (n : ℕ) := (range n).filter fun i => back i % 2 = last i % 2

theorem defect_formula (n : ℕ) :
    (defects n).card + n =
    (atIndex back n 2).card + (atIndex last n 2).card + 2 * (used n 2).card := by
  induction n with
  | zero => simp [defects,used,atIndex]
  | succ n ih =>
    simp only [used_succ,two_exact]
    unfold defects atIndex at ih ⊢
    rw [range_add_one,filter_insert,filter_insert,filter_insert]
    have f (q : ℕ → Prop) [DecidablePred q] :
        (insert n ((range n).filter q)).card = ((range n).filter q).card + 1 :=
      card_insert_of_notMem (by simp)
    split_ifs <;> try simp only [f]
    all_goals omega

theorem defect_bound (n : ℕ) :
    (defects n).card ≤ 2 * err n + 4 * (used n 2).card + 4 := by
  have h := (prime_bias Nat.prime_two n).2
  have h1 := back_upper n 2
  have h2 := last_upper n 2
  have h3 := defect_formula n
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

def Gradual (f : ℕ → ℕ) : Prop :=
  f 0 ≤ 2 ∧ ∀ n, f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 1

namespace Gradual
variable {f : ℕ → ℕ}

theorem delta (hf : Gradual f) {n m : ℕ} (h : m ≤ n) :
    f m ≤ f n ∧ f n + m ≤ f m + n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n _ ih =>
    have := hf.2 n
    omega

end Gradual

theorem hits_step (n p : ℕ) : hits (n+1) p =
    hits n p + if p ∣ nextVal n then 1 else 0 := by
  unfold hits marked
  rw [hist_step,filter_insert]
  split
  · rw [card_insert_of_notMem]
    exact fun h => (spec n).2.2 (hist_mem.mp (mem_filter.mp h).1)
  · simp

theorem hits_gradual (p : ℕ) : Gradual (fun n => hits n p) := by
  constructor
  · exact (mark_cap _ _).trans (by rw [hist_card])
  intro n
  simp only [hits_step]
  split <;> omega

theorem use_gradual (p : ℕ) : Gradual (fun n => (used n p).card) := by
  constructor
  · simp [used]
  intro n
  simp only [used_succ]
  split <;> omega

noncomputable def weight (n d : ℕ) := d * hits n d
end PrimeTrack

namespace PrimeTrack
open Finset

theorem seed_cut (n : ℕ) : 2 ≤ cap n 2 := by
  exact (show 2 ≤ cap 0 2 by simp [cap]).trans (cap_mono (Nat.zero_le _) _)

theorem cap_live {n p : ℕ} (h : 0 < cap n p) : p ∈ active n := by
  induction n with
  | zero =>
    rw [cap] at h
    split at h
    · exact active_mem.mpr (.inl (by assumption))
    omega
  | succ n ih =>
    rw [cap] at h
    split at h
    · exact active_mem.mpr (.inr ⟨n,by omega,by symm; assumption⟩)
    rcases active_mem.mp (ih h) with he|⟨i,hi,he⟩
    · exact active_mem.mpr (.inl he)
    exact active_mem.mpr (.inr ⟨i,by omega,he⟩)

theorem cap_origin (n p : ℕ) :
    cap n p = 0 ∨ cap n p ∈ hist n ∧ p ∣ cap n p := by
  induction n with
  | zero =>
    simp only [cap]
    split
    · subst p
      exact .inr ⟨hist_form.mpr (.inr (.inl rfl)),dvd_rfl⟩
    exact .inl rfl
  | succ n ih =>
    rw [cap,hist_step]
    split
    · subst p
      exact .inr ⟨mem_insert_self _ _,(spec n).2.1⟩
    exact ih.imp_right fun h => ⟨mem_insert_of_mem h.1,h.2⟩

theorem cap_weight (n p : ℕ) (hp : p.Prime) : cap n p ≤ weight n p := by
  rcases cap_origin n p with h|⟨_,hd⟩
  · rw [h];exact Nat.zero_le _
  have sub : slab p (cap n p) ⊆ marked p (hist n) := by
    intro x hx
    obtain ⟨hx,hl,hd⟩ := inSlab.mp hx
    exact mem_filter.mpr ⟨hist_mem.mpr (band _ _ _ hp hx hd hl),hd⟩
  have h := card_le_card sub
  rw [sizeSlab] at h
  have := Nat.mul_le_mul_left p h
  rwa [Nat.mul_div_cancel' hd] at this

theorem rest_weight {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (m : ℕ) :
    p * (marked p (rest m p d)).card ≤ hits m d + p * err m := by
  have h := (uniform hp ((active m).erase p) (Nat.lcm d) (cap m) (by
    intro i hi
    obtain ⟨hne, hm⟩ := mem_erase.mp hi
    exact miss_lcm hp hd (fun hh =>
      hne ((Nat.prime_dvd_prime_iff_eq hp (active_prime hm)).mp hh).symm))).2
  have hu := Nat.mul_le_mul_left p (show 2^((active m).erase p).card ≤ err m from
    Nat.pow_le_pow_right (by decide) card_erase_le)
  have hs : (rest m p d).card ≤ hits m d := card_le_card (rest_sub m p d)
  change p * (marked p (rest m p d)).card + p ≤ (rest m p d).card + _ at h
  omega

/-- If any factor q of d has covered the cutoff of p, all previous
    d-multiples have already been supplied even after p is removed. -/
theorem rest_earlier {p q d n m : ℕ} (hne : q ≠ p) (hd : q ∣ d) (hr : 1 < d)
    (hn : n ≤ m) (hc : cap n p ≤ cap m q) :
    marked d (hist n) ⊆ rest m p d := by
  intro x hx
  obtain ⟨hx,hxd⟩ := mem_filter.mp hx
  have x1 : x ≠ 1 := fun he => hr.not_ge (Nat.le_of_dvd (by decide : 0 < 1) (he ▸ hxd))
  have lift (r : ℕ) (hpos : 0 < x) (hu : r ∣ x) (hl : x ≤ cap n r) :
      x ∈ rest m p d := by
    by_cases he : r = p
    · subst r
      exact rest_mk (cap_live (hpos.trans_le (hl.trans hc))) hne hpos hxd
        (dvd_trans hd hxd) (hl.trans hc)
    have ht := hl.trans (cap_mono hn r)
    exact rest_mk (cap_live (hpos.trans_le ht)) he hpos hxd hu ht
  rcases hist_form.mp hx with h|rfl|⟨i,hi,rfl⟩
  · exact (x1 h).elim
  · exact lift 2 (by decide) dvd_rfl (seed_cut n)
  exact lift _ (spec i).1 (spec i).2.1 (cap_seen hi)

theorem lift_weight {n p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    weight n d ≤ weight n (p*d) + d * (p * err n + 1) := by
  have h := Nat.mul_le_mul_left d (bias hp hd n).1
  unfold weight
  rw [mul_assoc p d, mul_left_comm p d]
  simpa only [mul_add, mul_one, mul_assoc,add_assoc] using h

theorem cut_lift {p q d n m : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    (hqd : q ∣ d) (hr : 1 < d) (hn : n ≤ m) (hc : cap n p ≤ cap m q) :
    weight n (p*d) ≤ weight m d + d * (p * err m) := by
  have hne : q ≠ p := fun e => hd (e ▸ hqd)
  have h := card_le_card (filter_subset_filter (p ∣ ·) (rest_earlier hne hqd hr hn hc))
  rw [show (marked d (hist n)).filter (p ∣ ·) = marked (p*d) (hist n)
    from marked_mul hp hd _] at h
  have ht := (Nat.mul_le_mul_left p h).trans (rest_weight hp hd m)
  unfold weight
  rw [mul_assoc p d,mul_left_comm p d,←mul_add]
  exact Nat.mul_le_mul_left _ ht

theorem cut_order {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n ≤ m)
    (hc : cap n p ≤ cap m q) :
    weight n p ≤ weight m q + q * (p * err m) + p * (q * err n + 1) := by
  by_cases he : p=q
  · subst q
    exact (Nat.mul_le_mul_left p ((hits_gradual p).delta hn).1).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hl := lift_weight (n:=n) hq ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr (Ne.symm he))
  rw [mul_comm q p] at hl
  exact hl.trans (Nat.add_le_add_right
    (cut_lift hp ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr he) dvd_rfl hq.one_lt hn hc) _)

end PrimeTrack

namespace PrimeTrack
open Finset

noncomputable def exclusive (n p : ℕ) := (hist n \ poolLess n p).card

theorem pool_grows (n p : ℕ) : poolLess n p ⊆ poolLess (n+1) p := by
  intro x hx
  obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hx
  obtain ⟨hne,_⟩ := mem_erase.mp ha
  obtain ⟨hx,hl,hd⟩ := inSlab.mp hm
  have h := hl.trans (cap_step n a)
  exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hne,cap_live (hx.trans_le h)⟩,
    inSlab.mpr ⟨hx,h,hd⟩⟩

theorem exclusive_step (n p : ℕ) :
    exclusive (n+1) p + (used n p).card ≤ exclusive n p + (used (n+1) p).card := by
  rw [used_succ]
  unfold exclusive
  rw [hist_step]
  split
  · have hs : insert (nextVal n) (hist n) \ poolLess (n+1) p ⊆
        insert (nextVal n) (hist n \ poolLess n p) := by
      intro x h
      obtain ⟨h,hn⟩ := mem_sdiff.mp h
      exact mem_insert.mpr ((mem_insert.mp h).imp_right fun ht =>
        mem_sdiff.mpr ⟨ht, fun h' => hn (pool_grows n p h')⟩)
    have := (card_le_card hs).trans (card_insert_le _ _)
    omega
  · rename_i hne
    have hs : insert (nextVal n) (hist n) \ poolLess (n+1) p ⊆ hist n \ poolLess n p := by
      intro x h
      obtain ⟨h,hn⟩ := mem_sdiff.mp h
      rcases mem_insert.mp h with rfl|ht
      · rw [table_iff] at hn
        exact (hn (rest_mk (active_mem.mpr (.inr ⟨n,by omega,rfl⟩)) hne
          (spec n).1 (one_dvd _) (spec n).2.1 (cap_seen (lt_add_one n)))).elim
      exact mem_sdiff.mpr ⟨ht, fun h' => hn (pool_grows n p h')⟩
    have := card_le_card hs
    omega

theorem exclusive_inc {n m : ℕ} (hn : n ≤ m) (p : ℕ) :
    exclusive m p + (used n p).card ≤ exclusive n p + (used m p).card := by
  induction m, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => have := exclusive_step m p;omega

/-- Up to rounding, the excess p H(p) minus the prefix length is
    p minus one times the number of labels exclusive to p. -/
theorem excess (n : ℕ) {p : ℕ} (hp : p.Prime) :
    weight n p ≤ n+2+(p-1)*exclusive n p + p*err n ∧
    n+2+(p-1)*exclusive n p ≤ weight n p + p*err n + p := by
  let s := poolLess n p
  have e1 : exclusive n p + s.card = n+2 :=
    (card_sdiff_add_card_eq_card (less_sub n p)).trans (hist_card n)
  have hs := filter_subset_filter (p ∣ ·) (less_sub n p)
  let k := (marked p (hist n) \ marked p s).card
  have e2 : k + (marked p s).card = hits n p := card_sdiff_add_card_eq_card hs
  have e3 : k ≤ exclusive n p := by
    apply card_le_card
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨hm,fun ht => h' (mem_filter.mpr ⟨ht,hd⟩)⟩
  have e4 : exclusive n p ≤ k + 1 := by
    have h := removed_low n p 1
    simpa [exclusive,k,s,table_iff,marked] using h
  have h := z_unbiased (n:=n) hp hp.not_dvd_one (erase_subset p (active n)) (notMem_erase _ _)
  change -((p:ℤ)*err n) ≤ ∑ x ∈ s,z p 1 x ∧ ∑ x ∈ s,z p 1 x ≤ (p:ℤ)*err n at h
  rw [zsum,show marked 1 s = s by simp [marked],←Int.natCast_mul,←Int.natCast_mul] at h
  have lo := Nat.mul_le_mul_left p e3
  have hi := Nat.mul_le_mul_left p e4
  rw [Nat.mul_add,mul_one] at hi
  have eq := congrArg (p * ·) e2
  rw [mul_add] at eq
  have e5 : p * exclusive n p = (p-1)*exclusive n p + exclusive n p := by
    conv => lhs;lhs;rw [←Nat.sub_add_cancel hp.one_lt.le]
    rw [add_mul,one_mul]
  unfold weight
  omega

theorem interval_estimate {n m : ℕ} (h : n ≤ m) {p : ℕ} (hp : p.Prime) :
    weight m p + n + (p-1)*(used n p).card ≤
    weight n p + m + (p-1)*(used m p).card + p*err m + p*err n + p := by
  have ha := (excess n hp).2
  have hb := (excess m hp).1
  have hc := Nat.mul_le_mul_left (p-1) (exclusive_inc h p)
  rw [mul_add,mul_add] at hc
  omega

theorem prefix_estimate (n : ℕ) {p : ℕ} (hp : p.Prime) :
    weight n p ≤ n+2 + (p-1)*(used n p).card + 2*p + p*err n := by
  have ha := (excess n hp).1
  have hb := Nat.mul_le_mul_left (p-1) (show exclusive n p ≤ (used n p).card + 2 from less_lost n p)
  rw [mul_add] at hb
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

theorem back_inj : Function.Injective back := by
  intro i j h
  rw [back_eq,back_eq] at h
  have := inj (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) h
  omega

theorem last_inj : Function.Injective last := by
  intro i j h
  rw [last_eq,last_eq] at h
  have := inj (by omega : 1 ≤ i+2) (by omega : 1 ≤ j+2) h
  omega

theorem prev_free {i p : ℕ} (h : pick i = p) : ¬ p ∣ back i ∧ ¬ p ∣ last i := by
  subst p
  exact not_or.mp (mt ((pick_spec i).1.dvd_mul).mpr (pick_spec i).2)

theorem prev_disjoint {s : Finset ℕ} {p : ℕ} (h : ∀ i ∈ s, pick i = p) :
    Disjoint (s.image back) (s.image last) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hy
  rw [last_eq,back_eq] at he
  have he' := inj (by omega : 1 ≤ j+2) (by omega : 1 ≤ i+1) he
  have hj' := (spec j).2.1
  rw [h _ hj] at hj'
  have hi' := (prev_free (h _ hi)).2
  rw [show i = j+1 by omega,last_step] at hi'
  exact hi' hj'

theorem count_pairs (n p : ℕ) :
    2 * (used n p).card + hits n p ≤ n+2 := by
  let s := used n p
  have hp (i : ℕ) (hi : i ∈ s) := (mem_filter.mp hi).2
  have sub : s.image back ∪ s.image last ⊆ hist n \ marked p (hist n) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine mem_sdiff.mpr ⟨hist_mem.mpr (mono (mem_range.mp (mem_filter.mp hi).1).le
        (hist_mem.mp (pair_hist i).1)),?_⟩
      exact fun ht => (prev_free (hp i hi)).1 (mem_filter.mp ht).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨hist_mem.mpr (mono (mem_range.mp (mem_filter.mp hi).1).le
      (hist_mem.mp (pair_hist i).2)),?_⟩
    exact fun ht => (prev_free (hp i hi)).2 (mem_filter.mp ht).2
  have e := card_le_card sub
  rw [card_union_of_disjoint (prev_disjoint hp), card_image_of_injective _ back_inj,
    card_image_of_injective _ last_inj] at e
  have hc := card_sdiff_add_card_eq_card (filter_subset (p ∣ ·) (hist n))
  rw [hist_card] at hc
  rw [two_mul]
  exact (Nat.add_le_add_right e (hits n p)).trans hc.le

end PrimeTrack

namespace PrimeTrack
open Finset

theorem hist_pos {n x : ℕ} (hx : x ∈ hist n) : 0 < x := by
  rcases hist_form.mp hx with rfl|rfl|⟨i,_,rfl⟩
  · decide
  · decide
  exact (spec i).1

theorem hist_ne (n : ℕ) : (hist n).Nonempty := ⟨2,hist_form.mpr (.inr (.inl rfl))⟩

noncomputable def peak (n : ℕ) := (hist n).max' (hist_ne n)

theorem hist_le {n x : ℕ} (hx : x ∈ hist n) : x ≤ peak n := le_max' _ _ hx
theorem peak_mem (n : ℕ) : peak n ∈ hist n := max'_mem _ _
theorem peak_two (n : ℕ) : 2 ≤ peak n := hist_le (hist_form.mpr (.inr (.inl rfl)))

theorem peak_mono {n m : ℕ} (h : n ≤ m) : peak n ≤ peak m :=
  hist_le (hist_mem.mpr (mono h (hist_mem.mp (peak_mem n))))

theorem cap_le_peak (n p : ℕ) : cap n p ≤ peak n := by
  rcases cap_origin n p with hz|⟨hm,_⟩
  · rw [hz];exact Nat.zero_le _
  exact hist_le hm

theorem weight_le_peak (n d : ℕ) : weight n d ≤ peak n := by
  have hs : marked d (hist n) ⊆ slab d (peak n) := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact inSlab.mpr ⟨hist_pos hx,hist_le hx,hd⟩
  have he := card_le_card hs
  rw [sizeSlab] at he
  exact (Nat.mul_le_mul_left d he).trans (Nat.mul_div_le _ _)

theorem peak_selector (n : ℕ) : ∃ p ∈ active n, cap n p = peak n ∧ weight n p = peak n := by
  have h := (compressed _ _).mp (hist_mem.mp (peak_mem n))
  obtain ⟨hh,p,hp,_,hle⟩ := h.resolve_left (show peak n ≠ 1 by have := peak_two n; omega)
  exact ⟨p,cap_live (hh.trans_le hle),le_antisymm (cap_le_peak n p) hle,
    le_antisymm (weight_le_peak n p) (hle.trans (cap_weight _ _ hp))⟩

/-- Select one predecessor from each pair. Since back and last are injective
    with disjoint images on a fixed prime's selection times, the witnesses
    have distinct labels. -/
theorem charge_each {n p : ℕ} (s : Finset ℕ) (h : ∀ i ∈ used n p, back i ∈ s ∨ last i ∈ s) :
    (used n p).card ≤ s.card := by
  classical
  let u := used n p
  let f (i : ℕ) := if back i ∈ s then back i else last i
  have hd := prev_disjoint (s:=u) (p:=p) fun _ hi => (mem_filter.mp hi).2
  have uneq (i j : ℕ) (hi : i ∈ u) (hj : j ∈ u) : back i ≠ last j := by
    intro he
    exact disjoint_left.mp hd (mem_image_of_mem back hi) (he.symm ▸ mem_image_of_mem last hj)
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    change f i ∈ s
    unfold f
    split
    · assumption
    · exact (h i hi).resolve_left (by assumption)
  intro i hi j hj he
  change f i = f j at he
  unfold f at he
  split_ifs at he
  · exact back_inj he
  · exact (uneq i j hi hj he).elim
  · exact (uneq j i hj hi he.symm).elim
  exact last_inj he

end PrimeTrack

namespace PrimeTrack
open Finset

/-- A family of divisible-label tests meeting at least one part of every
    bipartition of the primes in ps. -/
def splits (ds : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], a, b => ds.any fun d => a % d == 0 || b % d == 0
  | p::ps, a, b => splits ds ps (a*p) b && splits ds ps a (b*p)

theorem split_pair {ds ps : List ℕ} {a b x y : ℕ} (h : splits ds ps a b = true)
    (ha : a ∣ x) (hb : b ∣ y) (hp : ∀ q ∈ ps, Nat.Prime q ∧ q ∣ x*y)
    (hs : ps.Nodup) (hf : ∀ q ∈ ps, ¬ q ∣ a*b) :
    ∃ d ∈ ds, d ∣ x ∨ d ∣ y := by
  induction ps generalizing a b with
  | nil =>
    obtain ⟨d,hd,he⟩ := List.any_eq_true.mp h
    simp only [Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at he
    exact ⟨d,hd,he.imp (fun hh => dvd_trans hh ha) (fun hh => dvd_trans hh hb)⟩
  | cons p ps ih =>
    rw [splits, Bool.and_eq_true] at h
    obtain ⟨pp,hd⟩ := hp p (by simp)
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
    have step (q : ℕ) (hq : q ∈ ps) := hp q (List.mem_cons_of_mem _ hq)
    have aux (q : ℕ) (hq : q ∈ ps) : ¬ q ∣ a*b*p := by
      intro hd
      rcases (step q hq).1.dvd_mul.mp hd with hh|hh
      · exact hf q (List.mem_cons_of_mem _ hq) hh
      exact hn (((Nat.prime_dvd_prime_iff_eq (step q hq).1 pp).mp hh) ▸ hq)
    have hp' := not_or.mp (mt pp.dvd_mul.mpr (hf p (by simp)))
    rcases pp.dvd_mul.mp hd with hx|hy
    · apply ih h.1 ((pp.coprime_iff_not_dvd.mpr hp'.1).symm.mul_dvd_of_dvd_of_dvd ha hx)
        hb step hs
      rw [mul_right_comm a p b]
      exact aux
    apply ih h.2 ha ((pp.coprime_iff_not_dvd.mpr hp'.2).symm.mul_dvd_of_dvd_of_dvd hb hy)
      step hs
    rw [← mul_assoc]
    exact aux

def coveredBy (m p : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | d::ds => (slab d m \ slab (d*p) m) ∪ coveredBy m p ds

theorem coveredBy_mem {x m p : ℕ} {ds : List ℕ} (hx : 0 < x) (hl : x ≤ m) (hp : ¬ p ∣ x)
    (h : ∃ d ∈ ds, d ∣ x) : x ∈ coveredBy m p ds := by
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    obtain ⟨d,hd,he⟩ := h
    rw [coveredBy,mem_union]
    rcases List.mem_cons.mp hd with rfl|hd
    · exact Or.inl (mem_sdiff.mpr ⟨inSlab.mpr ⟨hx,hl,he⟩,
        fun hu => hp (dvd_trans (dvd_mul_left _ _) (inSlab.mp hu).2.2)⟩)
    exact Or.inr (ih ⟨d,hd,he⟩)

theorem cover_count {ps ds : List ℕ} {p : ℕ} (hi : ∀ q ∈ ps, Nat.Prime q ∧ q < p)
    (hs : ps.Nodup) (h : splits ds ps 1 1 = true) (n : ℕ) :
    (used n p).card ≤ (coveredBy (peak n) p ds).card := by
  refine charge_each _ ?_
  intro i hi'
  obtain ⟨hr,he⟩ := mem_filter.mp hi'
  have hn := (mem_range.mp hr).le
  have h' (q : ℕ) (hh : q ∈ ps) : q.Prime ∧ q ∣ back i * last i :=
    ⟨(hi q hh).1,covered i q (hi q hh).1 (he.symm ▸ (hi q hh).2)⟩
  obtain ⟨d,hd,hd'⟩ := split_pair h (one_dvd _) (one_dvd _) h' hs
    (fun q hq => by simpa only [one_mul] using (hi q hq).1.not_dvd_one)
  have ha := (hist_le (pair_hist i).1).trans (peak_mono hn)
  have hb := (hist_le (pair_hist i).2).trans (peak_mono hn)
  exact hd'.imp (fun hx => coveredBy_mem (pair_pos _).1 ha (prev_free he).1 ⟨d,hd,hx⟩)
    (fun hx => coveredBy_mem (pair_pos _).2 hb (prev_free he).2 ⟨d,hd,hx⟩)

def scale : ℕ := 1000000000
def price (d : ℕ) := scale / d + 1

theorem price_bound (m d : ℕ) : scale * (m/d) ≤ price d * m := by
  by_cases h : d = 0
  · simp [h]
  have hs : scale ≤ price d * d := by
    have h1 := Nat.div_add_mod scale d
    have h2 := Nat.mod_lt scale (Nat.pos_of_ne_zero h)
    rw [price,add_mul,one_mul,mul_comm _ d]
    omega
  exact (Nat.mul_le_mul_right (m/d) hs).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

theorem single_price (m p d : ℕ) (hp : 0 < p) :
    scale * p * (slab d m \ slab (d*p) m).card ≤
    (p-1) * price d * m + scale * p := by
  have hs : slab (d*p) m ⊆ slab d m := by
    intro a ha
    obtain ⟨h,k,l⟩ := inSlab.mp ha
    exact inSlab.mpr ⟨h,k,dvd_trans (dvd_mul_right _ _) l⟩
  have he := card_sdiff_add_card_eq_card hs
  rw [sizeSlab,sizeSlab,←Nat.div_div_eq_div_mul] at he
  have h1 := congrArg (p * ·) he
  rw [mul_add] at h1
  have h2 : p*(m/d)=(p-1)*(m/d)+(m/d) := by
    conv => lhs;lhs;rw [←Nat.sub_add_cancel (show 1 ≤ p from hp)]
    rw [add_mul,one_mul]
  have h3 := Nat.div_add_mod (m/d) p
  have h4 := Nat.mod_lt (m/d) hp
  have hb : p * (slab d m \ slab (d*p) m).card ≤ (p-1)*(m/d)+p := by omega
  have ha := Nat.mul_le_mul_left scale hb
  rw [mul_add,mul_left_comm scale (p-1)] at ha
  rw [mul_assoc,mul_assoc (p-1)]
  exact ha.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (price_bound m d)) _)

def totalPrice : List ℕ → ℕ
  | [] => 0
  | d::ds => price d + totalPrice ds

theorem combined_price (m p : ℕ) (hp : 0 < p) (ds : List ℕ) :
    scale * p * (coveredBy m p ds).card ≤
    (p-1) * totalPrice ds * m + scale * p * ds.length := by
  induction ds with
  | nil => simp [coveredBy,totalPrice]
  | cons d ds ih =>
    rw [coveredBy,totalPrice,List.length_cons]
    apply le_trans (Nat.mul_le_mul_left (scale*p) (card_union_le _ _))
    rw [mul_add]
    apply le_trans (Nat.add_le_add (single_price m p d hp) ih)
    exact le_of_eq (by ring)

def Works (ps ds : List ℕ) (p c : ℕ) : Prop :=
  (∀ q ∈ ps, Nat.Prime q ∧ q < p) ∧ ps.Nodup ∧ splits ds ps 1 1 = true ∧
    1000 * (p-1)^2 * totalPrice ds ≤ scale * p * c ∧
    1000 * (p-1) * ds.length ≤ 2000000

theorem small_charge {ps ds : List ℕ} {p c : ℕ} (hp : p.Prime) (hw : Works ps ds p c)
    (n : ℕ) :
    1000 * (p-1) * (used n p).card ≤ c * peak n + 2000000 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hw
  have h := (Nat.mul_le_mul_left (scale*p) (cover_count h1 h2 h3 n)).trans
    (combined_price (peak n) p hp.pos ds)
  have h' := Nat.mul_le_mul_left (1000*(p-1)) h
  have he := Nat.add_le_add (Nat.mul_le_mul_right (peak n) h4) (Nat.mul_le_mul_left (scale*p) h5)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < scale) hp.pos)
  calc
    _ = 1000*(p-1) * (scale * p * (used n p).card) := by ring
    _ ≤ _ := h'
    _ = (1000*(p-1)^2 * totalPrice ds) * peak n +
        scale*p * (1000*(p-1)*ds.length) := by ring
    _ ≤ _ := he
    _ = _ := by ring

end PrimeTrack

namespace PrimeTrack

def earlier13 : List ℕ := [3,5,7,11]
def groups13 : List ℕ := [35,55,77]
def earlier17 : List ℕ := [3,5,7,11,13]
def groups17 : List ℕ := [231,385,195,91,143]
def earlier23 : List ℕ := [3,5,7,11,13,17,19]
def groups23 : List ℕ :=
  [3003,5005,3927,6545,3315,1547,2431,4389,7315,3705,1729,2717,4845,2261,3553,4199]
def earlier29 : List ℕ := [3,5,7,11,13,17,19,23]
def groups29 : List ℕ :=
  [23205,12155,17017,21945,8645,13585,19019,11305,17765,24871,20995,29393,46189,8855,
   10465,16445,23023,13685,21505,30107,15249,25415,35581,55913,15295,14421,24035,33649,5681,7429]

set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem cert_small :
    ∀ p < 41, Nat.Prime p → 13 ≤ p →
      (p < 23 → Works earlier13 groups13 p 670 ∨ Works earlier17 groups17 p 670) ∧
      (23 ≤ p → Works earlier23 groups23 p 107 ∨ Works earlier29 groups29 p 107) := by
  unfold Works
  decide +kernel

theorem charge_small {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (hu : p < 41) (n : ℕ) :
    1000 * (p-1) * (used n p).card ≤ (if p < 23 then 670 else 107) * peak n + 2000000 := by
  have h := cert_small _ hu hp hl
  split
  · exact (h.1 (by assumption)).elim (fun a => small_charge hp a n) (fun a => small_charge hp a n)
  · exact (h.2 (by omega)).elim (fun a => small_charge hp a n) (fun a => small_charge hp a n)

end PrimeTrack

namespace PrimeTrack
theorem twice (n : ℕ) (h : 0 < n) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n :=
  Nat.exists_prime_lt_and_le_two_mul n h.ne'
end PrimeTrack

namespace PrimeTrack
open Finset

def lowerOdd (p : ℕ) := (range p).filter (fun q => Nat.Prime q ∧ 2 < q)
def blocks (p : ℕ) := 2^(lowerOdd p).card
def modulus (p : ℕ) := ∏ q ∈ lowerOdd p, q

theorem lower_mem {q p : ℕ} : q ∈ lowerOdd p ↔ q < p ∧ q.Prime ∧ 2 < q := by
  simp only [lowerOdd,mem_filter,mem_range]

theorem mod_pos (p : ℕ) : 0 < modulus p :=
  prod_pos fun _ h => (lower_mem.mp h).2.1.pos

theorem block_pos (p : ℕ) : 0 < blocks p := Nat.two_pow_pos _

theorem prev_odd {r p : ℕ} (hr : r.Prime) (hr2 : 2 < r) (h : r < p) :
    ∃ q, r ≤ q ∧ q < p ∧ q.Prime ∧ p ≤ 2*q ∧
      blocks p = 2 * blocks q ∧ modulus p = q * modulus q := by
  have hr' : r ∈ lowerOdd p := lower_mem.mpr ⟨h,hr,hr2⟩
  let q := (lowerOdd p).max' ⟨r,hr'⟩
  have hq : q ∈ lowerOdd p := max'_mem _ _
  have hmax (s : ℕ) (hs : s ∈ lowerOdd p) : s ≤ q := le_max' _ _ hs
  obtain ⟨hqp,pq,hq2⟩ := lower_mem.mp hq
  have eq : lowerOdd p = insert q (lowerOdd q) := by
    ext s
    rw [mem_insert]
    constructor
    · intro hs
      rcases (hmax s hs).eq_or_lt with he|hl
      · exact .inl he
      exact .inr (lower_mem.mpr ⟨hl,(lower_mem.mp hs).2⟩)
    rintro (rfl|hs)
    · exact hq
    obtain ⟨hl,ht⟩ := lower_mem.mp hs
    exact lower_mem.mpr ⟨hl.trans hqp,ht⟩
  have ne : q ∉ lowerOdd q := fun h => (lower_mem.mp h).1.false
  refine ⟨q,hmax _ hr',hqp,pq,?_,?_,?_⟩
  · obtain ⟨t,pt,ht,hu⟩ := twice q pq.pos
    by_contra! he
    exact ht.not_ge (hmax t (lower_mem.mpr ⟨hu.trans_lt he,pt,hq2.trans ht⟩))
  · rw [blocks,eq,card_insert_of_notMem ne,pow_succ',blocks]
  · rw [modulus,eq,prod_insert ne,modulus]

theorem small_selector {p : ℕ} (hp : p.Prime) : p ≤ 3 * blocks p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : 3 < p
    · obtain ⟨q,_,hl,hq,hu,hb,_⟩ := prev_odd Nat.prime_three (by decide) h
      have ho := ih q hl hq
      rw [hb]
      omega
    have := block_pos p
    omega

set_option maxRecDepth 3000 in
theorem seed41 : (12 * 41 * blocks 41)^2 ≤ modulus 41 := by decide +kernel

theorem strong_growth {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) :
    (12 * p * blocks p)^2 ≤ modulus p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases hl.eq_or_lt with he|he
    · subst p; exact seed41
    obtain ⟨q,hq,hs,hp',hu,hb,hm⟩ := prev_odd (by decide : Nat.Prime 41) (by decide) he
    have ho := ih q hs hp' hq
    calc
      _ ≤ (12*(2*q)*(2*blocks q))^2 := by
        rw [hb]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) _
      _ = 16*(12*q*blocks q)^2 := by ring
      _ ≤ q*modulus q := Nat.mul_le_mul (by omega) ho
      _ = _ := hm.symm

end PrimeTrack

namespace PrimeTrack
open Finset

def testBlocks (p b m : ℕ) : Finset ℕ :=
  (lowerOdd p).powerset.biUnion fun t =>
    if b * blocks p ≤ ∏ q ∈ t,q then slab (∏ q ∈ t,q) m else ∅

theorem test_size (p b m : ℕ) :
    b * (testBlocks p b m).card ≤ m := by
  let f := fun (t : Finset ℕ) =>
    if b * blocks p ≤ ∏ q ∈ t,q then slab (∏ q ∈ t,q) m else ∅
  have sub (t : Finset ℕ) : b * blocks p * (f t).card ≤ m := by
    unfold f
    split
    · rename_i h
      rw [sizeSlab]
      exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le _ _)
    simp
  have he : (testBlocks p b m).card ≤ ∑ t ∈ (lowerOdd p).powerset,(f t).card :=
    card_biUnion_le
  have h := Nat.mul_le_mul_left (b*blocks p) he
  rw [mul_sum] at h
  have hu := h.trans (sum_le_sum (fun t _ => sub t))
  rw [sum_const,smul_eq_mul,card_powerset] at hu
  rw [mul_comm b, mul_assoc] at hu
  exact Nat.le_of_mul_le_mul_left hu (block_pos p)

theorem test_hit {i n p b : ℕ} (hn : i ≤ n) (hp : p ≤ pick i)
    (h : (b * blocks p)^2 ≤ modulus p) :
    back i ∈ testBlocks p b (peak n) ∨ last i ∈ testBlocks p b (peak n) := by
  let s := lowerOdd p
  let l := s.filter (· ∣ back i)
  let r := s.filter (fun q => ¬ q ∣ back i)
  have prod : (∏ q ∈ l, q) * (∏ q ∈ r, q) = modulus p :=
    prod_filter_mul_prod_filter_not s (· ∣ back i) _
  have lt : l ⊆ lowerOdd p := filter_subset _ _
  have rt : r ⊆ lowerOdd p := filter_subset _ _
  have hl : (∏ q ∈ l, q) ∣ back i := prod_primes_dvd _
    (fun q hq => (lower_mem.mp (lt hq)).2.1.prime) (fun q hq => (mem_filter.mp hq).2)
  have hr : (∏ q ∈ r, q) ∣ last i := by
    apply prod_primes_dvd _ (fun q hq => (lower_mem.mp (rt hq)).2.1.prime)
    intro q hq
    obtain ⟨hqp,hq',_⟩ := lower_mem.mp (rt hq)
    exact (hq'.dvd_mul.mp (covered i q hq' (hqp.trans_le hp))).resolve_left (mem_filter.mp hq).2
  by_cases ha : b * blocks p ≤ ∏ q ∈ l,q
  · refine .inl (mem_biUnion.mpr ⟨l,mem_powerset.mpr lt,?_⟩)
    rw [if_pos ha]
    exact inSlab.mpr ⟨(pair_pos i).1,(hist_le (pair_hist i).1).trans (peak_mono hn),hl⟩
  have hb : b * blocks p ≤ ∏ q ∈ r,q := by
    by_contra! ht
    rw [←prod,pow_two] at h
    exact (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge ha) ht).not_ge h
  refine .inr (mem_biUnion.mpr ⟨r,mem_powerset.mpr rt,?_⟩)
  rw [if_pos hb]
  exact inSlab.mpr ⟨(pair_pos i).2,(hist_le (pair_hist i).2).trans (peak_mono hn),hr⟩

theorem large_charge {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) (n : ℕ) :
    12 * p * (used n p).card ≤ peak n := by
  refine (Nat.mul_le_mul_left (12*p) (charge_each _ ?_)).trans (test_size p (12*p) (peak n))
  intro i hi
  obtain ⟨hr,he⟩ := mem_filter.mp hi
  exact test_hit (mem_range.mp hr).le he.ge (strong_growth hp hl)

theorem charge_bound {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (n : ℕ) :
    1000 * (p-1) * (used n p).card ≤ (if p < 23 then 670 else 107) * peak n + 2000000 := by
  rcases lt_or_ge p 41 with h|h
  · exact charge_small hp hl h n
  rw [if_neg (by omega : ¬ p < 23)]
  have hu := large_charge hp h n
  rw [mul_assoc] at hu ⊢
  have hs := Nat.mul_le_mul_right (used n p).card (Nat.sub_le p 1)
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

theorem active_ne (n : ℕ) : (active n).Nonempty := ⟨2,active_mem.mpr (.inl rfl)⟩
noncomputable def topPrime (n : ℕ) := (active n).max' (active_ne n)
noncomputable def allLow (n : ℕ) := below (topPrime n)
noncomputable def wide (n : ℕ) := 2^(allLow n).card

theorem low_mem {q n : ℕ} : q ∈ allLow n ↔ q ≤ topPrime n ∧ q.Prime := by
  simp [allLow, below]

theorem active_le {q n : ℕ} (h : q ∈ active n) : q ≤ topPrime n := le_max' _ _ h

theorem err_wide (n : ℕ) : err n ≤ wide n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card (show active n ⊆ allLow n from
    fun _ h => low_mem.mpr ⟨active_le h,active_prime h⟩))

theorem blocks_wide {p n : ℕ} (h : p ∈ active n) : blocks p ≤ wide n := by
  have sub : lowerOdd p ⊆ allLow n := by
    intro q hq
    obtain ⟨hl,hq,_⟩ := lower_mem.mp hq
    exact low_mem.mpr ⟨hl.le.trans (active_le h),hq⟩
  exact Nat.pow_le_pow_right (by decide) (card_le_card sub)

theorem p_wide {p n : ℕ} (h : p ∈ active n) : p ≤ 3 * wide n :=
  (small_selector (active_prime h)).trans (Nat.mul_le_mul_left _ (blocks_wide h))

end PrimeTrack

namespace PrimeTrack
open Finset

noncomputable def allowance (n : ℕ) := n + 9 * wide n ^ 2 + 2002

theorem allowance_le (n : ℕ) : n+2002 ≤ allowance n := by unfold allowance; omega

theorem with_allowance {n p : ℕ} (ha : p ∈ active n) :
    weight n p + 2000 ≤ allowance n + (p-1)*(used n p).card := by
  have h := prefix_estimate n (active_prime ha)
  have hp := p_wide ha
  have he := Nat.mul_le_mul hp (err_wide n)
  rw [mul_assoc,←pow_two] at he
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) (wide n)
  unfold allowance
  omega

theorem small_peak {n p : ℕ} (ha : p ∈ active n) (hl : p < 13) :
    8 * weight n p ≤ 33 * allowance n := by
  have hc := count_pairs n p
  have hs := with_allowance ha
  have hu := allowance_le n
  have h : ∀ q < 13, Nat.Prime q → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
  unfold weight at hs ⊢
  rcases h p hl (active_prime ha) with rfl|rfl|rfl|rfl|rfl <;> omega

theorem large_peak {n p : ℕ} (ha : p ∈ active n) (hl : 13 ≤ p) :
    1000 * weight n p ≤ 1000 * allowance n + (if p < 23 then 670 else 107) * peak n := by
  have h := charge_bound (active_prime ha) hl n
  rw [mul_assoc] at h
  have hs := with_allowance ha
  omega

theorem control_peak (n : ℕ) : 8 * peak n ≤ 33 * allowance n := by
  obtain ⟨p,ha,_,hw⟩ := peak_selector n
  rcases lt_or_ge p 13 with hl|hl
  · rw [←hw]
    exact small_peak ha hl
  have hs := large_peak ha hl
  rw [hw] at hs
  split at hs <;> omega

theorem control_large {n p : ℕ} (ha : p ∈ active n) (hl : 23 ≤ p) :
    1000 * weight n p ≤ 1442 * allowance n := by
  have h := large_peak ha (by omega)
  rw [if_neg (not_lt.mpr hl)] at h
  have := control_peak n
  omega

end PrimeTrack

namespace PrimeTrack
open Finset

def obstruct (d m : ℕ) (s : Finset ℕ) := net s (Nat.lcm d) (fun _ => m)
def rough (d m : ℕ) (s : Finset ℕ) := slab d m \ obstruct d m s

theorem obstruct_sub (d m : ℕ) (s : Finset ℕ) : obstruct d m s ⊆ slab d m := by
  intro x hx
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hp,hle,hd⟩ := inSlab.mp hx
  exact inSlab.mpr ⟨hp,hle,(Nat.lcm_dvd_iff.mp hd).1⟩

theorem rough_mem {d m x : ℕ} {s : Finset ℕ} :
    x ∈ rough d m s ↔ x ∈ slab d m ∧ ∀ q ∈ s, ¬ q ∣ x := by
  rw [rough,mem_sdiff]
  refine and_congr_right fun hx => ?_
  obtain ⟨hp,hle,hd⟩ := inSlab.mp hx
  constructor
  · intro h q hq h'
    exact h (mem_biUnion.mpr ⟨q,hq,inSlab.mpr ⟨hp,hle,Nat.lcm_dvd hd h'⟩⟩)
  intro h he
  obtain ⟨q,hq,hx'⟩ := mem_biUnion.mp he
  exact h q hq (Nat.lcm_dvd_iff.mp (inSlab.mp hx').2.2).2

theorem sieve_one {p d m : ℕ} {s : Finset ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    (hs : ∀ q ∈ s, q.Prime) (hne : p ∉ s) :
    (rough d m s).card ≤ 2 * (rough d m (insert p s)).card + 2*2^s.card := by
  let A := slab d m
  let B := obstruct d m s
  let G := rough d m s
  have eq : rough d m (insert p s) = G \ marked p G := by
    ext x
    simp only [G,rough_mem,mem_sdiff,marked,mem_filter,mem_insert]
    simp only [forall_eq_or_imp]
    tauto
  have e1 : G.card + B.card = A.card := card_sdiff_add_card_eq_card (obstruct_sub _ _ _)
  have e2 : (marked p G).card + (marked p B).card = (marked p A).card := by
    have e : marked p G = marked p A \ marked p B := by
      ext x
      simp only [G,rough,A,B,marked,mem_filter,mem_sdiff]
      tauto
    rw [e]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ (obstruct_sub _ _ _))
  have e3 : (rough d m (insert p s)).card + (marked p G).card = G.card := by
    rw [eq]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have e4 := (uniform hp s (Nat.lcm d) (fun _ => m) (by
    intro q hq
    exact miss_lcm hp hd (fun he =>
      hne (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp he).symm ▸ hq)))).1
  change B.card + p ≤ p * (marked p B).card + p * 2^s.card at e4
  have e5 : p * (marked p A).card ≤ A.card := (one_slab hp hd m).2
  have e6 := congrArg (p * ·) e2
  rw [mul_add] at e6
  have he : (marked p G).card ≤ 2^s.card + G.card/2 := by
    by_contra! h
    have hlo : 2^s.card < (marked p G).card := by omega
    have hh := Nat.mul_le_mul_right ((marked p G).card-2^s.card) hp.two_le
    rw [Nat.mul_sub p] at hh
    omega
  change G.card ≤ _
  omega

theorem sieve_bound (d m : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ ¬ q ∣ d) :
    m/d ≤ 2^s.card * (rough d m s).card + 4^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [rough,obstruct,net,sizeSlab]
  | @insert p s hn ih =>
    obtain ⟨hp,hd⟩ := hs p (mem_insert_self _ _)
    have hu (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have h := Nat.mul_le_mul_left (2^s.card) (sieve_one (m:=m) hp hd (fun q h => (hu q h).1) hn)
    rw [card_insert_of_notMem hn,pow_succ,pow_succ]
    apply (ih hu).trans
    apply le_trans (Nat.add_le_add_right h _)
    rw [show (4:ℕ)^s.card=(2^s.card)^2 by rw [Nat.pow_right_comm]]
    rw [mul_add,←mul_assoc,←mul_assoc]
    have he : 2^s.card * 2 * 2^s.card = (2^s.card)^2 * 2 := by ring
    rw [he]
    omega

end PrimeTrack

namespace PrimeTrack
open Finset

noncomputable def highTimes (n p : ℕ) := (range n).filter fun i => p ≤ pick i

theorem many_previous (n p b : ℕ) (h : (b * blocks p)^2 ≤ modulus p) :
    b * (highTimes n p).card ≤ 2 * peak n := by
  let s := testBlocks p b (peak n)
  let t (f : ℕ → ℕ) := (range n).filter fun i => f i ∈ s
  have ht (f : ℕ → ℕ) (hf : Function.Injective f) : (t f).card ≤ s.card :=
    card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) hf.injOn
  have he : highTimes n p ⊆ t back ∪ t last := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rcases test_hit (mem_range.mp hi).le hp h with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,hh⟩)
  have hu := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ht _ back_inj) (ht _ last_inj)))
  have hv := Nat.mul_le_mul_left b hu
  have hw : b*s.card ≤ peak n := test_size _ _ _
  rw [mul_add] at hv
  omega

theorem smaller {q p : ℕ} (h : 2 < p) :
    q ∈ insert 2 (lowerOdd p) ↔ q.Prime ∧ q < p := by
  rw [mem_insert, lower_mem]
  constructor
  · rintro (rfl|⟨h,hq,_⟩)
    · exact ⟨Nat.prime_two,h⟩
    exact ⟨hq,h⟩
  rintro ⟨hq,h⟩
  exact (hq.two_le.eq_or_lt).elim (fun he => .inl he.symm) (fun hh => .inr ⟨h,hq,hh⟩)

theorem rough_selected (n : ℕ) {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    rough p (cap n p) (insert 2 (lowerOdd p)) ⊆ (highTimes n p).image nextVal := by
  intro x hx
  obtain ⟨hm,he⟩ := rough_mem.mp hx
  obtain ⟨hx,hl,hd⟩ := inSlab.mp hm
  have hpx := Nat.le_of_dvd hx hd
  rcases hist_form.mp (hist_mem.mpr (band n p x hp hx hd hl)) with h1|h2|⟨i,hi,rfl⟩
  · omega
  · omega
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,rfl⟩
  exact le_of_not_gt fun he' => he _ ((smaller h).mpr ⟨(pick_spec i).1,he'⟩) (spec i).2.1

theorem partial_sieve (n : ℕ) {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    cap n p ≤ 2*p*blocks p*(highTimes n p).card + 4*p*blocks p^2 := by
  let s := insert 2 (lowerOdd p)
  have hs (q : ℕ) (hq : q ∈ s) : q.Prime ∧ ¬ q ∣ p := by
    obtain ⟨pq,hl⟩ := (smaller h).mp hq
    exact ⟨pq,(Nat.prime_dvd_prime_iff_eq pq hp).not.mpr hl.ne⟩
  have hu := sieve_bound p (cap n p) s hs
  have hv := (card_le_card (rough_selected n hp h)).trans card_image_le
  have hb : 2^s.card = 2 * blocks p := by
    have h2 : 2 ∉ lowerOdd p := fun he => (lower_mem.mp he).2.2.false
    rw [show s=insert 2 (lowerOdd p) from rfl,card_insert_of_notMem h2,pow_succ',blocks]
  have hc : 4^s.card = 4 * blocks p^2 := by
    rw [show 4^s.card=(2^s.card)^2 by rw [Nat.pow_right_comm],hb,mul_pow];rfl
  have hd : p ∣ cap n p := by
    rcases cap_origin n p with he|he
    · rw [he];exact dvd_zero _
    exact he.2
  rw [hb,hc] at hu
  have he := Nat.mul_le_mul_left p (hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _))
  rw [Nat.mul_div_cancel' hd] at he
  exact he.trans (le_of_eq (by ring))

end PrimeTrack

namespace PrimeTrack
open Finset

theorem next_inj : Function.Injective nextVal := by
  intro i j he
  have ht := inj (by omega : 1 ≤ i+3) (by omega : 1 ≤ j+3)
    ((val_eq i).trans (he.trans (val_eq j).symm))
  omega

theorem used_cut (n p : ℕ) : p * (used n p).card ≤ cap n p := by
  have hs : (used n p).image nextVal ⊆ slab p (cap n p) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    subst p
    exact inSlab.mpr ⟨(spec i).1,cap_seen (mem_range.mp hr),(spec i).2.1⟩
  have h := card_le_card hs
  rw [card_image_of_injective _ next_inj,sizeSlab] at h
  exact (Nat.mul_le_mul_left _ h).trans (Nat.mul_div_le _ _)

end PrimeTrack

/- Replaying the finite prefix -/

namespace PrimeTrack
open OMA.S_oeis_a363594

def AfterPair (q : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k+1)) ∧ b (k+2) = 2*q

/-- Only selector 2 could have supplied 2v. -/
theorem via_cap {n v : ℕ} (hv : 1 < v) (hs : 2*v ≤ cap n 2)
    (hb : ∀ p : ℕ, p.Prime → p ∣ v → p ≠ 2 → cap n p < 2*v) : AfterPair v := by
  have hn := band n 2 (2*v) Nat.prime_two (by omega) (dvd_mul_right 2 v) hs
  obtain ⟨i,hit,hi⟩ := ((hist_form.mp (hist_mem.mpr hn)).resolve_left (by omega)).resolve_left (by omega)
  have hd := (spec i).2.1
  rw [← hi] at hd
  have hu := (pick_spec i).1
  have he : pick i = 2 := by
    rcases hu.dvd_mul.mp hd with he|he
    · exact (Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp he
    by_contra hh
    exact (hb _ hu he hh).not_ge (hi.le.trans (cap_seen hit))
  exact ⟨i+1,by omega,((odd_exact i).mp he).1,((odd_exact i).mp he).2,(val_eq i).trans hi.symm⟩

theorem factors {p q v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hv : v=q ∨ v=2*q) (hd : p ∣ v) (hn : p ≠ 2) : p = q := by
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  rcases hv with rfl|rfl
  · exact hd
  exact (hp.dvd_mul.mp hd).resolve_left (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

namespace Replay

abbrev Tape := List (ℕ × ℕ)

structure Snap where
  a : ℕ
  b : ℕ
  book : Tape

def readCap (p : ℕ) : Tape → ℕ
  | [] => 0
  | h::t => if p == h.1 then h.2 else readCap p t

def setCap (p c : ℕ) : Tape → Tape
  | [] => [(p,c)]
  | h::t => if p == h.1 then (p,c)::t else h::setCap p c t

def seen (x : ℕ) : Tape → Bool
  | [] => false
  | h::t => (decide (x ≤ h.2) && x % h.1 == 0) || seen x t

def choose (z : ℕ) (u : Tape) : List ℕ → ℕ
  | [] => 0
  | p::ps => if z % p == 0 then
      choose z u ps
    else p

def fresh (p : ℕ) (u : Tape) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, y => if seen y u then fresh p u k (y+p) else y

def primes : List ℕ := [2,3,5,7,11,13,17,19,23]

def start : Snap := ⟨1,2,[(2,2)]⟩

def hop (s : Snap) : Snap :=
  let p := choose (s.a * s.b) s.book primes
  let y := fresh p s.book 36 (readCap p s.book+p)
  if p == 0 || y == 0 then ⟨0,0,[]⟩ else ⟨s.b,y,setCap p y s.book⟩

def run : ℕ → Snap → Snap
  | 0, s => s
  | k+1, s => run k (hop s)

def agrees (s t : Snap) : Bool :=
  (s.a == t.a && s.b == t.b && s.book == t.book) && t.a != 0

def Faithful (n : ℕ) (u : Tape) : Prop :=
  (∀ p c, (p,c) ∈ u → Nat.Prime p ∧ c ≤ cap n p) ∧
  (∀ p, readCap p u = cap n p)

def At (n : ℕ) (s : Snap) : Prop :=
  s.a=back n ∧ s.b=last n ∧ Faithful n s.book

theorem start_ok : At 0 start := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro p c h
    simp [start] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨Nat.prime_two,by rw [cap]; simp⟩
  intro p
  rw [cap]
  simp [start,readCap,beq_iff_eq]

theorem readCap_ok {n p : ℕ} {u : Tape} (h : Faithful n u) :
    readCap p u = cap n p := h.2 p

theorem readCap_mem (u : Tape) (p : ℕ) (h : 0 < readCap p u) :
    (p,readCap p u) ∈ u := by
  induction u with
  | nil => simp [readCap] at h
  | cons a t ih =>
    obtain ⟨q,c⟩ := a
    rw [readCap] at h ⊢
    split at h
    · rename_i he
      rw [if_pos he]
      simp only [beq_iff_eq] at he
      subst q
      exact List.mem_cons_self
    rename_i he
    rw [if_neg he]
    exact List.mem_cons_of_mem _ (ih h)

theorem readCap_set (v : Tape) (p c q : ℕ) :
    readCap q (setCap p c v) = if q=p then c else readCap q v := by
  induction v with
  | nil => simp [setCap,readCap,beq_iff_eq]
  | cons a v ih =>
    obtain ⟨r,t⟩ := a
    by_cases h : p=r
    · subst r
      simp [setCap,readCap,beq_iff_eq]
      split <;> simp_all
    by_cases he : q=r
    · subst r
      simp [setCap,readCap,beq_iff_eq,h,Ne.symm h]
    simp [setCap,readCap,beq_iff_eq,h,he,ih]

theorem cap_update {n p c : ℕ} {u : Tape} (h : Faithful n u) (hp : p = pick n)
    (hc : c = nextVal n) : Faithful (n+1) (setCap p c u) := by
  have part (v : Tape) (q b : ℕ) (hx : (q,b) ∈ setCap p c v) :
      (q=p ∧ b=c) ∨ (q,b) ∈ v := by
    induction v with
    | nil => simp only [setCap,List.mem_singleton,Prod.mk.injEq] at hx; exact .inl hx
    | cons a t ih =>
      rw [setCap] at hx
      split at hx
      · rcases List.mem_cons.mp hx with he|he
        · exact .inl (Prod.mk.inj he)
        exact .inr (List.mem_cons_of_mem _ he)
      rcases List.mem_cons.mp hx with he|he
      · exact .inr (List.mem_cons.mpr (.inl he))
      exact (ih he).imp_right (List.mem_cons_of_mem _)
  constructor
  · intro q b hx
    rcases part u q b hx with ⟨rfl,rfl⟩|hold
    · subst q b
      exact ⟨(pick_spec n).1,by rw [cap]; simp⟩
    have ht := h.1 q b hold
    exact ⟨ht.1,le_trans ht.2 (cap_step _ _)⟩
  intro q
  rw [readCap_set,h.2,cap,hp,hc]

theorem seen_ok {n x : ℕ} {u : Tape} (h : Faithful n u) (hx : 1 < x) :
    seen x u = true ↔ x ∈ st n := by
  have aux (v : Tape) : seen x v = true ↔
      ∃ p c, (p,c) ∈ v ∧ x ≤ c ∧ p ∣ x := by
    induction v with
    | nil => simp [seen]
    | cons e v ih =>
      obtain ⟨p,c⟩ := e
      simp only [seen,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        ih,List.mem_cons,Prod.mk.injEq]
      constructor
      · rintro (⟨hl,hm⟩|⟨q,b,hh,hl,hm⟩)
        · exact ⟨p,c,.inl ⟨rfl,rfl⟩,hl,Nat.dvd_of_mod_eq_zero hm⟩
        exact ⟨q,b,.inr hh,hl,hm⟩
      rintro ⟨q,b,hq,hl,hm⟩
      rcases hq with ⟨rfl,rfl⟩|hq
      · exact .inl ⟨hl,Nat.mod_eq_zero_of_dvd hm⟩
      exact .inr ⟨q,b,hq,hl,hm⟩
  rw [aux]
  constructor
  · rintro ⟨p,c,hm,hl,hd⟩
    obtain ⟨hp,hc⟩ := h.1 _ _ hm
    exact band n p x hp (by omega) hd (le_trans hl hc)
  intro hm
  obtain ⟨_,p,hp,hd,hc⟩ := ((compressed n x).mp hm).resolve_left (by omega)
  rw [←h.2 p] at hc
  exact ⟨p,_,readCap_mem u p (by omega),hc,hd⟩

theorem cap_dvd (n p : ℕ) : p ∣ cap n p := by
  induction n with
  | zero => rw [cap];split <;> simp_all
  | succ n ih =>
    rw [cap]
    split
    · subst p;exact (spec n).2.1
    exact ih

theorem pList : primes.Pairwise (· < ·) ∧
    (∀ p ∈ primes, Nat.Prime p ∧ p ≤ 23) ∧
    ∀ p ≤ 23, Nat.Prime p → p ∈ primes := by decide +kernel

theorem find_prop (z : ℕ) (u : Tape) (l : List ℕ) (hl : l.Pairwise (· < ·))
    (hc : choose z u l ≠ 0) :
    let p := choose z u l
    p ∈ l ∧ ¬ p ∣ z ∧ ∀ r ∈ l, r < p → r ∣ z := by
  induction l with
  | nil => exact (hc rfl).elim
  | cons q l ih =>
    obtain ⟨lo,ht⟩ := List.pairwise_cons.mp hl
    rw [choose] at hc ⊢
    by_cases hz : z%q = 0
    · simp only [beq_iff_eq,if_pos hz] at hc ⊢
      obtain ⟨hm,hd,hh⟩ := ih ht hc
      refine ⟨List.mem_cons_of_mem _ hm,hd,?_⟩
      intro r hr h
      rcases List.mem_cons.mp hr with rfl|hr
      · exact Nat.dvd_of_mod_eq_zero hz
      exact hh r hr h
    simp only [beq_iff_eq,if_neg hz]
    refine ⟨List.mem_cons_self,fun h => hz (Nat.mod_eq_zero_of_dvd h),?_⟩
    intro r hr h
    rcases List.mem_cons.mp hr with rfl|hr
    · omega
    have := lo r hr
    omega

theorem choose_ok {n : ℕ} {s : Snap} (hs : At n s)
    (hc : choose (s.a*s.b) s.book primes ≠ 0) :
    choose (s.a*s.b) s.book primes = pick n := by
  let p := choose (s.a*s.b) s.book primes
  obtain ⟨hm,hd,hsmall⟩ := find_prop _ _ _ pList.1 hc
  obtain ⟨hp,hl⟩ := pList.2.1 _ hm
  have eq : p=pick n := by
    apply Nat.le_antisymm
    · by_contra! h
      have ha := hsmall _ (pList.2.2 _ (le_trans (le_of_lt h) hl) (pick_spec n).1) h
      rw [hs.1,hs.2.1] at ha
      exact (pick_spec n).2 ha
    · apply Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ back n * last n})
      exact ⟨hp,by rw [←hs.1,←hs.2.1]; exact hd⟩
  exact eq

theorem fresh_search {n : ℕ} {u : Tape} (hs : Faithful n u) (k x : ℕ)
    (hd : pick n ∣ x) (hl : x < nextVal n)
    (hf : fresh (pick n) u k (x+pick n) ≠ 0) :
    fresh (pick n) u k (x+pick n) = nextVal n := by
  induction k generalizing x with
  | zero => exact (hf rfl).elim
  | succ k ih =>
    have hp := (pick_spec n).1.two_le
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub (spec n).2.1 hd)
    have hd' := Nat.dvd_add hd (dvd_refl (pick n))
    rw [fresh] at hf ⊢
    by_cases e : x+pick n = nextVal n
    · have he : seen (x+pick n) u ≠ true :=
        fun ht => (spec n).2.2 (e ▸ (seen_ok hs (by omega : 1 < x+pick n)).mp ht)
      rw [if_neg he,e]
    have he := (seen_ok hs (by omega : 1 < x+pick n)).mpr
      (pref n _ (by omega) hd' (by omega))
    rw [if_pos he] at hf ⊢
    exact ih _ hd' (by omega) hf

theorem fresh_ok {n : ℕ} {u : Tape} (hs : Faithful n u) (k : ℕ)
    (hf : fresh (pick n) u k (readCap (pick n) u + pick n) ≠ 0) :
    fresh (pick n) u k (readCap (pick n) u + pick n) = nextVal n := by
  rw [hs.2] at hf ⊢
  exact fresh_search hs k _ (cap_dvd n _) (advance n) hf

theorem hop_ok {n : ℕ} {s : Snap} (hs : At n s) (h : (hop s).a ≠ 0) :
    At (n+1) (hop s) := by
  unfold hop at h ⊢
  simp only at h ⊢
  split at h
  · exact (h rfl).elim
  rename_i he
  rw [if_neg he]
  simp only [Bool.or_eq_true,beq_iff_eq,not_or] at he
  have hp := choose_ok hs he.1
  rw [hp] at he ⊢
  have hy := fresh_ok hs.2.2 36 he.2
  refine ⟨?_,?_,?_⟩
  · rw [back_step]
    exact hs.2.1
  · rw [last_step]
    exact hy
  exact cap_update hs.2.2 rfl hy

theorem fail (k : ℕ) : (run k ⟨0,0,[]⟩).a=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run]
    exact ih

theorem hop_fail {s : Snap} (h : (hop s).a=0) (hb : s.b ≠ 0) :
    hop s = ⟨0,0,[]⟩ := by
  unfold hop at h ⊢
  simp only at h ⊢
  split
  · rfl
  rename_i ht
  rw [if_neg ht] at h
  exact (hb h).elim

theorem safe_run {n : ℕ} {s : Snap} (hs : At n s) (k : ℕ)
    (h : (run k s).a ≠ 0) : At (n+k) (run k s) := by
  induction k generalizing n s with
  | zero => exact hs
  | succ k ih =>
    rw [run] at h ⊢
    have hb : s.b ≠ 0 := hs.2.1.symm ▸ Nat.ne_of_gt (pair_pos n).2
    have hh : (hop s).a ≠ 0 := by
      intro he
      rw [hop_fail he hb] at h
      exact h (fail k)
    rw [show n+k.succ=n+1+k by omega]
    exact ih (hop_ok hs hh) h

theorem jump {n k : ℕ} {s t : Snap}
    (h : At n s) (hc : agrees (run k s) t = true) : At (n+k) t := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨ha,hb⟩,hu⟩,hz⟩
  have e : run k s = t := by
    cases h1 : run k s
    cases t
    simp_all
  rw [←e]
  exact safe_run h k (by rwa [e])

theorem from_book {n q v : ℕ} {s : Snap} (h : At n s) (hq : q.Prime)
    (hv : v=q ∨ v=2*q) (hc : 2*v ≤ readCap 2 s.book) (hb : readCap q s.book < 2*v) :
    AfterPair v := by
  have := hq.two_le
  apply via_cap (n:=n) (by omega) ((h.2.2.2 2) ▸ hc)
  intro p hp hd hn
  rw [factors hp hq hv hd hn]
  exact (h.2.2.2 q) ▸ hb

end Replay
end PrimeTrack

/- Checkpoints through 82000 updates -/
namespace PrimeTrack.Replay

def z68 : Snap := ⟨112,115,[(2,58),(3,69),(5,115),(7,112),(11,110),(13,13)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h68 : At 68 z68 :=
  jump (k:=68) start_ok (by decide +kernel)

def z345 : Snap := ⟨546,17,[(2,254),(3,384),(5,550),(7,546),(11,517),(13,338),(17,17)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h345 : At 345 z345 :=
  jump (k:=277) h68 (by decide +kernel)

def z1545 : Snap := ⟨2485,2497,[(2,1132),(3,1662),(5,2485),(7,2478),(11,2497),(13,1261),(17,391)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h1545 : At 1545 z1545 :=
  jump (k:=1200) h345 (by decide +kernel)

def z2745 : Snap := ⟨2976,4382,[(2,2042),(3,2976),(5,4370),(7,4382),(11,4367),(13,2353),(17,731)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h2745 : At 2745 z2745 :=
  jump (k:=1200) h1545 (by decide +kernel)

def z3945 : Snap := ⟨2906,4278,[(2,2906),(3,4278),(5,6290),(7,6300),(11,6259),(13,3497),(17,1241),(19,19)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h3945 : At 3945 z3945 :=
  jump (k:=1200) h2745 (by decide +kernel)

def z5145 : Snap := ⟨8180,8183,[(2,3826),(3,5598),(5,8180),(7,8183),(11,8118),(13,4537),(17,1717),(19,361)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h5145 : At 5145 z5145 :=
  jump (k:=1200) h3945 (by decide +kernel)

def z6345 : Snap := ⟨10080,10043,[(2,4738),(3,6894),(5,10065),(7,10080),(11,10043),(13,5668),(17,2533),(19,361)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h6345 : At 6345 z6345 :=
  jump (k:=1200) h5145 (by decide +kernel)

def z7545 : Snap := ⟨11960,8202,[(2,5618),(3,8202),(5,11960),(7,11970),(11,11946),(13,6838),(17,3077),(19,361)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h7545 : At 7545 z7545 :=
  jump (k:=1200) h6345 (by decide +kernel)

def z8745 : Snap := ⟨6472,13880,[(2,6472),(3,9552),(5,13880),(7,13881),(11,13860),(13,7787),(17,3383),(19,361)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h8745 : At 8745 z8745 :=
  jump (k:=1200) h7545 (by decide +kernel)

def z9945 : Snap := ⟨15810,15827,[(2,7324),(3,10863),(5,15810),(7,15827),(11,15752),(13,8801),(17,3893),(19,361)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h9945 : At 9945 z9945 :=
  jump (k:=1200) h8745 (by decide +kernel)

def z11145 : Snap := ⟨8224,17710,[(2,8224),(3,12183),(5,17710),(7,17703),(11,17666),(13,9932),(17,4471),(19,437)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h11145 : At 11145 z11145 :=
  jump (k:=1200) h9945 (by decide +kernel)

def z12345 : Snap := ⟨13491,19593,[(2,9122),(3,13491),(5,19575),(7,19593),(11,19580),(13,11063),(17,4981),(19,551)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h12345 : At 12345 z12345 :=
  jump (k:=1200) h11145 (by decide +kernel)

def z13545 : Snap := ⟨21476,14823,[(2,10042),(3,14823),(5,21470),(7,21476),(11,21461),(13,11986),(17,5627),(19,551)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h13545 : At 13545 z13545 :=
  jump (k:=1200) h12345 (by decide +kernel)

def z14745 : Snap := ⟨23375,10916,[(2,10916),(3,16143),(5,23375),(7,23394),(11,23353),(13,13091),(17,6103),(19,589)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h14745 : At 14745 z14745 :=
  jump (k:=1200) h13545 (by decide +kernel)

def z15945 : Snap := ⟨25305,25300,[(2,11762),(3,17442),(5,25295),(7,25305),(11,25300),(13,14183),(17,6511),(19,703)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h15945 : At 15945 z15945 :=
  jump (k:=1200) h14745 (by decide +kernel)

def z17145 : Snap := ⟨15353,27245,[(2,12604),(3,18717),(5,27245),(7,27258),(11,27159),(13,15353),(17,7123),(19,893)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h17145 : At 17145 z17145 :=
  jump (k:=1200) h15945 (by decide +kernel)

def z18345 : Snap := ⟨29145,13456,[(2,13456),(3,20022),(5,29145),(7,29148),(11,29139),(13,16484),(17,7769),(19,893)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h18345 : At 18345 z18345 :=
  jump (k:=1200) h17145 (by decide +kernel)

def z19545 : Snap := ⟨31024,31035,[(2,14348),(3,21342),(5,31035),(7,31024),(11,31009),(13,17576),(17,8483),(19,1121)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h19545 : At 19545 z19545 :=
  jump (k:=1200) h18345 (by decide +kernel)

def z20745 : Snap := ⟨32945,32949,[(2,15226),(3,22662),(5,32945),(7,32949),(11,32868),(13,18551),(17,9299),(19,1121)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h20745 : At 20745 z20745 :=
  jump (k:=1200) h19545 (by decide +kernel)

def z21945 : Snap := ⟨16168,34825,[(2,16168),(3,23964),(5,34815),(7,34825),(11,34793),(13,19669),(17,9979),(19,1121)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h21945 : At 21945 z21945 :=
  jump (k:=1200) h20745 (by decide +kernel)

def z23145 : Snap := ⟨25293,36743,[(2,17002),(3,25293),(5,36730),(7,36743),(11,36707),(13,20852),(17,10217),(19,1159)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h23145 : At 23145 z23145 :=
  jump (k:=1200) h21945 (by decide +kernel)

def z24345 : Snap := ⟨26577,38626,[(2,17918),(3,26577),(5,38620),(7,38626),(11,38566),(13,22126),(17,10693),(19,1349)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h24345 : At 24345 z24345 :=
  jump (k:=1200) h23145 (by decide +kernel)

def z25545 : Snap := ⟨27891,40510,[(2,18838),(3,27891),(5,40510),(7,40516),(11,40513),(13,23036),(17,11101),(19,1387)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h25545 : At 25545 z25545 :=
  jump (k:=1200) h24345 (by decide +kernel)

def z26745 : Snap := ⟨42410,29202,[(2,19736),(3,29202),(5,42410),(7,42420),(11,42317),(13,24232),(17,11509),(19,1501)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h26745 : At 26745 z26745 :=
  jump (k:=1200) h25545 (by decide +kernel)

def z27945 : Snap := ⟨44300,44317,[(2,20626),(3,30528),(5,44300),(7,44317),(11,44264),(13,25324),(17,11917),(19,1501)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h27945 : At 27945 z27945 :=
  jump (k:=1200) h26745 (by decide +kernel)

def z29145 : Snap := ⟨21566,31833,[(2,21566),(3,31833),(5,46200),(7,46193),(11,46101),(13,26377),(17,12461),(19,1501)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h29145 : At 29145 z29145 :=
  jump (k:=1200) h27945 (by decide +kernel)

def z30345 : Snap := ⟨48100,33141,[(2,22432),(3,33141),(5,48100),(7,48090),(11,48081),(13,27586),(17,12869),(19,1577)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h30345 : At 30345 z30345 :=
  jump (k:=1200) h29145 (by decide +kernel)

def z31545 : Snap := ⟨50006,50029,[(2,23266),(3,34446),(5,50010),(7,50029),(11,50006),(13,28639),(17,13549),(19,1843)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h31545 : At 31545 z31545 :=
  jump (k:=1200) h30345 (by decide +kernel)

def z32745 : Snap := ⟨51942,51935,[(2,24118),(3,35781),(5,51935),(7,51954),(11,51942),(13,29471),(17,13957),(19,1957)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h32745 : At 32745 z32745 :=
  jump (k:=1200) h31545 (by decide +kernel)

def z33945 : Snap := ⟨53865,25016,[(2,25016),(3,37089),(5,53855),(7,53865),(11,53856),(13,30472),(17,14093),(19,2071)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h33945 : At 33945 z33945 :=
  jump (k:=1200) h32745 (by decide +kernel)

def z35145 : Snap := ⟨55762,38421,[(2,25892),(3,38421),(5,55760),(7,55762),(11,55737),(13,31421),(17,14671),(19,2071)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h35145 : At 35145 z35145 :=
  jump (k:=1200) h33945 (by decide +kernel)

def z36345 : Snap := ⟨57650,57666,[(2,26834),(3,39714),(5,57650),(7,57666),(11,57607),(13,32383),(17,15487),(19,2071)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h36345 : At 36345 z36345 :=
  jump (k:=1200) h35145 (by decide +kernel)

def z37545 : Snap := ⟨59577,59532,[(2,27682),(3,41022),(5,59560),(7,59577),(11,59532),(13,33592),(17,16031),(19,2071)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h37545 : At 37545 z37545 :=
  jump (k:=1200) h36345 (by decide +kernel)

def z38745 : Snap := ⟨61480,61488,[(2,28564),(3,42354),(5,61480),(7,61488),(11,61347),(13,34541),(17,16711),(19,2413)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h38745 : At 38745 z38745 :=
  jump (k:=1200) h37545 (by decide +kernel)

def z39945 : Snap := ⟨29444,43671,[(2,29444),(3,43671),(5,63360),(7,63357),(11,63283),(13,35867),(17,17153),(19,2489)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h39945 : At 39945 z39945 :=
  jump (k:=1200) h38745 (by decide +kernel)

def z41000 : Snap := ⟨30188,44817,[(2,30188),(3,44817),(5,65045),(7,65051),(11,64999),(13,36881),(17,17357),(19,2489)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h41000 : At 41000 z41000 :=
  jump (k:=1055) h39945 (by decide +kernel)

def z42200 : Snap := ⟨66960,66962,[(2,31082),(3,46104),(5,66960),(7,66962),(11,66946),(13,37817),(17,18071),(19,2489)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h42200 : At 42200 z42200 :=
  jump (k:=1200) h41000 (by decide +kernel)

def z43400 : Snap := ⟨32014,68860,[(2,32014),(3,47403),(5,68860),(7,68838),(11,68772),(13,39052),(17,18547),(19,2489)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h43400 : At 43400 z43400 :=
  jump (k:=1200) h42200 (by decide +kernel)

def z44600 : Snap := ⟨70763,48702,[(2,32902),(3,48702),(5,70755),(7,70763),(11,70664),(13,40144),(17,18989),(19,2603)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h44600 : At 44600 z44600 :=
  jump (k:=1200) h43400 (by decide +kernel)

def z45800 : Snap := ⟨72688,49992,[(2,33752),(3,49992),(5,72685),(7,72688),(11,72666),(13,41171),(17,19567),(19,2603)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h45800 : At 45800 z45800 :=
  jump (k:=1200) h44600 (by decide +kernel)

def z47000 : Snap := ⟨74606,51288,[(2,34624),(3,51288),(5,74590),(7,74606),(11,74547),(13,42367),(17,20213),(19,2641)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h47000 : At 47000 z47000 :=
  jump (k:=1200) h45800 (by decide +kernel)

def z48200 : Snap := ⟨52611,76535,[(2,35428),(3,52611),(5,76535),(7,76545),(11,76549),(13,43342),(17,20519),(19,2641)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h48200 : At 48200 z48200 :=
  jump (k:=1200) h47000 (by decide +kernel)

def z49400 : Snap := ⟨78430,53916,[(2,36352),(3,53916),(5,78420),(7,78421),(11,78430),(13,44434),(17,21097),(19,2641),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h49400 : At 49400 z49400 :=
  jump (k:=1200) h48200 (by decide +kernel)

def z50600 : Snap := ⟨45539,80330,[(2,37256),(3,55212),(5,80330),(7,80325),(11,80322),(13,45539),(17,21607),(19,2869),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h50600 : At 50600 z50600 :=
  jump (k:=1200) h49400 (by decide +kernel)

def z51800 : Snap := ⟨82205,82222,[(2,38156),(3,56538),(5,82205),(7,82222),(11,82126),(13,46748),(17,21947),(19,2983),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h51800 : At 51800 z51800 :=
  jump (k:=1200) h50600 (by decide +kernel)

def z53000 : Snap := ⟨84106,84110,[(2,39044),(3,57837),(5,84110),(7,84126),(11,84106),(13,47827),(17,22219),(19,2983),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h53000 : At 53000 z53000 :=
  jump (k:=1200) h51800 (by decide +kernel)

def z54200 : Snap := ⟨86031,48737,[(2,39898),(3,59148),(5,86010),(7,86030),(11,86031),(13,48737),(17,23273),(19,3173),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h54200 : At 54200 z54200 :=
  jump (k:=1200) h53000 (by decide +kernel)

def z55400 : Snap := ⟨60447,40804,[(2,40804),(3,60447),(5,87915),(7,87941),(11,87934),(13,49712),(17,24259),(19,3173),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h55400 : At 55400 z55400 :=
  jump (k:=1200) h54200 (by decide +kernel)

def z56600 : Snap := ⟨89824,89749,[(2,41708),(3,61758),(5,89820),(7,89824),(11,89749),(13,50921),(17,24769),(19,3173),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h56600 : At 56600 z56600 :=
  jump (k:=1200) h55400 (by decide +kernel)

def z57800 : Snap := ⟨63108,91705,[(2,42596),(3,63108),(5,91705),(7,91714),(11,91663),(13,51974),(17,25211),(19,3287),(23,23)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h57800 : At 57800 z57800 :=
  jump (k:=1200) h56600 (by decide +kernel)

def z59000 : Snap := ⟨93605,93604,[(2,43492),(3,64422),(5,93605),(7,93604),(11,93588),(13,53014),(17,25313),(19,3287),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h59000 : At 59000 z59000 :=
  jump (k:=1200) h57800 (by decide +kernel)

def z60200 : Snap := ⟨44354,95530,[(2,44354),(3,65718),(5,95530),(7,95529),(11,95524),(13,54067),(17,25721),(19,3401),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h60200 : At 60200 z60200 :=
  jump (k:=1200) h59000 (by decide +kernel)

def z61400 : Snap := ⟨97445,67017,[(2,45224),(3,67017),(5,97445),(7,97461),(11,97427),(13,55081),(17,26401),(19,3401),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h61400 : At 61400 z61400 :=
  jump (k:=1200) h60200 (by decide +kernel)

def z62600 : Snap := ⟨99337,68331,[(2,46136),(3,68331),(5,99320),(7,99337),(11,99297),(13,56368),(17,27047),(19,3629),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h62600 : At 62600 z62600 :=
  jump (k:=1200) h61400 (by decide +kernel)

def z63800 : Snap := ⟨101230,101227,[(2,47024),(3,69633),(5,101230),(7,101227),(11,101167),(13,57538),(17,27421),(19,3667),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h63800 : At 63800 z63800 :=
  jump (k:=1200) h62600 (by decide +kernel)

def z65000 : Snap := ⟨58643,70956,[(2,47906),(3,70956),(5,103100),(7,103110),(11,103114),(13,58643),(17,28169),(19,3743),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h65000 : At 65000 z65000 :=
  jump (k:=1200) h63800 (by decide +kernel)

def z66200 : Snap := ⟨105028,59722,[(2,48782),(3,72264),(5,105015),(7,105028),(11,104984),(13,59722),(17,28747),(19,3743),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h66200 : At 66200 z66200 :=
  jump (k:=1200) h65000 (by decide +kernel)

def z67400 : Snap := ⟨73572,106915,[(2,49664),(3,73572),(5,106915),(7,106911),(11,106898),(13,60931),(17,29257),(19,3743),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h67400 : At 67400 z67400 :=
  jump (k:=1200) h66200 (by decide +kernel)

def z68600 : Snap := ⟨50558,108829,[(2,50558),(3,74862),(5,108825),(7,108829),(11,108823),(13,61867),(17,29767),(19,4009),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h68600 : At 68600 z68600 :=
  jump (k:=1200) h67400 (by decide +kernel)

def z69800 : Snap := ⟨110725,76176,[(2,51418),(3,76176),(5,110725),(7,110733),(11,110737),(13,62933),(17,30889),(19,4009),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h69800 : At 69800 z69800 :=
  jump (k:=1200) h68600 (by decide +kernel)

def z71000 : Snap := ⟨52306,112640,[(2,52306),(3,77487),(5,112640),(7,112637),(11,112629),(13,63908),(17,31433),(19,4237),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h71000 : At 71000 z71000 :=
  jump (k:=1200) h69800 (by decide +kernel)

def z72200 : Snap := ⟨114550,114562,[(2,53194),(3,78777),(5,114550),(7,114562),(11,114532),(13,64961),(17,32113),(19,4237),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h72200 : At 72200 z72200 :=
  jump (k:=1200) h71000 (by decide +kernel)

def z73400 : Snap := ⟨54094,80103,[(2,54094),(3,80103),(5,116455),(7,116452),(11,116369),(13,66001),(17,32657),(19,4313),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h73400 : At 73400 z73400 :=
  jump (k:=1200) h72200 (by decide +kernel)

def z74600 : Snap := ⟨118316,118315,[(2,55036),(3,81402),(5,118315),(7,118314),(11,118316),(13,66989),(17,33541),(19,4427),(23,529)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h74600 : At 74600 z74600 :=
  jump (k:=1200) h73400 (by decide +kernel)

def z75800 : Snap := ⟨55898,120215,[(2,55898),(3,82701),(5,120215),(7,120225),(11,120219),(13,68198),(17,33881),(19,4769),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h75800 : At 75800 z75800 :=
  jump (k:=1200) h74600 (by decide +kernel)

def z77000 : Snap := ⟨122155,83994,[(2,56752),(3,83994),(5,122155),(7,122150),(11,122133),(13,69394),(17,34187),(19,4769),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h77000 : At 77000 z77000 :=
  jump (k:=1200) h75800 (by decide +kernel)

def z78200 : Snap := ⟨124091,57604,[(2,57604),(3,85287),(5,124070),(7,124089),(11,124091),(13,70408),(17,34561),(19,4883),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h78200 : At 78200 z78200 :=
  jump (k:=1200) h77000 (by decide +kernel)

def z79400 : Snap := ⟨125990,126007,[(2,58466),(3,86601),(5,125990),(7,126007),(11,125961),(13,71539),(17,35309),(19,4997),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h79400 : At 79400 z79400 :=
  jump (k:=1200) h78200 (by decide +kernel)

def z80600 : Snap := ⟨87921,127895,[(2,59344),(3,87921),(5,127895),(7,127890),(11,127853),(13,72722),(17,35989),(19,4997),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h80600 : At 80600 z80600 :=
  jump (k:=1200) h79400 (by decide +kernel)

def z81800 : Snap := ⟨129770,129794,[(2,60232),(3,89241),(5,129770),(7,129794),(11,129767),(13,73697),(17,36703),(19,5111),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h81800 : At 81800 z81800 :=
  jump (k:=1200) h80600 (by decide +kernel)

def z82000 : Snap := ⟨130116,130097,[(2,60364),(3,89451),(5,130090),(7,130116),(11,130097),(13,73918),(17,36703),(19,5111),(23,667)]⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem h82000 : At 82000 z82000 :=
  jump (k:=200) h81800 (by decide +kernel)

theorem small {q v : ℕ} (hp : q.Prime) (h : 11 < q) (h' : q < 15000)
    (hv : v=q ∨ v=2*q) : AfterPair v := by
  by_cases e14 : q ≤ 14
  · apply from_book h68 hp hv
    · change 2*v ≤ 58
      omega
    simp only [z68,readCap,beq_iff_eq]
    split_ifs <;> omega
  by_cases e19 : q ≤ 19
  · apply from_book h345 hp hv
    · change 2*v ≤ 254
      omega
    simp only [z345,readCap,beq_iff_eq]
    split_ifs <;> omega
  by_cases e23 : q ≤ 23
  · apply from_book h41000 hp hv
    · change 2*v ≤ 30188
      omega
    simp only [z41000,readCap,beq_iff_eq]
    split_ifs <;> omega
  · apply from_book h82000 hp hv
    · change 2*v ≤ 60364
      omega
    simp only [z82000,readCap,beq_iff_eq]
    split_ifs <;> omega

end PrimeTrack.Replay

/- The primorial barrier -/

namespace PrimeTrack

def primJoin (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, a.2 * b.2)

/-- In the finite range of the check, one gcd tests all small divisors. -/
def primHit (n : ℕ) : Bool :=
  if 128 < n ∧ n < 15000 then n.gcd (Nat.factorial 128) == 1 else decide n.Prime

def primPart (k : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun a => if primHit a then (a,1024) else (1,1))
    (fun i f a => primJoin (f a) (f (a + 2^i))) k

def primFixed : ℕ × ℕ :=
  primJoin (primJoin (primJoin (primPart 13 0) (primPart 12 8192))
    (primPart 11 12288)) (primPart 9 14336)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem prim_eval : 2^3400 * primFixed.2 ≤ primFixed.1 := by decide +kernel

end PrimeTrack

namespace PrimeTrack
open Finset

theorem primHit_spec (n : ℕ) : primHit n ↔ n.Prime := by
  unfold primHit
  split
  · rename_i h
    rw [beq_iff_eq]
    change n.Coprime (Nat.factorial 128) ↔ n.Prime
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt h.1⟩
    have hm : 129 ≤ n.minFac := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
    by_contra he
    have := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) he)
    omega
  simp

def primSet (n : ℕ) := (range n).filter Nat.Prime
def primValue (n : ℕ) : ℕ × ℕ := (∏ p ∈ primSet n, p, 1024^(primSet n).card)

theorem prim_step (n : ℕ) : primValue (n+1) = primJoin (primValue n) (primPart 0 n) := by
  have hm : n ∉ primSet n := fun h => (mem_range.mp (mem_filter.mp h).1).false
  have he : primSet (n+1) = if n.Prime then insert n (primSet n) else primSet n := by
    rw [primSet,range_add_one,filter_insert]
    rfl
  have ha : primPart 0 n = if n.Prime then (n,1024) else (1,1) := by
    change (if primHit n then (n,1024) else (1,1)) = _
    simp only [primHit_spec]
  rw [ha]
  by_cases hp : n.Prime <;>
    simp [primValue, he, hp, primJoin, prod_insert hm, card_insert_of_notMem hm, pow_succ,
      Nat.mul_comm]

theorem prim_advance (k a : ℕ) :
    primValue (a + 2^k) = primJoin (primValue a) (primPart k a) := by
  induction k generalizing a with
  | zero => exact prim_step a
  | succ k ih =>
    rw [pow_succ,mul_two,←add_assoc,ih,ih]
    change primJoin (primJoin (primValue a) (primPart k a)) (primPart k (a+2^k)) =
      primJoin (primValue a) (primJoin (primPart k a) (primPart k (a+2^k)))
    simp only [primJoin,mul_assoc]

theorem prim_start : primValue 14848 = primFixed := by
  have e0 : primValue 0 = (1,1) := by simp [primSet,primValue]
  have e1 : primValue 8192 = _ := prim_advance 13 0
  have e2 : primValue 12288 = _ := prim_advance 12 8192
  have e3 : primValue 14336 = _ := prim_advance 11 12288
  have e4 : primValue 14848 = _ := prim_advance 9 14336
  rw [e4,e3,e2,e1,e0]
  simp [primFixed,primJoin]

theorem prim_mass {n : ℕ} (h : 14848 ≤ n) :
    2^3400 * (primValue n).2 ≤ (primValue n).1 := by
  induction n,h using Nat.le_induction with
  | base => rw [prim_start]; exact prim_eval
  | succ n hn ih =>
    have hl : (primPart 0 n).2 ≤ (primPart 0 n).1 := by
      change (if primHit n then (n,1024) else (1,1)).2 ≤
        (if primHit n then (n,1024) else (1,1)).1
      split <;> simp
      omega
    rw [prim_step]
    change 2^3400 * ((primValue n).2 * (primPart 0 n).2) ≤ _
    rw [←mul_assoc]
    exact Nat.mul_le_mul ih hl

theorem prim_scale {q : ℕ} (h : 2 < q) : 2^(primSet q).card = 2 * blocks q := by
  have h2 : 2 ∉ lowerOdd q := fun he => (lower_mem.mp he).2.2.false
  have he : primSet q = insert 2 (lowerOdd q) := by
    ext p
    rw [primSet,mem_filter,mem_range,smaller h,and_comm]
  rw [he,card_insert_of_notMem h2,pow_succ',blocks]

/-- Uniform primorial inequality, also for a composite endpoint. -/
theorem primorial_bound {q : ℕ} (h : 15000 ≤ q) :
    2^3400 * (2 * blocks q)^10 ≤ ∏ p ∈ primSet q, p := by
  have hw := prim_mass (show 14848 ≤ q by omega)
  change 2^3400 * 1024^(primSet q).card ≤ ∏ p ∈ primSet q, p at hw
  rw [show (1024 : ℕ) = 2^10 by rfl, Nat.pow_right_comm 2 10,prim_scale (by omega)] at hw
  exact hw

theorem prim_room {A q : ℕ} (ha : 0 < A) (hq : q ≤ 3*A) :
    (q*(2^1655*A^4+2))^2 < 2^3400*A^10 := by
  have hn : 2^1655*A^4+2 ≤ (2^1655+2)*A^4 := by
    have : 0 < A^4 := Nat.pow_pos ha
    rw [add_mul]
    omega
  have he (b : ℕ) : (3*A*(b*A^4))^2 = (3*b)^2*A^10 := by ring
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul hq hn) 2)
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.pow_pos ha)

theorem prim_hist {n q : ℕ} (hq : 2 < q) (h : ∀ i < n, pick i < q) {x : ℕ}
    (hx : x ∈ hist n) : 0 < x ∧ x ≤ q*(n+2) := by
  have hb := Nat.le_mul_of_pos_right q (show 0 < n+2 by omega)
  rcases hist_form.mp hx with rfl|rfl|⟨i,hi,rfl⟩
  · omega
  · omega
  have hu : nextVal i / pick i ≤ n+2 := (rank_bound i).trans (by omega)
  exact ⟨(spec i).1,(Nat.mul_div_cancel' (spec i).2.1).symm.le.trans
    (Nat.mul_le_mul (h i hi).le hu)⟩

theorem prim_no_large {q N : ℕ} (hq : 2 < q)
    (ht : (q*(N+2))^2 < ∏ p ∈ primSet q, p) : ∀ i < N, pick i < q := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hl : ∀ j < i, pick j < q := fun j hj => ih j hj (hj.trans hi)
    obtain ⟨hb,ub⟩ := prim_hist hq hl (pair_hist i).1
    obtain ⟨hc,uc⟩ := prim_hist hq hl (pair_hist i).2
    by_contra! he
    have hd : (∏ p ∈ primSet q, p) ∣ back i * last i :=
      prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime)
        (fun p hp => covered i p (mem_filter.mp hp).2
          ((mem_range.mp (mem_filter.mp hp).1).trans_le he))
    have hm := Nat.mul_le_mul_left q (show i+2 ≤ N+2 by omega)
    rw [pow_two] at ht
    exact ht.not_ge ((Nat.le_of_dvd (Nat.mul_pos hb hc) hd).trans
      (Nat.mul_le_mul (ub.trans hm) (uc.trans hm)))

theorem prim_narrow {q n : ℕ} (hq : 2 < q) (ht : ∀ i < n, pick i < q) :
    wide n ≤ 2 * blocks q := by
  have hp : topPrime n ∈ active n := max'_mem _ _
  have hu : topPrime n < q := by
    rcases active_mem.mp hp with he|⟨i,hi,he⟩
    · exact he.symm ▸ hq
    exact he ▸ ht i hi
  have hs : allLow n ⊆ primSet q := by
    intro p hp
    obtain ⟨hl,hm⟩ := low_mem.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (hl.trans_lt hu),hm⟩
  rw [←prim_scale hq]
  exact Nat.pow_le_pow_right (by decide) (card_le_card hs)

theorem prim_bound {q : ℕ} (hq : q.Prime) (h : 15000 ≤ q) :
    let A := 2 * blocks q
    let N := 2^1655 * A^4
    q ≤ 3*A ∧ (∀ i < N, pick i < q) ∧ ∀ n ≤ N, wide n ≤ A := by
  have hu : q ≤ 3*(2*blocks q) := by have := small_selector hq; omega
  have hp : 0 < 2*blocks q := by have := block_pos q; omega
  have hl : 2 < q := by omega
  have hs := prim_no_large hl ((prim_room hp hu).trans_le (primorial_bound h))
  exact ⟨hu,hs,fun n hn => prim_narrow hl (fun i hi => hs i (hi.trans_le hn))⟩

end PrimeTrack

/- Comparing the incidence of a prime on restricted sets -/

namespace PrimeTrack
open Finset

theorem hist_tally (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, f (nextVal i)) = (∑ x ∈ hist n, f x) - ∑ x ∈ hist 0, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hist_step,sum_insert (show nextVal n ∉ hist n from
      fun h => (spec n).2.2 (hist_mem.mp h)),sum_range_succ,ih]
    omega

/-- Restricting a divisibility contrast to a larger divisor can only
    increase it by the rounding errors in the two unbiased tables. -/
theorem z_restrict {n p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ d) (he : ¬ p ∣ d) :
    (∑ x ∈ hist n,z p d x) ≤ (∑ x ∈ hist n,z p q x) + 2*((p:ℤ)*err n) := by
  have ha := z_lower n p hp (fun ho => he (dvd_trans ho hd))
  have hb := z_upper n hp he
  have hc : ∑ x ∈ hist n \ poolLess n p, z p d x ≤
      ∑ x ∈ hist n \ poolLess n p, z p q x := by
    apply sum_le_sum
    intro x hx
    by_cases h : d ∣ x
    · simp [z,h,dvd_trans hd h]
    rw [table_iff] at hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    rw [z,if_neg h]
    rcases removed (n:=n) (p:=p) (d:=1)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,one_dvd x⟩,hn⟩) with rfl|ht
    · simp [z,hq.not_dvd_one]
    exact z_pos hp ht.1
  rw [←sum_sdiff (f:=z p d) (less_sub n p),←sum_sdiff (f:=z p q) (less_sub n p)]
  omega

theorem z_pair {n p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : ¬ p ∣ q)
    (hl : weight n p ≤ weight n q + E) :
    (∑ x ∈ hist n,z p q x) ≤ (E:ℤ) + ↑(q*p*err n) := by
  have hu : weight n (p*q) ≤ weight n q + E + q*p*err n := by
    rcases le_total (cap n p) (cap n q) with h|h
    · have hh := cut_lift hp hne dvd_rfl hq.one_lt le_rfl h
      rw [mul_assoc q p]
      omega
    have h' : ¬ q ∣ p := fun hv =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hv ▸ dvd_refl p)
    have hh := cut_lift hq h' dvd_rfl hp.one_lt le_rfl h
    rw [mul_comm q p,←mul_assoc p q] at hh
    rw [mul_comm q p]
    omega
  rw [zsum,show marked p (marked q (hist n)) = marked (p*q) (hist n) from marked_mul hp hne _]
  change (p:ℤ)*hits n (p*q) - hits n q ≤ _
  suffices hw : (q:ℤ) * ((p:ℤ)*hits n (p*q) - hits n q) ≤ (E:ℤ) + ↑(q*p*err n) by
    by_cases hv : 0 ≤ (p:ℤ)*hits n (p*q) - hits n q
    · exact (le_mul_of_one_le_left hv (by exact_mod_cast hq.one_lt.le : (1:ℤ) ≤ q)).trans hw
    omega
  unfold weight at hu
  rw [mul_sub,←mul_assoc,mul_comm (q:ℤ) p,← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul]
  omega

theorem z_estimate {n p q d E A : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ 19) (hq' : q ≤ 19) (hd : q ∣ d) (he : ¬ p ∣ d)
    (ha : err n ≤ A) (hl : weight n p ≤ weight n q + E) :
    let s := ∑ x ∈ hist n,z p d x;
    -((20:ℤ)*A) ≤ s ∧ s ≤ E + (400:ℤ)*A := by
  intro s
  have hm : p*err n ≤ 19*A := Nat.mul_le_mul hp' ha
  have hh := Nat.mul_le_mul hq' hm
  rw [← mul_assoc,← mul_assoc] at hh
  have hu := err_pos n
  constructor
  · unfold s
    rw [zsum,show marked p (marked d (hist n)) = marked (p*d) (hist n) from marked_mul hp he _,
      ← Int.natCast_mul]
    change _ ≤ (↑(p * hits n (p*d)) : ℤ) - hits n d
    have := (bias hp he n).1
    omega
  have hx := (z_restrict (n:=n) hp hq hd he).trans
    (add_le_add_left (z_pair hp hq (fun ho => he (dvd_trans ho hd)) hl) _)
  rw [←Int.natCast_mul] at hx
  unfold s
  omega

end PrimeTrack

/- A graph of ordered selectors and divisibility masks -/

namespace PrimeTrack
open Finset

def byDiv (d x : ℕ) : ℤ := if d ∣ x then 1 else 0

noncomputable def chosen (p i : ℕ) : ℤ := if pick i = p then 1 else 0
noncomputable def byHit (d i : ℕ) : ℤ := byDiv d (nextVal i)
noncomputable def markedHit (d i : ℕ) : ℤ := (d:ℤ) * byHit d i

theorem sum_hits (d n : ℕ) : (∑ i ∈ range n, byHit d i) =
    (hits n d : ℤ) - hits 0 d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,hits_step,byHit,byDiv]
    split <;> omega

theorem sum_chosen (p n : ℕ) :
    (∑ i ∈ range n, chosen p i) = ((used n p).card:ℤ) := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [sum_range_succ,ih,used_succ,chosen]
    split <;> omega

def everyN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun j r => f j && r) n

theorem everyN_iff {n : ℕ} {f : ℕ → Bool} :
    everyN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [everyN]
  | succ n ih =>
    change (f n && everyN n f) = true ↔ _
    rw [Bool.and_eq_true,ih,Nat.forall_lt_succ_right,and_comm]

def hole : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m => if m.testBit 0 then hole k (m/2) + 1 else 0

theorem hole_spec (k m : ℕ) :
    hole k m ≤ k ∧ (∀ i < hole k m, m.testBit i) ∧
    (hole k m < k → m.testBit (hole k m) = false) := by
  induction k generalizing m with
  | zero => simp [hole]
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (m/2)
    rw [hole]
    split
    · rename_i h
      refine ⟨by omega,?_,fun e => ?_⟩
      · rintro (_|i) hi
        · exact h
        rw [Nat.testBit_succ]
        exact b _ (by omega)
      rw [Nat.testBit_succ]
      exact c (by omega)
    simp_all

theorem hole_eq {k m n : ℕ} (h : ∀ i < k, m.testBit i = n.testBit i) :
    hole k m = hole k n := by
  obtain ⟨a,b,c⟩ := hole_spec k m
  obtain ⟨d,e,f⟩ := hole_spec k n
  rcases lt_trichotomy (hole k m) (hole k n) with g|g|g
  · have t := h _ (g.trans_le d)
    rw [c (g.trans_le d),e _ g] at t
    contradiction
  · exact g
  have t := h _ (g.trans_le a)
  rw [f (g.trans_le a),b _ g] at t
  contradiction

structure Panel where
  ps : List ℕ
  k : ℕ

namespace Panel
def n (a : Panel) := a.ps.length
def p (a : Panel) (i : ℕ) := a.ps.getD i 0
def mask (a : Panel) (x : ℕ) := bits a.ps x
def low (a : Panel) (x : ℕ) := a.mask x % 2^a.k
def shift (a : Panel) (b c : ℕ) := hole a.k (b ||| c)

def Good (a : Panel) : Prop :=
  a.k ≤ a.n ∧
  (∀ i < a.n, Nat.Prime (a.p i)) ∧
  (∀ i < a.n, ∀ j < i, a.p j < a.p i) ∧
  (∀ i < a.k, ∀ q < a.p i, Nat.Prime q → q ≠ 2 → ∃ j < i, a.p j = q)

instance (a : Panel) : Decidable a.Good := by unfold Good; infer_instance

theorem Good.prime {a : Panel} (h : a.Good) {i : ℕ} (hi : i < a.n) : Nat.Prime (a.p i) :=
  h.2.1 _ hi

theorem Good.lt {a : Panel} (h : a.Good) {i j : ℕ} (hj : j < a.n) (hi : i < j) :
    a.p i < a.p j := h.2.2.1 _ hj _ hi

theorem Good.inj {a : Panel} (h : a.Good) {i j : ℕ} (hi : i < a.n) (hj : j < a.n)
    (he : a.p i = a.p j) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact ((h.lt hj t).ne he).elim
  · exact t
  exact ((h.lt hi t).ne he.symm).elim

theorem bound (a : Panel) (x : ℕ) : a.mask x < 2^a.n := bits_bound _ _

theorem low_lt (a : Panel) (x : ℕ) : a.low x < 2^a.k := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem read_bits (l : List ℕ) (x i : ℕ) (hi : i < l.length) :
    (bits l x).testBit i = true ↔ l.getD i 0 ∣ x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p l ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero,bits_rem]
      change decide ((if p ∣ x then 1 else 0 : ℕ) = 1) = true ↔ p ∣ x
      by_cases hd : p ∣ x <;> simp [hd]
    | succ i =>
      rw [Nat.testBit_succ,bits_div,ih _ (by simpa using hi)]
      rfl

theorem read (a : Panel) (x : ℕ) {i : ℕ} (hi : i < a.n) :
    (a.mask x).testBit i = true ↔ a.p i ∣ x := read_bits _ _ _ hi

theorem read_low {a : Panel} (h : a.Good) (x : ℕ) {i : ℕ} (hi : i < a.k) :
    (a.low x).testBit i = true ↔ a.p i ∣ x := by
  rw [low,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,a.read _ (hi.trans_le h.1)]

noncomputable def index (a : Panel) (i : ℕ) :=
  a.shift (a.low (back i)) (a.mask (last i))

theorem index_le (a : Panel) (i : ℕ) : a.index i ≤ a.k := (hole_spec _ _).1

theorem absent (a : Panel) (i : ℕ) : (a.low (last i)).testBit (a.index i) = false := by
  by_cases h : a.index i < a.k
  · have hm := (hole_spec a.k (a.low (back i) ||| a.mask (last i))).2.2 h
    change (a.low (back i) ||| a.mask (last i)).testBit (a.index i) = false at hm
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at hm
    rw [low,Nat.testBit_mod_two_pow,hm.2,Bool.and_false]
  exact Nat.testBit_lt_two_pow ((a.low_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem marked_before {a : Panel} (h : a.Good) {i j : ℕ} (hj : j < a.index i) :
    a.p j ∣ back i * last i := by
  have hj' := hj.trans_le (a.index_le i)
  have he := (hole_spec a.k (a.low (back i) ||| a.mask (last i))).2.1 j hj
  rw [Nat.testBit_or,Bool.or_eq_true,read_low h _ hj',a.read _ (hj'.trans_le h.1)] at he
  exact (h.prime (hj'.trans_le h.1)).dvd_mul.mpr he

theorem chosen_at {a : Panel} (h : a.Good) {i : ℕ} (h2 : pick i ≠ 2)
    (hk : a.index i < a.k) : pick i = a.p (a.index i) := by
  have hn := hk.trans_le h.1
  have hp := h.prime hn
  rcases lt_trichotomy (pick i) (a.p (a.index i)) with hlt|he|hgt
  · obtain ⟨j,hj,hh⟩ := h.2.2.2 _ hk _ hlt (pick_spec i).1 h2
    exact ((pick_spec i).2 (hh ▸ marked_before h hj)).elim
  · exact he
  have ht := hp.dvd_mul.mp (covered i _ hp hgt)
  rw [← read_low h _ hk,← a.read _ hn,← Bool.or_eq_true,← Nat.testBit_or] at ht
  have hm := (hole_spec a.k (a.low (back i) ||| a.mask (last i))).2.2 hk
  unfold index shift at ht
  rw [ht] at hm
  contradiction

theorem chosen_iff {a : Panel} (h : a.Good) {j : ℕ} (hj : j < a.k) {i : ℕ}
    (h2 : pick i ≠ 2) : pick i = a.p j ↔ a.index i = j := by
  constructor
  · intro he
    have hi : a.index i ≤ j := le_of_not_gt fun hh =>
      (pick_spec i).2 (he.symm ▸ marked_before h hh)
    exact h.inj ((hi.trans_lt hj).trans_le h.1) (hj.trans_le h.1)
      ((chosen_at h h2 (hi.trans_lt hj)).symm.trans he)
  rintro rfl
  exact chosen_at h h2 hj

theorem present {a : Panel} (h : a.Good) {i : ℕ} (h2 : pick i ≠ 2)
    (hk : a.index i < a.k) : (a.mask (nextVal i)).testBit (a.index i) = true := by
  rw [a.read _ (hk.trans_le h.1),← chosen_at h h2 hk]
  exact (spec i).2.1

theorem index_succ (a : Panel) (i : ℕ) :
    a.index (i+1) = a.shift (a.low (last i)) (a.mask (nextVal i)) := by
  rw [index,back_step,last_step]

end Panel

/-- Packed tables of nonnegative integers. -/
def slot (v i : ℕ) : ℕ := (v >>> (32*i)) % 4294967296

structure Dual where
  pot : ℕ
  price : ℕ
  adjust : ℕ
  base : ℕ

namespace Dual

def V (d : Dual) (k s b : ℕ) := slot d.pot (s*2^k+b)
def W (d : Dual) (c : ℕ) : ℤ := (slot d.price c : ℤ) - d.base
def score (d : Dual) (s c : ℕ) : ℤ := d.W c + slot d.adjust s

def check (d : Dual) (a : Panel) (ban : ℕ → ℕ) : Bool :=
  everyN (a.k+1) fun s => everyN (2^a.k) fun b =>
    b.testBit s || everyN (2^a.n) fun c =>
      (s != a.k && !c.testBit s) || (c &&& ban s != 0) ||
      Nat.blt (d.V a.k (a.shift b c) (c % 2^a.k) + d.base)
        (d.V a.k s b + slot d.price c + slot d.adjust s)

theorem valid {d : Dual} {a : Panel} {ban : ℕ → ℕ} (h : d.check a ban)
    {s b c : ℕ} (hs : s ≤ a.k) (hb : b < 2^a.k) (hc : c < 2^a.n)
    (h0 : b.testBit s = false) (h1 : s < a.k → c.testBit s)
    (h2 : c &&& ban s = 0) :
    (d.V a.k (a.shift b c) (c % 2^a.k) : ℤ) + 1 ≤ d.V a.k s b + d.score s c := by
  have h' := everyN_iff.mp (everyN_iff.mp h s (by omega)) b hb
  simp only [h0,Bool.false_or] at h'
  have e := everyN_iff.mp h' c hc
  have hn : (s != a.k && !c.testBit s) = false := by
    by_cases he : s = a.k
    · simp [he]
    simp [h1 (by omega)]
  simp only [hn,h2,bne_self_eq_false,Bool.false_or,Nat.blt_eq] at e
  unfold score W
  omega


/-- Sum the certified inequalities, paying for any uses of 2 separately. -/
theorem account {d : Dual} {a : Panel} {ban : ℕ → ℕ} (h : d.check a ban)
    (ha : a.Good) {x y : ℕ} (hxy : y ≤ x)
    (hb : ∀ i ∈ Ico y x, pick i ≠ 2 → a.mask (nextVal i) &&& ban (a.index i) = 0) :
    ((x-y:ℕ):ℤ) ≤
      (∑ i ∈ Ico y x, d.score (a.index i) (a.mask (nextVal i))) + 4294967296 +
      (4294967297+(d.base:ℤ)) * (((used x 2).card:ℤ) - (used y 2).card) := by
  let v := fun i => (d.V a.k (a.index i) (a.low (last i)) : ℤ)
  have hv (i : ℕ) : 0 ≤ v i ∧ v i ≤ 4294967296 := by
    have e := Nat.mod_lt (d.pot >>> (32*(a.index i * 2^a.k + a.low (last i))))
      (by decide : 0 < 4294967296)
    unfold v V slot
    omega
  have h' : ∀ i ∈ Ico y x, (1:ℤ) ≤ d.score (a.index i) (a.mask (nextVal i)) +
      (4294967297+(d.base:ℤ)) * chosen 2 i - (v (i+1)-v i) := by
    intro i hi
    by_cases hp : pick i = 2
    · have h₁ := (hv (i+1)).2
      have h₂ := (hv i).1
      simp only [chosen,if_pos hp,mul_one,score,W]
      omega
    have he : v (i+1) + 1 ≤ v i + d.score (a.index i) (a.mask (nextVal i)) := by
      unfold v
      rw [a.index_succ,last_step]
      exact valid h (a.index_le i) (a.low_lt _) (a.bound _)
        (a.absent i) (Panel.present ha hp) (hb i hi hp)
    simp only [chosen,if_neg hp,mul_zero]
    omega
  have e := sum_le_sum h'
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,sum_sub_distrib,sum_Ico_sub v hxy,
    sum_add_distrib,← mul_sum,sum_Ico_eq_sub (chosen 2) hxy,sum_chosen,sum_chosen] at e
  have := (hv y).2
  have := (hv x).1
  omega

end Dual

theorem test_bounded {x i n : ℕ} (h : x < 2^n) (hb : x.testBit i) : i < n := by
  by_contra! e
  have hh := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) e))
  rw [hb] at hh
  contradiction

theorem bits_sub {d m : ℕ} : m &&& d = d ↔ ∀ i, d.testBit i → m.testBit i := by
  constructor
  · intro h i hi
    have e := congrArg (fun j : ℕ => j.testBit i) h
    simpa [Nat.testBit_and,hi] using e
  intro h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and]
  cases he : d.testBit i with
  | false => simp
  | true => simp [h _ he]

theorem all_factors {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    (∏ p ∈ s,p) ∣ x ↔ ∀ p ∈ s, p ∣ x := by
  refine ⟨fun he p hp => dvd_trans (dvd_prod_of_mem id hp) he,?_⟩
  intro hd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := h _ (mem_insert_self _ _)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hn]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd _ (mem_insert_self _ _))
      (ih hs (fun q hq => hd q (mem_insert_of_mem hq)))
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro he
    obtain ⟨q,hq,h'⟩ := (hp.prime.dvd_finsetProd_iff (fun a => a)).mp he
    exact hn (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp h').symm ▸ hq)

namespace Panel

def group (a : Panel) (d : ℕ) : Finset ℕ :=
  ((range a.n).filter fun j => d.testBit j).image a.p

theorem member {a : Panel} {d q : ℕ} :
    q ∈ a.group d ↔ ∃ j < a.n, d.testBit j ∧ a.p j = q := by
  simp only [group,mem_image,mem_filter,mem_range,and_assoc]

theorem includes {a : Panel} {d j : ℕ} (hj : j < a.n) (he : d.testBit j) :
    a.p j ∈ a.group d := member.mpr ⟨j,hj,he,rfl⟩

theorem excludes {a : Panel} (h : a.Good) {d i : ℕ} (hi : i < a.n) (he : d.testBit i = false) :
    a.p i ∉ a.group d := by
  intro hm
  obtain ⟨j,hj,hb,hh⟩ := member.mp hm
  rw [h.inj hj hi hh,he] at hb
  contradiction

theorem group_prime {a : Panel} (h : a.Good) (d : ℕ) : ∀ p ∈ a.group d, Nat.Prime p := by
  intro q hq
  obtain ⟨j,hj,_,rfl⟩ := member.mp hq
  exact h.prime hj

theorem decode {a : Panel} (h : a.Good) {d : ℕ} (hd : d < 2^a.n) (x : ℕ) :
    (a.mask x &&& d = d) ↔ (∏ p ∈ a.group d,p) ∣ x := by
  rw [bits_sub,all_factors (group_prime h d)]
  constructor
  · intro e q hq
    obtain ⟨j,hj,hb,rfl⟩ := member.mp hq
    exact (a.read _ hj).mp (e _ hb)
  intro e i hi
  have hl := test_bounded hd hi
  exact (a.read _ hl).mpr (e _ (includes hl hi))

def Z (a : Panel) (i d m : ℕ) : ℤ :=
  if m &&& d = d then (if m.testBit i then (a.p i:ℤ) else 0) - 1 else 0


def Short (a : Panel) := ∀ i < a.n, 2 < a.p i ∧ a.p i ≤ 19

instance (a : Panel) : Decidable a.Short := by unfold Short; infer_instance

theorem z_mask {a : Panel} (h : a.Good) {i d : ℕ} (hi : i < a.n) (hd : d < 2^a.n)
    (x : ℕ) :
    a.Z i d (a.mask x) = z (a.p i) (∏ p ∈ a.group d,p) x := by
  simp only [Z,z,decode h hd,a.read _ hi]

theorem z_range {a : Panel} (h : a.Good) (hs : a.Short) {i j d : ℕ}
    (hi : i < a.n) (hd : d < 2^a.n) (he : d.testBit i = false)
    (hm : d.testBit j) {n E A : ℕ} (ha : err n ≤ A)
    (hl : weight n (a.p i) ≤ weight n (a.p j) + E) :
    let s := ∑ r ∈ range n, a.Z i d (a.mask (nextVal r));
    -((20:ℤ)*A) ≤ s ∧ s ≤ E + (400:ℤ)*A := by
  have hj := test_bounded hd hm
  let D := ∏ p ∈ a.group d,p
  have hq : a.p j ∣ D := dvd_prod_of_mem id (includes hj hm)
  have hne : ¬a.p i ∣ D := by
    intro hv
    obtain ⟨p,hp,hh⟩ := ((h.prime hi).prime.dvd_finsetProd_iff (fun b => b)).mp hv
    exact excludes h hi he (((Nat.prime_dvd_prime_iff_eq (h.prime hi)
      (group_prime h d p hp)).mp hh).symm ▸ hp)
  have he' : (∑ x ∈ hist 0,z (a.p i) D x) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx' : x=1 ∨ x=2 := by simpa [hist_form] using hx
    refine if_neg (fun hh => ?_)
    have := Nat.le_of_dvd (by omega : 0 < x) (dvd_trans hq hh)
    have := (hs _ hj).1
    omega
  dsimp [D] at he'
  simp only [z_mask h hi hd,hist_tally,he',sub_zero]
  exact z_estimate (h.prime hi) (h.prime hj) (hs _ hi).2 (hs _ hj).2 hq hne ha hl

end Panel

def Panel.tag (a : Panel) (j c : ℕ) : ℤ :=
  if c.testBit j then a.p j else 0

def Panel.inc (a : Panel) (j s c : ℕ) : ℤ :=
  a.tag j c - 1 - ((a.p j:ℤ)-1) * (if s=j then 1 else 0)


theorem hits_zero {p : ℕ} (hp : 2 < p) : hits 0 p = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h,hd⟩ := mem_filter.mp hx
  have : x=1 ∨ x=2 := by simpa [hist_form] using h
  have := Nat.le_of_dvd (by omega : 0 < x) hd
  omega

theorem Panel.tag_range {a : Panel} (hs : a.Short) {i : ℕ} (hi : i < a.n) (n : ℕ) :
    (∑ r ∈ range n,a.tag i (a.mask (nextVal r))) = (weight n (a.p i):ℤ) := by
  have he (r : ℕ) : a.tag i (a.mask (nextVal r)) = (a.p i:ℤ) * byHit (a.p i) r := by
    simp only [tag,a.read _ hi,byHit,byDiv]
    split <;> simp
  simp only [he,← Finset.mul_sum,sum_hits,hits_zero (hs _ hi).1,Int.natCast_zero,sub_zero,
    weight,Int.natCast_mul]

end PrimeTrack

namespace PrimeTrack
open Finset

/-- Numerical hypotheses for the prefix estimates. -/
structure Early (n A : ℕ) : Prop where
  far : 2^100*A ≤ n
  lim : err n ≤ A
  rare : (used n 2).card ≤ 3*A

namespace Prefix

def tri : Panel := ⟨[3,5,7],3⟩
theorem legal : tri.Good := by decide +kernel
theorem short : tri.Short := by decide +kernel

theorem score {n A : ℕ} (w : Early n A) (d : Dual)
    (hd : d.check tri (fun _ => 0)) (hl : d.base < 10000) (f : ℕ → ℕ → ℤ)
    (ht : ∀ s < 4, ∀ c < 8, d.score s c = f s c) :
    (n:ℤ) ≤ (∑ i ∈ range n, f (tri.index i) (tri.mask (nextVal i))) + 2^36*A := by
  have he : (fun i => d.score (tri.index i) (tri.mask (nextVal i))) =
      (fun i => f (tri.index i) (tri.mask (nextVal i))) :=
    funext fun i => ht _ (Nat.lt_succ_of_le (tri.index_le i)) _ (tri.bound _)
  have ha := Dual.account hd legal (Nat.zero_le n) (fun _ _ _ => Nat.and_zero _)
  have hu : ((4294967297+(d.base:ℤ)) * (used n 2).card) ≤ 4294977297*(3*(A:ℤ)) :=
    mul_le_mul (by omega) (by exact_mod_cast w.rare) (by omega) (by omega)
  have hh := (err_pos n).trans_le w.lim
  rw [Nat.sub_zero,Nat.Ico_zero_eq_range,he] at ha
  simp only [show (used 0 2).card = 0 by simp [used],Int.natCast_zero,sub_zero] at ha
  omega

theorem inc {n A j : ℕ} (w : Early n A) (hj : j < tri.k) :
    (∑ i ∈ range n, tri.inc j (tri.index i) (tri.mask (nextVal i))) ≤ 80*(A:ℤ) := by
  have hn := hj.trans_le legal.1
  let p := tri.p j
  have hp : 2 < p ∧ p ≤ 19 := short _ hn
  have he : ∑ i ∈ range n, chosen p i ≤
      ∑ i ∈ range n, (if tri.index i = j then 1 else 0 : ℤ) := by
    apply sum_le_sum
    intro i _
    by_cases h : pick i = 2
    · have h' : pick i ≠ p := by omega
      rw [chosen,if_neg h']
      split <;> omega
    simp only [chosen,show (pick i = p) ↔ tri.index i = j from Panel.chosen_iff legal hj h,le_rfl]
  rw [sum_chosen] at he
  have h' := mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℤ)-1 by omega)
  have hh := prefix_estimate n (legal.prime hn)
  have he' : p*err n ≤ 19*A := Nat.mul_le_mul hp.2 w.lim
  have ha := (err_pos n).trans_le w.lim
  rw [←show ((p-1:ℕ):ℤ) = p-1 from by rw [Nat.cast_sub (by omega),Nat.cast_one],← Int.natCast_mul] at h'
  simp only [Panel.inc,sum_sub_distrib,← mul_sum,Panel.tag_range short hn,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  rw [←show ((tri.p j-1:ℕ):ℤ) = tri.p j-1 from by rw [Nat.cast_sub (legal.prime hn).one_lt.le,Nat.cast_one]]
  unfold p at *
  omega

end Prefix
end PrimeTrack

/- Five numerical estimates for initial segments -/

namespace PrimeTrack
open Finset

namespace Prefix

def cert0 : Dual := ⟨0x1364000010780000083c0000107800001364000010780000083c000010780000000000000000000000000000000000001364000010780000083c00001078000000000000000000000000000005500000000000000000000000000000055000000000000015c80000000000000d8c00000000000015c80000000000000d8c,0x1bc6000018ee000000000000056600001bc6000018ee0000000000000566,0x550000005500000055000000000,3423⟩

set_option maxHeartbeats 2000000 in
theorem lower0 {n A : ℕ} (w : Early n A) (h53 : weight n 5 ≤ weight n 3 + n/2^95) :
    False := by
  have h := score w cert0 (by decide +kernel) (by decide) (fun s c =>
      (680 * (tri.inc 0 s c)) +
      (422 * (tri.Z 1 1 c)) +
      (1000 * (tri.tag 1 c - tri.tag 0 c)) +
      (-1))
    (by decide +kernel)
  have hI0 := inc (j:=0) w (by decide)
  have hZ11 := Panel.z_range legal short (i:=1) (j:=0) (d:=1)
    (by decide) (by decide) (by decide) (by decide) w.lim h53
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Panel.tag_range short (by decide : 0 < tri.n),show tri.p 0 = 3 by rfl,
    Panel.tag_range short (by decide : 1 < tri.n),show tri.p 1 = 5 by rfl] at h
  have := w.far
  have := (err_pos n).trans_le w.lim
  omega

def cert1 : Dual := ⟨0x5a0000003c0000001e0000003c0000005a0000003c0000001e0000003c000000000000000000000000000000000000005a0000003c0000001e0000003c0000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000001e000000000000003c000000000000001e,0x780000005a0000000000000000000000780000005a0000000000000000,0,29⟩

set_option maxHeartbeats 2000000 in
theorem lower1 {n A : ℕ} (w : Early n A) (h35 : weight n 3 ≤ weight n 5) :
    1449*n < 1000*weight n 5 := by
  have h := score w cert1 (by decide +kernel) (by decide) (fun _ c =>
      (10 * (tri.Z 0 2 c)) +
      (20 * (tri.tag 1 c)) +
      (-29))
    (by decide +kernel)
  have hZ02 := Panel.z_range legal short (i:=0) (j:=1) (d:=2)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 3 ≤ weight n 5 + 0 by simpa using h35)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Panel.tag_range short (by decide : 1 < tri.n),show tri.p 1 = 5 by rfl] at h
  have := w.far
  have := (err_pos n).trans_le w.lim
  omega

def cert2 : Dual := ⟨0x2d4000002d4000002d4000002170000015a00000217000002170000023600000000000000000000000000000000000000000000000000000000000000bd0000000000000000000002d4000002170000000000000000000000bd0000017a00000000000002d4000000000000021700000000000000bd000000000000017a,0x3950000039500000395000002db0000000000000000000000000000001f,0,182⟩

set_option maxHeartbeats 2000000 in
theorem lower2 {n A : ℕ} (w : Early n A) (h73 : weight n 7 ≤ weight n 3) (h75 : weight n 7 ≤ weight n 5) :
    1509*n < 1000*weight n 7 := by
  have h := score w cert2 (by decide +kernel) (by decide) (fun _ c =>
      (31 * (tri.Z 2 1 c)) +
      (31 * (tri.Z 2 2 c)) +
      (-31 * (tri.Z 2 3 c)) +
      (100 * (tri.tag 2 c)) +
      (-151))
    (by decide +kernel)
  have hZ21 := Panel.z_range legal short (i:=2) (j:=0) (d:=1)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 7 ≤ weight n 3 + 0 by simpa using h73)
  have hZ22 := Panel.z_range legal short (i:=2) (j:=1) (d:=2)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 7 ≤ weight n 5 + 0 by simpa using h75)
  have hZ23 := Panel.z_range legal short (i:=2) (j:=0) (d:=3)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 7 ≤ weight n 3 + 0 by simpa using h73)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Panel.tag_range short (by decide : 2 < tri.n),show tri.p 2 = 7 by rfl] at h
  have := w.far
  have := (err_pos n).trans_le w.lim
  omega

def cert3 : Dual := ⟨0x7a8000007a8000007a8000005b9000003c9000005b9000005cf000005cf00000000000000000000000000000000000000000000000000000016000001f00000000000000000000007bf000005cf000000000000000000000206000003f600000000000007a800000000000005b900000000000001f000000000000003df,0x9930000099600000993000007a400000000000000010000001500000015,0x18000000180000000000000018,504⟩

set_option maxHeartbeats 2000000 in
theorem lower3 {n A : ℕ} (w : Early n A) (h35 : weight n 3 ≤ weight n 5) (h37 : weight n 3 ≤ weight n 7) (h75 : weight n 7 ≤ weight n 5) :
    1509*n < 1000*weight n 7 := by
  have h := score w cert3 (by decide +kernel) (by decide) (fun s c =>
      (-24 * (tri.Z 0 2 c)) +
      (165 * (tri.Z 0 4 c)) +
      (6 * (tri.inc 1 s c)) +
      (74 * (tri.Z 2 2 c)) +
      (-71 * (tri.Z 2 3 c)) +
      (300 * (tri.tag 2 c)) +
      (-453))
    (by decide +kernel)
  have hI1 := inc (j:=1) w (by decide)
  have hZ02 := Panel.z_range legal short (i:=0) (j:=1) (d:=2)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 3 ≤ weight n 5 + 0 by simpa using h35)
  have hZ04 := Panel.z_range legal short (i:=0) (j:=2) (d:=4)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 3 ≤ weight n 7 + 0 by simpa using h37)
  have hZ22 := Panel.z_range legal short (i:=2) (j:=1) (d:=2)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 7 ≤ weight n 5 + 0 by simpa using h75)
  have hZ23 := Panel.z_range legal short (i:=2) (j:=1) (d:=3)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 7 ≤ weight n 5 + 0 by simpa using h75)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Panel.tag_range short (by decide : 2 < tri.n),show tri.p 2 = 7 by rfl] at h
  have := w.far
  have := (err_pos n).trans_le w.lim
  omega

def cert4 : Dual := ⟨0x748000007480000074800000576000003a400000576000005760000057600000000000000000000000000000000000000000000000000000000000001d2000000000000000000000748000005760000000000000000000001d2000003a40000000000000748000000000000057600000000000001d200000000000003a4,0x92c0000092c0000092c0000075b00000000000000000000000000000000,0,453⟩

set_option maxHeartbeats 2000000 in
theorem lower4 {n A : ℕ} (w : Early n A) (h37 : weight n 3 ≤ weight n 7) (h57 : weight n 5 ≤ weight n 7) :
    1509*n < 1000*weight n 7 := by
  have h := score w cert4 (by decide +kernel) (by decide) (fun _ c =>
      (124 * (tri.Z 0 4 c)) +
      (93 * (tri.Z 1 4 c)) +
      (-93 * (tri.Z 1 5 c)) +
      (300 * (tri.tag 2 c)) +
      (-453))
    (by decide +kernel)
  have hZ04 := Panel.z_range legal short (i:=0) (j:=2) (d:=4)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 3 ≤ weight n 7 + 0 by simpa using h37)
  have hZ14 := Panel.z_range legal short (i:=1) (j:=2) (d:=4)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 5 ≤ weight n 7 + 0 by simpa using h57)
  have hZ15 := Panel.z_range legal short (i:=1) (j:=2) (d:=5)
    (by decide) (by decide) (by decide) (by decide) w.lim (show weight n 5 ≤ weight n 7 + 0 by simpa using h57)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Panel.tag_range short (by decide : 2 < tri.n),show tri.p 2 = 7 by rfl] at h
  have := w.far
  have := (err_pos n).trans_le w.lim
  omega

end Prefix

theorem Early.bounds {n A : ℕ} (w : Early n A) :
    weight n 3+n/2^95 < weight n 5 ∧ weight n 3+n/2^95 < weight n 7 ∧
    1449*n < 1000*weight n 5 ∧ 1509*n < 1000*weight n 7 := by
  have h35 : weight n 3+n/2^95 < weight n 5 := lt_of_not_ge (Prefix.lower0 w)
  have h : weight n 3 < weight n 5 := by omega
  have h7 : 1509*n < 1000*weight n 7 := by
    rcases le_total (weight n 7) (weight n 3) with h73|h37
    · exact Prefix.lower2 w h73 (h73.trans h.le)
    rcases le_total (weight n 7) (weight n 5) with h75|h57
    · exact Prefix.lower3 w h.le h37 h75
    exact Prefix.lower4 w h37 h57
  refine ⟨h35,?_,Prefix.lower1 w h.le,h7⟩
  have hh := count_pairs n 3
  have hu := prefix_estimate n Nat.prime_three
  have := w.far
  have := w.lim
  have := err_pos n
  unfold weight at hu h7 ⊢
  omega

end PrimeTrack

/- The weighted objective, ranks and error budget -/

namespace PrimeTrack
open Finset

def panel7 : Finset ℕ := {3,5,7,11,13,17,19}

theorem panel_mem {p : ℕ} (h : p.Prime) (hp : 2 < p) (hu : p ≤ 19) : p ∈ panel7 :=
  (show ∀ p < 20, Nat.Prime p → 2 < p → p ∈ panel7 by decide +kernel) p (by omega) h hp

theorem rise {p : ℕ} (hp : p ≤ 19) {i j : ℕ} (h : i ≤ j) :
    weight i p ≤ weight j p ∧ weight j p ≤ weight i p + p*(j-i) ∧
    weight j p ≤ weight i p + 19*(j-i) := by
  obtain ⟨ha,hb⟩ := (hits_gradual p).delta h
  have hh := Nat.mul_le_mul_left p (show hits j p ≤ hits i p + (j-i) by omega)
  rw [mul_add] at hh
  exact ⟨Nat.mul_le_mul_left _ ha,hh,hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)⟩

noncomputable def baseLine (i : ℕ) := min (weight i 5) (weight i 7)
noncomputable def highLine (i : ℕ) := max (weight i 17) (weight i 19)
noncomputable def energy (i : ℕ) :=
  i + 2^32*(highLine i - baseLine i) + 512*(weight i 13 - baseLine i)

theorem energy_zero : energy 0 = 0 := by
  simp [energy,highLine,weight,hits_zero (by decide : 2 < 17),hits_zero (by decide : 2 < 19),
    hits_zero (by decide : 2 < 13)]

theorem energy_lip (i j : ℕ) (h : i ≤ j) : energy j ≤ energy i + 2^37*(j-i) := by
  have hm : baseLine i ≤ baseLine j :=
    min_le_min (rise (by decide : 5 ≤ 19) h).1 (rise (by decide : 7 ≤ 19) h).1
  have hh : highLine j ≤ highLine i + 19*(j-i) := by
    have := (rise (by decide : 17 ≤ 19) h).2.2
    have := (rise (by decide : 19 ≤ 19) h).2.2
    unfold highLine
    omega
  have := (rise (by decide : 13 ≤ 19) h).2.1
  unfold energy
  omega

structure Phase where
  A : ℕ
  x : ℕ
  y : ℕ
  level : ℕ → ℕ

namespace Phase

def span (w : Phase) := w.x - w.y
def tol (w : Phase) := w.span / 2^95
def cost (w : Phase) := w.tol + 420*w.A
def floorLevel (w : Phase) := min (w.level 5) (w.level 7)
def top (w : Phase) := max (w.level 17) (w.level 19)
noncomputable def growth (w : Phase) (p : ℕ) : ℤ := (weight w.x p : ℤ) - weight w.y p
noncomputable def tally (w : Phase) (f : ℕ → ℤ) := ∑ i ∈ Ico w.y w.x, f i
def Below (w : Phase) (p q : ℕ) :=
  weight w.x p ≤ weight w.x q+w.tol ∧ weight w.y p ≤ weight w.y q+w.tol

structure Regular (w : Phase) : Prop where
  pos : 0 < w.A
  large : 2^250*w.A^3 ≤ w.span
  late : 1024*w.span ≤ w.y
  lim : ∀ n ≤ w.x, wide n ≤ w.A
  rare : (used w.x 2).card ≤ 3*w.A
  clean : ∀ i ∈ Ico w.y w.x, back i % 2 ≠ last i % 2
  gain : energy w.y ≤ energy w.x
  rank : ∀ p ∈ panel7, ∀ q ∈ panel7,
    (w.level p = w.level q → w.Below p q) ∧
    (w.level p < w.level q → weight w.x p+2^200*w.A^3 < weight w.y q)

namespace Regular
variable {w : Phase} (h : w.Regular)
include h

theorem size : 2^250*w.A ≤ w.span :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) w.A)).trans h.large

theorem lt : w.y < w.x := by
  have := h.pos
  have := h.size
  unfold span at *
  omega

theorem late_x : 1024*w.x ≤ 1025*w.y := by
  have := h.late
  unfold span at *
  omega

theorem err_le {n : ℕ} (hn : n ≤ w.x) : err n ≤ w.A := (err_wide n).trans (h.lim _ hn)

theorem late_bound {n : ℕ} (h₁ : w.y ≤ n) (h₂ : n ≤ w.x) : Early n w.A := by
  have := h.size
  have := h.late
  exact ⟨by omega,h.err_le h₂,((use_gradual 2).delta h₂).1.trans h.rare⟩

theorem even_free (i : ℕ) (hi : i ∈ Ico w.y w.x) : pick i ≠ 2 := by
  intro he
  obtain ⟨a,b⟩ := (two_exact i).mp he
  apply h.clean i hi
  omega

theorem le {p q : ℕ} (hp : p ∈ panel7) (hq : q ∈ panel7) (hl : w.level p ≤ w.level q) :
    w.Below p q := by
  rcases hl.eq_or_lt with he|he
  · exact (h.rank p hp q hq).1 he
  have := (h.rank p hp q hq).2 he
  have hu (r : ℕ) (hr : r ∈ panel7) := (rise
    (show r ≤ 19 by simp [panel7] at hr;omega) h.lt.le).1
  have := hu p hp
  have := hu q hq
  unfold Below
  omega

theorem gap : w.level 3 < w.floorLevel := by
  have hh := (h.late_bound h.lt.le le_rfl).bounds
  have ht : w.tol ≤ w.x/2^95 := Nat.div_le_div_right (Nat.sub_le _ _)
  apply lt_min
  · by_contra! ha
    have := (h.le (by decide : 5 ∈ panel7) (by decide : 3 ∈ panel7) ha).1
    omega
  by_contra! ha
  have := (h.le (by decide : 7 ∈ panel7) (by decide : 3 ∈ panel7) ha).1
  omega

theorem budget : 2^90*w.cost ≤ w.span := by
  have := h.size
  unfold cost tol
  omega

end Regular
end Phase
end PrimeTrack

/- Refining the ranks at successive scales -/

namespace PrimeTrack.Grid

def w (A j : ℕ) := 2^448*A^3*(2^192)^j

theorem w_succ (A j : ℕ) : w A (j+1) = 2^192*w A j := by
  rw [w,w,pow_succ (2^192 : ℕ) j,← mul_assoc,mul_comm _ (2^192)]

theorem w_low (A j : ℕ) : 2^448*A^3 ≤ w A j :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem w_pos {A : ℕ} (hA : 0 < A) (j : ℕ) : 0 < w A j :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hA)) (w_low A j)

theorem width {k : ℕ} (hk : k ≤ 448) (A j : ℕ) : 2^k*A^3 ≤ w A j :=
  (Nat.mul_le_mul_right (A^3) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans (w_low A j)

theorem crossing {G : ℕ → ℕ} {n z : ℕ} (h₀ : G 0 ≤ z) (hn : z < G n) :
    ∃ i < n, G i ≤ z ∧ z < G (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : z < G n
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    exact ⟨n,by omega,le_of_not_gt h,hn⟩

/-- Two well-separated grid steps with gain at least half the parent guarantee. -/
theorem steps {F : ℕ → ℕ} {a m d : ℕ}
    (hF : ∀ i j, i ≤ j → F j ≤ F i + 2^37*(j-i))
    (hm : 0 < m) (hd : d ≤ 128)
    (gain : d * F a + 2^192*m ≤ d * F (a + 2^192*m)) :
    ∃ x y : ℕ, a ≤ x ∧ y+m ≤ a + 2^192*m ∧ 2^140*m ≤ y-x ∧ F x ≤ F y ∧
      (2*d)*F x + m ≤ (2*d)*F (x+m) ∧ (2*d)*F y + m ≤ (2*d)*F (y+m) := by
  let t (i : ℕ) := a+i*m
  let G (i : ℕ) := 2*(d*F (t i)) + (2^192*m-i*m)
  have slope (x y : ℕ) (h : x ≤ y) : d*F y ≤ d*F x + 2^44*(y-x) := by
    have he := Nat.mul_le_mul_left d (hF x y h)
    rw [Nat.mul_add] at he
    have := Nat.mul_le_mul_right (2^37*(y-x)) hd
    omega
  have next (i : ℕ) : t (i+1) = t i + m := by
    simp only [t,Nat.add_mul,one_mul,Nat.add_assoc]
  have bound (i : ℕ) : G (i+1) ≤ G i + 2^45*m := by
    have e := slope (t i) (t i + m) (by omega)
    unfold G
    rw [next,Nat.add_mul i,one_mul]
    omega
  have rise (i : ℕ) (hi : i < 2^192) (hg : G i < G (i+1)) :
      (2*d)*F (t i) + m ≤ (2*d)*F (t i+m) := by
    have ht := Nat.mul_le_mul_right m (show i+1 ≤ 2^192 from hi)
    unfold G at hg
    rw [next] at hg
    rw [Nat.add_mul i,one_mul] at hg ht
    rw [mul_assoc,mul_assoc]
    omega
  have high : G 0 + 2^190*m < G (2^192) := by
    simp only [G,t,zero_mul,add_zero,Nat.sub_zero,Nat.sub_self]
    omega
  obtain ⟨k,hk,hl,hu⟩ := crossing (G:=G) (Nat.le_add_right _ _) high
  have mid : G 0 + 2^188*m ≤ G k := by
    have := bound k
    omega
  obtain ⟨i,hi,h₀,h₁⟩ := crossing (G:=G) (le_refl _) (show G 0 < G k by omega)
  have hmul := Nat.mul_le_mul_right m hi.le
  have ht : t i ≤ t k := Nat.add_le_add_left hmul _
  have gap : 2*(d*F (t i)) + 2^188*m ≤ 2*(d*F (t k)) := by
    unfold G at h₀ mid
    omega
  refine ⟨t i,t k,Nat.le_add_right _ _,?_,?_,?_,rise i (hi.trans hk) (h₀.trans_lt h₁),
    rise k hk (hl.trans_lt hu)⟩
  · rw [← next]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right m (show k+1 ≤ 2^192 from hk)) _
  · have := slope _ _ ht
    omega
  by_contra! he
  have := Nat.mul_le_mul_left d he.le
  omega

end PrimeTrack.Grid

namespace PrimeTrack.Grid
open Finset

def Close (s : Finset ℕ) (v r : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, r p = r q → v p ≤ v q + 512*m

/-- An empty bucket of width 32m gives a persistent split in a broad class.
    The new low bit refines the old order, possibly splitting other classes. -/
theorem bisect {s : Finset ℕ} (hs : s.card = 7) {v r : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (bad : ¬ Close s v r m) :
    ∃ R : ℕ → ℕ, (s.image r).card < (s.image R).card ∧
      ∀ p ∈ s, ∀ q ∈ s, R p < R q → r p < r q ∨ v p + 32*m < v q := by
  unfold Close at bad
  push Not at bad
  obtain ⟨p,hp,q,hq,he,hv⟩ := bad
  let bucket (t : ℕ) := (v t - v q)/(32*m)
  have size : (s.image bucket).card < (range 8).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨i,hi,empty⟩ := exists_mem_notMem_of_card_lt_card size
  have absent (t) (ht : t ∈ s) : bucket t ≠ i := fun e =>
    empty (mem_image.mpr ⟨t,ht,e⟩)
  have pos : 0 < 32*m := by omega
  have hi₀ : 0 < i := by
    have := absent q hq
    simp only [bucket,Nat.sub_self,Nat.zero_div] at this
    omega
  have hi₁ : i ≤ bucket p := by
    have h : 8 ≤ bucket p := by
      unfold bucket
      rw [Nat.le_div_iff_mul_le pos]
      omega
    exact (mem_range.mp hi).le.trans h
  let R (t : ℕ) := 2*r t + if bucket t < i then 0 else 1
  have half (t : ℕ) : R t / 2 = r t := by
    unfold R
    split <;> omega
  refine ⟨R,?_,?_⟩
  · have im : (s.image R).image (fun t => t / 2) = s.image r := by
      rw [image_image,show (fun t : ℕ => t / 2) ∘ R = r from funext half]
    rw [← im]
    apply lt_of_le_of_ne card_image_le
    intro e
    have h := card_image_iff.mp e (mem_image_of_mem R hp) (mem_image_of_mem R hq)
      ((half p).trans (he.trans (half q).symm))
    have hq₀ : bucket q < i := by simpa [bucket] using hi₀
    unfold R at h
    rw [if_neg hi₁.not_gt,if_pos hq₀,he] at h
    omega
  intro x hx y hy hxy
  by_cases h : r x < r y
  · exact .inl h
  right
  have h' : bucket x < i ∧ i < bucket y := by
    have := absent y hy
    unfold R at hxy
    split_ifs at hxy <;> omega
  have h₁ := (Nat.div_lt_iff_lt_mul pos).mp h'.1
  have h₂ := (Nat.le_div_iff_mul_le pos).mp (show i+1 ≤ bucket y from h'.2)
  rw [Nat.add_mul,one_mul] at h₂
  have := Nat.mul_pos hi₀ pos
  omega

def Gaps (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (A a b : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, r p < r q → f b p + 2^200*A^3 < f a q

def Window (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (F : ℕ → ℕ) (A a b : ℕ) : Prop :=
  ∃ x y : ℕ, a ≤ x ∧ y ≤ b ∧ 2^390*A^3 ≤ y-x ∧ F x ≤ F y ∧
    ∃ r : ℕ → ℕ, ∀ p ∈ s, ∀ q ∈ s,
      (r p = r q → f x p ≤ f x q+(y-x)/2^95 ∧ f y p ≤ f y q+(y-x)/2^95) ∧
      (r p < r q → f y p+2^200*A^3 < f x q)

variable {s : Finset ℕ} {f : ℕ → ℕ → ℕ} {F : ℕ → ℕ}

theorem extract_aux (hs : s.card = 7)
    (hf : ∀ p ∈ s, ∀ i j, i ≤ j → f i p ≤ f j p ∧ f j p ≤ f i p + 19*(j-i))
    (hF : ∀ i j, i ≤ j → F j ≤ F i + 2^37*(j-i)) {A : ℕ} (hA : 0 < A)
    (j : ℕ) (a d : ℕ) (r : ℕ → ℕ) (hd : d * 2^j ≤ 128)
    (hc : 7 ≤ (s.image r).card + j) (hg : Gaps s f A a (a+w A j) r)
    (gain : d*F a+w A j ≤ d*F (a+w A j)) : Window s f F A a (a+w A j) := by
  induction j generalizing a d r with
  | zero =>
    have hi : Set.InjOn r s := card_image_iff.mp (le_antisymm card_image_le (by omega))
    refine ⟨a,a+w A 0,le_rfl,le_rfl,?_,?_,r,?_⟩
    · rw [Nat.add_sub_cancel_left]
      exact width (by decide : 390 ≤ 448) A 0
    · have := w_pos hA 0
      by_contra! he
      have := Nat.mul_le_mul_left d he.le
      omega
    intro p hp q hq
    refine ⟨fun e => ?_,hg _ hp _ hq⟩
    rw [hi hp hq e]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | succ j ih =>
    rw [w_succ] at hg gain ⊢
    let m := w A j
    have hm : 0 < m := w_pos hA j
    have hd' : 2*d * 2^j ≤ 128 := by
      rw [pow_succ] at hd
      rwa [mul_comm 2 d,mul_assoc,mul_comm 2 (2^j)]
    have hd₀ : d ≤ 128 :=
      (Nat.le_mul_of_pos_right d (Nat.pow_pos (by decide : 0 < 2))).trans hd
    have small : 2^200*A^3 ≤ m := width (by decide : 200 ≤ 448) A j
    have descend (z : ℕ) (ha : a ≤ z) (hb : z+m ≤ a+2^192*m)
        (hz : (2*d)*F z + m ≤ (2*d)*F (z+m)) (bad : ¬ Close s (f z) r m) :
        Window s f F A a (a+2^192*m) := by
      obtain ⟨R,more,splitR⟩ := bisect hs hm bad
      have gaps : Gaps s f A z (z+m) R := by
        intro p hp q hq h
        rcases splitR _ hp _ hq h with h'|h'
        · have ep := (hf p hp _ _ hb).1
          have eq := (hf q hq _ _ ha).1
          have e : f (a+2^192*m) p + 2^200*A^3 < f a q := hg _ hp _ hq h'
          omega
        have e := (hf p hp z (z+m) (by omega)).2
        omega
      obtain ⟨x,y,hx,hy,h⟩ := ih z (2*d) R hd' (by omega) gaps hz
      exact ⟨x,y,ha.trans hx,hy.trans hb,h⟩
    obtain ⟨x,y,hx,hy,span,score,gx,gy⟩ := steps hF hm hd₀ gain
    by_cases cx : Close s (f x) r m
    swap
    · exact descend x hx (by omega) gx cx
    by_cases cy : Close s (f y) r m
    swap
    · exact descend y (by omega) hy gy cy
    have len : 2^390*A^3 ≤ m := width (by decide : 390 ≤ 448) A j
    have fine : 512*m ≤ (y-x)/2^95 := by
      rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
      omega
    refine ⟨x,y,hx,by omega,len.trans (by omega),score,r,?_⟩
    intro p hp q hq
    refine ⟨fun h => ⟨(cx _ hp _ hq h).trans (Nat.add_le_add_left fine _),
      (cy _ hp _ hq h).trans (Nat.add_le_add_left fine _)⟩,?_⟩
    intro h
    have ep := (hf p hp y (a+2^192*m) (by omega)).1
    have eq := (hf q hq _ _ hx).1
    have e : f (a+2^192*m) p + 2^200*A^3 < f a q := hg _ hp _ hq h
    omega

theorem extract (s : Finset ℕ) (hs : s.card = 7) (f : ℕ → ℕ → ℕ) (F : ℕ → ℕ)
    (hf : ∀ p ∈ s, ∀ i j, i ≤ j → f i p ≤ f j p ∧ f j p ≤ f i p + 19*(j-i))
    (hF : ∀ i j, i ≤ j → F j ≤ F i + 2^37*(j-i)) {A a : ℕ} (hA : 0 < A)
    (gain : 2*F a + w A 6 ≤ 2*F (a+w A 6)) :
    ∃ x y : ℕ, a ≤ x ∧ y ≤ a+w A 6 ∧ 2^390*A^3 ≤ y-x ∧ F x ≤ F y ∧
      ∃ r : ℕ → ℕ, ∀ p ∈ s, ∀ q ∈ s,
        (r p = r q → f x p ≤ f x q+(y-x)/2^95 ∧ f y p ≤ f y q+(y-x)/2^95) ∧
        (r p < r q → f y p+2^200*A^3 < f x q) := by
  apply extract_aux hs hf hF hA 6 a 2 (fun _ => 0) (by decide) _ _ gain
  · have h := (card_pos.mpr ((card_pos.mp (show 0 < s.card from by omega)).image
      (fun _ => (0 : ℕ))))
    omega
  intro p _ q _ h
  exact (lt_irrefl _ h).elim

end PrimeTrack.Grid

/- Finding a late block without parity defects -/

namespace PrimeTrack
open Finset

private theorem block_budget (G : ℕ → ℕ) (s : Finset ℕ) (w p k : ℕ) (hz : G 0 = 0)
    (step : ∀ i < k, G (i*w+w) ≤ G (i*w) + w + if i ∈ s then p else 0) :
    G (k*w) ≤ k*w + ((range k).filter (· ∈ s)).card * p := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have hi := ih (fun i h => step i (Nat.lt_succ_of_lt h))
    have he := step k (Nat.lt_succ_self _)
    have hn : k ∉ (range k).filter (· ∈ s) := by simp
    rw [Nat.succ_mul,range_add_one,filter_insert]
    by_cases h : k ∈ s
    · rw [if_pos h,card_insert_of_notMem hn,add_mul,one_mul]
      rw [if_pos h] at he
      omega
    rw [if_neg h]
    rw [if_neg h] at he
    omega

/-- One late block has no parity defects and retains at least half its length in gain. -/
theorem good_block {A : ℕ} (hA : 0 < A) (F : ℕ → ℕ) (hz : F 0 = 0) (hl : ∀ i, i ≤ F i)
    (hf : ∀ i j, i ≤ j → F j ≤ F i + 2^37*(j-i)) :
    let N := 2^1655*A^4
    let W := 2^1600*A^3
    (defects N).card ≤ 18*A →
      ∃ a, 1024*W ≤ a ∧ a+W ≤ N ∧ 2*F a+W ≤ 2*F (a+W) ∧
        ∀ i ∈ Finset.Ico a (a+W), back i % 2 ≠ last i % 2 := by
  intro N W hd
  let K := 2^55*A
  have hN : K*W = N := by
    change 2^55*A*(2^1600*A^3) = 2^1655*A^4
    rw [mul_mul_mul_comm,←pow_add,←pow_succ' A 3]
  have hw : 0 < W := Nat.mul_pos (Nat.two_pow_pos 1600) (Nat.pow_pos hA)
  let S := range 1024 ∪ (defects N).image (· / W)
  have hs : S.card ≤ 1024+18*A := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hd))
    exact (card_range _).le
  by_contra no
  have hstep (k : ℕ) (hk : k < K) :
      2*F (k*W+W) ≤ 2*F (k*W) + W + if k ∈ S then 2^38*W else 0 := by
    by_cases hb : k ∈ S
    · rw [if_pos hb]
      have h := hf (k*W) (k*W+W) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left] at h
      omega
    rw [if_neg hb,add_zero]
    have hstart : 1024 ≤ k :=
      le_of_not_gt fun h => hb (mem_union_left _ (mem_range.mpr h))
    have hend : k*W+W ≤ N := by
      rw [←hN,←Nat.succ_mul]
      exact Nat.mul_le_mul_right W hk
    by_contra! he
    apply no
    refine ⟨k*W,Nat.mul_le_mul_right W hstart,hend,he.le,?_⟩
    intro i hi hd'
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have hm : i ∈ defects N := mem_filter.mpr ⟨mem_range.mpr (up.trans_le hend),hd'⟩
    have hk' : i/W = k := Nat.div_eq_of_lt_le lo (by rw [Nat.succ_mul]; exact up)
    exact hb (mem_union_right _ (mem_image.mpr ⟨i,hm,hk'⟩))
  have hb := block_budget (fun i => 2*F i) S W (2^38*W) K (by simp [hz]) hstep
  have hc : ((range K).filter (· ∈ S)).card ≤ S.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have hsmall : ((range K).filter (· ∈ S)).card * 2^38 < K := by
    unfold K at hc ⊢
    omega
  have hu := Nat.mul_lt_mul_of_pos_right hsmall hw
  rw [mul_assoc] at hu
  have := hl (K*W)
  omega

end PrimeTrack

/- A counterexample forces a regular interval -/

namespace PrimeTrack
open Finset

theorem window_from {A : ℕ} (hp : 0 < A) :
    let N := 2^1655*A^4
    (∀ n ≤ N, wide n ≤ A) → (used N 2).card ≤ 3*A → ∃ w : Phase, w.Regular := by
  intro N hA hu
  have hh : (defects N).card ≤ 18*A := by
    have := defect_bound N
    have := (err_wide N).trans (hA N le_rfl)
    omega
  obtain ⟨a,ha,hb,hg,hc⟩ := good_block hp energy energy_zero
    (fun i => by unfold energy;omega) energy_lip hh
  have hw : Grid.w A 6 = 2^1600*A^3 := by
    rw [Grid.w,mul_right_comm,←pow_mul,←pow_add]
  rw [← hw] at ha hb hg hc
  have h' (p : ℕ) (hm : p ∈ panel7) (i j : ℕ) (h : i ≤ j) :
      weight i p ≤ weight j p ∧ weight j p ≤ weight i p + 19*(j-i) := by
    have hu := rise (show p ≤ 19 by simp [panel7] at hm;omega) h
    exact ⟨hu.1,hu.2.2⟩
  obtain ⟨y,x,hy,hx,hs,hf,r,hr⟩ :=
    Grid.extract panel7 (by decide) weight energy h' energy_lip hp hg
  have ht : x ≤ N := hx.trans hb
  refine ⟨⟨A,x,y,r⟩,hp,?_,?_,fun _ h => hA _ (h.trans ht),
    ((use_gradual 2).delta ht).1.trans hu,?_,hf,?_⟩
  · exact (Nat.mul_le_mul_right (A^3)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 250 ≤ 390))).trans hs
  · exact (Nat.mul_le_mul_left 1024 (show x-y ≤ Grid.w A 6 by omega)).trans (ha.trans hy)
  · intro i hi
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hi
    exact hc i (mem_Ico.mpr ⟨hy.trans hl,hu'.trans_le hx⟩)
  intro p hp q hq
  have ht' := hr p hp q hq
  exact ⟨fun he => (ht'.1 he).symm,ht'.2⟩

end PrimeTrack

/- Checking many inequalities simultaneously -/

namespace PrimeTrack
namespace Pack

/-- Base for all tables. -/
def R : ℕ := 4294967296
theorem rpos : 0 < R := by decide
theorem rp1 : 1 < R := by decide
theorem rpow (n : ℕ) : 0 < R^n := Nat.pow_pos rpos

def digit (v i : ℕ) := (v / R^i) % R

theorem digit_slot (v i : ℕ) : digit v i = slot v i := by
  rw [digit,slot,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem digit_lt (v i : ℕ) : digit v i < R := Nat.mod_lt _ rpos

theorem digit_zero (v : ℕ) : digit v 0 = v % R := by rw [digit,pow_zero,Nat.div_one]

theorem digit_shift (v i j : ℕ) : digit (v / R^i) j = digit v (i+j) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]

theorem digit_succ (v i : ℕ) : digit v (i+1) = digit (v/R) i := by
  rw [add_comm,← digit_shift,pow_one]

theorem digit_mod (v n : ℕ) {i : ℕ} (hi : i < n) : digit (v % R^n) i = digit v i := by
  have he : digit v i = v % R^(i+1) / R^i := by
    rw [pow_succ,Nat.mod_mul_right_div_self,digit]
  rw [he]
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow R hi)]

theorem digit_and (v w i : ℕ) : digit (v &&& w) i = digit v i &&& digit w i := by
  simp only [digit_slot,slot,Nat.shiftRight_and_distrib,show 4294967296 = 2^32 by rfl,
    Nat.and_mod_two_pow]

theorem digit_or (v w i : ℕ) : digit (v ||| w) i = digit v i ||| digit w i := by
  simp only [digit_slot,slot,Nat.shiftRight_or_distrib,show 4294967296 = 2^32 by rfl,
    Nat.or_mod_two_pow]

theorem digit_xor (v w i : ℕ) : digit (v ^^^ w) i = digit v i ^^^ digit w i := by
  simp only [digit_slot,slot,Nat.shiftRight_xor_distrib,show 4294967296 = 2^32 by rfl,
    Nat.xor_mod_two_pow]

theorem noCarry {a b : ℕ} (h : digit a 0 + digit b 0 < R) :
    (a+b)/R = a/R + b/R := by
  rw [digit_zero,digit_zero] at h
  rw [Nat.add_div rpos,if_neg h.not_ge,add_zero]

theorem digit_sum {a b i : ℕ} (h : ∀ j ≤ i, digit a j + digit b j < R) :
    digit (a+b) i = digit a i + digit b i := by
  induction i generalizing a b with
  | zero =>
    have h' := h 0 le_rfl
    simp only [digit_zero] at h' ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h']
  | succ i ih =>
    rw [digit_succ,noCarry (h 0 (Nat.zero_le _)),digit_succ a,digit_succ b]
    exact ih (fun j hj => by rw [← digit_succ,← digit_succ];exact h _ (by omega))

theorem sub_step {a b : ℕ} (h : b ≤ a) (hu : b % R ≤ a % R) :
    (a-b)%R = a%R-b%R ∧ (a-b)/R = a/R-b/R := by
  have hl := Nat.div_le_div_right (c:=R) h
  have he : a%R-b%R + R*(a/R-b/R) = a-b := by
    rw [Nat.mul_sub]
    have hh := Nat.mul_le_mul_left R hl
    have := Nat.div_add_mod a R
    have := Nat.div_add_mod b R
    omega
  exact ((Nat.div_mod_unique rpos).mpr ⟨he,
    (Nat.sub_le _ _).trans_lt (Nat.mod_lt _ rpos)⟩).symm

theorem digit_sub {a b i : ℕ} (he : b ≤ a) (h : ∀ j ≤ i, digit b j ≤ digit a j) :
    digit (a-b) i = digit a i - digit b i := by
  have h0 := h 0 (Nat.zero_le _)
  rw [digit_zero,digit_zero] at h0
  induction i generalizing a b with
  | zero =>
    rw [digit_zero,digit_zero,digit_zero]
    exact (sub_step he h0).1
  | succ i ih =>
    rw [digit_succ,(sub_step he h0).2,digit_succ a,digit_succ b]
    apply ih (Nat.div_le_div_right he)
    · intro j hj
      rw [← digit_succ,← digit_succ]
      exact h _ (by omega)
    · simpa only [digit_succ,digit_zero] using h 1 (by omega)

def spread (n m v : ℕ) := v * ((R^(n*m)-1)/(R^n-1))

theorem geom (n m : ℕ) :
    R^(n*m)-1 = (R^n-1) * ((R^(n*m)-1)/(R^n-1)) := by
  have h : R^n-1 ∣ R^(n*m)-1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  exact (Nat.mul_div_cancel' h).symm

theorem spread_succ {n : ℕ} (hn : 0 < n) (m v : ℕ) :
    spread n (m+1) v = v + R^n * spread n m v := by
  have h : (R^(n*(m+1))-1)/(R^n-1) = 1 + R^n*((R^(n*m)-1)/(R^n-1)) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt (one_lt_pow₀ rp1 hn.ne'))
    rw [mul_add (R^n-1) 1,mul_one,mul_left_comm (R^n-1),← geom n m,Nat.mul_sub,Nat.mul_succ,
      pow_add,mul_one,mul_comm (R^(n*m))]
    have hi := Nat.le_mul_of_pos_right (R^n) (rpow (n*m))
    have := rpow n
    omega
  rw [spread,spread,h,mul_add,mul_one,mul_left_comm]

theorem spread_digit {n m v i : ℕ} (hn : 0 < n) (hv : v < R^n) (hi : i < n*m) :
    digit (spread n m v) i = digit v (i%n) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [spread_succ hn]
    by_cases h : i < n
    · rw [Nat.mod_eq_of_lt h,← digit_mod _ n h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [← digit_shift,Nat.add_mul_div_left _ _ (rpow n),Nat.div_eq_of_lt hv,zero_add,
      Nat.add_mod_left]
    exact ih (by rw [Nat.mul_succ] at hi;omega)

def flat (n v : ℕ) := spread 1 n v

theorem flat_digit {n v i : ℕ} (hv : v < R) (hi : i < n) : digit (flat n v) i = v := by
  rw [flat,spread_digit (by decide) (by simpa using hv) (by simpa using hi),Nat.mod_one,
    digit_zero,Nat.mod_eq_of_lt hv]

end Pack
end PrimeTrack

namespace PrimeTrack
namespace Pack

def paint (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i s => s + R^i * f i) n

theorem paint_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < R) : paint n f < R^n := by
  induction n with
  | zero => simp [paint]
  | succ n ih =>
    change paint n f + R^n * f n < _
    have hi := ih fun i e => h i (by omega)
    have hh := Nat.mul_le_mul_left (R^n) (h n (by omega))
    rw [Nat.mul_succ] at hh
    rw [pow_succ]
    omega

theorem paint_digit {n i : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < R) (hi : i < n) :
    digit (paint n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : ∀ j < n, f j < R := fun j e => h j (by omega)
    change digit (paint n f + R^n * f n) i = _
    by_cases he : i < n
    · rw [← digit_mod _ n he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (paint_lt hh)]
      exact ih hh he
    have := show i=n by omega
    subst i
    rw [digit,Nat.add_mul_div_left _ _ (rpow n),Nat.div_eq_of_lt (paint_lt hh),zero_add,
      Nat.mod_eq_of_lt (h _ hi)]

def flag (b : Bool) : ℕ := if b then 4294967295 else 0

theorem flag_lt (b : Bool) : flag b < R := by cases b <;> decide

theorem digit0 (i : ℕ) : digit 0 i = 0 := by simp [digit]

theorem digit_rep {n m v i : ℕ} (hn : 0 < n) (hi : i < n*m) :
    digit (spread n m (v % R^n)) i = digit v (i%n) := by
  rw [spread_digit hn (Nat.mod_lt _ (rpow n)) hi,digit_mod _ _ (Nat.mod_lt _ hn)]

theorem full_and {v : ℕ} (hv : v < R) : 4294967295 &&& v = v := by
  rw [Nat.and_comm,show 4294967295=2^32-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hv

theorem flag_or (b c : Bool) : flag b ||| flag c = flag (b || c) := by
  cases b <;> cases c <;> decide

theorem flag_and (b c : Bool) : flag b &&& flag c = flag (b && c) := by
  cases b <;> cases c <;> decide

def mux (t x y : ℕ) := (t &&& x) ||| ((t ^^^ y) &&& y)

theorem mux_digit {t i : ℕ} {b : Bool} (ht : digit t i = flag b) (x y : ℕ) :
    digit (mux t x y) i = if b then digit x i else digit y i := by
  rw [mux,digit_or,digit_and,digit_and,digit_xor,ht]
  cases b
  · simp [flag]
  simp only [flag,if_true,full_and (digit_lt _ _)]
  have he : (4294967295 ^^^ digit y i) &&& digit y i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_xor,show 4294967295=2^32-1 by rfl,
      Nat.testBit_two_pow_sub_one]
    by_cases h : j < 32
    · cases e : (digit y i).testBit j <;> simp [h]
    have hi := Nat.testBit_lt_two_pow (show digit y i < 2^j from
      lt_of_lt_of_le (show digit y i < 2^32 from digit_lt _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi]
  rw [he,Nat.or_zero]

def small (n v : ℕ) : Bool := v &&& flat n 268435455 == v

theorem small_digit {n v i : ℕ} (h : small n v) (hi : i < n) :
    digit v i < 268435456 := by
  have he := congrArg (fun j => digit j i) (eq_of_beq h)
  rw [digit_and,flat_digit (by decide) hi] at he
  exact he ▸ Nat.lt_succ_of_le Nat.and_le_right

def cut (n v : ℕ) := flat (n+1) 2147483647 - v % R^n

theorem cut_digit {n v i : ℕ} (h : ∀ j < n, digit v j ≤ 2147483647) (hi : i < n) :
    digit (cut n v) i = 2147483647 - digit v i := by
  have hl : R^n ≤ flat (n+1) 2147483647 := by
    have t := flat_digit (v:=2147483647) (by decide) (show n < n+1 by omega)
    by_contra! he
    rw [digit,Nat.div_eq_of_lt he,Nat.zero_mod] at t
    contradiction
  rw [cut,digit_sub ((Nat.mod_lt _ (rpow n)).le.trans hl),
    flat_digit (by decide) (by omega),digit_mod _ n hi]
  intro j hj
  rw [digit_mod _ n (by omega),flat_digit (by decide) (by omega)]
  exact h j (by omega)

theorem guard_le {v i : ℕ} (h : digit v i &&& 2147483648 = 2147483648) :
    2147483648 ≤ digit v i := h ▸ Nat.and_le_left

def test (n u m : ℕ) : Bool :=
  let B := flat n 2147483648 &&& m
  u &&& B == B

theorem test_le {n u m i : ℕ} (h : test n u m) (hi : i < n) (he : digit m i = flag true) :
    2147483648 ≤ digit u i := by
  have e := congrArg (fun j => digit j i) (eq_of_beq h)
  have e' : digit (flat n 2147483648 &&& m) i = 2147483648 := by
    rw [digit_and,flat_digit (by decide) hi,he]
    decide
  rw [digit_and,e'] at e
  exact guard_le e

end Pack
end PrimeTrack

namespace PrimeTrack
open Pack

/- Position i has row i modulo 2^k, column i modulo (2^n+1).
    Gaps in this layout are harmless and make both axes periodic. -/
namespace Panel

def rows (a : Panel) := 2^a.k
def cols (a : Panel) := 2^a.n
def size (a : Panel) := a.rows * (a.cols+1)

theorem rows_pos (a : Panel) : 0 < a.rows := Nat.two_pow_pos _

theorem locate {a : Panel} (h : a.Good) {b c : ℕ} (hb : b < a.rows) (hc : c < a.cols) :
    ∃ i < a.size, i % a.rows = b ∧ i % (a.cols+1) = c := by
  have hn := a.rows_pos
  have hd : a.rows ∣ a.cols := Nat.pow_dvd_pow 2 h.1
  let j := (a.rows + b - c%a.rows)%a.rows
  have hj : j < a.rows := Nat.mod_lt _ hn
  refine ⟨c + (a.cols+1)*j,?_,?_,?_⟩
  · have e := Nat.mul_le_mul_left (a.cols+1) hj
    rw [Nat.mul_succ,mul_comm _ a.rows] at e
    unfold size
    omega
  · obtain ⟨t,ht⟩ := dvd_mul_of_dvd_left hd j
    rw [Nat.add_mul,one_mul,add_comm (a.cols*j),← add_assoc,ht,Nat.add_mul_mod_self_left]
    have hl := Nat.mod_lt c hn
    unfold j
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,show c%a.rows + (a.rows+b-c%a.rows) = a.rows+b by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt hb]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

def byRow (a : Panel) (v : ℕ) := spread a.rows (a.cols+1) (v % R^a.rows)
def byCol (a : Panel) (v : ℕ) := spread (a.cols+1) a.rows (v % R^(a.cols+1))

theorem byRow_digit {a : Panel} {i : ℕ} (hi : i < a.size) (v : ℕ) :
    digit (a.byRow v) i = digit v (i%a.rows) := digit_rep a.rows_pos hi

theorem byCol_digit {a : Panel} {i : ℕ} (hi : i < a.size) (v : ℕ) :
    digit (a.byCol v) i = digit v (i%(a.cols+1)) :=
  digit_rep (Nat.succ_pos _) (by rwa [mul_comm])

def stripe (a : Panel) (j : ℕ) :=
  a.byRow (paint a.rows fun b => flag (b.testBit j)) |||
  a.byCol (paint (a.cols+1) fun c => flag (c.testBit j))

theorem stripe_digit {a : Panel} {i : ℕ} (hi : i < a.size) (j : ℕ) :
    digit (a.stripe j) i =
    flag (((i%a.rows) ||| (i%(a.cols+1))).testBit j) := by
  rw [stripe,digit_or,byRow_digit hi,byCol_digit hi,
    paint_digit (fun _ _ => flag_lt _) (Nat.mod_lt _ a.rows_pos),
    paint_digit (fun _ _ => flag_lt _) (Nat.mod_lt _ (Nat.succ_pos _)),
    flag_or,Nat.testBit_or]

def possible (a : Panel) (s f : ℕ) :=
  a.byRow (paint a.rows fun b => flag (!b.testBit s)) &&&
  a.byCol (paint (a.cols+1) fun c => flag (c != a.cols && (s == a.k || c.testBit s) && (c &&& f == 0)))

theorem possible_digit {a : Panel} {s f i : ℕ} (hi : i < a.size)
    (hc : i%(a.cols+1) < a.cols) (h : (i%a.rows).testBit s = false)
    (h' : s=a.k ∨ (i%(a.cols+1)).testBit s)
    (h'' : (i%(a.cols+1)) &&& f = 0) :
    digit (a.possible s f) i = flag true := by
  rw [possible,digit_and,byRow_digit hi,byCol_digit hi,
    paint_digit (fun _ _ => flag_lt _) (Nat.mod_lt _ a.rows_pos),
    paint_digit (fun _ _ => flag_lt _) (Nat.mod_lt _ (Nat.succ_pos _)),
    flag_and,h]
  rcases h' with h'|h' <;> simp [h',h'',bne_iff_ne.mpr hc.ne]

def waterfall (a : Panel) (pay : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,j => pay j
  | k+1,j => mux (a.stripe j) (a.waterfall pay k (j+1)) (pay j)

theorem waterfall_digit {a : Panel} {i : ℕ} (hi : i < a.size) (pay : ℕ → ℕ) (k j : ℕ) :
    digit (a.waterfall pay k j) i =
    digit (pay (j + hole k (((i%a.rows) ||| (i%(a.cols+1))) >>> j))) i := by
  induction k generalizing j with
  | zero => simp [waterfall,hole]
  | succ k ih =>
    rw [waterfall,mux_digit (stripe_digit hi j),hole]
    have h0 (m : ℕ) : (m >>> j).testBit 0 = m.testBit j := by
      rw [Nat.testBit_shiftRight,add_zero]
    have h1 (m : ℕ) : (m >>> j)/2 = m >>> (j+1) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_succ]
    rw [h0,h1]
    split
    · rw [ih,add_assoc,add_comm 1]
    rw [add_zero]

end Panel
end PrimeTrack

namespace PrimeTrack
open Pack

namespace Dual

def lane (d : Dual) (a : Panel) (s : ℕ) :=
  (d.pot / R^(s*a.rows)) % R^a.rows

def entered (d : Dual) (a : Panel) (s : ℕ) := a.byRow (d.lane a s)

def acted (d : Dual) (a : Panel) (s : ℕ) :=
  a.byCol (spread a.rows (a.cols/a.rows+1) (d.lane a s))

def departed (d : Dual) (a : Panel) := a.waterfall (d.acted a) a.k 0

def cost (d : Dual) (a : Panel) :=
  cut a.size (d.departed a + flat a.size d.base)

def income (d : Dual) (a : Panel) (s : ℕ) :=
  d.entered a s + a.byCol d.price + flat a.size (slot d.adjust s)

def bounds (d : Dual) (a : Panel) : Bool :=
  Nat.blt d.base 268435456 && small ((a.k+1)*a.rows) d.pot &&
    small (a.cols+1) d.price && small (a.k+1) d.adjust

def batch (d : Dual) (a : Panel) (ban : ℕ → ℕ) : Bool :=
  d.bounds a && everyN (a.k+1) fun s =>
    test a.size (d.income a s + d.cost a) (a.possible s (ban s))

theorem lane_digit (d : Dual) (a : Panel) (s : ℕ) {b : ℕ} (hb : b < a.rows) :
    digit (d.lane a s) b = d.V a.k s b := by
  rw [lane,digit_mod _ _ hb,digit_shift,digit_slot]; rfl

theorem entered_digit (d : Dual) {a : Panel} {i : ℕ} (hi : i < a.size) (s : ℕ) :
    digit (d.entered a s) i = d.V a.k s (i%a.rows) := by
  rw [entered,Panel.byRow_digit hi,lane_digit d a s (Nat.mod_lt _ a.rows_pos)]

theorem acted_digit (d : Dual) {a : Panel} {i : ℕ} (hi : i < a.size) (s : ℕ) :
    digit (d.acted a s) i = d.V a.k s (i%(a.cols+1)%a.rows) := by
  have hx : i%(a.cols+1) < a.rows*(a.cols/a.rows+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod a.cols a.rows
    have := Nat.mod_lt a.cols a.rows_pos
    have := Nat.mod_lt i (by omega : 0 < a.cols+1)
    omega
  rw [acted,Panel.byCol_digit hi,spread_digit a.rows_pos (show d.lane a s < R^a.rows from Nat.mod_lt _ (rpow _)) hx,
    lane_digit d a s (Nat.mod_lt _ a.rows_pos)]

theorem departed_digit (d : Dual) {a : Panel} {i : ℕ} (hi : i < a.size) :
    digit (d.departed a) i =
    d.V a.k (a.shift (i%a.rows) (i%(a.cols+1))) (i%(a.cols+1)%a.rows) := by
  rw [departed,Panel.waterfall_digit hi,zero_add,Nat.shiftRight_zero,d.acted_digit hi]
  rfl

theorem bounds_all {a : Panel} {d : Dual} (h : d.bounds a) :
    d.base < 268435456 ∧
    (∀ s ≤ a.k, ∀ b < a.rows, d.V a.k s b < 268435456) ∧
    (∀ c ≤ a.cols, slot d.price c < 268435456) ∧
    (∀ s ≤ a.k, slot d.adjust s < 268435456) := by
  simp only [bounds,Bool.and_eq_true,Nat.blt_eq] at h
  refine ⟨h.1.1.1,?_,?_,?_⟩
  · intro s hs b hb
    have he := Nat.mul_le_mul_right a.rows (Nat.succ_le_succ hs)
    rw [Nat.succ_mul s] at he
    rw [V,← digit_slot]
    exact small_digit h.1.1.2 (show s*a.rows+b < a.k.succ*a.rows by omega)
  · intro c hc
    rw [← digit_slot]
    exact small_digit h.1.2 (by omega)
  intro s hs
  rw [← digit_slot]
  exact small_digit h.2 (by omega)

theorem debit {a : Panel} {d : Dual} (h : d.bounds a) {i : ℕ} (hi : i < a.size) :
    digit (d.cost a) i = 2147483647 - (digit (d.departed a) i + d.base) ∧
    digit (d.departed a) i + d.base ≤ 2147483647 := by
  obtain ⟨hb,hv,_⟩ := bounds_all h
  have hl (j : ℕ) (hj : j < a.size) : digit (d.departed a) j + d.base ≤ 2147483647 := by
    rw [d.departed_digit hj]
    have ht := hv _ (hole_spec a.k ((j%a.rows) ||| (j%(a.cols+1)))).1 _
      (Nat.mod_lt (j%(a.cols+1)) a.rows_pos)
    unfold Panel.shift
    omega
  have ht : d.base < R := by unfold R;omega
  have hh (j : ℕ) (hj : j < a.size) :
      digit (d.departed a + flat a.size d.base) j = digit (d.departed a) j + d.base := by
    rw [digit_sum,flat_digit ht hj]
    intro l he
    rw [flat_digit ht (he.trans_lt hj)]
    exact (hl _ (he.trans_lt hj)).trans_lt (by decide)
  refine ⟨?_,hl _ hi⟩
  rw [cost,cut_digit _ hi,hh i hi]
  intro j hj
  rw [hh j hj]
  exact hl _ hj

theorem credit {a : Panel} {d : Dual} (h : d.bounds a)
    {s : ℕ} (hs : s ≤ a.k) {i : ℕ} (hi : i < a.size) :
    digit (d.income a s) i =
    d.V a.k s (i%a.rows) + slot d.price (i%(a.cols+1)) + slot d.adjust s ∧
    digit (d.income a s) i < 2147483648 := by
  obtain ⟨_,hv,hw,hb⟩ := bounds_all h
  have hb' := hb s hs
  have ht : slot d.adjust s < R := by unfold R;omega
  have hh (j : ℕ) (hj : j < a.size) :
      digit (d.entered a s + a.byCol d.price) j =
      d.V a.k s (j%a.rows) + slot d.price (j%(a.cols+1)) := by
    rw [digit_sum,d.entered_digit hj,Panel.byCol_digit hj,digit_slot]
    intro l he
    rw [d.entered_digit (he.trans_lt hj),Panel.byCol_digit (he.trans_lt hj),digit_slot]
    have := hv s hs _ (Nat.mod_lt l a.rows_pos)
    have := hw (l%(a.cols+1)) (Nat.le_of_lt_succ (Nat.mod_lt l (by omega : 0 < a.cols+1)))
    unfold R
    omega
  have he (l : ℕ) (hl : l ≤ i) :
      digit (d.entered a s + a.byCol d.price) l + digit (flat a.size (slot d.adjust s)) l <
        2147483648 := by
    rw [hh l (hl.trans_lt hi),flat_digit ht (hl.trans_lt hi)]
    have := hv s hs _ (Nat.mod_lt l a.rows_pos)
    have := hw (l%(a.cols+1)) (Nat.le_of_lt_succ (Nat.mod_lt l (by omega : 0 < a.cols+1)))
    omega
  rw [income,digit_sum (fun l hl => (he l hl).trans (by decide))]
  exact ⟨by rw [hh i hi,flat_digit ht hi],he _ le_rfl⟩

theorem certify {a : Panel} (ha : a.Good) {d : Dual} {ban : ℕ → ℕ}
    (h : d.batch a ban) : d.check a ban := by
  rw [batch,Bool.and_eq_true,everyN_iff] at h
  refine everyN_iff.mpr fun s hs => everyN_iff.mpr fun b hb => ?_
  by_cases he : b.testBit s = true
  · simp [he]
  have h0 := Bool.eq_false_iff.mpr he
  rw [h0,Bool.false_or]
  refine everyN_iff.mpr fun c hc => ?_
  by_cases h1 : s=a.k ∨ c.testBit s
  · by_cases h2 : c &&& ban s = 0
    · obtain ⟨i,hi,hi₁,hi₂⟩ := Panel.locate ha hb hc
      have hh := test_le (h.2 s hs) hi (a.possible_digit hi (by rwa [hi₂]) (by rwa [hi₁])
        (by rwa [hi₂]) (by rwa [hi₂]))
      have hs' := Nat.le_of_lt_succ hs
      rw [digit_sum,(credit h.1 hs' hi).1,(debit h.1 hi).1] at hh
      · have hu := (debit h.1 hi).2
        rw [d.departed_digit hi,hi₁,hi₂] at hu hh
        rw [Bool.or_eq_true]
        right
        rw [Nat.blt_eq]
        change d.V a.k (a.shift b c) (c%a.rows) + d.base <
            d.V a.k s b + slot d.price c + slot d.adjust s
        omega
      intro j hj
      have hh := hj.trans_lt hi
      rw [(debit h.1 hh).1]
      have := (credit h.1 hs' hh).2
      unfold R
      omega
    simp [h2]
  simp only [not_or] at h1
  simp [h1.1,h1.2]

end Dual
end PrimeTrack

namespace PrimeTrack
open Pack

/-- Incidence table for all masks containing d. -/
def stencil (d v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => (R^(2^k) + (if d.testBit k then 0 else 1)) * stencil d v k

def hasMarks (d m k : ℕ) := ∀ i < k, (d:ℕ).testBit i → (m:ℕ).testBit i

instance (d m k : ℕ) : Decidable (hasMarks d m k) := by unfold hasMarks; infer_instance

theorem hasMarks_iff {d m k : ℕ} (h : d < 2^k) :
    hasMarks d m k ↔ m &&& d = d := by
  rw [bits_sub]
  exact ⟨fun hh i hi => hh i (test_bounded h hi) hi,fun hh i _ hi => hh i hi⟩

theorem hasMarks_split (d m k : ℕ) :
    hasMarks d m (k+1) ↔ hasMarks d (m%2^k) k ∧ (d.testBit k → m.testBit k) := by
  unfold hasMarks
  rw [Nat.forall_lt_succ_right]
  apply and_congr_left
  intro _
  exact forall_congr' fun i => forall_congr' fun h => by
    simp only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]

theorem stencil_next (d v k : ℕ) :
    stencil d v (k+1) =
      (if d.testBit k then 0 else stencil d v k) + R^(2^k)*stencil d v k := by
  rw [stencil,add_mul,add_comm]
  split <;> simp

theorem stencil_lt (d k : ℕ) {v : ℕ} (hv : v < R) : stencil d v k < R^(2^k) := by
  induction k with
  | zero => simpa [stencil] using hv
  | succ k ih =>
    rw [stencil_next,pow_succ,mul_two,pow_add]
    have hh := Nat.mul_le_mul_left (R^(2^k)) ih
    rw [Nat.mul_succ] at hh
    split <;> omega

theorem stencil_digit' (d k : ℕ) {v m : ℕ} (hv : v < R) (hm : m < 2^k) :
    digit (stencil d v k) m = if hasMarks d m k then v else 0 := by
  induction k generalizing m with
  | zero =>
    have he : m=0 := by simpa using hm
    simp [stencil,he,digit_zero,Nat.mod_eq_of_lt hv,hasMarks]
  | succ k ih =>
    have hs := stencil_lt d k hv
    have he := ih (Nat.mod_lt m (Nat.two_pow_pos k))
    rw [stencil_next]
    simp only [hasMarks_split]
    by_cases hl : m < 2^k
    · rw [Nat.mod_eq_of_lt hl] at he ⊢
      rw [← digit_mod _ _ hl,Nat.add_mul_mod_self_left,Nat.testBit_lt_two_pow hl]
      cases hb : d.testBit k
      · simpa [Nat.mod_eq_of_lt hs] using he
      simp [digit0]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [hj,Nat.add_mod_left] at he
    rw [hj,Nat.add_mod_left,Nat.testBit_two_pow_add_eq]
    rw [pow_succ,mul_two] at hm
    have hj' : j < 2^k := by omega
    rw [Nat.mod_eq_of_lt hj'] at he
    have h₁ : (if d.testBit k then 0 else stencil d v k) < R^(2^k) := by split <;> omega
    rw [Nat.testBit_lt_two_pow hj',← digit_shift,Nat.add_mul_div_left _ _ (rpow _),
      Nat.div_eq_of_lt h₁,zero_add,Nat.mod_eq_of_lt hj']
    simpa using he

theorem stencil_digit {d v k m : ℕ} (hd : d < 2^k) (hv : v < R) (hm : m < 2^k) :
    digit (stencil d v k) m = if m &&& d = d then v else 0 := by
  simp only [stencil_digit' d k hv hm,hasMarks_iff hd]

theorem stencil_add {i d k m v : ℕ} (hi : i < k) (hd : d < 2^k) (hv : v < R)
    (hm : m < 2^k) :
    digit (stencil (d ||| 2^i) v k) m = if m &&& d = d ∧ m.testBit i then v else 0 := by
  rw [stencil_digit' _ _ hv hm]
  have h : hasMarks (d ||| 2^i) m k ↔ m &&& d = d ∧ m.testBit i := by
    rw [← hasMarks_iff hd]
    constructor
    · intro h
      refine ⟨fun j hj hh => h j hj ?_,h i hi ?_⟩
      · simp [Nat.testBit_or,hh]
      simp [Nat.testBit_or]
    rintro ⟨h,h'⟩ j hj hh
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hh
    rcases hh with hh|rfl
    · exact h j hj hh
    exact h'
  simp only [h]

end PrimeTrack

namespace PrimeTrack
open Finset

theorem Panel.member7 {a : Panel} (ha : a.Good) (hs : a.Short) {i : ℕ} (hi : i < a.n) :
    a.p i ∈ panel7 := panel_mem (ha.prime hi) (hs i hi).1 (hs i hi).2

theorem panel_small {p : ℕ} (hp : p ∈ panel7) : 2 < p ∧ p ≤ 19 ∧ Nat.Prime p := by
  simp only [panel7,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

namespace Phase
namespace Regular
variable {w : Phase} (h : w.Regular)
include h

theorem earlier {p q : ℕ} (hp : p ∈ panel7) (hq : q ∈ panel7)
    (hl : w.level p < w.level q) : cap w.x p < cap w.y q := by
  by_contra! hc
  obtain ⟨_,hp',pp⟩ := panel_small hp
  obtain ⟨_,hq',pq⟩ := panel_small hq
  have he := cut_order pq pp h.lt.le hc
  have h₁ := Nat.mul_le_mul hp' (Nat.mul_le_mul hq' (h.err_le le_rfl))
  have h₂ := Nat.mul_le_mul hq' (Nat.add_le_add_right (Nat.mul_le_mul hp' (h.err_le h.lt.le)) 1)
  have := Nat.le_self_pow (by decide : 3 ≠ 0) w.A
  have := h.pos
  have := (h.rank _ hp _ hq).2 hl
  omega

theorem ahead {q : ℕ} (hq : q ∈ panel7) (hf : w.floorLevel ≤ w.level q) :
    1448*w.y < 1000*weight w.y q := by
  have he := (h.late_bound le_rfl h.lt.le).bounds
  have ht : 2^95*w.tol ≤ w.span := Nat.mul_div_le w.span (2^95)
  have := h.late
  rcases le_total (w.level 5) (w.level 7) with h5|h7
  · rw [floorLevel,min_eq_left h5] at hf
    have := (h.le (by decide : 5 ∈ panel7) hq hf).2
    omega
  rw [floorLevel,min_eq_right h7] at hf
  have := (h.le (by decide : 7 ∈ panel7) hq hf).2
  omega

theorem small_error : 2^250 * w.A^2 ≤ w.span :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 3))).trans h.large

theorem room : allowance w.x ≤ w.x + 2011*w.A^2 := by
  have he := Nat.pow_le_pow_left (h.lim _ le_rfl) 2
  have := Nat.pow_pos (n:=2) h.pos
  unfold allowance
  omega

theorem cap_high {q p : ℕ} (hq : q ∈ panel7) (hf : w.floorLevel ≤ w.level q)
    (ha : p ∈ active w.x) (hl : 23 ≤ p) : cap w.x p < cap w.y q := by
  by_contra! hc
  obtain ⟨_,hq',pq⟩ := panel_small hq
  have he := cut_order pq (active_prime ha) h.lt.le hc
  rw [mul_left_comm p q] at he
  have hp' : p ≤ 3*w.A := (p_wide ha).trans (Nat.mul_le_mul_left _ (h.lim _ le_rfl))
  have h₁ := Nat.mul_le_mul hq' (Nat.mul_le_mul hp' (h.err_le le_rfl))
  have h₂ := Nat.mul_le_mul hq' (Nat.add_le_add_right (Nat.mul_le_mul hp' (h.err_le h.lt.le)) 1)
  rw [mul_assoc 3,←pow_two] at h₁ h₂
  have := control_large ha hl
  have := h.ahead hq hf
  have := h.room
  have := h.late_x
  have := h.small_error
  have := h.late
  have := Nat.pow_pos (n:=2) h.pos
  have := h.lt
  omega

theorem tag {a : Panel} (hs : a.Short) {j : ℕ} (hj : j < a.n) :
    w.tally (fun i => a.tag j (a.mask (nextVal i))) = w.growth (a.p j) := by
  rw [tally,sum_Ico_eq_sub _ h.lt.le,Panel.tag_range hs hj,Panel.tag_range hs hj]
  rfl

theorem comparison {a : Panel} (ha : a.Good) (hs : a.Short) {i j d : ℕ}
    (hi : i < a.n) (hd : d < a.cols) (he : d.testBit i = false)
    (hm : d.testBit j) (hl : w.Below (a.p i) (a.p j)) :
    let s := w.tally (fun t => a.Z i d (a.mask (nextVal t)));
    -(w.cost:ℤ) ≤ s ∧ s ≤ w.cost := by
  have h₁ := Panel.z_range ha hs hi hd he hm (h.err_le le_rfl) hl.1
  have h₂ := Panel.z_range ha hs hi hd he hm (h.err_le h.lt.le) hl.2
  intro s
  unfold s tally cost
  rw [sum_Ico_eq_sub _ h.lt.le]
  omega

theorem account {d : Dual} {a : Panel} {ban : ℕ → ℕ} (hc : d.check a ban)
    (ha : a.Good)
    (hb : ∀ i ∈ Ico w.y w.x, pick i ≠ 2 → a.mask (nextVal i) &&& ban (a.index i) = 0) :
    (w.span:ℤ) ≤ w.tally (fun i => d.score (a.index i) (a.mask (nextVal i))) + 4294967296 := by
  have he : ((used w.x 2).card:ℤ) - (used w.y 2).card = 0 := by
    rw [←sum_chosen,←sum_chosen,←sum_Ico_eq_sub _ h.lt.le]
    exact sum_eq_zero fun i hi => if_neg (h.even_free i hi)
  have e := Dual.account hc ha h.lt.le hb
  rwa [he,mul_zero,add_zero] at e

end Regular
end Phase
end PrimeTrack

/- Budgeting rounding errors in a signed sum -/

namespace PrimeTrack
open Finset

/-- A partial table of established comparisons, indexed by the slower prime. -/
structure Ranks where
  weak : ℕ
  strict : ℕ

def byte (code i : ℕ) := (code >>> (8*i)) % 256

namespace Ranks

def le (r : Ranks) (i j : ℕ) := (byte r.weak i).testBit j
def lt (r : Ranks) (i j : ℕ) := (byte r.strict i).testBit j

def Valid (r : Ranks) (a : Panel) (w : Phase) : Prop :=
  ∀ i < a.n, ∀ j < a.n,
    (r.le i j → w.level (a.p i) ≤ w.level (a.p j)) ∧
    (r.lt i j → w.level (a.p i) < w.level (a.p j))

def links (r : Ranks) (n l u : ℕ) (b : Bool) (t : Ranks) :=
  everyN n fun i => everyN n fun j =>
    let line := r.le i l && r.le u j
    (!t.le i j || r.le i j || line) &&
    (!t.lt i j || r.lt i j || line && (b || r.lt i l || r.lt u j))

theorem deduce {r t : Ranks} {a : Panel} {w : Phase} (h : r.Valid a w) {l u : ℕ}
    (hl : l < a.n) (hu : u < a.n) {b : Bool} (he : r.links a.n l u b t)
    (hlu : w.level (a.p l) ≤ w.level (a.p u))
    (hb : b → w.level (a.p l) < w.level (a.p u)) : t.Valid a w := by
  intro i hi j hj
  have h₁ := h i hi l hl
  have h₂ := h u hu j hj
  have h₃ := h i hi j hj
  have hh := everyN_iff.mp (everyN_iff.mp he i hi) j hj
  constructor
  · intro ht
    have H := (Bool.and_eq_true _ _).mp hh |>.1
    simp only [ht,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with H|H
    · exact h₃.1 H
    exact ((h₁.1 H.1).trans hlu).trans (h₂.1 H.2)
  intro ht
  have H := (Bool.and_eq_true _ _).mp hh |>.2
  simp only [ht,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at H
  rcases H with H|⟨⟨h₁',h₂'⟩,(hh|hh)|hh⟩
  · exact h₃.2 H
  · exact ((h₁.1 h₁').trans_lt (hb hh)).trans_le (h₂.1 h₂')
  · exact ((h₁.2 hh).trans_le hlu).trans_le (h₂.1 h₂')
  exact ((h₁.1 h₁').trans hlu).trans_lt (h₂.2 hh)

theorem split {r t s : Ranks} {a : Panel} {w : Phase} (h : r.Valid a w) {l u : ℕ}
    (hl : l < a.n) (hu : u < a.n) (he : r.links a.n l u true t)
    (he' : r.links a.n u l false s) : t.Valid a w ∨ s.Valid a w := by
  rcases lt_or_ge (w.level (a.p l)) (w.level (a.p u)) with H|H
  · exact Or.inl (deduce h hl hu he H.le (fun _ => H))
  exact Or.inr (deduce h hu hl he' H (by simp))

end Ranks

end PrimeTrack

namespace PrimeTrack
open Pack

structure Contrast where
  plus : ℕ
  minus : ℕ
  bound : ℕ

namespace Contrast

def zero : Contrast := ⟨0,0,0⟩

def score (u : Contrast) (m : ℕ) : ℤ := (digit u.plus m:ℤ) - digit u.minus m

def Safe (u : Contrast) (a : Panel) (w : Phase) (extra : ℤ) : Prop :=
  (∀ m < a.cols, digit u.plus m ≤ u.bound ∧ digit u.minus m ≤ u.bound) ∧
    w.tally (fun i => u.score (a.mask (nextVal i))) ≤ u.bound * (w.cost:ℤ) + extra

theorem safe_zero (a : Panel) (w : Phase) : zero.Safe a w 0 := by
  constructor
  · simp [zero,digit0]
  simp [zero,score,digit0,Phase.tally]

def add (u v : Contrast) : Contrast :=
  ⟨u.plus+v.plus,u.minus+v.minus,u.bound+v.bound⟩

theorem sum_safe {a : Panel} {w : Phase} {u v : Contrast} {s t : ℤ} (hu : u.Safe a w s) (hv : v.Safe a w t)
    (hb : (u.add v).bound < R) : (u.add v).Safe a w (s+t) := by
  change u.bound+v.bound < R at hb
  have hp {m : ℕ} (hm : m < a.cols) :
      digit (u.add v).plus m = digit u.plus m + digit v.plus m :=
    digit_sum fun i hi => (Nat.add_le_add (hu.1 i (hi.trans_lt hm)).1
      (hv.1 i (hi.trans_lt hm)).1).trans_lt hb
  have hn {m : ℕ} (hm : m < a.cols) :
      digit (u.add v).minus m = digit u.minus m + digit v.minus m :=
    digit_sum fun i hi => (Nat.add_le_add (hu.1 i (hi.trans_lt hm)).2
      (hv.1 i (hi.trans_lt hm)).2).trans_lt hb
  constructor
  · intro m hm
    rw [hp hm,hn hm]
    exact ⟨Nat.add_le_add (hu.1 m hm).1 (hv.1 m hm).1,
      Nat.add_le_add (hu.1 m hm).2 (hv.1 m hm).2⟩
  have he : (fun i => (u.add v).score (a.mask (nextVal i))) =
      fun i => u.score (a.mask (nextVal i)) + v.score (a.mask (nextVal i)) := by
    funext i
    unfold score
    rw [hp (a.bound _),hn (a.bound _)]
    omega
  rw [he]
  have hs := hu.2
  have ht := hv.2
  simp only [Phase.tally] at hs ht ⊢
  rw [Finset.sum_add_distrib,add,Int.natCast_add,add_mul]
  omega

def move (a : Panel) (i j b : ℕ) : Contrast :=
  ⟨stencil (2^i) (b*a.p i) a.n,stencil (2^j) (b*a.p j) a.n,b*(a.p i+a.p j)⟩

theorem tag_digit {a : Panel} {i m b : ℕ} (hi : i < a.n) (hm : m < a.cols)
    (hu : b*a.p i < R) :
    digit (stencil (2^i) (b*a.p i) a.n) m ≤ b*a.p i ∧
    (digit (stencil (2^i) (b*a.p i) a.n) m:ℤ) = (b:ℤ)*a.tag i m := by
  have he := stencil_add (d:=0) hi (Nat.two_pow_pos _) hu hm
  rw [Nat.zero_or,Nat.and_zero] at he
  rw [he,Panel.tag]
  cases h : m.testBit i <;> simp

theorem move_safe {s : ℤ} {a : Panel} {w : Phase} {i j b : ℕ}
    (hw : w.Regular) (hs : a.Short) (hi : i < a.n) (hj : j < a.n)
    (h : (b:ℤ)*(w.growth (a.p i) - w.growth (a.p j)) ≤ s) (hb : (move a i j b).bound < R) :
    (move a i j b).Safe a w s := by
  have he : (move a i j b).bound = b*a.p i+b*a.p j := Nat.mul_add _ _ _
  rw [he] at hb
  have h1 (m : ℕ) (hm : m < a.cols) := tag_digit hi hm (b:=b) (by omega)
  have h2 (m : ℕ) (hm : m < a.cols) := tag_digit hj hm (b:=b) (by omega)
  constructor
  · intro m hm
    rw [he]
    exact ⟨(h1 m hm).1.trans (Nat.le_add_right _ _),(h2 m hm).1.trans (Nat.le_add_left _ _)⟩
  have e : (fun t => (move a i j b).score (a.mask (nextVal t))) =
      fun t => (b:ℤ)*(a.tag i (a.mask (nextVal t)) - a.tag j (a.mask (nextVal t))) := by
    funext t
    simp only [score,move,(h1 _ (a.bound (nextVal t))).2,(h2 _ (a.bound (nextVal t))).2,mul_sub]
  rw [e]
  have hi' := hw.tag hs hi
  have hj' := hw.tag hs hj
  unfold Phase.tally at hi' hj' ⊢
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hi',hj']
  exact h.trans (le_add_of_nonneg_left (by positivity))

end Contrast
end PrimeTrack

namespace PrimeTrack
open Pack

namespace Contrast

def component (a : Panel) (i d b : ℕ) (e : Bool) : Contrast :=
  let x := stencil (d ||| 2^i) (b*a.p i) a.n
  let y := stencil d b a.n
  ⟨if e then x else y, if e then y else x, b*a.p i+b⟩

theorem component_value {a : Panel} {m i b d : ℕ} (hi : i < a.n) (hd : d < a.cols)
    (hb : b*a.p i+b < R) (hm : m < a.cols) (e : Bool) :
    let u := component a i d b e
    (digit u.plus m ≤ u.bound ∧ digit u.minus m ≤ u.bound) ∧
    u.score m = (if e then (b:ℤ) else -(b:ℤ)) * a.Z i d m := by
  have hx := stencil_add hi hd (show b*a.p i < R by omega) hm
  have hy := stencil_digit hd (show b < R by omega) hm
  cases e <;> simp only [component,score,hx,hy,Panel.Z,if_true,Bool.false_eq_true,if_false]
  all_goals
    by_cases h : m &&& d = d <;> cases m.testBit i <;> simp [h]
    ring

theorem component_safe {a : Panel} {w : Phase} (hw : w.Regular) (ha : a.Good) (hs : a.Short) {i j d b : ℕ} {e : Bool}
    (hi : i < a.n) (hd : d < a.cols) (he : d.testBit i = false)
    (hm : d.testBit j) (hl : w.Below (a.p i) (a.p j))
    (hb : (component a i d b e).bound < R) :
    (component a i d b e).Safe a w 0 := by
  have hh (m : ℕ) (h : m < a.cols) := component_value hi hd (b:=b) hb h e
  refine ⟨fun m h => (hh m h).1,?_⟩
  have eq : (fun t => (component a i d b e).score (a.mask (nextVal t))) =
      fun t => (if e then (b:ℤ) else -(b:ℤ)) * a.Z i d (a.mask (nextVal t)) := by
    funext t
    exact (hh _ (a.bound _)).2
  rw [eq]
  have he' := hw.comparison ha hs hi hd he hm hl
  let r := fun t => a.Z i d (a.mask (nextVal t))
  have hs' : (if e then (b:ℤ) else -(b:ℤ)) * w.tally r ≤ (b:ℤ) * w.cost := by
    by_cases h : e
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left he'.2 (Int.natCast_nonneg b)
    rw [if_neg h,neg_mul,←mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le.mp he'.1) (Int.natCast_nonneg b)
  unfold Phase.tally at hs' ⊢
  rw [←Finset.mul_sum,add_zero]
  exact hs'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_left b (b*a.p i)) (Int.natCast_nonneg _))

/-- One 48-bit field for a signed multiplier of a zero-mean comparison.
    The data include both the slower index and the witnessing faster one. -/
def item (z j : ℕ) := (z >>> (48*j)) % 281474976710656
def src (x : ℕ) := x % 8
def dst (x : ℕ) := (x >>> 3) % 8
def col (x : ℕ) := (x >>> 6) % 128
def coef (x : ℕ) := x >>> 14

def piece (a : Panel) (x : ℕ) :=
  component a (src x) (col x) (coef x) (x.testBit 13)

def legit (a : Panel) (r : Ranks) (x : ℕ) : Bool :=
  Nat.blt (src x) a.n && Nat.blt (col x) a.cols && !(col x).testBit (src x) &&
    (col x).testBit (dst x) && r.le (src x) (dst x)

theorem piece_safe {w : Phase} {a : Panel} {r : Ranks} (hw : w.Regular) (h : a.Good)
    (ha : a.Short) (hr : r.Valid a w) {x : ℕ} (he : legit a r x)
    (hb : (piece a x).bound < R) : (piece a x).Safe a w 0 := by
  simp only [legit,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨hi,hd⟩,hx⟩,hm⟩,hl⟩ := he
  have hj := test_bounded hd hm
  exact component_safe hw h ha hi hd hx hm (hw.le (Panel.member7 h ha hi)
    (Panel.member7 h ha hj) ((hr _ hi _ hj).1 hl)) hb

def total (a : Panel) (z t : ℕ) : Contrast :=
  Nat.rec zero (fun j r => r.add (piece a (item z j))) t

theorem total_safe {w : Phase} {a : Panel} {r : Ranks} (hw : w.Regular) (h : a.Good)
    (ha : a.Short) (hr : r.Valid a w) {z t : ℕ}
    (he : everyN t fun j => legit a r (item z j))
    (hb : (total a z t).bound < R) : (total a z t).Safe a w 0 := by
  rw [everyN_iff] at he
  induction t with
  | zero => exact safe_zero _ _
  | succ t ih =>
    change (total a z t).bound + (piece a (item z t)).bound < R at hb
    exact sum_safe (s:=0) (t:=0) (ih (fun j hj => he j (by omega)) (by omega))
      (piece_safe hw h ha hr (he t (by omega)) (by omega)) hb

def exactPrice (d : Dual) (a : Panel) (u : Contrast) : Bool :=
  (d.adjust == 0) && Nat.blt (u.bound+268435456) R &&
    (u.plus + flat a.cols d.base == u.minus + d.price)

theorem priced {a : Panel} {d : Dual} {u : Contrast} (h : d.bounds a)
    (e : exactPrice d a u) {m : ℕ} (hm : m < a.cols)
    (hs : ∀ i < a.cols, digit u.plus i ≤ u.bound ∧ digit u.minus i ≤ u.bound)
    (s : ℕ) : d.score s m = u.score m := by
  obtain ⟨hb,_,hp,_⟩ := Dual.bounds_all h
  simp only [exactPrice,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq] at e
  obtain ⟨⟨hz,hb'⟩,he⟩ := e
  have hg : d.base < R := lt_trans hb (by decide)
  have h₁ : ∀ j ≤ m, digit u.plus j + digit (flat a.cols d.base) j < R := by
    intro j hj
    rw [flat_digit hg (hj.trans_lt hm)]
    have := (hs j (hj.trans_lt hm)).1
    omega
  have h₂ : ∀ j ≤ m, digit u.minus j + digit d.price j < R := by
    intro j hj
    rw [digit_slot d.price]
    have := (hs j (hj.trans_lt hm)).2
    have := hp j (hj.trans hm.le)
    omega
  have h' := congrArg (fun x => digit x m) he
  rw [digit_sum h₁,digit_sum h₂,flat_digit hg hm,digit_slot d.price] at h'
  rw [Dual.score,Dual.W,hz,show slot 0 s = 0 by simp [slot],score]
  omega

end Contrast
end PrimeTrack

/- Admissible comparisons and rank trees -/

namespace PrimeTrack
open Finset

theorem avoid_hit {m n i p : ℕ} (hi : i ∈ Ico m n) (hp : p.Prime)
    (h : cap n (pick i) ≤ cap m p) : ¬ p ∣ nextVal i := by
  intro hd
  obtain ⟨hm,hn⟩ := mem_Ico.mp hi
  have he := ((cap_seen hn).trans h).trans (cap_mono hm p)
  exact (spec i).2.2 (band _ _ _ hp (spec i).1 hd he)

namespace Phase

def Absent (w : Phase) (a : Panel) (s j : ℕ) : Prop :=
  ∀ i ∈ Ico w.y w.x, pick i ≠ 2 → a.index i = s →
    ¬ a.p j ∣ nextVal i

theorem stop {w : Phase} (hw : w.Regular) {a : Panel} (ha : a.Good) (hs : a.Short)
    {s j : ℕ} (h : s < a.k) (hj : j < a.n)
    (he : w.level (a.p s) < w.level (a.p j)) : w.Absent a s j := by
  have hn := h.trans_le ha.1
  have ht := hw.earlier (Panel.member7 ha hs hn) (Panel.member7 ha hs hj) he
  intro i hi h2 hi'
  refine avoid_hit hi (ha.prime hj) ?_
  rw [(Panel.chosen_iff ha h h2).mpr hi']
  exact ht.le

theorem enforce {w : Phase} {a : Panel} {ban : ℕ → ℕ}
    (h : ∀ s ≤ a.k, ∀ j < a.n, (ban s).testBit j → w.Absent a s j) :
    ∀ i ∈ Ico w.y w.x, pick i ≠ 2 →
      a.mask (nextVal i) &&& ban (a.index i) = 0 := by
  intro i hi h2
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases h0 : (a.mask (nextVal i)).testBit j with
  | false => simp
  | true =>
    have hj := test_bounded (a.bound _) h0
    have he := (a.read _ hj).mp h0
    have h' : ¬ (ban (a.index i)).testBit j := fun hh =>
      h _ (a.index_le i) _ hj hh i hi h2 rfl he
    simp [h']

def limit (p : ℕ) := if p=13 then 200 else 170000

def Pace (w : Phase) (p q : ℕ) :=
  (limit q:ℤ)*(w.growth p - w.growth q) ≤ (w.span:ℤ)/2

theorem pace_refl (w : Phase) (p : ℕ) : w.Pace p p := by
  simp only [Pace,sub_self,mul_zero]
  omega

theorem Pace.pay {w : Phase} {p q c : ℕ} (h : w.Pace p q) (hc : c ≤ limit q) :
    (c:ℤ)*(w.growth p - w.growth q) ≤ (w.span:ℤ)/2 := by
  rcases le_total 0 (w.growth p-w.growth q) with h'|h'
  · exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hc) h').trans h
  exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) h').trans (by omega)

end Phase

/-- The outside selector is bounded by the gate level, strictly if closed. -/
structure Board where
  a : Panel
  q : ℕ
  goal : ℕ
  gate : ℕ
  closed : Bool

namespace Board

def ban (g : Board) (r : Ranks) (s : ℕ) :=
  if s == g.a.k then byte (if g.closed then r.weak else r.strict) g.gate
  else byte r.strict s

def Fits (g : Board) : Prop :=
  g.a.Good ∧ g.a.Short ∧ g.q < g.a.n ∧ g.goal < g.a.n ∧ g.gate < g.a.n

instance (g : Board) : Decidable g.Fits := by unfold Fits; infer_instance

def Holds (g : Board) (w : Phase) : Prop :=
  g.Fits ∧ w.Regular ∧ w.Pace (g.a.p g.q) (g.a.p g.goal) ∧
    ∀ j < g.a.n, (if g.closed then w.level (g.a.p g.gate) ≤ w.level (g.a.p j)
      else w.level (g.a.p g.gate) < w.level (g.a.p j)) → w.Absent g.a g.a.k j

theorem forbidden {w : Phase} {g : Board} {r : Ranks} (h : g.Holds w)
    (hr : r.Valid g.a w) : ∀ s ≤ g.a.k, ∀ j < g.a.n,
    (g.ban r s).testBit j → w.Absent g.a s j := by
  intro s hs j hj hb
  rcases hs.eq_or_lt with rfl|hs
  · apply h.2.2.2 _ hj
    have h' := hr _ h.1.2.2.2.2 j hj
    simp only [ban,beq_self_eq_true,if_true] at hb
    split
    · rename_i he
      rw [if_pos he] at hb
      exact h'.1 hb
    rename_i he
    rw [if_neg he] at hb
    exact h'.2 hb
  simp only [ban,beq_iff_eq,if_neg hs.ne] at hb
  exact Phase.stop h.2.1 h.1.1 h.1.2.1 hs hj
    ((hr s (hs.trans_le h.1.1.1) j hj).2 hb)

end Board
end PrimeTrack

namespace PrimeTrack
open Pack

structure Ticket where
  d : Dual
  coeff : ℕ
  count : ℕ
  z : ℕ

namespace Ticket

def bill (t : Ticket) (g : Board) : Contrast :=
  (Contrast.total g.a t.z t.count).add (Contrast.move g.a g.q g.goal t.coeff)

def valid (t : Ticket) (g : Board) (r : Ranks) : Bool :=
  (everyN t.count fun j => Contrast.legit g.a r (Contrast.item t.z j)) &&
  Contrast.exactPrice t.d g.a (t.bill g) &&
  t.d.batch g.a (g.ban r) && decide (t.coeff ≤ Phase.limit (g.a.p g.goal))

theorem correct {t : Ticket} {w : Phase} {g : Board} {r : Ranks} (h : t.valid g r)
    (hg : g.Holds w) (hr : r.Valid g.a w) : False := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz,hp⟩,hb⟩,hc⟩ := h
  have ht : (t.bill g).bound < R := by
    have hh := hp
    simp only [Contrast.exactPrice,Bool.and_eq_true,Nat.blt_eq] at hh
    omega
  have hs : (t.bill g).Safe g.a w (0 + (w.span:ℤ)/2) := by
    have ht' : (Contrast.total g.a t.z t.count).bound +
        (Contrast.move g.a g.q g.goal t.coeff).bound < R := ht
    exact Contrast.sum_safe
      (Contrast.total_safe hg.2.1 hg.1.1 hg.1.2.1 hr hz (by omega))
      (Contrast.move_safe hg.2.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1 (hg.2.2.1.pay hc) (by omega)) ht
  have hd := hg.2.1.account (Dual.certify hg.1.1 hb) hg.1.1
    (Phase.enforce (Board.forbidden hg hr))
  have h' := (Bool.and_eq_true _ _).mp hb |>.1
  have eq : (fun i => t.d.score (g.a.index i) (g.a.mask (nextVal i))) =
      fun i => (t.bill g).score (g.a.mask (nextVal i)) :=
    funext fun i => Contrast.priced h' hp (g.a.bound _) hs.1 _
  rw [eq] at hd
  have hu := hs.2
  have he := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ht.le) (Int.natCast_nonneg w.cost)
  have := hg.2.1.budget
  have := hg.2.1.size
  have := hg.2.1.pos
  unfold R at he
  omega

end Ticket

def Board.Clears (g : Board) (r : Ranks) :=
  ∀ w : Phase, g.Holds w → r.Valid g.a w → False

def fork (g : Board) (r : Ranks) (l u : ℕ) (r₁ r₂ : Ranks) : Bool :=
  Nat.blt l g.a.n && Nat.blt u g.a.n &&
    r.links g.a.n l u true r₁ && r.links g.a.n u l false r₂

theorem combine {g : Board} {r r₁ r₂ : Ranks} {l u : ℕ}
    (h : fork g r l u r₁ r₂) (h₁ : g.Clears r₁) (h₂ : g.Clears r₂) : g.Clears r := by
  intro w hw hr
  simp only [fork,Bool.and_eq_true,Nat.blt_eq] at h
  rcases Ranks.split hr h.1.1.1 h.1.1.2 h.1.2 h.2 with e|e
  · exact h₁ w hw e
  exact h₂ w hw e

inductive Chart where
  | leaf (t : Ticket)
  | node (l u : ℕ) (r₁ r₂ : Ranks) (left right : Chart)

namespace Chart

def verify (g : Board) : Ranks → Chart → Bool
  | r,.leaf t => t.valid g r
  | r,.node l u r₁ r₂ x y =>
    fork g r l u r₁ r₂ && verify g r₁ x && verify g r₂ y

theorem sound {g : Board} {r : Ranks} (x : Chart) (hx : verify g r x) : g.Clears r := by
  induction x generalizing r with
  | leaf t =>
    rw [verify] at hx
    exact fun _ hw hr => Ticket.correct hx hw hr
  | node l u r₁ r₂ x y ih ih' =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at hx
    exact combine hx.1.1 (ih hx.1.2) (ih' hx.2)

end Chart
end PrimeTrack

namespace PrimeTrack
open Finset

theorem active_pick {i n : ℕ} (hi : i < n) : pick i ∈ active n :=
  active_mem.mpr (Or.inr ⟨i,hi,rfl⟩)

theorem small_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hl : p < 23) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
  have he : ∀ i < 23, Nat.Prime i → i ≠ 2 →
      i=3 ∨ i=5 ∨ i=7 ∨ i=11 ∨ i=13 ∨ i=17 ∨ i=19 := by decide +kernel
  exact he _ hl hp h2

namespace Board

def Catches (g : Board) (p : ℕ) := ∃ j < g.a.k, g.a.p j = p

instance (g : Board) (p : ℕ) : Decidable (g.Catches p) := by unfold Catches; infer_instance

def Ready (g : Board) :=
  g.Fits ∧ g.Catches 3 ∧ g.Catches 5 ∧ g.Catches 7 ∧ g.Catches 11 ∧ g.Catches 13

instance (g : Board) : Decidable g.Ready := by unfold Ready; infer_instance

def Guard (g : Board) (w : Phase) (p : ℕ) :=
  g.Catches p ∨ if g.closed then w.level p < w.level (g.a.p g.gate)
    else w.level p ≤ w.level (g.a.p g.gate)

theorem at_end {w : Phase} {g : Board} (hg : g.Fits) (hw : w.Regular)
    {j p : ℕ} (hj : j < g.a.n) (h : if g.closed then
      w.level (g.a.p g.gate) ≤ w.level (g.a.p j) else w.level (g.a.p g.gate) < w.level (g.a.p j))
    (hp : p ∈ panel7) (ht : g.Guard w p) :
    ∀ i ∈ Ico w.y w.x, pick i ≠ 2 → g.a.index i = g.a.k →
      pick i = p → ¬ g.a.p j ∣ nextVal i := by
  rcases ht with ⟨b,hb,hb'⟩|ht
  · intro i _ h2 he hp'
    have hh := (Panel.chosen_iff hg.1 hb h2).mp (hp'.trans hb'.symm)
    exact ((hh.symm.trans he).not_lt hb).elim
  have hh : w.level p < w.level (g.a.p j) := by
    split at h <;> rename_i e
    · rw [if_pos e] at ht
      exact ht.trans_le h
    rw [if_neg e] at ht
    exact ht.trans_lt h
  have hj' := hg.1.prime hj
  have hv := hw.earlier hp (Panel.member7 hg.1 hg.2.1 hj) hh
  intro i hi _ _ he
  apply avoid_hit hi hj'
  rw [he]
  exact hv.le

theorem holds {w : Phase} {g : Board} (hg : g.Ready) (hw : w.Regular)
    (h₀ : w.Pace (g.a.p g.q) (g.a.p g.goal))
    (hb : w.floorLevel ≤ w.level (g.a.p g.gate))
    (h17 : g.Guard w 17) (h19 : g.Guard w 19) : g.Holds w := by
  refine ⟨hg.1,hw,h₀,?_⟩
  intro j hj h
  have hj' := hg.1.1.prime hj
  have he : w.floorLevel ≤ w.level (g.a.p j) := by
    apply hb.trans
    split at h
    · exact h
    exact h.le
  have hu := at_end hg.1 hw hj h (by decide) h17
  have hv := at_end hg.1 hw hj h (by decide) h19
  intro i hi h2 hi'
  by_cases hl : 23 ≤ pick i
  · exact avoid_hit hi hj' (hw.cap_high (Panel.member7 hg.1.1 hg.1.2.1 hj) he (active_pick (mem_Ico.mp hi).2) hl).le
  have hc : ¬g.Catches (pick i) := by
    rintro ⟨l,hk,he'⟩
    have hh' := (Panel.chosen_iff hg.1.1 hk h2).mp he'.symm
    exact hk.ne (hh'.symm.trans hi')
  rcases small_odd (pick_spec i).1 h2 (lt_of_not_ge hl) with h|h|h|h|h|h|h
  · exact (hc (h.symm ▸ hg.2.1)).elim
  · exact (hc (h.symm ▸ hg.2.2.1)).elim
  · exact (hc (h.symm ▸ hg.2.2.2.1)).elim
  · exact (hc (h.symm ▸ hg.2.2.2.2.1)).elim
  · exact (hc (h.symm ▸ hg.2.2.2.2.2)).elim
  · exact hu i hi h2 hi' h
  exact hv i hi h2 hi' h

end Board

structure Link where
  p : ℕ
  q : ℕ
  strict : Bool
  deriving DecidableEq

namespace Link

def fits (w : Phase) : List Link → Prop
  | [] => True
  | t::s =>
    (if t.strict then w.level t.p < w.level t.q else w.level t.p ≤ w.level t.q) ∧ fits w s

theorem read {w : Phase} {s : List Link} (h : fits w s) {t : Link} (ht : t ∈ s) :
    if t.strict then w.level t.p < w.level t.q else w.level t.p ≤ w.level t.q := by
  induction s with
  | nil => simp at ht
  | cons x s ih =>
    rw [fits] at h
    rcases List.mem_cons.mp ht with rfl|ht
    · exact h.1
    exact ih h.2 ht

def allows (s : List Link) (a : Panel) (r : Ranks) : Prop :=
  ∀ i < a.n, ∀ j < a.n,
    (r.le i j → i=j ∨ (⟨a.p i,a.p j,false⟩ : Link) ∈ s) ∧
    (r.lt i j → (⟨a.p i,a.p j,true⟩ : Link) ∈ s)

instance (s : List Link) (a : Panel) (r : Ranks) : Decidable (allows s a r) := by
  unfold allows
  infer_instance

theorem valid {w : Phase} {a : Panel} {r : Ranks} (s : List Link)
    (ha : allows s a r) (h : fits w s) : r.Valid a w := by
  intro i hi j hj
  obtain ⟨h1,h2⟩ := ha i hi j hj
  constructor
  · intro he
    rcases h1 he with rfl|hs
    · exact le_rfl
    exact read h hs
  intro he
  exact read h (h2 he)

end Link
end PrimeTrack

namespace PrimeTrack

/-- A tree bundled with the proof of its finite test. Keeping the checked
    subtrees separate bounds the memory used by kernel reduction. -/
structure Checked (g : Board) (r : Ranks) where
  tree : Chart
  checked : tree.verify g r

namespace Checked

def join {g : Board} {r r₁ r₂ : Ranks} {l u : ℕ}
    (h : fork g r l u r₁ r₂) (x : Checked g r₁) (y : Checked g r₂) : Checked g r :=
  ⟨.node l u r₁ r₂ x.tree y.tree,by rw [Chart.verify,h,x.checked,y.checked]; rfl⟩

theorem sound {g : Board} {r : Ranks} (t : Checked g r) : g.Clears r :=
  Chart.sound _ t.checked

end Checked
end PrimeTrack

namespace PrimeTrack

open Pack
namespace Relax

-- Use the guard bit in each lane to take the maximum in parallel.
def high (mask x : ℕ) := x &&& (((x >>> 31) &&& mask) * 2147483647)

def reduce (r : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x =>
    let t := r <<< n
    let m := flat t 1
    let lo := x &&& (m * 4294967295)
    reduce r n (lo + high m ((x >>> (32*t)) + (m <<< 31) - lo))

def relax (g : Board) (r : Ranks) (d : Dual) : ℕ :=
  let a := g.a
  let m := flat a.size 1
  let t := high m (d.departed a + (2147483649+d.base)*m - a.byCol d.price)
  Nat.rec 0 (fun s y => y + ((reduce a.rows (a.n+1)
    (t &&& a.possible s (g.ban r s))) <<< (32*(s*a.rows)))) (a.k+1)

-- Start from zero and apply the Bellman inequalities simultaneously.
-- The final table is checked by Ticket.valid regardless of convergence.
def build (g : Board) (r : Ranks) (steps coeff count z : ℕ) : Ticket :=
  let seed : Ticket := ⟨⟨0,0,0,134217728⟩,coeff,count,z⟩
  let v := seed.bill g
  let cost := v.plus + flat g.a.cols seed.d.base - v.minus
  let D (y : ℕ) := {seed.d with price := cost, pot := y}
  let p := Nat.rec 0 (fun _ y => relax g r (D y)) steps
  {seed with d := D p}

end Relax
end PrimeTrack

namespace PrimeTrack.Relax

abbrev Scheme := Board → Ranks → Chart

-- Extend the partial order across one new comparison.
def through (n l u : ℕ) (r : Ranks) (strict : Bool) : Ranks :=
  let new (b : Bool) := Nat.rec 0 (fun i t =>
    let v := if !r.le i l then 0 else
      byte (if !b || strict || r.lt i l then r.weak else r.strict) u
    t ||| (v <<< (8*i))) n
  ⟨r.weak ||| new false,r.strict ||| new true⟩

def test (l u : ℕ) (x y : Scheme) : Scheme := fun g r =>
  let a := through g.a.n l u r true
  let b := through g.a.n u l r false
  .node l u a b (x g a) (y g b)

-- A column stores a 3-bit source, 7-bit mask, sign and magnitude.
-- Pick the least marked witness from the current comparison table.
def word (r : Ranks) (thin : Bool) (x : ℕ) :=
  let i := x%8
  let d := (x >>> 3)%128
  let j := hole 7 (127 ^^^ (d &&& byte r.weak i))
  let b := if thin then (if d.testBit 5 then 17 else 19) else 1
  i + 8*j + 64*d + 8192*((x >>> 10)%2) + 16384*((x >>> 11)*b)

-- The two strict cases share a tree. Recover the actual coefficients
-- separately and check the resulting inequalities for both 17 and 19.
def leaf (steps coeff bits count z : ℕ) : Scheme := fun g r =>
  let thin := g.goal == 5 && g.a.p 5 == 17
  let t := Nat.rec 0 (fun j v => v + ((word r thin
    ((z >>> (bits*j))%2^bits)) <<< (48*j))) count
  .leaf (build g r steps (if thin then 19*coeff else coeff) count t)

end PrimeTrack.Relax

/- Finite integer certificates for the order cases -/

namespace PrimeTrack
open Relax

def bsml1 : Board := ⟨⟨[3, 5, 7, 11, 13],5⟩,1,4,1,true⟩

def ssml1_a : Scheme :=
  Relax.test 1 2
    (Relax.test 0 3
      (Relax.test 2 4
        (leaf 4 18 17 6 0x16846b41322410220648420c10)
        (leaf 4 47 19 8 0x268484508ce209bd0a101103ec185661081410))
      (Relax.test 3 0
        (Relax.test 2 4
          (leaf 4 18 17 6 0x16846b41322410220648420c10)
          (leaf 5 28 18 16 0x37090e08b2308cbc133d02c10890a20648613f0a428a00a2034060de141ac30210806410))
        (Relax.test 2 4
          (leaf 3 33 18 9 0x144235104c1c0b1f2081081030a60421032404840)
          (leaf 5 44 19 18 0xaa121688b031063308c82099d40b06102d81846e14820a00392016202b4305685021080f10c0561006410))))
    (leaf 4 29 18 6 0x4508d14139f0481081440841c10)
set_option maxHeartbeats 35000000 in
def certifiedsml1_a : Checked bsml1 ⟨0x101e041617,0x16001016⟩ :=
  ⟨ssml1_a bsml1 ⟨0x101e041617,0x16001016⟩,by decide +kernel⟩

def ssml1_b : Scheme :=
  leaf 4 142 21 19 0xe8190e41263fc2339209803228d7904f3c12fb6708042a7ed1420148972640fd81840605255821008400071c00584001c10
set_option maxHeartbeats 35000000 in
def certifiedsml1_b : Checked bsml1 ⟨0x161e161617,0x16000016⟩ :=
  ⟨ssml1_b bsml1 ⟨0x161e161617,0x16000016⟩,by decide +kernel⟩

def bsml2 : Board := ⟨⟨[3, 5, 7, 11, 13],5⟩,2,4,2,true⟩

def ssml2_ : Scheme :=
  Relax.test 2 4
    (Relax.test 0 3
      (Relax.test 1 4
        (leaf 7 21 17 7 0x3108d88264082ae090f20431007c20)
        (leaf 9 75 19 10 0xa0e2441456846ad04c6c414c412071008a0c0fe1003c10))
      (Relax.test 3 0
        (Relax.test 1 4
          (leaf 5 13 16 9 0x7c237c13140b3082ac121c810c8034201810)
          (leaf 10 38 18 9 0x12c145908d64131102c7082830492030430803410))
        (Relax.test 1 4
          (leaf 5 29 17 10 0x510724238209ab02d210564120640f410108403010)
          (leaf 9 23 17 10 0x1582820836611b304d181668828a0962100d8403810))))
    (leaf 9 19 18 10 0x2709074142f08c84138e24a38524f04870301b0800c10)
set_option maxHeartbeats 35000000 in
def certifiedsml2 : Checked bsml2 ⟨0x101e160217,0x16020016⟩ :=
  ⟨ssml2_ bsml2 ⟨0x101e160217,0x16020016⟩,by decide +kernel⟩

def btall1 : Board := ⟨⟨[3, 5, 7, 11, 13],5⟩,1,4,1,true⟩

def stall1_ : Scheme :=
  Relax.test 1 3
    (Relax.test 3 4
      (Relax.test 1 2
        (Relax.test 2 3
          (leaf 6 52 19 17 0x5c830690483108f460af0a11a112022079030b9c4178842562808a4015860110a0f00c0f2101f410)
          (Relax.test 3 2
            (leaf 4 199 22 16 0x14e28c0809314308c9948282d3850e0c1480284020818bc1850e44138b0845a470168140b40301690805b410)
            (leaf 4 69 20 9 0x6142309c8282852408425a8a10108140c413bc2101c10)))
        (leaf 3 29 19 16 0x19161320c04410f44265824042062030a34412b052520840c400e860200a006100561012410))
      (leaf 3 46 23 25 0xab06409c0a81d613179422406c831b213436120800c2d059c4228f9c200a2a40a05082b0890031025161845de20930c293f79c07f7340078401fc8603ff0a076110002a18064c20))
    (leaf 3 167 21 18 0x21466f08b1f611c1504c01914aa4820e450804206200c2f4849a5420bcb0a40392025880cac305171000a86050420)
set_option maxHeartbeats 35000000 in
def certifiedtall1 : Checked btall1 ⟨0x1018141e1f,0x101e⟩ :=
  ⟨stall1_ btall1 ⟨0x1018141e1f,0x101e⟩,by decide +kernel⟩

def btall2 : Board := ⟨⟨[3, 5, 7, 11, 13],5⟩,2,4,2,true⟩

def stall2_ : Scheme :=
  Relax.test 2 3
    (Relax.test 3 4
      (Relax.test 1 3
        (leaf 9 34 18 11 0x6483162093c42870483481c110474a0042009030210801410)
        (leaf 10 29 18 15 0xc8b0920d8413202099c42990480c89b720484a002200806004101f030570809410))
      (leaf 9 22 20 18 0x1c0540084c6704499c832b092058821a44234412014893dc81848614644101ca0018800186001c400983009c20))
    (leaf 9 22 18 9 0x8834908d04130e20830426f04a34811e0c07c20)
set_option maxHeartbeats 35000000 in
def certifiedtall2 : Checked btall2 ⟨0x10181e121f,0x12001e⟩ :=
  ⟨stall2_ btall2 ⟨0x10181e121f,0x12001e⟩,by decide +kernel⟩

def bhi191 : Board := ⟨⟨[3, 5, 7, 11, 13, 19],5⟩,1,5,5,false⟩
def bhi171 : Board := ⟨⟨[3, 5, 7, 11, 13, 17],5⟩,1,5,5,false⟩

def shi191_lll : Scheme :=
  Relax.test 3 2
    (Relax.test 4 2
      (Relax.test 4 3
        (leaf 4 277 21 34 0x192a8ac850062aa291140186a7342500ca23264917d8887303c5de123b848c471467c4335561588f08c04202938c148c50ca5225279023144105e1080e600072800392001e8000e300cd901f28703d42848a0c16e84081c10)
        (leaf 5 74 19 30 0x64aa5485018aa95114061a9f4256c248d7091fc91860a380906990cdf6158d4230220204307e644814812f882290840cc00194003240074000c602b480250a0a00c14a1016410))
      (leaf 5 63 19 19 0x3254fe4280c553f88a030d4fe12b6c83448569708eae41011017a91285104921094c802b0a0ac0c10a1017410))
    (Relax.test 2 3
      (Relax.test 4 2
        (leaf 5 330 21 34 0x192aa54850062aa371140186a9842500ca23c2491998882d83c69a126fa508ad18517c522a62515710804203810c1c00509cd2270490283c411161080e600072800392001e8001430057900c00500e2206640c18a840c8c10)
        (Relax.test 2 4
          (Relax.test 4 3
            (leaf 6 73 19 27 0x3255264280c553f88a030d52612acc44c62845630aa2411b452298948b1080880b88c1d11421322682409bc41438429e3014a40090500e881820c1821032410)
            (leaf 5 64 19 19 0x812150222a0425689073f209122534c425914269224a64097441408428a3015a4003850178813e0c13e1029c10))
          (leaf 5 14 19 18 0x3a42874450e84a2b111c4127c48215894391086e44a58612d88279084264013050078809a0c09a1015410)))
      (Relax.test 4 2
        (leaf 5 149 20 34 0xc954ac8500c554044500c35454256d12458c440083c5c4244b43300c2bbdc23ca1422b8c2cd04201101dc0c1dc0a1dd48101449394410342101980019400192001d00038c00189003c8000c40038300242003c10)
        (leaf 4 119 20 18 0xc953bc8500c553bc4500c353bc25674832642bb1423a1c82800420210151c8944c410fc211b4800cc2003c10)))
set_option maxHeartbeats 35000000 in
def chi191_lll : Checked bhi191 ⟨0x3c1008043e3f,0x1c0000003c3e⟩ :=
  ⟨shi191_lll bhi191 ⟨0x3c1008043e3f,0x1c0000003c3e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lll : Checked bhi171 ⟨0x3c1008043e3f,0x1c0000003c3e⟩ :=
  ⟨shi191_lll bhi171 ⟨0x3c1008043e3f,0x1c0000003c3e⟩,by decide +kernel⟩

def shi191_llr : Scheme :=
  Relax.test 4 5
    (Relax.test 4 1
      (Relax.test 3 2
        (leaf 4 149 22 31 0xc5513311400c351170941a9440604901d51415f4301ad0415c1b06485c1c71106483c1c309064c1c07d68c8692304028c774331bd0ac0fc23015404368490041044c829bd26401d500048100138301130805c410)
        (leaf 4 1458 26 34 0x9662b4000c550a131140014350bc109416ed14112d4302960740dde1b037905c10b311037903c10ef09037941c00085487f9142062030830c45a185b1485f444a0619108b295a9011b404077c4110c40a653399005bb400b78cf003222803b285007f110014883008a30804bbc10))
      (Relax.test 1 4
        (Relax.test 3 2
          (leaf 4 311 21 35 0x31554888a00c3547212804511032486050c40e8235f110c1078d6c248d49189428dc086697c2b1321180952404a520210901080bec30639142d64898f64087910434842029400149008b4007c18085480254284c40c1768408c410)
          (leaf 7 486 22 40 0x3154dc4450030d4f54250f8510c112420d430c15041041b04005c4f91104103c527092609421e4308ef45a78d148e144a203108a15492854a4a1109008405ed0c17f828494489801204254491731042ac2135a500d69204094010f8c04222814f48015f1023c0304690811dc10))
        (Relax.test 3 2
          (leaf 4 118 22 37 0x3d4450df0941a9440cc4900d51406b430335040a0170544440b00f051c24282050539230ee28c0ec330ef0ac3c423116504459210214244850115e304830a111522625c8113b104494210365000d920065400580c002e2806ec8003c1c0a38301790804c410)
          (leaf 4 192 22 39 0x544451890941a94407c4902b5141674301f5041521b07285c2111107303c22f090338140e77090e9420e2308cb45234d12839c420234040f8c113e284e9c893592042ac410510875d190007580019400064801fd001b6300bbc800061c03985011b1012803020508082c10))))
    (Relax.test 3 2
      (leaf 5 41 20 27 0x98c8509c45084250d924d11040c4440bc2410123050a30542b0d42300901180c1170a118481228611f44117c21011400112001500010c00148010850230301342012c10)
      (leaf 5 163 22 32 0x325667c85003154204450030d4224250d64900110cd364102d4440c1090639420aa3082ac4a141108021011383044c0a1139204878611d51046542100e5000392000d400038c000f2005c850039100c003018108063c10))
set_option maxHeartbeats 35000000 in
def chi191_llr : Checked bhi191 ⟨0x2c3c08042e2f,0xc0c00002c2e⟩ :=
  ⟨shi191_llr bhi191 ⟨0x2c3c08042e2f,0xc0c00002c2e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_llr : Checked bhi171 ⟨0x2c3c08042e2f,0xc0c00002c2e⟩ :=
  ⟨shi191_llr bhi171 ⟨0x2c3c08042e2f,0xc0c00002c2e⟩,by decide +kernel⟩

def chi191_ll : Checked bhi191 ⟨0x2c1008042e2f,0xc0000002c2e⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi191_lll chi191_llr
def chi171_ll : Checked bhi171 ⟨0x2c1008042e2f,0xc0000002c2e⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi171_lll chi171_llr

def shi191_lrll : Scheme :=
  Relax.test 3 1
    (Relax.test 4 2
      (leaf 4 49 19 16 0x192a65214061a99425488486b44c0e81ab4831b866030ac76118f41309a03732047e1081c10)
      (leaf 4 30 18 13 0xfc853f094b5130b40dac83030ace4233304ea482094074c81450841c10))
    (Relax.test 1 3
      (Relax.test 4 2
        (leaf 5 68 19 24 0x192a8d214061aa2c25648488d44c2e81bbc832b8660f0aca21186501ef9029b104aa10861200ca001830032400505003880640c076100f410)
        (leaf 5 41 18 21 0x15c8557094c5130342c9d039520c3c2b5708c148ae32082d01f32060c4157084192009400248016141583031080cc10))
      (Relax.test 4 2
        (leaf 4 93 20 21 0xc952f48500c352f425454243451300d0b015035148319c3300c2b1c4232041308d0101489af4810a041024291c42100c8001020)
        (leaf 4 58 19 18 0xee429dc252ba260342c1e81b2c83018566d08ce609d048209a02052272e408a041048527d084064001020)))
set_option maxHeartbeats 35000000 in
def chi191_lrll : Checked bhi191 ⟨0x34103c043637,0x140034003436⟩ :=
  ⟨shi191_lrll bhi191 ⟨0x34103c043637,0x140034003436⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lrll : Checked bhi171 ⟨0x34103c043637,0x140034003436⟩ :=
  ⟨shi191_lrll bhi171 ⟨0x34103c043637,0x140034003436⟩,by decide +kernel⟩

def shi191_lrlrll : Scheme :=
  Relax.test 4 1
    (Relax.test 4 3
      (Relax.test 0 3
        (leaf 4 146 20 27 0xc354fc25091246d5146d50c0950476444064340942c6c4246d41c0a9237651380d0b0ad030b0a37643380c2b0ac230ac132cd012f029050214f500278b045c204dc10)
        (leaf 4 330 21 30 0x486ab3c25080923e7451f3a18105040142a427110448681742c7021236d0703024721d1385e8586140e9f1370bc3385e1586108c02836184130c205995404d405203021566801902c12c840ad410))
      (Relax.test 3 4
        (Relax.test 0 3
          (leaf 4 109 19 21 0x3b42559a18af412ba122bc1c518295944d9e85898a369127a120eaa19b4c2b138462704c8890a250102842814008e1012410)
          (leaf 5 312 23 40 0xe8ea01f0d450612815124091a283134300aa8206346418d85805109059e0e01441402c3162a544c7bc4d80b89321d11643b20c7fe1981dc2302182646f02c01694812d014791c20242840d810ee19907c12a00ba480024880715006c01c01532c017c3802b0600b40a00ad0c038e1009bc10))
        (leaf 4 94 22 40 0x120f432c2501e490165140ff43007d040411902b44c01411027c340ff0b007c240cf07006c1402248c1551314142c08d0326a26c088930e022c5ec830b30cc5042b02908c5841b01304c1450901f40409c218aa6422a9500144c036d0085a381128b04941c0018300bf0802ec10)))
    (leaf 4 85 19 22 0x17612a3d0c46a09150918689a9d0b241472d20d7e19aa42b248464904d1c90add01ba1836d226ea408ec2133a007b200721003c10)
set_option maxHeartbeats 35000000 in
def chi191_lrlrll : Checked bhi191 ⟨0x24342e042627,0x42426002426⟩ :=
  ⟨shi191_lrlrll bhi191 ⟨0x24342e042627,0x42426002426⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lrlrll : Checked bhi171 ⟨0x24342e042627,0x42426002426⟩ :=
  ⟨shi191_lrlrll bhi171 ⟨0x24342e042627,0x42426002426⟩,by decide +kernel⟩

def shi191_lrlrlr : Scheme :=
  Relax.test 1 3
    (Relax.test 4 1
      (leaf 4 191 20 29 0xc3567c251712478d1483d0c1750498c440ac2c8ec248441c0ac140d923aa513a950b0dd030e8a3aa4339c42b0dc23385011c0c102049020413c02906021645000084055c2061c10)
      (Relax.test 1 4
        (Relax.test 4 3
          (leaf 6 140 20 29 0x1435494253d1242ed0c3d504654446cc2411923665133750b11d03078a3654334242b12c230dd01828c16fc898948115c410c421039200d11032500188c041480520303f4202cc10)
          (leaf 6 58 19 24 0x186a7d0944a860cd04598486b44c0e858dd036a906d70cc6e158e42307a0257226aa4099c41248420e4403a80038c01c900440c06a100a410))
        (leaf 6 63 21 32 0x1021286849008a281050c0d2820bb1105e8484a8140f89187d40c3d14605c3315e1587d08c172420cd012246086828452913064810aa24875104488423e920222800fa3007a1404c48003a200dc0c0548401d410)))
    (Relax.test 4 1
      (leaf 4 129 20 26 0x143500c2d4642533d0c335045c44400c2c664243241c33c14795133bd0b79c333bc2b00c232f4130250915501868c1678410e8212450001c400543012c2010c10)
      (leaf 4 41 18 25 0x164254f430b504210b1a4243144c450b2540e34838d0cc442b2708dbc134e4840d0959407b8c177227bc819e1047d00252022c40910c03c20))
set_option maxHeartbeats 35000000 in
def chi191_lrlrlr : Checked bhi191 ⟨0x24342c042e2f,0x4242400242e⟩ :=
  ⟨shi191_lrlrlr bhi191 ⟨0x24342c042e2f,0x4242400242e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lrlrlr : Checked bhi171 ⟨0x24342c042e2f,0x4242400242e⟩ :=
  ⟨shi191_lrlrlr bhi171 ⟨0x24342c042e2f,0x4242400242e⟩,by decide +kernel⟩

def chi191_lrlrl : Checked bhi191 ⟨0x24342c042627,0x42424002426⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) chi191_lrlrll chi191_lrlrlr
def chi171_lrlrl : Checked bhi171 ⟨0x24342c042627,0x42424002426⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) chi171_lrlrll chi171_lrlrlr

def shi191_lrlrr : Scheme :=
  leaf 4 42 20 22 0x6108500c351e4253012400d14be50400c343042438d1338d0b008a338c8338c3338c2b0ad0179c8907821135000549028c801342001c10
set_option maxHeartbeats 35000000 in
def chi191_lrlrr : Checked bhi191 ⟨0x34343c043637,0x40434003436⟩ :=
  ⟨shi191_lrlrr bhi191 ⟨0x34343c043637,0x40434003436⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lrlrr : Checked bhi171 ⟨0x34343c043637,0x40434003436⟩ :=
  ⟨shi191_lrlrr bhi171 ⟨0x34343c043637,0x40434003436⟩,by decide +kernel⟩

def chi191_lrlr : Checked bhi191 ⟨0x24342c042627,0x40424002426⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi191_lrlrl chi191_lrlrr
def chi171_lrlr : Checked bhi171 ⟨0x24342c042627,0x40424002426⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi171_lrlrl chi171_lrlrr

def chi191_lrl : Checked bhi191 ⟨0x24102c042627,0x40024002426⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi191_lrll chi191_lrlr
def chi171_lrl : Checked bhi171 ⟨0x24102c042627,0x40024002426⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi171_lrll chi171_lrlr

def shi191_lrr : Scheme :=
  Relax.test 5 4
    (Relax.test 4 2
      (leaf 4 108 20 25 0xc9541c853d84500c3541c2500c2c54c2401513dbd032a8a362c8300c2b5a423021019a8c1648a10148965c810144933441024290142100c8000c4000820)
      (leaf 4 30 19 18 0x64a92c852c08a030d4961280d138ca068120ca2159642364904044055a4496441158423b200361001c10))
    (leaf 3 159 21 24 0x570228050d4be84aa712453a8229d1100186800c2c4be1231448c03a27f1d03628518030cc02856c5423014808061049704201d1001e280061000386001020)
set_option maxHeartbeats 35000000 in
def chi191_lrr : Checked bhi191 ⟨0x2c102c042e2f,0x40004002c2e⟩ :=
  ⟨shi191_lrr bhi191 ⟨0x2c102c042e2f,0x40004002c2e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_lrr : Checked bhi171 ⟨0x2c102c042e2f,0x40004002c2e⟩ :=
  ⟨shi191_lrr bhi171 ⟨0x2c102c042e2f,0x40004002c2e⟩,by decide +kernel⟩

def chi191_lr : Checked bhi191 ⟨0x24102c042627,0x40004002426⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi191_lrl chi191_lrr
def chi171_lr : Checked bhi171 ⟨0x24102c042627,0x40004002426⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi171_lrl chi171_lrr

def chi191_l : Checked bhi191 ⟨0x241008042627,0x40000002426⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi191_ll chi191_lr
def chi171_l : Checked bhi171 ⟨0x241008042627,0x40000002426⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi171_ll chi171_lr

def shi191_rll : Scheme :=
  Relax.test 5 4
    (Relax.test 4 3
      (leaf 6 68 19 24 0x4790a8b1145e2a32c442c284b7448b281170c2a090449148ae251cc4212a03c6284ea44c9c8145882c90844e40320500e8819e0c19e1035c10)
      (leaf 6 28 18 23 0xec853b115948333448350a1d408348a6b2082c4a411084501e82869c814d105a4210e4401500172001050051022030450812410))
    (Relax.test 4 5
      (Relax.test 4 1
        (leaf 4 359 24 32 0xa38750be445042d1411bd0c11b86c070c5411bc4400bc2c0f14240f1c1c00515204e9421c0d1204ed021bf8d2089c5a13d45217a44a04ec420665011968a9050c41032c218e399005ed004ce8d02290b001685007e4401f9830100c2014f410)
        (Relax.test 1 4
          (Relax.test 4 2
            (leaf 5 63 19 26 0x62aa344568a0805151aa220ac2c488484e50a668913d027c8a4031287e210e5019d143ad2040a24a0c4115842064400e8001c80018816c0c18a102f410)
            (leaf 5 64 19 28 0x18aa8d114228629d04388a8c3110c8a12f51232a045630ac64119c5253894691084680c50a14c912c5204be20ae42103a007e3016640118501c881880c18a1032c10))
          (leaf 8 260 23 43 0x18c1d44422281f944059a2826f4300fe820bf06c0848a832911023c1e0af424055028041708080c103d14221aa240f5408654690100c20108b433f1488022503d44201128211d4049fc54994c891879021471042ea10d161900bbaa00ba5002ec88062d0067b1a017c300110580e64801088804900c04ee100fcc10)))
      (leaf 6 68 19 24 0x4790a8b1145e2a32c442c284b7448b281170c2a090449148ae251cc4212a03c6284ea44c9c8145882c90844e40320500e8819e0c19e1035c10))
set_option maxHeartbeats 35000000 in
def chi191_rll : Checked bhi191 ⟨0x2810082c2e2f,0x8000028282e⟩ :=
  ⟨shi191_rll bhi191 ⟨0x2810082c2e2f,0x8000028282e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rll : Checked bhi171 ⟨0x2810082c2e2f,0x8000028282e⟩ :=
  ⟨shi191_rll bhi171 ⟨0x2810082c2e2f,0x8000028282e⟩,by decide +kernel⟩

def shi191_rlrll : Scheme :=
  Relax.test 3 1
    (leaf 4 19 18 13 0xb4852540d3483030ac9c232704c151239409cc82034067c814f0841410)
    (Relax.test 1 3
      (Relax.test 3 2
        (leaf 5 14 17 19 0x212144a2665036e41850ad18465d123e81552084a033c815620a30848a0034800a201a0c088405410)
        (leaf 8 22 17 21 0xcc8542899d40eb906a5124a817f208c8954c422e808e286c902d441961093400990090503620360c128413410))
      (leaf 4 30 18 18 0x452143d133140dd4834508cfc13134494d02b92081d01092274c811a10424296d0840c80071000c20))
set_option maxHeartbeats 35000000 in
def chi191_rlrll : Checked bhi191 ⟨0x301038343637,0x100030303036⟩ :=
  ⟨shi191_rlrll bhi191 ⟨0x301038343637,0x100030303036⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrll : Checked bhi171 ⟨0x301038343637,0x100030303036⟩ :=
  ⟨shi191_rlrll bhi171 ⟨0x301038343637,0x100030303036⟩,by decide +kernel⟩

def shi191_rlrlrll : Scheme :=
  Relax.test 4 1
    (Relax.test 4 3
      (Relax.test 0 3
        (leaf 4 305 21 30 0xf7a48d850c1428226b1920c888afc2c216120b9071888284e98373e91bbb44e0ca162fd03822198db0ac4c846cfc1b0c20989746b22a246350251e80917084962209fd000c8382bc0c148840afc10)
        (leaf 4 75 20 34 0x21d243150c0dd0419c64404440543431c2c0a42405c1c31414119833f52345d134050b065034109b3e43306c2b0842334c1b064130640b05d1a6251218d02065292150111c2127d00ec0e0170702a830284202bc10))
      (Relax.test 3 4
        (leaf 6 1296 26 51 0x97d140d1143005a504043d1501d7c340ec70b005a4240ec707005a414163462c08c513124b42c0355030dea2cc492c830a410cc492c2b01ab08c45d41b020d04c02a5ca37857086081921bbe548654d1201694280a1502281268487016103a9424107d0139ce3840ea429055b086edd5d02e60702f4cdb07d30682001190ba615c1e9796083105401949300917401f2c4f07cea381ff28d040022c118687009310802b3410)
        (leaf 4 143 22 38 0x1f4500550c1974101a46406f1504944c02811040c341a10b00c4241a10700c41420e60c6652306344c8450b03b40c5f08b27920c22c332110ac10c2324506c0a4132c344825d0208742427d010cf087fe9500e04c039500dba383a68d070e2c39187013b08053410)))
    (Relax.test 1 4
      (Relax.test 4 2
        (leaf 6 17 17 15 0x35411b8488d039641890cc18569c233a09bd448da048501de409108429001410)
        (leaf 4 65 19 15 0xb3410d281c2c83048569d08d3a099ed1248a053b2082280e8481658420f200061003c10))
      (leaf 4 119 21 20 0xf6861394103e0a81dc2c246120c740d009062a43300a158ab08c468362941310e890e3408a3a030b4812be10829400148400f410))
set_option maxHeartbeats 35000000 in
def chi191_rlrlrll : Checked bhi191 ⟨0x20302e242627,0x2026202026⟩ :=
  ⟨shi191_rlrlrll bhi191 ⟨0x20302e242627,0x2026202026⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrll : Checked bhi171 ⟨0x20302e242627,0x2026202026⟩ :=
  ⟨shi191_rlrlrll bhi171 ⟨0x20302e242627,0x2026202026⟩,by decide +kernel⟩

def shi191_rlrlrlrll : Scheme :=
  Relax.test 3 2
    (leaf 4 122 20 27 0x3150c3b50422c540144c77c440942c5bc2431c1c314141051370d031a0a3754333ac2b0bc23b2d1217d0225501470a104c410902910d000385000c40438303d4203dc10)
    (leaf 4 308 22 33 0x6450c1c74108306c0df1510b44408f0b0d542419507082c144d860c76d2328944ca1d0b26d40d389826b744854d0202e30972c522a312843c4213c60474d013da28452c4107f0845750093e340038500e11013b8302a7080c2c10)
set_option maxHeartbeats 35000000 in
def chi191_rlrlrlrll : Checked bhi191 ⟨0x203e28242e2f,0x2e2020282e⟩ :=
  ⟨shi191_rlrlrlrll bhi191 ⟨0x203e28242e2f,0x2e2020282e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrlrll : Checked bhi171 ⟨0x203e28242e2f,0x2e2020282e⟩ :=
  ⟨shi191_rlrlrlrll bhi171 ⟨0x203e28242e2f,0x2e2020282e⟩,by decide +kernel⟩

def shi191_rlrlrlrlrl : Scheme :=
  Relax.test 3 2
    (Relax.test 4 2
      (Relax.test 4 3
        (leaf 6 41 19 21 0x245044c8887f0901a89a25033a866150ac4611b45121aa0427405c850d148117882310840c880950012900840c0921012410)
        (leaf 5 31 18 19 0x1a5046909095133b40e34831f0cc242b4508dd51231408a501b320514411d0843d000f200b0301b0807c10))
      (leaf 5 24 18 17 0x105044940de483090ad84232b448c502a32081d013b204e4412b0844500132008030170806c10))
    (Relax.test 2 3
      (Relax.test 4 2
        (leaf 5 41 19 25 0x25504018a89711032161c42402a269340dba890bd025b8a4031285e210a5015e143432040e2497c411084206440128001c8001880c40c0d6101a410)
        (Relax.test 2 4
          (Relax.test 4 3
            (leaf 4 27 18 22 0x5f4118c440b44d4d034b44895028d208d4520d128d4422d40690a1c72050c415908421100c3005c80051022830490813410)
            (leaf 4 34 18 19 0x1cd043144cc5039920c9d123f40b34820b129fc4237406ec815f105f4211d4006c800f101f830450817c10))
          (leaf 5 10 18 18 0x174108c44440905d03214081c8ab9208144a29108e4812b104dc21064401d000f201183029080ac10)))
      (Relax.test 4 2
        (leaf 5 37 19 25 0x20504028a887110f2120851333a066f0cc0615a842367a242d40954210b501491431520416248c441088420a44022800348002880060c00e1003410)
        (leaf 5 49 19 18 0x13e820751332a06ef20c2215a74231aa247340a9a4108d016e90285104de108b500169003a0c066100ec10)))
set_option maxHeartbeats 35000000 in
def chi191_rlrlrlrlrl : Checked bhi191 ⟨0x203028243e3f,0x202020383e⟩ :=
  ⟨shi191_rlrlrlrlrl bhi191 ⟨0x203028243e3f,0x202020383e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrlrlrl : Checked bhi171 ⟨0x203028243e3f,0x202020383e⟩ :=
  ⟨shi191_rlrlrlrlrl bhi171 ⟨0x203028243e3f,0x202020383e⟩,by decide +kernel⟩

def shi191_rlrlrlrlrr : Scheme :=
  Relax.test 3 2
    (leaf 5 79 21 23 0x5943052a084644400a16121090b202824d030ca198930ac498460b5121ce810d94046b913564811ae208c90840fa001c0c01da4013c0c06b8402cc10)
    (leaf 7 143 20 36 0x2950c39d047b44471424098147d9832ed231f51344d0b505039c98284d121dd0a2bd02280c284c526e44a24c42389813cd01ac0a197c89c448136c4140c215191034d00710d00a8c0068a03d480518502b440980304fc205e410)
set_option maxHeartbeats 35000000 in
def chi191_rlrlrlrlrr : Checked bhi191 ⟨0x203e28243e3f,0x282020283e⟩ :=
  ⟨shi191_rlrlrlrlrr bhi191 ⟨0x203e28243e3f,0x282020283e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrlrlrr : Checked bhi171 ⟨0x203e28243e3f,0x282020283e⟩ :=
  ⟨shi191_rlrlrlrlrr bhi171 ⟨0x203e28243e3f,0x282020283e⟩,by decide +kernel⟩

def chi191_rlrlrlrlr : Checked bhi191 ⟨0x203028243e3f,0x202020283e⟩ :=
  Checked.join (l:=1) (u:=4) (by decide +kernel) chi191_rlrlrlrlrl chi191_rlrlrlrlrr
def chi171_rlrlrlrlr : Checked bhi171 ⟨0x203028243e3f,0x202020283e⟩ :=
  Checked.join (l:=1) (u:=4) (by decide +kernel) chi171_rlrlrlrlrl chi171_rlrlrlrlrr

def chi191_rlrlrlrl : Checked bhi191 ⟨0x203028242e2f,0x202020282e⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) chi191_rlrlrlrll chi191_rlrlrlrlr
def chi171_rlrlrlrl : Checked bhi171 ⟨0x203028242e2f,0x202020282e⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) chi171_rlrlrlrll chi171_rlrlrlrlr

def shi191_rlrlrlrr : Scheme :=
  Relax.test 4 1
    (leaf 4 137 20 26 0x43d0c325043b464764440942c3b4243ac1c3b414265233b50b4fd034643344c2b10c230a41b76413ccd1215d022650181841034290c4212a50001c401942017410)
    (Relax.test 1 4
      (Relax.test 3 2
        (Relax.test 4 2
          (leaf 6 56 19 18 0x14e822a42437a06eb20c2a1980c2b3e8466d04d8e891550235a035f204502081c2915842024000a4001020)
          (leaf 7 13 17 11 0x23410aa0714834a11a104d0a0534821680d520460827421))
        (leaf 4 17 17 11 0x23410ba075c836211b504d0a051c82c6095b204a0836021))
      (leaf 4 39 19 27 0x5d4305e8200854168585d090780a055131ba06a520cae1993c234f8267d44806851550201a1261404f244e3c8103092de104fe1483c210fa002920196200dc20))
set_option maxHeartbeats 35000000 in
def chi191_rlrlrlrr : Checked bhi191 ⟨0x20302e242e2f,0x202020202e⟩ :=
  ⟨shi191_rlrlrlrr bhi191 ⟨0x20302e242e2f,0x202020202e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrlrr : Checked bhi171 ⟨0x20302e242e2f,0x202020202e⟩ :=
  ⟨shi191_rlrlrlrr bhi171 ⟨0x20302e242e2f,0x202020202e⟩,by decide +kernel⟩

def chi191_rlrlrlr : Checked bhi191 ⟨0x203028242e2f,0x202020202e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) chi191_rlrlrlrl chi191_rlrlrlrr
def chi171_rlrlrlr : Checked bhi171 ⟨0x203028242e2f,0x202020202e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) chi171_rlrlrlrl chi171_rlrlrlrr

def chi191_rlrlrl : Checked bhi191 ⟨0x203028242627,0x2020202026⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) chi191_rlrlrll chi191_rlrlrlr
def chi171_rlrlrl : Checked bhi171 ⟨0x203028242627,0x2020202026⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) chi171_rlrlrll chi171_rlrlrlr

def shi191_rlrlrr : Scheme :=
  Relax.test 3 1
    (leaf 4 19 18 13 0xb4852540d3483030ac9c232704c151239409cc82034067c814f0841410)
    (Relax.test 1 3
      (Relax.test 3 2
        (leaf 5 14 17 19 0x212144a2665036e41850ad18465d123e81552084a033c815620a30848a0034800a201a0c088405410)
        (leaf 8 37 18 21 0x104851f410d5133140e548341448fd02dd208ac4a8f10895019920564417f0848d0023200e0502b10180303f081fc10))
      (leaf 4 30 18 18 0x452143d133140dd4834508cfc13134494d02b92081d01092274c811a10424296d0840c80071000c20))
set_option maxHeartbeats 35000000 in
def chi191_rlrlrr : Checked bhi191 ⟨0x303038343637,0x30303036⟩ :=
  ⟨shi191_rlrlrr bhi191 ⟨0x303038343637,0x30303036⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrlrr : Checked bhi171 ⟨0x303038343637,0x30303036⟩ :=
  ⟨shi191_rlrlrr bhi171 ⟨0x303038343637,0x30303036⟩,by decide +kernel⟩

def chi191_rlrlr : Checked bhi191 ⟨0x203028242627,0x20202026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi191_rlrlrl chi191_rlrlrr
def chi171_rlrlr : Checked bhi171 ⟨0x203028242627,0x20202026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi171_rlrlrl chi171_rlrlrr

def chi191_rlrl : Checked bhi191 ⟨0x201028242627,0x20202026⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi191_rlrll chi191_rlrlr
def chi171_rlrl : Checked bhi171 ⟨0x201028242627,0x20202026⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi171_rlrll chi171_rlrlr

def shi191_rlrr : Scheme :=
  Relax.test 5 4
    (leaf 5 10 18 17 0x8c85641179d033b20c9d12094096c8203128d44209405a48135104e421092002440050802410)
    (Relax.test 4 5
      (Relax.test 4 1
        (leaf 4 47 21 23 0x33a1144ba1821d0410e2a12b1104a85825c2400a0e09505002a27bcd0341a8901d408898a401c4a25e21063404c789210c410668007b1001984000c10)
        (Relax.test 1 4
          (Relax.test 4 2
            (leaf 5 16 19 24 0x109aca1140a86165042f8884f0900689f3d0340a241f408ee2902c4a1688417405905083489669020512476208542104a000b2000a2001c10)
            (leaf 4 25 20 20 0x720450150c2a5042b44401513f7d03255121550242c821345201c4a27c4205d01598a151c811fc411dc2100d0000c4003c10))
          (leaf 4 42 21 26 0x18308a25d0c0f682061150888881ec2c1221201b0700b8299f5033368900742815a043145206e2510710829a02128a129a4093d1243a88210c2106a8007d1001484005c10)))
      (leaf 4 18 19 15 0x43411942213d03a19060f44822811f48201894591080680a3c812b0c273104ee1081c10))
set_option maxHeartbeats 35000000 in
def chi191_rlrr : Checked bhi191 ⟨0x2810282c2e2f,0x28282e⟩ :=
  ⟨shi191_rlrr bhi191 ⟨0x2810282c2e2f,0x28282e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rlrr : Checked bhi171 ⟨0x2810282c2e2f,0x28282e⟩ :=
  ⟨shi191_rlrr bhi171 ⟨0x2810282c2e2f,0x28282e⟩,by decide +kernel⟩

def chi191_rlr : Checked bhi191 ⟨0x201028242627,0x202026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi191_rlrl chi191_rlrr
def chi171_rlr : Checked bhi171 ⟨0x201028242627,0x202026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi171_rlrl chi171_rlrr

def chi191_rl : Checked bhi191 ⟨0x201008242627,0x202026⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi191_rll chi191_rlr
def chi171_rl : Checked bhi171 ⟨0x201008242627,0x202026⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi171_rll chi171_rlr

def shi191_rrl : Scheme :=
  Relax.test 5 4
    (Relax.test 4 3
      (leaf 5 28 21 26 0x191a21c8500626887114d104a00c4c15e2200342aeea044ac820922905112834884470c1360508692248e9021f441176108064000e9002c85002a201880c06084031c10)
      (leaf 5 13 20 18 0xec850ec452902518c839650223c821744a13442110a11fc890d441144210ac8010050074402603012c2013c10))
    (leaf 3 20 21 24 0x10852873114dc04a30d0414e220b9090b428400d1200685613408b418451c4200480828184380920a421008801791c05c0c000850050201800c06084030410)
set_option maxHeartbeats 35000000 in
def chi191_rrl : Checked bhi191 ⟨0x2c10082c2e2f,0x80000082c2e⟩ :=
  ⟨shi191_rrl bhi191 ⟨0x2c10082c2e2f,0x80000082c2e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rrl : Checked bhi171 ⟨0x2c10082c2e2f,0x80000082c2e⟩ :=
  ⟨shi191_rrl bhi171 ⟨0x2c10082c2e2f,0x80000082c2e⟩,by decide +kernel⟩

def shi191_rrrll : Scheme :=
  leaf 3 197 24 37 0xc950dfc853278250045a300498b100d13195d0b0d18b313c0ab1c309b1afc8312cc331c342b00098a2c41821f494a000d12000d0ab545020050d20050ca0cf0c225bc82032d0108c8a1261c8909f42185a150085d004934f03cbcb024e8a00c9c806750703d083027ec201e8c10
set_option maxHeartbeats 35000000 in
def chi191_rrrll : Checked bhi191 ⟨0x34103c343637,0x100034103436⟩ :=
  ⟨shi191_rrrll bhi191 ⟨0x34103c343637,0x100034103436⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rrrll : Checked bhi171 ⟨0x34103c343637,0x100034103436⟩ :=
  ⟨shi191_rrrll bhi171 ⟨0x34103c343637,0x100034103436⟩,by decide +kernel⟩

def shi191_rrrlrl : Scheme :=
  Relax.test 3 1
    (Relax.test 4 1
      (Relax.test 4 3
        (Relax.test 0 3
          (leaf 3 24 22 29 0x3865280094395140e74300950400513041c440050b041c240f10700141410d44c4a50b01740c058a310b0cc4842b01b08c04c1300742a2e502065404144210a54000e05000c100308300c30802c410)
          (leaf 4 35 22 30 0x30294048652b20943f5140fd43012504005130514440050d04f42412b0705151314542c07d0302028c51c331450ac0742300b04c07c0b00b44a6a50206d40413c2100c4402fd000d8140390300e508039c10))
        (leaf 5 54 24 36 0x100a533182503f5140ec50c0165040bd07410406c0fe4240d741c015c140181830b151310b50b11709b01c0931334830f3c3311bc2b01c42301c41302c5c21b694a023d0aa8dd02039929039d0903050103d8a106f421799190466150060d000cc87000683006242004b410))
      (leaf 4 21 21 18 0x1406a7702500a860dd410708481cd132124186f0cc028561342309a09eab40858a029148115e108034000184003c10))
    (Relax.test 1 3
      (Relax.test 4 1
        (leaf 3 35 21 29 0x8a82510a860994100189840c44026161090904383821414272898b742c0ba06060a327a198a30ac0b84601d12006857ef4081ca02558c1010248041042884218d00010200b80c04a84023410)
        (Relax.test 1 4
          (Relax.test 4 3
            (leaf 5 11 20 25 0x3f82501d0c0550415c4401c2c18c2414d1301d0b055032a4330442b05c2300d12dd502035013a8c13ac810a44115c210150001c8004850150300cc200c410)
            (leaf 5 25 21 23 0x20b4d204a34d041a61208544c20a063fc830ba1980f0ac3384601d12c0e81011404d39021d44111e1080e4400da00068c00364004e0c0158400d410))
          (leaf 4 0 20 26 0x38354b8250a50c0c50414444154241d8140450b0a5030d0a303c330fc2b0d423f5d020cd011a0c1194896748112c411842104d0008c800d05019830124200ec10)))
      (Relax.test 4 1
        (leaf 2 23 22 20 0x30009400d0c1474105244414909000c1400542c605030050cc60c230ad04c0150aa89408010c117a1040082100640003c3000408001010)
        (leaf 3 16 21 22 0x1106a8102500a860d74106d8481151307e8190320c2386600c2b0fa1185104c01a15c350200a8488f404d69020a041012148890840220001020)))
set_option maxHeartbeats 35000000 in
def chi191_rrrlrl : Checked bhi191 ⟨0x24342c242627,0x2424002426⟩ :=
  ⟨shi191_rrrlrl bhi191 ⟨0x24342c242627,0x2424002426⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rrrlrl : Checked bhi171 ⟨0x24342c242627,0x2424002426⟩ :=
  ⟨shi191_rrrlrl bhi171 ⟨0x24342c242627,0x2424002426⟩,by decide +kernel⟩

def shi191_rrrlrr : Scheme :=
  leaf 4 13 22 16 0x3280940151412d410014341cd0905950313120c5942300744ab0d0222e3084a0820064040208100808403c10
set_option maxHeartbeats 35000000 in
def chi191_rrrlrr : Checked bhi191 ⟨0x34343c343637,0x34003436⟩ :=
  ⟨shi191_rrrlrr bhi191 ⟨0x34343c343637,0x34003436⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rrrlrr : Checked bhi171 ⟨0x34343c343637,0x34003436⟩ :=
  ⟨shi191_rrrlrr bhi171 ⟨0x34343c343637,0x34003436⟩,by decide +kernel⟩

def chi191_rrrlr : Checked bhi191 ⟨0x24342c242627,0x24002426⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi191_rrrlrl chi191_rrrlrr
def chi171_rrrlr : Checked bhi171 ⟨0x24342c242627,0x24002426⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi171_rrrlrl chi171_rrrlrr

def chi191_rrrl : Checked bhi191 ⟨0x24102c242627,0x24002426⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi191_rrrll chi191_rrrlr
def chi171_rrrl : Checked bhi171 ⟨0x24102c242627,0x24002426⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi171_rrrll chi171_rrrlr

def shi191_rrrr : Scheme :=
  Relax.test 5 4
    (leaf 5 31 18 17 0x14c858f40e2c833f0aec423df40b748256109dc895b104ac210630054902f2001c40190802c10)
    (leaf 2 2 20 15 0x14845300251550412444154243c50319423a9d02270c200d100090000c500084000c3000820)
set_option maxHeartbeats 35000000 in
def chi191_rrrr : Checked bhi191 ⟨0x2c102c2c2e2f,0x2c2e⟩ :=
  ⟨shi191_rrrr bhi191 ⟨0x2c102c2c2e2f,0x2c2e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi171_rrrr : Checked bhi171 ⟨0x2c102c2c2e2f,0x2c2e⟩ :=
  ⟨shi191_rrrr bhi171 ⟨0x2c102c2c2e2f,0x2c2e⟩,by decide +kernel⟩

def chi191_rrr : Checked bhi191 ⟨0x24102c242627,0x2426⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi191_rrrl chi191_rrrr
def chi171_rrr : Checked bhi171 ⟨0x24102c242627,0x2426⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi171_rrrl chi171_rrrr

def chi191_rr : Checked bhi191 ⟨0x241008242627,0x2426⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi191_rrl chi191_rrr
def chi171_rr : Checked bhi171 ⟨0x241008242627,0x2426⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi171_rrl chi171_rrr

def chi191_r : Checked bhi191 ⟨0x201008242627,0x2026⟩ :=
  Checked.join (l:=2) (u:=5) (by decide +kernel) chi191_rl chi191_rr
def chi171_r : Checked bhi171 ⟨0x201008242627,0x2026⟩ :=
  Checked.join (l:=2) (u:=5) (by decide +kernel) chi171_rl chi171_rr

def certifiedhi191 : Checked bhi191 ⟨0x201008042627,0x2026⟩ :=
  Checked.join (l:=5) (u:=2) (by decide +kernel) chi191_l chi191_r
def certifiedhi171 : Checked bhi171 ⟨0x201008042627,0x2026⟩ :=
  Checked.join (l:=5) (u:=2) (by decide +kernel) chi171_l chi171_r

def bhi192 : Board := ⟨⟨[3, 5, 7, 11, 13, 19],5⟩,2,5,5,false⟩
def bhi172 : Board := ⟨⟨[3, 5, 7, 11, 13, 17],5⟩,2,5,5,false⟩

def shi192_llll : Scheme :=
  Relax.test 4 2
    (leaf 9 152 22 38 0x1b151007d2408345077d0c15f190b545405d0b06cc2416707009c1417948c7bd1303942c0a5032030ac0842302f06c10c13002428039023d02681589205a168ed4120094a41ed210f3404329a0f6c642089600c4540019100b34023b0e07523403603019d08023c10)
    (Relax.test 2 4
      (Relax.test 4 1
        (leaf 5 16 17 12 0x6a821f0515a07648362119504ed90484125e80a00c0c8401c10)
        (leaf 5 15 17 12 0x46821d40dd906bc2336098f40aa904b4126a80e720499004420))
      (leaf 5 33 18 14 0x6f4111c144140e64836108ca4132940b748249049a5011b200d030350803c10))
set_option maxHeartbeats 35000000 in
def chi192_llll : Checked bhi192 ⟨0x20302e262227,0x2026222026⟩ :=
  ⟨shi192_llll bhi192 ⟨0x20302e262227,0x2026222026⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_llll : Checked bhi172 ⟨0x20302e262227,0x2026222026⟩ :=
  ⟨shi192_llll bhi172 ⟨0x20302e262227,0x2026222026⟩,by decide +kernel⟩

def shi192_lllrll : Scheme :=
  Relax.test 3 1
    (leaf 9 25 17 21 0x2d0c3682091325888f424120e330522a07a4333e09bb4482a147c4246095d4857a0209000820600c23840ac10)
    (leaf 9 19 17 24 0xe86414103898fc440a163d0905838a4143289af40eba24450a168155148d8843c125a80ab104a220150004206c0c22840cc10)
set_option maxHeartbeats 35000000 in
def chi192_lllrll : Checked bhi192 ⟨0x203e282e222f,0x2e202a202e⟩ :=
  ⟨shi192_lllrll bhi192 ⟨0x203e282e222f,0x2e202a202e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_lllrll : Checked bhi172 ⟨0x203e282e222f,0x2e202a202e⟩ :=
  ⟨shi192_lllrll bhi172 ⟨0x203e282e222f,0x2e202a202e⟩,by decide +kernel⟩

def shi192_lllrlrl : Scheme :=
  Relax.test 3 1
    (Relax.test 4 1
      (Relax.test 4 3
        (leaf 10 21 18 19 0xbd0435110c4140342c6d030f0cc1c1b1b04c3d122140a0c82131287c4241048ad01472011030430809410)
        (leaf 7 10 16 15 0x650454146d03ac8344130d02dc82344a64427c126d019480283074203410))
      (leaf 5 9 17 14 0xba08350332419304c6a04b4822e2121048ea03248152400f100e8404410))
    (Relax.test 1 3
      (Relax.test 4 1
        (leaf 9 48 18 19 0x13504831119c142742d1d034140b8c82171487c4a3f10a3c1269405f4410d402bc8004102f830bb081dc10)
        (Relax.test 1 4
          (Relax.test 4 3
            (leaf 7 18 17 17 0x6d0462221940c3a24650296410b1295884e4125e80e72045892fc417e40660c27840e410)
            (leaf 5 9 16 16 0x3d0435037c833d029c821c4a74426c125d01ac818c4164801440c03094206c10))
          (leaf 7 19 17 16 0x42820313188888d0332815720958851c125e80ff20608827c800420760c29840e410)))
      (Relax.test 4 1
        (leaf 9 19 17 17 0x95046e22270512a07641332815d2085894bc426a091d407e08235005e400510080608420)
        (leaf 5 25 18 14 0x3941095035d20de41321409f48253109241243406ec818a104ac80131009c20)))
set_option maxHeartbeats 35000000 in
def chi192_lllrlrl : Checked bhi192 ⟨0x2030283e223f,0x20203a203e⟩ :=
  ⟨shi192_lllrlrl bhi192 ⟨0x2030283e223f,0x20203a203e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_lllrlrl : Checked bhi172 ⟨0x2030283e223f,0x20203a203e⟩ :=
  ⟨shi192_lllrlrl bhi172 ⟨0x2030283e223f,0x20203a203e⟩,by decide +kernel⟩

def shi192_lllrlrr : Scheme :=
  Relax.test 3 1
    (leaf 7 16 18 19 0xad042b110a824290500d0b1940c0c331f04c4502b92085c4a19108ec1235404190049200c8303b0807410)
    (leaf 9 19 18 20 0x394101c4c31110f02431050150b1d40c6d02e52082452271091412394053c4106400dc8004101c0305d080f410)
set_option maxHeartbeats 35000000 in
def chi192_lllrlrr : Checked bhi192 ⟨0x203e283e223f,0x2a202a203e⟩ :=
  ⟨shi192_lllrlrr bhi192 ⟨0x203e283e223f,0x2a202a203e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_lllrlrr : Checked bhi172 ⟨0x203e283e223f,0x2a202a203e⟩ :=
  ⟨shi192_lllrlrr bhi172 ⟨0x203e283e223f,0x2a202a203e⟩,by decide +kernel⟩

def chi192_lllrlr : Checked bhi192 ⟨0x2030283e223f,0x20202a203e⟩ :=
  Checked.join (l:=2) (u:=4) (by decide +kernel) chi192_lllrlrl chi192_lllrlrr
def chi172_lllrlr : Checked bhi172 ⟨0x2030283e223f,0x20202a203e⟩ :=
  Checked.join (l:=2) (u:=4) (by decide +kernel) chi172_lllrlrl chi172_lllrlrr

def chi192_lllrl : Checked bhi192 ⟨0x2030282e222f,0x20202a202e⟩ :=
  Checked.join (l:=4) (u:=2) (by decide +kernel) chi192_lllrll chi192_lllrlr
def chi172_lllrl : Checked bhi172 ⟨0x2030282e222f,0x20202a202e⟩ :=
  Checked.join (l:=4) (u:=2) (by decide +kernel) chi172_lllrll chi172_lllrlr

def shi192_lllrr : Scheme :=
  Relax.test 4 2
    (leaf 5 44 18 21 0x250c93410144c99111ac246b051d503410cc142bd708c141b3b04edd12f61083c126b484fd01034003040190805010)
    (Relax.test 2 4
      (Relax.test 4 1
        (leaf 5 9 16 15 0x75044c145d03bc83942334131502d48238424c126d011c800c4010302c20)
        (leaf 5 13 17 14 0x11a0855036241b708cc8263d0292411c1092824bd01c2409320048803c20))
      (leaf 5 15 17 14 0x18a085044460a1940ec906ac232a099540b09048c1266808920070604c20))
set_option maxHeartbeats 35000000 in
def chi192_lllrr : Checked bhi192 ⟨0x20302e2e222f,0x202222202e⟩ :=
  ⟨shi192_lllrr bhi192 ⟨0x20302e2e222f,0x202222202e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_lllrr : Checked bhi172 ⟨0x20302e2e222f,0x202222202e⟩ :=
  ⟨shi192_lllrr bhi172 ⟨0x20302e2e222f,0x202222202e⟩,by decide +kernel⟩

def chi192_lllr : Checked bhi192 ⟨0x2030282e222f,0x202022202e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) chi192_lllrl chi192_lllrr
def chi172_lllr : Checked bhi172 ⟨0x2030282e222f,0x202022202e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) chi172_lllrl chi172_lllrr

def chi192_lll : Checked bhi192 ⟨0x203028262227,0x2020222026⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) chi192_llll chi192_lllr
def chi172_lll : Checked bhi172 ⟨0x203028262227,0x2020222026⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) chi172_llll chi172_lllr

def shi192_llr : Scheme :=
  Relax.test 5 4
    (Relax.test 3 2
      (leaf 5 8 17 12 0x26429140d0906442322099140949046c120e80c920440602420)
      (Relax.test 2 3
        (Relax.test 3 1
          (leaf 6 31 18 13 0x11c852b40dfc833f04c6502792099c424b0495501b32043c40160c07c20)
          (leaf 5 9 16 13 0x54853d038c833d02b4827c4274124501bc819441f83094206c10))
        (leaf 5 25 18 15 0xe4852340d54836708cac132b40a048240109041231406bc810b2006440060c06420)))
    (Relax.test 3 2
      (leaf 5 8 17 12 0x26429140d0906442322099140949046c120e80c920440602420)
      (leaf 11 211 23 44 0x2e18a0362552304280152c001a191554104da898dcd0b04ba0661d24c70245822c8303cb845685281c4a10cdd12022a044ec348d3c650418c236590469e1681d02900c44a3ab8844e306831209002189004a121f140405c5088ec817362a0b204c0208900475006fe1a016e280438480a64801140a0003100512100ad410))
set_option maxHeartbeats 35000000 in
def chi192_llr : Checked bhi192 ⟨0x301038363237,0x30323036⟩ :=
  ⟨shi192_llr bhi192 ⟨0x301038363237,0x30323036⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_llr : Checked bhi172 ⟨0x301038363237,0x30323036⟩ :=
  ⟨shi192_llr bhi172 ⟨0x301038363237,0x30323036⟩,by decide +kernel⟩

def chi192_ll : Checked bhi192 ⟨0x201028262227,0x20222026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi192_lll chi192_llr
def chi172_ll : Checked bhi172 ⟨0x201028262227,0x20222026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi172_lll chi172_llr

def shi192_lr : Scheme :=
  Relax.test 5 3
    (Relax.test 4 5
      (Relax.test 4 2
        (leaf 6 59 19 23 0x831141e8624d040d8a8051317a2208c2c4e84823070f60a48d125e125111480e2501c421682457404c22081500050816a0c1c21028c10)
        (Relax.test 2 4
          (leaf 9 8581 27 55 0x1a0835463c0668001465226188a062e5301790a20a7b5142789a180bc941059083e24b8c54060688896657493a72e501805c232003249d386280c00c103b9d520303a940ee64480c0c850003102253e1b49e7c3495a90492b524824344884dd1d0483410a0889b50100211c2c6d618498de20df3d5d0b05eb617cf46403854b80383d500e15a600e0e440309a8000038e0013c1800e0f2c01c1c50038a4900714101b83f1c0584c3014c88500007080f7ac0c12cc6101852c10)
          (leaf 10 24 18 21 0xc4d371148d0405130e44440090d4140b4486502e9208a4424f048fd015510431100640134800610250307b0815410)))
      (Relax.test 5 4
        (Relax.test 4 3
          (leaf 9 12 17 16 0x36429b11528885d120a812f208c8848c122a80c520538822c800820640c1d840b410)
          (leaf 7 10 17 15 0x17214b88aac830e812920828944c4246090f4062902ac410420480c158407c10))
        (leaf 9 12 17 16 0x36429b11528885d120a812f208c8848c122a80c520538822c800820640c1d840b410)))
    (Relax.test 4 5
      (Relax.test 4 2
        (leaf 6 25 18 23 0x1d0c4741014540313164440d0b13c240d07104146b40e2d1274249ec52031284412274047c61291040d0006101e0304d080d410)
        (leaf 10 228 24 34 0xf8554590450ffd1403850c02b504001c5c235454019c4c02ac440205a300150b92dd0309298202f91a0988c22a40922c4c8200744a289c4227041200a12904150906ed0109506112144102550006b8a000389000388007505007a44000383006f420006c10))
      (leaf 7 9 17 15 0x152152a06ac830a812920828944c4242090b4062902ac410420380c118405c10))
set_option maxHeartbeats 35000000 in
def chi192_lr : Checked bhi192 ⟨0x2810082e2a2f,0x2a282e⟩ :=
  ⟨shi192_lr bhi192 ⟨0x2810082e2a2f,0x2a282e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_lr : Checked bhi172 ⟨0x2810082e2a2f,0x2a282e⟩ :=
  ⟨shi192_lr bhi172 ⟨0x2810082e2a2f,0x2a282e⟩,by decide +kernel⟩

def chi192_l : Checked bhi192 ⟨0x201008262227,0x222026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi192_ll chi192_lr
def chi172_l : Checked bhi172 ⟨0x201008262227,0x222026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi172_ll chi172_lr

def shi192_rlll : Scheme :=
  Relax.test 3 2
    (Relax.test 4 2
      (Relax.test 4 3
        (leaf 10 177 23 39 0x1402740142e808c350b682a01b5102a69207550c0568a8033130396220a6c340d78581e30702ea9180a913008a1602d40c7e45585443312e85602b08c4b60d80ec13043a340724281ca0902a1c044a3407fc58005c9001b11008aa002843822746844a8b04be0e02040c057e10082410)
        (leaf 10 179 20 30 0x443508c1d5cc157cd0c09504704540142c7bc2479c1c0bc140d98384d239250b950a30bc8b954838b4339242b0dc2318413159821650a2909a35412341302c5005c0702a030594202d410))
      (leaf 10 16 17 15 0x250557a08a4141a81b720c48667c2322098b40b29048c123240200c0e8401410))
    (Relax.test 2 3
      (Relax.test 4 2
        (leaf 10 36 18 23 0x24350307524150d4301d040d1317444650901c1c65051dd230942c1d03ed0cc0c1b0704c190218108e41202101a8304d0808410)
        (Relax.test 2 4
          (leaf 9 1124 24 47 0x1b909d04f85d08443523141513f54400511c0621142cc50c0625044a4c54057c140b6d2307411308950b091503184c9b08cc1318e1c2484d9a12918a14c1023cf0d24fe0c20798924fe48237c8524fe4426f14128e11c0bc09a03eb1601f59301f5d2011ad001a9ce0001cc01a9cb01a98a0010090001880c33c701a986001905000184054a03039f4201ab410)
          (leaf 9 10 18 18 0x17054350c0f4106c44380905c140942c2d030f06c44139d2086442230480d0015200f8302b0806c10)))
      (Relax.test 4 2
        (leaf 7 77 19 23 0x3075420a85d0c2a8a80d131c2220242c71848870500a85a0503cd866050aeee1183c1b04827901080e0d0ec12022000a10052100a810)
        (leaf 9 24 18 16 0x370551d043b05055035920c54334108c64131340a5c821e108bc12192002c40220c08c20)))
set_option maxHeartbeats 35000000 in
def chi192_rlll : Checked bhi192 ⟨0x22322a260227,0x22222220026⟩ :=
  ⟨shi192_rlll bhi192 ⟨0x22322a260227,0x22222220026⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rlll : Checked bhi172 ⟨0x22322a260227,0x22222220026⟩ :=
  ⟨shi192_rlll bhi172 ⟨0x22322a260227,0x22222220026⟩,by decide +kernel⟩

def shi192_rllr : Scheme :=
  Relax.test 5 4
    (Relax.test 3 2
      (Relax.test 4 1
        (leaf 10 45 18 13 0x17c855f055ac143b40ec483250cd4c232d04f74826104970304f0803c10)
        (leaf 10 11 17 12 0x3242990544a06a48336119304db9048c12a240980c0a8401410))
      (Relax.test 2 3
        (Relax.test 4 1
          (leaf 10 22 17 14 0x1790abc156a0a2340e490664333a09df2091884c4122640480c1b8404c10)
          (leaf 5 20 18 15 0xac8503074ac151940d04832104d748237108f41285204190013200c830290803410))
        (Relax.test 4 1
          (leaf 5 43 18 13 0x16c855b05594143540eac83230cda4232b04f4c822810964123c0c0f420)
          (leaf 5 10 17 14 0xb90a5c151681a320d18460c1b2209af20890846c128e408710060603420))))
    (leaf 10 24 20 23 0x470850243500c1d1341502d2400d0c8450400c5400c1c1c4142152303d0b03c8b19c83214332e8c22ec820941200900008800e0300c42002410)
set_option maxHeartbeats 35000000 in
def chi192_rllr : Checked bhi192 ⟨0x32103a360237,0x20032320036⟩ :=
  ⟨shi192_rllr bhi192 ⟨0x32103a360237,0x20032320036⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rllr : Checked bhi172 ⟨0x32103a360237,0x20032320036⟩ :=
  ⟨shi192_rllr bhi172 ⟨0x32103a360237,0x20032320036⟩,by decide +kernel⟩

def chi192_rll : Checked bhi192 ⟨0x22102a260227,0x20022220026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi192_rlll chi192_rllr
def chi172_rll : Checked bhi172 ⟨0x22102a260227,0x20022220026⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi172_rlll chi172_rllr

def shi192_rlrll : Scheme :=
  Relax.test 4 2
    (Relax.test 3 1
      (leaf 10 50 19 26 0x1a3280c4d3288a0d0d4060e994150fa180f41022261cc44428481d070d20a4a433018361304c4081358c260124161089a09015001c8c0ce0c1121014410)
      (leaf 10 115 20 27 0x5c6500c4d2e44505c3500c1d39c153b50c3b4540844c41444514245441c0f9028d0c2734527dc4a16c12db14165c6140c4110d00280a04505029c40b78306c42068410))
    (Relax.test 2 4
      (Relax.test 3 1
        (leaf 10 35 18 22 0x31351c45030751c151143045045b1113414810cc941b1104d9c8203128544247048090034280fc8006102e030790813c10)
        (leaf 10 87 20 26 0xc4d2c44500c1d2c4150950c06d04014540844c36c440ec1c26c14110c23209251c829f45201c4a0a4421f4120244943c41009003e0a000c409c0305e42043410))
      (Relax.test 3 1
        (leaf 9 13 19 23 0x31343a2280c1d0e82a034303e820344c0f888ae090120e08c140a8362504c0e8164c82128844d0480c800088001080740c09e100c410)
        (leaf 10 39 21 25 0xc4d0aa228030742a82a02d0c0a28201f1302d8886f02405e0e04505011a042709284a410651086a8240f8c10122490f1043a2400290001c401ec0c09584034c10)))
set_option maxHeartbeats 35000000 in
def chi192_rlrll : Checked bhi192 ⟨0x2a3a082e022f,0xa2a002a002e⟩ :=
  ⟨shi192_rlrll bhi192 ⟨0x2a3a082e022f,0xa2a002a002e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rlrll : Checked bhi172 ⟨0x2a3a082e022f,0xa2a002a002e⟩ :=
  ⟨shi192_rlrll bhi172 ⟨0x2a3a082e022f,0xa2a002a002e⟩,by decide +kernel⟩

def shi192_rlrlrl : Scheme :=
  Relax.test 3 1
    (Relax.test 4 1
      (Relax.test 4 3
        (leaf 10 71 19 22 0x646a3c850189a8f114060ea3c150e898b31103a0e26c14568662306c4a09c24821a8848d0481c80220a001081800c1f21027c10)
        (leaf 10 27 17 19 0x39214189adc45060eb70544838cc14be41a30cc78366413da4139109f82419000c207e0c2a840c410))
      (leaf 10 23 18 15 0xbc852f114bc150b22d1483130cc94136d208a4424b04ac48103201a830470809410))
    (Relax.test 1 3
      (Relax.test 4 1
        (leaf 10 45 19 23 0x3234b64280c4d2d88a03074b60a894540989875110420e0cc144890433148c62112c1202892671040c800e8a0031015c0c19e1026410)
        (Relax.test 1 4
          (Relax.test 4 3
            (leaf 12 23 18 19 0xbc852f114bc150b130ec444920834522d108dc1217225bc810312514410440070a005202e0306d0813410)
            (leaf 10 28 18 21 0xc8d392140c4d391140c1d390542c8b5b20d6c824510924121f2261c81631041900162801c800b10340307d0815410))
          (leaf 10 59 20 21 0xc8d1dc8500c4d1dc4500c1d1dc1501c4c2a4442201426c8219c422a41224c89a5c813bc4103900094800fc408b0304ec203cc10)))
      (Relax.test 4 1
        (leaf 7 13 18 16 0x1b2146c451b0544c5427110141c0905034336b04ce482351081c12c21044440110803810)
        (leaf 10 21 18 15 0xac852b114ac154520c0c336b04d5c8241108cc127b20648410f2005c40240c09420)))
set_option maxHeartbeats 35000000 in
def chi192_rlrlrl : Checked bhi192 ⟨0x3a10083e023f,0x1a00003a003e⟩ :=
  ⟨shi192_rlrlrl bhi192 ⟨0x3a10083e023f,0x1a00003a003e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rlrlrl : Checked bhi172 ⟨0x3a10083e023f,0x1a00003a003e⟩ :=
  ⟨shi192_rlrlrl bhi172 ⟨0x3a10083e023f,0x1a00003a003e⟩,by decide +kernel⟩

def shi192_rlrlrr : Scheme :=
  Relax.test 3 1
    (leaf 10 44 20 22 0xc8d78c8500c4d0dc4500c1d0dc159d10405c4c0f4440441c0cc1409c1b0c4130ec8211c421bc120390003080018403483022c2017410)
    (leaf 10 28 19 24 0x191b2d2140626894450183a2505704820344c148881b070360a040921a904131283e2112c122e8820640088500188002880bc0c0e61015410)
set_option maxHeartbeats 35000000 in
def chi192_rlrlrr : Checked bhi192 ⟨0x3a3a083e023f,0xa0a003a003e⟩ :=
  ⟨shi192_rlrlrr bhi192 ⟨0x3a3a083e023f,0xa0a003a003e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rlrlrr : Checked bhi172 ⟨0x3a3a083e023f,0xa0a003a003e⟩ :=
  ⟨shi192_rlrlrr bhi172 ⟨0x3a3a083e023f,0xa0a003a003e⟩,by decide +kernel⟩

def chi192_rlrlr : Checked bhi192 ⟨0x3a10083e023f,0xa00003a003e⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi192_rlrlrl chi192_rlrlrr
def chi172_rlrlr : Checked bhi172 ⟨0x3a10083e023f,0xa00003a003e⟩ :=
  Checked.join (l:=5) (u:=4) (by decide +kernel) chi172_rlrlrl chi172_rlrlrr

def chi192_rlrl : Checked bhi192 ⟨0x2a10082e022f,0xa00002a002e⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi192_rlrll chi192_rlrlr
def chi172_rlrl : Checked bhi172 ⟨0x2a10082e022f,0xa00002a002e⟩ :=
  Checked.join (l:=4) (u:=5) (by decide +kernel) chi172_rlrll chi172_rlrlr

def shi192_rlrr : Scheme :=
  Relax.test 4 5
    (leaf 10 33 20 25 0x3804502c3500c1d164152352423d0c0444c1fc44234341f41c00c14045232a11300d0b8ad0300c1b2a413011023ac4a0ac120ad00134400f0300f4200ac10)
    (Relax.test 5 4
      (Relax.test 4 1
        (leaf 10 49 18 16 0x6d215b41573052ed03b320cf4331f06cc413d52099c42770487c800e10298307d080d410)
        (leaf 10 20 18 15 0xb4852d05535034520c54332304d8c82271090412a52042480111014030390806410))
      (leaf 7 8 17 15 0x13214982b1844060e13050fa07c4832209a7208e88454121620020c058401810))
set_option maxHeartbeats 35000000 in
def chi192_rlrr : Checked bhi192 ⟨0x2a102a2e022f,0x200022a002e⟩ :=
  ⟨shi192_rlrr bhi192 ⟨0x2a102a2e022f,0x200022a002e⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rlrr : Checked bhi172 ⟨0x2a102a2e022f,0x200022a002e⟩ :=
  ⟨shi192_rlrr bhi172 ⟨0x2a102a2e022f,0x200022a002e⟩,by decide +kernel⟩

def chi192_rlr : Checked bhi192 ⟨0x2a10082e022f,0x200002a002e⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi192_rlrl chi192_rlrr
def chi172_rlr : Checked bhi172 ⟨0x2a10082e022f,0x200002a002e⟩ :=
  Checked.join (l:=5) (u:=3) (by decide +kernel) chi172_rlrl chi172_rlrr

def chi192_rl : Checked bhi192 ⟨0x221008260227,0x20000220026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi192_rll chi192_rlr
def chi172_rl : Checked bhi172 ⟨0x221008260227,0x20000220026⟩ :=
  Checked.join (l:=3) (u:=5) (by decide +kernel) chi172_rll chi172_rlr

def shi192_rr : Scheme :=
  Relax.test 3 5
    (Relax.test 4 5
      (Relax.test 3 2
        (leaf 7 53 21 17 0x44353a60a8154900a8a80650b0061583108c0a8260990209c2904704b5a20202500008280680c03284001410)
        (leaf 7 276 24 23 0xfc35000c1d25bc15015d2400150c015c5c00145401ad0b00750301fc1302790206e052010c4a05dc42062c120131418aa901005d000188500024400c98300a6c20023c10))
      (leaf 9 111 22 28 0x2129400c8d01721408435003074f4c1503348c0450b05328c0409303322c08c3302306c044130524080c8820510481b181e1640414ca10d12040210004b2800f8900052005903011b08015c10))
    (leaf 9 437 24 23 0xe465000c4d01944500dc35000c1d3be415025102012c4207d412077141dc210102c8610d8441001930001d20001900072470052860072050052c401b103013d420073c10)
set_option maxHeartbeats 35000000 in
def chi192_rr : Checked bhi192 ⟨0x221008262227,0x220026⟩ :=
  ⟨shi192_rr bhi192 ⟨0x221008262227,0x220026⟩,by decide +kernel⟩
set_option maxHeartbeats 35000000 in
def chi172_rr : Checked bhi172 ⟨0x221008262227,0x220026⟩ :=
  ⟨shi192_rr bhi172 ⟨0x221008262227,0x220026⟩,by decide +kernel⟩

def chi192_r : Checked bhi192 ⟨0x221008260227,0x220026⟩ :=
  Checked.join (l:=5) (u:=1) (by decide +kernel) chi192_rl chi192_rr
def chi172_r : Checked bhi172 ⟨0x221008260227,0x220026⟩ :=
  Checked.join (l:=5) (u:=1) (by decide +kernel) chi172_rl chi172_rr

def certifiedhi192 : Checked bhi192 ⟨0x201008260227,0x220026⟩ :=
  Checked.join (l:=1) (u:=5) (by decide +kernel) chi192_l chi192_r
def certifiedhi172 : Checked bhi172 ⟨0x201008260227,0x220026⟩ :=
  Checked.join (l:=1) (u:=5) (by decide +kernel) chi172_l chi172_r

def btie171 : Board := ⟨⟨[3, 5, 7, 11, 13, 17],6⟩,1,1,1,true⟩

def stie171_lll : Scheme :=
  Relax.test 4 3
    (Relax.test 0 3
      (leaf 3 0 23 24 0x110aa13d094db80a80c124016a1800415048a2200b4340db8480310704ec9180d5032771460050cc0721589dc230198265e4487a6a8083a02904d04200f40010e10037c10)
      (leaf 4 0 22 30 0xe15423425002074be0150d449004d0c0041503ec440d30903a41c01648c0450312628c2bc330fd0ac05c2300f04c05c0b28c487295010600a4048210545000212000f400388b034e1c0150500890802bc10))
    (leaf 5 0 27 51 0x43d39407e85a84328ad06ee13a01b22540a2c3a829586d021e0ba00d81541dd61292e48150733ac8000b41007761a0435c2c0106848111107003c60a00a7dab0e67b46346166c3890c182e192b0733236015140c1dac598d180ab011e146346026c053c498733c830343866193f0ac053e11867341b014582605c37041ccca480b89291faf243404d404031010b0025b064d0ae004cc403001e7830020b0626a0e0099b0c01276100397c10)
set_option maxHeartbeats 35000000 in
def ctie171_lll : Checked btie171 ⟨0x26362e042627,0x42626000426⟩ :=
  ⟨stie171_lll btie171 ⟨0x26362e042627,0x42626000426⟩,by decide +kernel⟩

def stie171_llr : Scheme :=
  Relax.test 1 4
    (Relax.test 4 2
      (leaf 4 0 21 18 0x2c90a0f4252c00a8c049029848220a30de418310cc018560b42305a0992c486eda024b0c1248509252041b84201c10)
      (leaf 4 0 21 15 0x592142384a5701510e418590ac2d8460bc131aa41128486e5a0230489062108412000f84001c10))
    (leaf 4 0 21 15 0x4f094b002a205040ce121c20504b9061e42312e0994a486faa02528a1bba4094a1846d84203c10)
set_option maxHeartbeats 35000000 in
def ctie171_llr : Checked btie171 ⟨0x36103e043637,0x40036000436⟩ :=
  ⟨stie171_llr btie171 ⟨0x36103e043637,0x40036000436⟩,by decide +kernel⟩

def ctie171_ll : Checked btie171 ⟨0x26102e042627,0x40026000426⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) ctie171_lll ctie171_llr

def stie171_lrll : Scheme :=
  Relax.test 3 2
    (leaf 4 0 23 26 0x1c222831c2526b02a1945102e0920654440b40781710902d20e077da30ef2461de28c25e1986a42b01b84641c50483890d22d0103b0920041042541495487001408000c0c01de10050c10)
    (leaf 4 0 25 28 0x4ca2282e10947f302a0ed9440a649200dc1b022b0b811d44408ac1e053309022b8384d3dc21350a109a83082f68a41fbc4a0336210d845046c22430e4d01003e2084d60a47870e014b850054a2000dc0c011084014f410)
set_option maxHeartbeats 35000000 in
def ctie171_lrll : Checked btie171 ⟨0x2e3e08042e2f,0xc2e00000c2e⟩ :=
  ⟨stie171_lrll btie171 ⟨0x2e3e08042e2f,0xc2e00000c2e⟩,by decide +kernel⟩

def stie171_lrlrll : Scheme :=
  Relax.test 4 2
    (Relax.test 4 3
      (leaf 6 0 24 47 0x89485073c45065c2500901d2ad01517b94415992401c86c0bb85c0e14440ba03c0cbc241f15a310c12310d8a30854330fe42b0204232135c122ada125398101fd61249141249121b6d5011e7c8900bc4100482900a5c00315a003418003455003414003453003412003450000a0d00340c00140b00310a000a4900d748033707007f8501210300c8c20075c10)
      (leaf 4 0 22 37 0x27c850a11141fc25002074c68151024903903c0ed0900098313448c4c8a300324c4cc8305f0cc4cc2b03f08ca91812a0504a9121d314049748906f10406421006600019400074c001920007400018c00282c004c900d120102070054140400300c108018410))
    (leaf 4 0 22 26 0x5721418c450590947b0150be48c25c830110cc2f42b03d08c3298212a3084ac821a6604689411a24860a5010843045c48907310412c2107b2009a8700461402383008708013c10)
set_option maxHeartbeats 35000000 in
def ctie171_lrlrll : Checked btie171 ⟨0x3e100c043e3f,0x1c0004001c3e⟩ :=
  ⟨stie171_lrlrll btie171 ⟨0x3e100c043e3f,0x1c0004001c3e⟩,by decide +kernel⟩

def stie171_lrlrlrl : Scheme :=
  Relax.test 4 2
    (leaf 4 0 25 47 0x3112140360da08dc4505661280020747fc02a1cb94411149200e41b017b0b8108c4405f01e04f10908e6b84260142135c61053d1482aa89406bc421b2ee08d8f6847e430205cd611b28a08d944861f1a0208a8c107185086492241ca90205644100ca10800f700007300003d50001ca0000f4c0007240003d0004d06004812004940e0093050038e20086a0c01db8400f0c10)
    (Relax.test 2 4
      (Relax.test 4 3
        (leaf 4 0 22 29 0x224850871142942533205439c441c86087c1421f030871c8209b14861c4a06d108ae9812b6504ad921d934040d0a121b224214410610843d8a000b2402c4802941c03d8500811007c8300f70803ec10)
        (leaf 4 0 21 28 0x66428311141d84a488150c241892608582842c0c21424101d148488940dc421f0c08f65047b2433450104c508c9224208820cc2108c50043200850e0118500622008e0c02384012c10))
      (leaf 4 0 19 23 0x17214262284c252d02a1b1113c120d8c2ae9041f128522113141262438140452449a86120882570841e400d050058806a0c06a100e410))
set_option maxHeartbeats 35000000 in
def ctie171_lrlrlrl : Checked btie171 ⟨0x3e10080c3e3f,0x1c0000081c3e⟩ :=
  ⟨stie171_lrlrlrl btie171 ⟨0x3e10080c3e3f,0x1c0000081c3e⟩,by decide +kernel⟩

def stie171_lrlrlrr : Scheme :=
  Relax.test 4 2
    (leaf 4 0 23 44 0xa390a0e11142261280081d33102a2fc5107289200f86c0ec0b81cb1103ac1e085c2409c86622d0ac596119eddc21f02843de30863021138dc126fb4257260400ab095b9412b7243b2340499e4481bc4102f05206a08400ee0001980003aa000650000e98001920003a00006300028580684804040e009614013610001c10)
    (leaf 4 0 21 24 0x9e4284f1143084a78015142418190cc4985638423240c112450892184494821942119c604cc28266121ff68093f2243e8820b4210d6402181c01884001c10)
set_option maxHeartbeats 35000000 in
def ctie171_lrlrlrr : Checked btie171 ⟨0x3e100c0c3e3f,0x1c0000001c3e⟩ :=
  ⟨stie171_lrlrlrr btie171 ⟨0x3e100c0c3e3f,0x1c0000001c3e⟩,by decide +kernel⟩

def ctie171_lrlrlr : Checked btie171 ⟨0x3e10080c3e3f,0x1c0000001c3e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) ctie171_lrlrlrl ctie171_lrlrlrr

def ctie171_lrlrl : Checked btie171 ⟨0x3e1008043e3f,0x1c0000001c3e⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) ctie171_lrlrll ctie171_lrlrlr

def stie171_lrlrr : Scheme :=
  Relax.test 3 2
    (leaf 4 0 23 25 0x3ec4506f84a48005428e82051c4409184865e0503c4918788a30c6846424604848a09091219b7a0242430484850d2d4811db0c23b71045ae1087f4700fe0a03fa0c03fa10082c10)
    (leaf 4 0 24 27 0x6cc45075c252570150d45640d41240a9d0408bc440a9c2435081416b94218a0c2145c42227981227941227921a1cd012278c12278a1ac6c811de8611dec41199c2115ec7015e8502bd83015ec20163c10)
set_option maxHeartbeats 35000000 in
def ctie171_lrlrr : Checked btie171 ⟨0x3e3e08043e3f,0xc0c00000c3e⟩ :=
  ⟨stie171_lrlrr btie171 ⟨0x3e3e08043e3f,0xc0c00000c3e⟩,by decide +kernel⟩

def ctie171_lrlr : Checked btie171 ⟨0x3e1008043e3f,0xc0000000c3e⟩ :=
  Checked.join (l:=1) (u:=4) (by decide +kernel) ctie171_lrlrl ctie171_lrlrr

def ctie171_lrl : Checked btie171 ⟨0x2e1008042e2f,0xc0000000c2e⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) ctie171_lrll ctie171_lrlr

def stie171_lrr : Scheme :=
  Relax.test 4 1
    (leaf 3 0 23 27 0x12c1540061682fc2521602a18849031622059c240c48381d248c006858745030e91461cf0cc3a215800c230018360a704c7fc90801509916a021aa104060108011000030800070c012a10021410)
    (Relax.test 1 4
      (Relax.test 4 2
        (leaf 3 0 22 34 0x32344148510415400c2d0a5094e781515649000c2c1070906512300342c6550319228c46c830ff0cc1cc2310704cdd921005427f15013763049d0a10ff2249d4810fe1245e84101d0a4011001a030013c801ae1c054c401870c001420)
        (leaf 3 0 22 31 0xc8d08d2142c0550030b41f4252720544412300342c445030d720c18c3310d0ac1642305f04c6a8c20032286b48226460496121005426aa5010ca304954890041240b84100d0a41c42100440030c8000710016420))
      (leaf 3 0 20 25 0xd0550ac252901511504110540c4243c01414503140a3144831042313c132c12100d09b75012c0a100c89c84812b86105041014291cc21009000088000820))
set_option maxHeartbeats 35000000 in
def ctie171_lrr : Checked btie171 ⟨0x2e102e042e2f,0x4000400042e⟩ :=
  ⟨stie171_lrr btie171 ⟨0x2e102e042e2f,0x4000400042e⟩,by decide +kernel⟩

def ctie171_lr : Checked btie171 ⟨0x2e1008042e2f,0x4000000042e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) ctie171_lrl ctie171_lrr

def ctie171_l : Checked btie171 ⟨0x261008042627,0x40000000426⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) ctie171_ll ctie171_lr

def stie171_rl : Scheme :=
  Relax.test 4 1
    (Relax.test 4 3
      (leaf 11 0 25 43 0x61c2940c013a01d07502e436807c19403e0aa1b283540441285965103c60d802cc4c106222070b0903688381ce92b007a8189ac28c34c13618a43312021580b508c00883602d4133d0ee1008e52af45a042a809a158609034f7041b9b42009149039c9481cf424b8ca02489ce90a041488600841342004588d01060581e401c0372840144c10)
      (leaf 5 0 23 31 0x1f62940644a80c86511406a7820943ac0a810d0412b8481fb0700720a013d0b1d114604e24c6aa41874c3315d85609708c09e09818d0abbba044482680ea0902a929055a12d93404154508040290552009fe1c01e21002dc10))
    (leaf 3 0 20 17 0xbc850f8251a81511c830942308c1300d0a425021c4820e41200d0981d0126481010290090000c2001410)
set_option maxHeartbeats 35000000 in
def ctie171_rl : Checked btie171 ⟨0x26102e262627,0x26000026⟩ :=
  ⟨stie171_rl btie171 ⟨0x26102e262627,0x26000026⟩,by decide +kernel⟩

def stie171_rrl : Scheme :=
  Relax.test 4 1
    (leaf 4 0 22 31 0x3e0a5003134294450f80d49a82517a05401c54007130444441350905141c25c50801d0a839408958c21bb1487fc4a051048d3141009426145010082841446103510445029008400038a00e61402844009708054c10)
    (Relax.test 1 4
      (Relax.test 4 3
        (leaf 11 0 22 34 0x32341d485003134194450960d4ae82502f1301cc4416e50801d0a80f408228c207120814c5200712806c423170489298120250402509203404630c122e284024891fb20441c410da0a4a80210084002a0a000a200014401170802dc10)
        (leaf 3 0 21 32 0x64689b2140189a19c451341a8b4094c002a0248b1da4197850803a14cbd022864103f148988941d4421620920e50404a13c9d01174509ab2240490226441190148084004d140214801342805b1003284029c10))
      (leaf 3 0 20 36 0xc4d07c450b0352181500d0c0bd0400c4c09c440e834188241e8141b14200d0a1b5021b0c200c8a48c8213c4222c1225981259410150997501258c1014897548118061214411d02901100010801686016850018400ec2018c10))
set_option maxHeartbeats 35000000 in
def ctie171_rrl : Checked btie171 ⟨0x2e10082e2e2f,0x8000008082e⟩ :=
  ⟨stie171_rrl btie171 ⟨0x2e10082e2e2f,0x8000008082e⟩,by decide +kernel⟩

def stie171_rrr : Scheme :=
  Relax.test 4 1
    (leaf 3 0 20 19 0x1785517835488250f015164441f42400d0b24d0300c3324c230a41300d0ae9d02728c20150983d011b0410482101100)
    (leaf 3 0 20 27 0xc8d13c851385513835210252001500d0b1ed0300c8b1ec830b42b134230c41300d0a7fd0200c8a2c4820fc1201509b0501198a119c8919c8105041011000748003c20)
set_option maxHeartbeats 35000000 in
def ctie171_rrr : Checked btie171 ⟨0x2e102e2e2e2f,0x2e⟩ :=
  ⟨stie171_rrr btie171 ⟨0x2e102e2e2e2f,0x2e⟩,by decide +kernel⟩

def ctie171_rr : Checked btie171 ⟨0x2e10082e2e2f,0x2e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) ctie171_rrl ctie171_rrr

def ctie171_r : Checked btie171 ⟨0x261008262627,0x26⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) ctie171_rl ctie171_rr

def certifiedtie171 : Checked btie171 ⟨0x261008042627,0x26⟩ :=
  Checked.join (l:=1) (u:=2) (by decide +kernel) ctie171_l ctie171_r

def btie172 : Board := ⟨⟨[3, 5, 7, 11, 13, 17],6⟩,2,2,2,true⟩

def stie172_l : Scheme :=
  Relax.test 4 2
    (leaf 9 0 23 19 0x9760942420a8844640588a82110b02f60e09c42b0188461bf06c022099ea912d68a047aa268f542d1094128f01a01240c053a10046410)
    (Relax.test 2 4
      (Relax.test 4 1
        (leaf 10 0 20 23 0xc8d0c4854882500c1d0c4150441c044140248b10c8304c2b0e4230241b04c1300d0acd50216c8209c1201900008a000c800a03009c2004410)
        (leaf 10 0 20 18 0xc485478250c4150248b10c830142b0ac230241b08413cbd02164820f41226481018a000c800a8300942002c10))
      (leaf 10 0 19 20 0x4104a03074320a80d0c0fa08a80903e0a0248b0e9062508c4a0980d0abba0571208860901900019002c0c04e1002410))
set_option maxHeartbeats 35000000 in
def ctie172_l : Checked btie172 ⟨0x26102e260227,0x20026020026⟩ :=
  ⟨stie172_l btie172 ⟨0x26102e260227,0x20026020026⟩,by decide +kernel⟩

def stie172_rll : Scheme :=
  Relax.test 3 1
    (leaf 10 0 21 30 0x2114a00c4d086229ca0940183a0ec150188a00b1302788814c240ae0e00d0503b226048930e61980306c088262e1421708900342a88a04230c209e250290480320022c60032200a40c03384017410)
    (leaf 10 0 21 31 0x31342088a910250060e851054152280344c0a22207d0900f83814c141d4a10ea44801a159ad021a4610b0248378a40744a03a091485047018229c6106620806400091400f050012200c40c03d84015410)
set_option maxHeartbeats 35000000 in
def ctie172_rll : Checked btie172 ⟨0x2e3e082e022f,0xa2e000a002e⟩ :=
  ⟨stie172_rll btie172 ⟨0x2e3e082e022f,0xa2e000a002e⟩,by decide +kernel⟩

def stie172_rlrll : Scheme :=
  Relax.test 4 1
    (Relax.test 4 3
      (leaf 10 0 20 34 0xc8d0ec8500c4d0cc455702500c1d0a415131140344c0ec441041c03414169130109311c3300c1b04413231422311200d0af6d021a0c2018921cc821844a01c420dc12019000c0a00188007c402403016c2013410)
      (leaf 10 0 21 29 0xc8d0ee428031343b88ab10250060e8650543c838094140244981d22c4e9061e43302e0d82d04c8e22401d0afa6810cf2085e894074420fa0900c4002114001080066200ec0c04f8401fc10))
    (leaf 10 0 20 26 0xc8d0e48500c4d0e4455502500c1d0c4150348b12c830743302c1b094132211200d0af0d021448209c4213c121f0a1014892fc8101900080a01c830134200ac10)
set_option maxHeartbeats 35000000 in
def ctie172_rlrll : Checked btie172 ⟨0x3e100a3e023f,0x1a00021a003e⟩ :=
  ⟨stie172_rlrll btie172 ⟨0x3e100a3e023f,0x1a00021a003e⟩,by decide +kernel⟩

def stie172_rlrlrl : Scheme :=
  Relax.test 4 1
    (leaf 10 0 22 33 0xc8d08d21400c4d05d114d40250030741bc150b845006c4c0831101341c01f0505514215444801d0a95f408620c210720809c5204112828c42071048779410143041b44100c4002a8a000c200220500131007083010b08034c10)
    (Relax.test 1 4
      (Relax.test 4 3
        (leaf 9 0 20 33 0xc8d0f48500c4d0a4455a02500c1d0d4150344c0d444241422411200d0aff502178c2144820bc520844a0644210412329411c8c1278a10b48922c811444101900110a00248008050024402e0301bc2012c10)
        (leaf 11 0 20 25 0x8c85074453302507c150248b0a48314912915020a48204c5204c4a04c420ac121d141110c1198a10648914c810e441050a001c8000c40188300f42009c10))
      (leaf 4 0 20 30 0xc8d0a48500c4d084453b02500c1d08c1501c4c0944404834260141791200d0aa7d02088c20b4820d44219c12211411a8c104c89814812006102c4920441019000b060300301a42016410))
set_option maxHeartbeats 35000000 in
def ctie172_rlrlrl : Checked btie172 ⟨0x3e10083e0a3f,0x1a00001a083e⟩ :=
  ⟨stie172_rlrlrl btie172 ⟨0x3e10083e0a3f,0x1a00001a083e⟩,by decide +kernel⟩

def stie172_rlrlrr : Scheme :=
  Relax.test 4 1
    (leaf 10 0 20 25 0xe48500c4d0e4455302500c1d0c41511c4400c3401c1c0341404433334132191200d0aebd021b4821b44200c1a03412080c15f84101900074400742007810)
    (leaf 10 0 21 22 0x3490a1a4454e41285b0540291628c8321a098fe44b78a0401c8a16a410091286788411c120185083b224399026c041016400511002706013c20)
set_option maxHeartbeats 35000000 in
def ctie172_rlrlrr : Checked btie172 ⟨0x3e100a3e0a3f,0x1a00001a003e⟩ :=
  ⟨stie172_rlrlrr btie172 ⟨0x3e100a3e0a3f,0x1a00001a003e⟩,by decide +kernel⟩

def ctie172_rlrlr : Checked btie172 ⟨0x3e10083e0a3f,0x1a00001a003e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) ctie172_rlrlrl ctie172_rlrlrr

def ctie172_rlrl : Checked btie172 ⟨0x3e10083e023f,0x1a00001a003e⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) ctie172_rlrll ctie172_rlrlr

def stie172_rlrr : Scheme :=
  Relax.test 3 1
    (leaf 9 0 19 29 0xc4d0d88a90094060e86c1501a1823410062608c4468048030703e0a00c1b138260342b3e811009201915c12083c290a44229824064000c400806003080720c09a100a410)
    (leaf 9 0 20 33 0xc4d06c452c02500c1d0741500d0c0ad0400c4c074443f02400c1c094141391200d0a7e502138c21389200c8a88c820a4421a4121b1411b0c1088611fc410190001880120600985001840320301ec2013c10)
set_option maxHeartbeats 35000000 in
def ctie172_rlrr : Checked btie172 ⟨0x3e3e083e023f,0xa0a000a003e⟩ :=
  ⟨stie172_rlrr btie172 ⟨0x3e3e083e023f,0xa0a000a003e⟩,by decide +kernel⟩

def ctie172_rlr : Checked btie172 ⟨0x3e10083e023f,0xa00000a003e⟩ :=
  Checked.join (l:=2) (u:=4) (by decide +kernel) ctie172_rlrl ctie172_rlrr

def ctie172_rl : Checked btie172 ⟨0x2e10082e022f,0xa00000a002e⟩ :=
  Checked.join (l:=4) (u:=2) (by decide +kernel) ctie172_rll ctie172_rlr

def stie172_rr : Scheme :=
  Relax.test 4 2
    (leaf 4 0 21 23 0xe81154104a00c1d0e20a8071500389821444182120e244c02a169250300a158e308c028365911200e8577d4095f18401c1a0148000c1000684005010)
    (Relax.test 2 4
      (Relax.test 4 1
        (leaf 7 0 20 24 0xf485148454502500c1d0d41504c1c0541400d0b37d03164830442b12c230141b064132511200d0acc502040921f48208412019000444005c2002010)
        (leaf 7 0 20 22 0xe485140453e8250c4153550300c8b14c830ec230141b08c1322112bad0200c8a18c820c4121d8a102c892548100880044400442003810))
      (leaf 7 0 19 21 0x1d0250c82a21410a4221d82401838210504a8180c8b429062508c4209d4d020191517208702900c1a1c824062001e1004810))
set_option maxHeartbeats 35000000 in
def ctie172_rr : Checked btie172 ⟨0x2e102e2e022f,0x2000202002e⟩ :=
  ⟨stie172_rr btie172 ⟨0x2e102e2e022f,0x2000202002e⟩,by decide +kernel⟩

def ctie172_r : Checked btie172 ⟨0x2e10082e022f,0x2000002002e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) ctie172_rl ctie172_rr

def certifiedtie172 : Checked btie172 ⟨0x261008260227,0x20000020026⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) ctie172_l ctie172_r

def bboth1 : Board := ⟨⟨[3, 5, 7, 11, 13, 17, 19],5⟩,1,1,5,false⟩

def sboth1_ll : Scheme :=
  leaf 4 0 22 25 0x36056095098b30160c289430e050f21542c42535a0544b22317780c4b12317740c4b42314d04ccdf21336c04cde6133688776601337584cd921e9b404cd86124508401410
set_option maxHeartbeats 35000000 in
def cboth1_ll : Checked bboth1 ⟨0x6666106e046667,0x4040066000466⟩ :=
  ⟨sboth1_ll bboth1 ⟨0x6666106e046667,0x4040066000466⟩,by decide +kernel⟩

def sboth1_lrll : Scheme :=
  leaf 4 0 23 41 0x4e89609d0cc13b1181b61310a01608d44a11b8142c04a8580650b088a1050949f00a85c2240e6c0817049039a8204a86c01189815511025616063c14256e424acc0495b5092b221a3bc024ad68495890d63d012291821d51845522486744102d0520fa0841284811b07007c0c00ef1001b610028c10
set_option maxHeartbeats 35000000 in
def cboth1_lrll : Checked bboth1 ⟨0x6e6e7e08046e6f,0xc0c6e00000c6e⟩ :=
  ⟨sboth1_lrll bboth1 ⟨0x6e6e7e08046e6f,0xc0c6e00000c6e⟩,by decide +kernel⟩

def sboth1_lrlrll : Scheme :=
  Relax.test 4 2
    (leaf 4 0 24 54 0xad8c60adc86082c4606b42628d81609b245089a2509b6050c20c50c248509b44507fc253080150e6a240e6924069c6400142c020c2412c72312c6a30f022312c5a30f01231294b300142b02ac23293f41293f21293b01293e61293a41293a21c47e01293d61293941293921ce2d012558c121a0a1255c812560612574411f0c210068e0123cd0003cc0123cb012389000388012047012705024e030127c2012a410)
    (leaf 4 0 19 26 0x264304c460784c420582b02854850a88a11094a00a87c83098561708c6241112219fc0244486a68087489098820908416400605002880240c0361006410)
set_option maxHeartbeats 35000000 in
def cboth1_lrlrll : Checked bboth1 ⟨0x7e7e100c047e7f,0x1c1c0004001c7e⟩ :=
  ⟨sboth1_lrlrll bboth1 ⟨0x7e7e100c047e7f,0x1c1c0004001c7e⟩,by decide +kernel⟩

def sboth1_lrlrlrl : Scheme :=
  Relax.test 4 2
    (leaf 4 0 19 32 0xa90c111182213120160bc0a17214262284c252c02a191103612078c20d8a40f128222112a41254435f80494a092921baa02123043c5088c81038820708430600748002880380c03a1008410)
    (Relax.test 2 4
      (Relax.test 4 3
        (leaf 5 0 21 28 0x8a430451181b84c3e81609b0284d2142688a0f4252580a85f110459040644a0f2211008865ac02401219fe8080c3041390209c410461082c300161400b4800122010c0c04384025410)
        (leaf 4 0 21 26 0x1d90c0ec46062130da05821c0a10c85086228350948402a19c830ea4102b128328843822183b008e04862fa020d489042408471041584204c8001e200ce0c0348401d410))
      (leaf 4 0 20 27 0x94860944609426210160a6050a4850a44508425278150d44441024914820bc4a11c429ee0121921a85010e4892d0611ac4122c2104c801a85004440350301ac201e410))
set_option maxHeartbeats 35000000 in
def cboth1_lrlrlrl : Checked bboth1 ⟨0x7e7e10080c7e7f,0x1c1c0000081c7e⟩ :=
  ⟨sboth1_lrlrlrl bboth1 ⟨0x7e7e10080c7e7f,0x1c1c0000081c7e⟩,by decide +kernel⟩

def sboth1_lrlrlrr : Scheme :=
  Relax.test 4 2
    (leaf 4 0 21 33 0x1048606a230350987702c126050924283b1141d84a4781509a220050b0288480ec33016158a308c23184298421e9208f48863ec023d1411e890cc540447182228a11364082b10407052020c002a400120c00a84008c10)
    (leaf 4 0 20 24 0x74860744605c261a01608605084850844506c251f8150c48304c2b1b42313482180421b2217e6011b1218650108c890944100c210348001c2001c10)
set_option maxHeartbeats 35000000 in
def cboth1_lrlrlrr : Checked bboth1 ⟨0x7e7e100c0c7e7f,0x1c1c0000001c7e⟩ :=
  ⟨sboth1_lrlrlrr bboth1 ⟨0x7e7e100c0c7e7f,0x1c1c0000001c7e⟩,by decide +kernel⟩

def cboth1_lrlrlr : Checked bboth1 ⟨0x7e7e10080c7e7f,0x1c1c0000001c7e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) cboth1_lrlrlrl cboth1_lrlrlrr

def cboth1_lrlrl : Checked bboth1 ⟨0x7e7e1008047e7f,0x1c1c0000001c7e⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) cboth1_lrlrll cboth1_lrlrlr

def sboth1_lrlrr : Scheme :=
  leaf 4 0 22 44 0x902582406609111818c261dc058282250a1814280950a019428445077094910150a889034e040a849034d040181b0028640711100642c0270905b414221a8488221933804885a1220486755011e53847a0c107c284680891cc2042146115d1240e0290360847e0c01cd200198600151401d44005508019c10
set_option maxHeartbeats 35000000 in
def cboth1_lrlrr : Checked bboth1 ⟨0x7e7e7e08047e7f,0xc0c0c00000c7e⟩ :=
  ⟨sboth1_lrlrr bboth1 ⟨0x7e7e7e08047e7f,0xc0c0c00000c7e⟩,by decide +kernel⟩

def cboth1_lrlr : Checked bboth1 ⟨0x7e7e1008047e7f,0xc0c0000000c7e⟩ :=
  Checked.join (l:=1) (u:=4) (by decide +kernel) cboth1_lrlrl cboth1_lrlrr

def cboth1_lrl : Checked bboth1 ⟨0x6e6e1008046e6f,0xc0c0000000c6e⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) cboth1_lrll cboth1_lrlr

def sboth1_lrr : Scheme :=
  leaf 3 0 24 39 0xaa856074426234016098a25000e0d098e050be85508ac252a30150eba23000e0b1266030eb923000d0b12650300083b0ebc2310a413287721287301287661001249001229287221001609ae6e01287561001149001129287121001509b7f50128606100a0410024291c6c21001200001100001020
set_option maxHeartbeats 35000000 in
def cboth1_lrr : Checked bboth1 ⟨0x6e6e106e046e6f,0x404000400046e⟩ :=
  ⟨sboth1_lrr bboth1 ⟨0x6e6e106e046e6f,0x404000400046e⟩,by decide +kernel⟩

def cboth1_lr : Checked bboth1 ⟨0x6e6e1008046e6f,0x404000000046e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) cboth1_lrl cboth1_lrr

def cboth1_l : Checked bboth1 ⟨0x66661008046667,0x4040000000466⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) cboth1_ll cboth1_lr

def sboth1_r : Scheme :=
  Relax.test 3 1
    (leaf 4 0 21 31 0x4a1582606c31016007068578142a0aa158351881286a05402c1620e0300a8588340c018561ac230ee0980382868c0400d0a55e810c504802c130460100a84a8b404920c203029005000044000584001c10)
    (Relax.test 1 3
      (leaf 2 0 23 43 0x31382ba2307f03630702c00383438f02800c4d0c288a2380d45e41294b815227484005828ac701113942002a14c8b408712211ac4123c4602789984011249e2241004452009827d17009e256100429278850401094802509c93a0286c184d562095182900440000a40117a3811606022c0a000c10054610119410)
      (leaf 2 0 21 28 0x1242b0920d8ba02c00e0d147028a21545106a4682520c0a80582c7ec060150b1fa818cb08c7982601e0a31b0100742a1ca045841201304fad80404a1369501444308281040340002100))
set_option maxHeartbeats 35000000 in
def cboth1_r : Checked bboth1 ⟨0x66661008666667,0x66⟩ :=
  ⟨sboth1_r bboth1 ⟨0x66661008666667,0x66⟩,by decide +kernel⟩

def certifiedboth1 : Checked bboth1 ⟨0x66661008046667,0x66⟩ :=
  Checked.join (l:=1) (u:=2) (by decide +kernel) cboth1_l cboth1_r

def bboth2 : Board := ⟨⟨[3, 5, 7, 11, 13, 17, 19],5⟩,2,2,5,false⟩

def sboth2_l : Scheme :=
  leaf 9 0 21 24 0x350130490582fc0a808250960a81b82c3cc061e1130368587940c0485629c230f6098e684ab3c0439912b8a8110414881824026000128007c0c03884003c10
set_option maxHeartbeats 35000000 in
def cboth2_l : Checked bboth2 ⟨0x6666106e660267,0x2020066020066⟩ :=
  ⟨sboth2_l bboth2 ⟨0x6666106e660267,0x2020066020066⟩,by decide +kernel⟩

def sboth2_r : Scheme :=
  Relax.test 2 3
    (Relax.test 4 2
      (leaf 10 0 21 35 0x421582188c538260720b04b814250aa12c453281283f05409c1813e040268604f410070a805c4c0862206109009838084141650943d8085922521d020dc61044248438a40944203e0900780003a0002c5000c2006c0c02f84005c10)
      (Relax.test 2 4
        (Relax.test 3 4
          (leaf 8 0 21 51 0x322580191c0dc860642b0031381b88c4d8260520b006a141c42a00e0d07f028382540191a0f4850702a8031341e88a5d0250620a804a0c023060d49301a4581520c065040324211109003829f0c0403182018a108844801a1507d020a849067208340a41cc421360900680003200054e00525807a280041000c860058280c40c06184018410)
          (leaf 7 0 22 51 0x2489600523824c860921580144e093118ce02607705829215005834296050a42540148d0a32142905500513428c453dc09423c1501f1b01fc5400f1300c444012a0804a4217c8480260aa49808049820125085f11200942abb5021102484448211e148494421b304804200012400130d00f52c0650a002824001c800be18008c5001a1008a03021b08035c10))
        (leaf 8 0 21 43 0x421580189c10c4629c130030781c82c00e0d0970284a1540189a12c45328128030741f82a0160c0c30200543030a080985400e260491104084800c1c06a0a0b284803c150fe021648900742a44a04080c20dc4901c2281d10422c5203e0900a800052000ec80014200740c03384007410)))
    (leaf 7 0 21 29 0x600260060f04305801c1a15e051a42294c0940183a10c1500b0588580c422260150b396818a108c378263421200f054e58086822401d0a7ee810f614803834334120150000a400168400d810)
set_option maxHeartbeats 35000000 in
def cboth2_r : Checked bboth2 ⟨0x6e6e10086e026f,0x202000002006e⟩ :=
  ⟨sboth2_r bboth2 ⟨0x6e6e10086e026f,0x202000002006e⟩,by decide +kernel⟩

def certifiedboth2 : Checked bboth2 ⟨0x66661008660267,0x2020000020066⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) cboth2_l cboth2_r

def btie191 : Board := ⟨⟨[3, 5, 7, 11, 13, 17, 19],6⟩,1,1,6,false⟩

def stie191_ll : Scheme :=
  Relax.test 4 1
    (Relax.test 4 3
      (leaf 6 0 23 28 0xf0ac15d098d5c0b070e850e2c8a1c52943ce4a8714650f38aa0230b40470200145401889824d1104fe1a009c2401382805f80c50e1980142b02f84606104ccf510ff760103a84201028001a10034c10)
      (leaf 4 0 23 32 0xd12c00e15801e1703a42623e02c129a142532284a4a509492a1291942522a80fe040ae86803b0900720a005e0b019c0602e28c05c4987dc830d586604908c09209914221019c1355b8040ca14811c2101e4000541c005c10003c10))
    (Relax.test 1 4
      (Relax.test 4 2
        (leaf 4 0 21 21 0x13c8607e131320582bc8a03c9509242857194248aa03c350c21a01509004c061bc830361181f04c934436ce0100c408321841284203c10)
        (leaf 4 0 20 20 0xa4860a426278160b64502c9508c850b46508c5502c35016030dc830442304c1315c9206482bb60104481088610442101c10))
      (leaf 4 0 20 20 0x9426280160ce450ac850ac650ac550243510e040b43402c24016031048303c23044132aa21c260106c810686104c2101c10))
set_option maxHeartbeats 35000000 in
def ctie191_ll : Checked btie191 ⟨0x4666104e044647,0x4460046000446⟩ :=
  ⟨stie191_ll btie191 ⟨0x4666104e044647,0x4460046000446⟩,by decide +kernel⟩

def stie191_lrll : Scheme :=
  Relax.test 3 2
    (leaf 4 0 22 29 0x21446085098a50160bba1404cc50bb29429c9501315429c450bb0d403e040db1903cc540031100643400f0900341401f0ec41c3303108c9da412768870fe0101310409c2106a1403303006b0801fc10)
    (leaf 4 0 22 29 0x19c460670987e81608fa1405cc508f2941e4950171541e44508f0d402e0409f1902ec540031100743400b09002c140351684ac5204d10878a411e288658e0104910400c2106a1403e03007d08022410)
set_option maxHeartbeats 35000000 in
def ctie191_lrll : Checked btie191 ⟨0x4e6e5e08044e4f,0xc4e4e00000c4e⟩ :=
  ⟨stie191_lrll btie191 ⟨0x4e6e5e08044e4f,0xc4e4e00000c4e⟩,by decide +kernel⟩

def stie191_lrlr : Scheme :=
  Relax.test 1 4
    (Relax.test 3 2
      (leaf 5 0 25 57 0x1428c6092853050b21820488c0eac2627880b04838340271aa03a0cd09746280ac2b424f14a018c9501d24684bb2142b30ba165c4504c81e84b509428583a22d6a30ded1180db68c0c924626d4b3077a5580f508c9936124c9e61264d209326886f20c0203fda1069eb080d050451c2520188c903ac6081dc284066912042c8104d830806f10401b8420606000570c802163c08989c005b0c003ec5002392003058e005506003882808d40c0257840145410)
      (Relax.test 2 3
        (leaf 4 0 30 67 0x16ca94e06efc4b81dba8c608abc29822af48605f231181bbf4262200e0581f0360d08540334207f0c5086e02b426670a5086e12342667485041c81741c31c4509c7e0f42638c25085890745e2474a17891b084b5024213f877081ba0d5a13f8c5084e4b4d20fd4f32807d544220f31d2483cc72920f30c2483cc66120f3090483cc221a2297804013b5c904929704006dda9001b66245b725690000958444b194904c9138407f00a901fc122407760610150510417420290295b80006265b001898640093f920008263c04384ce00406c300134d0b001ddc280134d49001ddd200449447008d3a180474885008221100084a030066130802c69c10)
        (leaf 4 0 25 61 0x10798e071063041e29820f90c0b5446069a13101405824dc1a00e8cd077862803a2b41f914a06589d080a4281fc17421d88a04683d084a1284410741e12561e1cb3063a55825d08c598d8423ca4209aae105485080339a404ccca035429006a1280c90843ea6611f51208fa8886661c0204dda1026ca083044a40892420420c101bc50807a22405c882013421031300061064000a30011a8f017a27003393400511800becb005704800cf20019c8e002a85000482004680c01038400dfc10)))
    (leaf 4 0 22 38 0xb42582d0660b5118244262800581ae0d0c921404c650911140ec350090b421c1d10781033144002490134640ed1502ec4c03b0d0104142aa8870ae011425843208100618408c410360a409821025800be950003480340d005b1c00b86002e1400fc4001f08018410)
set_option maxHeartbeats 35000000 in
def ctie191_lrlr : Checked btie191 ⟨0x5e7e1008045e5f,0xc5e0000000c5e⟩ :=
  ⟨stie191_lrlr btie191 ⟨0x5e7e1008045e5f,0xc5e0000000c5e⟩,by decide +kernel⟩

def ctie191_lrl : Checked btie191 ⟨0x4e6e1008044e4f,0xc4e0000000c4e⟩ :=
  Checked.join (l:=4) (u:=1) (by decide +kernel) ctie191_lrll ctie191_lrlr

def stie191_lrr : Scheme :=
  Relax.test 4 1
    (leaf 3 0 21 22 0x2784c568160df4286f2943792a1bc45013020911100484802414157018a90cc0185600c1b106099748874bc024784100a148050840308001020)
    (leaf 3 0 23 46 0x2e053000c8e09390c16e1582e21313c0160cdc1a05f29401a46819c850c888a08909431a0e803c15001c1627980c134d182b18307424608e28c20e4984e48b02390613f0cc25e15811c2300a8360d904cae140801609c1ac020a0504254508014890689021b2104052108216001113200412c00805001a4800030800400c014a10022c10)
set_option maxHeartbeats 35000000 in
def ctie191_lrr : Checked btie191 ⟨0x4e6e104e044e4f,0x44e000400044e⟩ :=
  ⟨stie191_lrr btie191 ⟨0x4e6e104e044e4f,0x44e000400044e⟩,by decide +kernel⟩

def ctie191_lr : Checked btie191 ⟨0x4e6e1008044e4f,0x44e000000044e⟩ :=
  Checked.join (l:=1) (u:=3) (by decide +kernel) ctie191_lrl ctie191_lrr

def ctie191_l : Checked btie191 ⟨0x46661008044647,0x4460000000446⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) ctie191_ll ctie191_lr

def stie191_rl : Scheme :=
  Relax.test 4 1
    (leaf 4 0 25 35 0x4c20d879f02c00168d0a9b4280059342a6c8a000cad0aa65285532540018da154c650aa62a8007930377c8801a604000a36059119037a8a801a42400d20a011d80c07f846047c13000b050ceb8086e9824002229001304cc0180490a1c20060290430108008800009840003c10)
    (leaf 4 0 20 22 0x9c861e8160ae4507c8507c6507c5503435016030c483044230541319e020c4920748212c1296e010c48109861020290f0210142001c10)
set_option maxHeartbeats 35000000 in
def ctie191_rl : Checked btie191 ⟨0x4666104e464647,0x460046000046⟩ :=
  ⟨stie191_rl btie191 ⟨0x4666104e464647,0x460046000046⟩,by decide +kernel⟩

def stie191_rr : Scheme :=
  Relax.test 1 3
    (Relax.test 4 1
      (leaf 3 0 20 35 0xc4e0844609836200160b6850aca50b49500c5500c4d0ac450ac3500c25016040e4640e454014240141400e0a1ae0215c5200c421141225241016099f6010ac6905c410b829110210120004860078500184005c2009c10)
      (leaf 10 0 23 51 0x23382b063000c8e0ac90c00313822a2305603622702c13583402702801cc500f92a021234116428224450bd84a16507403e0a801e0a1d3c04188608320a101f8c208392415522811e4101ec5203d894043108c7609012b0128e482009826af70081b1210f19c216e30401244840c8107188217c0a4e2810817e0013e9c00a734014c6001cc800f20a00d11002ca1006d410))
    (Relax.test 4 1
      (leaf 3 0 20 17 0x208160d6850d4a50d4950d445016041144401424014141460314433104131fe020ac12a8601230410b021)
      (leaf 3 0 21 21 0x1cc862840b05f214118ca08c5507a2280d0d462c062dc830721186504c9ac0401c8a0a6410b704b3cc02024890ea408641044404202080))
set_option maxHeartbeats 35000000 in
def ctie191_rr : Checked btie191 ⟨0x4e6e10084e4e4f,0x4e000000004e⟩ :=
  ⟨stie191_rr btie191 ⟨0x4e6e10084e4e4f,0x4e000000004e⟩,by decide +kernel⟩

def ctie191_r : Checked btie191 ⟨0x46661008464647,0x460000000046⟩ :=
  Checked.join (l:=3) (u:=1) (by decide +kernel) ctie191_rl ctie191_rr

def certifiedtie191 : Checked btie191 ⟨0x46661008044647,0x460000000046⟩ :=
  Checked.join (l:=1) (u:=2) (by decide +kernel) ctie191_l ctie191_r

def btie192 : Board := ⟨⟨[3, 5, 7, 11, 13, 17, 19],6⟩,2,2,6,false⟩

def stie192_l : Scheme :=
  Relax.test 4 2
    (leaf 9 0 22 23 0x12a0260af05838e850e391438ca50e325438c650e31544a6440138104a46412915004c240130500c60303108c0c41322684bb36022530482b8300a308003c10)
    (Relax.test 2 4
      (Relax.test 4 1
        (leaf 5 0 21 22 0x1e90c5802607a0b0439140392a0cc850623283b1540586a024250921a00f05003c061248302a1181704e2ec04018520660903c0c01784003c10)
        (leaf 5 0 21 22 0x1d90c560260760b0419140392a0c485062328391540786a0242500f0184320c0d84606c138870107b248080a40c4120964083a0c01684003c10))
      (leaf 5 0 19 23 0x80098320b05e450690a0d1941a2a8343511c08680902a0a00e03039161320c321185c13cfc04e72084c290bc1201900240c03e1001c10))
set_option maxHeartbeats 35000000 in
def ctie192_l : Checked btie192 ⟨0x4666104e460247,0x2460046020046⟩ :=
  ⟨stie192_l btie192 ⟨0x4666104e460247,0x2460046020046⟩,by decide +kernel⟩

def stie192_rl : Scheme :=
  Relax.test 4 2
    (Relax.test 3 1
      (leaf 4 0 21 31 0x31382288c658260060f03b05826d0a0fca509a4a8071342288a1143500e12807810318c81445400a12007050418660141b026098b684803c1540e02020250081081a824032000202008c0c02c8400d410)
      (leaf 4 0 21 36 0x62703b118d804c00c1e07e0b051a142394a1449500a2a8051342488a10c3501212807810348c815c5400e260070d00384801c141850900782aacc042045204e09110904268d215c610922080c800130c00c850014200c00c03984013c10))
    (Relax.test 2 4
      (Relax.test 3 1
        (leaf 10 0 22 42 0xca318328960cb21800c4e0d51193f8260030782dc1601d834058c50032940589d0172140644d0bb1140142d0bf09405c1d095054521130c92cc09c9b1190cc0f41301c90890a1200782bf3e021cc508661120cf348074c201c2080084209f04800a000072401b8500041006683010d08026410)
        (leaf 10 0 23 57 0x2f0c607512c0eb2180062702a4462da04c0030781a60b013e0d06c18a0302741784a80348d07090a01913417e22843c2501583a0c1054425210a6212003c15215808450a101611a1272244413480ce65001cc20179240462080742501cc121bed823a1984011248e8241014b820395840d0a481014100999203f30413220803e000202400363000fe500040900029001a31c01303003485002388021e0c02a210037c10))
      (leaf 6 0 22 41 0x22056003138224462e209800c1e06b0580a60d00d2341e48507115408c4d00311400c2d09709400c150c68500160c0c7810009440c5190254340310b01442400307000c1417084801e0a947808531820962080a45200610809c12003800044c000a20001c600091401183005308001c10))
set_option maxHeartbeats 35000000 in
def ctie192_rl : Checked btie192 ⟨0x4e6e10084e024f,0xa4e00000a004e⟩ :=
  ⟨stie192_rl btie192 ⟨0x4e6e10084e024f,0xa4e00000a004e⟩,by decide +kernel⟩

def stie192_rr : Scheme :=
  Relax.test 4 2
    (leaf 5 0 19 18 0x128231a0261382c2ba1456528ac951588a058106e2201424028294180c8219e060201834070480a1002810)
    (leaf 4 0 21 37 0x1f0960fa430e4118f804c00c1e0be0b0858340392a1f48d00e268711140306a224251a50980582d2ec06324a30584980522c0b9063142b0221181704ca542401e0ad1b011485082212401c8a07e4102304811c00028900424000c1002984001810)
set_option maxHeartbeats 35000000 in
def ctie192_rr : Checked btie192 ⟨0x4e6e104e4e024f,0x24e000202004e⟩ :=
  ⟨stie192_rr btie192 ⟨0x4e6e104e4e024f,0x24e000202004e⟩,by decide +kernel⟩

def ctie192_r : Checked btie192 ⟨0x4e6e10084e024f,0x24e000002004e⟩ :=
  Checked.join (l:=2) (u:=3) (by decide +kernel) ctie192_rl ctie192_rr

def certifiedtie192 : Checked btie192 ⟨0x46661008460247,0x2460000020046⟩ :=
  Checked.join (l:=3) (u:=2) (by decide +kernel) ctie192_l ctie192_r

end PrimeTrack

/- Root comparisons -/

namespace PrimeTrack
namespace Phase

set_option maxHeartbeats 1700000 in
theorem flowsml1_a {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 < w.level 5) (h₂ : w.level 19 < w.level 5)
    (h₃ : w.level 11 < w.level 5) (h₄ : w.level 5 < w.level 13)
    (h₅ : w.Pace 5 13) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedsml1_a.sound w
  · exact Board.holds (by decide +kernel) hw h₅ hf.le (Or.inr h₁) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨11,5,false⟩,⟨11,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨11,7,false⟩,⟨11,7,true⟩,⟨3,13,false⟩,⟨3,13,true⟩,⟨5,13,false⟩,⟨5,13,true⟩,⟨11,13,false⟩,⟨11,13,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowsml1_b {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 < w.level 5) (h₂ : w.level 19 < w.level 5)
    (h₃ : w.level 11 < w.level 5) (h₄ : w.level 5 ≤ w.level 13)
    (h₅ : w.Pace 5 13)
    (h₆ : w.level 13 ≤ w.level 5) (h₇ : w.level 7 ≤ w.level 5) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedsml1_b.sound w
  · exact Board.holds (by decide +kernel) hw h₅ hf.le (Or.inr h₁) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨11,5,false⟩,⟨11,5,true⟩,⟨13,5,false⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨11,7,false⟩,⟨11,7,true⟩,⟨13,7,false⟩,⟨3,13,false⟩,⟨3,13,true⟩,⟨5,13,false⟩,⟨7,13,false⟩,⟨11,13,false⟩,⟨11,13,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowsml2 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 17 < w.level 7) (h₂ : w.level 19 < w.level 7)
    (h₃ : w.level 11 < w.level 7) (h₄ : w.level 7 ≤ w.level 13)
    (h₅ : w.Pace 7 13) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedsml2.sound w
  · exact Board.holds (by decide +kernel) hw h₅ hf.le (Or.inr h₁) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨11,5,false⟩,⟨11,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨11,7,false⟩,⟨11,7,true⟩,⟨3,13,false⟩,⟨3,13,true⟩,⟨7,13,false⟩,⟨11,13,false⟩,⟨11,13,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowhi171 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 5 < w.level 17) (h₂ : w.level 19 ≤ w.level 17)
    (h₃ : w.Pace 5 17) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedhi171.sound w
  · exact Board.holds (by decide +kernel) hw h₃ (hf.le.trans h₁.le) (Or.inr le_rfl) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨5,17,false⟩,⟨5,17,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowhi172 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 7 < w.level 17) (h₂ : w.level 19 ≤ w.level 17)
    (h₃ : w.Pace 7 17) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedhi172.sound w
  · exact Board.holds (by decide +kernel) hw h₃ (hf.le.trans h₁.le) (Or.inr le_rfl) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨7,17,false⟩,⟨7,17,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowhi191 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 5 < w.level 19) (h₂ : w.level 17 ≤ w.level 19)
    (h₃ : w.Pace 5 19) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedhi191.sound w
  · exact Board.holds (by decide +kernel) hw h₃ (hf.le.trans h₁.le) (Or.inr h₂) (Or.inr le_rfl)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨5,19,false⟩,⟨5,19,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowhi192 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 7 < w.level 19) (h₂ : w.level 17 ≤ w.level 19)
    (h₃ : w.Pace 7 19) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedhi192.sound w
  · exact Board.holds (by decide +kernel) hw h₃ (hf.le.trans h₁.le) (Or.inr h₂) (Or.inr le_rfl)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨7,19,false⟩,⟨7,19,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowtie171 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 = w.level 5) (h₂ : w.level 19 < w.level 5) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedtie171.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) hf.le (Or.inl (by decide)) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨17,5,false⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨17,7,false⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨5,17,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowtie172 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 17 = w.level 7) (h₂ : w.level 19 < w.level 7) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedtie172.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) hf.le (Or.inl (by decide)) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨17,5,false⟩,⟨17,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨17,7,false⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨7,17,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowboth1 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 = w.level 5) (h₂ : w.level 19 = w.level 5) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedboth1.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) (hf.trans h₁.symm).le (Or.inr le_rfl) (Or.inr (h₂.trans h₁.symm).le)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨17,5,false⟩,⟨19,5,false⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨17,7,false⟩,⟨19,7,false⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨5,17,false⟩,⟨19,17,false⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨5,19,false⟩,⟨17,19,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowboth2 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 17 = w.level 7) (h₂ : w.level 19 = w.level 7) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedboth2.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) (hf.trans h₁.symm).le (Or.inr le_rfl) (Or.inr (h₂.trans h₁.symm).le)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨17,5,false⟩,⟨17,5,true⟩,⟨19,5,false⟩,⟨19,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨17,7,false⟩,⟨19,7,false⟩,⟨3,17,false⟩,⟨3,17,true⟩,⟨7,17,false⟩,⟨19,17,false⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨7,19,false⟩,⟨17,19,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowtie191 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 < w.level 5) (h₂ : w.level 19 = w.level 5) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedtie191.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) (hf.trans h₂.symm).le (Or.inl (by decide)) (Or.inr le_rfl)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨17,5,false⟩,⟨17,5,true⟩,⟨19,5,false⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨17,7,false⟩,⟨17,7,true⟩,⟨19,7,false⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨5,19,false⟩,⟨17,19,false⟩,⟨17,19,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowtie192 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 17 < w.level 7) (h₂ : w.level 19 = w.level 7) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedtie192.sound w
  · exact Board.holds (by decide +kernel) hw (w.pace_refl _) (hf.trans h₂.symm).le (Or.inl (by decide)) (Or.inr le_rfl)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨17,5,false⟩,⟨17,5,true⟩,⟨19,5,false⟩,⟨19,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨17,7,false⟩,⟨17,7,true⟩,⟨19,7,false⟩,⟨3,19,false⟩,⟨3,19,true⟩,⟨7,19,false⟩,⟨17,19,false⟩,⟨17,19,true⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

end Phase
end PrimeTrack

namespace PrimeTrack
namespace Phase

set_option maxHeartbeats 1700000 in
theorem flowtall1 {w : Phase} (hw : w.Regular) (h57 : w.level 5 ≤ w.level 7)
    (h₁ : w.level 17 < w.level 5) (h₂ : w.level 19 < w.level 5)
    (h₃ : w.level 5 ≤ w.level 11) (h₄ : w.level 5 < w.level 13)
    (h₅ : w.Pace 5 13)
    (h₆ : w.level 7 ≤ w.level 13) (h₇ : w.level 11 ≤ w.level 13) : False := by
  have hf : w.floorLevel = w.level 5 := min_eq_left h57
  have h3 := hw.gap.trans_eq hf
  apply certifiedtall1.sound w
  · exact Board.holds (by decide +kernel) hw h₅ hf.le (Or.inr h₁) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨3,11,false⟩,⟨3,11,true⟩,⟨5,11,false⟩,⟨3,13,false⟩,⟨3,13,true⟩,⟨5,13,false⟩,⟨5,13,true⟩,⟨7,13,false⟩,⟨11,13,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 1700000 in
theorem flowtall2 {w : Phase} (hw : w.Regular) (h75 : w.level 7 < w.level 5)
    (h₁ : w.level 17 < w.level 7) (h₂ : w.level 19 < w.level 7)
    (h₃ : w.level 7 ≤ w.level 11) (h₄ : w.level 7 < w.level 13)
    (h₅ : w.Pace 7 13)
    (h₆ : w.level 5 ≤ w.level 13) (h₇ : w.level 11 ≤ w.level 13) : False := by
  have hf : w.floorLevel = w.level 7 := min_eq_right h75.le
  have h3 := hw.gap.trans_eq hf
  apply certifiedtall2.sound w
  · exact Board.holds (by decide +kernel) hw h₅ hf.le (Or.inr h₁) (Or.inr h₂)
  refine Link.valid [⟨3,5,false⟩,⟨3,5,true⟩,⟨7,5,false⟩,⟨7,5,true⟩,⟨3,7,false⟩,⟨3,7,true⟩,⟨3,11,false⟩,⟨3,11,true⟩,⟨7,11,false⟩,⟨3,13,false⟩,⟨3,13,true⟩,⟨5,13,false⟩,⟨7,13,false⟩,⟨7,13,true⟩,⟨11,13,false⟩] (by decide +kernel) ?_
  simp only [Link.fits,Bool.false_eq_true,if_true,if_false,and_true]
  repeat' apply And.intro
  all_goals omega

end Phase
end PrimeTrack

/- Growth allowances from the weighted objective -/

namespace PrimeTrack.Phase
variable {w : Phase}

theorem floor_bounds (hw : w.Regular) {q : ℕ} (hq : q=5 ∨ q=7) (hy : w.floorLevel = w.level q) :
    weight w.x q ≤ baseLine w.x + w.tol ∧ baseLine w.y ≤ weight w.y q := by
  have hm : q ∈ panel7 := by rcases hq with rfl|rfl <;> decide
  have hl := (hw.le hm (by decide : 5 ∈ panel7) (hy.symm.le.trans (min_le_left _ _))).1
  have hr := (hw.le hm (by decide : 7 ∈ panel7) (hy.symm.le.trans (min_le_right _ _))).1
  unfold baseLine
  refine ⟨by omega,?_⟩
  rcases hq with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

theorem above_growth (hw : w.Regular) {p q : ℕ} (hp : p=17 ∨ p=19) (hq : q=5 ∨ q=7)
    (hx : w.top = w.level p) (hy : w.floorLevel = w.level q) (hd : w.floorLevel < w.top) :
    w.Pace q p := by
  have hm : p ∈ panel7 := by rcases hp with rfl|rfl <;> decide
  have hl := (hw.le (by decide : 17 ∈ panel7) hm ((le_max_left _ _).trans hx.le)).1
  have hr := (hw.le (by decide : 19 ∈ panel7) hm ((le_max_right _ _).trans hx.le)).1
  have h₁ : highLine w.x ≤ weight w.x p + w.tol := max_le hl hr
  have h₂ : weight w.y p ≤ highLine w.y := by
    rcases hp with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  obtain ⟨h₃,h₄⟩ := floor_bounds hw hq hy
  have hm' : q ∈ panel7 := by rcases hq with rfl|rfl <;> decide
  have h₅ := (hw.le hm' hm (hy.symm.le.trans (hd.le.trans hx.le))).1
  have h₆ := (rise (by decide : 13 ≤ 19) hw.lt.le).2.1
  change weight w.x 13 ≤ weight w.y 13 + 13*w.span at h₆
  have h₇ : baseLine w.y ≤ baseLine w.x := min_le_min
    (rise (by decide : 5 ≤ 19) hw.lt.le).1 (rise (by decide : 7 ≤ 19) hw.lt.le).1
  have h₈ : weight w.x 13 - baseLine w.x ≤ weight w.y 13 - baseLine w.y + 13*w.span := by omega
  have hg := hw.gain
  have ht : w.y+w.span=w.x := Nat.add_sub_of_le hw.lt.le
  have hf : 2^95*w.tol ≤ w.span := Nat.mul_div_le w.span (2^95)
  have he : limit p = 170000 := by rcases hp with rfl|rfl <;> decide
  unfold energy at hg
  rw [Pace,he,growth,growth]
  clear hl hr h₆ h₇
  omega

theorem low_growth (hw : w.Regular) {q : ℕ} (hq : q=5 ∨ q=7) (hy : w.floorLevel = w.level q)
    (htop : w.top < w.floorLevel) (hd : w.floorLevel ≤ w.level 13) : w.Pace q 13 := by
  have hm : q ∈ panel7 := by rcases hq with rfl|rfl <;> decide
  have hl := (hw.le (by decide : 17 ∈ panel7) hm
    ((le_max_left _ _).trans (htop.le.trans hy.le))).1
  have hr := (hw.le (by decide : 19 ∈ panel7) hm
    ((le_max_right _ _).trans (htop.le.trans hy.le))).1
  have h₁ : highLine w.x ≤ weight w.x q + w.tol := max_le hl hr
  obtain ⟨h₂,h₃⟩ := floor_bounds hw hq hy
  have h₄ := (hw.le hm (by decide : 13 ∈ panel7) (hy.symm.le.trans hd)).1
  have hg := hw.gain
  have ht : w.y+w.span=w.x := Nat.add_sub_of_le hw.lt.le
  have hf : 2^95*w.tol ≤ w.span := Nat.mul_div_le w.span (2^95)
  unfold energy at hg
  rw [Pace,show limit 13 = 200 by decide,growth,growth]
  clear hl hr
  omega

end PrimeTrack.Phase

/- Four patterns remain -/

namespace PrimeTrack
open Finset

namespace Phase

theorem no_above {w : Phase} (hw : w.Regular)
    (he : w.floorLevel < w.top) : False := by
  have hd := he
  rcases le_total (w.level 19) (w.level 17) with h|h
  · have hp : w.top = w.level 17 := max_eq_left h
    rw [hp] at he
    rcases le_or_gt (w.level 5) (w.level 7) with e|e
    · have hq : w.floorLevel = w.level 5 := min_eq_left e
      exact flowhi171 hw e (hq ▸ he) h (above_growth hw (.inl rfl) (.inl rfl) hp hq hd)
    have hq : w.floorLevel = w.level 7 := min_eq_right e.le
    exact flowhi172 hw e (hq ▸ he) h (above_growth hw (.inl rfl) (.inr rfl) hp hq hd)
  have hp : w.top = w.level 19 := max_eq_right h
  rw [hp] at he
  rcases le_or_gt (w.level 5) (w.level 7) with e|e
  · have hq : w.floorLevel = w.level 5 := min_eq_left e
    exact flowhi191 hw e (hq ▸ he) h (above_growth hw (.inr rfl) (.inl rfl) hp hq hd)
  have hq : w.floorLevel = w.level 7 := min_eq_right e.le
  exact flowhi192 hw e (hq ▸ he) h (above_growth hw (.inr rfl) (.inr rfl) hp hq hd)

theorem no_tie {w : Phase} (hw : w.Regular) (he : w.top = w.floorLevel) : False := by
  rcases lt_trichotomy (w.level 17) (w.level 19) with h|h|h
  · have h1 := (show w.top = w.level 19 from max_eq_right h.le).symm.trans he
    rcases le_or_gt (w.level 5) (w.level 7) with e|e
    · have hq : w.floorLevel = w.level 5 := min_eq_left e
      exact flowtie191 hw e (h.trans_eq (h1.trans hq)) (h1.trans hq)
    have hq : w.floorLevel = w.level 7 := min_eq_right e.le
    exact flowtie192 hw e (h.trans_eq (h1.trans hq)) (h1.trans hq)
  · have h1 := (show w.top = w.level 19 from max_eq_right h.le).symm.trans he
    rcases le_or_gt (w.level 5) (w.level 7) with e|e
    · have hq : w.floorLevel = w.level 5 := min_eq_left e
      exact flowboth1 hw e (h.trans (h1.trans hq)) (h1.trans hq)
    have hq : w.floorLevel = w.level 7 := min_eq_right e.le
    exact flowboth2 hw e (h.trans (h1.trans hq)) (h1.trans hq)
  have h1 := (show w.top = w.level 17 from max_eq_left h.le).symm.trans he
  rcases le_or_gt (w.level 5) (w.level 7) with e|e
  · have hq : w.floorLevel = w.level 5 := min_eq_left e
    exact flowtie171 hw e (h1.trans hq) (h.trans_eq (h1.trans hq))
  have hq : w.floorLevel = w.level 7 := min_eq_right e.le
  exact flowtie172 hw e (h1.trans hq) (h.trans_eq (h1.trans hq))

theorem exceptional {w : Phase} (hw : w.Regular) (he : w.top < w.floorLevel)
    (h₁ : w.floorLevel ≤ w.level 13) (h₂ : w.level 11 < w.floorLevel) :
    w.level 5 < w.level 7 ∧ w.level 13 = w.level 5 := by
  have h3 := (le_max_left _ _).trans_lt he
  have h4 := (le_max_right _ _).trans_lt he
  rcases le_or_gt (w.level 5) (w.level 7) with e|e
  · have hq : w.floorLevel = w.level 5 := min_eq_left e
    have hg := low_growth hw (.inl rfl) hq he h₁
    rw [hq] at h₁ h₂ h3 h4
    have hr : w.level 13 ≤ w.level 5 := le_of_not_gt fun hh =>
      flowsml1_a hw e h3 h4 h₂ hh hg
    have h57 : w.level 5 < w.level 7 := lt_of_not_ge fun hh =>
      flowsml1_b hw e h3 h4 h₂ h₁ hg hr hh
    exact ⟨h57,hr.antisymm h₁⟩
  have hq : w.floorLevel = w.level 7 := min_eq_right e.le
  have hg := low_growth hw (.inr rfl) hq he h₁
  rw [hq] at h₁ h₂ h3 h4
  exact (flowsml2 hw e h3 h4 h₂ h₁ hg).elim

end Phase
end PrimeTrack

namespace PrimeTrack
open Finset

def Phase.Special (w : Phase) : Prop :=
  w.level 11 < w.floorLevel ∧ w.level 13 = w.level 5 ∧ w.level 5 < w.level 7

/-- Four possibilities remain. Either the primes at or above the
    threshold are a consecutive list starting at 5, or the order is
    7 above the tie 5 = 13, with 11 below. -/
def Phase.Candidate (w : Phase) : Prop :=
  w.Regular ∧ w.top < w.floorLevel ∧
    (w.level 13 < w.floorLevel ∨ w.floorLevel ≤ w.level 11 ∨ w.Special)

theorem flow_reduction {w : Phase} (hw : w.Regular) : w.Candidate := by
  have he : w.top < w.floorLevel := lt_of_le_of_ne
    (le_of_not_gt (Phase.no_above hw)) (Phase.no_tie hw)
  refine ⟨hw,he,?_⟩
  rcases lt_or_ge (w.level 13) w.floorLevel with h|h
  · exact .inl h
  rcases le_or_gt w.floorLevel (w.level 11) with hh|hh
  · exact .inr (.inl hh)
  obtain ⟨h57,h13⟩ := Phase.exceptional hw he h hh
  exact .inr (.inr ⟨hh,h13,h57⟩)

end PrimeTrack

/- An explicit cutoff for large primes -/

namespace PrimeTrack
open Finset

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
theorem small_base : base 130 < 2^163 ∧
    (4096 * 131 * blocks 131 ^2)^2 ≤ modulus 131 := by decide +kernel

theorem after130 {p : ℕ} (hp : p.Prime) (hl : 131 ≤ p) :
    (4096*p * (blocks p)^2)^2 ≤ modulus p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases hl.eq_or_lt with he|he
    · subst p; exact small_base.2
    obtain ⟨q,hq,hs,hp',hu,hb,hm⟩ := prev_odd (by decide : Nat.Prime 131) (by decide) he
    have ho := ih q hs hp' hq
    calc
      _ ≤ (4096*(2*q)*(2*blocks q)^2)^2 := by
        rw [hb]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) _
      _ = 64*(4096*q*blocks q^2)^2 := by ring
      _ ≤ q*modulus q := Nat.mul_le_mul (by omega) ho
      _ = _ := hm.symm

theorem cutoff130 (n p : ℕ) (hp : p.Prime) (h : 130 < p) :
    4096 * cap n p ≤ 4 * peak n + 12 * 4096 * wide n^3 := by
  let c := 4096
  change c * cap n p ≤ 4 * peak n + 12 * c * wide n^3
  by_cases ha : 0 < cap n p
  · have hm : (c*p*blocks p^2)^2 ≤ modulus p := after130 hp h
    rw [pow_two (blocks p),←mul_assoc (c*p)] at hm
    have h1 := many_previous n p (c*p*blocks p) hm
    have h2 := Nat.mul_le_mul (p_wide (cap_live ha))
      (Nat.pow_le_pow_left (blocks_wide (cap_live ha)) 2)
    calc
      _ ≤ c * (2*p*blocks p*(highTimes n p).card + 4*p*blocks p^2) :=
        Nat.mul_le_mul_left _ (partial_sieve n hp (by omega))
      _ = 2 * (c*p*blocks p*(highTimes n p).card) + (4*c) * (p*blocks p^2) := by ring
      _ ≤ 2 * (2 * peak n) + (4*c) * (3 * wide n * wide n^2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring
  rw [show cap n p = 0 by omega,mul_zero]
  exact Nat.zero_le _


namespace Phase.Regular
variable {w : Phase} (h : w.Regular)
include h

theorem blocked {p : ℕ} (hp : p.Prime) (hl : 130 < p) :
    16*cap w.x p < w.y := by
  have ht := cutoff130 w.x p hp hl
  have := Nat.pow_le_pow_left (h.lim _ le_rfl) 3
  have := control_peak w.x
  have := h.room
  have := h.small_error
  have := h.late_x
  have := h.late
  have := h.large
  have := h.pos
  have := h.size
  omega

theorem often {p : ℕ} (hp : p=3 ∨ p=5 ∨ p=7 ∨ p=11) : w.y < 16*cap w.y p := by
  have h3 := frequency3 w.y
  have h5 := frequency5 w.y
  have h7 := frequency7 w.y
  have h11 := frequency11 w.y
  have := h.err_le h.lt.le
  have := (h.late_bound le_rfl h.lt.le).rare
  have := h.late
  have := h.size
  have := h.pos
  have := used_cut w.y p
  rcases hp with rfl|rfl|rfl|rfl <;> omega

theorem core_cap {p : ℕ} (hp : p ∈ panel7) (hf : w.floorLevel ≤ w.level p) :
    w.y < 16*cap w.y p := by
  have ha := h.ahead hp hf
  obtain ⟨_,hu,pp⟩ := panel_small hp
  have hb := prefix_estimate w.y pp
  have hc := (Nat.mul_le_mul_right (used w.y p).card (Nat.sub_le p 1)).trans (used_cut w.y p)
  have := Nat.mul_le_mul hu (h.err_le h.lt.le)
  have := h.late
  have := h.size
  have := h.pos
  omega

theorem two_first {p : ℕ} (hp : p ∈ panel7) (hf : w.floorLevel ≤ w.level p) :
    cap w.x 2 < cap w.y p := by
  by_contra! hb
  obtain ⟨_,hu,pp⟩ := panel_small hp
  have ha := h.ahead hp hf
  have hc := cut_order pp Nat.prime_two h.lt.le hb
  have := prefix_estimate w.x Nat.prime_two
  have := Nat.mul_le_mul hu (h.err_le le_rfl)
  have := Nat.mul_le_mul hu (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h.err_le h.lt.le)) 1)
  have := h.err_le le_rfl
  have := h.rare
  have := h.late
  have := h.late_x
  have := h.size
  have := h.pos
  omega

end Phase.Regular
end PrimeTrack

/- Forced starting conditions -/

namespace PrimeTrack
open Finset

def Clean (i t : ℕ) := ∀ j ≤ t, back (i+j)%2 ≠ last (i+j)%2

theorem Clean.odd_pick {i t : ℕ} (h : Clean i t) {j : ℕ} (hj : j ≤ t) :
    pick (i+j) ≠ 2 := by
  intro he
  obtain ⟨a,b⟩ := (two_exact _).mp he
  rw [Nat.dvd_iff_mod_eq_zero] at a b
  exact h j hj (by omega)

theorem Clean.parity {i t : ℕ} (h : Clean i t) (he : 2 ∣ nextVal i) {j : ℕ}
    (hj : j+1 ≤ t) : nextVal (i+j)%2 = j%2 := by
  induction j with
  | zero => simpa using Nat.dvd_iff_mod_eq_zero.mp he
  | succ j ih =>
    have h' := h (j+1+1) hj
    rw [← Nat.add_assoc,← Nat.add_assoc,back_step,last_step,last_step] at h'
    have hh := ih (by omega)
    rw [← Nat.add_assoc]
    omega

theorem Clean.pair {i t r : ℕ} (h : Clean i t) (hi : i ≤ r) (hr : r ≤ i+t) :
    pick r ≠ 2 := by
  simpa [Nat.add_sub_cancel' hi] using h.odd_pick (j:=r-i) (by omega)

end PrimeTrack

namespace PrimeTrack
open Finset

namespace Phase

def Priority (w : Phase) (s : Finset ℕ) := s.Nonempty ∧
  ∀ p ∈ s, p ≤ 13 ∧ p ∈ panel7 ∧ w.floorLevel ≤ w.level p ∧
    ∀ q < 23, Nat.Prime q → q ≠ 2 → q ∉ s → w.level q < w.level p

theorem isolate {w : Phase} (hr : w.Regular) {s : Finset ℕ} (h : w.Priority s) :
    ∀ p ∈ s, ∀ q ∈ active w.x, q ∉ s → cap w.x q < cap w.y p := by
  intro p hp q hq hn
  obtain ⟨_,hp',hf,ho⟩ := h.2 _ hp
  by_cases h2 : q=2
  · subst q; exact hr.two_first hp' hf
  by_cases hl : q < 23
  · have he : q ∈ panel7 := by
      rcases small_odd (active_prime hq) h2 hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hr.earlier he hp' (ho q hl (active_prime hq) h2 hn)
  exact hr.cap_high hp' hf hq (by omega)

theorem priorities {w : Phase} (hc : w.Candidate) :
    let s := ({5,7} : Finset ℕ) ∪ (({11,13} : Finset ℕ).filter
      (fun p => w.floorLevel ≤ w.level p))
    w.Priority s := by
  intro s
  have mem (p : ℕ) : p ∈ s ↔ p=5 ∨ p=7 ∨ (p=11 ∨ p=13) ∧ w.floorLevel ≤ w.level p := by
    simp [s]
  refine ⟨⟨5,(mem 5).mpr (.inl rfl)⟩,?_⟩
  intro p hp
  have hq : p ≤ 13 ∧ p ∈ panel7 ∧ w.floorLevel ≤ w.level p := by
    rcases (mem p).mp hp with rfl|rfl|⟨rfl|rfl,h⟩
    · exact ⟨by decide,by decide,min_le_left _ _⟩
    · exact ⟨by decide,by decide,min_le_right _ _⟩
    · exact ⟨by decide,by decide,h⟩
    exact ⟨by decide,by decide,h⟩
  refine ⟨hq.1,hq.2.1,hq.2.2,fun q hl hpr h2 hn => lt_of_lt_of_le ?_ hq.2.2⟩
  rw [mem] at hn
  rcases small_odd hpr h2 hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hc.1.gap
  · exact (hn (.inl rfl)).elim
  · exact (hn (.inr (.inl rfl))).elim
  · exact lt_of_not_ge fun h => hn (.inr (.inr ⟨.inl rfl,h⟩))
  · exact lt_of_not_ge fun h => hn (.inr (.inr ⟨.inr rfl,h⟩))
  · exact lt_of_le_of_lt (le_max_left _ _) hc.2.1
  exact lt_of_le_of_lt (le_max_right _ _) hc.2.1

theorem only_seven {w : Phase} (hc : w.Candidate) (he : w.Special) :
    w.Priority {7} := by
  have ht : w.floorLevel = w.level 5 := min_eq_left he.2.2.le
  refine ⟨singleton_nonempty _,?_⟩
  intro p hp
  have := mem_singleton.mp hp
  subst p
  refine ⟨by decide,by decide,min_le_right _ _,?_⟩
  intro q hl hq h2 hn
  rcases small_odd hq h2 hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hc.1.gap.trans_le (min_le_right _ _)
  · exact he.2.2
  · exact (hn (mem_singleton_self _)).elim
  · exact he.1.trans_le (min_le_right _ _)
  · exact he.2.1.trans_lt he.2.2
  · exact (lt_of_le_of_lt (le_max_left _ _) hc.2.1).trans_le (min_le_right _ _)
  exact (lt_of_le_of_lt (le_max_right _ _) hc.2.1).trans_le (min_le_right _ _)

end Phase

structure Arena where
  a : Panel
  G : ℕ
  F : ℕ

namespace Arena

def group (u : Arena) := u.a.group u.G
def leaders (u : Arena) := u.a.group u.F

def Proper (u : Arena) :=
  u.a.Good ∧ u.a.Short ∧ u.a.n=u.a.k ∧ u.F < u.a.cols ∧ u.G < u.a.cols ∧
  (∀ j < u.a.n, u.F.testBit j → u.G.testBit j) ∧
  (∀ j < u.a.n, u.a.p j = 3 ∨ u.a.p j = 5 ∨ u.a.p j = 7 ∨ u.a.p j = 11 ∨ u.G.testBit j)

instance (u : Arena) : Decidable u.Proper := by unfold Proper;infer_instance

def Models (u : Arena) (w : Phase) :=
  u.Proper ∧ w.Priority u.group ∧ w.Priority u.leaders

def short : Arena := ⟨⟨[3,5,7],3⟩,6,6⟩
def middle : Arena := ⟨⟨[3,5,7,11],4⟩,14,14⟩
def long : Arena := ⟨⟨[3,5,7,11,13],5⟩,30,30⟩
def split : Arena := ⟨⟨[3,5,7,11,13],5⟩,22,4⟩

theorem select {w : Phase} (hc : w.Candidate) :
    short.Models w ∨ middle.Models w ∨ long.Models w ∨ split.Models w := by
  have hs := Phase.priorities hc
  dsimp only at hs
  have he (a b : ℕ) :
      ({a,b} : Finset ℕ).filter (fun p => w.floorLevel ≤ w.level p) =
        (if w.floorLevel ≤ w.level a then {a} else ∅) ∪
        (if w.floorLevel ≤ w.level b then {b} else ∅) := by
    ext p
    simp only [mem_filter,mem_insert,mem_singleton,mem_union]
    split_ifs <;> simp <;> grind
  rw [he] at hs
  rcases lt_or_ge (w.level 13) w.floorLevel with h13|h13
  · rw [if_neg h13.not_ge,union_empty] at hs
    rcases lt_or_ge (w.level 11) w.floorLevel with h11|h11
    · rw [if_neg h11.not_ge,union_empty] at hs
      rw [← show short.group = ({5,7} : Finset ℕ) by decide] at hs
      exact .inl ⟨by decide,hs,hs⟩
    rw [if_pos h11] at hs
    rw [← show middle.group = ({5,7} : Finset ℕ) ∪ {11} by decide] at hs
    exact .inr (.inl ⟨by decide,hs,hs⟩)
  rw [if_pos h13] at hs
  rcases lt_or_ge (w.level 11) w.floorLevel with h11|h11
  · rw [if_neg h11.not_ge,empty_union] at hs
    rw [← show split.group = ({5,7} : Finset ℕ) ∪ {13} by decide] at hs
    have h' := (hc.2.2.resolve_left h13.not_gt).resolve_left h11.not_ge
    have hz := Phase.only_seven hc h'
    rw [← show split.leaders = ({7} : Finset ℕ) by decide] at hz
    exact .inr (.inr (.inr ⟨by decide,hs,hz⟩))
  rw [if_pos h11] at hs
  rw [← show long.group = ({5,7} : Finset ℕ) ∪ ({11} ∪ {13}) by decide] at hs
  exact .inr (.inr (.inl ⟨by decide,hs,hs⟩))

end Arena
end PrimeTrack

namespace PrimeTrack
open Finset

def Isolated (s : Finset ℕ) (i t : ℕ) :=
  ∀ p ∈ s, ∀ q ∉ s, cap (i+t+1) q ≤ cap i p

structure Anchor (u : Arena) (i t : ℕ) : Prop where
  proper : u.Proper
  has : u.leaders.Nonempty
  clean : Clean i (t+1)
  full : ∀ j < u.a.n, u.a.p j ∣ nextVal i
  even : 2 ∣ nextVal i
  first : u.a.mask (nextVal (i+1)) = 0
  second : u.a.mask (nextVal (i+2)) = 0
  group : Isolated u.group i t
  leaders : Isolated u.leaders i t

theorem to_isolated {s : Finset ℕ} {i t m n : ℕ} (hi : m ≤ i) (ht : i+(t+1) < n)
    (h : ∀ p ∈ s, ∀ q ∈ active n, q ∉ s → cap n q < cap m p) : Isolated s i t := by
  intro p hp q hq
  by_cases e : 0 < cap n q
  · exact ((cap_mono (by omega : i+t+1 ≤ n) q).trans (h p hp q (cap_live e) hq).le).trans
      (cap_mono hi p)
  have := cap_mono (by omega : i+t+1 ≤ n) q
  omega

theorem no_mask {i n m k : ℕ} {a : Panel} (ha : a.Good) (hi : i ∈ Ico m n)
    (hk : k < pick i)
    (h : ∀ q ∈ a.ps.toFinset, ∀ p : ℕ, p.Prime → k < p → cap n p < cap m q) :
    a.mask (nextVal i) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases he : (a.mask (nextVal i)).testBit j
  · simp
  have hj := test_bounded (a.bound _) he
  have hm : a.p j ∈ a.ps.toFinset := by
    rw [List.mem_toFinset,Panel.p,List.getD_eq_getElem _ _ (show j < a.ps.length from hj)]
    exact List.getElem_mem _
  exact (avoid_hit hi (ha.prime hj) (h _ hm _ (pick_spec _).1 hk).le
    ((a.read _ hj).mp he)).elim

theorem Arena.barrier {u : Arena} {w : Phase} (hw : w.Regular) (hu : u.Models w) :
    ∀ p ∈ u.a.ps.toFinset, ∀ q : ℕ, q.Prime → 130 < q → cap w.x q < cap w.y p := by
  intro p hp q hq hl
  have hb := hw.blocked hq hl
  rw [List.mem_toFinset] at hp
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  have e : u.a.ps[j] = u.a.p j := (List.getD_eq_getElem _ _ hj).symm
  rw [e]
  have h := hu.1.2.2.2.2.2.2 j hj
  by_cases ht : u.G.testBit j
  · have he := hu.2.1.2 _ (Panel.includes hj ht)
    have := hw.core_cap he.2.1 he.2.2.1
    omega
  have := hw.often (p:=u.a.p j) (by simpa only [ht,Bool.false_eq_true,or_false] using h)
  omega

theorem Arena.anchor {u : Arena} {w : Phase} (hw : w.Regular) (hu : u.Models w)
    {i : ℕ} (hi : w.y ≤ i) (hi' : i+257 < w.x) (hd : base 130 ∣ nextVal i) :
    Anchor u i 256 := by
  have hr := barrier hw hu
  have hs := Phase.isolate hw hu.2.1
  have hb := Phase.isolate hw hu.2.2
  have hc : Clean i 257 := fun j hj => hw.clean _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  have h₁ : 130 < pick (i+1) := first_large (n:=i+1) (by rwa [last_step])
  have h₂ : 130 < pick (i+2) := by
    by_contra! hf
    have ht' := dvd_trans (low_divides (pick_spec _).1 hf) hd
    apply (pick_spec (i+2)).2
    rw [back_step,last_step]
    exact dvd_mul_of_dvd_left ht' _
  refine ⟨hu.1,hu.2.2.1,hc,?_,dvd_trans (low_divides Nat.prime_two (by decide : 2 ≤ 130)) hd,
    no_mask hu.1.1 (mem_Ico.mpr ⟨by omega,by omega⟩) h₁ hr,
    no_mask hu.1.1 (mem_Ico.mpr ⟨by omega,by omega⟩) h₂ hr,
    to_isolated hi hi' hs,to_isolated hi hi' hb⟩
  intro j hj
  have := hu.1.2.1 j hj
  exact dvd_trans (low_divides (hu.1.1.prime hj) (by omega : u.a.p j ≤ 130)) hd

end PrimeTrack

/- A bound on the last advance of 13 -/

namespace PrimeTrack
namespace Pack

def compareAt (n u v t : ℕ) :=
  small n u && small n v && test n (u + flat n 1 + cut n v) t

theorem compareAt_le {n u v t i : ℕ} (h : compareAt n u v t) (hi : i < n)
    (ht : digit t i = flag true) : digit v i ≤ digit u i := by
  simp only [compareAt,Bool.and_eq_true] at h
  have hv (j : ℕ) (hj : j < n) : digit v j ≤ 2147483647 :=
    (small_digit h.1.2 hj).le.trans (by decide)
  have hu (j : ℕ) (hj : j < n) : digit (u + flat n 1) j = digit u j + 1 := by
    rw [digit_sum,flat_digit (by decide) hj]
    intro l hl
    rw [flat_digit (by decide) (hl.trans_lt hj)]
    have := small_digit h.1.1 (hl.trans_lt hj)
    unfold R
    omega
  have he := test_le h.2 hi ht
  rw [digit_sum,hu i hi,cut_digit hv hi] at he
  · have := hv i hi
    omega
  intro j hj
  have hj' := hj.trans_lt hi
  rw [hu j hj',cut_digit hv hj']
  have := small_digit h.1.1 hj'
  unfold R
  omega

def column (n p : ℕ) : ℕ :=
  spread p (n/p+1) (paint p (fun j => flag (j == 0)))

theorem column_digit {n i p : ℕ} (hp : 0 < p) (hi : i < n) :
    digit (column n p) i = flag (decide (p ∣ i)) := by
  have h : i < p * (n/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    omega
  rw [column,spread_digit hp (paint_lt (fun _ _ => flag_lt _)) h,
    paint_digit (fun _ _ => flag_lt _) (Nat.mod_lt _ hp)]
  apply congrArg flag
  apply Bool.eq_iff_iff.mpr
  simp [Nat.dvd_iff_mod_eq_zero]

def pattern (n : ℕ) : List ℕ → (ℕ → ℕ) → ℕ
  | [],f => flat n (f 0)
  | p::ps,f => mux (column n p)
      (pattern n ps (fun x => f (1+2*x))) (pattern n ps (fun x => f (2*x)))

theorem pattern_digit {n i : ℕ} (hi : i < n) (l : List ℕ) (h : ∀ p ∈ l, 0 < p)
    {f : ℕ → ℕ} (hf : ∀ x < 2^l.length, f x < R) :
    digit (pattern n l f) i = f (bits l i) := by
  induction l generalizing f with
  | nil => exact flat_digit (hf _ (by decide)) hi
  | cons p l ih =>
    have h' : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [pattern,mux_digit (column_digit (h p (by simp)) hi),bits]
    rw [List.length_cons,pow_succ] at hf
    by_cases hp : p ∣ i
    · simp only [hp,decide_true,if_true]
      exact ih (f:=fun x => f (1+2*x)) h' (fun x hx => hf (1+2*x) (by omega))
    simp only [hp,decide_false,Bool.false_eq_true,if_false,zero_add]
    exact ih (f:=fun x => f (2*x)) h' (fun x hx => hf (2*x) (by omega))

end Pack

namespace Runoff
open Pack

def panel : List ℕ := [5,7,11,13]
def marks (z : ℕ) := bits panel z

def atIndex (z : ℕ) :=
  if z < 106 then z else 106 + (z-106)%5005

theorem index_lt (z : ℕ) : atIndex z < 5111 := by
  unfold atIndex
  split <;> omega

theorem index_after {z : ℕ} (h : 106 ≤ z) : 106 ≤ atIndex z := by
  rw [atIndex,if_neg h.not_gt]
  omega

theorem index_next (z : ℕ) :
    atIndex (z+1) = atIndex z + 1 ∨ atIndex z + 1 = 5111 ∧ atIndex (z+1) = 106 := by
  unfold atIndex
  split_ifs <;> omega

theorem marks_same {i j : ℕ} (h : ∀ p ∈ panel, p ∣ i ↔ p ∣ j) : marks i = marks j := by
  have aux (l : List ℕ) (h' : ∀ p ∈ l, p ∣ i ↔ p ∣ j) : bits l i = bits l j := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [bits,h' p (by simp),ih (fun q hq => h' q (List.mem_cons_of_mem _ hq))]
  exact aux panel h

theorem marks_index (z : ℕ) : marks (atIndex z) = marks z := by
  apply marks_same
  intro p hp
  simp [panel] at hp
  unfold atIndex
  rcases hp with rfl|rfl|rfl|rfl <;> split <;> omega

theorem marks_compl {x z : ℕ} (hx : ∀ p ∈ panel, p ∣ x) (hz : z ≤ x) :
    marks (x-z) = marks z := by
  apply marks_same
  intro p hp
  have h := hx p hp
  exact Nat.dvd_sub_iff_right hz h

def wide : ℕ := flat 5111 4294967295
def tail : ℕ := wide ^^^ flat 106 4294967295

theorem wide_digit {i : ℕ} (hi : i < 5111) : digit wide i = flag true :=
  flat_digit (by decide) hi

theorem tail_digit {i : ℕ} (hi : i < 5111) (hl : 106 ≤ i) : digit tail i = flag true := by
  have hh : flat 106 4294967295 < R^106 := by decide +kernel
  have hd : digit (flat 106 4294967295) i = 0 :=
    by rw [digit,Nat.div_eq_of_lt (hh.trans_le (Nat.pow_le_pow_right rpos hl)),Nat.zero_mod]
  rw [tail,digit_xor,wide_digit hi,hd,Nat.xor_zero]

end Runoff
end PrimeTrack

namespace PrimeTrack.Runoff
open Pack

def sub (m s : ℕ) : Bool := m &&& s == m

def fit (x : ℕ) := everyN 16 (fun m => Nat.blt (slot x m) 2049)

def score (x m : ℕ) : ℤ := (slot x m : ℤ) - 1024

def amount (x : ℕ) (late : Bool) (s m : ℕ) : ℤ :=
  if sub m s then (if late then -score x m else score x m) else 0

def fee (x : ℕ) (late : Bool) (s m : ℕ) : ℕ :=
  if sub m s then (if late then 2048-slot x m else slot x m) else 1024

theorem fee_eq {x : ℕ} (h : fit x) (late : Bool) (s : ℕ) {m : ℕ} (hm : m < 16) :
    fee x late s m ≤ 2048 ∧ (fee x late s m : ℤ) = 1024 + amount x late s m := by
  have ht := Nat.blt_eq.mp (everyN_iff.mp h m hm)
  unfold fee amount score
  split_ifs <;> omega

theorem price_digit {x : ℕ} (h : fit x) (late : Bool) (s : ℕ) {i : ℕ} (hi : i < 5111) :
    digit (pattern 5111 panel (fee x late s)) i = fee x late s (marks i) := by
  apply pattern_digit hi
  · simp [panel]
  intro j hj
  exact lt_of_le_of_lt (fee_eq h late s hj).1 (by decide)

def accepts (late : Bool) (s : ℕ) := !late || sub 3 s

def guardAt (late : Bool) (s : ℕ) := if accepts late s then wide else tail

def Eligible (late : Bool) (s z : ℕ) := accepts late s = true ∨ 106 ≤ z

theorem Eligible.next {late : Bool} {s z : ℕ} (h : Eligible late s z) :
    Eligible late s (z+1) := h.imp_right (fun hz => by omega)

theorem Eligible.opened {late : Bool} {s z : ℕ} (h : Eligible late s z) :
    digit (guardAt late s) (atIndex z) = flag true := by
  rw [guardAt]
  split
  · exact wide_digit (index_lt z)
  exact tail_digit (index_lt z) (index_after (h.resolve_left (by assumption)))

def pathSum (v x : ℕ) (late : Bool) (s : ℕ) :=
  v / R + pattern 5111 panel (fee x late s)

def pathCap (v : ℕ) := v % R^5111 + flat 5111 1024

def passage (v x : ℕ) (late : Bool) (s : ℕ) : Bool :=
  small 5112 v && (slot v 5111 == slot v 106) &&
    compareAt 5111 (pathCap v) (pathSum v x late s) (guardAt late s)

def value (v z : ℕ) : ℤ := digit v (atIndex z)

theorem passing {v x s z : ℕ} {late : Bool} (hx : fit x) (h : passage v x late s)
    (he : Eligible late s z) :
    value v (z+1) + amount x late s (marks z) ≤ value v z := by
  simp only [passage,Bool.and_eq_true,beq_iff_eq,← digit_slot] at h
  have hi := index_lt z
  have ht := compareAt_le h.2 hi he.opened
  have hu : digit v (atIndex z+1) = digit v (atIndex (z+1)) := by
    rcases index_next z with ha|⟨ha,hb⟩
    · rw [ha]
    rw [ha,hb]
    exact h.1.2
  have hh : digit (pathCap v) (atIndex z) = digit v (atIndex z) + 1024 := by
    rw [pathCap,digit_sum,digit_mod _ _ hi,flat_digit (by decide) hi]
    intro j hj
    have hj' := hj.trans_lt hi
    rw [digit_mod _ _ hj',flat_digit (by decide) hj']
    have := small_digit h.1.1 (by omega : j < 5112)
    unfold R
    omega
  have hm : digit (pathSum v x late s) (atIndex z) =
      digit v (atIndex (z+1)) + fee x late s (marks z) := by
    rw [pathSum,digit_sum,← digit_succ,hu,price_digit hx _ _ hi,marks_index]
    intro j hj
    have hj' := hj.trans_lt hi
    rw [← digit_succ,price_digit hx _ _ hj']
    have := small_digit h.1.1 (by omega : j+1 < 5112)
    have hf := (fee_eq hx late s (show marks j < 16 from bits_bound _ _)).1
    unfold R
    omega
  have hf := (fee_eq hx late s (show marks z < 16 from bits_bound _ _)).2
  rw [hh,hm] at ht
  unfold value
  omega

structure Track where
  codes : ℕ
  late : Bool
  table : ℕ → ℕ

namespace Track

def acceptsSet (r : Track) (s : ℕ) := s < 16 ∧ r.codes.testBit s = true

def pass (r : Track) (x : ℕ) : Bool :=
  compareAt 5111 (r.table 0 % R^5111) (flat 5111 4096) tail &&
  everyN 16 fun s => !r.codes.testBit s ||
    (passage (r.table s) x r.late s &&
    everyN 16 fun t => !r.codes.testBit t || !sub t s ||
      compareAt 5112 (r.table s) (r.table t) (flat 5112 4294967295))

theorem bottom {r : Track} {x z : ℕ} (h : r.pass x) (hz : 106 ≤ z) :
    4096 ≤ value (r.table 0) z := by
  have hi := index_lt z
  have he := compareAt_le ((Bool.and_eq_true _ _).mp h).1 hi (tail_digit hi (index_after hz))
  rw [flat_digit (by decide) hi,digit_mod _ _ hi] at he
  unfold value
  omega

theorem entry {r : Track} {x s : ℕ} (h : r.pass x) (hs : r.acceptsSet s) :
    passage (r.table s) x r.late s ∧
    ∀ t, r.acceptsSet t → sub t s → ∀ z, value (r.table t) z ≤ value (r.table s) z := by
  have hh := everyN_iff.mp ((Bool.and_eq_true _ _).mp h).2 s hs.1
  simp only [hs.2,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  refine ⟨hh.1,?_⟩
  intro t ht ht' z
  have he := everyN_iff.mp hh.2 t ht.1
  simp only [ht.2,ht',Bool.not_true,Bool.false_or] at he
  have hl : atIndex z < 5112 := (index_lt z).trans (by decide)
  have hm : digit (flat 5112 4294967295) (atIndex z) = flag true := flat_digit (by decide) hl
  unfold value
  exact_mod_cast compareAt_le he hl hm

end Track
end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset Pack

/-- h is the index (0 for 5, 1 for 7) catching 13 on entry.
    q records whether 11 is further advanced on exit than the other one. -/
def take (h : Bool) := if h then 1 else 0

def startCond (h : Bool) (s : ℕ) : Bool :=
  (s.testBit (take h) == s.testBit 3) && (!s.testBit 3 || s.testBit (take (!h)))

def endCond (h q : Bool) (s : ℕ) : Bool :=
  !s.testBit 3 && (if q then (!s.testBit 2 || s.testBit (take (!h)))
    else !s.testBit (take (!h)) || s.testBit 2)

def ban (s : ℕ) := if s=0 ∨ s=5 then 30 else if s=1 ∨ s=2 then 16 else 0

structure Pass (h q : Bool) where
  x : ℕ
  cost : Dual
  maxV : ℕ
  before : ℕ → ℕ
  after : ℕ → ℕ
  pre : ℕ
  post : ℕ

def field := Arena.long.a
theorem field_good : field.Good := by decide

namespace Pass
variable {h q : Bool}

def start (a : Pass h q) : Track := ⟨a.pre,false,a.before⟩
def stop (a : Pass h q) : Track := ⟨a.post,true,a.after⟩

def chart (a : Pass h q) : Bool :=
  a.cost.batch field ban && a.cost.adjust == 0 && a.cost.base == 1024 &&
    (everyN 32 fun c => slot a.cost.price c == slot a.x (c/2) + 1) &&
    everyN 192 fun i => Nat.blt (slot a.cost.pot i) (a.maxV+1)

def check (a : Pass h q) : Bool :=
  fit a.x && a.chart &&
    (everyN 16 fun s => (a.pre.testBit s == startCond h s) &&
      (a.post.testBit s == endCond h q s)) &&
    a.start.pass a.x && a.stop.pass a.x &&
    Nat.blt (a.maxV + slot (a.before 15) 0 + slot (a.after 7) 0) 8192

theorem price {a : Pass h q} (ha : a.chart) {s c : ℕ} (hc : c < field.cols) :
    a.cost.score s c = score a.x (c/2)+1 := by
  simp only [chart,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨_,hu⟩,hb⟩,hp⟩,_⟩ := ha
  have ht := eq_of_beq (everyN_iff.mp hp c hc)
  rw [Dual.score,Dual.W,ht,hb,hu,show slot 0 s = 0 by simp [slot]]
  unfold score
  omega

def V (a : Pass h q) (s b : ℕ) := a.cost.V 5 s b

theorem bounded {a : Pass h q} (ha : a.chart) {s b : ℕ} (hs : s ≤ field.k)
    (hb : b < 2^field.k) : a.V s b ≤ a.maxV := by
  change s ≤ 5 at hs
  change b < 32 at hb
  have he := everyN_iff.mp ((Bool.and_eq_true _ _).mp ha).2 (s*32+b) (by omega)
  rw [Nat.blt_eq] at he
  exact Nat.le_of_lt_succ he

theorem transfer {a : Pass h q} (ha : a.chart) {i : ℕ} (h2 : pick i ≠ 2)
    (hb : field.mask (nextVal i) &&& ban (field.index i) = 0) :
    (a.V (field.index (i+1)) (field.low (last (i+1))) : ℤ) ≤
      a.V (field.index i) (field.low (last i)) + score a.x (marks (nextVal i)) := by
  have hc : a.cost.batch field ban := by
    simp only [chart,Bool.and_eq_true] at ha
    exact ha.1.1.1.1
  have e := Dual.valid (Dual.certify field_good hc) (field.index_le i)
    (field.low_lt _) (field.bound _) (field.absent i) (Panel.present field_good h2) hb
  rw [price ha (field.bound _),show field.mask (nextVal i) / 2 = marks (nextVal i) from
    bits_div 3 _ panel,← add_assoc] at e
  rw [Panel.index_succ,last_step]
  exact le_of_add_le_add_right e

end Pass
end PrimeTrack.Runoff

namespace PrimeTrack.Runoff

structure CheckedPass (h q : Bool) where
  a : Pass h q
  valid : a.check

namespace SmallBar
open Pack

def lanes := flat 5112 1

-- Lane-wise max(a,b-k). The high bit of the biased difference
-- selects the lanes where the difference is nonnegative.
def bump (a b k : ℕ) : ℕ :=
  let d := b + (2147483648-k)*lanes - a
  a + (d &&& (((d >>> 31) &&& lanes)*2147483647))

-- Double the length of the available paths at each step.
def scan : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | n+1,k,w,a => scan n (2*k) (w+(w >>> (32*k)))
      (bump a ((a >>> (32*k))+w) (1024*k))

def row (x : ℕ) (late : Bool) (s a t : ℕ) : ℕ :=
  scan 13 1 (pattern 5111 panel (fee x late s)) (a % R^5111 + t * R^5111)

def trim (a : ℕ) := (a >>> 3392) <<< 3392

def make (h q : Bool) (v i j k m f p : ℕ) : Pass h q :=
  let x := paint 16 (fun l => (f >>> (16*l)) % 65536)
  let c : ℕ := if h then 5 else 6
  let a := lanes*4096
  let b := trim a
  let u := row x false c a i
  let t := row x false 11 a j
  let z := row x false 15 (bump u t 0) k
  let r := trim (row x true c b m)
  let y := if q then row x true 3 b 4096 else b
  let e := row x true 7 (bump r y 0) m
  let pre : ℕ := if h then 34867 else 34901
  let post : ℕ := if q then (if h then 175 else 207) else (if h then 245 else 243)
  ⟨x, ⟨paint 192 (fun l => (p >>> (8*l)) % 256),
       paint 32 (fun l => slot x (l/2) + 1),0,1024⟩,v,
   (fun s => if !pre.testBit s then 0 else
     if s=c then u else if s=11 then t else if s=15 then z else a),
   (fun s => if !post.testBit s then 0 else
     if s=c then r else if s=3 then y else if s=7 then e else b),
   pre,post⟩

end SmallBar

def tide12 : Pass false false :=
  SmallBar.make false false 13 4110 4097 4148 4110
    0x400040004000400040003f403f603f4040c040a040d0400040c03ff04020400
    0x101000001010000010100000c0c0000010100000101000001010000000000000000000000000000000000000c0c0c0c0d0d0c0c0d0d0c0c0d0d0c0c0000000000000000010101010101010100000000000000000c0c01010202010100000000010101010000000002020101000000000d0d010100000000020201010000000000000000000000000000000000000b0b00000101000000000000000000000000000100000001000000010000000c0000000100000001000000010000

set_option maxHeartbeats 4000000 in
def bar12 : CheckedPass false false := ⟨tide12,by decide +kernel⟩

def tide14 : Pass false true :=
  SmallBar.make false true 8 4106 4098 4124 4104
    0x400040004000400040003fa03fa03f904070406040703ff0408040004010400
    0x1010000000000000707000000000000010100000000000000000000000000000000000000000000070707070707070708080707070707070000000000000000010101010101010100000000000000000808010101010101000000000000000000000000010100000000000007070000000000000101000000000000000000000000000000000000000006060000000000000000000000000000000000000000000100000000000000070000000000000001000000000000

set_option maxHeartbeats 4000000 in
def bar14 : CheckedPass false true := ⟨tide14,by decide +kernel⟩

def tide21 : Pass true false :=
  SmallBar.make true false 13 4118 4098 4130 4106
    0x400040004000400040003f603f403f5040d040d040a0400040c040203ff0400
    0x10101010001010102020101000101010c0c0101000101010202010100010101000000000000000000000000000000000d0c0d0c0c0c0c0c0d0d0d0d0c0c0c0c0000000000000000010102020101020200000000000000000c0c02020101020200000000000000000000000000000000000000000b0b010100000000000000000000020100000101000002020000010100000d0d00000101000002020000010100010001000000010002000100000001000c0001000000010002000100000001

set_option maxHeartbeats 4000000 in
def bar21 : CheckedPass true false := ⟨tide21,by decide +kernel⟩

def tide24 : Pass true true :=
  SmallBar.make true true 101 4256 4148 4479 4160
    0x400040004000400040003bb03bb03ab04550455044003f00465041504000400
    0x10100000000000005555000000000000101000000000000000000000000000000000000000000000555555555555555565655555555555550000000000000000101010101010101000000000000000006565151510101010000000000000000000000000000000000000000040400000000000000000000000000000000000000000101000000000000055550000000000001515000000000000000000000000001000000000000000550000000000000010000000000000

set_option maxHeartbeats 4000000 in
def bar24 : CheckedPass true true := ⟨tide24,by decide +kernel⟩

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset

def tag (j : ℕ) : ℕ := panel.getD j 0

theorem tag_mem {j : ℕ} (hj : j < 4) : tag j ∈ panel := by
  rw [tag,List.getD_eq_getElem _ _ (show j < panel.length from hj)]
  exact List.getElem_mem _

theorem tag_of {p : ℕ} (hp : p ∈ panel) : ∃ j < 4, tag j = p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  exact ⟨j,hj,List.getD_eq_getElem _ _ hj⟩

def room (b : ℕ → ℕ) (y : ℕ) :=
  bits (panel.map fun p => if b p < y then 1 else 2) 1

theorem room_lt (b : ℕ → ℕ) (y : ℕ) : room b y < 2^4 := by
  unfold room
  convert bits_bound _ 1 using 2
  rw [List.length_map]
  rfl

theorem room_bit {j : ℕ} (hj : j < 4) (b : ℕ → ℕ) (y : ℕ) :
    (room b y).testBit j = true ↔ b (tag j) < y := by
  let f (p : ℕ) := if b p < y then 1 else 2
  have h : j < (panel.map f).length := by rw [List.length_map];exact hj
  change (bits (panel.map f) 1).testBit j = true ↔ _
  rw [Panel.read_bits _ _ _ h,List.getD_eq_getElem _ _ h,List.getElem_map,tag,
    List.getD_eq_getElem _ _ (show j < panel.length from hj)]
  unfold f
  split
  · simp [*]
  · simp [*]

theorem sub_bit {m s : ℕ} : sub m s = true ↔ ∀ j, m.testBit j → s.testBit j := by
  rw [sub,beq_iff_eq,Nat.and_comm,bits_sub]

theorem room_down (b : ℕ → ℕ) {y z : ℕ} (h : y ≤ z) : sub (room b y) (room b z) := by
  rw [sub_bit]
  intro j hj
  have hh := test_bounded (room_lt b y) hj
  exact (room_bit hh _ _).mpr (((room_bit hh _ _).mp hj).trans_le h)

theorem room_empty (b : ℕ → ℕ) : room b 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases he : (room b 0).testBit j
  · simp
  have hh := (room_bit (test_bounded (room_lt b 0) he) _ _).mp he
  omega

theorem space (b : ℕ → ℕ) (y : ℕ) :
    sub (marks y) (room b y) = true ↔ ∀ p ∈ panel, p ∣ y → b p < y := by
  rw [sub_bit]
  constructor
  · intro h p hp hd
    obtain ⟨j,hj,rfl⟩ := tag_of hp
    exact (room_bit hj _ _).mp (h j ((Panel.read_bits panel y j hj).mpr hd))
  intro h j hj
  have hi : j < 4 := test_bounded (bits_bound panel y) hj
  exact (room_bit hi _ _).mpr (h _ (tag_mem hi) ((Panel.read_bits panel y j hi).mp hj))

theorem empty_iff {y : ℕ} : marks y = 0 ↔ ∀ p ∈ panel, ¬ p ∣ y := by
  constructor
  · intro he p hp hd
    obtain ⟨j,hj,rfl⟩ := tag_of hp
    have ht : (marks y).testBit j := (Panel.read_bits panel y j hj).mpr hd
    simp [he] at ht
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  cases he : (marks y).testBit j
  · simp
  have hj : j < 4 := test_bounded (bits_bound panel y) he
  exact (h _ (tag_mem hj) ((Panel.read_bits panel y j hj).mp he)).elim

theorem start_upper (b : ℕ → ℕ) (y : ℕ) : sub (room b y) 15 := by
  exact (show ∀ s < 16, sub s 15 by decide) _ (room_lt _ _)

theorem stop_upper (b : ℕ → ℕ) {y : ℕ} (h : y ≤ b 13) : sub (room b y) 7 := by
  have he : (room b y).testBit 3 = false :=
    Bool.eq_false_iff.mpr fun e => h.not_gt ((room_bit (by decide : 3 < 4) _ _).mp e)
  exact (show ∀ s < 16, s.testBit 3 = false → sub s 7 by decide) _ (room_lt _ _) he

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset Pack

def bill (x : ℕ) (b : ℕ → ℕ) (late : Bool) (y : ℕ) := amount x late (room b y) (marks y)

theorem Track.payment {r : Track} {x X top : ℕ} (hp : r.pass x) (hf : fit x)
    (hX : ∀ p ∈ panel, p ∣ X) (hl : 106 ≤ X) (b : ℕ → ℕ)
    (ht : r.acceptsSet top) (hu : sub (room b X) top)
    (hg : ∀ y ≤ X, r.acceptsSet (room b y))
    (he : ∀ z < X, Eligible r.late (room b (X-z)) z) :
    (∑ z ∈ range X, bill x b r.late (X-z)) + 4096 ≤ (slot (r.table top) 0 : ℤ) := by
  let v (z : ℕ) := value (r.table (room b (X-z))) z
  have step (z : ℕ) (hz : z < X) : v (z+1) + bill x b r.late (X-z) ≤ v z := by
    obtain ⟨hm,hd⟩ := entry hp (hg (X-z) (by omega))
    have ht' := hd _ (hg (X-(z+1)) (by omega)) (room_down _ (by omega)) (z+1)
    have hp' := passing hf hm (he _ hz)
    rw [bill,marks_compl hX hz.le]
    exact le_trans (add_le_add_left ht' _) hp'
  have hsum (n : ℕ) (hn : n ≤ X) :
      (∑ z ∈ range n, bill x b r.late (X-z)) + v n ≤ v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have := step n hn
      specialize ih (by omega)
      omega
  have he' : 4096 ≤ v X := by
    rw [show v X = value (r.table 0) X by simp [v,room_empty]]
    exact bottom hp hl
  have he'' : v 0 ≤ (slot (r.table top) 0 : ℤ) := by
    have hh := (entry hp ht).2 _ (hg X le_rfl) hu 0
    simpa only [v,Nat.sub_zero,value,show atIndex 0 = 0 from rfl,digit_slot] using hh
  exact le_trans (add_le_add_right he' _) ((hsum X le_rfl).trans he'')

def headPrime (h : Bool) := tag (take h)

theorem lead (h : Bool) : headPrime h = if h then 7 else 5 := by cases h <;> rfl

theorem head_lt (h : Bool) : take h < 4 := by cases h <;> decide

theorem start_shape (h : Bool) (b : ℕ → ℕ) (y : ℕ)
    (he : b (headPrime h) = b 13) (hle : b (headPrime (!h)) ≤ b 13) :
    startCond h (room b y) := by
  have hh : (room b y).testBit (take h) = (room b y).testBit 3 := by
    apply Bool.eq_iff_iff.mpr
    rw [room_bit (head_lt _),room_bit (by decide : 3 < 4)]
    change b (headPrime h) < y ↔ b 13 < y
    rw [he]
  rw [startCond,hh,beq_self_eq_true,Bool.true_and,Bool.or_eq_true]
  cases hc : (room b y).testBit 3
  · exact .inl rfl
  have hu : b 13 < y := (room_bit (by decide : 3 < 4) _ _).mp hc
  exact .inr ((room_bit (head_lt _) _ _).mpr (hle.trans_lt hu))

theorem end_shape (h q : Bool) (b : ℕ → ℕ) {y : ℕ} (hy : y ≤ b 13)
    (hq : if q then b (headPrime (!h)) ≤ b 11 else b 11 ≤ b (headPrime (!h))) :
    endCond h q (room b y) := by
  have he : (room b y).testBit 3 = false :=
    Bool.eq_false_iff.mpr fun e => hy.not_gt ((room_bit (by decide : 3 < 4) _ _).mp e)
  have hv : (room b y).testBit 2 = true ↔ b 11 < y := room_bit (by decide : 2 < 4) b y
  have ht : (room b y).testBit (take (!h)) = true ↔ b (headPrime (!h)) < y := room_bit (head_lt _) b y
  rw [endCond,he,Bool.not_false,Bool.true_and]
  cases q <;> simp at hq
  · cases h' : (room b y).testBit (take (!h))
    · rfl
    exact hv.mpr (hq.trans_lt (ht.mp h'))
  cases h' : (room b y).testBit 2
  · rfl
  exact ht.mpr (hq.trans_lt (hv.mp h'))

theorem early_room {b : ℕ → ℕ} {y : ℕ} (h5 : b 5 < y) (h7 : b 7 < y) :
    sub 3 (room b y) := by
  rw [sub_bit]
  intro j hj
  have ht := test_bounded (by decide : 3 < 2^2) hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact (room_bit (by decide : 0 < 4) _ _).mpr h5
  exact (room_bit (by decide : 1 < 4) _ _).mpr h7

theorem upper_order (h q : Bool) : startCond h 15 ∧ endCond h q 7 := by
  cases h <;> cases q <;> decide

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset

def certificate (h q : Bool) : CheckedPass h q :=
  match h,q with
  | false,false => bar12
  | false,true => bar14
  | true,false => bar21
  | true,true => bar24

def total (x X : ℕ) (b c : ℕ → ℕ) (z : ℕ) :=
  bill x b false (X-z) + bill x c true (X-z)

theorem upper {h q : Bool} {a : Pass h q} (ha : a.check) {X : ℕ} (hd : ∀ p ∈ panel, p ∣ X)
    (b c : ℕ → ℕ) (ho : b (headPrime h) = b 13) (ho' : b (headPrime (!h)) ≤ b 13)
    (hc : c 13 = X) (hq : if q then c (headPrime (!h)) ≤ c 11 else c 11 ≤ c (headPrime (!h)))
    (h5 : c 5 + 106 ≤ X) (h7 : c 7 + 106 ≤ X) :
    (∑ z ∈ range X, total a.x X b c z) + a.maxV < 0 := by
  simp only [Pass.check,Bool.and_eq_true,Nat.blt_eq] at ha
  obtain ⟨⟨⟨⟨⟨hf,_⟩,hs⟩,hu⟩,hv⟩,hh⟩ := ha
  have st (s : ℕ) (hs' : s < 16) :
      (startCond h s → a.start.acceptsSet s) ∧ (endCond h q s → a.stop.acceptsSet s) := by
    have he := everyN_iff.mp hs _ hs'
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    exact ⟨fun h' => ⟨hs',he.1.trans h'⟩,fun h' => ⟨hs',he.2.trans h'⟩⟩
  have h₁ : ∀ y ≤ X, a.start.acceptsSet (room b y) := fun y _ =>
    (st _ (room_lt _ _)).1 (start_shape _ _ _ ho ho')
  have h₂ : ∀ y ≤ X, a.stop.acceptsSet (room c y) := fun y hy =>
    (st _ (room_lt _ _)).2 (end_shape _ _ _ (hy.trans hc.ge) hq)
  have hl : 106 ≤ X := by omega
  obtain ⟨hp,hp'⟩ := upper_order h q
  have u := Track.payment hu hf hd hl b ((st 15 (by decide)).1 hp) (start_upper _ _) h₁
    (fun _ _ => Or.inl rfl)
  have hc' : ∀ z < X, Eligible true (room c (X-z)) z := by
    intro z hz
    rcases lt_or_ge z 106 with he|he
    · exact Or.inl (early_room (by omega : c 5 < X-z) (by omega : c 7 < X-z))
    exact Or.inr he
  have v := Track.payment hv hf hd hl c ((st 7 (by decide)).2 hp')
    (stop_upper _ hc.ge) h₂ hc'
  change (∑ z ∈ range X, bill a.x b false (X-z)) + 4096 ≤ (slot (a.before 15) 0 : ℤ) at u
  change (∑ z ∈ range X, bill a.x c true (X-z)) + 4096 ≤ (slot (a.after 7) 0 : ℤ) at v
  rw [show (fun z => total a.x X b c z) = (fun z =>
    bill a.x b false (X-z) + bill a.x c true (X-z)) by rfl,sum_add_distrib]
  omega

theorem lower {h q : Bool} {a : Pass h q} (ha : a.check) {m n : ℕ} (hm : m ≤ n)
    (ho : ∀ i ∈ Ico m n, pick i ≠ 2 ∧ field.mask (nextVal i) &&& ban (field.index i) = 0) :
    0 ≤ (∑ i ∈ Ico m n, score a.x (marks (nextVal i))) + a.maxV := by
  have hh : a.chart := by
    simp only [Pass.check,Bool.and_eq_true] at ha
    exact ha.1.1.1.1.2
  let v (i : ℕ) : ℤ := a.V (field.index i) (field.low (last i))
  have h' : (∑ i ∈ Ico m n, (v (i+1)-v i)) ≤
      ∑ i ∈ Ico m n, score a.x (marks (nextVal i)) := by
    refine sum_le_sum fun i hi => ?_
    have e : v (i+1) ≤ v i + score a.x (marks (nextVal i)) :=
      Pass.transfer hh (ho i hi).1 (ho i hi).2
    omega
  rw [sum_Ico_sub v hm] at h'
  have ht : 0 ≤ v n := Int.natCast_nonneg _
  have hs : v m ≤ a.maxV := Int.ofNat_le.mpr (Pass.bounded hh (field.index_le m) (field.low_lt _))
  omega

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset OMA.S_oeis_a363594

theorem is_prime {p : ℕ} (hp : p ∈ panel) : p.Prime := by
  simp [panel] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

structure ValidCut (m : ℕ) (b : ℕ → ℕ) : Prop where
  covers : ∀ p ∈ panel, ∀ y : ℕ, 0 < y → p ∣ y → y ≤ b p → y ∈ st m
  cap_le : ∀ p ∈ panel, cap m p ≤ b p
  remote : ∀ p ∈ panel, ∀ q ∉ panel, cap m q ≤ b p

theorem ValidCut.missing {m y : ℕ} {b : ℕ → ℕ} (h : ValidCut m b)
    (hy : 0 < y) (hm : marks y ≠ 0) :
    sub (marks y) (room b y) = true ↔ y ∉ st m := by
  rw [space]
  have hh : ∃ p ∈ panel, p ∣ y := by
    by_contra! he
    exact hm (empty_iff.mpr he)
  obtain ⟨p,hp,hd⟩ := hh
  refine ⟨fun hv ht => ?_,?_⟩
  · rcases (compressed _ _).mp ht with rfl|⟨_,q,_,hq,h'⟩
    · exact (is_prime hp).not_dvd_one hd
    by_cases e : q ∈ panel
    · exact (hv q e hq).not_ge (h'.trans (h.cap_le _ e))
    exact (hv p hp hd).not_ge (h'.trans (h.remote p hp q e))
  intro hv r hr hr'
  exact lt_of_not_ge fun he => hv (h.covers r hr y hy hr' he)

theorem weight_eq {m n y x : ℕ} {b c : ℕ → ℕ} (h : ValidCut m b) (h' : ValidCut n c)
    (hm : m ≤ n) (hy : 0 < y) (hz : score x 0 = 0) :
    bill x b false y + bill x c true y =
      if y ∈ hist n ∧ y ∉ hist m then score x (marks y) else 0 := by
  by_cases he : marks y = 0
  · simp [bill,amount,he,hz]
  have h₁ := h.missing hy he
  have h₂ := h'.missing hy he
  simp only [bill,amount,h₁,h₂,hist_mem,Bool.false_eq_true,if_false,if_true]
  by_cases ht : y ∈ st m
  · simp [ht,mono hm ht]
  by_cases hu : y ∈ st n <;> simp [ht,hu]

theorem alt_hist {m n y : ℕ} :
    y ∈ hist n ∧ y ∉ hist m ↔ ∃ i ∈ Ico m n, y = nextVal i := by
  constructor
  · rintro ⟨hy,hn⟩
    rcases hist_form.mp hy with rfl|rfl|⟨i,hi,rfl⟩
    · exact (hn (hist_form.mpr (.inl rfl))).elim
    · exact (hn (hist_form.mpr (.inr (.inl rfl)))).elim
    exact ⟨i,mem_Ico.mpr ⟨le_of_not_gt (fun hu => hn
      (hist_form.mpr (.inr (.inr ⟨i,hu,rfl⟩)))),hi⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨hu,hv⟩ := mem_Ico.mp hi
  exact ⟨hist_form.mpr (.inr (.inr ⟨i,hv,rfl⟩)),
    fun h' => (spec i).2.2 (mono hu (hist_mem.mp h'))⟩

theorem bill_sum {m n x X : ℕ} {b c : ℕ → ℕ} (h : ValidCut m b) (h' : ValidCut n c)
    (hm : m ≤ n) (hz : score x 0 = 0) (ht : ∀ i ∈ Ico m n, nextVal i ≤ X) :
    (∑ z ∈ range X, total x X b c z) = ∑ i ∈ Ico m n, score x (marks (nextVal i)) := by
  let f (i : ℕ) := X-nextVal i
  have hi : Set.InjOn f (Ico m n) := by
    intro i h1 j h2 e
    have := ht i h1
    have := ht j h2
    unfold f at e
    exact next_inj (by omega)
  have hs : (Ico m n).image f ⊆ range X := by
    intro z h0
    obtain ⟨i,h1,rfl⟩ := mem_image.mp h0
    have := (spec i).1
    have := ht i h1
    exact mem_range.mpr (by unfold f;omega)
  have he : ∀ z ∈ range X, z ∉ (Ico m n).image f → total x X b c z = 0 := by
    intro z hz' hn
    have hl := mem_range.mp hz'
    rw [total,weight_eq h h' hm (by omega) hz,if_neg]
    intro hw
    obtain ⟨i,h1,h2⟩ := alt_hist.mp hw
    exact hn (mem_image.mpr ⟨i,h1,by unfold f;omega⟩)
  rw [← sum_subset hs he,sum_image hi]
  refine sum_congr rfl fun i h1 => ?_
  have e : X - f i = nextVal i := by
    have := ht i h1
    unfold f
    omega
  rw [total,e,weight_eq h h' hm (spec i).1 hz,if_pos (alt_hist.mpr ⟨i,h1,rfl⟩)]

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset

noncomputable def Edge (n : ℕ) := max (cap n 5) (cap n 7)

def Far (m n : ℕ) :=
  ∀ p ∈ panel, ∀ q ∉ panel, cap n q ≤ cap m p

theorem Far.restrict {m n r s : ℕ} (h : Far m n) (hr : m ≤ r) (hs : s ≤ n) :
    Far r s := fun p hp q hq => (cap_mono hs _).trans ((h p hp q hq).trans (cap_mono hr _))

theorem Far.self {m n : ℕ} (h : Far m n) (hm : m ≤ n) : ValidCut n (cap n) := by
  refine ⟨fun p hp y hy hd hv => band n p y (is_prime hp) hy hd hv,fun _ _ => le_rfl,?_⟩
  exact h.restrict hm le_rfl

theorem Far.none {m n j : ℕ} (h : Far m n) (hj : j ∈ Ico m n)
    (hp : pick j ∉ panel) : marks (nextVal j) = 0 := by
  apply empty_iff.mpr
  intro p hm
  exact avoid_hit hj (is_prime hm) (h p hm _ hp)

structure Sprint (m i : ℕ) : Prop where
  le : m ≤ i
  full : ∀ p ∈ panel, p ∣ nextVal i
  owner : pick i = 13
  far : Far m (i+1)
  evenless : ∀ j ∈ Ico m (i+1), pick j ≠ 2
  starts : cap m 13 ≤ Edge m
  ahead : ∀ j ∈ Ico m (i+1), Edge (j+1) < cap (j+1) 13

noncomputable def baseCut (m p : ℕ) := if p=13 then Edge m else cap m p

theorem first_step {m i : ℕ} (h : Sprint m i) :
    pick m = 13 ∧ Edge m < nextVal m := by
  have hh := h.ahead m (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le h.le⟩)
  have hu := h.starts
  have he : Edge m ≤ Edge (m+1) := max_le_max (cap_step m 5) (cap_step m 7)
  rw [cap] at hh
  split at hh
  · exact ⟨Eq.symm (by assumption),he.trans_lt hh⟩
  omega

theorem base_good {m i : ℕ} (h : Sprint m i) : ValidCut m (baseCut m) := by
  have he (p : ℕ) : cap m p ≤ baseCut m p := by
    by_cases hp : p = 13
    · subst p
      exact h.starts
    rw [baseCut,if_neg hp]
  refine ⟨?_,fun p _ => he p,fun p hp q hq =>
    (h.far.restrict (r:=m) (s:=m) le_rfl (Nat.le_succ_of_le h.le) p hp q hq).trans (he p)⟩
  intro p hp y hy hd hl
  by_cases ht : p=13
  · subst p
    obtain ⟨ho,hu⟩ := first_step h
    exact pref _ _ hy (ho.symm ▸ hd) (hl.trans_lt hu)
  rw [baseCut,if_neg ht] at hl
  exact band _ _ _ (is_prime hp) hy hd hl

theorem Sprint.le_X {m i : ℕ} (h : Sprint m i) (j : ℕ) (hj : j ∈ Ico m (i+1)) :
    nextVal j ≤ nextVal i := by
  have hp : ∀ p ∈ panel, cap i p < nextVal i := by
    intro p hp
    exact lt_of_not_ge fun he => (spec i).2.2
      (band _ _ _ (is_prime hp) (spec i).1 (h.full p hp) he)
  by_cases ht : pick j ∈ panel
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (mem_Ico.mp hj).2) with hl|rfl
    · exact (cap_seen hl).trans (hp _ ht).le
    exact le_rfl
  have hm : 13 ∈ panel := by simp [panel]
  exact (cap_seen (mem_Ico.mp hj).2).trans ((h.far _ hm _ ht).trans
    ((cap_mono h.le _).trans (hp _ hm).le))

theorem Sprint.noThirteen {m i j : ℕ} (h : Sprint m i) (hj : j ∈ Ico m (i+1))
    (he : pick j = 5 ∨ pick j = 7) : ¬ 13 ∣ nextVal j := by
  have hh := h.ahead j hj
  have hl : nextVal j ≤ Edge (j+1) := by
    have hh' := cap_seen (Nat.lt_succ_self j)
    unfold Edge
    rcases he with h5|h7
    · rw [h5] at hh';exact hh'.trans (le_max_left _ _)
    rw [h7] at hh';exact hh'.trans (le_max_right _ _)
  rw [cap,if_neg (by omega : 13 ≠ pick j)] at hh
  exact fun hd => (spec j).2.2 (band _ _ _ (by decide : Nat.Prime 13)
    (spec j).1 hd (hl.trans hh.le))

theorem Sprint.allowed {m i : ℕ} (h : Sprint m i) (j : ℕ) (hj : j ∈ Ico m (i+1)) :
    pick j ≠ 2 ∧ field.mask (nextVal j) &&& ban (field.index j) = 0 := by
  have hh := h.evenless j hj
  refine ⟨hh,?_⟩
  by_cases hp : pick j ∈ panel
  · have hx : field.index j = 1 ∨ field.index j = 2 ∨ field.index j = 3 ∨ field.index j = 4 := by
      simp [panel] at hp
      rcases hp with hp|hp|hp|hp
      · exact .inl ((Panel.chosen_iff field_good (by decide : 1 < field.k) hh).mp hp)
      · exact .inr (.inl ((Panel.chosen_iff field_good (by decide : 2 < field.k) hh).mp hp))
      · exact .inr (.inr (.inl ((Panel.chosen_iff field_good (by decide : 3 < field.k) hh).mp hp)))
      exact .inr (.inr (.inr ((Panel.chosen_iff field_good (by decide : 4 < field.k) hh).mp hp)))
    by_cases hh' : field.index j = 1 ∨ field.index j = 2
    · have hz := h.noThirteen hj (hh'.imp
        (fun e => (Panel.chosen_iff field_good (by decide : 1 < field.k) hh).mpr e)
        (fun e => (Panel.chosen_iff field_good (by decide : 2 < field.k) hh).mpr e))
      have he := Bool.eq_false_iff.mpr fun e => hz ((field.read (nextVal j) (by decide : 4 < field.n)).mp e)
      rw [ban,if_neg (by omega : ¬(field.index j=0 ∨ field.index j=5)),if_pos hh']
      exact (show ∀ b : ℕ, b < 32 → b.testBit 4 = false → b &&& 16 = 0 by decide)
        _ (field.bound _) he
    rw [ban,if_neg (by omega : ¬(field.index j=0 ∨ field.index j=5)),if_neg hh',Nat.and_zero]
  have ha : field.mask (nextVal j) / 2 = 0 := (bits_div 3 _ panel).trans (h.far.none hj hp)
  have ht : field.index j ≤ 5 := field.index_le j
  exact (show ∀ b < 2, ∀ s < 6, b &&& ban s = 0 by decide) _ (by omega) _ (by omega)

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff

theorem take_head (m : ℕ) :
    ∃ h, baseCut m (headPrime h) = baseCut m 13 ∧ baseCut m (headPrime (!h)) ≤ baseCut m 13 := by
  rcases le_total (cap m 5) (cap m 7) with h|h
  · exact ⟨true,(max_eq_right h).symm,le_max_left _ _⟩
  exact ⟨false,(max_eq_left h).symm,le_max_right _ _⟩

theorem take_win (h : Bool) (c : ℕ → ℕ) :
    ∃ q : Bool, if q then c (headPrime (!h)) ≤ c 11 else c 11 ≤ c (headPrime (!h)) := by
  rcases le_total (c 11) (c (headPrime (!h))) with h'|h'
  · exact ⟨false,h'⟩
  exact ⟨true,h'⟩

theorem blank (h q : Bool) : score (certificate h q).a.x 0 = 0 := by
  cases h <;> cases q <;> decide +kernel

/-- If 13 stays ahead of both 5 and 7 after first passing them, the
    first two cutoffs cannot both lag the ending common multiple by 106. -/
theorem close {m i : ℕ} (h : Sprint m i) : nextVal i ≤ Edge i + 105 := by
  have hc : cap (i+1) 13 = nextVal i := by rw [cap,if_pos h.owner.symm]
  have h5 : cap (i+1) 5 = cap i 5 := by rw [cap,h.owner,if_neg (by decide : 5 ≠ 13)]
  have h7 : cap (i+1) 7 = cap i 7 := by rw [cap,h.owner,if_neg (by decide : 7 ≠ 13)]
  have hm := Nat.le_succ_of_le h.le
  obtain ⟨g,hg,hr⟩ := take_head m
  obtain ⟨q,hq⟩ := take_win g (cap (i+1))
  let a := (certificate g q).a
  have ha : a.check := (certificate g q).valid
  by_contra! he
  unfold Edge at he
  have hu := upper ha h.full _ _ hg hr hc hq (by omega) (by omega)
  rw [bill_sum (base_good h) (h.far.self hm) hm (blank g q) h.le_X] at hu
  exact (lower ha hm h.allowed).not_gt hu

end PrimeTrack.Runoff

namespace PrimeTrack.Runoff
open Finset

theorem hit_peak {m n X : ℕ} (h : Far m n) (hx : peak m < X)
    (hd : ∀ p ∈ panel, p ∣ X) {r : ℕ} (hr : r ≤ n) (he : X ≤ peak r) :
    X ∈ hist r := by
  obtain ⟨p,hp,hc,_⟩ := peak_selector r
  have ht : p ∈ panel := by
    by_contra hn
    have hh := h.restrict le_rfl hr 13 (by decide) _ hn
    have := cap_le_peak m 13
    omega
  exact hist_mem.mpr (band r p X (active_prime hp) (by omega) (hd p ht) (he.trans hc.ge))

theorem hit_lift {m n i X : ℕ} (h : Far m n) (hx : peak m < X)
    (hd : ∀ p ∈ panel, p ∣ X) (hi : i < n) (he : X = nextVal i) :
    peak (i+1) ≤ X := by
  have hu : peak i < X := lt_of_not_ge fun e =>
    (spec i).2.2 (he ▸ hist_mem.mp (hit_peak h hx hd hi.le e))
  have hh := peak_mem (i+1)
  rw [hist_step,mem_insert] at hh
  rcases hh with hh|hh
  · exact (hh.trans he.symm).le
  exact (hist_le hh).trans hu.le

theorem past_pick {i j : ℕ} (h : nextVal j < nextVal i) (he : pick i ∣ nextVal j) : j < i := by
  by_contra! hh
  exact (spec j).2.2 (mono hh (pref _ _ (spec j).1 he h))

theorem last_pass {m j i n : ℕ} (h : Far m n) (hm : m ≤ j) (hi : i < n)
    (hh : pick i = 13) (hd : ∀ p ∈ panel, p ∣ nextVal i)
    (hp : pick j = 5 ∨ pick j = 7) (hv : 13 ∣ nextVal j)
    (hy : nextVal j < nextVal i) (hc : ∀ r, j < r → r ≤ i → pick r ≠ 2) :
    nextVal i ≤ Edge i + 105 := by
  have hj := past_pick hy (hh.symm ▸ hv)
  have he : cap (j+1) 13 ≤ Edge (j+1) := by
    rw [cap,if_neg (by omega : 13 ≠ pick j)]
    have ht : nextVal j ≤ cap (j+1) (pick j) := cap_seen (Nat.lt_succ_self j)
    have hu : cap j 13 < nextVal j := lt_of_not_ge fun hl =>
      (spec j).2.2 (band _ _ _ (by decide : Nat.Prime 13) (spec j).1 hv hl)
    unfold Edge
    rcases hp with hp|hp <;> rw [hp] at ht <;> omega
  let s := (Icc (j+1) i).filter fun r => cap r 13 ≤ Edge r
  have hs : s.Nonempty := ⟨j+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hj⟩,he⟩⟩
  obtain ⟨ha,ht⟩ := mem_filter.mp (max'_mem s hs)
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  by_cases hz : Edge i < nextVal i
  · refine close (m:=s.max' hs) ⟨hu,hd,hh,h.restrict (by omega) hi,
      (fun r hr => hc r (hl.trans (mem_Ico.mp hr).1) (Nat.le_of_lt_succ (mem_Ico.mp hr).2)),ht,?_⟩
    intro r hr
    obtain ⟨hl',hu'⟩ := mem_Ico.mp hr
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu') with hr'|rfl
    · by_contra! e
      have h' : r+1 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hr'⟩,e⟩
      exact (Nat.lt_succ_of_le hl').not_ge (le_max' _ _ h')
    have h1 : Edge (r+1) = Edge r := by
      unfold Edge
      rw [cap,cap,hh,if_neg (by decide : 5 ≠ 13),if_neg (by decide : 7 ≠ 13)]
    rwa [h1,cap,if_pos hh.symm]
  omega

end PrimeTrack.Runoff

/- Propagation to products of primes -/

namespace PrimeTrack.Phase
open Finset

theorem carry {p d : ℕ} (hp : p.Prime) (h : ∀ q < p, Nat.Prime q → q ∣ d)
    (i : ℕ) : byHit d (i+1) ≤
    byHit p i + byHit p (i+1) + byHit p (i+1+1) := by
  have he (hd : d ∣ nextVal (i+1)) (h₁ : ¬p ∣ nextVal i)
      (h₂ : ¬p ∣ nextVal (i+1)) (h₃ : ¬p ∣ nextVal (i+1+1)) :
      False := by
    rcases lt_trichotomy (pick (i+1+1)) p with hq|hq|hq
    · have hl := dvd_trans (h _ hq (pick_spec _).1) hd
      apply (pick_spec (i+1+1)).2
      rw [last_step]
      exact dvd_mul_of_dvd_right hl _
    · exact h₃ (hq ▸ (spec (i+1+1)).2.1)
    have hh := covered _ _ hp hq
    rw [back_step,last_step,last_step,hp.dvd_mul] at hh
    exact hh.elim h₁ h₂
  simp only [byHit,byDiv]
  split_ifs <;> first | omega | exact (he (by assumption) (by assumption)
    (by assumption) (by assumption)).elim

theorem h01 (d i : ℕ) : 0 ≤ byHit d i ∧ byHit d i ≤ 1 := by
  unfold byHit byDiv
  split <;> omega

noncomputable def marks (w : Phase) (p : ℕ) : ℤ := (hits w.x p : ℤ) - hits w.y p

theorem growth_mul (w : Phase) (d : ℕ) : w.growth d = d * w.marks d := by
  simp only [growth,marks,weight,Int.natCast_mul,mul_sub]

theorem tally_add (w : Phase) (f g : ℕ → ℤ) :
    w.tally (fun i => f i + g i) = w.tally f + w.tally g := sum_add_distrib

namespace Regular
variable {w : Phase} (h : w.Regular)
include h

theorem shift (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    w.tally (fun i => f (i+1)) ≤ w.tally f+1 ∧
    w.tally f ≤ w.tally (fun i => f (i+1))+1 := by
  have he : w.tally (fun i => f (i+1))-w.tally f = f w.x - f w.y := by
    unfold tally
    rw [←sum_sub_distrib,sum_Ico_sub _ h.lt.le]
  have := hf w.x
  have := hf w.y
  omega

theorem hit (d : ℕ) : w.tally (byHit d) = w.marks d := by
  rw [tally,sum_Ico_eq_sub _ h.lt.le,sum_hits,sum_hits,sub_sub_sub_cancel_right]
  rfl

theorem carry_num {p d : ℕ} (hp : p.Prime) (hl : ∀ q < p, Nat.Prime q → q ∣ d) :
    w.growth d ≤ (d:ℤ)*(3*w.growth p + 4) := by
  have hx : w.tally (fun i => byHit d (i+1)) ≤ w.tally (fun i =>
      byHit p i + byHit p (i+1) + byHit p (i+1+1)) :=
    sum_le_sum (fun i _ => carry hp hl i)
  rw [tally_add, tally_add] at hx
  have hv : w.marks d ≤ 3 * w.marks p + 4 := by
    have := h.shift _ (h01 d)
    have := h.shift _ (h01 p)
    have := h.shift (fun i => byHit p (i+1)) (fun i => h01 p (i+1))
    rw [← h.hit,← h.hit]
    omega
  have hn : 0 ≤ w.marks p := sub_nonneg.mpr (Int.ofNat_le.mpr ((hits_gradual p).delta h.lt.le).1)
  have he : w.marks p ≤ (p:ℤ)*w.marks p := le_mul_of_one_le_left hn
    (by exact_mod_cast hp.one_lt.le)
  rw [growth_mul,growth_mul]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg d)

theorem extend {p q d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    (hu : p*d ≤ 4096) (hqd : q ∣ d) (hr : 1 < d) (hc : cap w.y p ≤ cap w.y q) :
    w.growth d ≤ w.growth (p*d) + 12288*(w.A:ℤ) := by
  have hx := lift_weight (n:=w.x) hp hd
  have hy := cut_lift hp hd hqd hr le_rfl hc
  have he : d ≤ 4096 := (Nat.le_mul_of_pos_left d hp.pos).trans hu
  have hw : d ≤ 4096*w.A := he.trans (Nat.le_mul_of_pos_right _ h.pos)
  rw [mul_add,mul_one,← mul_assoc,mul_comm d p] at hx
  rw [←mul_assoc,mul_comm d p] at hy
  have := Nat.mul_le_mul hu (h.err_le le_rfl)
  have := Nat.mul_le_mul hu (h.err_le h.lt.le)
  unfold growth
  omega

theorem adjoin {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (hn : q ∉ s)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ cap w.y p ≤ cap w.y q)
    (hu : (∏ p ∈ s,p)*q ≤ 4096) :
    w.growth q ≤ w.growth ((∏ p ∈ s,p)*q) + (s.card:ℤ)*(12288*w.A) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s he ih =>
    have hs (r : ℕ) (hr : r ∈ s) := hp r (mem_insert_of_mem hr)
    obtain ⟨pp,hc⟩ := hp p (mem_insert_self _ _)
    obtain ⟨hne,hq'⟩ := not_or.mp (mt mem_insert.mpr hn)
    let D := ∏ r ∈ s,r
    have hd : 0 < D := prod_pos fun r hr => (hs _ hr).1.pos
    have hnd : ¬ p ∣ D*q := by
      intro hh
      rcases pp.dvd_mul.mp hh with hh|hh
      · obtain ⟨r,hr,hr'⟩ := (pp.prime.dvd_finsetProd_iff (fun r => r)).mp hh
        exact he (((Nat.prime_dvd_prime_iff_eq pp (hs _ hr).1).mp hr').symm ▸ hr)
      exact hne ((Nat.prime_dvd_prime_iff_eq pp hq).mp hh).symm
    rw [prod_insert he,mul_assoc] at hu ⊢
    have hd' : D*q ≤ 4096 := (Nat.le_mul_of_pos_left _ pp.pos).trans hu
    have ht := h.extend pp hnd hu (dvd_mul_left q D)
      (hq.one_lt.trans_le (Nat.le_mul_of_pos_left _ hd)) hc
    have hz := ih hq' hs hd'
    rw [card_insert_of_notMem he,Int.natCast_add,Int.natCast_one,add_mul,one_mul]
    dsimp [D] at ht
    omega

theorem advance_set {p : ℕ} (pp : p.Prime) (s : Finset ℕ) (hs : s.Nonempty)
    (hp : ∀ q ∈ s, Nat.Prime q)
    (hl : ∀ q < p, Nat.Prime q → q ∈ s) (hu : (∏ r ∈ s,r) ≤ 4096) (hc : s.card ≤ 5) :
    ∃ q ∈ s, w.growth q ≤ (↑(∏ r ∈ s,r):ℤ)*(3*w.growth p+4) + 61440*w.A := by
  obtain ⟨q,hq,he⟩ := s.exists_max_image (cap w.y) hs
  have ha := h.adjoin (hp q hq) (s.erase q) (notMem_erase _ _)
    (fun r hr => ⟨hp _ (mem_of_mem_erase hr),he _ (mem_of_mem_erase hr)⟩)
    (by rw [prod_erase_mul _ _ hq];exact hu)
  rw [prod_erase_mul _ _ hq] at ha
  have ht := h.carry_num (d:=∏ r ∈ s,r) pp
    (fun p h hp => dvd_prod_of_mem id (hl p h hp))
  have hb := mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (card_erase_le.trans hc : (s.erase q).card ≤ 5)) (by positivity : 0 ≤ (12288:ℤ)*w.A)
  exact ⟨q,hq,by omega⟩

end Regular
end PrimeTrack.Phase

/- Finding a primorial multiple inside the interval -/

namespace PrimeTrack.Phase.Regular
open Finset
variable {w : Phase} (h : w.Regular)
include h

/-- Lower bounds for progression counts on the selected interval. -/
theorem ascent {p : ℕ} (hp : p.Prime) (hl : p ≤ 13) :
    (w.span:ℤ) ≤ 2^44*w.growth p := by
  have hs := h.size
  have ho := h.pos
  have v2 : (w.span:ℤ) ≤ 2*w.growth 2 := by
    have hx := (prime_bias Nat.prime_two w.x).1
    have hy := (prime_bias Nat.prime_two w.y).2
    have := h.err_le le_rfl
    have := h.err_le h.lt.le
    have := (h.late_bound le_rfl h.lt.le).rare
    have he : w.y+w.span=w.x := Nat.add_sub_of_le h.lt.le
    unfold growth weight
    omega
  have v3 : (w.span:ℤ) ≤ 2^5*w.growth 3 := by
    obtain ⟨q,hq,he⟩ := h.advance_set (by decide : Nat.Prime 3) {2}
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (∏ r ∈ ({2} : Finset ℕ),r) = 2 by decide] at he
    simp only [mem_singleton] at hq
    rcases hq with rfl
    omega
  have v5 : (w.span:ℤ) ≤ 2^10*w.growth 5 := by
    obtain ⟨q,hq,he⟩ := h.advance_set (by decide : Nat.Prime 5) {2,3}
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (∏ r ∈ ({2,3} : Finset ℕ),r) = 6 by decide] at he
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> omega
  have v7 : (w.span:ℤ) ≤ 2^18*w.growth 7 := by
    obtain ⟨q,hq,he⟩ := h.advance_set (by decide : Nat.Prime 7) {2,3,5}
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (∏ r ∈ ({2,3,5} : Finset ℕ),r) = 30 by decide] at he
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> omega
  have v11 : (w.span:ℤ) ≤ 2^29*w.growth 11 := by
    obtain ⟨q,hq,he⟩ := h.advance_set (by decide : Nat.Prime 11) {2,3,5,7}
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (∏ r ∈ ({2,3,5,7} : Finset ℕ),r) = 210 by decide] at he
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> omega
  have v13 : (w.span:ℤ) ≤ 2^44*w.growth 13 := by
    obtain ⟨q,hq,he⟩ := h.advance_set (by decide : Nat.Prime 13) {2,3,5,7,11}
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show (∏ r ∈ ({2,3,5,7,11} : Finset ℕ),r) = 2310 by decide] at he
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> omega
  have hh : ∀ p < 14, Nat.Prime p → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by decide
  rcases hh _ (Nat.lt_succ_of_le hl) hp with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem owner {s : Finset ℕ} (hs : w.Priority s)
    {n p : ℕ} (hn : n ≤ w.x) (he : cap n p = peak n) (hm : w.y ≤ n) : p ∈ s := by
  obtain ⟨q,hq⟩ := hs.1
  have hu := cap_mono hn p
  have hh := peak_two n
  by_contra hp
  have ht := Phase.isolate h hs q hq p (cap_live (by omega)) hp
  have := cap_le_peak w.y q
  have := peak_mono hm
  omega

theorem peak_gain {s : Finset ℕ} (hs : w.Priority s) :
    (w.span:ℤ) ≤ 2^44*((peak (w.x-257):ℤ) - peak w.y + 3341) := by
  obtain ⟨p,hp,hc,he⟩ := peak_selector w.y
  have hl := (hs.2 _ (h.owner hs h.lt.le hc le_rfl)).1
  have ha := h.ascent (active_prime hp) hl
  have hb := (rise (p:=p) (by omega) (Nat.sub_le w.x 257)).2.1
  have hv := Nat.mul_le_mul hl (show w.x-(w.x-257) ≤ 257 by omega)
  have := weight_le_peak (w.x-257) p
  unfold growth at ha
  omega

theorem reset {s : Finset ℕ} (hs : w.Priority s) {Y : ℕ}
    (h₁ : peak w.y ≤ Y) (h₂ : Y+base 130 ≤ peak (w.x-257)) :
    ∃ i, w.y ≤ i ∧ i+257 < w.x ∧ base 130 ∣ nextVal i ∧ Y < nextVal i := by
  let d := base 130
  let X := d*(Y/d+1)
  have hd : 0 < d := base_pos _
  have hz : Y < X ∧ X ≤ Y+d := by
    have := Nat.mod_lt Y hd
    have := Nat.div_add_mod Y d
    unfold X
    rw [Nat.mul_succ]
    omega
  have hh : X ≤ peak (w.x-257) := hz.2.trans h₂
  have hu := peak_two w.y
  have ho := h.size
  have hv := h.pos
  have ht : w.y ≤ w.x-257 := by unfold span at ho; omega
  obtain ⟨p,hp,hc,_⟩ := peak_selector (w.x-257)
  have hm := (hs.2 _ (h.owner hs (Nat.sub_le _ _) hc ht)).1
  have hk : base 130 ∣ X := dvd_mul_right d _
  have hx : p ∣ X := dvd_trans (low_divides (active_prime hp) (by omega : p ≤ 130)) hk
  have he := hist_mem.mpr (band (w.x-257) p X (active_prime hp) (by omega) hx (hh.trans hc.ge))
  obtain ⟨i,hi,hi'⟩ := ((hist_form.mp he).resolve_left (by omega)).resolve_left (by omega)
  have hj : w.y ≤ i := by
    by_contra! hj
    have := hist_le (hist_form.mpr (.inr (.inr ⟨i,hj,hi'⟩)))
    omega
  exact ⟨i,hj,by omega,hi' ▸ hk,by omega⟩

theorem ordinary {s : Finset ℕ} (hs : w.Priority s) :
    ∃ i, w.y ≤ i ∧ i+257 < w.x ∧ base 130 ∣ nextVal i := by
  have ha := h.peak_gain hs
  have := small_base.1
  have := h.size
  have := h.pos
  obtain ⟨i,hi,he,hd,_⟩ := h.reset hs le_rfl (by omega)
  exact ⟨i,hi,he,hd⟩

end PrimeTrack.Phase.Regular

/- Handling the four-way tie -/

namespace PrimeTrack
open Finset

namespace Runoff

theorem panel_eq {p : ℕ} : p ∈ panel ↔ p ∈ Arena.long.group := by
  rw [← List.mem_toFinset,show panel.toFinset = Arena.long.group by decide]

theorem small {p : ℕ} (hp : p ∈ panel) : p < 23 := by
  simp [panel] at hp
  omega

theorem above {w : Phase} (hu : Arena.long.Models w) {p : ℕ} (hp : p ∈ panel) :
    w.floorLevel ≤ w.level p := (hu.2.1.2 p (panel_eq.mp hp)).2.2.1

def Four (w : Phase) : Prop := ∀ p ∈ panel, w.level p = w.level 13

theorem all_equal {w : Phase} (hw : w.Candidate) (hu : Arena.long.Models w)
    (he : ∀ p ∈ panel, w.level p ≤ w.level 13) : Four w := by
  have hr := hw.1
  have ha : w.level 17 < w.floorLevel := (le_max_left _ _).trans_lt hw.2.1
  have hb : w.level 19 < w.floorLevel := (le_max_right _ _).trans_lt hw.2.1
  have hc := above hu (by simp [panel] : 11 ∈ panel)
  have hy := he 11 (by simp [panel])
  have hx : w.level 13 ≤ w.floorLevel := by
    by_contra! e
    rcases le_or_gt (w.level 5) (w.level 7) with h|h
    · have hm : w.floorLevel = w.level 5 := min_eq_left h
      have hg := Phase.low_growth hr (.inl rfl) hm hw.2.1 e.le
      rw [hm] at ha hb hc e
      exact Phase.flowtall1 hr h ha hb hc e hg (he 7 (by simp [panel])) hy
    have hm : w.floorLevel = w.level 7 := min_eq_right h.le
    have hg := Phase.low_growth hr (.inr rfl) hm hw.2.1 e.le
    rw [hm] at ha hb hc e
    exact Phase.flowtall2 hr h ha hb hc e hg (he 5 (by simp [panel])) hy
  exact fun p hp => (he p hp).antisymm (hx.trans (above hu hp))

noncomputable def joint (i : ℕ) := byHit 35 i + byHit 55 i + byHit 77 i

theorem joint_nonneg (i : ℕ) : 0 ≤ joint i :=
  add_nonneg (add_nonneg (Phase.h01 35 i).1 (Phase.h01 55 i).1) (Phase.h01 77 i).1

theorem has_joint {i : ℕ} (h : (5 ∣ nextVal i ∧ 7 ∣ nextVal i) ∨
    (5 ∣ nextVal i ∧ 11 ∣ nextVal i) ∨ (7 ∣ nextVal i ∧ 11 ∣ nextVal i)) :
    1 ≤ joint i := by
  have e : 35 ∣ nextVal i ∨ 55 ∣ nextVal i ∨ 77 ∣ nextVal i := by
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact .inl (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b)
    · exact .inr (.inl (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b))
    exact .inr (.inr (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b))
  simp only [joint,byHit,byDiv]
  split_ifs <;> omega

theorem predecessor_joint {i : ℕ} (h : pick (i+1+1) = 13) :
    1 ≤ joint i ∨ 1 ≤ joint (i+1) := by
  have split (p : ℕ) (hp : Nat.Prime p) (hl : p < 13) : p ∣ nextVal i ∨ p ∣ nextVal (i+1) := by
    have e := covered (i+1+1) p hp (hl.trans_eq h.symm)
    rwa [back_step,last_step,last_step,hp.dvd_mul] at e
  have h₁ := split 5 (by decide) (by decide)
  have h₂ := split 7 (by decide) (by decide)
  have h₃ := split 11 (by decide) (by decide)
  refine Or.imp has_joint has_joint ?_
  tauto

noncomputable def paid (i : ℕ) : ℤ :=
  if pick (i+1) = 13 ∧ 1 ≤ joint i then 1 else 0

theorem levy (i : ℕ) :
    chosen 13 (i+1+1) ≤ joint i + (paid (i+1) - paid i) := by
  have hx := joint_nonneg i
  have hy : pick (i+1+1) = 13 → pick (i+1) ≠ 13 := by
    intro e h
    have h' := (prev_free e).2
    rw [last_step] at h'
    exact h' (h ▸ (spec (i+1)).2.1)
  have hz : pick (i+1+1) = 13 → 1 ≤ joint i ∨ 1 ≤ joint (i+1) := predecessor_joint
  unfold chosen paid
  split_ifs <;> omega


theorem levy_sum {w : Phase} (h : w.Regular) :
    ((used w.x 13).card:ℤ) - (used w.y 13).card ≤
      w.marks 35 + w.marks 55 + w.marks 77 + 3 := by
  have he : w.tally (fun i => chosen 13 (i+1+1)) ≤
      w.tally (fun i => joint i + (paid (i+1) - paid i)) := sum_le_sum fun i _ => levy i
  have h₁ (i : ℕ) : 0 ≤ paid i ∧ paid i ≤ 1 := by unfold paid;split <;> omega
  have h₂ (i : ℕ) : 0 ≤ chosen 13 i ∧ chosen 13 i ≤ 1 := by unfold chosen;split <;> omega
  have := h₁ w.x
  have := h₁ w.y
  have := h.shift _ h₂
  have := h.shift (fun i => chosen 13 (i+1)) (fun i => h₂ (i+1))
  have hp : w.tally (fun i => paid (i+1) - paid i) = paid w.x - paid w.y :=
    sum_Ico_sub _ h.lt.le
  have hc : w.tally (chosen 13) = ((used w.x 13).card:ℤ) - (used w.y 13).card := by
    rw [Phase.tally,sum_Ico_eq_sub _ h.lt.le,sum_chosen,sum_chosen]
  rw [Phase.tally_add,hp] at he
  have hj : w.tally joint = w.marks 35 + w.marks 55 + w.marks 77 := by
    unfold joint
    rw [Phase.tally_add,Phase.tally_add,h.hit,h.hit,h.hit]
  omega

theorem tied_pair {w : Phase} (hr : w.Regular) (hu : Arena.long.Models w) (h : Four w)
    {p q : ℕ} (hp : p ∈ panel) (hq : q ∈ panel) (hn : p ≠ q) :
    w.growth (p*q) ≤ w.growth 13 + 2*(w.cost:ℤ) := by
  have ep (r : ℕ) (h : r ∈ panel) := (hu.2.1.2 _ (panel_eq.mp h)).2.1
  have pp := is_prime hp
  have pq := is_prime hq
  have hd := (Nat.prime_dvd_prime_iff_eq pp pq).not.mpr hn
  have hd' := (Nat.prime_dvd_prime_iff_eq pq pp).not.mpr (Ne.symm hn)
  have hp' := (panel_small (ep _ hp)).2.1
  have hq' := (panel_small (ep _ hq)).2.1
  have hl := lift_weight (n:=w.y) pp hd
  have := Nat.mul_le_mul hq' (Nat.add_le_add_right (Nat.mul_le_mul hp' (hr.err_le hr.lt.le)) 1)
  have := hr.pos
  have := (hr.le (by decide : 13 ∈ panel7) (ep _ hq) (h q hq).ge).2
  have ht : weight w.x (p*q) ≤ weight w.x 13 + w.tol + 361*w.A := by
    rcases le_total (cap w.x p) (cap w.x q) with hc|hc
    · have hh := cut_lift pp hd dvd_rfl pq.one_lt le_rfl hc
      have := Nat.mul_le_mul hq' (Nat.mul_le_mul hp' (hr.err_le le_rfl))
      have := (hr.le (ep _ hq) (by decide : 13 ∈ panel7) (h q hq).le).1
      omega
    have hh := cut_lift pq hd' dvd_rfl pp.one_lt le_rfl hc
    rw [mul_comm q p] at hh
    have := Nat.mul_le_mul hp' (Nat.mul_le_mul hq' (hr.err_le le_rfl))
    have := (hr.le (ep _ hp) (by decide : 13 ∈ panel7) (h p hp).le).1
    omega
  unfold Phase.growth Phase.cost
  omega

theorem surplus {w : Phase} (hr : w.Regular) (hu : Arena.long.Models w) (h : Four w) :
    peak w.y + 13*((hits w.x 143 - hits w.y 143 + ((used w.x 13).card - (used w.y 13).card))
      + base 130) < weight (w.x-257) 13 := by
  have hpeak : peak w.y ≤ weight w.y 13 + w.tol := by
    obtain ⟨p,hp,hc,he⟩ := peak_selector w.y
    have hm := hr.owner hu.2.1 hr.lt.le hc le_rfl
    rw [←he]
    exact (hr.le (hu.2.1.2 _ hm).2.1 (by decide : 13 ∈ panel7) (h _ (panel_eq.mpr hm)).le).2
  have h₁ : w.growth 35 ≤ w.growth 13 + 2*(w.cost:ℤ) :=
    tied_pair hr hu h (by decide : 5 ∈ panel) (by decide : 7 ∈ panel) (by decide)
  have h₂ : w.growth 55 ≤ w.growth 13 + 2*(w.cost:ℤ) :=
    tied_pair hr hu h (by decide : 5 ∈ panel) (by decide : 11 ∈ panel) (by decide)
  have h₃ : w.growth 77 ≤ w.growth 13 + 2*(w.cost:ℤ) :=
    tied_pair hr hu h (by decide : 7 ∈ panel) (by decide : 11 ∈ panel) (by decide)
  have h₄ : w.growth 143 ≤ w.growth 13 + 2*(w.cost:ℤ) :=
    tied_pair hr hu h (by decide : 11 ∈ panel) (by decide : 13 ∈ panel) (by decide)
  rw [w.growth_mul 35] at h₁
  rw [w.growth_mul 55] at h₂
  rw [w.growth_mul 77] at h₃
  rw [w.growth_mul 143] at h₄
  have := levy_sum hr
  have := hr.ascent (by decide : Nat.Prime 13) (by decide)
  have := hr.size
  have := hr.pos
  have := hr.budget
  have : w.tol ≤ w.cost := Nat.le_add_right _ _
  have := (rise (by decide : 13 ≤ 19) (Nat.sub_le w.x 257)).2.1
  have := small_base.1
  have := ((hits_gradual 143).delta hr.lt.le).1
  have := ((use_gradual 13).delta hr.lt.le).1
  have hm : w.marks 143 = (hits w.x 143:ℤ) - hits w.y 143 := rfl
  have hg : w.growth 13 = (weight w.x 13:ℤ) - weight w.y 13 := rfl
  omega

end Runoff
end PrimeTrack

/- Choosing a start for one of four exhaustive tests -/

namespace PrimeTrack.Runoff
open Finset

theorem far {w : Phase} (hr : w.Regular) (hu : Arena.long.Models w) : Far w.y w.x := by
  intro p hp q hq
  by_cases he : 0 < cap w.x q
  · exact (Phase.isolate hr hu.2.1 _ (panel_eq.mp hp) _ (cap_live he) (mt panel_eq.mpr hq)).le
  omega

noncomputable def risk (n : ℕ) := Ioc (peak (n-257)-base 130) (peak (n-257))

theorem risk_bound (n : ℕ) : (risk n).card ≤ base 130 := by
  rw [risk,Nat.card_Ioc]
  omega

noncomputable def extras (m n : ℕ) :=
  (slab 13 (peak m) ∪ (marked 143 (hist n) \ marked 143 (hist m))) ∪
    (((used n 13 \ used m 13).image nextVal) ∪ risk n)

theorem extras_le {m n : ℕ} (hm : m ≤ n) :
    13 * (extras m n).card ≤ peak m +
    13*((hits n 143 - hits m 143 + ((used n 13).card - (used m 13).card))
        + base 130) := by
  have h₁ : marked 143 (hist m) ⊆ marked 143 (hist n) :=
    filter_subset_filter _ (fun _ h => hist_mem.mpr (mono hm (hist_mem.mp h)))
  have h₂ : used m 13 ⊆ used n 13 := filter_subset_filter _ (range_mono hm)
  have h₃ := card_union_le (slab 13 (peak m)) (marked 143 (hist n) \ marked 143 (hist m))
  have h₄ := card_union_le ((used n 13 \ used m 13).image nextVal) (risk n)
  have h₅ : ((used n 13 \ used m 13).image nextVal).card ≤ (used n 13 \ used m 13).card :=
    card_image_le
  rw [sizeSlab,card_sdiff_of_subset h₁] at h₃
  rw [card_sdiff_of_subset h₂] at h₅
  unfold extras hits
  have h₆ := card_union_le (slab 13 (peak m) ∪ (marked 143 (hist n) \ marked 143 (hist m)))
    (((used n 13 \ used m 13).image nextVal) ∪ risk n)
  have h₇ := risk_bound n
  omega

theorem plenty {w : Phase} (hr : w.Regular) (hu : Arena.long.Models w) (h : Four w) :
    ∃ j ∈ Ico w.y w.x, (pick j = 5 ∨ pick j = 7) ∧
      13 ∣ nextVal j ∧ peak w.y < nextVal j ∧ nextVal j + base 130 ≤ peak (w.x-257) := by
  let m := w.y
  let n := w.x
  have hm : m ≤ n := hr.lt.le
  have hc : 13*(extras m n).card < 13*(marked 13 (hist (n-257))).card :=
    (extras_le hm).trans_lt (surplus hr hu h)
  obtain ⟨y,hy,he⟩ := exists_mem_notMem_of_card_lt_card
    (show (extras m n).card < (marked 13 (hist (n-257))).card by omega)
  obtain ⟨hn',hd⟩ := mem_filter.mp hy
  have hn : y ∈ hist n := hist_mem.mpr (mono (Nat.sub_le _ _) (hist_mem.mp hn'))
  simp only [extras,mem_union,not_or] at he
  have hh : peak m < y := lt_of_not_ge fun e => he.1.1 (inSlab.mpr ⟨hist_pos hn,e,hd⟩)
  have hv : y ∉ hist m := fun h => hh.not_ge (hist_le h)
  have hy' : y+base 130 ≤ peak (n-257) := by
    by_contra! hz
    have := hist_pos hn
    exact he.2.2 (mem_Ioc.mpr ⟨by omega,hist_le hn'⟩)
  obtain ⟨j,hj,rfl⟩ := alt_hist.mp ⟨hn,hv⟩
  have hp : pick j ∈ panel := by
    by_contra e
    exact empty_iff.mp ((far hr hu).none hj e) 13 (by decide) hd
  refine ⟨j,hj,?_,hd,hh,hy'⟩
  simp only [panel,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e|e|e|e
  · exact .inl e
  · exact .inr e
  · have h₁ : 11 ∣ nextVal j := e ▸ (spec j).2.1
    have h₂ : 143 ∣ nextVal j := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 11 13) h₁ hd
    exact (he.1.2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hn,h₂⟩,fun h' => hv (mem_filter.mp h').1⟩)).elim
  obtain ⟨hm',hn'⟩ := mem_Ico.mp hj
  apply (he.2.1 _).elim
  exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hn',e⟩,fun h' =>
    hm'.not_gt (mem_range.mp (mem_filter.mp h').1)⟩,rfl⟩

end PrimeTrack.Runoff
namespace PrimeTrack
open Finset

def Near (i : ℕ) : Prop := pick i = 13 → nextVal i ≤ Runoff.Edge i + 105

theorem long_clean {w : Phase} (hw : w.Candidate) (hu : Arena.long.Models w) :
    ∃ i, w.y ≤ i ∧ i+257 < w.x ∧ base 130 ∣ nextVal i ∧ Near i := by
  have hr := hw.1
  by_cases he : ∀ p ∈ Runoff.panel, w.level p ≤ w.level 13
  · have ht := Runoff.all_equal hw hu he
    obtain ⟨j,hj,hp,hv,hy,hb⟩ := Runoff.plenty hr hu ht
    obtain ⟨i,hi,hi',hd,hh⟩ := hr.reset hu.2.1 hy.le hb
    refine ⟨i,hi,hi',hd,fun he => ?_⟩
    have hm := (mem_Ico.mp hj).1
    refine Runoff.last_pass (Runoff.far hr hu) hm (by omega) he ?_ hp hv hh ?_
    · intro p h
      exact dvd_trans (low_divides (Runoff.is_prime h) (by have := Runoff.small h;omega : p ≤ 130)) hd
    intro r h₁ h₂
    exact hr.even_free _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  push Not at he
  obtain ⟨p,hp,ht⟩ := he
  have hc := hr.earlier (by decide : 13 ∈ panel7)
    (hu.2.1.2 _ (Runoff.panel_eq.mp hp)).2.1 ht
  obtain ⟨i,hi,hi',hd⟩ := hr.ordinary hu.2.1
  refine ⟨i,hi,hi',hd,fun h13 => ?_⟩
  have he' := dvd_trans (low_divides (Runoff.is_prime hp) (by have := Runoff.small hp;omega : p ≤ 130)) hd
  exact (avoid_hit (mem_Ico.mpr ⟨hi,show i < w.x by omega⟩)
    (Runoff.is_prime hp) (by rw [h13];exact hc.le) he').elim

def Ready (u : Arena) (i t : ℕ) := Anchor u i t ∧ (u = Arena.long → Near i)

theorem Arena.ready {u : Arena} {w : Phase} (hw : w.Candidate) (hu : u.Models w) :
    ∃ i, Ready u i 256 := by
  by_cases h : u = Arena.long
  · subst u
    obtain ⟨i,hi,hx,hd,hn⟩ := long_clean hw hu
    exact ⟨i,anchor hw.1 hu hi hx hd,fun _ => hn⟩
  obtain ⟨i,hi,hx,hd⟩ := hw.1.ordinary hu.2.1
  exact ⟨i,anchor hw.1 hu hi hx hd,fun he => (h he).elim⟩

theorem final_cases {w : Phase} (hr : w.Regular) :
    ∃ i, Ready Arena.short i 256 ∨ Ready Arena.middle i 256 ∨ Ready Arena.long i 256 ∨
      Ready Arena.split i 256 := by
  have hw := flow_reduction hr
  rcases Arena.select hw with e|e|e|e
  · obtain ⟨i,hi⟩ := Arena.ready hw e
    exact ⟨i,.inl hi⟩
  · obtain ⟨i,hi⟩ := Arena.ready hw e
    exact ⟨i,.inr (.inl hi)⟩
  · obtain ⟨i,hi⟩ := Arena.ready hw e
    exact ⟨i,.inr (.inr (.inl hi))⟩
  obtain ⟨i,hi⟩ := Arena.ready hw e
  exact ⟨i,.inr (.inr (.inr hi))⟩

end PrimeTrack

/- Tracking the possible residues and merging compatible states -/

namespace PrimeTrack
open Finset OMA.S_oeis_a363594

theorem cap_dvd (m p : ℕ) : p ∣ cap m p := by
  rcases cap_origin m p with h|h
  · rw [h];exact dvd_zero _
  exact h.2

theorem diff_multiple {x y p : ℕ} (hx : p ∣ x) (hy : p ∣ y) (h : x < y) : x+p ≤ y := by
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
  omega

theorem fixed_cap {m n p : ℕ} (h : m ≤ n) (hf : ∀ j ∈ Ico m n, pick j ≠ p) :
    cap n p = cap m p := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [cap,if_neg (Ne.symm (hf n (mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩)))]
    exact ih fun j hj => hf j (Ico_subset_Ico_right (Nat.le_succ _) hj)

namespace Arena

def multiplier (u : Arena) := ∏ p ∈ insert 2 u.a.ps.toFinset, p

def Simple (u : Arena) : Prop :=
  u.Proper ∧ 0 < u.a.n ∧ u.a.n ≤ 5 ∧ u.G.testBit 0 = false ∧
  ∀ s < u.a.n, 2 < u.a.p s

instance (u : Arena) : Decidable u.Simple := by unfold Simple; infer_instance

theorem asSimple : short.Simple ∧ middle.Simple ∧ long.Simple ∧ split.Simple := by decide

theorem group_bit {u : Arena} (h : u.Proper) {j : ℕ} (hj : j < u.a.n) (d : ℕ) :
    u.a.p j ∈ u.a.group d ↔ d.testBit j := by
  constructor
  · intro e
    obtain ⟨k,hk,he,hh⟩ := Panel.member.mp e
    exact (h.1.inj hk hj hh) ▸ he
  exact Panel.includes hj

theorem incl {u : Arena} (h : u.Proper) : u.leaders ⊆ u.group := by
  intro p hp
  obtain ⟨s,hs,hb,rfl⟩ := Panel.member.mp hp
  exact Panel.includes hs (h.2.2.2.2.2.1 s hs hb)

theorem lead_pos {u : Arena} (h : u.Simple) {p : ℕ} (hp : p ∈ u.group) : 2 < p := by
  obtain ⟨s,hs,_,rfl⟩ := Panel.member.mp hp
  exact h.2.2.2.2 _ hs

theorem live {u : Arena} {s : ℕ} (hs : s < u.a.n) (hg : u.G.testBit s) (hu : u.Simple) :
    0 < s ∧ s ≤ 4 := by
  have := hu.2.2.1
  have he : s ≠ 0 := by rintro rfl;rw [hu.2.2.2.1] at hg;contradiction
  omega

theorem marks_prime {u : Arena} (hu : u.Proper) (d : ℕ)
    {p : ℕ} (hp : p ∈ u.a.group d) : p.Prime := Panel.group_prime hu.1 _ _ hp

end Arena

noncomputable def Lit (u : Arena) (i j p : ℕ) : Prop :=
  p ∈ u.leaders ∧ nextVal i ≤ cap j p + p

namespace Anchor
variable {u : Arena} {i t : ℕ}

theorem inside (h : Anchor u i t) {j : ℕ} (hi : i ≤ j) (hj : j ≤ i+t) : pick j ≠ 2 :=
  h.clean.pair hi (by omega)

theorem all_dvd (h : Anchor u i t) {d p : ℕ} (hp : p ∈ u.a.group d) :
    p ∣ nextVal i := by
  obtain ⟨s,hs,_,rfl⟩ := Panel.member.mp hp
  exact h.full s hs

theorem product (h : Anchor u i t) : u.multiplier ∣ nextVal i := by
  have mem {p : ℕ} (hp : p ∈ u.a.ps.toFinset) : ∃ s < u.a.n, u.a.p s = p := by
    obtain ⟨s,hs,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
    exact ⟨s,hs,List.getD_eq_getElem _ _ hs⟩
  have ok : ∀ p ∈ insert 2 u.a.ps.toFinset, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    obtain ⟨s,hs,rfl⟩ := mem hp
    exact h.proper.1.prime hs
  apply (all_factors ok _).mpr
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact h.even
  obtain ⟨s,hs,rfl⟩ := mem hp
  exact h.full s hs

theorem top {d : ℕ} (h : Anchor u i t) {p : ℕ} (hp : p ∈ u.a.group d) :
    cap i p < nextVal i :=
  lt_of_not_ge fun he => (spec i).2.2
    (band _ _ _ (Arena.marks_prime h.proper d hp) (spec i).1 (h.all_dvd hp) he)

theorem owner (h : Anchor u i t) : pick i ∈ u.leaders := by
  by_contra hn
  obtain ⟨p,hp⟩ := h.has
  exact (h.top hp).not_ge ((cap_seen (show i < i+t+1 by omega)).trans (h.leaders p hp _ hn))

theorem out_cap (h : Anchor u i t) {p j : ℕ} (hj : j ≤ i+t+1)
    (hp : p ∉ u.leaders) : cap j p < nextVal i := by
  obtain ⟨q,hq⟩ := h.has
  exact (cap_mono hj p).trans_lt ((h.leaders q hq _ hp).trans_lt (h.top hq))

theorem low_cap (h : Anchor u i t) {p q j : ℕ} (hj : j ≤ i+t+1) (hi : i ≤ j)
    (hp : p ∈ u.group) (hq : q ∉ u.group) : cap j q ≤ cap j p :=
  (cap_mono hj _).trans ((h.group _ hp _ hq).trans (cap_mono hi _))

theorem leader_cap (h : Anchor u i t) {p q j : ℕ} (hj : j ≤ i+t+1) (hi : i ≤ j)
    (hp : p ∈ u.leaders) (hq : q ∉ u.leaders) : cap j q ≤ cap j p :=
  (cap_mono hj _).trans ((h.leaders _ hp _ hq).trans (cap_mono hi _))

theorem start_cap (h : Anchor u i t) {p : ℕ} (hp : p ∈ u.group) :
    cap (i+3) p ≤ nextVal i := by
  have e (j : ℕ) (he : u.a.mask (nextVal j) = 0) : p ≠ pick j := by
    intro eq
    obtain ⟨s,hs,_,rfl⟩ := Panel.member.mp hp
    have hb := (u.a.read (nextVal j) hs).mpr (eq.symm ▸ (spec j).2.1)
    simp [he] at hb
  rw [cap,if_neg (e _ h.second),cap,if_neg (e _ h.first),cap]
  split
  · exact le_rfl
  exact (h.top hp).le

end Anchor
end PrimeTrack

namespace PrimeTrack
open Finset OMA.S_oeis_a363594

theorem cap_grows {p j : ℕ} (he : pick j = p) :
    cap j p + p ≤ nextVal j := by
  subst p
  exact diff_multiple (cap_dvd _ _) (spec j).2.1 (advance j)

theorem strict_after {i j : ℕ} (h : i < j) (he : nextVal i ≤ nextVal j) : nextVal i < nextVal j :=
  lt_of_le_of_ne he fun hh => h.ne (next_inj hh)

theorem Lit.higher {u : Arena} {i j : ℕ} (h : Lit u i j (pick j)) (hij : i < j) :
    nextVal i < nextVal j := strict_after hij (h.2.trans (cap_grows rfl))

theorem Lit.persist {u : Arena} {i j k p : ℕ} (h : Lit u i j p) (hj : j ≤ k) :
    Lit u i k p := ⟨h.1,h.2.trans (Nat.add_le_add_right (cap_mono hj _) _)⟩

theorem Lit.stays {u : Arena} {i j p : ℕ} (he : p ≠ pick j) :
    Lit u i (j+1) p ↔ Lit u i j p := by
  rw [Lit,Lit,cap,if_neg he]

namespace Anchor
variable {u : Arena} {i t : ℕ}

theorem first_room (h : Anchor u i t) (hu : u.Simple) {p : ℕ} (hp : p ∈ u.group) :
    1 < nextVal i - p := by
  have hp' := Arena.lead_pos hu hp
  have h₁ := h.all_dvd hp
  have h₂ : p < nextVal i := by
    have hd := Nat.le_of_dvd (spec i).1 h₁
    refine lt_of_le_of_ne hd fun he => ?_
    have hb := (Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (Arena.marks_prime h.proper u.G hp)).mp (he.symm ▸ h.even)
    omega
  have := diff_multiple (dvd_refl _) h₁ h₂
  omega

theorem before_missing (h : Anchor u i t) (hu : u.Simple) {p j : ℕ}
    (hi : i ≤ j) (hj : j ≤ i+t) (hp : p ∈ u.group) (hx : cap j p + p < nextVal i) :
    nextVal i - p ∉ st j := by
  intro hh
  have ht := h.first_room hu hp
  obtain ⟨_,q,hq,hd,hl⟩ := ((compressed j _).mp hh).resolve_left ht.ne'
  by_cases hg : q ∈ u.group
  · have hc := h.all_dvd hg
    have hq' : q ∣ p := by
      have hh' := Nat.dvd_sub hc hd
      rwa [show nextVal i - (nextVal i-p) = p by omega] at hh'
    have he := (Nat.prime_dvd_prime_iff_eq hq (Arena.marks_prime h.proper u.G hp)).mp hq'
    subst q
    omega
  have := h.low_cap (by omega : j ≤ i+t+1) hi hp hg
  omega

theorem lower_side (h : Anchor u i t) (hu : u.Simple) {j : ℕ}
    (hi : i < j) (hj : j ≤ i+t) (hp : pick j ∈ u.group) (hn : ¬ Lit u i j (pick j)) :
    nextVal j + pick j ≤ nextVal i := by
  by_cases he : pick j ∈ u.leaders
  · have hh : cap j (pick j) + pick j < nextVal i := lt_of_not_ge fun h' => hn ⟨he,h'⟩
    have ht := h.first_room hu hp
    have he' := h.before_missing hu hi.le hj hp hh
    have hx := Nat.dvd_sub (h.all_dvd hp) (dvd_refl _)
    by_contra! hf
    exact he' (pref _ _ (by omega) hx (by omega))
  have hc := h.out_cap (by omega : j+1 ≤ i+t+1) he
  exact diff_multiple (spec j).2.1 (h.all_dvd hp)
    ((cap_seen (show j < j+1 by omega)).trans_lt hc)

theorem enters (h : Anchor u i t) (hu : u.Simple) {j : ℕ}
    (hi : i < j) (hj : j ≤ i+t) (hp : pick j ∈ u.group)
    (hn : ¬ Lit u i j (pick j)) (he : Lit u i (j+1) (pick j)) :
    nextVal j + pick j = nextVal i := by
  refine (h.lower_side hu hi hj hp hn).antisymm ?_
  simpa only [cap,if_true] using he.2

theorem disjoint_lit (h : Anchor u i t) {j : ℕ} {p : ℕ} (hp : Lit u i j p)
    (hy : nextVal j < nextVal i) : ¬ p ∣ nextVal j := by
  intro hd
  have := diff_multiple hd (h.all_dvd hp.1) hy
  have he := hp.2
  exact (spec j).2.2 (band _ _ _ (Arena.marks_prime h.proper u.F hp.1) (spec j).1 hd (by omega))

theorem disjoint_slow (h : Anchor u i t) {j p : ℕ} (hi : i ≤ j) (hj : j ≤ i+t)
    (hg : pick j ∉ u.group) (hp : p ∈ u.group) : ¬ p ∣ nextVal j :=
  avoid_hit (mem_Ico.mpr ⟨hi,show j < i+t+1 by omega⟩)
    (Arena.marks_prime h.proper u.G hp) (h.group p hp _ hg)

theorem disjoint_middle (h : Anchor u i t) {j p : ℕ} (hi : i ≤ j) (hj : j ≤ i+t)
    (hg : pick j ∉ u.leaders) (hp : p ∈ u.leaders) : ¬ p ∣ nextVal j :=
  avoid_hit (mem_Ico.mpr ⟨hi,show j < i+t+1 by omega⟩)
    (Arena.marks_prime h.proper u.F hp) (h.leaders p hp _ hg)

theorem already {j y : ℕ} (h : Anchor u i t) (hj : j ≤ i+t+1) (hl : nextVal i < y) :
    y ∈ st j ↔ ∃ p, Lit u i j p ∧ p ∣ y ∧ y ≤ cap j p := by
  have hz := (spec i).1
  constructor
  · intro hy
    obtain ⟨_,p,_,hd,hh⟩ := ((compressed _ _).mp hy).resolve_left (by omega)
    have he : p ∈ u.leaders := by
      by_contra hp
      have := h.out_cap hj hp
      omega
    exact ⟨p,⟨he,by omega⟩,hd,hh⟩
  rintro ⟨p,hp,hd,hh⟩
  exact band _ _ _ (Arena.marks_prime h.proper u.F hp.1) (by omega) hd hh

theorem earlier {j y : ℕ} (h : Anchor u i t) (hi : i ≤ j) (hj : j ≤ i+t+1)
    {q : ℕ} (hq : q ∈ u.group) (hl : cap j q < y) (hu : 1 < y)
    (hy : y ∈ st j) :
    ∃ p ∈ u.group, p ≠ q ∧ p ∣ y := by
  obtain ⟨_,p,_,hd,hh⟩ := ((compressed _ _).mp hy).resolve_left hu.ne'
  have he : p ∈ u.group := by
    by_contra hp
    exact hl.not_ge (hh.trans (h.low_cap hj hi hq hp))
  exact ⟨p,he,fun e => hl.not_ge (e ▸ hh),hd⟩

end Anchor
end PrimeTrack

namespace PrimeTrack.Orbit

def ones (d : ℕ) := 2^d - 1
def comb (d p : ℕ) := ones d / ones p

theorem block_mod {p n : ℕ} (hp : 0 < p) :
    comb (p*(n+1)) p = 2^p * comb (p*n) p + 1 := by
  have he : ones p ∣ ones (p*n) := by
    rw [ones,ones,pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hx : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
  have hu : 0 < ones p := Nat.sub_pos_of_lt hx
  apply Nat.div_eq_of_eq_mul_right hu
  rw [mul_add (ones p),mul_one,mul_left_comm (ones p),comb,Nat.mul_div_cancel' he]
  rw [ones,ones,ones,Nat.mul_succ,pow_add,mul_comm (2^(p*n)),Nat.mul_sub,mul_one]
  have := Nat.le_mul_of_pos_right (2^p) (Nat.two_pow_pos (p*n))
  omega

theorem comb_bit {d p i : ℕ} (hp : 0 < p) (hd : p ∣ d) (hi : i < d) :
    (comb d p).testBit i = true ↔ p ∣ i := by
  obtain ⟨n,rfl⟩ := hd
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have hx : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
    rw [block_mod hp,Nat.testBit_two_pow_mul_add _ hx]
    by_cases h : i < p
    · rw [if_pos h,show 1 = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero _,fun e => by
        by_contra he
        exact h.not_ge (Nat.le_of_dvd (by omega) e)⟩
    rw [Nat.mul_succ] at hi
    rw [if_neg h,ih (by omega),Nat.dvd_sub_iff_left (Nat.le_of_not_gt h) (dvd_refl p)]

def Has (d r k : ℕ) := r.testBit (k%d) = true

theorem has_all {d : ℕ} (hd : 0 < d) (k : ℕ) : Has d (ones d) k := by
  rw [Has,ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact Nat.mod_lt _ hd

theorem has_comb {d p : ℕ} (hp : 0 < p) (hd : p ∣ d) (hu : 0 < d) (k : ℕ) :
    Has d (comb d p) k ↔ p ∣ k := by
  rw [Has,comb_bit hp hd (Nat.mod_lt _ hu),Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hd,
    ← Nat.dvd_iff_mod_eq_zero]

theorem meet {d a b k : ℕ} : Has d (a &&& b) k ↔ Has d a k ∧ Has d b k := by
  rw [Has,Nat.testBit_and,Bool.and_eq_true];rfl

theorem join {d a b k : ℕ} : Has d (a ||| b) k ↔ Has d a k ∨ Has d b k := by
  rw [Has,Nat.testBit_or,Bool.or_eq_true];rfl

theorem positive {d r k : ℕ} (h : Has d r k) : r ≠ 0 := by
  rintro rfl
  simp [Has] at h

def roll (d r : ℕ) : ℕ := ((r <<< 1) &&& ones d) ||| (r >>> (d-1))

theorem increment {d r k : ℕ} (hd : 0 < d) (hr : Has d r k) :
    Has d (roll d r) (k+1) := by
  have hu := Nat.mod_lt k hd
  have hm : (k+1)%d = (k%d+1)%d := (Nat.mod_add_mod k d 1).symm
  rw [roll,join]
  by_cases he : k%d+1 < d
  · refine .inl (meet.mpr ⟨?_,has_all hd _⟩)
    rw [Has,hm,Nat.mod_eq_of_lt he,Nat.testBit_shiftLeft,decide_eq_true (by omega : k%d+1 ≥ 1),
      Bool.true_and,Nat.add_sub_cancel]
    exact hr
  right
  rw [Has,hm,show k%d+1=d by omega,Nat.mod_self,Nat.testBit_shiftRight,Nat.add_zero,
    show d-1=k%d by omega]
  exact hr

def onward (d gap r : ℕ) := roll d (gap &&& r)

def nextSet (d gap e : ℕ) : ℕ :=
  let a := roll d e
  let b := onward d gap a
  let c := onward d gap b
  let f := onward d gap c
  bif Nat.beq (f &&& gap) 0 then (a ||| b) ||| (c ||| f) else ones d

theorem feeds {d gap r k : ℕ} (hd : 0 < d) (hr : Has d r k) (hg : Has d gap k) :
    Has d (onward d gap r) (k+1) :=
  increment hd (meet.mpr ⟨hg,hr⟩)

theorem initial {d gap e k : ℕ} (hd : 0 < d) (he : Has d e k) :
    Has d (nextSet d gap e) (k+1) := by
  unfold nextSet
  simp only [Bool.cond_eq_ite]
  split
  · exact join.mpr (.inl (join.mpr (.inl (increment hd he))))
  exact has_all hd _

theorem closed {d gap e k : ℕ} (hd : 0 < d) (hr : Has d (nextSet d gap e) k)
    (hg : Has d gap k) : Has d (nextSet d gap e) (k+1) := by
  unfold nextSet at *
  simp only [Bool.cond_eq_ite] at hr ⊢
  split at hr
  · rename_i h
    rw [if_pos h]
    rw [join,join,join] at hr ⊢
    rcases hr with (h₁|h₁)|(h₁|h₁)
    · exact .inl (.inr (feeds hd h₁ hg))
    · exact .inr (.inl (feeds hd h₁ hg))
    · exact .inr (.inr (feeds hd h₁ hg))
    exact (positive (meet.mpr ⟨h₁,hg⟩) (Nat.eq_of_beq_eq_true h)).elim
  rename_i h
  rw [if_neg h]
  exact has_all hd _

theorem skip {d gap e k n : ℕ} (hd : 0 < d) (he : Has d e k) (hn : k < n)
    (h : ∀ m, k < m → m < n → Has d gap m) : Has d (nextSet d gap e) n := by
  induction n, hn using Nat.le_induction with
  | base => exact initial hd he
  | succ m hm ih =>
    exact closed hd (ih (fun j hj h' => h j hj (by omega))) (h m hm (by omega))

end PrimeTrack.Orbit

namespace PrimeTrack
open Finset

namespace Arena

def period (u : Arena) (s : ℕ) := u.multiplier / u.a.p s

def Valid (u : Arena) :=
  u.Simple ∧ ∀ s < u.a.n,
    0 < u.period s ∧ 2 ∣ u.period s ∧ u.a.p s * u.period s = u.multiplier ∧
    ∀ j < u.a.n, s ≠ j → u.a.p j ∣ u.period s

instance (u : Arena) : Decidable u.Valid := by unfold Valid; infer_instance

set_option maxRecDepth 2048 in
theorem valid : short.Valid ∧ middle.Valid ∧ long.Valid ∧ split.Valid := by decide +kernel

end Arena

namespace Orbit
variable {u : Arena} {s : ℕ}

theorem same {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]

theorem apart {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, same]

theorem below {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

def bandMask (d p : ℕ) (keep : Bool) :=
  bif keep then comb d p else ones d ^^^ comb d p

theorem band_iff {d p k : ℕ} (hp : 0 < p) (hd : p ∣ d) (hu : 0 < d) (b : Bool) :
    Has d (bandMask d p b) k ↔ (b = true ↔ p ∣ k) := by
  cases b
  · simp [bandMask,Has,Nat.testBit_xor,(show (ones d).testBit (k%d) = true from has_all hu k)]
    rw [← Bool.not_eq_true,← has_comb hp hd hu k]; rfl
  simp [bandMask,has_comb hp hd hu]

def pass (u : Arena) (s m r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (ones (u.period s)) (fun j v =>
    bif Nat.beq j s then v else v &&& bandMask (u.period s) (u.a.p j) (m.testBit j)) r

def flag (u : Arena) (s m : ℕ) (e : Bool) : ℕ :=
  pass u s m u.a.n &&& bandMask (u.period s) 2 e

theorem other {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p ≠ q) :
    p ∣ q*k ↔ p ∣ k := by
  rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,or_iff_right he]

theorem permit (hu : u.Valid) (hs : s < u.a.n)
    (k : ℕ) {r : ℕ} (hr : r ≤ u.a.n) :
    Has (u.period s) (pass u s (u.a.mask (u.a.p s * k)) r) k := by
  obtain ⟨hd,_,_,ht⟩ := hu.2 _ hs
  induction r with
  | zero => exact has_all hd k
  | succ r ih =>
    have hr' : r < u.a.n := hr
    have ht' := ih hr'.le
    by_cases h : r = s
    · subst r
      simpa only [pass,Nat.beq_refl,cond_true] using ht'
    have he : Nat.beq r s = false := apart.mpr h
    have h₁ := hu.1.1.1
    have h₂ := h₁.prime hr'
    have h₃ := h₁.prime hs
    have he' : u.a.p r ≠ u.a.p s := fun h' => h (h₁.inj hr' hs h')
    simp only [pass,he,cond_false,meet,band_iff h₂.pos (ht r hr' (Ne.symm h)) hd,
      u.a.read _ hr',other h₂ h₃ he',iff_self,and_true]
    exact ht'

theorem flags (hu : u.Valid) (hs : s < u.a.n) (k : ℕ) :
    Has (u.period s) (flag u s (u.a.mask (u.a.p s * k)) (Nat.beq ((u.a.p s*k)%2) 0)) k := by
  have h := hu.2 s hs
  have hne : 2 ≠ u.a.p s := (hu.1.2.2.2.2 s hs).ne
  refine meet.mpr ⟨permit hu hs k le_rfl,?_⟩
  rw [band_iff (by decide : 0 < 2) h.2.1 h.1, same,
      ← Nat.dvd_iff_mod_eq_zero, other Nat.prime_two (hu.1.1.1.prime hs) hne]

def jumps (u : Arena) (s r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j v =>
    bif u.G.testBit j && !(Nat.beq j s) then v ||| comb (u.period s) (u.a.p j) else v) r

def gaps (u : Arena) (s : ℕ) := jumps u s u.a.n

theorem jumps_ok (hu : u.Valid) (hs : s < u.a.n) {j : ℕ} (hj : j < u.a.n)
    (hg : u.G.testBit j) (he : j ≠ s) {k : ℕ} (hk : u.a.p j ∣ k)
    {r : ℕ} (hr : j < r) : Has (u.period s) (jumps u s r) k := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h' : Nat.beq j s = false := apart.mpr he
    simp only [jumps,hg,h',Bool.not_false,Bool.and_self,cond_true,join]
    exact .inr ((has_comb (hu.1.1.1.prime hj).pos ((hu.2 _ hs).2.2.2 _ hj he.symm)
      (hu.2 _ hs).1 k).mpr hk)
  | succ r _ ih =>
    simp only [jumps,Bool.cond_eq_ite] at ih ⊢
    split
    · exact join.mpr (.inl ih)
    exact ih

theorem gaps_ok (hu : u.Valid) (hs : s < u.a.n)
    {p k : ℕ} (hp : p ∈ u.group) (hn : p ≠ u.a.p s) (hk : p ∣ u.a.p s * k) :
    Has (u.period s) (gaps u s) k := by
  obtain ⟨j,hj,hg,rfl⟩ := Panel.member.mp hp
  exact jumps_ok hu hs hj hg (fun h => hn (congrArg _ h))
    ((other (hu.1.1.1.prime hj) (hu.1.1.1.prime hs) hn).mp hk) hj

end Orbit
end PrimeTrack

namespace PrimeTrack.Trace
open Finset Orbit

def firstBlank (m : ℕ) : ℕ := (0xa08408608408808408608408 >>> (3*m)) % 8

theorem blank_lookup : ∀ k < 6, ∀ m < 2^k, firstBlank m = hole k m := by decide +kernel

theorem next_idx {u : Arena} (hu : u.Valid) (j : ℕ) :
    firstBlank (u.a.mask (last j) ||| u.a.mask (nextVal j)) = u.a.index (j+1) := by
  have h := hu.1.1.2.2.1
  rw [Panel.index_succ,Panel.shift,Panel.low,← h,Nat.mod_eq_of_lt (u.a.bound _)]
  exact blank_lookup _ (Nat.lt_succ_of_le hu.1.2.2.1) _ (Nat.or_lt_two_pow
    (u.a.bound _) (u.a.bound _))

theorem clear_bits {m w : ℕ} :
    m &&& w = 0 ↔ ∀ j, m.testBit j → ¬ w.testBit j := by
  refine ⟨fun h j hm hw => ?_, fun h => Nat.eq_of_testBit_eq fun j => ?_⟩
  · have := congrArg (fun a : ℕ => a.testBit j) h
    simp [Nat.testBit_and,hm,hw] at this
  rw [Nat.testBit_and]
  cases he : m.testBit j <;> simp [*]

theorem tracked {u : Arena} (hu : u.Valid) {s : ℕ} (hg : u.G.testBit s) :
    s < u.a.n := test_bounded hu.1.1.2.2.2.2.1 hg

structure Rack where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Rack.get (v : Rack) (s : ℕ) : ℕ :=
  bif Nat.beq s 1 then v.a else bif Nat.beq s 2 then v.b else
  bif Nat.beq s 3 then v.c else v.d

def Rack.set (v : Rack) (s x : ℕ) : Rack :=
  bif Nat.beq s 1 then {v with a := x} else bif Nat.beq s 2 then {v with b := x} else
  bif Nat.beq s 3 then {v with c := x} else {v with d := x}

theorem Rack.here (v : Rack) (s x : ℕ) : (v.set s x).get s = x := by
  simp only [Rack.get,Rack.set,Bool.cond_eq_ite,same]
  split_ifs <;> rfl

theorem Rack.away (v : Rack) (s x j : ℕ) (hs : 0 < s ∧ s ≤ 4)
    (hj : 0 < j ∧ j ≤ 4) (he : s ≠ j) : (v.set s x).get j = v.get j := by
  simp only [Rack.get,Rack.set,Bool.cond_eq_ite,same]
  split_ifs <;> first | rfl | omega

structure Frame where
  s : ℕ
  b : ℕ
  e : ℕ
  w : ℕ
  r : Rack

def Frame.go (v : Frame) (m w : ℕ) (r : Rack) : Frame :=
  ⟨firstBlank (v.b ||| m),m,1-v.e,w,r⟩

def Frame.fill (v : Frame) (m w x : ℕ) := v.go m w (v.r.set v.s x)

def Upcoming (j z p k : ℕ) :=
  j ≤ k ∧ k ≤ z ∧ pick k = p ∧ ∀ l ∈ Ico j k, pick l ≠ p

def Compatible (u : Arena) (i j z s x : ℕ) : Prop :=
  (Lit u i j (u.a.p s) → x = cap j (u.a.p s) - nextVal i) ∧
  (¬ Lit u i j (u.a.p s) →
    ∀ k, Upcoming j z (u.a.p s) k → Has (u.period s) x (nextVal k / u.a.p s))

structure Valid (u : Arena) (i j z : ℕ) (v : Frame) : Prop where
  index : v.s = u.a.index j
  mask : v.b = u.a.mask (last j)
  parity : v.e = (j-i)%2
  bounded : v.w < 2^u.a.n
  lit : ∀ s < u.a.n, v.w.testBit s ↔ Lit u i j (u.a.p s)
  data : ∀ s, u.G.testBit s → Compatible u i j z s (v.r.get s)

variable {u : Arena} {i j z s x : ℕ} {v : Frame}

theorem Compatible.stays (h : Compatible u i j z s x) (he : u.a.p s ≠ pick j) :
    Compatible u i (j+1) z s x := by
  unfold Compatible
  rw [Lit.stays he,cap,if_neg he]
  refine ⟨h.1,fun hl k hk => h.2 hl k ⟨(Nat.le_succ _).trans hk.1,hk.2.1,hk.2.2.1,?_⟩⟩
  intro l hh
  obtain ⟨a,b⟩ := mem_Ico.mp hh
  rcases a.eq_or_lt with rfl|a
  · exact he.symm
  exact hk.2.2.2 l (mem_Ico.mpr ⟨a,b⟩)

theorem Valid.go (h : Valid u i j z v) (hu : u.Valid) (hi : i ≤ j)
    {w : ℕ} {r : Rack} (hw : w < 2^u.a.n)
    (hl : ∀ s < u.a.n, w.testBit s ↔ Lit u i (j+1) (u.a.p s))
    (hd : ∀ s, u.G.testBit s → Compatible u i (j+1) z s (r.get s)) :
    Valid u i (j+1) z (v.go (u.a.mask (nextVal j)) w r) := by
  refine ⟨?_,?_,?_,hw,hl,hd⟩
  · simp only [Frame.go,h.mask,next_idx hu]
  · rw [last_step];rfl
  simp only [Frame.go,h.parity]
  omega

theorem Valid.select (h : Valid u i j z v) (hu : u.Valid) (h₂ : pick j ≠ 2)
    {l : ℕ} (hl : l < u.a.n) : pick j = u.a.p l ↔ v.s = l := by
  rw [h.index,Panel.chosen_iff hu.1.1.1 (by rwa [← hu.1.1.2.2.1]) h₂]

theorem Valid.hit (h : Valid u i j z v) (hu : u.Valid)
    (h₂ : pick j ≠ 2) (hg : u.G.testBit v.s) : pick j = u.a.p v.s :=
  (h.select hu h₂ (tracked hu hg)).mpr rfl

theorem Valid.member (h : Valid u i j z v) (hu : u.Valid) (h₂ : pick j ≠ 2)
    (d : ℕ) (hd : d < 2^u.a.n) : pick j ∈ u.a.group d ↔ d.testBit v.s := by
  constructor
  · intro hm
    obtain ⟨l,hl,hb,he⟩ := Panel.member.mp hm
    rw [(h.select hu h₂ hl).mp he.symm];exact hb
  intro hb
  have hs := test_bounded hd hb
  rw [(h.select hu h₂ hs).mpr rfl]
  exact Panel.includes hs hb

theorem Valid.fill (h : Valid u i j z v) (hu : u.Valid) (hi : i ≤ j)
    (h₂ : pick j ≠ 2) (hg : u.G.testBit v.s) {w x : ℕ}
    (hw : w < 2^u.a.n)
    (hnew : w.testBit v.s ↔ Lit u i (j+1) (u.a.p v.s))
    (hrest : ∀ l, v.s ≠ l → w.testBit l = v.w.testBit l)
    (hd : Compatible u i (j+1) z v.s x) :
    Valid u i (j+1) z (v.fill (u.a.mask (nextVal j)) w x) := by
  apply h.go hu hi hw
  · intro l hl
    by_cases he : v.s = l
    · exact he ▸ hnew
    rw [hrest l he,Lit.stays (Ne.symm (mt (h.select hu h₂ hl).mp he))]
    exact h.lit l hl
  intro l hl
  by_cases he : v.s = l
  · rw [← he,Rack.here];exact hd
  have hs := tracked hu hl
  rw [Rack.away _ _ _ _ (Arena.live (tracked hu hg) hg hu.1) (Arena.live hs hl hu.1) he]
  exact (h.data l hl).stays (Ne.symm (mt (h.select hu h₂ hs).mp he))

end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Finset Orbit

structure Span (u : Arena) (i j t : ℕ) (v : Frame) : Prop where
  laws : u.Valid
  base : Anchor u i t
  prior : i < j
  room : j ≤ i+t
  known : Valid u i j (i+t) v

namespace Span
variable {u : Arena} {i j t : ℕ} {v : Frame}

theorem odd (h : Span u i j t v) : pick j ≠ 2 := h.base.inside h.prior.le h.room

theorem parity (h : Span u i j t v) : nextVal j % 2 = v.e := by
  have hi := h.prior
  have hj := h.room
  rw [h.known.parity]
  simpa only [Nat.add_sub_cancel' hi.le] using
    h.base.clean.parity h.base.even (j:=j-i) (by omega)

theorem pick_group (h : Span u i j t v) : pick j ∈ u.group ↔ u.G.testBit v.s :=
  h.known.member h.laws h.odd _ h.base.proper.2.2.2.2.1

theorem pick_lead (h : Span u i j t v) : pick j ∈ u.leaders ↔ u.F.testBit v.s :=
  h.known.member h.laws h.odd _ h.base.proper.2.2.2.1

theorem hit (h : Span u i j t v) (hg : u.G.testBit v.s) :
    pick j = u.a.p v.s := h.known.hit h.laws h.odd hg

theorem live (h : Span u i j t v) (hg : u.G.testBit v.s) :
    v.w.testBit v.s ↔ Lit u i j (pick j) := by
  rw [h.hit hg,h.known.lit _ (tracked h.laws hg)]

theorem quotient (h : Span u i j t v) (hg : u.G.testBit v.s) :
    u.a.p v.s * (nextVal j / u.a.p v.s) = nextVal j := by
  rw [← h.hit hg,Nat.mul_div_cancel' (spec j).2.1]

theorem skip_forward (h : Span u i j t v) (hg : u.G.testBit v.s)
    {e : ℕ} (he : Has (u.period v.s) e (nextVal j / u.a.p v.s))
    {k : ℕ} (hk : Upcoming (j+1) (i+t) (u.a.p v.s) k) :
    Has (u.period v.s) (nextSet (u.period v.s) (gaps u v.s) e)
      (nextVal k / u.a.p v.s) := by
  have hs := tracked h.laws hg
  have hp := (h.base.proper.1.prime hs).pos
  have hq := h.quotient hg
  have hr : u.a.p v.s * (nextVal k / u.a.p v.s) = nextVal k := by
    rw [← hk.2.2.1,Nat.mul_div_cancel' (spec k).2.1]
  have hc : cap k (u.a.p v.s) = nextVal j := by
    rw [fixed_cap hk.1 hk.2.2.2,cap,if_pos (h.hit hg).symm]
  have ha : cap k (u.a.p v.s) < nextVal k := by rw [← hk.2.2.1];exact advance _
  apply skip (h.laws.2 _ hs).1 he
  · apply (Nat.mul_lt_mul_left hp).mp
    rwa [hq,hr,← hc]
  intro m hm hm'
  have h₁ := (Nat.mul_lt_mul_left hp).mpr hm
  have h₂ := (Nat.mul_lt_mul_left hp).mpr hm'
  rw [hq] at h₁
  rw [hr] at h₂
  have hi := h.prior
  have hk₁ := hk.1
  have hk₂ := hk.2.1
  have ht' := (spec j).1
  have hmem := pref k (u.a.p v.s*m) (by omega) (by rw [hk.2.2.1];exact dvd_mul_right _ _) h₂
  obtain ⟨p,hp,hn,hd⟩ := h.base.earlier (by omega : i ≤ k) (by omega)
    (Panel.includes hs hg) (by rwa [hc] : cap k (u.a.p v.s) < u.a.p v.s*m) (by omega) hmem
  exact gaps_ok h.laws hs hp hn hd

theorem match_set (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hn : ¬ v.w.testBit v.s) :
    Has (u.period v.s) (v.r.get v.s &&&
      flag u v.s (u.a.mask (nextVal j)) (Nat.beq v.e 0)) (nextVal j / u.a.p v.s) := by
  refine meet.mpr ⟨(h.known.data _ hg).2 ?_ j ⟨le_rfl,h.room,h.hit hg,?_⟩,?_⟩
  · rw [← h.known.lit _ (tracked h.laws hg)];exact hn
  · simp
  have he := flags h.laws (tracked h.laws hg) (nextVal j / u.a.p v.s)
  rwa [h.quotient hg,h.parity] at he

theorem moves_low (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hn : ¬ v.w.testBit v.s) (h' : ¬ Lit u i (j+1) (pick j))
    {e : ℕ} (he : Has (u.period v.s) e (nextVal j / u.a.p v.s)) :
    Valid u i (j+1) (i+t)
      (v.fill (u.a.mask (nextVal j)) v.w (nextSet (u.period v.s) (gaps u v.s) e)) := by
  rw [h.hit hg] at h'
  refine h.known.fill h.laws h.prior.le h.odd hg h.known.bounded
    (iff_of_false hn h') (fun _ _ => rfl) ⟨fun a => (h' a).elim,fun _ k hk => ?_⟩
  exact h.skip_forward hg he hk

theorem moves_up (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hn : ¬ v.w.testBit v.s) (h' : Lit u i (j+1) (pick j))
    {e : ℕ} (he : Has (u.period v.s) e (nextVal j / u.a.p v.s)) :
    u.F.testBit v.s ∧ e >>> (u.period v.s-1) ≠ 0 ∧
    Valid u i (j+1) (i+t)
      (v.fill (u.a.mask (nextVal j)) (v.w ||| 2^v.s) 0) := by
  have hs := tracked h.laws hg
  have hx := h.base.enters h.laws.1 h.prior h.room (h.pick_group.mpr hg)
    (mt (h.live hg).mpr hn) h'
  have hd := h.laws.2 v.s hs
  have hdiv : u.period v.s ∣ (nextVal j / u.a.p v.s+1) := by
    obtain ⟨c,hc⟩ := h.base.product
    refine ⟨c,Nat.eq_of_mul_eq_mul_left (h.base.proper.1.prime hs).pos ?_⟩
    rw [Nat.mul_succ,h.quotient hg,← mul_assoc,hd.2.2.1,← hc,← h.hit hg,hx]
  have hmod : (nextVal j / u.a.p v.s) % u.period v.s = u.period v.s - 1 := by
    have h₁ := Nat.dvd_iff_mod_eq_zero.mp hdiv
    rw [← Nat.mod_add_mod] at h₁
    have h₂ := Nat.mod_lt (nextVal j / u.a.p v.s) hd.1
    by_cases ha : (nextVal j / u.a.p v.s) % u.period v.s + 1 < u.period v.s
    · rw [Nat.mod_eq_of_lt ha] at h₁
      omega
    omega
  refine ⟨h.pick_lead.mp h'.1,?_,?_⟩
  · rw [Has,hmod] at he
    intro hf
    have := congrArg (fun x : ℕ => x.testBit 0) hf
    simp [he] at this
  have hw := Nat.or_lt_two_pow h.known.bounded (Nat.pow_lt_pow_right (by decide) hs)
  rw [h.hit hg] at h'
  apply h.known.fill h.laws h.prior.le h.odd hg hw
  · simp [Nat.testBit_or,h']
  · intro l hl
    simp [Nat.testBit_or,hl]
  refine ⟨fun _ => ?_,fun hc => (hc h').elim⟩
  rw [cap,if_pos (h.hit hg).symm]
  omega

end Span
end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Finset Orbit OMA.S_oeis_a363594

def marks (ps : List ℕ) (y : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ r =>
    (bif Nat.beq (y%p) 0 then 1 else 0) + 2*r) ps

theorem marks_eq (ps : List ℕ) (y : ℕ) : marks ps y = bits ps y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [bits,marks,Bool.cond_eq_ite,same,← Nat.dvd_iff_mod_eq_zero,← ih]

def atMost (y x l : ℕ) := bif Nat.ble y x then 2^l else 0

def Rack.above (r : Rack) (y : ℕ) : ℕ :=
  (atMost y r.a 1 ||| atMost y r.b 2) ||| (atMost y r.c 3 ||| atMost y r.d 4)

theorem atMost_bit (y x l s : ℕ) : (atMost y x l).testBit s ↔ y ≤ x ∧ l = s := by
  simp only [atMost,Bool.cond_eq_ite,Nat.ble_eq]
  split <;> simp [Nat.testBit_two_pow, *,eq_comm]

theorem Rack.above_bit (r : Rack) (y : ℕ) {s : ℕ} (hs : 0 < s ∧ s ≤ 4) :
    (r.above y).testBit s ↔ y ≤ r.get s := by
  simp only [above,Nat.testBit_or,Bool.or_eq_true,atMost_bit,get,Bool.cond_eq_ite,same]
  split_ifs <;> omega

def unused (u : Arena) (v : Frame) (y : ℕ) : Bool :=
  Nat.beq (marks u.a.ps y &&& (v.w &&& v.r.above y)) 0

def climb (u : Arena) (v : Frame) (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f y => bif unused u v y then y else f (y+p))

def delta (u : Arena) (v : Frame) :=
  climb u v (u.a.p v.s) 4 (v.r.get v.s + u.a.p v.s)

namespace Span
variable {u : Arena} {i j t : ℕ} {v : Frame}

theorem offset (h : Span u i j t v) (y : ℕ) :
    u.a.mask (nextVal i + y) = u.a.mask y := by
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : s < u.a.n
  · apply Bool.eq_iff_iff.mpr
    rw [Panel.read _ _ hs,Panel.read _ _ hs,Nat.dvd_add_right (h.base.full s hs)]
  have hx (x : ℕ) := Nat.testBit_lt_two_pow
    ((u.a.bound x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hs)))
  rw [hx,hx]

theorem lit_mem (h : Span u i j t v) {s : ℕ} (hb : v.w.testBit s) :
    u.G.testBit s := by
  have hs := test_bounded h.known.bounded hb
  exact (Arena.group_bit h.base.proper hs u.G).mp (Arena.incl h.base.proper
    ((h.known.lit s hs).mp hb).1)

theorem fresh (h : Span u i j t v) (y : ℕ) (hy : 0 < y) :
    unused u v y ↔ nextVal i + y ∉ st j := by
  have hj := h.room
  rw [unused,same,marks_eq,clear_bits,h.base.already (by omega : j ≤ i+t+1) (by omega)]
  constructor
  · rintro he ⟨p,hl,hd,hc⟩
    obtain ⟨s,hs,hb,rfl⟩ := Panel.member.mp hl.1
    have hw := (h.known.lit _ hs).mpr hl
    have hg := h.lit_mem hw
    apply he s
    · change (u.a.mask y).testBit s = true
      rwa [← h.offset y,Panel.read _ _ hs]
    rw [Nat.testBit_and,Bool.and_eq_true,Rack.above_bit _ _ (Arena.live hs hg h.laws.1),
      (h.known.data _ hg).1 hl]
    exact ⟨hw,by omega⟩
  intro hn s hm hw
  rw [Nat.testBit_and,Bool.and_eq_true] at hw
  have hs := test_bounded h.known.bounded hw.1
  have hg := h.lit_mem hw.1
  have hl := (h.known.lit _ hs).mp hw.1
  have hh := (v.r.above_bit y (Arena.live hs hg h.laws.1)).mp hw.2
  rw [(h.known.data _ hg).1 hl] at hh
  change (u.a.mask y).testBit s = true at hm
  rw [← h.offset y,Panel.read _ _ hs] at hm
  exact hn ⟨_,hl,hm,by omega⟩

theorem follows (h : Span u i j t v) (n y : ℕ) (hy : 0 < y)
    (hd : pick j ∣ nextVal i + y) (hle : nextVal i + y ≤ nextVal j) :
    climb u v (pick j) n y = 0 ∨ nextVal i + climb u v (pick j) n y = nextVal j := by
  induction n generalizing y with
  | zero => exact .inl rfl
  | succ n ih =>
    change (bif unused u v y then y else climb u v (pick j) n (y+pick j)) = 0 ∨
      nextVal i + (bif unused u v y then y else climb u v (pick j) n (y+pick j)) = nextVal j
    by_cases he : unused u v y
    · rw [Bool.cond_pos he]
      exact .inr (hle.eq_or_lt.resolve_right (fun hlt =>
        (h.fresh _ hy).mp he (pref j _ (by omega) hd hlt)))
    rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp he)]
    apply ih _ (by omega)
    · rw [← add_assoc];exact dvd_add hd (dvd_refl _)
    have hne : nextVal i + y ≠ nextVal j := by
      intro e
      exact he ((h.fresh _ hy).mpr (by rw [e];exact (spec j).2.2))
    rw [← add_assoc]
    exact diff_multiple hd (spec j).2.1 (lt_of_le_of_ne hle hne)

theorem rise (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hl : v.w.testBit v.s) (hd : delta u v ≠ 0) :
    nextVal i + delta u v = nextVal j := by
  have hi := (h.live hg).mp hl
  have he := hi.higher h.prior
  have hx := (h.known.data _ hg).1 ((h.known.lit _ (tracked h.laws hg)).mp hl)
  rw [← h.hit hg] at hx
  unfold delta at hd ⊢
  rw [← h.hit hg,hx] at hd ⊢
  have hq := (pick_spec j).1.pos
  have hf := h.base.all_dvd hi.1
  have hc := cap_grows (j:=j) rfl
  have ht := diff_multiple hf (spec j).2.1 he
  refine (h.follows 4 _ (by omega) ?_ (by omega)).resolve_left hd
  exact dvd_add hf (dvd_add (Nat.dvd_sub (cap_dvd _ _) hf) (dvd_refl _))

theorem moves_high (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hl : v.w.testBit v.s) (hd : delta u v ≠ 0) :
    delta u v % 2 = v.e ∧ Valid u i (j+1) (i+t)
      (v.fill (marks u.a.ps (delta u v)) v.w (delta u v)) := by
  have he := h.rise hg hl hd
  have hy := Nat.dvd_iff_mod_eq_zero.mp h.base.even
  refine ⟨by rw [← h.parity,← he];omega,?_⟩
  have ht := ((h.known.lit _ (tracked h.laws hg)).mp hl).persist (Nat.le_succ j)
  have hm : marks u.a.ps (delta u v) = u.a.mask (nextVal j) := by
    rw [marks_eq,← he,h.offset];rfl
  rw [hm]
  refine h.known.fill h.laws h.prior.le h.odd hg h.known.bounded
    (iff_of_true hl ht) (fun _ _ => rfl) ⟨fun _ => ?_,fun e => (e ht).elim⟩
  rw [cap,if_pos (h.hit hg).symm]
  omega

end Span
end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Finset Orbit

def Guide (u : Arena) (i j f : ℕ) := ∀ l, f.testBit l → Lit u i j (u.a.p l)

theorem Guide.later {u : Arena} {i j f k : ℕ} (h : Guide u i j f) (hj : j ≤ k) :
    Guide u i k f := fun l hl => (h l hl).persist hj

def required (u : Arena) (s m : ℕ) := Nat.beq s u.a.n || m.testBit s

def slow (u : Arena) (s : ℕ) :=
  (List.range u.a.cols).filter fun m => required u s m && Nat.beq (m &&& u.G) 0

def permitted (u : Arena) (f s m : ℕ) :=
  m.testBit s && Nat.beq (m &&& f) 0 && (u.F.testBit s || Nat.beq (m &&& u.F) 0)

structure Line where
  m : ℕ
  even : ℕ
  odd : ℕ

def writeLine (u : Arena) (s m : ℕ) : Line := ⟨m,flag u s m true,flag u s m false⟩

def linesOf (u : Arena) (f s : ℕ) :=
  ((List.range u.a.cols).filter (permitted u f s)).map (writeLine u s)

structure Menu where
  leader : Bool
  d : ℕ
  gap : ℕ
  options : List Line
  quiet : List ℕ

def menu (u : Arena) (f s : ℕ) : Menu :=
  ⟨u.F.testBit s,u.period s,gaps u s,linesOf u f s,slow u s⟩

def choose (u : Arena) (f s : ℕ) : Menu :=
  bif Nat.beq s 0 then menu u f 0 else
  bif Nat.beq s 1 then menu u f 1 else
  bif Nat.beq s 2 then menu u f 2 else
  bif Nat.beq s 3 then menu u f 3 else
  bif Nat.beq s 4 then menu u f 4 else menu u f 5

theorem choose_eq (u : Arena) (f s : ℕ) (hs : s ≤ 5) : choose u f s = menu u f s := by
  interval_cases s <;> rfl

namespace Span
variable {u : Arena} {i j t f : ℕ} {v : Frame}

theorem menu_eq (h : Span u i j t v) (f : ℕ) : choose u f v.s = menu u f v.s := by
  apply choose_eq
  rw [h.known.index]
  exact (u.a.index_le _).trans (h.base.proper.2.2.1 ▸ h.laws.1.2.2.1)

theorem required_bit (h : Span u i j t v) : required u v.s (u.a.mask (nextVal j)) := by
  rw [required,Bool.or_eq_true,same,h.known.index,h.base.proper.2.2.1]
  exact (u.a.index_le j).eq_or_lt.imp_right (Panel.present h.base.proper.1 h.odd)

theorem slow_hit (h : Span u i j t v) (hg : ¬ u.G.testBit v.s) :
    u.a.mask (nextVal j) ∈ slow u v.s := by
  rw [slow,List.mem_filter,List.mem_range,Bool.and_eq_true,same,clear_bits]
  refine ⟨u.a.bound _,h.required_bit,?_⟩
  intro l hm hb
  have hl := tracked h.laws hb
  exact h.base.disjoint_slow h.prior.le h.room (mt h.pick_group.mp hg)
    (Panel.includes hl hb) ((u.a.read _ hl).mp hm)

theorem moves_slow (h : Span u i j t v) (hg : ¬ u.G.testBit v.s) :
    Valid u i (j+1) (i+t) (v.go (u.a.mask (nextVal j)) v.w v.r) := by
  have he : pick j ∉ u.group := mt h.pick_group.mp hg
  have hh (l : ℕ) (hb : u.G.testBit l) : u.a.p l ≠ pick j :=
    fun h' => he (h' ▸ Panel.includes (tracked h.laws hb) hb)
  refine h.known.go h.laws h.prior.le h.known.bounded ?_
    (fun l hb => (h.known.data _ hb).stays (hh l hb))
  intro l hl
  by_cases hp : u.G.testBit l
  · rw [Lit.stays (hh l hp),h.known.lit _ hl]
  refine iff_of_false (mt h.lit_mem hp) ?_
  exact fun hn => hp ((Arena.group_bit h.base.proper hl u.G).mp (Arena.incl h.base.proper hn.1))

theorem block_mask (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hn : ¬ v.w.testBit v.s) (hf : Guide u i j f) :
    u.a.mask (nextVal j) &&& f = 0 := by
  have he := h.base.lower_side h.laws.1 h.prior h.room (h.pick_group.mpr hg)
    (mt (h.live hg).mpr hn)
  have hq := (pick_spec j).1.pos
  rw [clear_bits]
  intro l hm hb
  have hl := test_bounded (u.a.bound _) hm
  exact h.base.disjoint_lit (hf _ hb) (by omega) ((u.a.read _ hl).mp hm)

theorem held (h : Span u i j t v) : Guide u i j v.w :=
  fun _ hb => (h.known.lit _ (test_bounded h.known.bounded hb)).mp hb

theorem legal (h : Span u i j t v) (hg : u.G.testBit v.s)
    (hn : ¬ v.w.testBit v.s) (hf : Guide u i j f) :
    writeLine u v.s (u.a.mask (nextVal j)) ∈ linesOf u f v.s := by
  apply List.mem_map_of_mem
  rw [List.mem_filter,List.mem_range,permitted,Bool.and_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,same,same]
  refine ⟨u.a.bound _,⟨?_,h.block_mask hg hn hf⟩,?_⟩
  · rw [u.a.read _ (tracked h.laws hg),← h.hit hg];exact (spec j).2.1
  by_cases hb : u.F.testBit v.s
  · exact .inl hb
  right
  rw [clear_bits]
  intro l hm he
  have hl := test_bounded (u.a.bound _) hm
  exact h.base.disjoint_middle h.prior.le h.room (mt h.pick_lead.mp hb)
    (Panel.includes hl he) ((u.a.read _ hl).mp hm)

end Span
end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Orbit

def agree (v : Frame) (l : Line) : ℕ :=
  v.r.get v.s &&& (bif Nat.beq v.e 0 then l.even else l.odd)

def offer (v : Frame) (b : Menu) (l : Line) (tail : List Frame) :=
  let e := agree v l
  bif !(Nat.beq (l.m &&& v.w) 0) || Nat.beq e 0 then tail else
  let more := bif b.leader && !(Nat.beq (e >>> (b.d-1)) 0) then
      v.fill l.m (v.w ||| 2^v.s) 0 :: tail else tail
  v.fill l.m v.w (nextSet b.d b.gap e) :: more

def scan (v : Frame) (b : Menu) (ls : List Line) :=
  List.rec (motive := fun _ => List Frame) [] (fun l _ tail => offer v b l tail) ls

def advance (u : Arena) (f : ℕ) (v : Frame) : Option (List Frame) :=
  let b := choose u f v.s
  bif u.G.testBit v.s then
    bif v.w.testBit v.s then
      let y := delta u v
      bif Nat.beq y 0 then none else
      bif Nat.beq (y%2) v.e then some [v.fill (marks u.a.ps y) v.w y] else some []
    else some (scan v b b.options)
  else some (b.quiet.map (fun m => v.go m v.w v.r))

theorem tail_kept (v : Frame) (b : Menu) (l : Line) (tail : List Frame)
    {x : Frame} (h : x ∈ tail) : x ∈ offer v b l tail := by
  simp only [offer,Bool.cond_eq_ite]
  split_ifs <;> simp [h]

theorem in_scan (v : Frame) (b : Menu) (ls : List Line) (l : Line)
    (hl : l ∈ ls) {P : Frame → Prop}
    (h : ∀ tail, ∃ x ∈ offer v b l tail, P x) : ∃ x ∈ scan v b ls, P x := by
  induction ls with
  | nil => contradiction
  | cons c ls ih =>
    change ∃ x ∈ offer v b c (scan v b ls), P x
    rcases List.mem_cons.mp hl with rfl|he
    · exact h _
    obtain ⟨x,hx,hh⟩ := ih he
    exact ⟨x,tail_kept _ _ _ _ hx,hh⟩

theorem agree_eq (v : Frame) (u : Arena) (m : ℕ) :
    agree v (writeLine u v.s m) = v.r.get v.s &&& flag u v.s m (Nat.beq v.e 0) := by
  unfold agree writeLine
  cases Nat.beq v.e 0 <;> rfl

namespace Span
variable {u : Arena} {i j t f : ℕ} {v : Frame}

theorem negative (h : Span u i j t v) (hg : u.G.testBit v.s) (hn : ¬ v.w.testBit v.s)
    (f : ℕ) (tail : List Frame) :
    ∃ x ∈ offer v (menu u f v.s) (writeLine u v.s (u.a.mask (nextVal j))) tail,
      Valid u i (j+1) (i+t) x := by
  have he := h.match_set hg hn
  have ha := apart.mpr (positive he)
  have hb := same.mpr (h.block_mask hg hn h.held)
  unfold offer
  rw [agree_eq]
  simp only [writeLine,menu,hb,ha,Bool.not_true,Bool.false_or,cond_false]
  by_cases hx : Lit u i (j+1) (pick j)
  · obtain ⟨h₁,h₂,h₃⟩ := h.moves_up hg hn hx he
    rw [h₁,apart.mpr h₂,Bool.not_false,Bool.and_true,cond_true]
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),h₃⟩
  exact ⟨_,List.mem_cons_self ..,h.moves_low hg hn hx he⟩

theorem covers (h : Span u i j t v) (hf : Guide u i j f)
    {ls : List Frame} (hc : advance u f v = some ls) :
    ∃ x ∈ ls, Valid u i (j+1) (i+t) x := by
  simp only [advance,h.menu_eq] at hc
  by_cases hg : u.G.testBit v.s
  · rw [Bool.cond_pos hg] at hc
    by_cases hl : v.w.testBit v.s
    · rw [Bool.cond_pos hl] at hc
      by_cases he : delta u v = 0
      · rw [Bool.cond_pos (same.mpr he)] at hc
        contradiction
      obtain ⟨hp,hd⟩ := h.moves_high hg hl he
      rw [Bool.cond_neg (apart.mpr he),Bool.cond_pos (same.mpr hp)] at hc
      cases hc
      exact ⟨_,List.mem_cons_self ..,hd⟩
    rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp hl)] at hc
    cases hc
    exact in_scan _ _ _ _ (h.legal hg hl hf) (h.negative hg hl f)
  rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp hg)] at hc
  cases hc
  exact ⟨_,List.mem_map_of_mem (h.slow_hit hg),h.moves_slow hg⟩

end Span
end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Orbit

def Rack.union (x y : Rack) : Rack :=
  ⟨x.a ||| y.a,x.b ||| y.b,x.c ||| y.c,x.d ||| y.d⟩

theorem Rack.read_union (x y : Rack) (j : ℕ) :
    (x.union y).get j = x.get j ||| y.get j := by
  simp only [get,union,Bool.cond_eq_ite,same]
  split_ifs <;> rfl

def Frame.union (x y : Frame) := {x with r := x.r.union y.r}

def different (x y j : ℕ) : ℕ := bif Nat.beq x y then 0 else 2^j

def Rack.diff (x y : Rack) : ℕ :=
  (different x.a y.a 1 ||| different x.b y.b 2) |||
    (different x.c y.c 3 ||| different x.d y.d 4)

theorem different_bit (x y j l : ℕ) :
    (different x y j).testBit l ↔ x ≠ y ∧ j = l := by
  simp only [different,Bool.cond_eq_ite,same]
  split <;> simp [Nat.testBit_two_pow, *,eq_comm]

theorem Rack.diff_bit (x y : Rack) {l : ℕ} (hl : 0 < l ∧ l ≤ 4) :
    (x.diff y).testBit l ↔ x.get l ≠ y.get l := by
  simp only [diff,Nat.testBit_or,Bool.or_eq_true,different_bit,get,Bool.cond_eq_ite,same]
  split_ifs <;> omega

/-- With strict grouping the two frames must agree on all but one stream.
    Relaxed grouping still retains the exact offsets on the upper side. -/
def matchesAt (loose : Bool) (x y : Frame) : Bool :=
  Nat.beq x.s y.s && Nat.beq x.b y.b && Nat.beq x.w y.w && Nat.beq x.e y.e &&
  (let d := x.r.diff y.r
   Nat.beq (x.w &&& d) 0 && (loose || Nat.beq (d &&& (d-1)) 0))

theorem Valid.extend {u : Arena} {i j z : ℕ} {x : Frame} (h : Valid u i j z x)
    (hu : u.Valid) {y : Frame}
    (he : ∀ l, x.w.testBit l → x.r.get l = y.r.get l) :
    Valid u i j z (x.union y) := by
  refine ⟨h.index,h.mask,h.parity,h.bounded,h.lit,?_⟩
  intro l hl
  change Compatible u i j z l ((x.r.union y.r).get l)
  rw [Rack.read_union]
  have hh := h.data _ hl
  refine ⟨?_,fun hn k hk => join.mpr (.inl (hh.2 hn k hk))⟩
  intro ht
  rw [← he l ((h.lit l (tracked hu hl)).mpr ht),Nat.or_self]
  exact hh.1 ht

theorem valid_fuse {u : Arena} (hu : u.Valid) {i j z : ℕ} {x y : Frame}
    {loose : Bool} (he : matchesAt loose x y)
    (h : Valid u i j z x ∨ Valid u i j z y) : Valid u i j z (x.union y) := by
  simp only [matchesAt,Bool.and_eq_true,same,clear_bits] at he
  obtain ⟨⟨⟨⟨hs,hb⟩,hw⟩,hp⟩,hd,_⟩ := he
  rcases h with hx|hy
  · apply hx.extend hu
    intro l hl
    have hh := test_bounded hx.bounded hl
    have hg := (Arena.group_bit hu.1.1 hh u.G).mp
      (Arena.incl hu.1.1 ((hx.lit l hh).mp hl).1)
    exact not_not.mp (mt (Rack.diff_bit _ _ (Arena.live hh hg hu.1)).mpr (hd l hl))
  have hcomm : x.union y = y.union x := by
    simp only [Frame.union,Rack.union,hs,hb,hw,hp,Nat.or_comm]
  rw [hcomm]
  apply hy.extend hu
  intro l hl
  have hh := test_bounded hy.bounded hl
  have hg := (Arena.group_bit hu.1.1 hh u.G).mp
    (Arena.incl hu.1.1 ((hy.lit l hh).mp hl).1)
  exact Eq.symm (not_not.mp (mt (Rack.diff_bit _ _ (Arena.live hh hg hu.1)).mpr
    (hd l (by rwa [hw]))))

def put (loose : Bool) (x : Frame) (ls : List Frame) : List Frame :=
  List.rec (motive := fun _ => List Frame) [x] (fun y tail next =>
    bif matchesAt loose x y then x.union y :: tail else y :: next) ls

def unite (loose : Bool) (xs ys : List Frame) : List Frame :=
  List.rec (motive := fun _ => List Frame) ys (fun x _ tail => put loose x tail) xs

def Represents (u : Arena) (i j z : ℕ) (xs : List Frame) : Prop :=
  ∃ x ∈ xs, Valid u i j z x

theorem rep_cons {u : Arena} {i j z : ℕ} {x : Frame} {xs : List Frame} :
    Represents u i j z (x::xs) ↔ Valid u i j z x ∨ Represents u i j z xs := by
  simp only [Represents,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem rep_put {u : Arena} (hu : u.Valid) (loose : Bool) {i j z : ℕ}
    {x : Frame} {ls : List Frame} (h : Valid u i j z x ∨ Represents u i j z ls) :
    Represents u i j z (put loose x ls) := by
  induction ls with
  | nil => exact rep_cons.mpr h
  | cons y tail ih =>
    change Represents u i j z (bif matchesAt loose x y then x.union y :: tail
      else y :: put loose x tail)
    rw [rep_cons] at h
    by_cases he : matchesAt loose x y
    · rw [Bool.cond_pos he,rep_cons]
      exact (or_assoc.mpr h).imp_left (valid_fuse hu he)
    rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp he),rep_cons]
    exact (or_left_comm.mp h).imp_right ih

theorem rep_unite {u : Arena} (hu : u.Valid) (loose : Bool) {i j z : ℕ}
    {xs ys : List Frame} (h : Represents u i j z xs ∨ Represents u i j z ys) :
    Represents u i j z (unite loose xs ys) := by
  induction xs with
  | nil => exact h.resolve_left (by simp [Represents])
  | cons x xs ih =>
    rw [rep_cons,or_assoc] at h
    exact rep_put hu loose (h.imp_right ih)

end PrimeTrack.Trace

namespace PrimeTrack.Trace

def gather (loose : Bool) (a b : Option (List Frame)) :=
  match a,b with
  | some xs,some ys => some (unite loose xs ys)
  | _,_ => none

def layer (u : Arena) (f : ℕ) (loose : Bool) (ls : List Frame) :=
  List.rec (motive := fun _ => Option (List Frame)) (some [])
    (fun x _ tail => gather loose (advance u f x) tail) ls

def rounds (u : Arena) (f : ℕ) (loose : Bool) : ℕ → List Frame → Option (List Frame) :=
  Nat.rec (motive := fun _ => List Frame → Option (List Frame)) (fun ls => some ls)
    (fun _ next ls =>
      match layer u f loose ls with
      | some xs => next xs
      | none => none)

theorem rep_layer {u : Arena} {i j t f : ℕ} (hu : u.Valid) (ha : Anchor u i t)
    (hi : i < j) (hj : j ≤ i+t) (hf : Guide u i j f) {ls out : List Frame}
    (h : Represents u i j (i+t) ls) {loose : Bool} (hc : layer u f loose ls = some out) :
    Represents u i (j+1) (i+t) out := by
  induction ls generalizing out with
  | nil => simp [Represents] at h
  | cons x ls ih =>
    change gather loose (advance u f x) (layer u f loose ls) = _ at hc
    cases he : advance u f x with
    | none => simp [he,gather] at hc
    | some xs =>
      cases ht : layer u f loose ls with
      | none => simp [he,ht,gather] at hc
      | some ys =>
        rw [he,ht] at hc
        cases hc
        apply rep_unite hu
        rcases rep_cons.mp h with hh|hh
        · have h' : Span u i j t x := ⟨hu,ha,hi,hj,hh⟩
          exact .inl (h'.covers hf he)
        exact .inr (ih hh ht)

theorem rep_rounds {u : Arena} {i j t f n : ℕ} (hu : u.Valid) (ha : Anchor u i t)
    (hi : i < j) (hj : j+n ≤ i+t+1) (hf : Guide u i j f) {ls out : List Frame}
    (h : Represents u i j (i+t) ls) {loose : Bool} (hc : rounds u f loose n ls = some out) :
    Represents u i (j+n) (i+t) out := by
  induction n generalizing j ls with
  | zero => cases hc;exact h
  | succ n ih =>
    change (match layer u f loose ls with
      | some xs => rounds u f loose n xs
      | none => none) = some out at hc
    cases he : layer u f loose ls with
    | none => simp [he] at hc
    | some xs =>
      simp only [he] at hc
      rw [show j+n.succ=j+1+n by omega]
      exact ih (by omega) (by omega) (hf.later (Nat.le_succ _))
        (rep_layer hu ha hi (by omega) hf h he) hc

def tour (u : Arena) (f m : ℕ) : ℕ → Frame → Bool :=
  Nat.rec (motive := fun _ => Frame → Bool) (fun _ => false)
    (fun _ next x =>
      match rounds u f false m [x] with
      | some xs => xs.all next
      | none => false)

theorem tour_impossible {u : Arena} {i j t f m n : ℕ} {v : Frame}
    (hu : u.Valid) (ha : Anchor u i t) (hi : i < j) (hl : j+n*m ≤ i+t+1)
    (h : Valid u i j (i+t) v) (hf : Guide u i j f) (hc : tour u f m n v) : False := by
  induction n generalizing j v with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    change (match rounds u f false m [v] with
      | some xs => xs.all (tour u f m n)
      | none => false) = true at hc
    cases hh : rounds u f false m [v] with
    | none => simp [hh] at hc
    | some ls =>
      obtain ⟨x,hx,h'⟩ := rep_rounds hu ha hi (by omega) hf (rep_cons.mpr (.inl h)) hh
      simp only [hh,List.all_eq_true] at hc
      exact ih (by omega) (by omega) h' (hf.later (by omega)) (hc _ hx)

end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Orbit

/-- Partition the search by the indices in each successive list of possibilities.
    Complete subtrees use the unpartitioned check. -/
def lanes (d : ℕ) (g : Frame → ℕ → ℕ → Bool) : List Frame → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun x _ rest a b =>
      (Nat.ble d a || g x a b) && (Nat.ble b d || rest (a-d) (b-d)))

def slice (u : Arena) (f m : ℕ) : ℕ → Frame → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => Frame → ℕ → ℕ → Bool) (fun _ _ _ => false)
    (fun n sub x a b =>
      let d := 256^n
      match rounds u f false m [x] with
      | none => false
      | some ls =>
        Nat.ble ls.length 256 &&
          lanes d (fun y l r =>
            bif Nat.beq l 0 && Nat.ble d r then tour u f m n y else sub y l r) ls a b)

def Miss (d : ℕ) (g : ℕ → ℕ → Bool) : Prop :=
  ∃ k < d, ∀ a b, a ≤ k → k < b → g a b ≠ true

theorem lanes_miss (d : ℕ) (f : Frame → Bool) (g : Frame → ℕ → ℕ → Bool)
    (h : ∀ x, f x ≠ true → Miss d (g x)) (ls : List Frame)
    (hf : ls.all f ≠ true) : Miss (ls.length*d) (lanes d g ls) := by
  induction ls with
  | nil => exact (hf rfl).elim
  | cons x ls ih =>
    rw [List.length_cons,Nat.succ_mul]
    change (f x && ls.all f) ≠ true at hf
    change Miss _ (fun a b => (Nat.ble d a || g x a b) &&
      (Nat.ble b d || lanes d g ls (a-d) (b-d)))
    by_cases hx : f x
    · obtain ⟨k,hk,h'⟩ := ih (fun h => hf (Bool.and_eq_true_iff.mpr ⟨hx,h⟩))
      refine ⟨k+d,by omega,?_⟩
      intro a b ha hb he
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).2 with ht|ht
      · rw [Nat.ble_eq] at ht
        omega
      exact h' (a-d) (b-d) (by omega) (by omega) ht
    obtain ⟨k,hk,h'⟩ := h _ hx
    refine ⟨k,by omega,?_⟩
    intro a b ha hb he
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1 with ht|ht
    · rw [Nat.ble_eq] at ht
      omega
    exact h' a b ha hb ht

theorem missed (u : Arena) (f m n : ℕ) (x : Frame) (hf : tour u f m n x ≠ true) :
    Miss (256^n) (slice u f m n x) := by
  induction n generalizing x with
  | zero => exact ⟨0,by decide,fun _ _ _ _ => Bool.false_ne_true⟩
  | succ n ih =>
    let g (y : Frame) (l r : ℕ) :=
      bif Nat.beq l 0 && Nat.ble (256^n) r then tour u f m n y else slice u f m n y l r
    have h (y : Frame) (hy : tour u f m n y ≠ true) : Miss (256^n) (g y) := by
      obtain ⟨k,hk,h'⟩ := ih y hy
      refine ⟨k,hk,fun a b ha hb => ?_⟩
      simp only [g,Bool.cond_eq_ite]
      split
      · exact hy
      exact h' a b ha hb
    change (match rounds u f false m [x] with
      | some xs => xs.all (tour u f m n)
      | none => false) ≠ true at hf
    change Miss _ (fun a b =>
      match rounds u f false m [x] with
      | none => false
      | some ls => Nat.ble ls.length 256 && lanes (256^n) g ls a b)
    have hz : 0 < 256^(n+1) := Nat.pow_pos (by decide)
    cases he : rounds u f false m [x] with
    | none => exact ⟨0,hz,fun _ _ _ _ => Bool.false_ne_true⟩
    | some ls =>
      simp only [he] at hf
      by_cases hl : ls.length ≤ 256
      · obtain ⟨k,hk,h'⟩ := lanes_miss _ _ _ h ls hf
        refine ⟨k,hk.trans_le ?_,fun a b ha hb h₁ => h' a b ha hb (Bool.and_eq_true_iff.mp h₁).2⟩
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_right _ hl
      exact ⟨0,hz,fun _ _ _ _ h₁ => hl (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h₁).1)⟩

structure Piece (u : Arena) (f m n : ℕ) (x : Frame) where
  a : ℕ
  b : ℕ
  ok : slice u f m n x a b

def Certified {u : Arena} {f m n : ℕ} {x : Frame} (ls : List (Piece u f m n x)) (a b : ℕ) :=
  ∀ k, a ≤ k → k < b → ∃ p ∈ ls, p.a ≤ k ∧ k < p.b

def partition {u : Arena} {f m n : ℕ} {x : Frame} :
    List (Piece u f m n x) → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a b => Nat.ble b a)
    (fun p _ next a b => Nat.ble p.a a && next p.b b)

theorem covers_partition {u : Arena} {f m n : ℕ} {x : Frame} (ls : List (Piece u f m n x))
    (a b : ℕ) (h : partition ls a b) : Certified ls a b := by
  induction ls generalizing a with
  | nil => exact fun _ ha hb => ((Nat.le_of_ble_eq_true h).trans ha |>.not_gt hb).elim
  | cons p ls ih =>
    change (Nat.ble p.a a && partition ls p.b b) = true at h
    rw [Bool.and_eq_true,Nat.ble_eq] at h
    intro k ha hb
    rcases lt_or_ge k p.b with he|he
    · exact ⟨p,List.mem_cons_self ..,h.1.trans ha,he⟩
    obtain ⟨r,hr,hh⟩ := ih p.b h.2 k he hb
    exact ⟨r,List.mem_cons_of_mem _ hr,hh⟩

theorem combine {u : Arena} {f m n : ℕ} {x : Frame} (ls : List (Piece u f m n x))
    (h : partition ls 0 (256^n)) : tour u f m n x := by
  by_contra hn
  obtain ⟨k,hk,h'⟩ := missed u f m n x hn
  obtain ⟨p,_,ha,hb⟩ := covers_partition ls _ _ h k (Nat.zero_le _) hk
  exact h' _ _ ha hb p.ok

end PrimeTrack.Trace

namespace PrimeTrack.Trace
open Finset Orbit

def bandStart (u : Arena) (w r s : ℕ) :=
  bif w.testBit s then 0 else
    bif Nat.beq r s then ones (u.period s) ^^^ ones (u.period s - 105 / u.a.p s)
    else ones (u.period s)

def seed (u : Arena) (w r : ℕ) : Frame :=
  ⟨0,0,1,w,⟨bandStart u w r 1,bandStart u w r 2,bandStart u w r 3,bandStart u w r 4⟩⟩

theorem seed_slot (u : Arena) (w r : ℕ) {s : ℕ} (hs : 0 < s ∧ s ≤ 4) :
    (seed u w r).r.get s = bandStart u w r s := by
  obtain ⟨h₁,h₂⟩ := hs
  interval_cases s <;> rfl

theorem encode (n : ℕ) (P : ℕ → Prop) :
    ∃ w < 2^n, ∀ s < n, w.testBit s ↔ P s := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,h⟩ := ih
    have hl : w < 2^(n+1) := hw.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hb := Nat.testBit_lt_two_pow hw
    by_cases hn : P n
    · refine ⟨w ||| 2^n,Nat.or_lt_two_pow hl
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),?_⟩
      intro s hs
      rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|hh
      · simp [Nat.testBit_or,hn]
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
        or_iff_left (Ne.symm hh.ne),h s hh]
    refine ⟨w,hl,fun s hs => ?_⟩
    rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|hh
    · simp [hb,hn]
    exact h s hh

theorem last_band {d k z n : ℕ} (hd : 0 < d) (hz : d ∣ z) (hk : k < z)
    (hn : z ≤ k+n) : Has d (ones d ^^^ ones (d-n)) k := by
  have hh := Nat.mod_lt k hd
  have he := Nat.mod_add_div k d
  have h' := Nat.mul_div_le k d
  have h₂ := diff_multiple (dvd_mul_right d (k/d)) hz (h'.trans_lt hk)
  rw [Has,ones,ones,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,
    decide_eq_true hh,decide_eq_false (by omega : ¬ k%d < d-n)]
  rfl

theorem near_quotient {p x y d : ℕ} (hp : 0 < p) (hd : 0 < d) (hx : p*d ∣ x)
    (hy : p ∣ y) (h : y < x) (hn : x ≤ y+105) :
    Has d (ones d ^^^ ones (d - 105 / p)) (y/p) := by
  obtain ⟨z,rfl⟩ := hx
  rw [mul_assoc] at h hn
  apply last_band (z:=d*z) hd (dvd_mul_right ..)
  · apply (Nat.mul_lt_mul_left hp).mp
    rwa [Nat.mul_div_cancel' hy]
  have hb : d*z - y/p ≤ 105 / p := by
    rw [Nat.le_div_iff_mul_le hp,mul_comm,Nat.mul_sub,Nat.mul_div_cancel' hy]
    omega
  omega

def Sight (u : Arena) (i w : ℕ) :=
  w < 2^u.a.n ∧ ∀ s < u.a.n, w.testBit s ↔ Lit u i (i+3) (u.a.p s)

variable {u : Arena} {i w r t : ℕ}

theorem see (u : Arena) (i : ℕ) : ∃ w, Sight u i w :=
  encode _ (fun s => Lit u i (i+3) (u.a.p s))

theorem Sight.guide (h : Sight u i w) : Guide u i (i+3) w :=
  fun _ hs => (h.2 _ (test_bounded h.1 hs)).mp hs

theorem Sight.owner (h : Sight u i w) (ha : Anchor u i t) :
    pick i ∈ u.a.group w := by
  obtain ⟨l,hl,hb,he⟩ := Panel.member.mp ha.owner
  have hp : Lit u i (i+3) (pick i) := ⟨ha.owner,
    (cap_seen (by omega : i < i+3)).trans (Nat.le_add_right _ _)⟩
  exact Panel.member.mpr ⟨l,hl,(h.2 _ hl).mpr (he.symm ▸ hp),he⟩

theorem Sight.shape (h : Sight u i w) (ha : Anchor u i t) :
    w ≠ 0 ∧ u.F &&& w = w := by
  constructor
  · obtain ⟨l,_,hb,_⟩ := Panel.member.mp (h.owner ha)
    rintro rfl
    simp at hb
  rw [bits_sub]
  intro l hl
  have hh := test_bounded h.1 hl
  exact (Arena.group_bit ha.proper hh _).mp ((h.2 l hh).mp hl).1

theorem Sight.beginning (h : Sight u i w) (hu : u.Valid) (ha : Anchor u i t)
    (hr : r = 0 ∨ nextVal i ≤ cap i (u.a.p r) + 105) :
    Valid u i (i+3) (i+t) (seed u w r) := by
  have hk := ha.proper.2.2.1
  refine ⟨?_,?_,?_,h.1,h.2,?_⟩
  · rw [Panel.index_succ,last_step,Panel.low,ha.first,ha.second,Panel.shift,← hk]
    cases u.a.n with
    | zero => rfl
    | succ n => simp [seed,hole]
  · rw [last_step,ha.second]; rfl
  · simp [seed]
  intro s hs
  have hl := tracked hu hs
  have hb := Arena.live hl hs hu.1
  have hm : u.a.p s ∈ u.group := Panel.includes hl hs
  have hp := ha.proper.1.prime hl
  rw [seed_slot _ _ _ hb,bandStart]
  constructor
  · intro ht
    rw [Bool.cond_pos ((h.2 _ hl).mpr ht)]
    exact (Nat.sub_eq_zero_of_le (ha.start_cap hm)).symm
  intro ht k he
  rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp (mt (h.2 _ hl).mp ht))]
  have hd := hu.2 _ hl
  by_cases hh : r = s
  swap
  · rw [Bool.cond_neg (apart.mpr hh)]
    exact has_all hd.1 _
  subst r
  rw [Nat.beq_refl,cond_true]
  have hq := hr.resolve_left hb.1.ne'
  have he₁ := he.1
  have he₂ := he.2.2.1
  have hc := fixed_cap he₁ he.2.2.2
  have he' : ¬ Lit u i k (pick k) := by
    rw [he₂,Lit,hc];exact ht
  have hg : pick k ∈ u.group := he₂.symm ▸ hm
  have hy := ha.lower_side hu.1 (by omega : i < k) he.2.1 hg he'
  have hy' := PrimeTrack.advance k
  have hpos := hp.pos
  have hmono := cap_mono (by omega : i ≤ k) (u.a.p s)
  rw [he₂] at hy hy'
  refine near_quotient (x:=nextVal i) hp.pos hd.1 ?_ (he₂ ▸ (spec k).2.1) (by omega) (by omega)
  rw [hd.2.2.1];exact ha.product

end PrimeTrack.Trace

/- Checks for the largest subtrees -/

namespace PrimeTrack.Trace

def Excluded (u : Arena) (w r : ℕ) := ∀ i, Anchor u i 256 →
  Valid u i (i+3) (i+256) (seed u w r) → False

theorem by_tour {u : Arena} {w r m n : ℕ} (hu : u.Valid) (hl : n*m ≤ 198)
    (h : tour u w m n (seed u w r)) : Excluded u w r := by
  intro i ha hv
  have hs : Sight u i w := ⟨hv.bounded,hv.lit⟩
  exact tour_impossible hu ha (by omega) (by omega) hv hs.guide h

def vanishes (xs : Option (List Frame)) := match xs with
  | some [] => true
  | _ => false

theorem vanishes_empty {xs} (he : vanishes xs) : xs = some [] := by
  rcases xs with _|(_|_) <;> first | rfl | contradiction

-- Let slower branches catch up before merging at each new 7-multiple.
def pace (s : ℕ) (x : Frame) :=
  bif Nat.ble s x.r.b then some [x] else advance Arena.split 4 x

def gatherAt (s : ℕ) (ls : List Frame) :=
  List.rec (motive := fun _ => Option (List Frame)) (some [])
    (fun x _ t => gather true (pace s x) t) ls

def paced : ℕ → ℕ → List Frame → Option (List Frame) :=
  Nat.rec (motive := fun _ => ℕ → List Frame → Option (List Frame)) (fun _ ls => some ls)
    (fun _ recStep n ls =>
      match gatherAt (7*(n/4+1)) ls with
      | none => none
      | some ys => recStep (n+1) ys)

def Reached (i n : ℕ) (xs : List Frame) : Prop :=
  ∃ j, i+3 ≤ j ∧ j ≤ i+3+n ∧ Represents Arena.split i j (i+256) xs

theorem advanceAt {i n s : ℕ} {xs ys : List Frame}
    (ha : Anchor Arena.split i 256) (hf : Guide Arena.split i (i+3) 4)
    (hn : n < 254) (h : Reached i n xs) (hv : gatherAt s xs = some ys) :
    Reached i (n+1) ys := by
  induction xs generalizing ys with
  | nil => simp [Reached,Represents] at h
  | cons x xs ih =>
    change gather true (pace s x) (gatherAt s xs) = _ at hv
    cases hx : pace s x with
    | none => simp [hx,gather] at hv
    | some us =>
      cases ht : gatherAt s xs with
      | none => simp [ht,hx,gather] at hv
      | some vs =>
        rw [hx,ht] at hv
        cases hv
        obtain ⟨j,hj,hk,he⟩ := h
        rcases rep_cons.mp he with he|he
        · unfold pace at hx
          by_cases hb : Nat.ble s x.r.b
          · rw [Bool.cond_pos hb] at hx
            cases hx
            exact ⟨j,hj,by omega,rep_unite Arena.valid.2.2.2 true (.inl (rep_cons.mpr (.inl he)))⟩
          rw [Bool.cond_neg (Bool.not_eq_true _ |>.mp hb)] at hx
          have hh : Span Arena.split i j 256 x := ⟨Arena.valid.2.2.2,ha,by omega,by omega,he⟩
          exact ⟨j+1,by omega,by omega,rep_unite Arena.valid.2.2.2 true
            (.inl (hh.covers (hf.later hj) hx))⟩
        obtain ⟨l,hl,hb,he'⟩ := ih ⟨j,hj,hk,he⟩ ht
        exact ⟨l,hl,hb,rep_unite Arena.valid.2.2.2 true (.inr he')⟩

theorem must_survive {i k n : ℕ} {xs : List Frame}
    (ha : Anchor Arena.split i 256) (hf : Guide Arena.split i (i+3) 4)
    (hn : n+k ≤ 254) (h : Reached i n xs) (hv : paced k n xs = some []) : False := by
  induction k generalizing n xs with
  | zero => cases hv;simp [Reached,Represents] at h
  | succ k ih =>
    change (match gatherAt (7*(n/4+1)) xs with
      | none => none
      | some ys => paced k (n+1) ys) = some [] at hv
    cases he : gatherAt (7*(n/4+1)) xs with
    | none => simp [he] at hv
    | some ys =>
      rw [he] at hv
      exact ih (by omega : n+1+k ≤ 254) (advanceAt ha hf (by omega) h he) hv

structure Exhausted where
  steps : ℕ
  done : vanishes (paced steps 0 [seed Arena.split 4 0])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 45000000 in
def swept : Exhausted := ⟨216,by decide +kernel⟩

theorem exceptional_done : Excluded Arena.split 4 0 := by
  intro i ha hv
  have hs : Sight Arena.split i 4 := ⟨hv.bounded,hv.lit⟩
  exact must_survive ha hs.guide (by decide : 0+216 ≤ 254)
    ⟨i+3,le_rfl,le_rfl,rep_cons.mpr (.inl hv)⟩ (vanishes_empty swept.done)

end PrimeTrack.Trace

namespace PrimeTrack.Trace

structure LocalTest (u : Arena) (w : ℕ) : Type where
  ok : tour u w 6 18 (seed u w 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tshort2 : LocalTest Arena.short 2 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tshort4 : LocalTest Arena.short 4 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tshort6 : LocalTest Arena.short 6 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle2 : LocalTest Arena.middle 2 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle4 : LocalTest Arena.middle 4 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle6 : LocalTest Arena.middle 6 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle8 : LocalTest Arena.middle 8 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle10 : LocalTest Arena.middle 10 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle12 : LocalTest Arena.middle 12 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tmiddle14 : LocalTest Arena.middle 14 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong2 : LocalTest Arena.long 2 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong6 : LocalTest Arena.long 6 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong10 : LocalTest Arena.long 10 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong12 : LocalTest Arena.long 12 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong14 : LocalTest Arena.long 14 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong18 : LocalTest Arena.long 18 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong20 : LocalTest Arena.long 20 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong22 : LocalTest Arena.long 22 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong24 : LocalTest Arena.long 24 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong26 : LocalTest Arena.long 26 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong28 : LocalTest Arena.long 28 := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
def tlong30 : LocalTest Arena.long 30 := ⟨by decide +kernel⟩

end PrimeTrack.Trace

namespace PrimeTrack.Trace

-- Each piece verifies part of a traversal. The combining lemma
-- independently checks the coverage of all the pieces.
abbrev Z40 := Piece Arena.long 4 6 18 (seed Arena.long 4 0)

def z0 : Z40 := ⟨0,(3<<<128),by decide +kernel⟩
def z1 : Z40 := ⟨(3<<<128),(5<<<128),by decide +kernel⟩
def z2 : Z40 := ⟨(5<<<128),(3329<<<120),by decide +kernel⟩
def z3 : Z40 := ⟨(3329<<<120),(3334<<<120),by decide +kernel⟩
def z4 : Z40 := ⟨(3334<<<120),(17<<<128),by decide +kernel⟩
def z5 : Z40 := ⟨(17<<<128),(18<<<128),by decide +kernel⟩
def z6 : Z40 := ⟨(18<<<128),(21<<<128),by decide +kernel⟩
def z7 : Z40 := ⟨(21<<<128),(352321800<<<104),by decide +kernel⟩
def z8 : Z40 := ⟨(352321800<<<104),(352321801<<<104),by decide +kernel⟩
def z9 : Z40 := ⟨(352321801<<<104),(352321803<<<104),by decide +kernel⟩
def z10 : Z40 := ⟨(352321803<<<104),(5893<<<120),by decide +kernel⟩
def z11 : Z40 := ⟨(5893<<<120),(5904<<<120),by decide +kernel⟩
def z12 : Z40 := ⟨(5904<<<120),(25<<<128),by decide +kernel⟩
def z13 : Z40 := ⟨(25<<<128),(6913<<<120),by decide +kernel⟩
def z14 : Z40 := ⟨(6913<<<120),(6914<<<120),by decide +kernel⟩
def z15 : Z40 := ⟨(6914<<<120),(1770498<<<112),by decide +kernel⟩
def z16 : Z40 := ⟨(1770498<<<112),(453247748<<<104),by decide +kernel⟩
def z17 : Z40 := ⟨(453247748<<<104),(1770503<<<112),by decide +kernel⟩
def z18 : Z40 := ⟨(1770503<<<112),(6921<<<120),by decide +kernel⟩
def z19 : Z40 := ⟨(6921<<<120),(6922<<<120),by decide +kernel⟩
def z20 : Z40 := ⟨(6922<<<120),(7431<<<120),by decide +kernel⟩
def z21 : Z40 := ⟨(7431<<<120),(7445<<<120),by decide +kernel⟩
def z22 : Z40 := ⟨(7445<<<120),(7456<<<120),by decide +kernel⟩
def z23 : Z40 := ⟨(7456<<<120),(522<<<128),by decide +kernel⟩
def z24 : Z40 := ⟨(522<<<128),(526<<<128),by decide +kernel⟩
def z25 : Z40 := ⟨(526<<<128),(532<<<128),by decide +kernel⟩
def z26 : Z40 := ⟨(532<<<128),(549<<<128),by decide +kernel⟩
def z27 : Z40 := ⟨(549<<<128),(551<<<128),by decide +kernel⟩
def z28 : Z40 := ⟨(551<<<128),(3<<<136),by decide +kernel⟩
def z29 : Z40 := ⟨(3<<<136),(6<<<136),by decide +kernel⟩
def z30 : Z40 := ⟨(6<<<136),(12<<<136),by decide +kernel⟩
def z31 : Z40 := ⟨(12<<<136),(13<<<136),by decide +kernel⟩
def z32 : Z40 := ⟨(13<<<136),(18<<<136),by decide +kernel⟩
def z33 : Z40 := ⟨(18<<<136),(20<<<136),by decide +kernel⟩
def z34 : Z40 := ⟨(20<<<136),(5890<<<128),by decide +kernel⟩
def z35 : Z40 := ⟨(5890<<<128),(1509649<<<120),by decide +kernel⟩
def z36 : Z40 := ⟨(1509649<<<120),(386474242<<<112),by decide +kernel⟩
def z37 : Z40 := ⟨(386474242<<<112),(386474253<<<112),by decide +kernel⟩
def z38 : Z40 := ⟨(386474253<<<112),(6147<<<128),by decide +kernel⟩
def z39 : Z40 := ⟨(6147<<<128),(6163<<<128),by decide +kernel⟩
def z40 : Z40 := ⟨(6163<<<128),(26<<<136),by decide +kernel⟩
def z41 : Z40 := ⟨(26<<<136),(1<<<144),by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
theorem check5w4z0 : tour Arena.long 4 6 18 (seed Arena.long 4 0) :=
  combine [
    z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,
    z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,
    z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,
    z36,z37,z38,z39,z40,z41] (by decide +kernel)

abbrev Z80 := Piece Arena.long 8 5 21 (seed Arena.long 8 0)

def z42 : Z80 := ⟨0,(14<<<152),by decide +kernel⟩
def z43 : Z80 := ⟨(14<<<152),(3588<<<144),by decide +kernel⟩
def z44 : Z80 := ⟨(3588<<<144),(3591<<<144),by decide +kernel⟩
def z45 : Z80 := ⟨(3591<<<144),(3600<<<144),by decide +kernel⟩
def z46 : Z80 := ⟨(3600<<<144),(2069<<<152),by decide +kernel⟩
def z47 : Z80 := ⟨(2069<<<152),(135659533<<<136),by decide +kernel⟩
def z48 : Z80 := ⟨(135659533<<<136),(2077<<<152),by decide +kernel⟩
def z49 : Z80 := ⟨(2077<<<152),(2317<<<152),by decide +kernel⟩
def z50 : Z80 := ⟨(2317<<<152),(2325<<<152),by decide +kernel⟩
def z51 : Z80 := ⟨(2325<<<152),(2331<<<152),by decide +kernel⟩
def z52 : Z80 := ⟨(2331<<<152),(2338<<<152),by decide +kernel⟩
def z53 : Z80 := ⟨(2338<<<152),(3076<<<152),by decide +kernel⟩
def z54 : Z80 := ⟨(3076<<<152),(3085<<<152),by decide +kernel⟩
def z55 : Z80 := ⟨(3085<<<152),(3087<<<152),by decide +kernel⟩
def z56 : Z80 := ⟨(3087<<<152),(3097<<<152),by decide +kernel⟩
def z57 : Z80 := ⟨(3097<<<152),(203227911<<<136),by decide +kernel⟩
def z58 : Z80 := ⟨(203227911<<<136),(3104<<<152),by decide +kernel⟩
def z59 : Z80 := ⟨(3104<<<152),(203620874<<<136),by decide +kernel⟩
def z60 : Z80 := ⟨(203620874<<<136),(203620888<<<136),by decide +kernel⟩
def z61 : Z80 := ⟨(203620888<<<136),(52126947590<<<128),by decide +kernel⟩
def z62 : Z80 := ⟨(52126947590<<<128),(52126947601<<<128),by decide +kernel⟩
def z63 : Z80 := ⟨(52126947601<<<128),(203620898<<<136),by decide +kernel⟩
def z64 : Z80 := ⟨(203620898<<<136),(3112<<<152),by decide +kernel⟩
def z65 : Z80 := ⟨(3112<<<152),(797188<<<144),by decide +kernel⟩
def z66 : Z80 := ⟨(797188<<<144),(797191<<<144),by decide +kernel⟩
def z67 : Z80 := ⟨(797191<<<144),(3594<<<152),by decide +kernel⟩
def z68 : Z80 := ⟨(3594<<<152),(3598<<<152),by decide +kernel⟩
def z69 : Z80 := ⟨(3598<<<152),(3613<<<152),by decide +kernel⟩
def z70 : Z80 := ⟨(3613<<<152),(3615<<<152),by decide +kernel⟩
def z71 : Z80 := ⟨(3615<<<152),(925955<<<144),by decide +kernel⟩
def z72 : Z80 := ⟨(925955<<<144),(925962<<<144),by decide +kernel⟩
def z73 : Z80 := ⟨(925962<<<144),(3618<<<152),by decide +kernel⟩
def z74 : Z80 := ⟨(3618<<<152),(3620<<<152),by decide +kernel⟩
def z75 : Z80 := ⟨(3620<<<152),(926979<<<144),by decide +kernel⟩
def z76 : Z80 := ⟨(926979<<<144),(926986<<<144),by decide +kernel⟩
def z77 : Z80 := ⟨(926986<<<144),(3622<<<152),by decide +kernel⟩
def z78 : Z80 := ⟨(3622<<<152),(3625<<<152),by decide +kernel⟩
def z79 : Z80 := ⟨(3625<<<152),(3629<<<152),by decide +kernel⟩
def z80 : Z80 := ⟨(3629<<<152),(929540<<<144),by decide +kernel⟩
def z81 : Z80 := ⟨(929540<<<144),(929545<<<144),by decide +kernel⟩
def z82 : Z80 := ⟨(929545<<<144),(3633<<<152),by decide +kernel⟩
def z83 : Z80 := ⟨(3633<<<152),(3634<<<152),by decide +kernel⟩
def z84 : Z80 := ⟨(3634<<<152),(3635<<<152),by decide +kernel⟩
def z85 : Z80 := ⟨(3635<<<152),(931083<<<144),by decide +kernel⟩
def z86 : Z80 := ⟨(931083<<<144),(931084<<<144),by decide +kernel⟩
def z87 : Z80 := ⟨(931084<<<144),(3638<<<152),by decide +kernel⟩
def z88 : Z80 := ⟨(3638<<<152),(3850<<<152),by decide +kernel⟩
def z89 : Z80 := ⟨(3850<<<152),(3853<<<152),by decide +kernel⟩
def z90 : Z80 := ⟨(3853<<<152),(3854<<<152),by decide +kernel⟩
def z91 : Z80 := ⟨(3854<<<152),(4102<<<152),by decide +kernel⟩
def z92 : Z80 := ⟨(4102<<<152),(4105<<<152),by decide +kernel⟩
def z93 : Z80 := ⟨(4105<<<152),(1181185<<<144),by decide +kernel⟩
def z94 : Z80 := ⟨(1181185<<<144),(302384129<<<136),by decide +kernel⟩
def z95 : Z80 := ⟨(302384129<<<136),(302384130<<<136),by decide +kernel⟩
def z96 : Z80 := ⟨(302384130<<<136),(302384131<<<136),by decide +kernel⟩
def z97 : Z80 := ⟨(302384131<<<136),(1181204<<<144),by decide +kernel⟩
def z98 : Z80 := ⟨(1181204<<<144),(19<<<160),by decide +kernel⟩
def z99 : Z80 := ⟨(19<<<160),(318833157<<<136),by decide +kernel⟩
def z100 : Z80 := ⟨(318833157<<<136),(318833162<<<136),by decide +kernel⟩
def z101 : Z80 := ⟨(318833162<<<136),(4867<<<152),by decide +kernel⟩
def z102 : Z80 := ⟨(4867<<<152),(4873<<<152),by decide +kernel⟩
def z103 : Z80 := ⟨(4873<<<152),(22<<<160),by decide +kernel⟩
def z104 : Z80 := ⟨(22<<<160),(28<<<160),by decide +kernel⟩
def z105 : Z80 := ⟨(28<<<160),(1900551<<<144),by decide +kernel⟩
def z106 : Z80 := ⟨(1900551<<<144),(2031621<<<144),by decide +kernel⟩
def z107 : Z80 := ⟨(2031621<<<144),(2031641<<<144),by decide +kernel⟩
def z108 : Z80 := ⟨(2031641<<<144),(2031642<<<144),by decide +kernel⟩
def z109 : Z80 := ⟨(2031642<<<144),(2031644<<<144),by decide +kernel⟩
def z110 : Z80 := ⟨(2031644<<<144),(520101122<<<136),by decide +kernel⟩
def z111 : Z80 := ⟨(520101122<<<136),(520101124<<<136),by decide +kernel⟩
def z112 : Z80 := ⟨(520101124<<<136),(2031655<<<144),by decide +kernel⟩
def z113 : Z80 := ⟨(2031655<<<144),(8193<<<152),by decide +kernel⟩
def z114 : Z80 := ⟨(8193<<<152),(8196<<<152),by decide +kernel⟩
def z115 : Z80 := ⟨(8196<<<152),(2098434<<<144),by decide +kernel⟩
def z116 : Z80 := ⟨(2098434<<<144),(2098444<<<144),by decide +kernel⟩
def z117 : Z80 := ⟨(2098444<<<144),(33<<<160),by decide +kernel⟩
def z118 : Z80 := ⟨(33<<<160),(34<<<160),by decide +kernel⟩
def z119 : Z80 := ⟨(34<<<160),(36<<<160),by decide +kernel⟩
def z120 : Z80 := ⟨(36<<<160),(9731<<<152),by decide +kernel⟩
def z121 : Z80 := ⟨(9731<<<152),(9733<<<152),by decide +kernel⟩
def z122 : Z80 := ⟨(9733<<<152),(9737<<<152),by decide +kernel⟩
def z123 : Z80 := ⟨(9737<<<152),(2492676<<<144),by decide +kernel⟩
def z124 : Z80 := ⟨(2492676<<<144),(638125057<<<136),by decide +kernel⟩
def z125 : Z80 := ⟨(638125057<<<136),(2492689<<<144),by decide +kernel⟩
def z126 : Z80 := ⟨(2492689<<<144),(2493200<<<144),by decide +kernel⟩
def z127 : Z80 := ⟨(2493200<<<144),(9740<<<152),by decide +kernel⟩
def z128 : Z80 := ⟨(9740<<<152),(1<<<168),by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
theorem check5w8z0 : tour Arena.long 8 5 21 (seed Arena.long 8 0) :=
  combine [
    z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,
    z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,
    z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,
    z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,
    z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,
    z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,
    z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,
    z126,z127,z128] (by decide +kernel)

abbrev Z161 := Piece Arena.long 16 5 21 (seed Arena.long 16 1)

def z129 : Z161 := ⟨0,(69123<<<144),by decide +kernel⟩
def z130 : Z161 := ⟨(69123<<<144),(17696261<<<136),by decide +kernel⟩
def z131 : Z161 := ⟨(17696261<<<136),(17696293<<<136),by decide +kernel⟩
def z132 : Z161 := ⟨(17696293<<<136),(274<<<152),by decide +kernel⟩
def z133 : Z161 := ⟨(274<<<152),(7<<<160),by decide +kernel⟩
def z134 : Z161 := ⟨(7<<<160),(11<<<160),by decide +kernel⟩
def z135 : Z161 := ⟨(11<<<160),(12<<<160),by decide +kernel⟩
def z136 : Z161 := ⟨(12<<<160),(3332<<<152),by decide +kernel⟩
def z137 : Z161 := ⟨(3332<<<152),(3353<<<152),by decide +kernel⟩
def z138 : Z161 := ⟨(3353<<<152),(3620<<<152),by decide +kernel⟩
def z139 : Z161 := ⟨(3620<<<152),(3635<<<152),by decide +kernel⟩
def z140 : Z161 := ⟨(3635<<<152),(3641<<<152),by decide +kernel⟩
def z141 : Z161 := ⟨(3641<<<152),(3654<<<152),by decide +kernel⟩
def z142 : Z161 := ⟨(3654<<<152),(4099<<<152),by decide +kernel⟩
def z143 : Z161 := ⟨(4099<<<152),(4111<<<152),by decide +kernel⟩
def z144 : Z161 := ⟨(4111<<<152),(4112<<<152),by decide +kernel⟩
def z145 : Z161 := ⟨(4112<<<152),(4362<<<152),by decide +kernel⟩
def z146 : Z161 := ⟨(4362<<<152),(4368<<<152),by decide +kernel⟩
def z147 : Z161 := ⟨(4368<<<152),(5142<<<152),by decide +kernel⟩
def z148 : Z161 := ⟨(5142<<<152),(21<<<160),by decide +kernel⟩
def z149 : Z161 := ⟨(21<<<160),(1380098<<<144),by decide +kernel⟩
def z150 : Z161 := ⟨(1380098<<<144),(1380101<<<144),by decide +kernel⟩
def z151 : Z161 := ⟨(1380101<<<144),(5396<<<152),by decide +kernel⟩
def z152 : Z161 := ⟨(5396<<<152),(5654<<<152),by decide +kernel⟩
def z153 : Z161 := ⟨(5654<<<152),(7943<<<152),by decide +kernel⟩
def z154 : Z161 := ⟨(7943<<<152),(7968<<<152),by decide +kernel⟩
def z155 : Z161 := ⟨(7968<<<152),(8208<<<152),by decide +kernel⟩
def z156 : Z161 := ⟨(8208<<<152),(8227<<<152),by decide +kernel⟩
def z157 : Z161 := ⟨(8227<<<152),(8233<<<152),by decide +kernel⟩
def z158 : Z161 := ⟨(8233<<<152),(8239<<<152),by decide +kernel⟩
def z159 : Z161 := ⟨(8239<<<152),(8246<<<152),by decide +kernel⟩
def z160 : Z161 := ⟨(8246<<<152),(8252<<<152),by decide +kernel⟩
def z161 : Z161 := ⟨(8252<<<152),(8260<<<152),by decide +kernel⟩
def z162 : Z161 := ⟨(8260<<<152),(2115346<<<144),by decide +kernel⟩
def z163 : Z161 := ⟨(2115346<<<144),(8266<<<152),by decide +kernel⟩
def z164 : Z161 := ⟨(8266<<<152),(8270<<<152),by decide +kernel⟩
def z165 : Z161 := ⟨(8270<<<152),(2117135<<<144),by decide +kernel⟩
def z166 : Z161 := ⟨(2117135<<<144),(8278<<<152),by decide +kernel⟩
def z167 : Z161 := ⟨(8278<<<152),(8293<<<152),by decide +kernel⟩
def z168 : Z161 := ⟨(8293<<<152),(8299<<<152),by decide +kernel⟩
def z169 : Z161 := ⟨(8299<<<152),(8723<<<152),by decide +kernel⟩
def z170 : Z161 := ⟨(8723<<<152),(8725<<<152),by decide +kernel⟩
def z171 : Z161 := ⟨(8725<<<152),(8726<<<152),by decide +kernel⟩
def z172 : Z161 := ⟨(8726<<<152),(8732<<<152),by decide +kernel⟩
def z173 : Z161 := ⟨(8732<<<152),(8736<<<152),by decide +kernel⟩
def z174 : Z161 := ⟨(8736<<<152),(8751<<<152),by decide +kernel⟩
def z175 : Z161 := ⟨(8751<<<152),(8755<<<152),by decide +kernel⟩
def z176 : Z161 := ⟨(8755<<<152),(8757<<<152),by decide +kernel⟩
def z177 : Z161 := ⟨(8757<<<152),(8760<<<152),by decide +kernel⟩
def z178 : Z161 := ⟨(8760<<<152),(146985189901<<<128),by decide +kernel⟩
def z179 : Z161 := ⟨(146985189901<<<128),(35<<<160),by decide +kernel⟩
def z180 : Z161 := ⟨(35<<<160),(10500<<<152),by decide +kernel⟩
def z181 : Z161 := ⟨(10500<<<152),(42<<<160),by decide +kernel⟩
def z182 : Z161 := ⟨(42<<<160),(10770<<<152),by decide +kernel⟩
def z183 : Z161 := ⟨(10770<<<152),(10774<<<152),by decide +kernel⟩
def z184 : Z161 := ⟨(10774<<<152),(11013<<<152),by decide +kernel⟩
def z185 : Z161 := ⟨(11013<<<152),(11018<<<152),by decide +kernel⟩
def z186 : Z161 := ⟨(11018<<<152),(44<<<160),by decide +kernel⟩
def z187 : Z161 := ⟨(44<<<160),(11270<<<152),by decide +kernel⟩
def z188 : Z161 := ⟨(11270<<<152),(47<<<160),by decide +kernel⟩
def z189 : Z161 := ⟨(47<<<160),(48<<<160),by decide +kernel⟩
def z190 : Z161 := ⟨(48<<<160),(54<<<160),by decide +kernel⟩
def z191 : Z161 := ⟨(54<<<160),(1<<<168),by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
theorem check5w16z1 : tour Arena.long 16 5 21 (seed Arena.long 16 1) :=
  combine [
    z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,
    z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,
    z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,
    z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,
    z177,z178,z179,z180,z181,z182,z183,z184,z185,z186,z187,z188,
    z189,z190,z191] (by decide +kernel)

abbrev Z162 := Piece Arena.long 16 5 21 (seed Arena.long 16 2)

def z192 : Z162 := ⟨0,(9<<<152),by decide +kernel⟩
def z193 : Z162 := ⟨(9<<<152),(5<<<160),by decide +kernel⟩
def z194 : Z162 := ⟨(5<<<160),(10<<<160),by decide +kernel⟩
def z195 : Z162 := ⟨(10<<<160),(16<<<160),by decide +kernel⟩
def z196 : Z162 := ⟨(16<<<160),(17<<<160),by decide +kernel⟩
def z197 : Z162 := ⟨(17<<<160),(1121031<<<144),by decide +kernel⟩
def z198 : Z162 := ⟨(1121031<<<144),(4385<<<152),by decide +kernel⟩
def z199 : Z162 := ⟨(4385<<<152),(4398<<<152),by decide +kernel⟩
def z200 : Z162 := ⟨(4398<<<152),(6152<<<152),by decide +kernel⟩
def z201 : Z162 := ⟨(6152<<<152),(1575691<<<144),by decide +kernel⟩
def z202 : Z162 := ⟨(1575691<<<144),(6406<<<152),by decide +kernel⟩
def z203 : Z162 := ⟨(6406<<<152),(6411<<<152),by decide +kernel⟩
def z204 : Z162 := ⟨(6411<<<152),(32<<<160),by decide +kernel⟩
def z205 : Z162 := ⟨(32<<<160),(40<<<160),by decide +kernel⟩
def z206 : Z162 := ⟨(40<<<160),(10506<<<152),by decide +kernel⟩
def z207 : Z162 := ⟨(10506<<<152),(42<<<160),by decide +kernel⟩
def z208 : Z162 := ⟨(42<<<160),(11028<<<152),by decide +kernel⟩
def z209 : Z162 := ⟨(11028<<<152),(11051<<<152),by decide +kernel⟩
def z210 : Z162 := ⟨(11051<<<152),(11278<<<152),by decide +kernel⟩
def z211 : Z162 := ⟨(11278<<<152),(11307<<<152),by decide +kernel⟩
def z212 : Z162 := ⟨(11307<<<152),(11315<<<152),by decide +kernel⟩
def z213 : Z162 := ⟨(11315<<<152),(3015180<<<144),by decide +kernel⟩
def z214 : Z162 := ⟨(3015180<<<144),(11785<<<152),by decide +kernel⟩
def z215 : Z162 := ⟨(11785<<<152),(11803<<<152),by decide +kernel⟩
def z216 : Z162 := ⟨(11803<<<152),(11806<<<152),by decide +kernel⟩
def z217 : Z162 := ⟨(11806<<<152),(47<<<160),by decide +kernel⟩
def z218 : Z162 := ⟨(47<<<160),(14090<<<152),by decide +kernel⟩
def z219 : Z162 := ⟨(14090<<<152),(61<<<160),by decide +kernel⟩
def z220 : Z162 := ⟨(61<<<160),(62<<<160),by decide +kernel⟩
def z221 : Z162 := ⟨(62<<<160),(63<<<160),by decide +kernel⟩
def z222 : Z162 := ⟨(63<<<160),(64<<<160),by decide +kernel⟩
def z223 : Z162 := ⟨(64<<<160),(72<<<160),by decide +kernel⟩
def z224 : Z162 := ⟨(72<<<160),(81<<<160),by decide +kernel⟩
def z225 : Z162 := ⟨(81<<<160),(82<<<160),by decide +kernel⟩
def z226 : Z162 := ⟨(82<<<160),(21250<<<152),by decide +kernel⟩
def z227 : Z162 := ⟨(21250<<<152),(21275<<<152),by decide +kernel⟩
def z228 : Z162 := ⟨(21275<<<152),(21294<<<152),by decide +kernel⟩
def z229 : Z162 := ⟨(21294<<<152),(22026<<<152),by decide +kernel⟩
def z230 : Z162 := ⟨(22026<<<152),(22056<<<152),by decide +kernel⟩
def z231 : Z162 := ⟨(22056<<<152),(1<<<168),by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35000000 in
theorem check5w16z2 : tour Arena.long 16 5 21 (seed Arena.long 16 2) :=
  combine [
    z192,z193,z194,z195,z196,z197,z198,z199,z200,z201,z202,z203,
    z204,z205,z206,z207,z208,z209,z210,z211,z212,z213,z214,z215,
    z216,z217,z218,z219,z220,z221,z222,z223,z224,z225,z226,z227,
    z228,z229,z230,z231] (by decide +kernel)

end PrimeTrack.Trace

/- All four tests terminate -/

namespace PrimeTrack.Trace

set_option synthInstance.maxSize 512 in
theorem no_short {i : ℕ} (ha : Ready Arena.short i 256) : False := by
  obtain ⟨w,hw⟩ := see Arena.short i
  have hb := hw.1
  have hs := hw.shape ha.1
  have hall : ∀ w < 2^3, w ≠ 0 → 6 &&& w = w → w=2 ∨ w=4 ∨ w=6 := by decide +kernel
  rcases hall w hb hs.1 hs.2 with rfl|rfl|rfl
  · exact by_tour Arena.valid.1 (by decide : 18*6 ≤ 198) tshort2.ok i ha.1
      (hw.beginning Arena.valid.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.1 (by decide : 18*6 ≤ 198) tshort4.ok i ha.1
      (hw.beginning Arena.valid.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.1 (by decide : 18*6 ≤ 198) tshort6.ok i ha.1
      (hw.beginning Arena.valid.1 ha.1 (.inl rfl))

set_option synthInstance.maxSize 512 in
theorem no_middle {i : ℕ} (ha : Ready Arena.middle i 256) : False := by
  obtain ⟨w,hw⟩ := see Arena.middle i
  have hb := hw.1
  have hs := hw.shape ha.1
  have hall : ∀ w < 2^4, w ≠ 0 → 14 &&& w = w → w=2 ∨ w=4 ∨ w=6 ∨ w=8 ∨ w=10 ∨ w=12 ∨ w=14 := by decide +kernel
  rcases hall w hb hs.1 hs.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle2.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle4.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle6.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle8.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle10.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle12.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.1 (by decide : 18*6 ≤ 198) tmiddle14.ok i ha.1
      (hw.beginning Arena.valid.2.1 ha.1 (.inl rfl))

set_option synthInstance.maxSize 512 in
theorem no_long {i : ℕ} (ha : Ready Arena.long i 256) : False := by
  obtain ⟨w,hw⟩ := see Arena.long i
  have hb := hw.1
  have hs := hw.shape ha.1
  have hall : ∀ w < 2^5, w ≠ 0 → 30 &&& w = w → w=2 ∨ w=4 ∨ w=6 ∨ w=8 ∨ w=10 ∨ w=12 ∨ w=14 ∨ w=16 ∨ w=18 ∨ w=20 ∨ w=22 ∨ w=24 ∨ w=26 ∨ w=28 ∨ w=30 := by decide +kernel
  rcases hall w hb hs.1 hs.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong2.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) check5w4z0 i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong6.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 21*5 ≤ 198) check5w8z0 i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong10.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong12.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong14.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · have hm := hw.owner ha.1
    rw [show Arena.long.a.group 16 = {13} by decide,Finset.mem_singleton] at hm
    have he := ha.2 rfl hm
    have he' : nextVal i ≤ cap i 5+105 ∨ nextVal i ≤ cap i 7+105 := by
      unfold Runoff.Edge at he
      omega
    rcases he' with hx|hx
    · exact by_tour Arena.valid.2.2.1 (by decide : 21*5 ≤ 198) check5w16z1 i ha.1
        (hw.beginning Arena.valid.2.2.1 ha.1 (.inr hx))
    exact by_tour Arena.valid.2.2.1 (by decide : 21*5 ≤ 198) check5w16z2 i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inr hx))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong18.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong20.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong22.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong24.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong26.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong28.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))
  · exact by_tour Arena.valid.2.2.1 (by decide : 18*6 ≤ 198) tlong30.ok i ha.1
      (hw.beginning Arena.valid.2.2.1 ha.1 (.inl rfl))

set_option synthInstance.maxSize 512 in
theorem no_split {i : ℕ} (ha : Ready Arena.split i 256) : False := by
  obtain ⟨w,hw⟩ := see Arena.split i
  have hb := hw.1
  have hs := hw.shape ha.1
  have hall : ∀ w < 2^5, w ≠ 0 → 4 &&& w = w → w=4 := by decide +kernel
  rcases hall w hb hs.1 hs.2 with rfl
  exact exceptional_done i ha.1 (hw.beginning Arena.valid.2.2.2 ha.1 (.inl rfl))

theorem impossible {w : Phase} (hw : w.Regular) : False := by
  obtain ⟨i,hs|hm|hl|he⟩ := final_cases hw
  · exact no_short hs
  · exact no_middle hm
  · exact no_long hl
  exact no_split he

end PrimeTrack.Trace

namespace PrimeTrack
open OMA.S_oeis_a363594

/-- Every v in this explicit range with no small odd prime factor works. -/
theorem rough_values {q v : ℕ} (hp : q.Prime) (hl : 15000 ≤ q)
    (hv : 1 < v) (ht : v ≤ 6 * blocks q)
    (hd : ∀ p : ℕ, p.Prime → p ∣ v → p ≠ 2 → q ≤ p) : AfterPair v := by
  let A := 2 * blocks q
  let N := 2^1655*A^4
  obtain ⟨_,hs,hb⟩ := prim_bound hp hl
  have hu : v ≤ (used N 2).card := by
    by_contra! hh
    obtain ⟨w,hw⟩ := window_from (A:=A) (by unfold A;have := block_pos q;omega) hb
      (hh.le.trans (show v ≤ 3*A by unfold A;omega))
    exact Trace.impossible hw
  apply via_cap (n:=N) hv ((Nat.mul_le_mul_left 2 hu).trans (used_cut N 2))
  intro p pp hz he
  have hq := hd p pp hz he
  by_contra! e
  rcases active_mem.mp (cap_live (show 0 < cap N p by omega)) with h|⟨i,hi,h⟩
  · omega
  have := hs i hi
  omega

theorem after_in {v : ℕ} (h : AfterPair v) : InSeq v := by
  obtain ⟨k,hk,ho,ho',he⟩ := h
  refine ⟨k+2,by omega,?_,?_,he⟩
  · rwa [show k+2-1 = k+1 by omega]
  rwa [show k+2-2 = k by omega]

theorem prime_family {q v : ℕ} (hp : q.Prime) (h : 11 < q) (hv : v=q ∨ v=2*q) :
    InSeq v := by
  apply after_in
  rcases lt_or_ge q 15000 with hl|hl
  · exact Replay.small hp h hl hv
  have := small_selector hp
  apply rough_values hp hl (by omega) (by omega)
  intro p pp hd hn
  exact (factors pp hp hv hd hn).ge

theorem powers (j : ℕ) (hj : 1 ≤ j) : InSeq (2^j) := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (15000+2^j)
  have hv : 1 < 2^j := Nat.one_lt_two_pow (by omega)
  have := small_selector hp
  apply after_in
  apply rough_values hp (by omega) hv (by omega)
  intro p pp hd hn
  exact (hn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    (pp.dvd_of_dvd_pow hd))).elim

/-- An unbounded family of even composite terms with an odd prime factor. -/
theorem extras (n : ℕ) : ∃ q : ℕ, q.Prime ∧ 11 < q ∧ n < 2*q ∧ InSeq (2*q) ∧
    ¬ (2*q).Prime ∧ ∀ j : ℕ, 2*q ≠ 2^j := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (n+12)
  refine ⟨q,hp,by omega,by omega,prime_family hp (by omega) (.inr rfl),?_,?_⟩
  · intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp (dvd_mul_right 2 q)
    omega
  intro j he
  have hh : q ∣ 2^j := he ▸ dvd_mul_left q 2
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)
  omega

theorem cover_all : ∀ v : ℕ, ((∃ j : ℕ, 1 ≤ j ∧ v = 2 ^ j) ∨
    (v.Prime ∧ v ∉ ({3, 5, 7, 11} : Finset ℕ))) → InSeq v := by
  rintro v (⟨j,hj,rfl⟩|⟨hp,hv⟩)
  · exact powers j hj
  by_cases h : 11 < v
  · exact prime_family hp h (.inl rfl)
  have h' : ∀ p ≤ 11, Nat.Prime p → p ∉ ({3,5,7,11} : Finset ℕ) → p=2 := by
    decide +kernel
  rw [h' v (by omega) hp hv]
  exact powers 1 le_rfl

end PrimeTrack

-- Main target
theorem OMA.solution : type_of% @OMA.S_oeis_a363594.main :=
  PrimeTrack.cover_all
