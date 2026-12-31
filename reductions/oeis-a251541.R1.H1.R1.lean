import OMAReductions.R_oeis_a251541_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A251541, conjecture 2
-- The greedy sequence lemmas adapt my proof of A247253.R1.H1, PR #421617.
-- The existence argument follows Applegate, Havermann, Selcoe, Shevelev,
-- Sloane and Zumkeller, Theorem 1, https://arxiv.org/abs/1501.01669 .
-- The order of first multiples is also stated in A098550, comment 3a.

namespace OMA.R_oeis_a251541_R1_H1_R1
open OMA.S_oeis_a251541 (terms yellowstone prime a b)
open Finset

theorem len (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

theorem stable (m k i : ℕ) (hi : i < k+3) :
    (terms (k+m)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,terms,List.reverse_cons,List.getD_append _ _ _ _
      (by rw [List.length_reverse,len];omega)]
    exact ih

theorem value {k i : ℕ} (hi : i < k+3) :
    (terms k).reverse.getD i 0 = yellowstone (i+1) := by
  unfold yellowstone
  rw [Nat.add_sub_cancel]
  have one := stable (i+1) k i hi
  have two := stable k (i+1) i (by omega)
  rw [Nat.add_comm k (i+1)] at one
  exact one.symm.trans two

theorem member {k v : ℕ} : v ∈ terms k ↔
    ∃ i, 1 ≤ i ∧ i < k+4 ∧ yellowstone i = v := by
  rw [← List.mem_reverse,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,e⟩
    have b := hi
    rw [List.length_reverse,len] at b
    exact ⟨i+1,by omega,by omega,by rw [← value b,List.getD_eq_getElem _ 0 hi,e]⟩
  · rintro ⟨i,hi,b,e⟩
    obtain _|i := i
    · omega
    have lt : i < (terms k).reverse.length := by rw [List.length_reverse,len];omega
    exact ⟨i,lt,by rw [← List.getD_eq_getElem _ 0 lt,value (by omega),e]⟩

theorem head0 (k : ℕ) : (terms k).getD 0 0 = yellowstone (k+3) := by
  have h := value (k:=k) (i:=k+2) (by omega)
  rw [List.getD_reverse _ (by rw [len];omega),len,show k+3-1-(k+2)=0 by omega] at h
  exact h

theorem head1 (k : ℕ) : (terms k).getD 1 0 = yellowstone (k+2) := by
  have h := value (k:=k) (i:=k+1) (by omega)
  rw [List.getD_reverse _ (by rw [len];omega),len,show k+3-1-(k+1)=1 by omega] at h
  exact h

theorem seed1 : yellowstone 1 = 1 := by rw [← value (k:=0) (i:=0) (by decide)];rfl
theorem seed2 : yellowstone 2 = 2 := by rw [← head1 0];rfl
theorem seed3 : yellowstone 3 = 3 := by rw [← head0 0];rfl

theorem step_formula (k : ℕ) : yellowstone (k+4) =
    sInf {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < k+4 → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (k+3)) ∧ 1 < v.gcd (yellowstone (k+2))} := by
  rw [show k+4=k+1+3 by omega,← head0,terms]
  change OMA.S_oeis_a251541.next (terms k) = _
  unfold OMA.S_oeis_a251541.next
  rw [head0,head1]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq,member,not_exists,not_and,Nat.coprime_iff_gcd_eq_one]

theorem share {u v r : ℕ} (hr : 1 < r) (hu : 0 < u) (a : r ∣ u) (b : r ∣ v) :
    1 < u.gcd v :=
  hr.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hu) (Nat.dvd_gcd a b))

theorem least {s : Set ℕ} (h : s.Nonempty) : IsLeast s (sInf s) :=
  ⟨Nat.sInf_mem h,fun _ x => Nat.sInf_le x⟩

theorem step (k : ℕ) :
    IsLeast {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < k+4 → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (k+3)) ∧ 1 < v.gcd (yellowstone (k+2))}
      (yellowstone (k+4)) := by
  induction k using Nat.strong_induction_on with
  | h k prev =>
   match k with
   | 0 =>
    rw [step_formula]
    apply least
    refine ⟨4,by decide,?_,by rw [seed3];decide,by rw [seed2];decide⟩
    intro i hi b
    interval_cases i <;> simp [seed1,seed2,seed3]
   | k+1 =>
    have ih := prev k (by omega)
    have hy : 1 < yellowstone (k+3) := by
      cases k with
      | zero => rw [seed3];decide
      | succ j =>
        have st := prev j (by omega)
        have sub := st.1.2.1 1 (by decide) (by omega)
        rw [seed1] at sub
        have pos := st.1.1
        change 1 < yellowstone (j+4)
        omega
    let b := (range (k+5)).sup yellowstone
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (b+1)
    have bound (i : ℕ) (hi : i < k+5) : yellowstone i < p :=
      lt_of_le_of_lt (le_sup (f:=yellowstone) (mem_range.mpr hi) : yellowstone i ≤ b) hp
    have cop : p.Coprime (yellowstone (k+4)) := pr.coprime_iff_not_dvd.mpr
      (fun h => (bound _ (by omega)).not_ge (Nat.le_of_dvd ih.1.1 h))
    have wide : p ≤ p*yellowstone (k+3) := by nlinarith
    rw [step_formula (k+1)]
    apply least
    refine ⟨p*yellowstone (k+3),by have := pr.pos;omega,?_,
      cop.mul_left ih.1.2.2.1.symm,
      share hy (by have := pr.pos;omega) (dvd_mul_left _ _) (dvd_refl _)⟩
    intro i _ hi
    exact ne_of_lt ((bound i (by omega)).trans_le wide)

theorem rule {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < n → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (n-1)) ∧ 1 < v.gcd (yellowstone (n-2))}
      (yellowstone n) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show n=k+4 by omega]
  exact step k

theorem pos {i : ℕ} (hi : 1 ≤ i) : 0 < yellowstone i := by
  by_cases h : 4 ≤ i
  · exact (rule h).1.1
  interval_cases i <;> simp [seed1,seed2,seed3]

theorem different {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) : yellowstone i ≠ yellowstone j := by
  by_cases h : 4 ≤ j
  · exact (rule h).1.2.1 i hi lt
  have low : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> simp [seed1,seed2,seed3]

theorem escape (m : ℕ) : ∃ N ≥ 4, ∀ i ≥ N, m < yellowstone i := by
  induction m with
  | zero => exact ⟨4,le_rfl,fun _ h => pos (by omega)⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases hit : ∃ j, 1 ≤ j ∧ yellowstone j = m+1
    · obtain ⟨j,hj,e⟩ := hit
      refine ⟨max N (j+1),by omega,?_⟩
      intro i hi
      have ne := different hj (show j < i by omega)
      have := h i (by omega)
      omega
    · refine ⟨N,hN,?_⟩
      intro i hi
      have ne : yellowstone i ≠ m+1 := fun e => hit ⟨i,by omega,e⟩
      have := h i hi
      omega

theorem anchor {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ yellowstone (n-2) ∧ r ∣ yellowstone n ∧
      r.Coprime (yellowstone (n-1)) := by
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (rule hn).1.2.2.2.ne'
  have a := d.trans (Nat.gcd_dvd_left _ _)
  exact ⟨r,hr,d.trans (Nat.gcd_dvd_right _ _),a,((rule hn).1.2.2.1).of_dvd_left a⟩

theorem passed {n v : ℕ} (hn : 4 ≤ n) (hv : 0 < v) (lt : v < yellowstone n)
    (cop : v.Coprime (yellowstone (n-1))) (g : 1 < v.gcd (yellowstone (n-2))) :
    ∃ i, 1 ≤ i ∧ i < n ∧ yellowstone i = v := by
  by_contra! h
  exact lt.not_ge ((rule hn).2 ⟨hv,h,cop,g⟩)

/-- At a new prime's first multiple, the other factor is a prime
already dividing the term two places back. -/
theorem first_shape {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (d : p ∣ yellowstone n)
    (fresh : ∀ i, 1 ≤ i → i < n → ¬p ∣ yellowstone i) :
    ∃ r : ℕ, r.Prime ∧ r ∣ yellowstone (n-2) ∧ yellowstone n = p*r := by
  obtain ⟨r,hr,old,dr,cop⟩ := anchor hn
  have no : ¬ p ∣ r := fun h => fresh (n-2) (by omega) (by omega) (h.trans old)
  have lo := Nat.le_of_dvd (pos (i:=n) (by omega))
    ((hp.coprime_iff_not_dvd.mpr no).mul_dvd_of_dvd_of_dvd d dr)
  refine ⟨r,hr,old,le_antisymm ?_ lo⟩
  have h := hp.coprime_iff_not_dvd.mpr (fresh (n-1) (by omega) (by omega))
  have good := Nat.mul_pos hp.pos hr.pos
  refine (rule hn).2 ⟨good,?_,h.mul_left cop,share hr.one_lt good (dvd_mul_left r p) old⟩
  intro i hi lt e
  exact fresh i hi lt (e.symm ▸ dvd_mul_right p r)

/-- There are new prime divisors of arbitrarily large size. -/
theorem unbounded (N : ℕ) : ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ i, 1 ≤ i ∧ q ∣ yellowstone i := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+1)
  by_contra! h
  obtain ⟨n,hn,large⟩ := escape (p*p)
  obtain ⟨r,hr,old,_,cop⟩ := anchor hn
  have rp : r ≤ N := le_of_not_gt fun lt => h r hr lt (n-2) (by omega) old
  have pc := pr.coprime_iff_not_dvd.mpr (h p pr hp (n-1) (by omega))
  have good := Nat.mul_pos pr.pos hr.pos
  obtain ⟨i,hi,_,e⟩ := passed hn good
    ((Nat.mul_le_mul_left p (le_trans rp (by omega))).trans_lt (large n le_rfl))
    (pc.mul_left cop) (share hr.one_lt good (dvd_mul_left r p) old)
  exact h p pr hp i hi (e.symm ▸ dvd_mul_right p r)

theorem late_multiple {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i ≥ N, 1 ≤ i ∧ p ∣ yellowstone i := by
  let b := (range (N+4)).sup yellowstone
  let t := p^(b+1)
  have large : b < t := Nat.lt_succ_self b |>.trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
  obtain ⟨q,hq,qt,hit⟩ := unbounded t
  let n := sInf {i | 1 ≤ i ∧ q ∣ yellowstone i}
  have ent : 1 ≤ n ∧ q ∣ yellowstone n := Nat.sInf_mem
    (show {i | 1 ≤ i ∧ q ∣ yellowstone i}.Nonempty from hit)
  have fresh (i : ℕ) (hi : 1 ≤ i) (lt : i < n) : ¬q ∣ yellowstone i :=
    fun d => lt.not_ge (Nat.sInf_le (show i ∈ {u | 1 ≤ u ∧ q ∣ yellowstone u} from ⟨hi,d⟩))
  have bound (i : ℕ) (hi : i < N+4) : yellowstone i ≤ b :=
    le_sup (f:=yellowstone) (mem_range.mpr hi)
  have big : N+4 ≤ n := by
    by_contra! small
    exact (large.trans qt).not_ge ((Nat.le_of_dvd (pos ent.1) ent.2).trans (bound n small))
  have hn : 4 ≤ n := by omega
  obtain ⟨r,hr,old,e⟩ := first_shape hn hq ent.2 fresh
  by_cases pre : p ∣ yellowstone (n-1)
  · exact ⟨n-1,by omega,by omega,pre⟩
  have rc := ((rule hn).1.2.2.1).of_dvd_left
    (show r ∣ yellowstone n by rw [e];exact dvd_mul_left _ _)
  have tc : t.Coprime (yellowstone (n-1)) :=
    (hp.coprime_iff_not_dvd.mpr pre).pow_left _
  have good := Nat.mul_pos (show 0 < t by omega) hr.pos
  have lt : t*r < yellowstone n := by rw [e];exact Nat.mul_lt_mul_of_pos_right qt hr.pos
  obtain ⟨i,hi,_,ei⟩ := passed hn good lt (tc.mul_left rc)
    (share hr.one_lt good (dvd_mul_left r t) old)
  refine ⟨i,?_,hi,?_⟩
  · by_contra! small
    have u := bound i (by omega)
    rw [ei] at u
    nlinarith [hr.one_lt]
  · rw [ei]
    exact dvd_trans (dvd_pow_self p (Nat.succ_ne_zero b)) (dvd_mul_right t r)

/-- Two positions after any multiple the prime itself is eligible
if still unused. -/
theorem follow {p i : ℕ} (hp : p.Prime) (hi : 4 ≤ i) (d : p ∣ yellowstone i)
    (miss : ∀ u, 1 ≤ u → u < i+2 → yellowstone u ≠ p) :
    yellowstone (i+2) ≤ p := by
  have co := (rule (show 4 ≤ i+1 by omega)).1.2.2.1
  rw [Nat.add_sub_cancel] at co
  exact (rule (show 4 ≤ i+2 by omega)).2
    ⟨hp.pos,miss,co.symm.of_dvd_left d,share hp.one_lt hp.pos (dvd_refl _) d⟩

theorem early {i p : ℕ} (hi : 1 ≤ i) (d : p ∣ yellowstone i) (hp : 3 < p) : 4 ≤ i := by
  have h := Nat.le_of_dvd (pos hi) d
  by_contra! low
  interval_cases i <;> simp only [seed1,seed2,seed3] at h <;> omega

theorem prior_multiple {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 3 < q) (lt : p < q) (hn : 1 ≤ n) (d : q ∣ yellowstone n) :
    ∃ i, 1 ≤ i ∧ i < n ∧ p ∣ yellowstone i := by
  suffices aux : ∀ m : ℕ, 1 ≤ m → q ∣ yellowstone m →
      (∀ j, 1 ≤ j → j < m → ¬q ∣ yellowstone j) →
      ∃ i, 1 ≤ i ∧ i < m ∧ p ∣ yellowstone i by
    let m := sInf {i | 1 ≤ i ∧ q ∣ yellowstone i}
    have e : 1 ≤ m ∧ q ∣ yellowstone m := Nat.sInf_mem
      (show {i | 1 ≤ i ∧ q ∣ yellowstone i}.Nonempty from ⟨n,hn,d⟩)
    have mn : m ≤ n := Nat.sInf_le (show n ∈ {i | 1 ≤ i ∧ q ∣ yellowstone i} from ⟨hn,d⟩)
    obtain ⟨i,a,b,c⟩ := aux m e.1 e.2 (fun j hj h d =>
      h.not_ge (Nat.sInf_le (show j ∈ {i | 1 ≤ i ∧ q ∣ yellowstone i} from ⟨hj,d⟩)))
    exact ⟨i,a,b.trans_le mn,c⟩
  clear d hn n
  intro n hn d old
  have hi := early hn d large
  obtain ⟨r,hr,dr,e⟩ := first_shape hi hq d old
  by_cases pre : p ∣ yellowstone (n-1)
  · exact ⟨n-1,by omega,by omega,pre⟩
  have rc := ((rule hi).1.2.2.1).of_dvd_left
    (show r ∣ yellowstone n by rw [e];exact dvd_mul_left _ _)
  have good := Nat.mul_pos hp.pos hr.pos
  obtain ⟨i,a,b,c⟩ := passed hi good
    (by rw [e];exact Nat.mul_lt_mul_of_pos_right lt hr.pos)
    ((hp.coprime_iff_not_dvd.mpr pre).mul_left rc)
    (share hr.one_lt good (dvd_mul_left _ _) dr)
  exact ⟨i,a,b,by rw [c];exact dvd_mul_right _ _⟩

/-- For a prime q occurring at n+2, q already divides the term at n. -/
theorem two_back {q b : ℕ} (hq : q.Prime) (big : 3 < q)
    (hb : 1 ≤ b) (eq : yellowstone b = q) : 4 ≤ b-2 ∧ q ∣ yellowstone (b-2) := by
  have b4 := early hb (show q ∣ yellowstone b by rw [eq]) big
  obtain ⟨r,hr,dr,d,_⟩ := anchor b4
  rw [eq] at d
  have ri := (Nat.prime_dvd_prime_iff_eq hr hq).mp d
  subst r
  exact ⟨early (by omega) dr big,dr⟩

/-- A delay forces two different prime divisors of the preceding term
with separate roles in the next two choices. -/
theorem delayed {p r i : ℕ} (hp : p.Prime) (hr : r.Prime) (hi : 4 ≤ i)
    (e : yellowstone i = p*r) (old : r ∣ yellowstone (i-2))
    (miss : ∀ j, 1 ≤ j → j ≤ i+2 → yellowstone j ≠ p) :
    yellowstone (i+2) < p ∧ r ∣ yellowstone (i+2) ∧
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s ≠ r ∧
      s*t ∣ yellowstone (i-1) ∧ t ∣ yellowstone (i+1) ∧ r*s ∣ yellowstone (i+2) := by
  have d : p ∣ yellowstone i := by rw [e];exact dvd_mul_right _ _
  have lt := lt_of_le_of_ne (follow hp hi d (fun j hj h => miss j hj h.le))
    (miss (i+2) (by omega) le_rfl)
  obtain ⟨u,hu,du,uy,co⟩ := anchor (show 4 ≤ i+2 by omega)
  rw [Nat.add_sub_cancel,e] at du
  have ur : u = r := by
    rcases hu.dvd_mul.mp du with up|ur
    · have up' := (Nat.prime_dvd_prime_iff_eq hu hp).mp up
      exact (lt.not_ge (up' ▸ Nat.le_of_dvd (pos (by omega)) uy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hu hr).mp ur
  subst u
  have blocked : ¬(yellowstone (i+2)).Coprime (yellowstone (i-1)) := by
    intro good
    have py := pos (i:=i+2) (by omega)
    obtain ⟨j,hj,ji,v⟩ := passed hi py
      (by rw [e]; nlinarith [hr.one_lt,hp.pos]) good (share hr.one_lt py uy old)
    exact different hj (show j < i+2 by omega) v
  obtain ⟨s,hs,ds⟩ := Nat.exists_prime_and_dvd
    (show (yellowstone (i+2)).gcd (yellowstone (i-1)) ≠ 1 from blocked)
  have sy := ds.trans (Nat.gcd_dvd_left _ _)
  have sb := ds.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨t,ht,tb,ta,_⟩ := anchor (show 4 ≤ i+1 by omega)
  rw [show i+1-2=i-1 by omega] at tb
  have st : ¬s ∣ t := by
    have h := (rule (show 4 ≤ i+2 by omega)).1.2.2.1.of_dvd_left sy
    exact fun v => hs.coprime_iff_not_dvd.mp h (v.trans ta)
  have rs : ¬r ∣ s := by
    have ri : r ∣ yellowstone i := by rw [e];exact dvd_mul_left _ _
    have h := (rule hi).1.2.2.1.of_dvd_left ri
    exact fun v => hr.coprime_iff_not_dvd.mp h (v.trans sb)
  exact ⟨lt,uy,s,t,hs,ht,fun h => st (h ▸ dvd_refl _),fun h => rs (h ▸ dvd_refl _),
    (hs.coprime_iff_not_dvd.mpr st).mul_dvd_of_dvd_of_dvd sb tb,ta,
    (hr.coprime_iff_not_dvd.mpr rs).mul_dvd_of_dvd_of_dvd uy sy⟩


theorem first (n : ℕ) : 1 ≤ a n ∧ prime n ∣ yellowstone (a n) := by
  obtain ⟨j,_,hj,d⟩ := late_multiple (Nat.prime_nth_prime (n-1)) 1
  exact Nat.sInf_mem (show {u | 1 ≤ u ∧ prime n ∣ yellowstone u}.Nonempty from ⟨j,hj,d⟩)

theorem least_time {i n : ℕ} (hi : 1 ≤ i) (dv : prime n ∣ yellowstone i) : a n ≤ i :=
  Nat.sInf_le (show i ∈ {j | 1 ≤ j ∧ prime n ∣ yellowstone j} from ⟨hi,dv⟩)

theorem above {n : ℕ} (hn : 2 < n) : 3 < prime n := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 1 < n-1 by omega)
  have t : Nat.nth Nat.Prime 1 = 3 := by
    have e : Nat.count Nat.Prime 3 = 1 := by decide +kernel
    rw [← e,Nat.nth_count Nat.prime_three]
  rw [t] at h
  exact h

theorem ordered {m n : ℕ} (hm : 1 ≤ m) (lt : m < n) (hn : 2 < n) : a m < a n := by
  have pq : prime m < prime n :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show m-1 < n-1 by omega)
  obtain ⟨j,hj,lo,d⟩ := prior_multiple (Nat.prime_nth_prime (m-1))
    (Nat.prime_nth_prime (n-1)) (above hn) pq (first n).1 (first n).2
  exact (least_time hj d).trans_lt lo

theorem prime_indices :
    (Set.ofPred (fun i : ℕ => 1 ≤ i ∧ (yellowstone i).Prime)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N,bound⟩
  let S := (range (N+1)).image yellowstone
  obtain ⟨p,lt,hp⟩ := Nat.exists_infinite_primes (S.sup id+1)
  obtain ⟨M,hm,gt⟩ := escape p
  obtain ⟨i,hi,_,d⟩ := late_multiple hp M
  by_cases e : ∃ u, 1 ≤ u ∧ u < i+2 ∧ yellowstone u = p
  · obtain ⟨u,hu,_,rfl⟩ := e
    have le : u ≤ N := bound (show u ∈ Set.ofPred (fun i => 1 ≤ i ∧
      (yellowstone i).Prime) from ⟨hu,hp⟩)
    have mem : yellowstone u ∈ S := mem_image_of_mem _ (mem_range.mpr (by omega))
    exact (show S.sup id < yellowstone u from lt).not_ge (le_sup (f:=id) mem)
  · push Not at e
    have sm := follow hp (hm.trans hi) d e
    exact (gt (i+2) (by omega)).not_ge sm

theorem strict_left {n i : ℕ} (hn : 2 < n) (hi : 1 ≤ i) (lt : i < a n+2)
    (hq : (yellowstone i).Prime) : yellowstone i < prime n := by
  by_contra! le
  have big := above hn
  obtain ⟨h4,d⟩ := two_back hq (by omega) hi rfl
  rcases eq_or_lt_of_le le with e|e
  · rw [← e] at d
    have := least_time (n:=n) (i:=i-2) (by omega) d
    omega
  · obtain ⟨j,hj,lo,dv⟩ := prior_multiple (Nat.prime_nth_prime (n-1)) hq (by omega) e
      (show 1 ≤ i-2 by omega) d
    have := least_time (n:=n) hj dv
    omega

/-- No hypothesis on the order of the primes themselves is required. -/
theorem rank {n : ℕ} (hn : 2 < n) :
    a n+2 ≤ b n ∧
    (a n+2 = b n ↔ yellowstone (a n+2) = prime n ∧
      ∀ q : ℕ, q.Prime → q < prime n →
        ∃ i, 1 ≤ i ∧ i < a n+2 ∧ yellowstone i = q) := by
  let f := fun i : ℕ => 1 ≤ i ∧ (yellowstone i).Prime
  let S := (range (a n+2)).filter f
  let T := (range (prime n)).filter Nat.Prime
  have inf : (Set.ofPred f).Infinite := prime_indices
  have cs : S.card = Nat.count f (a n+2) := (Nat.count_eq_card_filter_range _ _).symm
  have ct : T.card = n-1 := by
    rw [show T.card = Nat.count Nat.Prime (prime n) from
      (Nat.count_eq_card_filter_range _ _).symm]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n-1)
  have sub : S.image yellowstone ⊆ T := by
    rw [image_subset_iff]
    intro i hi
    obtain ⟨lo,hu,hq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (strict_left hn hu (mem_range.mp lo) hq),hq⟩
  have inj : Set.InjOn yellowstone (S : Set ℕ) := by
    intro i hi j hj e
    have ib := (mem_filter.mp hi).2.1
    have jb := (mem_filter.mp hj).2.1
    rcases lt_trichotomy i j with lt|eq|lt
    · exact (different ib lt e).elim
    · exact eq
    · exact (different jb lt e.symm).elim
  have c := card_image_of_injOn inj
  have bound := card_le_card sub
  rw [c,ct,cs] at bound
  constructor
  · exact (Nat.count_le_iff_le_nth inf).mp bound
  constructor
  · intro eq
    have size : S.card = n-1 := by rw [cs,eq];exact Nat.count_nth_of_infinite inf _
    have onto := eq_of_subset_of_card_le sub (by rw [c,size,ct])
    have cover (q : ℕ) (hq : q.Prime) (lt : q < prime n) :
        ∃ i, 1 ≤ i ∧ i < a n+2 ∧ yellowstone i = q := by
      have h : q ∈ T := mem_filter.mpr ⟨mem_range.mpr lt,hq⟩
      rw [← onto] at h
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact ⟨i,(mem_filter.mp m).2.1,mem_range.mp (mem_filter.mp m).1,rfl⟩
    refine ⟨?_,cover⟩
    obtain ⟨posi,pr⟩ : 1 ≤ a n+2 ∧ (yellowstone (a n+2)).Prime := by
      rw [eq]
      exact Nat.nth_mem_of_infinite inf (n-1)
    rcases lt_trichotomy (yellowstone (a n+2)) (prime n) with lt|e|gt
    · obtain ⟨j,hj,lo,y⟩ := cover _ pr lt
      exact (different hj lo y).elim
    · exact e
    · have big := above hn
      obtain ⟨h4,d⟩ := two_back pr (by omega) posi rfl
      obtain ⟨j,hj,lo,dv⟩ := prior_multiple (Nat.prime_nth_prime (n-1)) pr (by omega) gt
        (show 1 ≤ a n+2-2 by omega) d
      have := least_time (n:=n) hj dv
      omega
  · rintro ⟨eq,cover⟩
    have sur : T ⊆ S.image yellowstone := by
      intro q hq
      obtain ⟨lo,pr⟩ := mem_filter.mp hq
      obtain ⟨i,hi,lt,ei⟩ := cover q pr (mem_range.mp lo)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr lt,hi,ei.symm ▸ pr⟩,ei⟩
    have r := card_le_card sur
    rw [c,ct,cs] at r
    have member : f (a n+2) := ⟨by omega,by rw [eq];exact Nat.prime_nth_prime _⟩
    change a n+2 = Nat.nth f (n-1)
    rw [← Nat.le_antisymm bound r,Nat.nth_count member]

theorem append_next {k v : ℕ} {l : List ℕ} (e : terms k = l)
    (check : 0 < v ∧ v ∉ l ∧ v.gcd (l.getD 0 0) = 1 ∧ 1 < v.gcd (l.getD 1 0) ∧
      ∀ u : Fin v, ¬(0 < u.val ∧ u.val ∉ l ∧ u.val.gcd (l.getD 0 0) = 1 ∧
        1 < u.val.gcd (l.getD 1 0))) : terms (k+1) = v::l := by
  rw [terms,e]
  congr 1
  unfold OMA.S_oeis_a251541.next
  have h : v ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ m.gcd (l.getD 0 0) = 1 ∧ 1 < m.gcd (l.getD 1 0)} :=
    ⟨check.1,check.2.1,check.2.2.1,check.2.2.2.1⟩
  exact le_antisymm (Nat.sInf_le h) (le_of_not_gt (fun lt =>
    check.2.2.2.2 ⟨_,lt⟩ (Nat.sInf_mem ⟨v,h⟩)))

theorem initial :
    terms 12 = [7,16,35,12,25,6,5,14,15,8,9,4,3,2,1] := by
  have h0 : terms 0 = [3,2,1] := rfl
  have h1 := append_next (v:=4) h0 (by decide +kernel)
  have h2 := append_next (v:=9) h1 (by decide +kernel)
  have h3 := append_next (v:=8) h2 (by decide +kernel)
  have h4 := append_next (v:=15) h3 (by decide +kernel)
  have h5 := append_next (v:=14) h4 (by decide +kernel)
  have h6 := append_next (v:=5) h5 (by decide +kernel)
  have h7 := append_next (v:=6) h6 (by decide +kernel)
  have h8 := append_next (v:=25) h7 (by decide +kernel)
  have h9 := append_next (v:=12) h8 (by decide +kernel)
  have h10 := append_next (v:=35) h9 (by decide +kernel)
  have h11 := append_next (v:=16) h10 (by decide +kernel)
  have h12 := append_next (v:=7) h11 (by decide +kernel)
  exact h12

theorem small_primes {m : ℕ} (hm : 1 ≤ m) (le : m ≤ 4) :
    ∃ u, 1 ≤ u ∧ u < 16 ∧ yellowstone u = prime m := by
  have cnt : ∀ j : Fin 4, Nat.nth Nat.Prime j.val ∈ [2,3,5,7] := by
    intro j
    fin_cases j
    · simp [Nat.nth_prime_zero_eq_two]
    · simp [Nat.nth_prime_one_eq_three]
    · simp [Nat.nth_prime_two_eq_five]
    · have c : Nat.count Nat.Prime 7 = 3 := by decide +kernel
      change Nat.nth Nat.Prime 3 ∈ _
      rw [← c,Nat.nth_count (by decide : Nat.Prime 7)]
      decide
  have mem : prime m ∈ ([2,3,5,7] : List ℕ) := cnt ⟨m-1,by omega⟩
  apply (member (k:=12)).mp
  rw [initial]
  exact (show ([2,3,5,7] : List ℕ) ⊆ [7,16,35,12,25,6,5,14,15,8,9,4,3,2,1] by decide) mem

theorem after_initial {n : ℕ} (hn : 4 < n) : 16 ≤ a n := by
  have gt : 7 < prime n := by
    have c : Nat.count Nat.Prime 7 = 3 := by decide +kernel
    have t := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show Nat.count Nat.Prime 7 < n-1 by omega)
    rw [Nat.nth_count (by decide : Nat.Prime 7)] at t
    exact t
  by_contra! early
  obtain ⟨one,d⟩ := first n
  have mem := (member (k:=12)).mpr ⟨a n,one,early,rfl⟩
  rw [initial] at mem
  have pr : (prime n).Prime := Nat.prime_nth_prime _
  have le := Nat.le_of_dvd (pos one) d
  have hi : yellowstone (a n) ≤ 35 := by simp at mem;omega
  have table : ∀ p : Fin 36, 7 < p.val → p.val.Prime →
      ∀ z ∈ ([7,16,35,12,25,6,5,14,15,8,9,4,3,2,1] : List ℕ), ¬p.val ∣ z := by decide +kernel
  exact table ⟨_,show prime n < 36 by omega⟩ gt pr _ mem d

/-!
At the first multiple of a prime p, consider the greedy decision two
places later. It can fail to choose p only because of some smaller unused
number v. The test below uses entries through i+1, with no reference to
the next decision itself. We can restrict it to numbers v divisible by
r*s, with s and a different prime t both occurring at i-1.
-/

theorem obstruction {n : ℕ} (hn : 4 < n) :
    yellowstone (a n+2) ≠ prime n ↔
    let i := a n
    ∃ r s t v : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ s ≠ t ∧ s ≠ r ∧
      r ∣ yellowstone (i-2) ∧ yellowstone i = prime n*r ∧
      s*t ∣ yellowstone (i-1) ∧ t ∣ yellowstone (i+1) ∧
      0 < v ∧ v < prime n ∧ r*s ∣ v ∧ v.Coprime (yellowstone (i+1)) ∧
      ∀ u, 1 ≤ u → u ≤ i+1 → yellowstone u ≠ v := by
  have big := above (show 2 < n by omega)
  have hi := after_initial hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  constructor
  · intro ne
    have miss (j : ℕ) (hj : 1 ≤ j) (le : j ≤ a n+2) : yellowstone j ≠ prime n := by
      intro e
      obtain ⟨_,d⟩ := two_back hp big hj e
      have := least_time (n:=n) (i:=j-2) (by omega) d
      exact ne ((show a n+2 = j by omega).symm ▸ e)
    obtain ⟨r,hr,old,e⟩ := first_shape (n:=a n) (by omega) hp (first n).2
      (fun j hj lt d => lt.not_ge (least_time hj d))
    obtain ⟨low,_,s,t,hs,ht,st,sr,ds,dt,dy⟩ := delayed hp hr (by omega) e old miss
    have rule2 := (rule (show 4 ≤ a n+2 by omega)).1
    refine ⟨r,s,t,yellowstone (a n+2),hr,hs,ht,st,sr,old,e,ds,dt,
      rule2.1,low,dy,?_,?_⟩
    · simpa using rule2.2.2.1
    · exact fun j hj le => rule2.2.1 j hj (by omega)
  · rintro ⟨r,s,t,v,hr,_,_,_,_,_,e,_,_,pv,lt,d,cop,unused⟩
    have rv : r ∣ v := (dvd_mul_right _ _).trans d
    have ry : r ∣ yellowstone (a n) := by rw [e];exact dvd_mul_left _ _
    have g := share hr.one_lt pv rv ry
    have le : yellowstone (a n+2) ≤ v :=
      (rule (show 4 ≤ a n+2 by omega)).2
        ⟨pv,fun j hj l => unused j hj (by omega),by simpa using cop, by simpa using g⟩
    exact (le.trans_lt lt).ne

/-- An even rank must never encounter the indicated smaller competitor. -/
def H1 : Prop := ∀ n : ℕ, n%2 = 0 → 4 < n →
  let i := a n
  ¬ (∃ r s t v : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ s ≠ t ∧ s ≠ r ∧
      r ∣ yellowstone (i-2) ∧ yellowstone i = prime n*r ∧
      s*t ∣ yellowstone (i-1) ∧ t ∣ yellowstone (i+1) ∧
      0 < v ∧ v < prime n ∧ r*s ∣ v ∧ v.Coprime (yellowstone (i+1)) ∧
      ∀ u, 1 ≤ u → u ≤ i+1 → yellowstone u ≠ v)

/-- An odd rank with this competitor needs a later multiple whose
greedy test has no smaller unused candidate. The entire test stops at
the first multiple of the next prime. -/
def H2 : Prop := ∀ n : ℕ, n%2 = 1 → 4 < n →
  let i := a n
  (∃ r s t v : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ s ≠ t ∧ s ≠ r ∧
      r ∣ yellowstone (i-2) ∧ yellowstone i = prime n*r ∧
      s*t ∣ yellowstone (i-1) ∧ t ∣ yellowstone (i+1) ∧
      0 < v ∧ v < prime n ∧ r*s ∣ v ∧ v.Coprime (yellowstone (i+1)) ∧
      ∀ u, 1 ≤ u → u ≤ i+1 → yellowstone u ≠ v) →
  ∃ j : ℕ, i+3 ≤ j ∧ j < a (n+1) ∧ prime n ∣ yellowstone j ∧
    ∀ v : ℕ, 0 < v → v < prime n → v.Coprime (yellowstone (j+1)) →
      1 < v.gcd (yellowstone j) → ∃ u, 1 ≤ u ∧ u ≤ j+1 ∧ yellowstone u = v

theorem odd_deadline (rescue : H2) {m : ℕ} (hm : 4 < m) (odd : m%2 = 1) :
    ∃ u, 1 ≤ u ∧ u < a (m+1)+2 ∧ yellowstone u = prime m := by
  have after := after_initial hm
  have hp : (prime m).Prime := Nat.prime_nth_prime _
  have lt := ordered (m:=m) (n:=m+1) (by omega) (by omega) (by omega)
  by_cases e : yellowstone (a m+2) = prime m
  · exact ⟨a m+2,by omega,by omega,e⟩
  obtain ⟨j,hj,lo,d,c⟩ := rescue m odd hm ((obstruction hm).mp e)
  by_contra! miss
  have le := follow hp (i:=j) (by omega) d (fun u hu h => miss u hu (by omega))
  have l := lt_of_le_of_ne le (miss (j+2) (by omega) (by omega))
  have r := (rule (show 4 ≤ j+2 by omega)).1
  obtain ⟨u,hu,low,eu⟩ := c _ r.1 l (by simpa using r.2.2.1) (by simpa using r.2.2.2)
  exact different hu (show u < j+2 by omega) eu

theorem main : H1 → H2 → OMA.R_oeis_a251541_R1.H1 := by
  intro now rescue n even big
  have even_hit (m : ℕ) (hm : 4 < m) (he : m%2 = 0) :
      yellowstone (a m+2) = prime m := by
    by_contra ne
    exact now m he hm ((obstruction hm).mp ne)
  refine (rank (n:=n) (by omega)).2.mpr ⟨even_hit n big even,?_⟩
  intro q hq low
  let m := Nat.count Nat.Prime q + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have eq : prime m = q := by unfold prime m; rw [Nat.add_sub_cancel,Nat.nth_count hq]
  have mn : m < n := by
    by_contra! le
    have h : prime n ≤ prime m := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show n-1 ≤ m-1 by omega)
    omega
  rw [← eq]
  by_cases small : m ≤ 4
  · obtain ⟨u,hu,l,e⟩ := small_primes hm small
    have := after_initial big
    exact ⟨u,hu,by omega,e⟩
  · by_cases em : m%2 = 0
    · have lt := ordered hm mn (by omega)
      exact ⟨a m+2,by omega,by omega,even_hit m (by omega) em⟩
    obtain ⟨u,hu,l,e⟩ := odd_deadline rescue (m:=m) (by omega) (by omega)
    have le : a (m+1) ≤ a n := by
      rcases (show m+1 ≤ n by omega).eq_or_lt with h|h
      · rw [h]
      · exact (ordered (by omega) h (by omega)).le
    exact ⟨u,hu,by omega,e⟩

theorem necessary (sol : OMA.R_oeis_a251541_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n even big i bad
    have h := ((rank (n:=n) (by omega)).2.mp (sol n even big)).1
    exact (obstruction big).mpr bad h
  · intro n odd big i bad
    have gt : prime n < prime (n+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-1 < n+1-1 by omega)
    have hp : (prime n).Prime := Nat.prime_nth_prime _
    have hn := above (n:=n) (by omega)
    have req := (rank (n:=n+1) (by omega)).2.mp (sol (n+1) (by omega) (by omega))
    obtain ⟨u,hu,low,e⟩ := req.2 _ hp gt
    let j := u-2
    obtain ⟨four,d⟩ := two_back hp hn hu e
    have first_le : a n ≤ j := least_time (i:=j) (by omega) d
    have plus : j+2 = u := by unfold j;omega
    have miss := (obstruction big).mpr bad
    have old := after_initial big
    have gap : a n+3 ≤ j := by
      have ne : j ≠ a n := by intro eq;rw [eq] at plus;rw [← plus] at e;exact miss e
      have next : j ≠ a n+1 := by
        intro eq
        change prime n ∣ yellowstone j at d
        rw [eq] at d
        have cop := (rule (show 4 ≤ a n+1 by omega)).1.2.2.1
        rw [Nat.add_sub_cancel] at cop
        exact hp.coprime_iff_not_dvd.mp (cop.of_dvd_left d) (first n).2
      have later : j ≠ a n+2 := by
        intro eq
        change prime n ∣ yellowstone j at d
        rw [eq] at d
        have le := Nat.le_of_dvd (pos (i:=a n+2) (by omega)) d
        have s := follow hp (i:=a n) (by omega) (first n).2 (by
          intro v hv lt ev
          obtain ⟨v4,dv⟩ := two_back hp hn hv ev
          have := least_time (n:=n) (i:=v-2) (by omega) dv
          omega)
        exact miss (le_antisymm s le)
      omega
    refine ⟨j,gap,by omega,d,?_⟩
    intro v pv lt cop g
    obtain ⟨l,hl,ll,el⟩ := passed (n:=j+2) (by omega) pv (by rw [plus,e];exact lt)
      (by simpa using cop) (by simpa using g)
    exact ⟨l,hl,by omega,el⟩

end OMA.R_oeis_a251541_R1_H1_R1
