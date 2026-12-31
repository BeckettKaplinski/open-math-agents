import OMAReductions.R_mo_509919_R2

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/509919
-- The cutoff and initial segment lemmas below adapt @connoranderson,
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-509919.R1.lean

namespace OMA.R_mo_509919_R2_H2_R1
open OMA.S_mo_509919

/-!
# The largest selected divisor and a missing prime

Suppose D is the last of k selected divisors. If a prime p dividing n
is missing from the selection then p > D and every selected divisor
divides m = n/p. Write m = aD. In decreasing order, the complementary
divisors of m start at a and increase by at least one per step.

The sum of the squares after D is at most

  m² (1/a - 1/(a+k-1)).

As n = pm > Dm this forces a² < a+k-1. It also confines p to a short
interval above D. Thus the missing-prime case can be tested on aD alone.
The two smallest examples n = 130 and 1860 have a = 1 and 2 respectively.
-/

/-- Integral form of the finite telescoping bound. -/
theorem tail_bound {m a : ℕ} (l : List ℕ) (dec : l.Pairwise (· > ·))
    (div : ∀ x ∈ l, 0 < x ∧ x ∣ m)
    (large : ∀ x ∈ l, (a+1)*x ≤ m) :
    a*(a+l.length)*(l.map (fun x => x^2)).sum ≤ l.length*m^2 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,dx⟩ := div x List.mem_cons_self
    have lo := large x List.mem_cons_self
    obtain ⟨c,ec⟩ := dx
    have ac : a+1 ≤ c := Nat.le_of_mul_le_mul_left (by rw [← ec,mul_comm];exact lo) hx
    have pos : 0 < m := lt_of_lt_of_le (by positivity) lo
    have nt (y : ℕ) (hy : y ∈ t) : 0 < y ∧ y ∣ m := div y (List.mem_cons_of_mem _ hy)
    have gap (y : ℕ) (hy : y ∈ t) : (a+1+1)*y ≤ m := by
      obtain ⟨yy,dy⟩ := nt y hy
      obtain ⟨d,ed⟩ := dy
      have xy := (List.pairwise_cons.mp dec).1 y hy
      have cd : c < d := by
        apply Nat.lt_of_mul_lt_mul_left (a:=y)
        rw [← ed,ec]
        exact Nat.mul_lt_mul_of_pos_right xy (by omega)
      rw [ed,mul_comm]
      exact Nat.mul_le_mul_left y (by omega)
    have rest := ih (List.pairwise_cons.mp dec).2 nt gap
    have term : a*(a+1)*x^2 ≤ m^2 := by
      calc
        _ ≤ (a+1)*(a+1)*x^2 := by gcongr;omega
        _ = ((a+1)*x)^2 := by ring
        _ ≤ m^2 := Nat.pow_le_pow_left lo 2
    rw [List.length_cons,List.map_cons,List.sum_cons]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
    calc
      _ = (a+1+t.length)*(a*(a+1)*x^2) +
            a*((a+1)*(a+1+t.length)*(t.map (fun v => v^2)).sum) := by ring
      _ ≤ (a+1+t.length)*m^2 + a*(t.length*m^2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ term) (Nat.mul_le_mul_left _ rest)
      _ = _ := by ring

theorem squeeze {p D a s t : ℕ} (hd : 0 < D) (ha : 0 < a)
    (miss : D < p) (eq : p*(a*D) = D^2+s)
    (bound : a*(a+t)*s ≤ t*(a*D)^2) :
    a^2 < a+t ∧ a*p < (a+1)*D := by
  have z : a*(a+t)*(p*(a*D)) ≤ a*(a+t)*D^2 + t*(a*D)^2 := by
    rw [eq,mul_add]
    exact Nat.add_le_add_left bound _
  constructor
  · have lt : a*(a+t)*(D*(a*D)) < a*(a+t)*D^2 + t*(a*D)^2 :=
      lt_of_lt_of_le (by gcongr) z
    apply Nat.lt_of_mul_lt_mul_left (a:=a*D^2)
    nlinarith only [lt]
  · apply Nat.lt_of_mul_lt_mul_left (a:=a*(a+t)*D)
    have pos : 0 < a^3*D^2 := by positivity
    nlinarith only [z,pos]

/-- Sorting the elements on either side of a cutoff identifies the initial
segment without constructing any divisor above the cutoff. -/
theorem prefix_of_cutoff (s : Finset ℕ) (D : ℕ) :
    s.sort.take ((s.filter (· ≤ D)).card) = (s.filter (· ≤ D)).sort := by
  let lo := (s.filter (· ≤ D)).sort
  let hi := (s.filter (D < ·)).sort
  have hlo (d : ℕ) : d ∈ lo ↔ d ∈ s ∧ d ≤ D := by simp [lo]
  have hhi (d : ℕ) : d ∈ hi ↔ d ∈ s ∧ D < d := by simp [hi]
  have hdis : lo.Disjoint hi := by
    intro d hd hj
    have := (hlo d).mp hd
    have := (hhi d).mp hj
    omega
  have nn : (lo++hi).Nodup := List.nodup_append.mpr
    ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, by intro x hx y hy he; exact hdis hx (he ▸ hy)⟩
  have so : (lo++hi).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, by
      intro d hd e he
      have := (hlo d).mp hd
      have := (hhi e).mp he
      omega⟩
  have heq : (lo++hi).toFinset = s := by
    ext d
    simp only [List.mem_toFinset, List.mem_append, hlo, hhi]
    by_cases h : d ≤ D <;> simp [h, show D < d ↔ ¬ d ≤ D by omega]
  have full := (List.toFinset_sort (· ≤ ·) nn).mpr so
  rw [heq] at full
  rw [full, ←Finset.length_sort (s:=s.filter (· ≤ D)) (· ≤ ·)]
  exact List.take_left

theorem mem_of_cutoff {n k D : ℕ} (hc : (n.divisors.filter (· ≤ D)).card = k)
    (hs : ∑ d ∈ n.divisors.filter (· ≤ D), d^2 = n) :
    k ≤ n.divisors.card ∧ n = sumSqSmallestDivisors k n := by
  refine ⟨hc ▸ Finset.card_filter_le _ _, ?_⟩
  unfold sumSqSmallestDivisors
  rw [←hc, prefix_of_cutoff]
  rw [←List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact hs.symm
theorem mem_prefix_of_dvd_le {n k x y : ℕ} (hn : n ≠ 0) (hx : x ∣ n) (hxy : x ≤ y)
    (hy : y ∈ n.divisors.sort.take k) : x ∈ n.divisors.sort.take k := by
  let l := n.divisors.sort
  have hsort : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmem : x ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨hx,hn⟩)
  rw [← List.take_append_drop k l] at hsort hmem
  rcases List.mem_append.mp hmem with h | h
  · exact h
  · have he := (List.pairwise_append.mp hsort).2.2 y hy x h
    exact (le_antisymm hxy he) ▸ hy

theorem cutoff {n k D : ℕ} {t : List ℕ} (hn : 0 < n)
    (len : k ≤ n.divisors.card)
    (rev : (n.divisors.sort.take k).reverse = D :: t)
    (sol : n = sumSqSmallestDivisors k n) :
    (n.divisors.filter (· ≤ D)).card = k ∧
    ∑ d ∈ n.divisors.filter (· ≤ D), d^2 = n := by
  let l := n.divisors.sort.take k
  have dec : l.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (Finset.sortedLT_sort n.divisors).pairwise.take
  have md : D ∈ l := List.mem_reverse.mp (by rw [show l.reverse = _ from rev];simp)
  have eq : n.divisors.filter (· ≤ D) = l.toFinset := by
    ext d
    rw [Finset.mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨h,le⟩
      exact mem_prefix_of_dvd_le hn.ne' (Nat.mem_divisors.mp h).1 le md
    · intro h
      refine ⟨(Finset.mem_sort _).mp (List.mem_of_mem_take h),?_⟩
      have m := List.mem_reverse.mpr h
      rw [show l.reverse = _ from rev] at m dec
      rcases List.mem_cons.mp m with rfl|a
      · exact le_rfl
      · exact ((List.pairwise_cons.mp dec).1 d a).le
  have nd : l.Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
  rw [eq,List.toFinset_card_of_nodup nd,List.sum_toFinset _ nd]
  exact ⟨by simp only [l,List.length_take,Finset.length_sort,min_eq_left len],sol.symm⟩

/-- Having few divisors gives a bound in terms of a bound on their prime
factors. Only the divisors of d itself enter this estimate. -/
theorem smooth {b d k : ℕ} (pos : 0 < d) (cnt : d.divisors.card ≤ k)
    (small : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ b) (hb : 0 < b) :
    d ≤ b^k := by
  induction k generalizing d with
  | zero =>
    have := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr pos.ne'⟩
    omega
  | succ k ih =>
    by_cases one : d = 1
    · rw [one];exact Nat.one_le_pow _ _ hb
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd one
    have lt := Nat.div_lt_self pos hq.one_lt
    have dg := Nat.div_dvd_of_dvd dq
    have dp := Nat.div_pos (Nat.le_of_dvd pos dq) hq.pos
    have sub : (d/q).divisors ⊂ d.divisors := by
      refine ⟨Nat.divisors_subset_of_dvd pos.ne' dg,?_⟩
      intro rev
      have dd := Nat.mem_divisors.mp (rev (Nat.mem_divisors.mpr ⟨dvd_refl d,pos.ne'⟩))
      exact lt.not_ge (Nat.le_of_dvd dp dd.1)
    have c := Finset.card_lt_card sub
    have x := ih dp (by omega) (fun r hr dr => small r hr (dr.trans dg))
    simpa only [Nat.div_mul_cancel dq, pow_succ] using Nat.mul_le_mul x (small q hq dq)

/-- Decompose the divisor set of pm without assuming that p and m are
coprime. A second occurrence of p is allowed in m. -/
theorem partition {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (D : ℕ) :
    let s := (p*m).divisors.filter (· ≤ D)
    let A := m.divisors.filter fun d => d ≤ D ∧ ¬p ∣ d
    let B := m.divisors.filter fun d => p*d ≤ D
    s = A ∪ B.image (p*·) ∧ Disjoint A (B.image (p*·)) := by
  intro s A B
  have pos := Nat.mul_pos hp.pos hm
  constructor
  · ext d
    simp only [s,A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨div,_⟩,le⟩
      by_cases e : p ∣ d
      · obtain ⟨j,rfl⟩ := e
        exact .inr ⟨j,⟨⟨Nat.dvd_of_mul_dvd_mul_left hp.pos div,hm.ne'⟩,le⟩,rfl⟩
      · exact .inl ⟨⟨(hp.coprime_iff_not_dvd.mpr e).symm.dvd_of_dvd_mul_left div,
          hm.ne'⟩,le,e⟩
    · rintro (⟨⟨div,_⟩,le,_⟩|⟨j,⟨⟨div,_⟩,le⟩,rfl⟩)
      · exact ⟨⟨div.trans (dvd_mul_left _ _),pos.ne'⟩,le⟩
      · exact ⟨⟨Nat.mul_dvd_mul_left p div,pos.ne'⟩,le⟩
  · apply Finset.disjoint_left.mpr
    intro d hd e
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp e
    exact (Finset.mem_filter.mp hd).2.2 (dvd_mul_right _ _)

theorem split {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (D : ℕ) :
    let s := (p*m).divisors.filter (· ≤ D)
    let A := m.divisors.filter fun d => d ≤ D ∧ ¬p ∣ d
    let B := m.divisors.filter fun d => p*d ≤ D
    s.card = A.card+B.card ∧
    (∑ d ∈ s, d^2) = (∑ d ∈ A, d^2) + p^2*(∑ d ∈ B, d^2) := by
  intro s A B
  have inj : Function.Injective (p*·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  obtain ⟨e,dis⟩ := partition hp hm D
  change s = A ∪ B.image (p*·) at e
  rw [e,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective B inj,
    Finset.sum_union dis,Finset.sum_image inj.injOn]
  simp only [mul_pow,Finset.mul_sum,A,B,and_self]

theorem cut_smaller {p m D : ℕ} (hp : p.Prime) (hm : 0 < m) (h : D < p) :
    (p*m).divisors.filter (· ≤ D) = m.divisors.filter (· ≤ D) := by
  ext d
  simp only [Finset.mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨dv,ne⟩,le⟩
    have pos := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero ne)
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (le.trans_lt h))
    exact ⟨⟨cop.symm.dvd_of_dvd_mul_left dv,hm.ne'⟩,le⟩
  · rintro ⟨⟨dv,_⟩,le⟩
    exact ⟨⟨dv.trans (dvd_mul_left _ _),(Nat.mul_pos hp.pos hm).ne'⟩,le⟩

theorem scale {m d D k P : ℕ} (hm : 0 < m) (dvm : d ∣ m) (le : d ≤ D)
    (cnt : (m.divisors.filter (· ≤ D)).card = k) (hp : 0 < P)
    (small : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ P) : d ≤ P^k := by
  have pos := Nat.pos_of_dvd_of_pos dvm hm
  apply smooth pos _ small hp
  rw [← cnt]
  apply Finset.card_le_card
  intro r hr
  exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hm.ne' dvm hr,
    (Nat.le_of_dvd pos (Nat.mem_divisors.mp hr).1).trans le⟩

/-- Once the other primes are bounded, the prime omitted from A is bounded
by the sum over A, a strictly positive multiple of it. -/
theorem largest {p m D k Q : ℕ} (hp : p.Prime) (hm : 0 < m) (pd : p ≤ D)
    (cnt : ((p*m).divisors.filter (· ≤ D)).card = k)
    (sum : (∑ d ∈ (p*m).divisors.filter (· ≤ D), d^2) = p*m)
    (small : ∀ q ∈ m.primeFactors, q ≠ p → q ≤ Q) :
    p ≤ k*((Q+1)^k)^2 := by
  let A := m.divisors.filter fun d => d ≤ D ∧ ¬p ∣ d
  let B := m.divisors.filter fun d => p*d ≤ D
  obtain ⟨c,s⟩ := split hp hm D
  have size : A.card ≤ k := by rw [← cnt,c];exact Nat.le_add_right _ _
  have pos : 0 < ∑ d ∈ A, d^2 := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨1,Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne',le_trans hp.pos pd,?_⟩,by decide⟩
    exact fun d => hp.ne_one (Nat.dvd_one.mp d)
  have div : p ∣ ∑ d ∈ A, d^2 := by
    have d : p ∣ p^2*(∑ v ∈ B, v^2) :=
      (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans (dvd_mul_right _ _)
    apply (Nat.dvd_add_iff_left d).mpr
    rw [← show (∑ v ∈ (p*m).divisors.filter (· ≤ D), v^2) =
      (∑ v ∈ A, v^2)+p^2*(∑ v ∈ B, v^2) from s,sum]
    exact dvd_mul_right _ _
  apply (Nat.le_of_dvd pos div).trans
  have ub (d : ℕ) (hd : d ∈ A) : d^2 ≤ ((Q+1)^k)^2 := by
    obtain ⟨dm,le,nd⟩ := Finset.mem_filter.mp hd
    have dv := (Nat.mem_divisors.mp dm).1
    apply Nat.pow_le_pow_left _ 2
    refine scale (Nat.mul_pos hp.pos hm) (dv.trans (dvd_mul_left _ _)) le cnt (by omega) ?_
    intro q hq qd
    have neq : q ≠ p := by rintro rfl;contradiction
    exact (small q (Nat.mem_primeFactors.mpr ⟨hq,qd.trans dv,hm.ne'⟩) neq).trans (by omega)
  simpa only [smul_eq_mul] using (Finset.sum_le_card_nsmul A _ _ ub).trans
    (show A.card • ((Q+1)^k)^2 ≤ k*((Q+1)^k)^2 by
      rw [smul_eq_mul];exact Nat.mul_le_mul_right _ size)

theorem missing {p m k D : ℕ} {t : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (miss : D < p)
    (len : k ≤ (p*m).divisors.card)
    (rev : ((p*m).divisors.sort.take k).reverse = D :: t)
    (sol : p*m = sumSqSmallestDivisors k (p*m)) :
    ∃ a : ℕ, 0 < a ∧ m = a*D ∧ a^2+1 < a+k ∧ a*p < (a+1)*D := by
  let l := (p*m).divisors.sort.take k
  have dec : l.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise.take
  have L : l.reverse.length = k := by
    simp only [l,List.length_reverse,List.length_take,Finset.length_sort,min_eq_left len]
  have S : (l.reverse.map (fun x => x^2)).sum = p*m := by
    rw [List.map_reverse,List.sum_reverse]
    exact sol.symm
  have cd : ∀ x ∈ D::t, 0 < x ∧ x ∣ m := by
    intro x hx
    have he : x ≤ D := by
      have h := dec
      rw [show l.reverse = _ from rev] at h
      rcases List.mem_cons.mp hx with rfl|a
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h).1 x a).le
    have d : x ∈ (p*m).divisors := (Finset.mem_sort _).mp
      (List.mem_of_mem_take (i:=k) (List.mem_reverse.mp (by rw [rev];exact hx)))
    have mem : x ∈ (p*m).divisors.filter (· ≤ D) := Finset.mem_filter.mpr ⟨d,he⟩
    rw [cut_smaller hp hm miss] at mem
    exact ⟨Nat.pos_of_mem_divisors d,(Nat.mem_divisors.mp (Finset.mem_filter.mp mem).1).1⟩
  rw [show l.reverse = _ from rev] at L S dec
  rw [List.length_cons] at L
  rw [List.map_cons,List.sum_cons] at S
  obtain ⟨hd,a,eq⟩ := cd D List.mem_cons_self
  rw [mul_comm] at eq
  have ha : 0 < a := Nat.pos_of_mul_pos_right (eq ▸ hm : 0 < a*D)
  have high (x : ℕ) (hx : x ∈ t) : (a+1)*x ≤ m := by
    obtain ⟨_,b,eb⟩ := cd x (List.mem_cons_of_mem _ hx)
    have ab : a < b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=x)
      rw [← eb,eq,mul_comm a]
      exact Nat.mul_lt_mul_of_pos_right ((List.pairwise_cons.mp dec).1 x hx) ha
    rw [eb,mul_comm]
    exact Nat.mul_le_mul_left x ab
  have b := tail_bound t (List.pairwise_cons.mp dec).2
    (fun x hx => cd x (List.mem_cons_of_mem _ hx)) high
  rw [eq] at S b
  obtain ⟨u,v⟩ := squeeze hd ha miss S.symm b
  exact ⟨a,ha,eq,by omega,v⟩

/-- All primes occur. This asks only for a bound on the SECOND largest
prime, using divisor sums on the smaller integer m. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∃ Q : ℕ, ∀ p m D : ℕ,
  p.Prime → 0 < m → p ≤ D → (∀ q ∈ m.primeFactors, q ≤ p) →
  let A := m.divisors.filter fun d => d ≤ D ∧ ¬p ∣ d
  let B := m.divisors.filter fun d => p*d ≤ D
  A.card+B.card = k →
  (∑ d ∈ A, d^2) + p^2*(∑ d ∈ B, d^2) = p*m →
  ∀ q ∈ m.primeFactors, q ≠ p → q ≤ Q

/-- Missing prime. For fixed k there are only finitely many multipliers
a to check. No ambient solution n occurs in this test. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ a D : ℕ,
  0 < a → 1 < D → a^2+1 < a+k →
  let s := (a*D).divisors.filter (· ≤ D)
  let T := ∑ d ∈ s, d^2
  let p := T/(a*D)
  s.card = k → a*D ∣ T → p.Prime → D < p → a*p < (a+1)*D → D ≤ C

theorem main : H1 → H2 → OMA.R_mo_509919_R2.H2 := by
  intro seen unseen k hk
  obtain ⟨Q,bq⟩ := seen k hk
  obtain ⟨C,bc⟩ := unseen k hk
  let P := k*((Q+1)^k)^2
  refine ⟨k*(max C (P^k))^2,?_⟩
  intro n two len sol
  have ne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.max' ne
  have mem : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,dv,nz⟩ := Nat.mem_primeFactors.mp mem
  have hn := Nat.pos_of_ne_zero nz
  obtain ⟨m,eq⟩ := dv
  have hm : 0 < m := Nat.pos_of_mul_pos_left (eq ▸ hn : 0 < p*m)
  have dom (q : ℕ) (hq : q.Prime) (dq : q ∣ n) : q ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,dq,nz⟩)
  have full : ((n.divisors.sort (· ≤ ·)).take k).reverse.length = k := by
    rw [List.length_reverse,List.length_take,Finset.length_sort,min_eq_left len]
  obtain ⟨D,t,rev⟩ : ∃ D t, ((n.divisors.sort (· ≤ ·)).take k).reverse = D::t := by
    cases e : ((n.divisors.sort (· ≤ ·)).take k).reverse with
    | nil => rw [e,List.length_nil] at full;omega
    | cons d l => exact ⟨d,l,rfl⟩
  obtain ⟨cnt,sum⟩ := cutoff hn len rev sol
  have dd : D ∣ n := (Nat.mem_divisors.mp ((Finset.mem_sort _).mp
    (List.mem_of_mem_take (i:=k) (List.mem_reverse.mp (by rw [rev];simp))))).1
  have hd := Nat.pos_of_dvd_of_pos dd hn
  have ub : n ≤ k*D^2 := by
    have z := Finset.sum_le_card_nsmul (n.divisors.filter (· ≤ D)) (fun d => d^2) (D^2)
      (fun d h => Nat.pow_le_pow_left (Finset.mem_filter.mp h).2 2)
    rwa [sum,cnt,nsmul_eq_mul] at z
  apply ub.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  by_cases pd : p ≤ D
  · apply le_max_of_le_right
    have cap : p ≤ P := by
      rw [eq] at cnt sum
      obtain ⟨c,s⟩ := split hp hm D
      have z := bq p m D hp hm pd (fun q hq => dom q
        (Nat.prime_of_mem_primeFactors hq)
        ((Nat.dvd_of_mem_primeFactors hq).trans (by rw [eq];exact dvd_mul_left _ _)))
        (c.symm.trans cnt) (s.symm.trans sum)
      exact largest hp hm pd cnt sum z
    exact scale hn dd le_rfl cnt (hp.pos.trans_le cap)
      (fun q hq h => (dom q hq (h.trans dd)).trans cap)
  · apply le_max_of_le_left
    have miss : D < p := by omega
    have hi : 1 < D := by
      by_contra! lo
      have e : n.divisors.filter (· ≤ D) = {1} := by
        ext d
        rw [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun h => by have := Nat.pos_of_mem_divisors h.1;omega,
          by rintro rfl;exact ⟨Nat.one_mem_divisors.mpr nz,hd⟩⟩
      rw [e,Finset.sum_singleton,one_pow] at sum
      have := Nat.le_of_dvd hn (show p ∣ n by rw [eq];exact dvd_mul_right _ _)
      have := hp.one_lt
      omega
    rw [eq] at len rev sol cnt sum
    obtain ⟨a,ha,em,b,g⟩ := missing hp hm miss len rev sol
    rw [cut_smaller hp hm miss,em] at cnt sum
    have pa := Nat.mul_pos ha hd
    have id : (∑ d ∈ (a*D).divisors.filter (· ≤ D), d^2)/(a*D) = p := by
      rw [sum,Nat.mul_div_cancel _ pa]
    have z := bc a D ha hi b cnt (by rw [sum];exact dvd_mul_left _ _)
    rw [id] at z
    exact z hp miss g

theorem necessary (fin : OMA.R_mo_509919_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro k hk
    obtain ⟨C,bc⟩ := fin k hk
    refine ⟨C,?_⟩
    intro p m D hp hm _ _ A B cnt sum q mem ne
    obtain ⟨c,s⟩ := split hp hm D
    obtain ⟨len,sol⟩ := mem_of_cutoff (c.trans cnt) (s.trans sum)
    have pos := Nat.mul_pos hp.pos hm
    have dv : q ∣ p*m := (Nat.dvd_of_mem_primeFactors mem).trans (dvd_mul_left _ _)
    have two : 2 ≤ (p*m).primeFactors.card := Finset.one_lt_card.mpr
      ⟨q,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,dv,pos.ne'⟩,
        p,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,pos.ne'⟩,ne⟩
    exact (Nat.le_of_dvd pos dv).trans (bc _ two len sol)
  · intro k hk
    obtain ⟨C,bc⟩ := fin k hk
    refine ⟨C,?_⟩
    intro a D ha hd _ s T p cnt div hp miss _
    have pos := Nat.mul_pos ha (show 0 < D by omega)
    have hn := Nat.mul_pos hp.pos pos
    have card : ((p*(a*D)).divisors.filter (· ≤ D)).card = k := by
      rw [cut_smaller hp pos miss];exact cnt
    have sum : (∑ d ∈ (p*(a*D)).divisors.filter (· ≤ D), d^2) = p*(a*D) := by
      rw [cut_smaller hp pos miss]
      exact (Nat.div_mul_cancel div).symm
    obtain ⟨len,sol⟩ := mem_of_cutoff card sum
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
    have ne := (Nat.le_of_dvd (show 0 < D by omega) dq).trans_lt miss
    have dd : D ∣ p*(a*D) := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
    have two : 2 ≤ (p*(a*D)).primeFactors.card := Finset.one_lt_card.mpr
      ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dq.trans dd,hn.ne'⟩,
        p,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,hn.ne'⟩,ne.ne⟩
    exact (Nat.le_of_dvd hn dd).trans (bc _ two len sol)

end OMA.R_mo_509919_R2_H2_R1
