import OMAStatements.S_oeis_a286183

open OMA.S_oeis_a286183 Finset

private abbrev Color := Finset (Fin 2)
private def R (x y : Fin 2) := x = y ∨ (x=0 ∧ y=1)
private instance : DecidableRel R := fun x y => by unfold R; infer_instance
private def gap (a b : Color) := a.Nonempty ∧ ¬∃ x ∈ a, ∃ y ∈ b, R x y
private instance : DecidableRel gap := fun a b => by unfold gap; infer_instance

-- Traverse the columns cyclically.
private def nxt {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

private lemma cycleAll {n : ℕ} (P : Fin n → Prop) (i j : Fin n) (hi : P i)
    (step : ∀ x,P x → P (nxt x)) : P j := by
  let f (a : ℕ) : Fin n := ⟨a%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have h (a : ℕ) : P (f (i.val+a)) := by
    induction a with
    | zero => simpa [f,Nat.mod_eq_of_lt i.isLt] using hi
    | succ a ih =>
      rw [show f (i.val+(a+1)) = nxt (f (i.val+a)) by
        ext
        simp [f,nxt,Nat.mod_add_mod,add_assoc]]
      exact step _ ih
  simpa [f,show i.val+(n-i.val+j.val) = n+j.val by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt] using h (n-i.val+j.val)

private def word (n : ℕ) : Finset (Fin n × Fin 2) ≃ (Fin n → Color) where
  toFun S i := univ.filter fun x => (i,x) ∈ S
  invFun w := univ.filter fun p => p.2 ∈ w p.1
  left_inv S := by ext; simp
  right_inv w := by ext; simp

private lemma memW {n : ℕ} (S : Finset (Fin n × Fin 2)) (i : Fin n) (x : Fin 2) :
    x ∈ word n S i ↔ (i,x) ∈ S := by simp [word]

private lemma edges {n : ℕ} (p q : Fin n × Fin 2) : (antiprism n).Adj p q ↔
    p ≠ q ∧ (p.1 = q.1 ∨ q.1 = nxt p.1 ∧ R p.2 q.2 ∨ p.1 = nxt q.1 ∧ R q.2 p.2) := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  simp only [antiprism,nxt,R,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  fin_cases x <;> fin_cases y <;> simp <;> grind

-- Two gaps cut the cycle into disjoint intervals. Conversely, two
-- distinct components would each have a last column, giving two gaps.
private lemma conn {n : ℕ} (S : Finset (Fin n × Fin 2)) :
    ((antiprism n).induce (S : Set (Fin n × Fin 2))).Connected ↔
    S.Nonempty ∧ ∀ i j,gap (word n S i) (word n S (nxt i)) →
      gap (word n S j) (word n S (nxt j)) → i = j := by
  let X := (S : Set (Fin n × Fin 2))
  let g := (antiprism n).induce X
  let col (u : X) := u.val.1
  have link (u v : X) (e : col v = nxt (col u)) (r : R u.val.2 v.val.2) :
      ¬gap (word n S (col u)) (word n S (nxt (col u))) := by
    intro b
    apply b.2
    rw [← e]
    exact ⟨_,(memW _ _ _).2 u.property,_,(memW _ _ _).2 v.property,r⟩
  constructor
  · intro hc
    obtain ⟨u⟩ := hc.nonempty
    refine ⟨⟨_,u.property⟩,?_⟩
    intro i j hi hj
    by_contra h
    let inside (k : Fin n) := min i.val j.val < k.val ∧ k.val ≤ max i.val j.val
    have next (x : Fin n) (hx : ¬gap (word n S x) (word n S (nxt x))) :
        inside x ↔ inside (nxt x) := by
      have a : x ≠ i := by rintro rfl; contradiction
      have b : x ≠ j := by rintro rfl; contradiction
      by_cases z : x.val+1 < n
      · simp only [inside,nxt,Nat.mod_eq_of_lt z]
        omega
      simp only [inside,nxt,show x.val+1 = n by omega,
        Nat.mod_self]
      omega
    have edge (p q : X) (a : g.Adj p q) : inside (col p) ↔ inside (col q) := by
      rcases (edges p.val q.val).mp a with ⟨_,e|⟨e,r⟩|⟨e,r⟩⟩
      · exact iff_of_eq (congrArg inside e)
      · exact (next _ (link p q e r)).trans (iff_of_eq (congrArg inside e.symm))
      exact (iff_of_eq (congrArg inside e)).trans (next _ (link q p e r)).symm
    have same (p q : X) (r : g.Reachable p q) : inside (col p) ↔ inside (col q) := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at r
      induction r with
      | refl => rfl
      | tail _ a ih => exact ih.trans (edge _ _ a)
    obtain ⟨x,hx⟩ := hi.1
    obtain ⟨y,hy⟩ := hj.1
    have r : inside i ↔ inside j := same ⟨(i,x),(memW _ _ _).1 hx⟩
      ⟨(j,y),(memW _ _ _).1 hy⟩ (hc.preconnected _ _)
    simp only [inside] at r
    omega
  · rintro ⟨⟨u,hu⟩,one⟩
    have : Nonempty X := ⟨⟨u,hu⟩⟩
    have tied (p q : X) (e : col p = col q) : g.Reachable p q := by
      by_cases h : p = q
      · subst q
        exact .refl _
      apply SimpleGraph.Adj.reachable
      exact (edges _ _).2 ⟨fun w => h (Subtype.ext w),Or.inl e⟩
    let A (p : X) (i : Fin n) := ∃ x : X,col x = i ∧ g.Reachable p x
    have last (p q : X) (e : ¬g.Reachable p q) :
        ∃ i,A p i ∧ gap (word n S i) (word n S (nxt i)) := by
      have h : ∃ i,A p i ∧ ¬ A p (nxt i) := by
        by_contra! f
        obtain ⟨x,hx,r⟩ := cycleAll (A p) (col p) (col q) ⟨p,rfl,.refl _⟩ f
        exact e (r.trans (tied x q hx))
      obtain ⟨i,⟨x,rfl,r⟩,b⟩ := h
      refine ⟨_,⟨x,rfl,r⟩,⟨x.val.2,(memW _ _ _).2 x.property⟩,?_⟩
      rintro ⟨j,hj,k,hk,w⟩
      let v : X := ⟨(col x,j),(memW _ _ _).1 hj⟩
      let z : X := ⟨(nxt (col x),k),(memW _ _ _).1 hk⟩
      apply b
      refine ⟨z,rfl,(r.trans (tied x v rfl)).trans ?_⟩
      by_cases a : v = z
      · rw [a]
      exact SimpleGraph.Adj.reachable ((show g.Adj v z from
        (edges _ _).2 ⟨fun eq => a (Subtype.ext eq),Or.inr (Or.inl ⟨rfl,w⟩)⟩))
    refine ⟨?_⟩
    intro p q
    by_contra e
    obtain ⟨i,⟨x,hx,r⟩,hi⟩ := last p q e
    obtain ⟨j,⟨y,hy,s⟩,hj⟩ := last q p (fun h => e h.symm)
    exact e ((r.trans (tied x y (hx.trans ((one _ _ hi hj).trans hy.symm)))).trans s.symm)

private def cost (x y : Color) : ℕ := if gap x y then 1 else 0
private def price {n : ℕ} (w : Fin (n+1) → Color) (y : Color) :=
  (∑ i : Fin n,cost (w i.castSucc) (w i.succ)) + cost (w (Fin.last n)) y

-- The all-empty word also passes the gap test.
private lemma count (m : ℕ) : (a (m+1) : ℤ)+1 =
    ∑ w : Fin (m+1) → Color, if price w (w 0) ≤ 1 then (1:ℤ) else 0 := by
  classical
  have cyc (w : Fin (m+1) → Color) :
      price w (w 0) ≤ 1 ↔ ∀ i j,gap (w i) (w (nxt i)) → gap (w j) (w (nxt j)) → i = j := by
    have e : #(univ.filter fun i => gap (w i) (w (nxt i))) = price w (w 0) := by
      rw [card_filter,Fin.sum_univ_castSucc,price,show nxt (Fin.last m) = 0 by ext; simp [nxt]]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [show nxt i.castSucc = i.succ by ext; simp [nxt]]
      rfl
    rw [← e,card_le_one]
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h i j a b => h i a j b,fun h i a j b => h i j a b⟩
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,← (word _).sum_comp]
  push_cast
  have one : (1:ℤ) = ∑ S : Finset (Fin (m+1) × Fin 2),if S=∅ then (1:ℤ) else 0 := by simp
  conv_lhs => rhs; rw [one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [cyc]
  have c := conn S
  rw [Finset.nonempty_iff_ne_empty] at c
  by_cases h : S = ∅
  · subst S
    simp only [ne_eq,not_true_eq_false,false_and,iff_false] at c
    rw [if_neg c]
    simp [gap,word]
  rw [if_neg h,add_zero]
  exact if_congr (c.trans (and_iff_right h)) rfl rfl

-- Count words starting with x, closing at y, with k gaps still allowed.
private def run : ℕ → Color → Color → ℕ → ℤ
  | 0,x,y,k => if cost x y ≤ k then 1 else 0
  | n+1,x,y,k => ∑ z, if cost x z ≤ k then run n z y (k-cost x z) else 0

private lemma paths (n : ℕ) (x y : Color) (k : ℕ) :
    run n x y k = ∑ w : Fin n → Color,
      if price (Fin.cons x w) y ≤ k then (1:ℤ) else 0 := by
  induction n generalizing x k with
  | zero => simp [run,price]
  | succ n ih =>
    rw [run,← (Fin.consEquiv fun _ => Color).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    have step (w : Fin n → Color) :
        price (Fin.cons x (Fin.cons z w)) y = cost x z + price (Fin.cons z w) y := by
      rw [price,Fin.sum_univ_succ,price]
      simp [Fin.castSucc_succ,add_assoc]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,step]
    split
    · rw [ih]
      exact sum_congr rfl fun w _ => if_congr (by omega) rfl rfl
    symm
    exact sum_eq_zero fun w _ => if_neg (by omega)

private def total (n : ℕ) := ∑ x,run n x x 1

private lemma value (m : ℕ) : (a (m+1) : ℤ)+1 = total m := by
  rw [count,← (Fin.consEquiv fun _ => Color).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv,total,paths]

private lemma four (f : Color → ℤ) :
    ∑ x,f x = f ∅ + f {0} + f {1} + f {0,1} := by
  rw [show (univ : Finset Color) = {∅,{0},{1},{0,1}} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

private def free (y : Color) (n : ℕ) (x : Color) := run n x y 0
private def flex (y : Color) (n : ℕ) (x : Color) := run n x y 1
private def P (v : ℕ → Color → ℤ) (m : ℕ) (x : Color) :=
  v (m+3) x - 4*v (m+2) x + 4*v (m+1) x - v m x

-- The four-column transfer with no gaps satisfies a cubic.
set_option maxHeartbeats 900000 in
private lemma homogeneous (v : ℕ → Color → ℤ)
    (h : ∀ m x,v (m+1) x = ∑ z, if cost x z = 0 then v m z else 0)
    (same : ∀ m,v m {0,1} = v m {0})
    (m : ℕ) (x : Color) : P v m x = 0 := by
  have cases4 : x=∅ ∨ x={0} ∨ x={1} ∨ x={0,1} := by revert x; decide
  rcases cases4 with rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [P,h,four,if_pos,if_neg,same] <;> ring

private lemma step0 (y : Color) (m : ℕ) (x : Color) :
    free y (m+1) x = ∑ z,if cost x z = 0 then free y m z else 0 := by
  simp [free,run]

private lemma step1 (y : Color) (m : ℕ) (x : Color) :
    flex y (m+1) x = ∑ z,if cost x z = 0 then flex y m z else free y m z := by
  rw [flex,run]
  refine sum_congr rfl fun z _ => ?_
  unfold cost
  split <;> simp [flex,free]

private lemma together (m : ℕ) (y : Color) (k : ℕ) :
    run m {0,1} y k = run m {0} y k := by
  have e : ∀ z,cost {0,1} z = cost {0} z := by decide
  cases m <;> simp only [run,e]

-- Applying the same cubic to the one-gap counts removes the extra
-- term, so applying it twice annihilates that sequence.
private lemma transfer (y : Color) (m : ℕ) (x : Color) :
    P (P (flex y)) m x = 0 := by
  have h0 := homogeneous _ (step0 y) (fun n => together n y 0)
  refine homogeneous _ ?_ (by intro n; simp only [P,flex,together]) _ _
  intro n a
  unfold P
  rw [step1 y (n+3),step1 y (n+2),step1 y (n+1),step1 y n]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  split
  · rfl
  exact h0 n z

private lemma traceStep (m : ℕ) : total (m+6) =
    8*total (m+5) - 24*total (m+4) + 34*total (m+3) - 24*total (m+2) + 8*total (m+1) - total m := by
  unfold total
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := transfer x m x
  simp only [P,flex] at h
  linear_combination h

private lemma recA (n : ℕ) (h : 6 < n) : (a n : ℤ) =
    8*a (n-1) - 24*a (n-2) + 34*a (n-3) - 24*a (n-4) + 8*a (n-5) - a (n-6) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
  have v (l : ℕ) : (a (l+1) : ℤ) = total l - 1 := eq_sub_of_add_eq (value l)
  simp only [Nat.reduceSubDiff]
  rw [v (m+6),v (m+5),v (m+4),v (m+3),v (m+2),v (m+1),v m]
  linear_combination traceStep m

set_option maxHeartbeats 2000000 in
private lemma initial (m : ℕ) (h : m < 6) : total m =
    luc2 (m+1) - 2*(m+1) + 2*(m+1)*fib2 (m+1) + 1 := by
  have f (x y : Color) : free y 0 x = if cost x y = 0 then 1 else 0 := by simp [free,run]
  have g (x y : Color) : flex y 0 x = 1 := by unfold flex; rw [run]; unfold cost; split <;> decide
  change (∑ x,flex x m x) = _
  interval_cases m <;>
    simp (disch := decide) only [four,step1,step0,f,g,if_pos,if_neg] <;> decide

private lemma closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = luc2 n - 2*n + 2*n*fib2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 6
    · obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
      have z := value m
      rw [initial m (by omega)] at z
      push_cast
      exact add_right_cancel z
    rw [recA n (by omega)]
    simp (disch := omega) only [ih]
    obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
    simp only [Nat.reduceSubDiff,luc2,fib2,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

open PowerSeries

set_option maxHeartbeats 2800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286183.main := by
  refine ⟨recA,closed,?_⟩
  have q (m : ℕ) : (a (m+1) : ℚ) = luc2 (m+1) - 2*(m+1) + 2*(m+1)*fib2 (m+1) := by
    exact_mod_cast closed (m+1) (by omega)
  rw [mul_comm X]
  ring_nf
  ext (_|_|_|_|_|_|_|j) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,q,luc2,fib2] <;> ring
