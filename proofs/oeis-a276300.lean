import OMAStatements.S_oeis_a276300

open OMA.S_oeis_a276300 Finset PowerSeries

private abbrev R := Fin 3 → Fin 3
private abbrev Grid (n : ℕ) := Fin 3 → Fin n → Fin 3
private abbrev G := Equiv.Perm (Fin 3)
private def recolor {n} (σ : G) (x : Grid n) : Grid n := fun i j => σ (x i j)

-- The first two cells are adjacent and use distinct colors.
private lemma uniqueColors {n} (x : Grid (n+2)) (h : Cond offs x) :
    #{σ : G | RowMajorNew (recolor σ x)} = 1 := by
  have v : x 0 1 ≠ x 0 0 := by
    refine Ne.symm (h 0 0 1 0 ?_)
    simp [offs]
  have c0 : (0 : Fin (n+2)).val = 0 := rfl
  have c1 : (1 : Fin (n+2)).val = 1 := by simp
  have iff (σ : G) : RowMajorNew (recolor σ x) ↔ σ (x 0 0)=0 ∧ σ (x 0 1)=1 := by
    unfold RowMajorNew recolor
    constructor
    · intro u
      have z : σ (x 0 0)=0 := by
        by_contra p
        obtain ⟨a,b,e,_⟩ := u 0 0 0 (Fin.pos_of_ne_zero p)
        simp at e
      have q : σ (x 0 1) ≠ 0 := by exact (σ.injective.ne v).trans_eq z
      refine ⟨z,?_⟩
      by_contra l
      obtain ⟨a,b,e,w⟩ := u 0 1 1 (by omega)
      obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
      rw [z] at w
      contradiction
    rintro ⟨z,o⟩ a b u l
    have d : ¬(a = 0 ∧ b = 0) := by rintro ⟨rfl,rfl⟩;rw [z] at l;simp at l
    fin_cases u
    · exact ⟨0,0,by omega,z⟩
    · have d' : ¬(a = 0 ∧ b = 1) := by rintro ⟨rfl,rfl⟩;rw [o] at l; exact lt_irrefl _ l
      exact ⟨0,1,by omega,o⟩
    exact False.elim (by change (2 : Fin 3) < _ at l;omega)
  simp_rw [iff]
  have u : ∀ d e : Fin 3, e ≠ d → #{σ : G | σ d=0 ∧ σ e=1} = 1 := by decide +kernel
  exact u _ _ v

private lemma orbitCount (n : ℕ) : 6*a (n+2) = #{x : Grid (n+2) | Cond offs x} := by
  have ren (σ : G) :
      #{x : Grid (n+2) | Cond offs x ∧ RowMajorNew (recolor σ x)} = a (n+2) := by
    let e : Grid (n+2) ≃ Grid (n+2) := ⟨recolor σ,recolor σ.symm,
      fun x => by funext i j;simp [recolor],fun x => by funext i j;simp [recolor]⟩
    rw [a,card_filter,card_filter]
    conv_rhs => rw [← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    have h : Cond offs (e x) ↔ Cond offs x := by simp [e,Cond,recolor]
    simp only [h]
    rfl
  calc
    _ = ∑ σ : G, #{x : Grid (n+2) | Cond offs x ∧ RowMajorNew (recolor σ x)} := by
      simp [ren,G,Fintype.card_perm,Nat.factorial]
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : Cond offs x
      · simp only [h,true_and,if_true,← card_filter]
        exact uniqueColors x h
      simp [h]

private abbrev ok (_ : R) := True
private abbrev fits (p q : R) := p 0 ≠ q 0 ∧ p 0 ≠ q 2 ∧ p 1 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 2 ≠ q 1 ∧ p 2 ≠ q 2
private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (x i)) ∧
    ∀ i j : Fin n, i.val+1=j.val → fits (x i) (x j)
private def grid {n} (x : Fin n → R) : Grid n := fun i j => x j i

private lemma condGrid {n} (x : Fin n → R) : Cond offs (grid x) ↔ chain x := by
  have f (p q : R) : fits p q ↔
      ∀ i j : Fin 3, i=j ∨ i.val+2=j.val ∨ j.val+1=i.val → p i ≠ q j := by
    simp [fits,Fin.forall_fin_succ]
    tauto
  simp only [chain,ok,f,Cond,offs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,grid]
  constructor
  · intro h
    refine ⟨fun _ => trivial,?_⟩
    intro j k a i l b
    by_cases e : l.val+1=i.val
    · exact Ne.symm (h i l j k (by omega))
    exact h l i k j (by omega)
  rintro ⟨_,u⟩ i l j k a
  by_cases e : k<j
  · exact u k j (by omega) l i (by omega)
  exact Ne.symm (u j k (by omega) i l (by omega))

private abbrev tailOk {n} (p : R) (x : Fin n → R) :=
  chain x ∧ ∀ j, j.val=0 → fits p (x j)

private lemma consChain {n} (p : R) (x : Fin n → R) :
    chain (Fin.cons p x) ↔ ok p ∧ tailOk p x := by
  unfold chain tailOk
  simp only [chain,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.add_right_cancel_iff,Nat.succ_ne_zero,IsEmpty.forall_iff,
    true_and]
  grind

private def cols := univ.filter ok
private def moves (p : R) := cols.filter (fits p)
private def Q : ℕ → R → ℕ
  | 0,_ => 1
  | n+1,p => ∑ q ∈ moves p, Q n q

private lemma ways (n : ℕ) (p : R) :
    (∑ x : Fin n → R, if tailOk p x then 1 else 0) = Q n p := by
  induction n generalizing p with
  | zero => simp [Q,tailOk,chain]
  | succ n ih =>
    rw [Q,moves,cols,sum_filter,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    have h (x : Fin n → R) : tailOk p (Fin.cons q x) ↔ ok q ∧ tailOk q x ∧ fits p q := by
      change chain (Fin.cons q x) ∧ _ ↔ _
      rw [consChain]
      simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
        Nat.succ_ne_zero,IsEmpty.forall_iff,forall_const]
      grind
    change (∑ x : Fin n → R, if tailOk p (Fin.cons q x) then 1 else 0) = _
    by_cases g : ok q
    · rw [if_pos g]
      by_cases t : fits p q
      · rw [if_pos t,← ih]
        exact sum_congr rfl fun x _ => if_congr ((h x).trans (by tauto)) rfl rfl
      simp [h,t]
    exact (g trivial).elim

private def count (n : ℕ) := ∑ p ∈ cols, Q n p
private lemma total (n : ℕ) : 6*a (n+2) = count (n+1) := by
  let e : (Fin (n+2) → R) ≃ Grid (n+2) := ⟨grid,Function.swap,fun _ => rfl,fun _ => rfl⟩
  rw [orbitCount,card_filter,← e.sum_comp,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,count,cols,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  change (∑ x : Fin (n+1) → R, if Cond offs (grid (Fin.cons p x)) then 1 else 0) = _
  by_cases v : ok p
  · rw [if_pos v,← ways]
    exact sum_congr rfl fun x _ => if_congr ((condGrid _).trans ((consChain p x).trans (by tauto))) rfl rfl
  exact (v trivial).elim

private instance (priority := high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s, P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 12000000 in
private lemma recQ (n : ℕ) (p : R) (hp : p ∈ cols) :
    Q (n+3) p + 4*Q n p = 4*Q (n+2) p + Q (n+1) p := by
  induction n generalizing p with
  | zero =>
    revert p
    decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p = ∑ q ∈ moves p, Q i q := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q h => ih q (mem_filter.mp h).1

private lemma vals : a 1=5 ∧ a 2=11 ∧ a 3=45 ∧ a 4=173 := by
  refine ⟨by decide +kernel,?_⟩
  have e : count 1=66 ∧ count 2=270 ∧ count 3=1038 := by decide +kernel
  have u := total 0
  have v := total 1
  have w := total 2
  norm_num at u v w
  omega

private lemma recA (n : ℕ) : a (n+5) + 4*a (n+2) = 4*a (n+4) + a (n+3) := by
  have h : count (n+4) + 4*count (n+1) = 4*count (n+3) + count (n+2) := by
    simp only [count,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (recQ (n+1))
  rw [← total (n+3),← total (n+2),← total (n+1),← total n] at h
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  omega

private lemma exactA (n : ℕ) (h : 1 < n) :
    (a n : ℚ) = (40 + 27*4^n - 32*(-1)^n)/40 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    rw [eq_sub_of_add_eq e,ih (k+2) (by omega) (by omega),ih (k+3) (by omega) (by omega),
      ih (k+4) (by omega) (by omega)]
    simp only [pow_add]
    ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276300.main := by
  refine ⟨?_,?_,?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 4
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  · intro n hn he
    rw [exactA n hn,he.neg_one_pow]
    ring
  intro n hn ho
  rw [exactA n hn,ho.neg_one_pow]
  ring
