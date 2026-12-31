import OMAStatements.S_oeis_a275229

open OMA.S_oeis_a275229 Finset PowerSeries

private abbrev R := Fin 3 → Fin 3
private abbrev Grid (n : ℕ) := Fin 3 → Fin n → Fin 3
private abbrev G := Equiv.Perm (Fin 3)
private def recolor {n} (σ : G) (x : Grid n) : Grid n := fun i j => σ (x i j)

-- Read the first two distinct colors. Their images fix the whole permutation.
private lemma uniqueColors {n} (x : Grid (n+1)) (h : Cond offs x) :
    #{σ : G | RowMajorNew (recolor σ x)} = 1 := by
  let A : Finset (Fin 3 × Fin (n+1)) := {q : Fin 3 × Fin (n+1) | x q.1 q.2 ≠ x 0 0}
  have ex : (1,0) ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,Ne.symm (h 1 0 0 0 ?_)⟩
    simp [offs]
  obtain ⟨⟨i,j⟩,hij,t⟩ := A.exists_min_image toLex ⟨_,ex⟩
  have v : x i j ≠ x 0 0 := (mem_filter.mp hij).2
  have lo (a b) (p : x a b ≠ x 0 0) : toLex (i,j) ≤ toLex (a,b) :=
    t (a,b) (mem_filter.mpr ⟨mem_univ _,p⟩)
  have iff (σ : G) : RowMajorNew (recolor σ x) ↔ σ (x 0 0)=0 ∧ σ (x i j)=1 := by
    unfold RowMajorNew recolor
    constructor
    · intro u
      have z : σ (x 0 0)=0 := by
        by_contra p
        obtain ⟨a,b,e,_⟩ := u 0 0 0 (Fin.pos_of_ne_zero p)
        simp at e
      have q : σ (x i j) ≠ 0 := by rw [← z];exact σ.injective.ne v
      refine ⟨z,?_⟩
      by_contra l
      obtain ⟨a,b,e,w⟩ := u i j 1 (by omega)
      have r : x a b ≠ x 0 0 := by intro r; rw [r,z] at w;contradiction
      exact (not_lt.mpr (lo a b r)) (Prod.Lex.toLex_lt_toLex.mpr e)
    rintro ⟨z,o⟩ a b u l
    have d : x a b ≠ x 0 0 := by intro d;rw [d,z] at l;simp at l
    fin_cases u
    · refine ⟨0,0,?_,z⟩
      by_cases p : a=0
      · subst a
        exact Or.inr ⟨rfl,Fin.pos_of_ne_zero (by rintro rfl;contradiction)⟩
      exact Or.inl (Fin.pos_of_ne_zero p)
    · refine ⟨i,j,Prod.Lex.toLex_lt_toLex.mp (lt_of_le_of_ne (lo a b d) ?_),o⟩
      intro g
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (toLex.injective g)
      rw [o] at l
      exact lt_irrefl _ l
    exact False.elim (by change (2 : Fin 3) < _ at l;omega)
  simp_rw [iff]
  have u : ∀ d e : Fin 3, e ≠ d → #{σ : G | σ d=0 ∧ σ e=1} = 1 := by decide +kernel
  exact u _ _ v

private lemma orbitCount (n : ℕ) : 6*a (n+1) = #{x : Grid (n+1) | Cond offs x} := by
  have ren (σ : G) :
      #{x : Grid (n+1) | Cond offs x ∧ RowMajorNew (recolor σ x)} = a (n+1) := by
    let e : Grid (n+1) ≃ Grid (n+1) := ⟨recolor σ,recolor σ.symm,
      fun x => by funext i j;simp [recolor],fun x => by funext i j;simp [recolor]⟩
    rw [a,card_filter,card_filter]
    conv_rhs => rw [← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    have h : Cond offs (e x) ↔ Cond offs x := by simp [e,Cond,recolor]
    simp only [h]
    rfl
  calc
    _ = ∑ σ : G, #{x : Grid (n+1) | Cond offs x ∧ RowMajorNew (recolor σ x)} := by
      simp [ren,G,Fintype.card_perm,Nat.factorial]
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : Cond offs x
      · simp only [h,true_and,if_true,← card_filter]
        exact uniqueColors x h
      simp [h]

private abbrev ok (p : R) := p 0 ≠ p 1 ∧ p 1 ≠ p 2
private abbrev fits (p q : R) := p 0 ≠ q 2 ∧ p 2 ≠ q 0
private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (x i)) ∧
    ∀ i j : Fin n, i.val+1=j.val → fits (x i) (x j)
private def grid {n} (x : Fin n → R) : Grid n := fun i j => x j i

private lemma condGrid {n} (x : Fin n → R) : Cond offs (grid x) ↔ chain x := by
  have v (p : R) : ok p ↔ ∀ i j : Fin 3, i.val+1=j.val → p i ≠ p j := by
    simp [ok,Fin.forall_fin_succ]
  have f (p q : R) : fits p q ↔
      ∀ i j : Fin 3, i.val+2=j.val ∨ j.val+2=i.val → p i ≠ q j := by
    simp [fits,Fin.forall_fin_succ]
  simp only [chain,v,f,Cond,offs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,grid]
  constructor
  · intro h
    refine ⟨fun j i l a => h l i j j (by omega),fun j k a i l b => ?_⟩
    rcases b with b|b
    · exact h l i k j (by omega)
    exact Ne.symm (h i l j k (by omega))
  rintro ⟨v,u⟩ i l j k a
  rcases lt_trichotomy k j with e|rfl|e
  · exact u k j (by omega) l i (by omega)
  · exact v k l i (by omega)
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
    simp [h,g]

private def count (n : ℕ) := ∑ p ∈ cols, Q n p
private lemma total (n : ℕ) : 6*a (n+1) = count n := by
  let e : (Fin (n+1) → R) ≃ Grid (n+1) := ⟨grid,Function.swap,fun _ => rfl,fun _ => rfl⟩
  rw [orbitCount,card_filter,← e.sum_comp,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,count,cols,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  change (∑ x : Fin n → R, if Cond offs (grid (Fin.cons p x)) then 1 else 0) = _
  by_cases v : ok p
  · rw [if_pos v,← ways]
    exact sum_congr rfl fun x _ => if_congr ((condGrid _).trans ((consChain p x).trans (by tauto))) rfl rfl
  simp [condGrid,consChain,v]

private instance (priority := high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s, P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 12000000 in
private lemma recQ (n : ℕ) (p : R) (hp : p ∈ cols) :
    Q (n+2) p + 8*Q n p = 7*Q (n+1) p := by
  induction n generalizing p with
  | zero =>
    revert p
    decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p = ∑ q ∈ moves p, Q i q := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q h => ih q (mem_filter.mp h).1

private lemma a1 : a 1 = 2 := by
  have := total 0
  rw [show count 0 = 12 by decide +kernel] at this
  norm_num at this
  omega
private lemma a2 : a 2 = 11 := by
  have := total 1
  rw [show count 1 = 66 by decide +kernel] at this
  norm_num at this
  omega

private lemma recA (n : ℕ) : a (n+3) + 8*a (n+1) = 7*a (n+2) := by
  have h : count (n+2) + 8*count n = 7*count (n+1) := by
    simp only [count,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (recQ n)
  rw [← total,← total,← total] at h
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275229.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [a1,a2,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow']
      norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n hn
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hp : 0 < Real.sqrt 17 := by positivity
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  norm_num
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · interval_cases n <;> norm_num [a1,a2] <;> field_simp <;> ring_nf
      simp only [show Real.sqrt 17 ^ 3 = Real.sqrt 17 * 17 by rw [pow_succ',hs]]
      ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have e := congrArg (Nat.cast (R:=ℝ)) (recA k)
    push_cast at e
    rw [eq_sub_of_add_eq e,ih (k+2) (by omega) (by omega),ih (k+1) (by omega) (by omega)]
    have t (x : ℝ) (h : x^2 = 14*x-32) : x^(k+3) = 14*x^(k+2)-32*x^(k+1) := by
      rw [pow_add x (k+1) 2,h,pow_succ x (k+1)]
      ring
    rw [t (7-Real.sqrt 17) (by linear_combination hs),t (7+Real.sqrt 17) (by linear_combination hs)]
    simp only [pow_add]
    field_simp
    ring
