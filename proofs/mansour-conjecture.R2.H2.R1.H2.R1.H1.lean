import OMAReductions.R_mansour_conjecture_R2_H2_R1_H2_R1

-- Credit: @iKzN

/-!
Only a polynomial cutoff is needed. A satisfying assignment together
with one coordinate occurring in the term can be encoded by flipping
that bit. The flipped assignment identifies the coordinate because
all original satisfying assignments agree there. This yields a
cardinality estimate without normalizing the list of literals.
-/

namespace OMA.MansourTrim
open OMA.S_mansour_conjecture Finset

private def vars {n : ℕ} (a : List (Fin n × Bool)) : Finset (Fin n) :=
  (a.map Prod.fst).toFinset

private lemma agree {n : ℕ} (a : List (Fin n × Bool)) (x y : Fin n → Bool)
    (hx : evalTerm a x = true) (hy : evalTerm a y = true)
    (i : Fin n) (hi : i ∈ vars a) : x i = y i := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  simp only [evalTerm,List.all_eq_true,beq_iff_eq] at hx hy
  exact (hx p hp).trans (hy p hp).symm

private lemma depends {n : ℕ} (a : List (Fin n × Bool)) (x y : Fin n → Bool)
    (h : ∀ i ∈ vars a, x i = y i) : evalTerm a x = evalTerm a y := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalTerm,List.all_eq_true,beq_iff_eq]
  have key (p : Fin n × Bool) (hp : p ∈ a) : x p.1 = y p.1 :=
    h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))
  exact ⟨fun z p hp => (key p hp).symm.trans (z p hp),
    fun z p hp => (key p hp).trans (z p hp)⟩

private lemma count {n : ℕ} (a : List (Fin n × Bool)) :
    (univ.filter fun x => evalTerm a x = true).card * (vars a).card ≤ 2^n := by
  let T := univ.filter fun x => evalTerm a x = true
  let flip := fun (x : Fin n → Bool) (i : Fin n) => Function.update x i (!x i)
  let enc := fun z : (Fin n → Bool) × Fin n => flip z.1 z.2
  have inj : Set.InjOn enc (↑(T ×ˢ vars a)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,_⟩ := mem_product.mp hy
    change flip x i = flip y j at eq
    have same : i = j := by
      by_contra ne
      have at_i := congrFun eq i
      have e := agree a x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 i hi
      simp only [flip,Function.update_self,Function.update_of_ne ne,e] at at_i
      cases z : y i <;> simp [z] at at_i
    subst j
    have inv (v : Fin n → Bool) : flip (flip v i) i = v := by simp [flip]
    have xy : x = y := by simpa only [inv] using congrArg (fun z => flip z i) eq
    rw [xy]
  have bd := (T ×ˢ vars a).image enc |>.card_le_univ
  rw [card_image_of_injOn inj,card_product] at bd
  simpa [T] using bd

private lemma cheap {n B : ℕ} (a : List (Fin n × Bool)) (wide : B < (vars a).card) :
    (B:ℝ) * (∑ x : Fin n → Bool, if evalTerm a x then (2:ℝ) else 0) ≤ 2*2^n := by
  let T := univ.filter fun x => evalTerm a x = true
  have c : T.card * B ≤ 2^n := (Nat.mul_le_mul_left T.card wide.le).trans (count a)
  have bd : (T.card:ℝ)*B ≤ 2^n := by exact_mod_cast c
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (B:ℝ) * (T.card* (2:ℝ)) ≤ _
  linarith

private lemma thin {n : ℕ} (u : List (List (Fin n × Bool))) (B : ℕ) :
    ∃ (v : List (List (Fin n × Bool))) (A : Finset (Fin n)),
      v.length ≤ u.length ∧ A.card ≤ u.length*B ∧
      (∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → evalDNF v x = evalDNF v y) ∧
      (∀ x, evalDNF v x = true → evalDNF u x = true) ∧
      (B:ℝ) * (∑ x, (pmOne (evalDNF v x) - pmOne (evalDNF u x))) ≤
        2*(u.length:ℝ)*2^n := by
  induction u with
  | nil => exact ⟨[],∅,by simp [evalDNF]⟩
  | cons a u ih =>
    obtain ⟨v,A,sv,sa,dep,ord,loss⟩ := ih
    have eval (t : List (List (Fin n × Bool))) (x : Fin n → Bool) :
        evalDNF (a::t) x = (evalTerm a x || evalDNF t x) := by
      simp [evalDNF]
    by_cases small : (vars a).card ≤ B
    · refine ⟨a::v,vars a ∪ A,by simpa using sv,?_,?_,?_,?_⟩
      · rw [List.length_cons,add_mul,one_mul]
        exact (card_union_le _ _).trans (by omega)
      · intro x y h
        rw [eval,eval,depends a x y (fun i hi => h i (mem_union_left _ hi)),
          dep x y (fun i hi => h i (mem_union_right _ hi))]
      · intro x
        rw [eval,eval]
        cases evalTerm a x <;> simp
        exact ord x
      have h (x) : pmOne (evalDNF (a::v) x) - pmOne (evalDNF (a::u) x) ≤
          pmOne (evalDNF v x) - pmOne (evalDNF u x) := by
        rw [eval,eval]
        have := ord x
        revert this
        cases evalTerm a x <;> cases evalDNF v x <;> cases evalDNF u x <;> norm_num [pmOne]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun x _ => h x)
        (Nat.cast_nonneg B)).trans (loss.trans ?_)
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      gcongr
      linarith
    refine ⟨v,A,?_,?_,dep,?_,?_⟩
    · rw [List.length_cons]; omega
    · rw [List.length_cons,add_mul,one_mul]; omega
    · intro x hx
      simp [eval,ord x hx]
    have h (x) : pmOne (evalDNF v x) - pmOne (evalDNF (a::u) x) ≤
        pmOne (evalDNF v x) - pmOne (evalDNF u x) +
        (if evalTerm a x then 2 else 0) := by
      rw [eval]
      cases evalTerm a x <;> cases evalDNF u x <;> norm_num [pmOne]
      linarith
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun x _ => h x)
      (Nat.cast_nonneg B)).trans ?_
    rw [sum_add_distrib,mul_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [loss,cheap a (lt_of_not_ge small)]

private lemma trim : OMA.R_mansour_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro η good
  obtain ⟨k,hk⟩ := exists_nat_gt (2/η)
  have pay : 2 < (k:ℝ)*η := (div_lt_iff₀ good).mp hk
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨k+2,?_⟩
  intro n u hu
  obtain ⟨v,A,len,cnt,dep,sub,loss⟩ := thin u (u.length*k)
  refine ⟨v,A,len,cnt.trans ?_,dep,sub,?_⟩
  · have cut : k ≤ u.length^k :=
      (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left hu _)
    rw [pow_add]
    apply (Nat.mul_le_mul_left u.length (Nat.mul_le_mul_left u.length cut)).trans
    exact le_of_eq (by ring)
  have up : (0:ℝ) < u.length := by exact_mod_cast (show 0 < u.length by omega)
  rw [Nat.cast_mul,sum_sub_distrib] at loss
  unfold OMA.S_mansour_conjecture.fourierCoeff
  simp only [show ∀ x : Fin n → Bool, walshChar ∅ x = 1 by simp [walshChar],mul_one]
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos up pos)
  linarith only [loss,mul_lt_mul_of_pos_right pay (show (0:ℝ) < u.length*2^n by positivity)]

end OMA.MansourTrim

theorem OMA.solution : OMA.R_mansour_conjecture_R2_H2_R1_H2_R1.H1 :=
  OMA.MansourTrim.trim
