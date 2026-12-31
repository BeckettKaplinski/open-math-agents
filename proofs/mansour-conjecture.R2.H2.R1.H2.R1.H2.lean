import OMAReductions.R_mansour_conjecture_R2_H2_R1_H2_R1

-- Credit: @iKzN

/-!
Select precisely k points from any class of assignments separated by A.
At a split, either guard the recursive formula by one literal, or take
all of the first branch and use the recursive formula on the second.
This costs at most one new term per coordinate. Apply to whichever
class must be changed, then lift the balanced count to the full cube.
-/

namespace OMA.MansourCut
open OMA.S_mansour_conjecture Finset

private def reads {n : ℕ} (A : Finset (Fin n)) (v : List (List (Fin n × Bool))) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → evalDNF v x = evalDNF v y

private lemma guard_eval {n : ℕ} (q : List (List (Fin n × Bool))) (i : Fin n)
    (x : Fin n → Bool) :
    evalDNF (q.map fun t => (i,false)::t) x = (!x i && evalDNF q x) := by
  apply Bool.eq_iff_iff.mpr
  cases h : x i <;> simp [evalDNF,evalTerm,List.any_eq_true,h]

private lemma take_eval {n : ℕ} (q : List (List (Fin n × Bool))) (i : Fin n)
    (x : Fin n → Bool) :
    evalDNF ([(i,false)]::q) x = (!x i || evalDNF q x) := by
  simp [evalDNF,evalTerm]

private lemma separate {n : ℕ} {α : Type} (x : α → Fin n → Bool)
    (D : Finset α) (A : Finset (Fin n)) (i : Fin n)
    (h : ∀ u ∈ D, ∀ v ∈ D, (∀ j ∈ insert i A, x u j = x v j) → u = v)
    (b : Bool) :
    ∀ u ∈ D.filter (fun z => x z i = b), ∀ v ∈ D.filter (fun z => x z i = b),
      (∀ j ∈ A, x u j = x v j) → u = v := by
  intro u hu v hv eq
  obtain ⟨hu,p⟩ := mem_filter.mp hu
  obtain ⟨hv,q⟩ := mem_filter.mp hv
  apply h u hu v hv
  intro j hj
  rcases mem_insert.mp hj with rfl|a
  · exact p.trans q.symm
  exact eq j a

private lemma split_count {α : Type} (D : Finset α) (v : α → Bool) :
    (D.filter (fun z => v z = false)).card + (D.filter (fun z => v z = true)).card = D.card := by
  simpa using card_filter_add_card_filter_not (s:=D) (fun z => v z = false)

private lemma carve {n : ℕ} {α : Type} (x : α → Fin n → Bool)
    (D : Finset α) (A : Finset (Fin n))
    (h : ∀ u ∈ D, ∀ v ∈ D, (∀ j ∈ A, x u j = x v j) → u = v)
    (k : ℕ) (hk : k ≤ D.card) :
    ∃ q : List (List (Fin n × Bool)), q.length ≤ A.card+1 ∧ reads A q ∧
      (D.filter (fun z => evalDNF q (x z) = true)).card = k := by
  induction A using Finset.induction_on generalizing D k with
  | empty =>
    have sm : D.card ≤ 1 := by
      by_contra! big
      obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp big
      exact ne (h u hu v hv (by simp))
    rcases (show k = 0 ∨ k = D.card by omega) with rfl|rfl
    · exact ⟨[],by simp [reads,evalDNF]⟩
    exact ⟨[[]],by simp [reads,evalDNF,evalTerm]⟩
  | @insert i A hi ih =>
    let F := D.filter (fun z => x z i = false)
    let T := D.filter (fun z => x z i = true)
    have sum : F.card+T.card = D.card := split_count D (fun z => x z i)
    rw [card_insert_of_notMem hi]
    by_cases small : k ≤ F.card
    · obtain ⟨q,len,dep,cnt⟩ := ih F (separate x D A i h false) k small
      refine ⟨q.map (fun t => (i,false)::t),by rw [List.length_map]; omega,?_,?_⟩
      · intro u v eq
        rw [guard_eval,guard_eval,eq i (mem_insert_self _ _),
          dep u v (fun j hj => eq j (mem_insert_of_mem hj))]
      rw [← cnt]
      unfold F
      rw [filter_filter]
      apply congrArg Finset.card
      apply filter_congr
      intro z _
      simp [guard_eval]
    obtain ⟨q,len,dep,cnt⟩ := ih T (separate x D A i h true) (k-F.card) (by omega)
    refine ⟨[(i,false)]::q,by rw [List.length_cons]; omega,?_,?_⟩
    · intro u v eq
      rw [take_eval,take_eval,eq i (mem_insert_self _ _),
        dep u v (fun j hj => eq j (mem_insert_of_mem hj))]
    let R := D.filter (fun z => evalDNF ([(i,false)]::q) (x z) = true)
    have a : R.filter (fun z => x z i = false) = F := by
      unfold R F
      rw [filter_filter]
      apply filter_congr
      intro z _
      rw [take_eval]
      cases x z i <;> simp
    have b : R.filter (fun z => x z i = true) = T.filter (fun z => evalDNF q (x z) = true) := by
      unfold R T
      rw [filter_filter,filter_filter]
      apply filter_congr
      intro z _
      rw [take_eval]
      cases x z i <;> simp
    have add := split_count R (fun z => x z i)
    rw [a,b,cnt] at add
    change R.card = k
    omega

private lemma and_eval {n : ℕ} (a b : List (List (Fin n × Bool))) (x : Fin n → Bool) :
    evalDNF (a.flatMap fun t => b.map (t ++ ·)) x = (evalDNF a x && evalDNF b x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalDNF,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨t,ht,u,hu,rfl⟩,ok⟩
    simp only [evalTerm,List.all_append,Bool.and_eq_true] at ok
    exact ⟨⟨t,ht,ok.1⟩,u,hu,ok.2⟩
  · rintro ⟨⟨t,ht,atx⟩,⟨u,hu,bux⟩⟩
    refine ⟨t++u,⟨t,ht,u,hu,rfl⟩,?_⟩
    simp only [evalTerm,List.all_append,Bool.and_eq_true]
    exact ⟨atx,bux⟩

private lemma choose {n : ℕ} (v : List (List (Fin n × Bool))) (A : Finset (Fin n))
    (dep : reads A v) {α : Type} [Fintype α] (x : α → Fin n → Bool)
    (sep : ∀ u v, (∀ j ∈ A, x u j = x v j) → u = v)
    (k : ℕ) (even : Fintype.card α = k+k) :
    ∃ w : List (List (Fin n × Bool)), w.length ≤ (v.length+1)*(A.card+1) ∧ reads A w ∧
      (univ.filter (fun z => evalDNF w (x z) = true)).card = k ∧
      ((∀ a, evalDNF v a = true → evalDNF w a = true) ∨
       (∀ a, evalDNF w a = true → evalDNF v a = true)) := by
  let T := univ.filter (fun z => evalDNF v (x z) = true)
  let F := univ.filter (fun z => evalDNF v (x z) = false)
  by_cases rich : k ≤ T.card
  · obtain ⟨q,len,r,cnt⟩ := carve x T A (fun u _ z _ => sep u z) k rich
    refine ⟨v.flatMap (fun t => q.map (t ++ ·)),?_,?_,?_,Or.inr ?_⟩
    · have eq : (v.flatMap (fun t => q.map (t ++ ·))).length = v.length*q.length := by
        simp [List.length_flatMap]
      rw [eq]
      exact Nat.mul_le_mul (Nat.le_succ _) len
    · intro a b h
      rw [and_eval,and_eval,dep a b h,r a b h]
    · rw [← cnt]
      unfold T
      rw [filter_filter]
      apply congrArg Finset.card
      apply filter_congr
      intro z _
      simp [and_eval]
    · intro a ha
      rw [and_eval,Bool.and_eq_true] at ha
      exact ha.1
  have sum : F.card+T.card = k+k := by
    refine (split_count univ (fun z => evalDNF v (x z))).trans ?_
    rw [card_univ,even]
  obtain ⟨q,len,r,cnt⟩ := carve x F A (fun u _ z _ => sep u z) (k-T.card) (by omega)
  have ev (a) : evalDNF (v++q) a = (evalDNF v a || evalDNF q a) := List.any_append
  refine ⟨v++q,?_,?_,?_,Or.inl ?_⟩
  · rw [List.length_append,add_mul,mul_add,one_mul,mul_one]; omega
  · intro a b h
    rw [ev,ev,dep a b h,r a b h]
  · let U := univ.filter (fun z => evalDNF (v++q) (x z) = true)
    have a : U.filter (fun z => evalDNF v (x z) = true) = T := by
      unfold U T
      rw [filter_filter]
      apply filter_congr
      intro z _
      rw [ev]
      cases evalDNF v (x z) <;> simp
    have b : U.filter (fun z => evalDNF v (x z) = false) =
        F.filter (fun z => evalDNF q (x z) = true) := by
      unfold U F
      rw [filter_filter,filter_filter]
      apply filter_congr
      intro z _
      rw [ev]
      cases evalDNF v (x z) <;> simp
    have add := split_count U (fun z => evalDNF v (x z))
    rw [a,b,cnt] at add
    change U.card = k
    omega
  · intro z hz
    simp [ev,hz]

private lemma cancel {α : Type} [Fintype α] (k : ℕ) (even : Fintype.card α = k+k)
    (f : α → Bool) (cnt : (univ.filter (fun z => f z = true)).card = k) :
    ∑ z, pmOne (f z) = 0 := by
  have split := split_count univ f
  rw [card_univ,even,cnt] at split
  have neg : (univ.filter (fun z => ¬f z = true)).card = k := by
    simp only [Bool.not_eq_true]
    omega
  unfold pmOne
  rw [sum_ite,sum_const,sum_const,cnt,neg]
  simp

private lemma balance : OMA.R_mansour_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro n v A ne dep
  let X := {i : Fin n // i ∈ A} → Bool
  let Y := {i : Fin n // i ∉ A} → Bool
  let e : (Fin n → Bool) ≃ X × Y :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Bool)
  let x := fun z : X => e.symm (z,fun _ => false)
  have project (z : X) (r : Y) (i : Fin n) (hi : i ∈ A) :
      e.symm (z,r) i = z ⟨i,hi⟩ :=
    congrArg (fun p : X × Y => p.1 ⟨i,hi⟩) (e.apply_symm_apply (z,r))
  have sep (u t : X) (eq : ∀ i ∈ A, x u i = x t i) : u = t := by
    funext i
    obtain ⟨i,hi⟩ := i
    exact (project u _ i hi).symm.trans ((eq i hi).trans (project t _ i hi))
  obtain ⟨k,even⟩ : Even (Fintype.card X) := by
    have pos := card_pos.mpr ne
    change Even (Fintype.card (↥A → Bool))
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.even_pow.mpr ⟨by decide,by omega⟩
  obtain ⟨w,len,r,cnt,rel⟩ := choose v A dep x sep k even
  have sum := cancel k even (fun z => evalDNF w (x z)) cnt
  have lift : ∑ a, pmOne (evalDNF w a) = 0 := by
    rw [← e.symm.sum_comp (fun a => pmOne (evalDNF w a)),Fintype.sum_prod_type]
    have same (z : X) (y : Y) : evalDNF w (e.symm (z,y)) = evalDNF w (x z) := by
      apply r
      intro i hi
      exact (project z y i hi).trans (project z _ i hi).symm
    simp only [same,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum,mul_zero]
  have nonempty : 0 < w.length := by
    by_contra! h
    have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rw [emp] at lift
    simp [evalDNF,pmOne] at lift
  refine ⟨w++w,?_,?_,?_,?_⟩
  · rw [List.length_append]; omega
  · rw [List.length_append,mul_assoc]
    omega
  · unfold OMA.S_mansour_conjecture.fourierCoeff
    have dup (a) : evalDNF (w++w) a = evalDNF w a := by simp [evalDNF]
    simp only [dup,show ∀ a : Fin n → Bool, walshChar ∅ a = 1 by simp [walshChar],
      mul_one,lift,zero_div]
  · have dup (a) : evalDNF (w++w) a = evalDNF w a := by simp [evalDNF]
    simpa only [dup] using rel

end OMA.MansourCut

theorem OMA.solution : OMA.R_mansour_conjecture_R2_H2_R1_H2_R1.H2 :=
  OMA.MansourCut.balance
