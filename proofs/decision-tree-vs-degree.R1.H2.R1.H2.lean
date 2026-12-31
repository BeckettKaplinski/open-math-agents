import OMAReductions.R_decision_tree_vs_degree_R1_H2_R1

-- Credit: @iKzN

/-! A direct simulation for the catalogue DTree. One block is queried
by the outer tree only after all of its residual lower bound is spent.
The composition inequality itself is classical. -/

namespace OMA.BlockQueries
open OMA.S_decision_tree_vs_degree Finset

abbrev Word (n : ℕ) := Fin n → Bool

variable {n m b : ℕ}

def requires (f : Word n → Bool) (a : ℕ) : Prop :=
  ∀ T : DTree n, (∀ x, T.eval x = f x) → a ≤ T.depth

lemma onto {g : Word m → Bool} (hg : requires g b) (p : 0 < b) (v : Bool) :
    ∃ x, g x = v := by
  by_contra! h
  have eq (x) : (DTree.leaf (!v) : DTree m).eval x = g x := by
    change (!v) = g x
    have ne := h x
    revert ne
    cases v <;> cases g x <;> decide
  exact p.not_ge (hg _ eq)

lemma branch {g : Word m → Bool} {a : ℕ} (hg : requires g (a+1)) (j : Fin m) :
    ∃ v : Bool, requires (fun x => g (Function.update x j v)) a := by
  by_contra! bad
  unfold requires at bad
  push Not at bad
  obtain ⟨L,hl,u⟩ := bad false
  obtain ⟨R,hr,v⟩ := bad true
  have same (x : Word m) : (DTree.query j L R).eval x = g x := by
    rw [DTree.eval,hl,hr]
    cases h : x j <;> simp [← h]
  have z := hg _ same
  rw [DTree.depth] at z
  omega

def feed (σ : Fin n → Fin m → Bool → Bool) (X : Fin n → Word m) : Word (n*m) :=
  fun k => let p := finProdFinEquiv.symm k; σ p.1 p.2 (X p.1 p.2)

lemma feed_at (σ : Fin n → Fin m → Bool → Bool) (X : Fin n → Word m)
    (i : Fin n) (j : Fin m) : feed σ X (finProdFinEquiv (i,j)) = σ i j (X i j) := by
  simp [feed]

lemma substitute (σ : Fin n → Fin m → Bool → Bool) (X : Fin n → Word m)
    (i : Fin n) (u : Fin m → Bool → Bool) :
    feed (Function.update σ i (fun j v => σ i j (u j v))) X =
      feed σ (Function.update X i (fun j => u j (X i j))) := by
  funext k
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  by_cases h : a = i
  · subst a
    simp [feed_at]
  simp [feed_at,Function.update_of_ne h]

/-- At every block i, b - r i queries have already been paid for. -/
def Sim {n m : ℕ} (b : ℕ) (T : DTree (n*m)) : Prop :=
  ∀ (f : Word n → Bool) (g : Fin n → Word m → Bool) (r : Fin n → ℕ)
    (σ : Fin n → Fin m → Bool → Bool),
    (∀ i, 0 < r i) → (∀ i, requires (g i) (r i)) →
    (∀ X, T.eval (feed σ X) = f (fun i => g i (X i))) →
    ∃ P : DTree n, (∀ x, P.eval x = f x) ∧
      P.depth*b ≤ T.depth + ∑ i, (b - r i)

lemma reset_sum (r : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    (∑ j, (b - Function.update r i v j)) =
    b - v + ∑ j ∈ univ.erase i, (b - r j) := by
  rw [← sum_erase_add _ _ (mem_univ i),add_comm]
  simp only [Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma simulate (h : Word m → Bool) (hb : requires h b) (bp : 0 < b)
    (T : DTree (n*m)) : Sim b T := by
  induction T with
  | leaf v =>
    intro f g r σ pos hard eval
    refine ⟨.leaf v,?_,by simp [DTree.depth]⟩
    intro x
    choose X hx using fun i => onto (hard i) (pos i) (x i)
    simpa only [DTree.eval,hx] using eval X
  | query k L R left right =>
    intro f g r σ pos hard eval
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    let U := fun t : Bool => if t then R else L
    have sim (t : Bool) : Sim b (U t) := by cases t; exact left; exact right
    have len (t : Bool) : (U t).depth ≤ max L.depth R.depth := by
      cases t
      · exact le_max_left _ _
      exact le_max_right _ _
    have sub (u : Fin m → Bool → Bool) (v : Bool) (hv : ∀ a, u j a = v)
        (X : Fin n → Word m) :
        (U (σ i j v)).eval
            (feed (Function.update σ i (fun l a => σ i l (u l a))) X) =
        f (fun k => g k (Function.update X i (fun l => u l (X i l)) k)) := by
      rw [substitute,← eval,DTree.eval,feed_at,Function.update_self,hv]
      unfold U
      split <;> rfl
    by_cases unit : r i = 1
    · have step (v : Bool) : ∃ P : DTree n,
          (∀ x, P.eval x = f (Function.update x i v)) ∧
          P.depth*b ≤ max L.depth R.depth + ∑ j ∈ univ.erase i, (b - r j) := by
        obtain ⟨z,hz⟩ := onto (hard i) (pos i) v
        let u := fun (l : Fin m) (_ : Bool) => z l
        let σ' := Function.update σ i (fun l a => σ i l (u l a))
        let g' := Function.update g i h
        let r' := Function.update r i b
        have pr (k) : 0 < r' k := by
          by_cases ne : k = i
          · simpa [r',ne] using bp
          simpa [r',Function.update_of_ne ne] using pos k
        have low (k) : requires (g' k) (r' k) := by
          by_cases ne : k = i
          · simpa [g',r',ne] using hb
          simpa [g',r',Function.update_of_ne ne] using hard k
        have go (X) : (U (σ i j (z j))).eval (feed σ' X) =
            f (Function.update (fun k => g' k (X k)) i v) := by
          unfold σ'
          rw [sub u (z j) (fun _ => rfl)]
          apply congrArg f
          funext k
          by_cases ne : k = i
          · subst k
            simp only [Function.update_self]
            exact hz
          simp [g',Function.update_of_ne ne]
        obtain ⟨P,ep,cost⟩ := sim (σ i j (z j)) (fun x => f (Function.update x i v))
          g' r' σ' pr low go
        refine ⟨P,ep,?_⟩
        unfold r' at cost
        rw [reset_sum,Nat.sub_self,zero_add] at cost
        exact cost.trans (Nat.add_le_add_right (len _) _)
      obtain ⟨A,ea,ca⟩ := step false
      obtain ⟨B,eb,cb⟩ := step true
      refine ⟨.query i A B,?_,?_⟩
      · intro x
        rw [DTree.eval,ea,eb]
        split
        next h => rw [← h,Function.update_eq_self]
        next h => rw [← Bool.eq_false_iff.mpr h,Function.update_eq_self]
      rw [DTree.depth,DTree.depth,← sum_erase_add _ _ (mem_univ i),unit,add_mul,one_mul]
      rcases le_total A.depth B.depth with w|w
      · rw [max_eq_right w]
        omega
      rw [max_eq_left w]
      omega
    let a := r i - 1
    have a1 : r i = a+1 := Nat.succ_pred_eq_of_pos (pos i) |>.symm
    have hp : 0 < a := by omega
    have hardi := hard i
    rw [a1] at hardi
    obtain ⟨v,hv⟩ := branch hardi j
    let u := fun (l : Fin m) (t : Bool) => if l = j then v else t
    let σ' := Function.update σ i (fun l t => σ i l (u l t))
    let g' := Function.update g i (fun x => g i (Function.update x j v))
    let r' := Function.update r i a
    have pr (k) : 0 < r' k := by
      by_cases ne : k = i
      · simpa [r',ne] using hp
      simpa [r',Function.update_of_ne ne] using pos k
    have low (k) : requires (g' k) (r' k) := by
      by_cases ne : k = i
      · simpa [g',r',ne] using hv
      simpa [g',r',Function.update_of_ne ne] using hard k
    have go (X) : (U (σ i j v)).eval (feed σ' X) = f (fun k => g' k (X k)) := by
      unfold σ'
      rw [sub u v (by simp [u])]
      apply congrArg f
      funext k
      by_cases ne : k = i
      · subst k
        simp only [g',Function.update_self]
        apply congrArg (g i)
        funext l
        by_cases e : l = j
        · simp [e,u]
        simp [u,e]
      simp [g',Function.update_of_ne ne]
    obtain ⟨P,ep,cost⟩ := sim (σ i j v) f g' r' σ' pr low go
    refine ⟨P,ep,?_⟩
    unfold r' at cost
    rw [reset_sum] at cost
    rw [DTree.depth,← sum_erase_add _ _ (mem_univ i),a1]
    have := len (σ i j v)
    omega

end OMA.BlockQueries

open OMA.BlockQueries OMA.S_decision_tree_vs_degree

theorem OMA.solution : OMA.R_decision_tree_vs_degree_R1_H2_R1.H2 := by
  intro n m f g a b hf hg T ex
  by_cases z : b = 0
  · simp [z]
  let σ := fun (_ : Fin n) (_ : Fin m) (t : Bool) => t
  have E (X : Fin n → Word m) :
      T.eval (feed σ X) = f (fun i => g (X i)) := by
    rw [ex]
    simp only [feed_at,σ]
  obtain ⟨P,ep,cost⟩ := simulate g hg (Nat.pos_of_ne_zero z) T f (fun _ => g)
    (fun _ => b) σ (fun _ => Nat.pos_of_ne_zero z) (fun _ => hg) E
  simp only [Nat.sub_self,Finset.sum_const_zero,add_zero] at cost
  exact (Nat.mul_le_mul_right b (hf P ep)).trans cost
