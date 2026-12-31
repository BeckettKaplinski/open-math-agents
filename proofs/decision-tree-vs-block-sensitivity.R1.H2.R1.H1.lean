import OMAReductions.R_decision_tree_vs_block_sensitivity_R1_H2_R1
import Mathlib

-- Credit: @iKzN

open OMA.S_decision_tree_vs_block_sensitivity Finset

namespace OMA.CertificateDepth
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def Pack (f : Word n → Bool) (x : Word n) (k : ℕ) :=
  ∃ B : Fin k → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i, f (flip x (B i)) ≠ f x

def Cap (f : Word n → Bool) (u : Bool → ℕ) :=
  ∀ x k, Pack f x k → k ≤ u (f x)

lemma cap_bs (f : Word n → Bool) : Cap f (fun _ => bs f) := by
  intro x k h
  refine le_csSup (s := {r | ∃ y, Pack f y r}) ?_ ⟨x,h⟩
  refine ⟨n,?_⟩
  rintro r ⟨y,B,dis,sens⟩
  have pick (i : Fin r) : ∃ a, a ∈ B i := by
    by_contra! empty
    have e : flip y (B i) = y := by funext a; simp [OMA.S_decision_tree_vs_block_sensitivity.flip,empty a]
    exact sens i (congrArg f e)
  choose p hp using pick
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (hp i) (eq.symm ▸ hp j)
  simpa using Fintype.card_le_of_injective p inj

lemma bounded {f : Word n → Bool} {u : Bool → ℕ} {b : ℕ}
    (cap : Cap f u) (h : ∀ c, u c ≤ b) : bs f ≤ b := by
  unfold bs
  refine csSup_le ⟨0,fun _ => false,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ ?_
  rintro r ⟨x,B,d,s⟩
  exact (cap x r ⟨B,d,s⟩).trans (h _)

def pin (A : Finset (Fin n)) (y z : Word n) : Word n := fun i =>
  if i ∈ A then y i else z i

/-- Fixing the variables of a certificate gives a free extra block
at each point whose output disagrees with that certificate. -/
lemma reserve {f : Word n → Bool} {A : Finset (Fin n)} {x : Word n}
    (cert : ∀ w : Word n, (∀ i ∈ A, w i = x i) → f w = f x)
    (y z : Word n) (r : ℕ) (h : Pack (fun w => f (pin A y w)) z r) :
    Pack f (pin A y z) r ∧
    (f (pin A y z) ≠ f x → Pack f (pin A y z) (r+1)) := by
  obtain ⟨B,dis,sens⟩ := h
  let R := fun i => B i \ A
  let w := pin A y z
  have rr (i j) (ne : i ≠ j) : Disjoint (R i) (R j) :=
    (dis i j ne).mono sdiff_subset sdiff_subset
  have ss (i) : f (flip w (R i)) ≠ f w := by
    have eq : flip w (R i) = pin A y (flip z (B i)) := by
      funext a
      by_cases ha : a ∈ A <;> simp [R,w,pin,OMA.S_decision_tree_vs_block_sensitivity.flip,ha]
    rw [eq]
    exact sens i
  refine ⟨⟨R,rr,ss⟩,?_⟩
  intro ne
  let E := A.filter (fun a => w a ≠ x a)
  have ex : f (flip w E) = f x := by
    apply cert
    intro i hi
    simp only [OMA.S_decision_tree_vs_block_sensitivity.flip,E,mem_filter,hi,true_and]
    cases w i <;> cases x i <;> decide
  have cross (i) : Disjoint E (R i) := by
    exact disjoint_left.mpr fun _ he hr => (mem_sdiff.mp hr).2 (mem_filter.mp he).1
  refine ⟨Fin.cons E R,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa using cross _
    · simpa using (cross _).symm
    · simp only [Fin.cons_succ]
      exact rr _ _ (by simpa using hij)
  · intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero]
      exact ex.trans_ne ne.symm
    · rw [Fin.cons_succ]
      exact ss _

/-- Join subtrees which are correct on each assignment to A. -/
lemma query_set (f : Word n → Bool) (A : Finset (Fin n)) (L : ℕ)
    (h : ∀ y : Word n, ∃ t : DTree n, t.depth ≤ L ∧
       ∀ z, (∀ i ∈ A, z i = y i) → t.eval z = f z) :
    ∃ t : DTree n, t.depth ≤ A.card + L ∧ ∀ z, t.eval z = f z := by
  induction A using Finset.induction_on generalizing L with
  | empty =>
    obtain ⟨t,sz,eq⟩ := h (fun _ => false)
    exact ⟨t,by simpa using sz,fun z => eq z (by simp)⟩
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi,show A.card + 1 + L = A.card + (L+1) by omega]
    apply ih
    intro y
    have sub (b : Bool) : ∃ t : DTree n, t.depth ≤ L ∧
        ∀ z, z i = b → (∀ j ∈ A, z j = y j) → t.eval z = f z := by
      obtain ⟨t,sz,eq⟩ := h (Function.update y i b)
      refine ⟨t,sz,?_⟩
      intro z e same
      apply eq z
      intro j hj
      by_cases ji : j = i
      · simp [ji,e]
      simpa only [Function.update_of_ne ji] using same j ((mem_insert.mp hj).resolve_left ji)
    obtain ⟨a,asz,ae⟩ := sub false
    obtain ⟨b,bsz,be⟩ := sub true
    refine ⟨.node i a b,Nat.succ_le_succ (max_le asz bsz),?_⟩
    intro z same
    rw [DTree.eval]
    cases e : z i
    · exact ae z e same
    · exact be z e same

lemma optimal (f : Word n → Bool) :
    ∃ t : DTree n, t.depth ≤ D f ∧ ∀ z, t.eval z = f z := by
  refine Nat.sInf_mem (s := {d | ∃ t : DTree n, t.depth ≤ d ∧ ∀ z, t.eval z = f z}) ?_
  refine ⟨(univ : Finset (Fin n)).card + 0,?_⟩
  apply query_set f
  intro y
  refine ⟨.leaf (f y),le_rfl,?_⟩
  intro z same
  have eq : z = y := funext (fun i => same i (mem_univ i))
  rw [eq]
  rfl

lemma peel (b t L : ℕ)
    (hard : ∀ f : Word n → Bool, bs f ≤ b →
      (∀ (x : Word n) (A : Finset (Fin n)), A.card ≤ t →
        ∃ y : Word n, (∀ i ∈ A, y i = x i) ∧ f y ≠ f x) → D f ≤ L)
    (r : ℕ) (f : Word n → Bool) (u : Bool → ℕ)
    (cap : Cap f u) (top : ∀ c, u c ≤ b) (sum : u false + u true ≤ r) :
    ∃ T : DTree n, T.depth ≤ r*t+L ∧ ∀ z, T.eval z = f z := by
  induction r using Nat.strong_induction_on generalizing f u with
  | h r ih =>
    by_cases small : ∃ (x : Word n) (A : Finset (Fin n)), A.card ≤ t ∧
        ∀ w : Word n, (∀ i ∈ A, w i = x i) → f w = f x
    · obtain ⟨x,A,sz,cert⟩ := small
      by_cases con : ∀ z, f z = f x
      · exact ⟨.leaf (f x),Nat.zero_le _,fun z => (con z).symm⟩
      push Not at con
      obtain ⟨p,hp⟩ := con
      have empty (g : Word n → Bool) (z : Word n) : Pack g z 0 :=
        ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      have py : pin A p p = p := by funext i; simp [pin]
      have one := (reserve cert p p 0 (empty _ _)).2 (by rw [py]; exact hp)
      rw [py] at one
      have pos := cap p 1 one
      let v := fun c => if c = f x then u c else u c - 1
      have less : v false + v true < r := by
        unfold v
        revert hp pos
        cases f x <;> cases f p <;> simp <;> omega
      let s := v false + v true
      have sub (y : Word n) : ∃ T : DTree n, T.depth ≤ s*t+L ∧
          ∀ z, (∀ i ∈ A, z i = y i) → T.eval z = f z := by
        let g := fun z => f (pin A y z)
        have cap' : Cap g v := by
          intro z k pack
          obtain ⟨base,extra⟩ := reserve cert y z k pack
          unfold v g
          split
          · exact cap _ _ base
          next h => exact Nat.le_sub_one_of_lt (cap _ _ (extra h))
        have top' (c) : v c ≤ b := by unfold v; split <;> have := top c <;> omega
        obtain ⟨T,szT,eq⟩ := ih s less g v cap' top' le_rfl
        refine ⟨T,szT,?_⟩
        intro z h
        have pin_eq : pin A y z = z := by
          funext i
          by_cases iA : i ∈ A
          · simp [pin,iA,h i iA]
          simp [pin,iA]
        rw [eq]
        exact congrArg f pin_eq
      obtain ⟨T,bound,eq⟩ := query_set f A _ sub
      have mult := Nat.mul_le_mul_right t (show s+1 ≤ r from less)
      rw [Nat.add_mul,one_mul] at mult
      exact ⟨T,by omega,eq⟩
    obtain ⟨T,sz,eq⟩ := optimal f
    refine ⟨T,sz.trans ((hard f (bounded cap top) ?_).trans (Nat.le_add_left _ _)),eq⟩
    intro x A sa
    by_contra! h
    exact small ⟨x,A,sa,h⟩

end OMA.CertificateDepth

theorem OMA.solution : OMA.R_decision_tree_vs_block_sensitivity_R1_H2_R1.H1 := by
  intro n b t L hard f upper
  have cap : OMA.CertificateDepth.Cap f (fun _ => b) :=
    fun x k h => (OMA.CertificateDepth.cap_bs f x k h).trans upper
  have ok := OMA.CertificateDepth.peel b t L hard (2*b) f (fun _ => b)
    cap (fun _ => le_rfl) (by simp [two_mul])
  exact Nat.sInf_le (s := {d | ∃ T : DTree n, T.depth ≤ d ∧ ∀ z, T.eval z = f z}) ok
