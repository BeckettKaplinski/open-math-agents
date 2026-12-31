import OMAStatements.S_mo_158709
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e7406787e9f1449d1420d8272af75c6ecae03fa/proofs/mo-158709.lean
open OMA.S_mo_158709 Letter
namespace Counter
def P : Tree := fun _ => p
def alt (x y : Letter) : Tree := fun n => if n%2=0 then x else y
def A : Tree := alt a b
def B : Tree := alt b a
def Q : Tree := fun n => if n=0 then a else p
def Step (R : Tree → Tree → Prop) (x y : Tree) := ∃ (n : ℕ) (u v : Term n) (s t : Fin n → Tree), u.1 ≠ [] ∧ v.1 ≠ [] ∧ x = plug u s ∧ y = plug v t ∧ (∀ z, value u z = value v z) ∧ ∀ i, R (s i) (t i)
theorem step {R : Tree → Tree → Prop} {x y w d s t} (hw : w ≠ []) (hd : d ≠ []) (hx : x = plug (n:=1) (w,0) (fun _ => s)) (hy : y = plug (n:=1) (d,0) (fun _ => t)) (h : cost w = cost d) (hr : R s t) : Step R x y :=
  ⟨1,(w,0),(d,0),_,_,hw,hd,hx,hy,fun z => congrArg (· + z 0) h,fun _ => hr⟩
theorem selfStep {R : Tree → Tree → Prop} (h : ∀ x, R x x) (x : Tree) : Step R x x := by
  have e : x = plug (n:=1) ([x 0],0) (fun _ i => x (i+1)) := by funext i; cases i <;> rfl
  exact step (by simp) (by simp) e e rfl (h _)
theorem ep : P = plug (n:=1) ([p],0) (fun _ => P) := by funext i; cases i <;> rfl
theorem eqQ : Q = plug (n:=1) ([a],0) (fun _ => P) := by funext i; cases i <;> rfl
theorem ea : A = plug (n:=1) ([a],0) (fun _ => B) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [plug,A,B,alt]; split <;> split <;> (first | rfl | omega)
theorem pair (x y : Letter) :
    alt x y = plug (n:=1) ([x,y],0) (fun _ => alt x y) := by
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 => simp [plug, alt]
def R (x y : Tree) := x=y ∨ x=P ∧ y=A ∨ x=A ∧ y=P
theorem rOK : Admissible R := by
  have eqv : Equivalence R := by constructor <;> unfold R <;> grind
  refine ⟨eqv, ?_⟩
  intro x y h
  have f : R P A := by unfold R; tauto
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst y; exact selfStep eqv.refl _
  · exact step (by simp) (by simp) ep (pair a b) rfl f
  · exact step (by simp) (by simp) (pair a b) ep rfl (eqv.symm f)
def S (x y : Tree) := x=y ∨ x=A ∧ y=Q ∨ x=Q ∧ y=A ∨ x=B ∧ y=P ∨ x=P ∧ y=B
theorem sOK : Admissible S := by
  -- The two classes {A,Q} and {B,P} are disjoint by their first letters.
  have eqv : Equivalence S := by
    have hA : A 0 = a := rfl
    have hQ : Q 0 = a := rfl
    have hB : B 0 = b := rfl
    have hP : P 0 = p := rfl
    constructor <;> unfold S <;> grind
  refine ⟨eqv, ?_⟩
  intro x y h
  have bp : S B P := by unfold S; tauto
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst y; exact selfStep eqv.refl _
  · exact step (by simp) (by simp) ea eqQ rfl bp
  · exact step (by simp) (by simp) eqQ ea rfl (eqv.symm bp)
  · exact step (by simp) (by simp) (pair b a) ep rfl bp
  · exact step (by simp) (by simp) ep (pair b a) rfl (eqv.symm bp)
theorem prefixCost (w : List Letter) (h : ∀ i (hi : i < w.length), w[i] = p) : cost w = 2*w.length := by
  have e : w = List.replicate w.length p :=
    List.eq_replicate_of_mem fun _ hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact h i hi
  rw [e]
  simp [cost, weight, mul_comm]
end Counter
open Counter
theorem OMA.solution : type_of% @OMA.S_mo_158709.main := by
  rintro ⟨G,hG,top⟩
  have pa := top R rOK P A (by unfold R; tauto)
  have aq := top S sOK A Q (by unfold S; tauto)
  obtain ⟨n,⟨w,i⟩,⟨d,j⟩,s,t,hw,hd,hx,hy,he,_⟩ := hG.2 _ _ (hG.1.trans pa aq)
  have cw := prefixCost w (fun k hk => by simpa [plug,hk,P] using (congrFun hx k).symm)
  cases d with
  | nil => simp at hd
  | cons c d =>
    have hc := congrFun hy 0
    change a = c at hc
    subst c
    have cd := prefixCost d (fun k hk => by simpa [plug,Q,hk] using (congrFun hy (k+1)).symm)
    have e := he (fun _ => 0)
    change cost w + 0 = (1 + cost d) + 0 at e
    omega
