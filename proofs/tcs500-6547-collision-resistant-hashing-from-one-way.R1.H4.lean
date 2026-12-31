import OMAReductions.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H4

open OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way

-- ============================================================
-- LAYER 0: Basic budget, runFor, and TypedMachine lemmas
-- ============================================================

lemma budget_mono {c d n1 n2 : Nat} (h : n1 ≤ n2) :
    budget c d n1 ≤ budget c d n2 :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d)

lemma budget_add_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 n + budget c2 d2 n ≤ budget (c1 + c2) (max d1 d2) n := by
  unfold budget
  have h1 : (n + 1) ^ d1 ≤ (n + 1) ^ max d1 d2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d1 d2)
  have h2 : (n + 1) ^ d2 ≤ (n + 1) ^ max d1 d2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d1 d2)
  calc c1 * (n + 1) ^ d1 + c2 * (n + 1) ^ d2
      ≤ c1 * (n + 1) ^ max d1 d2 + c2 * (n + 1) ^ max d1 d2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c1 + c2) * (n + 1) ^ max d1 d2 := (Nat.add_mul _ _ _).symm

lemma budget_mul_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 n * budget c2 d2 n ≤ budget (c1 * c2) (d1 + d2) n := by
  unfold budget
  rw [pow_add]
  have : c1 * (n + 1) ^ d1 * (c2 * (n + 1) ^ d2) = c1 * c2 * ((n + 1) ^ d1 * (n + 1) ^ d2) := by
    ring
  rw [this]

lemma budget_comp_le (c1 d1 c2 d2 n : Nat) :
    budget c1 d1 (budget c2 d2 n) ≤ budget (c1 * (c2 + 1) ^ d1) (d1 * d2) n := by
  unfold budget
  have h1 : c2 * (n + 1) ^ d2 + 1 ≤ (c2 + 1) * (n + 1) ^ d2 := by
    have hp : 1 ≤ (n + 1) ^ d2 := Nat.one_le_pow d2 (n + 1) (Nat.succ_pos n)
    nlinarith
  have h2 : (c2 * (n + 1) ^ d2 + 1) ^ d1 ≤ ((c2 + 1) * (n + 1) ^ d2) ^ d1 :=
    Nat.pow_le_pow_left h1 d1
  rw [mul_pow, ← pow_mul, Nat.mul_comm d2 d1] at h2
  calc c1 * (c2 * (n + 1) ^ d2 + 1) ^ d1
      ≤ c1 * ((c2 + 1) ^ d1 * (n + 1) ^ (d1 * d2)) := Nat.mul_le_mul_left _ h2
    _ = c1 * (c2 + 1) ^ d1 * (n + 1) ^ (d1 * d2) := by ring

lemma runFor_mono {m : Machine} {k k' : Nat} {s : Snapshot m} {y : Bits}
    (h : runFor m k s = some y) (hle : k ≤ k') :
    runFor m k' s = some y := by
  induction k generalizing k' s with
  | zero => simp [runFor] at h
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [runFor] at h ⊢
      cases hstep : m.step s.control (fun i => s.tape i (s.position i)) with
      | none =>
        rw [hstep] at h
        exact h
      | some res =>
        rw [hstep] at h
        exact ih h (Nat.le_of_succ_le_succ hle)

lemma runFor_length_le {m : Machine} {k : Nat} {s : Snapshot m} {y : Bits}
    (h : runFor m k s = some y) :
    y.length ≤ s.emitted.length + k := by
  induction k generalizing s with
  | zero => simp [runFor] at h
  | succ k ih =>
    simp only [runFor] at h
    cases hstep : m.step s.control (fun i => s.tape i (s.position i)) with
    | none =>
      rw [hstep] at h
      cases h
      omega
    | some res =>
      rw [hstep] at h
      rcases res with ⟨q, w, d, bit⟩
      have h' := ih h
      simp only [List.length_append] at h'
      have hbit : bit.toList.length ≤ 1 := by cases bit <;> simp
      omega

-- Typed Machine (arbitrary finite State type)
structure TypedMachine (State : Type) (t b : Nat) where
  init : State
  step : State → (Fin (t + 1) → Fin (b + 3)) →
    Option (State × (Fin (t + 1) → Fin (b + 3)) × (Fin (t + 1) → Fin 3) × Option Bool)

structure TSnap (State : Type) (t b : Nat) where
  control : State
  position : Fin (t + 1) → Int
  tape : Fin (t + 1) → Int → Fin (b + 3)
  emitted : Bits

def tStart {State : Type} {t b : Nat} (tm : TypedMachine State t b) (x : Bits) :
    TSnap State t b where
  control := tm.init
  position := fun _ => 0
  tape := fun i j =>
    if i.val = 0 ∧ 0 ≤ j then
      match x[j.toNat]? with
      | some true => 2
      | some false => 1
      | none => 0
    else 0
  emitted := []

inductive TReaches {State : Type} {t b : Nat} (tm : TypedMachine State t b) :
    Nat → TSnap State t b → TSnap State t b → Prop where
  | refl (s : TSnap State t b) : TReaches tm 0 s s
  | step {k : Nat} {s s' : TSnap State t b}
      {q : State} {write : Fin (t + 1) → Fin (b + 3)}
      {dir : Fin (t + 1) → Fin 3} {bit : Option Bool} :
      tm.step s.control (fun i => s.tape i (s.position i)) = some (q, write, dir, bit) →
      TReaches tm k
        { control := q
          position := fun i => s.position i + ((dir i).val : Int) - 1
          tape := fun i j => if s.position i = j then write i else s.tape i j
          emitted := s.emitted ++ bit.toList } s' →
      TReaches tm (k + 1) s s'

lemma TReaches.trans {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {k1 k2 : Nat} {s1 s2 s3 : TSnap State t b}
    (h1 : TReaches tm k1 s1 s2) (h2 : TReaches tm k2 s2 s3) :
    TReaches tm (k1 + k2) s1 s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact TReaches.step hs (ih h2)

lemma TReaches.single {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {s : TSnap State t b} {q : State} {write : Fin (t + 1) → Fin (b + 3)}
    {dir : Fin (t + 1) → Fin 3} {bit : Option Bool}
    (hs : tm.step s.control (fun i => s.tape i (s.position i)) = some (q, write, dir, bit)) :
    TReaches tm 1 s
      { control := q
        position := fun i => s.position i + ((dir i).val : Int) - 1
        tape := fun i j => if s.position i = j then write i else s.tape i j
        emitted := s.emitted ++ bit.toList } :=
  TReaches.step hs (TReaches.refl _)

lemma TReaches.congr_end {State : Type} {t b : Nat} {tm : TypedMachine State t b}
    {k : Nat} {s s1 s2 : TSnap State t b} (h : TReaches tm k s s1)
    (hc : s1.control = s2.control) (hp : s1.position = s2.position)
    (ht : s1.tape = s2.tape) (he : s1.emitted = s2.emitted) :
    TReaches tm k s s2 := by
  cases s1; cases s2; simp only at hc hp ht he; subst hc hp ht he; exact h

noncomputable def stateEquiv {State : Type} [Fintype State] [DecidableEq State]
    (init : State) : State ≃ Fin ((Fintype.card State - 1) + 1) :=
  have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨init⟩
  let e0 : State ≃ Fin ((Fintype.card State - 1) + 1) :=
    (Fintype.equivFin State).trans (finCongr (by omega))
  e0.trans (Equiv.swap (e0 init) 0)

lemma stateEquiv_init {State : Type} [Fintype State] [DecidableEq State] (init : State) :
    stateEquiv init init = 0 := by
  simp [stateEquiv]

noncomputable def TypedMachine.toMachine {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) : Machine where
  q := Fintype.card State - 1
  t := t
  b := b
  step := fun q syms =>
    let e := stateEquiv tm.init
    (tm.step (e.symm q) syms).map fun (q', w, d, bit) => (e q', w, d, bit)

noncomputable def liftSnap {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (s : TSnap State t b) :
    Snapshot tm.toMachine where
  control := stateEquiv tm.init s.control
  position := s.position
  tape := s.tape
  emitted := s.emitted

lemma liftSnap_tStart {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (x : Bits) :
    liftSnap tm (tStart tm x) = startState tm.toMachine x := by
  dsimp [liftSnap, tStart, startState]
  rw [stateEquiv_init]
  rfl

lemma TypedMachine.runFor_of_reaches {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) {k : Nat} {s s' : TSnap State t b}
    (hr : TReaches tm k s s')
    (hhalt : tm.step s'.control (fun i => s'.tape i (s'.position i)) = none) :
    runFor tm.toMachine (k + 1) (liftSnap tm s) = some s'.emitted := by
  induction hr with
  | refl s =>
    rw [runFor]
    simp [TypedMachine.toMachine, liftSnap, hhalt]
  | step hs _ ih =>
    rw [runFor]
    simp only [TypedMachine.toMachine, liftSnap, Equiv.symm_apply_apply, hs, Option.map_some]
    exact ih hhalt

lemma TypedMachine.feasible_of_reaches {State : Type} [Fintype State] [DecidableEq State]
    {t b : Nat} (tm : TypedMachine State t b) (f : Bits → Bits) (c d : Nat)
    (h : ∀ x : Bits, ∃ k ≤ budget c d x.length, ∃ s' : TSnap State t b,
      TReaches tm k (tStart tm x) s' ∧
      tm.step s'.control (fun i => s'.tape i (s'.position i)) = none ∧
      s'.emitted = f x) :
    feasible f := by
  refine ⟨tm.toMachine, c + 1, d, fun x => ?_⟩
  obtain ⟨k, hk, s', hr, hhalt, hout⟩ := h x
  have hrun := tm.runFor_of_reaches hr hhalt
  rw [liftSnap_tStart, hout] at hrun
  have hle : k + 1 ≤ budget (c + 1) d x.length := by
    unfold budget at hk ⊢
    have hp : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    nlinarith
  exact runFor_mono hrun hle

-- ============================================================
-- LAYER 1: StackMachine (K stk, 2 oracle Machines) -> TypedMachine
-- ============================================================

inductive StackOp (K : Nat) where
  | nop
  | push (i : Fin K) (b : Bool)
  | pop (i : Fin K)
  | emit (b : Bool)
  | call (o : Fin 2) (inp out : Fin K)
  deriving DecidableEq

structure StackMachine (Q : Type) (K : Nat) where
  init : Q
  step : Q → (Fin K → Option Bool) → Option (Q × StackOp K)

structure StackState (K : Nat) where
  stk : Fin K → Bits
  emitted : Bits

def initStackState (K : Nat) (hK : 2 ≤ K) (x : Bits) : StackState K where
  stk := fun i => if i.val = 0 then x else []
  emitted := []

def tops {K : Nat} (st : Fin K → Bits) : Fin K → Option Bool :=
  fun i => (st i).head?

def applyStackOp {K : Nat} (f : Fin 2 → Bits → Bits) (op : StackOp K) (s : StackState K) :
    StackState K :=
  match op with
  | .nop => s
  | .push i b => { s with stk := Function.update s.stk i (b :: s.stk i) }
  | .pop i => { s with stk := Function.update s.stk i (s.stk i).tail }
  | .emit b => { s with emitted := s.emitted ++ [b] }
  | .call o inp out =>
      let w := s.stk inp
      let s1 := Function.update s.stk inp []
      { s with stk := Function.update s1 out ((f o w).reverse ++ s1 out) }

def stackOpCost {K : Nat} (costFn : Fin 2 → Nat → Nat) (op : StackOp K) (s : StackState K) : Nat :=
  match op with
  | .nop => 1
  | .push _ _ => 2
  | .pop _ => 1
  | .emit _ => 1
  | .call o inp _ => costFn o (s.stk inp).length

inductive SMReaches {Q : Type} {K : Nat} (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat) :
    Nat → Q → StackState K → Q → StackState K → Prop where
  | refl (q : Q) (s : StackState K) : SMReaches sm f costFn 0 q s q s
  | step {k : Nat} {q q' qEnd : Q} {st stEnd : StackState K} {op : StackOp K} :
      sm.step q (tops st.stk) = some (q', op) →
      SMReaches sm f costFn k q' (applyStackOp f op st) qEnd stEnd →
      SMReaches sm f costFn (stackOpCost costFn op st + k) q st qEnd stEnd

lemma SMReaches.trans {Q : Type} {K : Nat} {sm : StackMachine Q K}
    {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    {k1 k2 : Nat} {q1 q2 q3 : Q} {s1 s2 s3 : StackState K}
    (h1 : SMReaches sm f costFn k1 q1 s1 q2 s2) (h2 : SMReaches sm f costFn k2 q2 s2 q3 s3) :
    SMReaches sm f costFn (k1 + k2) q1 s1 q3 s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc]
    exact SMReaches.step hs (ih h2)

def numTapes (K : Nat) (oracles : Fin 2 → Machine) : Nat :=
  K + ((oracles 0).t + 1) + ((oracles 1).t + 1)

def totalT (K : Nat) (oracles : Fin 2 → Machine) : Nat :=
  numTapes K oracles - 1

lemma totalT_succ (K : Nat) (oracles : Fin 2 → Machine) :
    totalT K oracles + 1 = numTapes K oracles := by
  unfold totalT numTapes; omega

def totalB (oracles : Fin 2 → Machine) : Nat :=
  2 * (max (oracles 0).b (oracles 1).b + 3) + 1

def stackTape {K : Nat} (oracles : Fin 2 → Machine) (i : Fin K) : Fin (totalT K oracles + 1) :=
  ⟨i.val, by rw [totalT_succ]; unfold numTapes; omega⟩

def oracleOff (K : Nat) (oracles : Fin 2 → Machine) (o : Fin 2) : Nat :=
  if o.val = 0 then K else K + ((oracles 0).t + 1)

def oracleTape (K : Nat) (oracles : Fin 2 → Machine) (o : Fin 2) (j : Fin ((oracles o).t + 1)) : Fin (totalT K oracles + 1) :=
  ⟨oracleOff K oracles o + j.val, by
    have hj := j.isLt
    rw [totalT_succ]; unfold numTapes oracleOff
    fin_cases o <;> simp at hj ⊢ <;> omega⟩

lemma stackTape_ne_oracleTape {K : Nat} (oracles : Fin 2 → Machine) (i : Fin K) (o : Fin 2) (j : Fin ((oracles o).t + 1)) :
    stackTape oracles i ≠ oracleTape K oracles o j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [stackTape, oracleTape, oracleOff] at hv
  fin_cases o <;> simp at hv <;> omega

lemma oracleTape_inj {K : Nat} (oracles : Fin 2 → Machine) {o1 o2 : Fin 2} {j1 : Fin ((oracles o1).t + 1)}
    {j2 : Fin ((oracles o2).t + 1)}
    (h : oracleTape K oracles o1 j1 = oracleTape K oracles o2 j2) :
    o1 = o2 ∧ j1.val = j2.val := by
  have hv := congrArg Fin.val h
  have hj1 := j1.isLt; have hj2 := j2.isLt
  simp only [oracleTape, oracleOff] at hv
  fin_cases o1 <;> fin_cases o2 <;> simp at hv hj1 hj2 ⊢ <;> omega

lemma stackTape_inj {K : Nat} (oracles : Fin 2 → Machine) {i1 i2 : Fin K} (h : stackTape oracles i1 = stackTape oracles i2) :
    i1 = i2 := by
  ext; simpa [stackTape] using congrArg Fin.val h

-- Symbol encoding
def bitSym (oracles : Fin 2 → Machine) (b : Bool) : Fin (totalB oracles + 3) :=
  if b then ⟨2, by unfold totalB; omega⟩ else ⟨1, by unfold totalB; omega⟩

def markSym (oracles : Fin 2 → Machine) : Fin (totalB oracles + 3) :=
  ⟨3, by unfold totalB; omega⟩

def encO (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool)
    (sym : Fin ((oracles o).b + 3)) : Fin (totalB oracles + 3) :=
  ⟨1 + (if isOrig then (oracles o).b + 3 else 0) + sym.val, by
    unfold totalB
    have hbo : (oracles o).b ≤ max (oracles 0).b (oracles 1).b := by
      fin_cases o
      · exact le_max_left _ _
      · exact le_max_right _ _
    cases isOrig <;> simp <;> omega⟩

def decO (oracles : Fin 2 → Machine) (o : Fin 2) (v : Fin (totalB oracles + 3)) :
    Option (Bool × Fin ((oracles o).b + 3)) :=
  if h0 : v.val = 0 then none
  else
    let u := v.val - 1
    if h1 : u < (oracles o).b + 3 then some (false, ⟨u, h1⟩)
    else
      let u2 := u - ((oracles o).b + 3)
      if h2 : u2 < (oracles o).b + 3 then some (true, ⟨u2, h2⟩)
      else none

lemma decO_zero (oracles : Fin 2 → Machine) (o : Fin 2) : decO oracles o 0 = none := by
  simp [decO]

lemma decO_encO (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool) (sym : Fin ((oracles o).b + 3)) :
    decO oracles o (encO oracles o isOrig sym) = some (isOrig, sym) := by
  unfold decO encO
  cases isOrig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h1 : 1 + sym.val ≠ 0 := by omega
    have h2 : 1 + sym.val - 1 < (oracles o).b + 3 := by omega
    simp only [h1, ↓reduceDIte, h2, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    ext; simp
  | true =>
    simp only [↓reduceIte]
    have h1 : 1 + ((oracles o).b + 3) + sym.val ≠ 0 := by omega
    have h2 : ¬(1 + ((oracles o).b + 3) + sym.val - 1 < (oracles o).b + 3) := by omega
    have h3 : 1 + ((oracles o).b + 3) + sym.val - 1 - ((oracles o).b + 3) < (oracles o).b + 3 := by
      omega
    simp only [h1, ↓reduceDIte, h2, h3, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    ext; simp; omega

lemma encO_ne_zero (oracles : Fin 2 → Machine) (o : Fin 2) (isOrig : Bool) (sym : Fin ((oracles o).b + 3)) :
    encO oracles o isOrig sym ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [encO] at hv

section CompileSM

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {K : Nat} (hK : 2 ≤ K) (oracles : Fin 2 → Machine)

-- State space for compiled machine
inductive SMTag (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) where
  | initStart
  | initWrite (b : Bool)
  | initRead
  | initRet
  | initRev
  | initRevW (b : Bool)
  | sm (q : Q)
  | pushW (q : Q) (i : Fin K) (b : Bool)
  | oLoad0 (o : Fin 2) (q : Q) (inp out : Fin K)
  | oLoadRest (o : Fin 2) (q : Q) (inp out : Fin K)
  | oLoadRet (o : Fin 2) (q : Q) (out : Fin K)
  | oRun (o : Fin 2) (q : Q) (out : Fin K) (sq : Fin ((oracles o).q + 1))
  | oEmitW (o : Fin 2) (q : Q) (out : Fin K) (sq : Fin ((oracles o).q + 1)) (b : Bool)
  | oCleanL (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  | oCleanR (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  | oCleanRet (o : Fin 2) (q : Q) (j : Fin ((oracles o).t + 1))
  deriving DecidableEq

-- Fintype instance for SMTag via explicit sum equivalence
private abbrev SMTagSum (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) :=
  (Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Bool) ⊕
  (Q ⊕ (Q × Fin K × Bool)) ⊕
  ((Fin 2 × Q × Fin K × Fin K) ⊕ (Fin 2 × Q × Fin K × Fin K) ⊕ (Fin 2 × Q × Fin K)) ⊕
  ((Σ o : Fin 2, Q × Fin K × Fin ((oracles o).q + 1)) ⊕
   (Σ o : Fin 2, Q × Fin K × Fin ((oracles o).q + 1) × Bool)) ⊕
  ((Σ o : Fin 2, Q × Fin ((oracles o).t + 1)) ⊕
   (Σ o : Fin 2, Q × Fin ((oracles o).t + 1)) ⊕
   (Σ o : Fin 2, Q × Fin ((oracles o).t + 1)))

def smTagEquiv (Q : Type) (K : Nat) (oracles : Fin 2 → Machine) :
    SMTag Q K oracles ≃ SMTagSum Q K oracles where
  toFun
    | .initStart => .inl (.inl ())
    | .initWrite b => .inl (.inr (.inl b))
    | .initRead => .inl (.inr (.inr (.inl ())))
    | .initRet => .inl (.inr (.inr (.inr (.inl ()))))
    | .initRev => .inl (.inr (.inr (.inr (.inr (.inl ())))))
    | .initRevW b => .inl (.inr (.inr (.inr (.inr (.inr b)))))
    | .sm q => .inr (.inl (.inl q))
    | .pushW q i b => .inr (.inl (.inr (q, i, b)))
    | .oLoad0 o q inp out => .inr (.inr (.inl (.inl (o, q, inp, out))))
    | .oLoadRest o q inp out => .inr (.inr (.inl (.inr (.inl (o, q, inp, out)))))
    | .oLoadRet o q out => .inr (.inr (.inl (.inr (.inr (o, q, out)))))
    | .oRun o q out sq => .inr (.inr (.inr (.inl (.inl ⟨o, q, out, sq⟩))))
    | .oEmitW o q out sq b => .inr (.inr (.inr (.inl (.inr ⟨o, q, out, sq, b⟩))))
    | .oCleanL o q j => .inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩))))
    | .oCleanR o q j => .inr (.inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩)))))
    | .oCleanRet o q j => .inr (.inr (.inr (.inr (.inr (.inr ⟨o, q, j⟩)))))
  invFun
    | .inl (.inl ()) => .initStart
    | .inl (.inr (.inl b)) => .initWrite b
    | .inl (.inr (.inr (.inl ()))) => .initRead
    | .inl (.inr (.inr (.inr (.inl ())))) => .initRet
    | .inl (.inr (.inr (.inr (.inr (.inl ()))))) => .initRev
    | .inl (.inr (.inr (.inr (.inr (.inr b))))) => .initRevW b
    | .inr (.inl (.inl q)) => .sm q
    | .inr (.inl (.inr (q, i, b))) => .pushW q i b
    | .inr (.inr (.inl (.inl (o, q, inp, out)))) => .oLoad0 o q inp out
    | .inr (.inr (.inl (.inr (.inl (o, q, inp, out))))) => .oLoadRest o q inp out
    | .inr (.inr (.inl (.inr (.inr (o, q, out))))) => .oLoadRet o q out
    | .inr (.inr (.inr (.inl (.inl ⟨o, q, out, sq⟩)))) => .oRun o q out sq
    | .inr (.inr (.inr (.inl (.inr ⟨o, q, out, sq, b⟩)))) => .oEmitW o q out sq b
    | .inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩)))) => .oCleanL o q j
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨o, q, j⟩))))) => .oCleanR o q j
    | .inr (.inr (.inr (.inr (.inr (.inr ⟨o, q, j⟩))))) => .oCleanRet o q j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (((⟨⟩ | b | ⟨⟩ | ⟨⟩ | ⟨⟩ | b)) |
      (q | ⟨q, i, b⟩) |
      (⟨o, q, inp, out⟩ | ⟨o, q, inp, out⟩ | ⟨o, q, out⟩) |
      (⟨o, q, out, sq⟩ | ⟨o, q, out, sq, b⟩) |
      (⟨o, q, j⟩ | ⟨o, q, j⟩ | ⟨o, q, j⟩)) <;> rfl

noncomputable instance instFintypeSMTag : Fintype (SMTag Q K oracles) :=
  Fintype.ofEquiv _ (smTagEquiv Q K oracles).symm

-- Helper to construct write/dir arrays updating one or two positions
def stayDir {n : Nat} : Fin n → Fin 3 := fun _ => 1

lemma int_add_fin3_zero (a : Int) : a + ((0 : Fin 3).val : Int) - 1 = a - 1 := by
  change a + 0 - 1 = a - 1; omega

lemma int_add_fin3_one (a : Int) : a + ((1 : Fin 3).val : Int) - 1 = a := by
  change a + 1 - 1 = a; omega

lemma int_add_fin3_two (a : Int) : a + ((2 : Fin 3).val : Int) - 1 = a + 1 := by
  change a + 2 - 1 = a + 1; omega

lemma ite_self_tape {α β : Type} [DecidableEq α] (f : α → β) (p x : α) :
    (if p = x then f p else f x) = f x := by
  by_cases h : p = x
  · subst h; simp
  · simp [h]

def symToBit {B : Nat} (v : Fin (B + 3)) : Option Bool :=
  if v.val = 1 then some false
  else if v.val = 2 then some true
  else none

def compileSMStep (sm : StackMachine Q K) :
    SMTag Q K oracles →
    (Fin (totalT K oracles + 1) → Fin (totalB oracles + 3)) →
    Option (SMTag Q K oracles ×
            (Fin (totalT K oracles + 1) → Fin (totalB oracles + 3)) ×
            (Fin (totalT K oracles + 1) → Fin 3) ×
            Option Bool)
  | .initStart, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t0) with
      | none => some (.sm sm.init, syms, stayDir, none)
      | some b =>
          some (.initWrite b,
            Function.update syms t0 (markSym oracles),
            Function.update (Function.update stayDir t0 2) t1 2,
            none)
  | .initWrite b, syms =>
      let t1 := stackTape oracles ⟨1, by omega⟩
      some (.initRead, Function.update syms t1 (bitSym oracles b), stayDir, none)
  | .initRead, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t0) with
      | some b =>
          some (.initWrite b,
            Function.update syms t0 0,
            Function.update (Function.update stayDir t0 2) t1 2,
            none)
      | none =>
          some (.initRet, syms, Function.update stayDir t0 0, none)
  | .initRet, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      if syms t0 = markSym oracles then
        some (.initRev, Function.update syms t0 0, stayDir, none)
      else
        some (.initRet, syms, Function.update stayDir t0 0, none)
  | .initRev, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      let t1 := stackTape oracles ⟨1, by omega⟩
      match symToBit (syms t1) with
      | some b =>
          some (.initRevW b,
            Function.update syms t1 0,
            Function.update (Function.update stayDir t1 0) t0 2,
            none)
      | none =>
          some (.sm sm.init, syms, stayDir, none)
  | .initRevW b, syms =>
      let t0 := stackTape oracles ⟨0, by omega⟩
      some (.initRev, Function.update syms t0 (bitSym oracles b), stayDir, none)
  | .sm q, syms =>
      let tps : Fin K → Option Bool := fun i => symToBit (syms (stackTape oracles i))
      match sm.step q tps with
      | none => none
      | some (q', .nop) => some (.sm q', syms, stayDir, none)
      | some (q', .emit b) => some (.sm q', syms, stayDir, some b)
      | some (q', .pop i) =>
          let ti := stackTape oracles i
          if (syms ti).val = 0 then
            some (.sm q', syms, stayDir, none)
          else
            some (.sm q', Function.update syms ti 0, Function.update stayDir ti 0, none)
      | some (q', .push i b) =>
          let ti := stackTape oracles i
          some (.pushW q' i b, syms, Function.update stayDir ti 2, none)
      | some (q', .call o inp out) =>
          some (.oLoad0 o q' inp out, syms, stayDir, none)
  | .pushW q' i b, syms =>
      let ti := stackTape oracles i
      some (.sm q', Function.update syms ti (bitSym oracles b), stayDir, none)
  | .oLoad0 o q' inp out, syms =>
      let ti := stackTape oracles inp
      let wBase : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          if idx.val = oracleOff K oracles o then
            match symToBit (syms ti) with
            | none => encO oracles o true 0
            | some b => encO oracles o true (if b then ⟨2, by omega⟩ else ⟨1, by omega⟩)
          else
            encO oracles o true 0
        else syms idx
      match symToBit (syms ti) with
      | none =>
          some (.oRun o q' out 0, wBase, stayDir, none)
      | some _ =>
          let t0o := oracleTape K oracles o 0
          some (.oLoadRest o q' inp out,
            Function.update wBase ti 0,
            Function.update (Function.update stayDir ti 0) t0o 2,
            none)
  | .oLoadRest o q' inp out, syms =>
      let ti := stackTape oracles inp
      let t0o := oracleTape K oracles o 0
      match symToBit (syms ti) with
      | none =>
          some (.oLoadRet o q' out, syms, Function.update stayDir t0o 0, none)
      | some b =>
          let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
          some (.oLoadRest o q' inp out,
            Function.update (Function.update syms ti 0) t0o (encO oracles o false sbit),
            Function.update (Function.update stayDir ti 0) t0o 2,
            none)
  | .oLoadRet o q' out, syms =>
      let t0o := oracleTape K oracles o 0
      match decO oracles o (syms t0o) with
      | some (true, _) => some (.oRun o q' out 0, syms, stayDir, none)
      | _ => some (.oLoadRet o q' out, syms, Function.update stayDir t0o 0, none)
  | .oRun o q' out sq, syms =>
      let subSyms : Fin ((oracles o).t + 1) → Fin ((oracles o).b + 3) := fun j =>
        match decO oracles o (syms (oracleTape K oracles o j)) with
        | some (_, sym) => sym
        | none => 0
      match (oracles o).step sq subSyms with
      | none =>
          let wMark : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              if (syms idx).val = 0 then encO oracles o false 0 else syms idx
            else syms idx
          some (.oCleanL o q' 0, wMark, stayDir, none)
      | some (sq', sw, sd, sbit) =>
          let wStep : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
              let isOrig := match decO oracles o (syms idx) with
                | some (orig, _) => orig
                | none => false
              encO oracles o isOrig (sw j)
            else syms idx
          let dStep : Fin (totalT K oracles + 1) → Fin 3 := fun idx =>
            if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
              sd j
            else 1
          match sbit with
          | none => some (.oRun o q' out sq', wStep, dStep, none)
          | some b =>
              let tout := stackTape oracles out
              some (.oEmitW o q' out sq' b, wStep, Function.update dStep tout 2, none)
  | .oEmitW o q' out sq' b, syms =>
      let tout := stackTape oracles out
      some (.oRun o q' out sq', Function.update syms tout (bitSym oracles b), stayDir, none)
  | .oCleanL o q' j, syms =>
      let tj := oracleTape K oracles o j
      if (syms tj).val ≠ 0 then
        some (.oCleanL o q' j, syms, Function.update stayDir tj 0, none)
      else
        some (.oCleanR o q' j, syms, Function.update stayDir tj 2, none)
  | .oCleanR o q' j, syms =>
      let tj := oracleTape K oracles o j
      match decO oracles o (syms tj) with
      | some (isOrig, _) =>
          let nv := if isOrig then encO oracles o true 0 else 0
          some (.oCleanR o q' j, Function.update syms tj nv, Function.update stayDir tj 2, none)
      | none =>
          some (.oCleanRet o q' j, syms, Function.update stayDir tj 0, none)
  | .oCleanRet o q' j, syms =>
      let tj := oracleTape K oracles o j
      match decO oracles o (syms tj) with
      | some (true, _) =>
          let nextTag :=
            if hj : j.val + 1 < (oracles o).t + 1 then
              SMTag.oCleanL o q' ⟨j.val + 1, hj⟩
            else
              SMTag.sm q'
          some (nextTag, Function.update syms tj 0, stayDir, none)
      | _ =>
          some (.oCleanRet o q' j, syms, Function.update stayDir tj 0, none)

def compileSM (sm : StackMachine Q K) :
    TypedMachine (SMTag Q K oracles) (totalT K oracles) (totalB oracles) where
  init := .initStart
  step := compileSMStep hK oracles sm

end CompileSM

-- ============================================================
-- Simulation invariants (outside section CompileSM to avoid capturing K/hK)
-- ============================================================

def StackTapeInv (oracles : Fin 2 → Machine) (w : Bits) (p : Int)
    (tp : Int → Fin (totalB oracles + 3)) : Prop :=
  p = (w.length : Int) ∧
  ∀ j : Int, tp j =
    if h : 1 ≤ j ∧ j ≤ (w.length : Int) then
      bitSym oracles (w.get ⟨w.length - j.toNat, by omega⟩)
    else 0

lemma symToBit_zero (B : Nat) : symToBit (0 : Fin (B + 3)) = none := by
  simp [symToBit]

lemma symToBit_bitSym (oracles : Fin 2 → Machine) (b : Bool) :
    symToBit (bitSym oracles b) = some b := by
  cases b <;> simp [symToBit, bitSym]

lemma bitSym_val_ne_zero (oracles : Fin 2 → Machine) (b : Bool) :
    (bitSym oracles b).val ≠ 0 := by
  cases b <;> simp [bitSym]

lemma StackTapeInv.empty (oracles : Fin 2 → Machine) :
    StackTapeInv oracles [] 0 (fun _ => 0) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [List.length_nil, Nat.cast_zero]
  split_ifs with h
  · omega
  · rfl

lemma StackTapeInv.head_sym {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) :
    symToBit (tp p) = w.head? := by
  rcases h with ⟨rfl, htp⟩
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, List.head?_nil]
    rw [htp 0]
    simp [symToBit]
  | cons b rest =>
    rw [htp]
    have h1 : 1 ≤ ((b :: rest).length : Int) ∧ ((b :: rest).length : Int) ≤ ((b :: rest).length : Int) := by
      simp
    simp only [h1, and_self, ↓reduceDIte, List.head?_cons]
    have hget : (b :: rest).get ⟨(b :: rest).length - ((b :: rest).length : Int).toNat, by omega⟩ = b := by
      simp
    rw [hget, symToBit_bitSym]

lemma StackTapeInv.val_zero_iff {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) :
    (tp p).val = 0 ↔ w = [] := by
  rcases h with ⟨rfl, htp⟩
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, iff_true]
    rw [htp 0]; simp
  | cons b rest =>
    rw [htp]
    have h1 : 1 ≤ ((b :: rest).length : Int) ∧ ((b :: rest).length : Int) ≤ ((b :: rest).length : Int) := by
      simp
    simp only [h1, and_self, ↓reduceDIte, List.cons_ne_nil, iff_false]
    exact bitSym_val_ne_zero oracles _

lemma StackTapeInv.push {oracles : Fin 2 → Machine} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles w p tp) (b : Bool) :
    StackTapeInv oracles (b :: w) (p + 1)
      (fun j => if p + 1 = j then bitSym oracles b else tp j) := by
  rcases h with ⟨rfl, htp⟩
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : (w.length : Int) + 1 = j
  · subst hj
    simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : 1 ≤ (w.length : Int) + 1 ∧ (w.length : Int) + 1 ≤ (w.length : Int) + 1 := by omega
    rw [dif_pos h1]
    have hget : (b :: w).get ⟨w.length + 1 - ((w.length : Int) + 1).toNat, by simp⟩ = b := by
      have : w.length + 1 - ((w.length : Int) + 1).toNat = 0 := by omega
      simp [this]
    rw [hget]
  · simp only [hj, ↓reduceIte, htp j, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h1 : 1 ≤ j ∧ j ≤ (w.length : Int)
    · have h2 : 1 ≤ j ∧ j ≤ (w.length : Int) + 1 := by omega
      rw [dif_pos h1, dif_pos h2]
      have hidx : w.length + 1 - j.toNat = (w.length - j.toNat) + 1 := by omega
      congr 1
      have : (b :: w).get ⟨w.length + 1 - j.toNat, by simp; omega⟩ = w.get ⟨w.length - j.toNat, by omega⟩ := by
        simp [hidx]
      exact this.symm
    · have h2 : ¬(1 ≤ j ∧ j ≤ (w.length : Int) + 1) := by omega
      rw [dif_neg h1, dif_neg h2]

lemma StackTapeInv.pop {oracles : Fin 2 → Machine} {b : Bool} {w : Bits} {p : Int}
    {tp : Int → Fin (totalB oracles + 3)} (h : StackTapeInv oracles (b :: w) p tp) :
    StackTapeInv oracles w (p - 1) (fun j => if p = j then 0 else tp j) := by
  rcases h with ⟨rfl, htp⟩
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : ((b :: w).length : Int) = j
  · subst hj
    simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
    split_ifs with h1
    · omega
    · rfl
  · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, hj, ↓reduceIte, htp j]
    by_cases h1 : 1 ≤ j ∧ j ≤ (w.length : Int)
    · have h2 : 1 ≤ j ∧ j ≤ (w.length : Int) + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : w.length + 1 - j.toNat = (w.length - j.toNat) + 1 := by omega
      congr 1
      simp [hidx]
    · have h2 : ¬(1 ≤ j ∧ j ≤ (w.length : Int) + 1) := by omega
      simp only [h1, h2, ↓reduceDIte]

def OracleTapeInv (oracles : Fin 2 → Machine) (o : Fin 2)
    (L R : Int) (tp : Int → Fin (totalB oracles + 3))
    (orig : Int → Fin ((oracles o).b + 3)) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧
  (∀ x : Int, ¬(L ≤ x ∧ x ≤ R) → orig x = 0) ∧
  (∀ x : Int, tp x =
    if L ≤ x ∧ x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0)

lemma OracleTapeInv.decO_eq {oracles : Fin 2 → Machine} {o : Fin 2} {L R : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig) (x : Int) :
    decO oracles o (tp x) =
      if L ≤ x ∧ x ≤ R then some (decide (x = 0), orig x) else none := by
  rw [h.2.2.2 x]
  split_ifs
  · exact decO_encO oracles o _ _
  · exact decO_zero oracles o

lemma OracleTapeInv.read_sym {oracles : Fin 2 → Machine} {o : Fin 2} {L R : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig) (x : Int) :
    (match decO oracles o (tp x) with | some (_, sym) => sym | none => 0) = orig x := by
  rw [h.decO_eq x]
  split_ifs with hx
  · rfl
  · exact (h.2.2.1 x hx).symm

lemma OracleTapeInv.write {oracles : Fin 2 → Machine} {o : Fin 2} {L R p : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig)
    (hp : L - 1 ≤ p ∧ p ≤ R + 1) (sym : Fin ((oracles o).b + 3)) :
    let isOrig := match decO oracles o (tp p) with | some (origB, _) => origB | none => false
    OracleTapeInv oracles o (min L p) (max R p)
      (fun x => if p = x then encO oracles o isOrig sym else tp x)
      (fun x => if p = x then sym else orig x) := by
  rcases h with ⟨hL, hR, hzero, htp⟩
  have hdec := OracleTapeInv.decO_eq ⟨hL, hR, hzero, htp⟩ p
  have hisOrig : (match decO oracles o (tp p) with | some (origB, _) => origB | none => false) =
      decide (p = 0) := by
    rw [hdec]
    split_ifs with h1
    · rfl
    · have : p ≠ 0 := by intro hp0; subst hp0; exact h1 ⟨hL, hR⟩
      simp [this]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x hx
    have hpx : p ≠ x := by omega
    simp only [hpx, ↓reduceIte]
    exact hzero x (by omega)
  · intro x
    by_cases hpx : p = x
    · subst hpx
      simp only [↓reduceIte, hisOrig]
      have hmin : min L p ≤ p ∧ p ≤ max R p := ⟨min_le_right _ _, le_max_right _ _⟩
      simp [hmin]
    · simp only [hpx, ↓reduceIte, htp x]
      by_cases hx : L ≤ x ∧ x ≤ R
      · have hx' : min L p ≤ x ∧ x ≤ max R p := ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
        simp only [hx, hx', ↓reduceIte]
      · have hx' : ¬(min L p ≤ x ∧ x ≤ max R p) := by omega
        simp only [hx, hx', ↓reduceIte]

lemma OracleTapeInv.mark {oracles : Fin 2 → Machine} {o : Fin 2} {L R p : Int}
    {tp : Int → Fin (totalB oracles + 3)} {orig : Int → Fin ((oracles o).b + 3)}
    (h : OracleTapeInv oracles o L R tp orig)
    (hp : L - 1 ≤ p ∧ p ≤ R + 1) :
    OracleTapeInv oracles o (min L p) (max R p)
      (fun x => if p = x then (if (tp p).val = 0 then encO oracles o false 0 else tp p) else tp x)
      orig := by
  rcases h with ⟨hL, hR, hzero, htp⟩
  refine ⟨by omega, by omega, fun x hx => hzero x (by omega), fun x => ?_⟩
  by_cases hpx : p = x
  · subst hpx
    simp only [↓reduceIte]
    have hmin : min L p ≤ p ∧ p ≤ max R p := ⟨min_le_right _ _, le_max_right _ _⟩
    simp only [hmin, and_self, ↓reduceIte]
    rw [htp p]
    by_cases hpLR : L ≤ p ∧ p ≤ R
    · simp only [hpLR, and_self, ↓reduceIte]
      have hne : (encO oracles o (decide (p = 0)) (orig p)).val ≠ 0 := by
        intro hz
        exact encO_ne_zero oracles o _ _ (Fin.ext hz)
      simp [hne]
    · simp only [hpLR, ↓reduceIte, Fin.val_zero]
      have hp0 : p ≠ 0 := by intro e; subst e; exact hpLR ⟨hL, hR⟩
      have h0 : orig p = 0 := hzero p hpLR
      simp [hp0, h0]
  · simp only [hpx, ↓reduceIte, htp x]
    by_cases hx : L ≤ x ∧ x ≤ R
    · have hx' : min L p ≤ x ∧ x ≤ max R p := ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
      simp only [hx, hx', ↓reduceIte]
    · have hx' : ¬(min L p ≤ x ∧ x ≤ max R p) := by omega
      simp only [hx, hx', ↓reduceIte]

section CompileSMProof

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {K : Nat} (hK : 2 ≤ K) (oracles : Fin 2 → Machine)

def CleanOracle (o : Fin 2)
    (pos : Fin (totalT K oracles + 1) → Int)
    (tape : Fin (totalT K oracles + 1) → Int → Fin (totalB oracles + 3)) : Prop :=
  ∀ j : Fin ((oracles o).t + 1),
    pos (oracleTape K oracles o j) = 0 ∧ ∀ x, tape (oracleTape K oracles o j) x = 0

def SMInv (q : Q) (st : StackState K)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles)) : Prop :=
  s.control = .sm q ∧
  s.emitted = st.emitted ∧
  (∀ i : Fin K, StackTapeInv oracles (st.stk i) (s.position (stackTape oracles i))
    (s.tape (stackTape oracles i))) ∧
  (∀ o : Fin 2, CleanOracle oracles o s.position s.tape)

-- Clean one oracle tape j from state oCleanL o q' j
lemma oCleanL_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' j)
    (hinv : OracleTapeInv oracles o L R (s.tape (oracleTape K oracles o j)) orig)
    (hpos : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R) :
    ∃ k ≤ (s.position (oracleTape K oracles o j) - L).toNat + 2,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oCleanR o q' j
        position := Function.update s.position (oracleTape K oracles o j) L } := by
  set n := (s.position (oracleTape K oracles o j) - L).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = L + n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpL : s.position (oracleTape K oracles o j) = L := by omega
    have hne1 : (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))).val ≠ 0 := by
      rw [hinv.2.2.2, hpL]
      have : L ≤ L ∧ L ≤ R := ⟨le_rfl, by omega⟩
      simp only [this, and_self, ↓reduceIte]
      intro hz; exact encO_ne_zero oracles o _ _ (Fin.ext hz)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanL o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hne1]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanL o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (L - 1) := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hpL]
      · simp [hi, stayDir]
    have hzero2 : (s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))).val = 0 := by
      rw [hs1_tape, hs1_pos, Function.update_self, hinv.2.2.2]
      have : ¬(L ≤ L - 1 ∧ L - 1 ≤ R) := by omega
      simp [this]
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.oCleanR o q' j, fun i => s1.tape i (s1.position i),
          Function.update stayDir (oracleTape K oracles o j) 2, none) := by
      have hs1c : s1.control = .oCleanL o q' j := rfl
      simp [compileSM, compileSMStep, hs1c, hzero2]
    have hr2 := TReaches.single hs2
    refine ⟨2, by omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; dsimp only [stayDir]; simp only [hs1_pos, Function.update_self, int_add_fin3_two]; omega
      · dsimp only [stayDir]; rw [hs1_pos, Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    · funext i x; dsimp only; rw [ite_self_tape, hs1_tape]
  | succ m ih =>
    have hne1 : (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))).val ≠ 0 := by
      rw [hinv.2.2.2]
      simp only [hpos, and_self, ↓reduceIte]
      intro hz; exact encO_ne_zero oracles o _ _ (Fin.ext hz)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanL o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hne1]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanL o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (L + m) := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp; omega
      · simp [hi, stayDir]
    have hs1_pos_at : s1.position (oracleTape K oracles o j) = L + m := by
      rw [hs1_pos, Function.update_self]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_tape]; exact hinv)
      (by rw [hs1_pos_at]; omega) hs1_pos_at
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ hs1_tape (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o j
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oCleanR_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanR o q' j)
    (hL : L ≤ 0) (hR : 0 ≤ R)
    (hp : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R + 1)
    (htp : ∀ x : Int, s.tape (oracleTape K oracles o j) x =
      if x < s.position (oracleTape K oracles o j) then
        (if x = 0 then encO oracles o true 0 else 0)
      else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0) :
    ∃ k ≤ (R + 1 - s.position (oracleTape K oracles o j)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oCleanRet o q' j
        position := Function.update s.position (oracleTape K oracles o j) R
        tape := Function.update s.tape (oracleTape K oracles o j)
          (fun x => if x = 0 then encO oracles o true 0 else 0) } := by
  set n := (R + 1 - s.position (oracleTape K oracles o j)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = R + 1 - n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpR : s.position (oracleTape K oracles o j) = R + 1 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) = none := by
      rw [htp, hpR]
      have h1 : ¬(R + 1 < R + 1) := by omega
      have h2 : ¬(R + 1 ≤ R) := by omega
      simp [h1, h2, decO_zero]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanRet o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; dsimp only; rw [Function.update_self, Function.update_self, hpR, int_add_fin3_zero]; omega
      · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    · funext i x
      dsimp only
      rw [ite_self_tape]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi
        rw [Function.update_self, htp x, hpR]
        by_cases hlt : x < R + 1
        · simp [hlt]
        · have hnotR : ¬(x ≤ R) := by omega
          have hx0 : x ≠ 0 := by omega
          simp [hlt, hnotR, hx0]
      · rw [Function.update_of_ne hi]
  | succ m ih =>
    set p := s.position (oracleTape K oracles o j)
    have hpR : p ≤ R := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) p) =
        some (decide (p = 0), orig p) := by
      rw [htp p]
      have h1 : ¬(p < p) := lt_irrefl p
      simp [h1, hpR, decO_encO]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanR o q' j,
          Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j)
            (if decide (p = 0) then encO oracles o true 0 else 0),
          Function.update stayDir (oracleTape K oracles o j) 2, none) := by
      have hdec' : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) =
          some (decide (p = 0), orig p) := hdec
      dsimp only [compileSM, compileSMStep]; rw [hctrl]; dsimp only; rw [hdec']
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanR o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j)
              (if decide (p = 0) then encO oracles o true 0 else 0) i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) (p + 1) := by
      funext i; dsimp only [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; rw [Function.update_self, Function.update_self]; exact int_add_fin3_two _
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact int_add_fin3_one _
    have hs1_tape_ne : ∀ i ≠ oracleTape K oracles o j, s1.tape i = s.tape i := by
      intro i hi; funext x; dsimp only [s1]
      rw [Function.update_of_ne hi, ite_self_tape]
    have hs1_tape_eq : ∀ x : Int, s1.tape (oracleTape K oracles o j) x =
        if x < p + 1 then (if x = 0 then encO oracles o true 0 else 0)
        else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0 := by
      intro x; dsimp only [s1]
      rw [Function.update_self]
      change (if p = x then (if decide (p = 0) then encO oracles o true 0 else 0)
        else s.tape (oracleTape K oracles o j) x) = _
      by_cases hpx : p = x
      · subst hpx
        simp only [↓reduceIte, lt_add_iff_pos_right, zero_lt_one, decide_eq_true_eq]
      · simp only [hpx, ↓reduceIte, htp x]
        change (if x < p then (if x = 0 then encO oracles o true 0 else 0)
          else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0) = _
        by_cases hlt : x < p
        · have hlt1 : x < p + 1 := by omega
          simp only [hlt, hlt1, ↓reduceIte]
        · have hlt1 : ¬(x < p + 1) := by omega
          simp only [hlt, hlt1, ↓reduceIte]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_pos, Function.update_self]; exact hs1_tape_eq)
      (by rw [hs1_pos, Function.update_self]; omega)
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hs1_pos]
      · simp [hi, hs1_pos]
    · funext i x
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp
      · simp only [Function.update_of_ne hi]
        exact congrFun (hs1_tape_ne i hi) x

lemma oCleanRet_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanRet o q' j)
    (hp0 : 0 ≤ s.position (oracleTape K oracles o j))
    (htp : s.tape (oracleTape K oracles o j) = fun x => if x = 0 then encO oracles o true 0 else 0) :
    ∃ k ≤ (s.position (oracleTape K oracles o j)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) } := by
  set n := (s.position (oracleTape K oracles o j)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o j) = n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (oracleTape K oracles o j) = 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) =
        some (true, 0) := by
      rw [htp, hpz]; simp [decO_encO]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q',
          Function.update (fun i => s.tape i (s.position i)) (oracleTape K oracles o j) 0,
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x
      by_cases hi : i = oracleTape K oracles o j
      · subst hi
        simp only [Function.update_self, hpz]
        split_ifs with hx
        · rfl
        · rw [htp]; simp [Ne.symm hx]
      · simp only [Function.update_of_ne hi]
        split_ifs with hx <;> [subst hx; rfl]; rfl
  | succ m ih =>
    have hpne : s.position (oracleTape K oracles o j) ≠ 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) = none := by
      rw [htp]; simp [hpne, decO_zero]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oCleanRet o q' j, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o j) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oCleanRet o q' j
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o j) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o j) m := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o j
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact htp) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ (by rw [hs1_tape]) (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o j
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oCleanOne_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (j : Fin ((oracles o).t + 1))
    (L R : Int) (orig : Int → Fin ((oracles o).b + 3)) (B : Nat)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' j)
    (hinv : OracleTapeInv oracles o L R (s.tape (oracleTape K oracles o j)) orig)
    (hpos : L ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R)
    (hB : (R - L).toNat ≤ B) :
    ∃ k ≤ 3 * B + 5,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := if hj : j.val + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨j.val + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) } := by
  obtain ⟨k1, hk1, hr1⟩ := oCleanL_reaches hK oracles sm o q' j L R orig s hctrl hinv hpos
  set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
    { s with control := .oCleanR o q' j, position := Function.update s.position (oracleTape K oracles o j) L }
  have hs1_tp : ∀ x : Int, s1.tape (oracleTape K oracles o j) x =
      if x < s1.position (oracleTape K oracles o j) then
        (if x = 0 then encO oracles o true 0 else 0)
      else if x ≤ R then encO oracles o (decide (x = 0)) (orig x) else 0 := by
    intro x
    simp only [s1, Function.update_self, hinv.2.2.2 x]
    by_cases hlt : x < L
    · have h0 : x ≠ 0 := by have := hinv.1; omega
      have hnot : ¬(L ≤ x ∧ x ≤ R) := by omega
      simp [hlt, h0, hnot]
    · have hge : L ≤ x := by omega
      simp [hlt, hge]
  obtain ⟨k2, hk2, hr2⟩ := oCleanR_reaches hK oracles sm o q' j L R orig s1 rfl hinv.1 hinv.2.1
    (by simp [s1]; have := hinv.1; have := hinv.2.1; omega) hs1_tp
  set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
    { s1 with
      control := .oCleanRet o q' j
      position := Function.update s1.position (oracleTape K oracles o j) R
      tape := Function.update s1.tape (oracleTape K oracles o j)
        (fun x => if x = 0 then encO oracles o true 0 else 0) }
  obtain ⟨k3, hk3, hr3⟩ := oCleanRet_reaches hK oracles sm o q' j s2 rfl
    (by simp [s2, hinv.2.1]) (by simp [s2])
  have hL := hinv.1
  have hR := hinv.2.1
  have hk1' : k1 ≤ B + 2 := by omega
  have hk2' : k2 ≤ B + 2 := by simp [s1] at hk2; omega
  have hk3' : k3 ≤ B + 1 := by simp [s2] at hk3; omega
  refine ⟨k1 + k2 + k3, by omega, ?_⟩
  have hr := (hr1.trans hr2).trans hr3
  convert hr using 1
  cases s
  simp only [TSnap.mk.injEq, s1, s2, true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = oracleTape K oracles o j <;> simp [hi]
  · funext i x
    by_cases hi : i = oracleTape K oracles o j <;> simp [hi]

lemma oCleanAll_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (B : Nat)
    (L R : Fin ((oracles o).t + 1) → Int)
    (orig : Fin ((oracles o).t + 1) → Int → Fin ((oracles o).b + 3))
    (idx : Nat) (hidx : idx < (oracles o).t + 1)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oCleanL o q' ⟨idx, hidx⟩)
    (hclean : ∀ j : Fin ((oracles o).t + 1), j.val < idx →
      s.position (oracleTape K oracles o j) = 0 ∧ ∀ x, s.tape (oracleTape K oracles o j) x = 0)
    (hinv : ∀ j : Fin ((oracles o).t + 1), idx ≤ j.val →
      OracleTapeInv oracles o (L j) (R j) (s.tape (oracleTape K oracles o j)) (orig j) ∧
      L j ≤ s.position (oracleTape K oracles o j) ∧ s.position (oracleTape K oracles o j) ≤ R j ∧
      (R j - L j).toNat ≤ B) :
    ∃ k ≤ ((oracles o).t + 1 - idx) * (3 * B + 5),
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .sm q' ∧
      s'.emitted = s.emitted ∧
      CleanOracle oracles o s'.position s'.tape ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  set rem := (oracles o).t + 1 - idx with hrem
  have hrem_eq : (oracles o).t + 1 - idx = rem := hrem.symm
  have hrem_pos : 1 ≤ rem := by omega
  clear_value rem
  clear hrem
  induction rem generalizing idx s with
  | zero => omega
  | succ m ih =>
    set j : Fin ((oracles o).t + 1) := ⟨idx, hidx⟩
    obtain ⟨hj_inv, hj_pL, hj_pR, hj_B⟩ := hinv j le_rfl
    obtain ⟨k1, hk1, hr1⟩ := oCleanOne_reaches hK oracles sm o q' j (L j) (R j) (orig j) B s
      hctrl hj_inv ⟨hj_pL, hj_pR⟩ hj_B
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s with
        control := if hj : idx + 1 < (oracles o).t + 1 then .oCleanL o q' ⟨idx + 1, hj⟩ else .sm q'
        position := Function.update s.position (oracleTape K oracles o j) 0
        tape := Function.update s.tape (oracleTape K oracles o j) (fun _ => 0) }
    by_cases hnext : idx + 1 < (oracles o).t + 1
    · have hm_pos : 1 ≤ m := by omega
      have hctrl1 : s1.control = .oCleanL o q' ⟨idx + 1, hnext⟩ := by simp [s1, hnext]
      have hclean1 : ∀ j' : Fin ((oracles o).t + 1), j'.val < idx + 1 →
          s1.position (oracleTape K oracles o j') = 0 ∧ ∀ x, s1.tape (oracleTape K oracles o j') x = 0 := by
        intro j' hj'
        by_cases heq : j' = j
        · subst heq; simp [s1]
        · have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
            intro e; exact heq (Fin.ext (oracleTape_inj (K := K) oracles e).2)
          simp only [s1, Function.update_of_ne hne]
          exact hclean j' (by have : j'.val ≠ idx := fun e => heq (Fin.ext e); omega)
      have hinv1 : ∀ j' : Fin ((oracles o).t + 1), idx + 1 ≤ j'.val →
          OracleTapeInv oracles o (L j') (R j') (s1.tape (oracleTape K oracles o j')) (orig j') ∧
          L j' ≤ s1.position (oracleTape K oracles o j') ∧ s1.position (oracleTape K oracles o j') ≤ R j' ∧
          (R j' - L j').toNat ≤ B := by
        intro j' hj'
        have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
          intro e; have := (oracleTape_inj (K := K) oracles e).2; dsimp [j] at this; omega
        simp only [s1, Function.update_of_ne hne]
        exact hinv j' (by omega)
      obtain ⟨k2, hk2, s', hr2, hsc, hse, hsclean, hsother⟩ :=
        ih (idx + 1) hnext s1 hctrl1 hclean1 hinv1 (by omega) hm_pos
      refine ⟨k1 + k2, ?_, s', hr1.trans hr2, hsc, hse, hsclean, ?_⟩
      · calc k1 + k2 ≤ (3 * B + 5) + m * (3 * B + 5) := Nat.add_le_add hk1 hk2
          _ = (m + 1) * (3 * B + 5) := by ring
      · intro tIdx ht
        have h1 := hsother tIdx ht
        have hne : tIdx ≠ oracleTape K oracles o j := ht j
        simp only [s1, Function.update_of_ne hne] at h1
        exact h1
    · have hm0 : m = 0 := by omega
      refine ⟨k1, by rw [hm0]; simp [hk1], s1, hr1, by simp [s1, hnext], rfl, ?_, ?_⟩
      · intro j'
        by_cases heq : j' = j
        · subst heq; simp [s1]
        · have hne : oracleTape K oracles o j' ≠ oracleTape K oracles o j := by
            intro e; exact heq (Fin.ext (oracleTape_inj (K := K) oracles e).2)
          simp only [s1, Function.update_of_ne hne]
          exact hclean j' (by have : j'.val ≠ idx := fun e => heq (Fin.ext e); omega)
      · intro tIdx ht
        have hne : tIdx ≠ oracleTape K oracles o j := ht j
        simp [s1, Function.update_of_ne hne]

-- Oracle load phase: loads stack `inp` onto oracle `o` tape 0
lemma oLoadRet_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (out : Fin K)
    (R : Int) (orig0 : Int → Fin ((oracles o).b + 3))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoadRet o q' out)
    (hR : 0 ≤ R)
    (hp : 0 ≤ s.position (oracleTape K oracles o 0) ∧ s.position (oracleTape K oracles o 0) ≤ R)
    (hinv : OracleTapeInv oracles o 0 R (s.tape (oracleTape K oracles o 0)) orig0) :
    ∃ k ≤ (s.position (oracleTape K oracles o 0)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oRun o q' out 0
        position := Function.update s.position (oracleTape K oracles o 0) 0 } := by
  set n := (s.position (oracleTape K oracles o 0)).toNat with hn
  have hpeq : s.position (oracleTape K oracles o 0) = n := by omega
  clear_value n
  clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (oracleTape K oracles o 0) = 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o 0) (s.position (oracleTape K oracles o 0))) =
        some (true, orig0 0) := by
      rw [hinv.decO_eq, hpz]; simp [hR]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oRun o q' out 0, fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = oracleTape K oracles o 0
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x; dsimp only; rw [ite_self_tape]
  | succ m ih =>
    have hpne : s.position (oracleTape K oracles o 0) ≠ 0 := by omega
    have hdec : decO oracles o (s.tape (oracleTape K oracles o 0) (s.position (oracleTape K oracles o 0))) =
        some (false, orig0 (s.position (oracleTape K oracles o 0))) := by
      rw [hinv.decO_eq]; simp [hp, hpne]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRet o q' out, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o 0) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hdec]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRet o q' out
        position := fun i => s.position i + ((Function.update stayDir (oracleTape K oracles o 0) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by
      funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (oracleTape K oracles o 0) m := by
      funext i; dsimp [s1]
      by_cases hi : i = oracleTape K oracles o 0
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact hinv) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ hs1_tape (by simp [s1])⟩
    funext i
    by_cases hi : i = oracleTape K oracles o 0
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma oLoadRest_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (inp out : Fin K)
    (pref rem : Bits) (hpref : 1 ≤ pref.length)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoadRest o q' inp out)
    (hinp : StackTapeInv oracles rem (s.position (stackTape oracles inp)) (s.tape (stackTape oracles inp)))
    (hp0 : s.position (oracleTape K oracles o 0) = (pref.length : Int))
    (htp0 : OracleTapeInv oracles o 0 ((pref.length : Int) - 1) (s.tape (oracleTape K oracles o 0))
      ((startState (oracles o) pref).tape 0)) :
    ∃ k ≤ rem.length + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .oLoadRet o q' out
        position := Function.update (Function.update s.position (stackTape oracles inp) 0)
          (oracleTape K oracles o 0) ((pref.length + rem.length : Int) - 1)
        tape := Function.update (Function.update s.tape (stackTape oracles inp) (fun _ => 0))
          (oracleTape K oracles o 0)
          (fun x => if 0 ≤ x ∧ x ≤ (pref.length + rem.length : Int) - 1 then
            encO oracles o (decide (x = 0)) ((startState (oracles o) (pref ++ rem)).tape 0 x)
          else 0) } := by
  induction rem generalizing pref s with
  | nil =>
    have hhead : symToBit (s.tape (stackTape oracles inp) (s.position (stackTape oracles inp))) = none :=
      hinp.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRet o q' out, fun i => s.tape i (s.position i),
          Function.update stayDir (oracleTape K oracles o 0) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1; simp [hp0]
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; simp [h1, stayDir, hinp.1]
        · simp [h1, h2, stayDir]
    · funext i x
      dsimp only
      rw [ite_self_tape]
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1
        simp only [Function.update_self, List.length_nil, Nat.cast_zero, add_zero, List.append_nil]
        exact htp0.2.2.2 x
      · by_cases h2 : i = stackTape oracles inp
        · subst h2
          simp only [Function.update_of_ne h1, Function.update_self, hinp.2 x, List.length_nil, Nat.cast_zero]
          split_ifs with h
          · omega
          · rfl
        · simp [h1, h2]
  | cons b rest ih =>
    have hhead : symToBit (s.tape (stackTape oracles inp) (s.position (stackTape oracles inp))) = some b :=
      hinp.head_sym
    let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRest o q' inp out,
          Function.update (Function.update (fun i => s.tape i (s.position i)) (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) (encO oracles o false sbit),
          Function.update (Function.update stayDir (stackTape oracles inp) 0) (oracleTape K oracles o 0) 2,
          none) := by
      simp [compileSM, compileSMStep, hctrl, hhead, sbit]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRest o q' inp out
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (Function.update (fun i => s.tape i (s.position i))
              (stackTape oracles inp) 0) (oracleTape K oracles o 0) (encO oracles o false sbit) i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hne : stackTape oracles inp ≠ oracleTape K oracles o 0 := stackTape_ne_oracleTape (K := K) oracles inp o 0
    have hs1_inp : StackTapeInv oracles rest (s1.position (stackTape oracles inp))
        (s1.tape (stackTape oracles inp)) := by
      have hpos : s1.position (stackTape oracles inp) = s.position (stackTape oracles inp) - 1 := by
        simp [s1, hne]
      have htp : s1.tape (stackTape oracles inp) =
          fun x => if s.position (stackTape oracles inp) = x then 0 else s.tape (stackTape oracles inp) x := by
        funext x; simp [s1, hne]
      rw [hpos, htp]
      exact hinp.pop
    have hs1_p0 : s1.position (oracleTape K oracles o 0) = ((pref ++ [b]).length : Int) := by
      dsimp only [s1]; rw [Function.update_self, hp0, int_add_fin3_two]; simp
    have hs1_tp0 : OracleTapeInv oracles o 0 (((pref ++ [b]).length : Int) - 1)
        (s1.tape (oracleTape K oracles o 0)) ((startState (oracles o) (pref ++ [b])).tape 0) := by
      refine ⟨by omega, by simp, ?_, ?_⟩
      · intro x hx
        simp only [startState, Fin.val_zero, true_and]
        split_ifs with h0
        · have hge : (pref ++ [b]).length ≤ x.toNat := by simp at hx ⊢; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        simp only [s1, Function.update_self, hp0]
        by_cases hpx : (pref.length : Int) = x
        · subst hpx
          simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right]
          have hrange : 0 ≤ (pref.length : Int) ∧ (pref.length : Int) ≤ (pref.length : Int) := ⟨by omega, le_rfl⟩
          have hne0 : (pref.length : Int) ≠ 0 := by omega
          simp only [hrange, and_self, ↓reduceIte, hne0, decide_false]
          congr 1
          simp only [startState, Fin.val_zero, true_and, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
          have hget : (pref ++ [b])[pref.length]? = some b := by simp
          rw [hget]
          cases b <;> rfl
        · simp only [hpx, ↓reduceIte, htp0.2.2.2 x, List.length_append, List.length_singleton,
            Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          by_cases h1 : 0 ≤ x ∧ x ≤ (pref.length : Int) - 1
          · have h2 : 0 ≤ x ∧ x ≤ (pref.length : Int) := by omega
            simp only [h1, h2, ↓reduceIte]
            congr 1
            simp only [startState, Fin.val_zero, true_and, h1.1, ↓reduceIte]
            have hlt : x.toNat < pref.length := by omega
            rw [List.getElem?_append_left hlt]
          · have h2 : ¬(0 ≤ x ∧ x ≤ (pref.length : Int)) := by omega
            simp only [h1, h2, ↓reduceIte]
    obtain ⟨k2, hk2, hr2⟩ := ih (pref ++ [b]) (by simp) s1 rfl hs1_inp hs1_p0 hs1_tp0
    refine ⟨1 + k2, by simp at hk2 ⊢; omega, (hr1.trans hr2).congr_end rfl ?_ ?_ (by simp [s1])⟩
    · funext i
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1; dsimp only; simp [Function.update_self]; omega
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; dsimp only; simp [h1]
        · dsimp only; simp only [s1, Function.update_of_ne h1, Function.update_of_ne h2]; exact int_add_fin3_one _
    · funext i x
      by_cases h1 : i = oracleTape K oracles o 0
      · subst h1
        dsimp only; simp only [Function.update_self, List.length_append, List.length_singleton,
          List.length_cons, List.append_assoc, List.singleton_append]
        have hlen : ((pref.length : Int) + 1) + (rest.length : Int) - 1 =
            (pref.length : Int) + ((rest.length : Int) + 1) - 1 := by omega
        simp [hlen]
      · by_cases h2 : i = stackTape oracles inp
        · subst h2; dsimp only; simp [h1]
        · dsimp only; simp only [s1, Function.update_of_ne h1, Function.update_of_ne h2]; exact ite_self_tape _ _ _

lemma oLoad_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (inp out : Fin K)
    (w : Bits)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .oLoad0 o q' inp out)
    (hinp : StackTapeInv oracles w (s.position (stackTape oracles inp)) (s.tape (stackTape oracles inp)))
    (hclean : CleanOracle oracles o s.position s.tape) :
    ∃ k ≤ 2 * w.length + 3,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .oRun o q' out 0 ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles [] (s'.position (stackTape oracles inp)) (s'.tape (stackTape oracles inp)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles inp → (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) ∧
      (∀ j : Fin ((oracles o).t + 1),
        s'.position (oracleTape K oracles o j) = 0 ∧
        ∃ R : Int, 0 ≤ R ∧ R ≤ w.length ∧
          OracleTapeInv oracles o 0 R (s'.tape (oracleTape K oracles o j))
            ((startState (oracles o) w).tape j)) := by
  have hhead := hinp.head_sym
  cases w with
  | nil =>
    simp only [List.head?_nil] at hhead
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oRun o q' out 0,
          fun idx =>
            if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
              if idx.val = oracleOff K oracles o then encO oracles o true 0 else encO oracles o true 0
            else s.tape idx (s.position idx),
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    have hr1 := TReaches.single hs1
    refine ⟨1, by simp, _, hr1, rfl, by simp, ?_, ?_, ?_⟩
    · have hnot : ¬(oracleOff K oracles o ≤ (stackTape oracles inp).val ∧
          (stackTape oracles inp).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        simp only [stackTape, oracleOff]
        fin_cases o <;> simp <;> omega
      dsimp only
      have hpos : s.position (stackTape oracles inp) + ((stayDir (stackTape oracles inp)).val : Int) - 1 = 0 := by
        simp [stayDir, hinp.1]
      have htp : (fun x => if s.position (stackTape oracles inp) = x then
          (if oracleOff K oracles o ≤ (stackTape oracles inp).val ∧
            (stackTape oracles inp).val < oracleOff K oracles o + ((oracles o).t + 1) then
            if (stackTape oracles inp).val = oracleOff K oracles o then encO oracles o true 0 else encO oracles o true 0
          else s.tape (stackTape oracles inp) (s.position (stackTape oracles inp)))
          else s.tape (stackTape oracles inp) x) = fun _ => 0 := by
        funext x; simp only [hnot, ↓reduceIte]; rw [ite_self_tape, hinp.2 x]
        simp only [List.length_nil, Nat.cast_zero]
        split_ifs with h
        · omega
        · rfl
      rw [hpos, htp]; exact StackTapeInv.empty oracles
    · intro tIdx hti hto
      have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        intro ⟨h1, h2⟩
        exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
      refine ⟨by simp [stayDir], ?_⟩
      funext x; dsimp only; simp only [hnot, ↓reduceIte]; exact ite_self_tape _ _ _
    · intro j
      have hc := hclean j
      have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
          (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
        simp [oracleTape]; omega
      refine ⟨by simp [stayDir, hc.1], 0, le_rfl, by simp, ?_⟩
      refine ⟨le_rfl, le_rfl, fun x _ => ?_, fun x => ?_⟩
      · simp [startState]
      · simp only [hc.1, hin, and_self, ↓reduceIte, ite_self, hc.2]
        by_cases hx : x = 0
        · subst hx; simp [startState]
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp [Ne.symm hx, hnot]
  | cons b rest =>
    simp only [List.head?_cons] at hhead
    let sbit : Fin ((oracles o).b + 3) := if b then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let wBase : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
      if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
        if idx.val = oracleOff K oracles o then encO oracles o true sbit
        else encO oracles o true 0
      else s.tape idx (s.position idx)
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.oLoadRest o q' inp out,
          Function.update wBase (stackTape oracles inp) 0,
          Function.update (Function.update stayDir (stackTape oracles inp) 0) (oracleTape K oracles o 0) 2,
          none) := by
      simp [compileSM, compileSMStep, hctrl, hhead, wBase, sbit]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoadRest o q' inp out
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles inp) 0)
            (oracleTape K oracles o 0) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update wBase (stackTape oracles inp) 0 i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hne : stackTape oracles inp ≠ oracleTape K oracles o 0 := stackTape_ne_oracleTape (K := K) oracles inp o 0
    have hs1_inp : StackTapeInv oracles rest (s1.position (stackTape oracles inp))
        (s1.tape (stackTape oracles inp)) := by
      have hpos : s1.position (stackTape oracles inp) = s.position (stackTape oracles inp) - 1 := by
        simp [s1, hne]
      have htp : s1.tape (stackTape oracles inp) =
          fun x => if s.position (stackTape oracles inp) = x then 0 else s.tape (stackTape oracles inp) x := by
        funext x; simp [s1, hne]
      rw [hpos, htp]; exact hinp.pop
    have hs1_p0 : s1.position (oracleTape K oracles o 0) = (([b] : Bits).length : Int) := by
      simp [s1, (hclean 0).1]
    have hs1_tp0 : OracleTapeInv oracles o 0 ((([b] : Bits).length : Int) - 1)
        (s1.tape (oracleTape K oracles o 0)) ((startState (oracles o) [b]).tape 0) := by
      have hc0 := hclean 0
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.length_singleton, Nat.cast_one, sub_self] at hx
        simp only [startState, Fin.val_zero, true_and]
        split_ifs with h0
        · have hge : ([b] : Bits).length ≤ x.toNat := by simp; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        dsimp only [s1]
        rw [hc0.1, Function.update_of_ne hne.symm]
        simp only [wBase, oracleTape, Fin.val_zero, Nat.add_zero, le_refl, true_and,
          lt_add_iff_pos_right, Nat.succ_pos, ↓reduceIte, hc0.2, List.length_singleton,
          Nat.cast_one, sub_self]
        by_cases hx : x = 0
        · subst hx
          simp only [↓reduceIte, le_refl, and_self, decide_true]
          congr 1
          simp only [startState, Fin.val_zero, true_and, le_refl, ↓reduceIte, Int.toNat_zero,
            List.getElem?_cons_zero]
          cases b <;> rfl
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp only [Ne.symm hx, hnot, ↓reduceIte]
          exact hc0.2 x
    obtain ⟨k2, hk2, hr2⟩ := oLoadRest_reaches hK oracles sm o q' inp out [b] rest (by simp)
      s1 rfl hs1_inp hs1_p0 hs1_tp0
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s1 with
        control := .oLoadRet o q' out
        position := Function.update (Function.update s1.position (stackTape oracles inp) 0)
          (oracleTape K oracles o 0) ((([b] : Bits).length + rest.length : Int) - 1)
        tape := Function.update (Function.update s1.tape (stackTape oracles inp) (fun _ => 0))
          (oracleTape K oracles o 0)
          (fun x => if 0 ≤ x ∧ x ≤ (([b] : Bits).length + rest.length : Int) - 1 then
            encO oracles o (decide (x = 0)) ((startState (oracles o) ([b] ++ rest)).tape 0 x)
          else 0) }
    have hs2_inv0 : OracleTapeInv oracles o 0 ((rest.length : Int))
        (s2.tape (oracleTape K oracles o 0)) ((startState (oracles o) (b :: rest)).tape 0) := by
      refine ⟨le_rfl, by omega, ?_, ?_⟩
      · intro x hx
        simp only [startState, Fin.val_zero, true_and, and_true]
        split_ifs with h0
        · have hge : (b :: rest).length ≤ x.toNat := by simp; omega
          simp [List.getElem?_eq_none hge]
        · rfl
      · intro x
        simp only [s2, Function.update_self, List.length_singleton, Nat.cast_one, List.singleton_append]
        have hlen : (1 : Int) + (rest.length : Int) - 1 = (rest.length : Int) := by omega
        rw [hlen]
    obtain ⟨k3, hk3, hr3⟩ := oLoadRet_reaches hK oracles sm o q' out (rest.length : Int)
      ((startState (oracles o) (b :: rest)).tape 0) s2 rfl (by omega)
      (by simp [s2]) hs2_inv0
    set s3 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s2 with
        control := .oRun o q' out 0
        position := Function.update s2.position (oracleTape K oracles o 0) 0 }
    have hk3' : k3 ≤ rest.length + 1 := by simp [s2] at hk3; omega
    refine ⟨1 + k2 + k3, by simp; omega, s3, (hr1.trans hr2).trans hr3, rfl, by simp [s3, s2, s1], ?_, ?_, ?_⟩
    · simp only [s3, s2, Function.update_of_ne hne, Function.update_self]
      exact StackTapeInv.empty oracles
    · intro tIdx hti hto
      have hne0 : tIdx ≠ oracleTape K oracles o 0 := hto 0
      have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        intro ⟨h1, h2⟩
        exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
      refine ⟨by simp [s3, s2, s1, hti, hne0, stayDir], ?_⟩
      funext x
      simp only [s3, s2, s1, Function.update_of_ne hne0, Function.update_of_ne hti, wBase, hnot, ↓reduceIte]
      exact ite_self_tape _ _ _
    · intro j
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        refine ⟨by simp [s3], (rest.length : Int), by omega, by simp, ?_⟩
        simpa [s3] using hs2_inv0
      · have hne0 : oracleTape K oracles o j ≠ oracleTape K oracles o 0 := by
          intro e; exact hj0 (oracleTape_inj (K := K) oracles e).2
        have hnei : oracleTape K oracles o j ≠ stackTape oracles inp :=
          (stackTape_ne_oracleTape (K := K) oracles inp o j).symm
        have hcj := hclean j
        have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
            (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
          simp [oracleTape]; omega
        have hjne : j ≠ 0 := fun e => hj0 (by simp [e])
        have hneoff : (oracleTape K oracles o j).val ≠ oracleOff K oracles o := by
          simp [oracleTape]; exact hjne
        refine ⟨by simp [s3, s2, s1, hne0, hnei, stayDir, hcj.1], 0, le_rfl, by omega, ?_⟩
        refine ⟨le_rfl, le_rfl, fun x _ => by simp [startState, hjne], fun x => ?_⟩
        simp only [s3, s2, s1, Function.update_of_ne hne0, Function.update_of_ne hnei, wBase,
          hin, and_self, ↓reduceIte, hneoff, hcj.1, hcj.2]
        by_cases hx : x = 0
        · subst hx; simp [startState, hjne]
        · have hnot : ¬(0 ≤ x ∧ x ≤ 0) := by omega
          simp [Ne.symm hx, hnot]

-- Oracle execution phase: simulates `runFor (oracles o) fuel subSnap = some res`
lemma oRun_reaches (sm : StackMachine Q K) (o : Fin 2) (q' : Q) (out : Fin K)
    (fuel B : Nat) (origOut res : Bits)
    (subSnap : Snapshot (oracles o))
    (L R : Fin ((oracles o).t + 1) → Int)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hrun : runFor (oracles o) fuel subSnap = some res)
    (hctrl : s.control = .oRun o q' out subSnap.control)
    (hout : StackTapeInv oracles (subSnap.emitted.reverse ++ origOut)
      (s.position (stackTape oracles out)) (s.tape (stackTape oracles out)))
    (hinv : ∀ j : Fin ((oracles o).t + 1),
      s.position (oracleTape K oracles o j) = subSnap.position j ∧
      OracleTapeInv oracles o (L j) (R j) (s.tape (oracleTape K oracles o j)) (subSnap.tape j) ∧
      L j - 1 ≤ subSnap.position j ∧ subSnap.position j ≤ R j + 1 ∧
      (R j - L j).toNat ≤ B) :
    ∃ k ≤ 2 * fuel + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .oCleanL o q' 0 ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles (res.reverse ++ origOut)
        (s'.position (stackTape oracles out)) (s'.tape (stackTape oracles out)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles out → (∀ j, tIdx ≠ oracleTape K oracles o j) →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) ∧
      (∃ L' R' : Fin ((oracles o).t + 1) → Int,
        ∃ orig' : Fin ((oracles o).t + 1) → Int → Fin ((oracles o).b + 3),
        ∀ j : Fin ((oracles o).t + 1),
          OracleTapeInv oracles o (L' j) (R' j) (s'.tape (oracleTape K oracles o j)) (orig' j) ∧
          L' j ≤ s'.position (oracleTape K oracles o j) ∧
          s'.position (oracleTape K oracles o j) ≤ R' j ∧
          (R' j - L' j).toNat ≤ B + fuel) := by
  induction fuel generalizing B subSnap L R s with
  | zero => simp [runFor] at hrun
  | succ f ih =>
    simp only [runFor] at hrun
    have hread : (fun j : Fin ((oracles o).t + 1) =>
        match decO oracles o (s.tape (oracleTape K oracles o j) (s.position (oracleTape K oracles o j))) with
        | some (_, sym) => sym
        | none => 0) = fun j => subSnap.tape j (subSnap.position j) := by
      funext j
      obtain ⟨hp, hi, _⟩ := hinv j
      rw [hp]
      exact hi.read_sym (subSnap.position j)
    cases hstep : (oracles o).step subSnap.control (fun j => subSnap.tape j (subSnap.position j)) with
    | none =>
      rw [hstep] at hrun
      injection hrun with hres
      subst hres
      let wMark : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          if (s.tape idx (s.position idx)).val = 0 then encO oracles o false 0 else s.tape idx (s.position idx)
        else s.tape idx (s.position idx)
      have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
          some (.oCleanL o q' 0, wMark, stayDir, none) := by
        simp [compileSM, compileSMStep, hctrl, hread, hstep, wMark]
      have hr1 := TReaches.single hs1
      refine ⟨1, by omega, _, hr1, rfl, by simp, ?_, ?_, ?_⟩
      · have hnot : ¬(oracleOff K oracles o ≤ (stackTape oracles out).val ∧
            (stackTape oracles out).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
          simp only [stackTape, oracleOff]; fin_cases o <;> simp <;> omega
        dsimp only
        have hpos : s.position (stackTape oracles out) + ((stayDir (stackTape oracles out)).val : Int) - 1 =
            s.position (stackTape oracles out) := by simp [stayDir]
        have htp : (fun x => if s.position (stackTape oracles out) = x then wMark (stackTape oracles out)
            else s.tape (stackTape oracles out) x) = s.tape (stackTape oracles out) := by
          funext x; simp only [wMark, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
        rw [hpos, htp]; exact hout
      · intro tIdx _ hto
        have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
          intro ⟨h1, h2⟩
          exact hto ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
        refine ⟨by simp [stayDir], ?_⟩
        funext x; dsimp only; simp only [wMark, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
      · refine ⟨fun j => min (L j) (subSnap.position j), fun j => max (R j) (subSnap.position j),
          subSnap.tape, fun j => ?_⟩
        obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
        have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
            (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
          simp [oracleTape]; omega
        dsimp only
        have hpos : s.position (oracleTape K oracles o j) + ((stayDir (oracleTape K oracles o j)).val : Int) - 1 =
            subSnap.position j := by simp [stayDir, hp]
        rw [hpos]
        refine ⟨?_, min_le_right _ _, le_max_right _ _, by omega⟩
        simpa [wMark, hin, hp] using hi.mark ⟨hpL, hpR⟩
    | some val =>
      rw [hstep] at hrun
      rcases val with ⟨sq', sw, sd, sbit⟩
      let nextSub : Snapshot (oracles o) :=
        { control := sq'
          position := fun j => subSnap.position j + ((sd j).val : Int) - 1
          tape := fun j x => if subSnap.position j = x then sw j else subSnap.tape j x
          emitted := subSnap.emitted ++ sbit.toList }
      let wStep : Fin (totalT K oracles + 1) → Fin (totalB oracles + 3) := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
          let isOrig := match decO oracles o (s.tape idx (s.position idx)) with
            | some (orig, _) => orig
            | none => false
          encO oracles o isOrig (sw j)
        else s.tape idx (s.position idx)
      let dStep : Fin (totalT K oracles + 1) → Fin 3 := fun idx =>
        if h : oracleOff K oracles o ≤ idx.val ∧ idx.val < oracleOff K oracles o + ((oracles o).t + 1) then
          let j : Fin ((oracles o).t + 1) := ⟨idx.val - oracleOff K oracles o, by omega⟩
          sd j
        else 1
      have hnot_out : ¬(oracleOff K oracles o ≤ (stackTape oracles out).val ∧
          (stackTape oracles out).val < oracleOff K oracles o + ((oracles o).t + 1)) := by
        simp only [stackTape, oracleOff]; fin_cases o <;> simp <;> omega
      cases sbit with
      | none =>
        have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
            some (.oRun o q' out sq', wStep, dStep, none) := by
          simp [compileSM, compileSMStep, hctrl, hread, hstep, wStep, dStep]
        have hr1 := TReaches.single hs1
        set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oRun o q' out sq'
            position := fun i => s.position i + ((dStep i).val : Int) - 1
            tape := fun i x => if s.position i = x then wStep i else s.tape i x
            emitted := s.emitted ++ Option.toList none }
        have hs1_out : StackTapeInv oracles (nextSub.emitted.reverse ++ origOut)
            (s1.position (stackTape oracles out)) (s1.tape (stackTape oracles out)) := by
          have hpos : s1.position (stackTape oracles out) = s.position (stackTape oracles out) := by
            simp [s1, dStep, hnot_out]
          have htp : s1.tape (stackTape oracles out) = s.tape (stackTape oracles out) := by
            funext x; dsimp only [s1]; simp only [wStep, hnot_out, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hpos, htp]; simpa [nextSub] using hout
        have hs1_inv : ∀ j : Fin ((oracles o).t + 1),
            s1.position (oracleTape K oracles o j) = nextSub.position j ∧
            OracleTapeInv oracles o (min (L j) (subSnap.position j)) (max (R j) (subSnap.position j))
              (s1.tape (oracleTape K oracles o j)) (nextSub.tape j) ∧
            min (L j) (subSnap.position j) - 1 ≤ nextSub.position j ∧
            nextSub.position j ≤ max (R j) (subSnap.position j) + 1 ∧
            (max (R j) (subSnap.position j) - min (L j) (subSnap.position j)).toNat ≤ B + 1 := by
          intro j
          obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
          have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
              (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
            simp [oracleTape]; omega
          have hj_eq : (⟨(oracleTape K oracles o j).val - oracleOff K oracles o, by omega⟩ : Fin ((oracles o).t + 1)) = j := by
            ext; simp [oracleTape]
          have hsd : ((sd j).val : Int) ≤ 2 := by have := (sd j).isLt; omega
          have hsd0 : (0 : Int) ≤ ((sd j).val : Int) := by omega
          refine ⟨?_, ?_, ?_, ?_, by omega⟩
          · simp [s1, dStep, hin, hj_eq, hp, nextSub]
          · have htp : s1.tape (oracleTape K oracles o j) =
                fun x => if subSnap.position j = x then
                  encO oracles o (match decO oracles o (s.tape (oracleTape K oracles o j) (subSnap.position j)) with
                    | some (orig, _) => orig | none => false) (sw j)
                else s.tape (oracleTape K oracles o j) x := by
              funext x; simp [s1, wStep, hin, hj_eq, hp]
            rw [htp]
            exact hi.write ⟨hpL, hpR⟩ (sw j)
          · dsimp [nextSub]; omega
          · dsimp [nextSub]; omega
        obtain ⟨k2, hk2, s', hr2, hsc, hse, hsout, hsother, hL', hR', horig', hinv'⟩ :=
          ih (B + 1) nextSub (fun j => min (L j) (subSnap.position j))
            (fun j => max (R j) (subSnap.position j)) s1 hrun rfl hs1_out hs1_inv
        refine ⟨1 + k2, by omega, s', hr1.trans hr2, hsc, by simpa [s1] using hse, hsout, ?_,
          hL', hR', horig', fun j => ?_⟩
        · intro tIdx hto1 hto2
          have h1 := hsother tIdx hto1 hto2
          have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
            intro ⟨h1, h2⟩
            exact hto2 ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
          have hps : s1.position tIdx = s.position tIdx := by simp [s1, dStep, hnot]
          have hts : s1.tape tIdx = s.tape tIdx := by
            funext x; dsimp only [s1]; simp only [wStep, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hps, hts] at h1; exact h1
        · obtain ⟨a, b, c, d⟩ := hinv' j
          exact ⟨a, b, c, by omega⟩
      | some b =>
        have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
            some (.oEmitW o q' out sq' b, wStep, Function.update dStep (stackTape oracles out) 2, none) := by
          simp [compileSM, compileSMStep, hctrl, hread, hstep, wStep, dStep]
        have hr1 := TReaches.single hs1
        set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oEmitW o q' out sq' b
            position := fun i => s.position i + ((Function.update dStep (stackTape oracles out) 2 i).val : Int) - 1
            tape := fun i x => if s.position i = x then wStep i else s.tape i x
            emitted := s.emitted ++ Option.toList none }
        have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
            some (.oRun o q' out sq',
              Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles out) (bitSym oracles b),
              stayDir, none) := by
          simp [compileSM, compileSMStep, s1]
        have hr2 := TReaches.single hs2
        set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
          { control := .oRun o q' out sq'
            position := fun i => s1.position i + ((stayDir i).val : Int) - 1
            tape := fun i x => if s1.position i = x then
                Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles out) (bitSym oracles b) i
              else s1.tape i x
            emitted := s1.emitted ++ Option.toList none }
        have hs2_out : StackTapeInv oracles (nextSub.emitted.reverse ++ origOut)
            (s2.position (stackTape oracles out)) (s2.tape (stackTape oracles out)) := by
          have hpos : s2.position (stackTape oracles out) = s.position (stackTape oracles out) + 1 := by
            dsimp only [s2, s1]; rw [Function.update_self, int_add_fin3_two]; exact int_add_fin3_one _
          have htp1 : s1.tape (stackTape oracles out) = s.tape (stackTape oracles out) := by
            funext x; dsimp only [s1]; simp only [wStep, hnot_out, ↓reduceIte]; exact ite_self_tape _ _ _
          have htp : s2.tape (stackTape oracles out) =
              fun x => if s.position (stackTape oracles out) + 1 = x then bitSym oracles b
                else s.tape (stackTape oracles out) x := by
            funext x
            have hpos1 : s1.position (stackTape oracles out) = s.position (stackTape oracles out) + 1 := by
              dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
            simp [s2, hpos1, htp1]
          rw [hpos, htp]
          have hrev : nextSub.emitted.reverse ++ origOut = b :: (subSnap.emitted.reverse ++ origOut) := by
            simp [nextSub]
          rw [hrev]
          exact hout.push b
        have hs2_inv : ∀ j : Fin ((oracles o).t + 1),
            s2.position (oracleTape K oracles o j) = nextSub.position j ∧
            OracleTapeInv oracles o (min (L j) (subSnap.position j)) (max (R j) (subSnap.position j))
              (s2.tape (oracleTape K oracles o j)) (nextSub.tape j) ∧
            min (L j) (subSnap.position j) - 1 ≤ nextSub.position j ∧
            nextSub.position j ≤ max (R j) (subSnap.position j) + 1 ∧
            (max (R j) (subSnap.position j) - min (L j) (subSnap.position j)).toNat ≤ B + 1 := by
          intro j
          obtain ⟨hp, hi, hpL, hpR, hB⟩ := hinv j
          have hne : oracleTape K oracles o j ≠ stackTape oracles out :=
            (stackTape_ne_oracleTape (K := K) oracles out o j).symm
          have hin : oracleOff K oracles o ≤ (oracleTape K oracles o j).val ∧
              (oracleTape K oracles o j).val < oracleOff K oracles o + ((oracles o).t + 1) := by
            simp [oracleTape]; omega
          have hj_eq : (⟨(oracleTape K oracles o j).val - oracleOff K oracles o, by omega⟩ : Fin ((oracles o).t + 1)) = j := by
            ext; simp [oracleTape]
          have hsd : ((sd j).val : Int) ≤ 2 := by have := (sd j).isLt; omega
          have hsd0 : (0 : Int) ≤ ((sd j).val : Int) := by omega
          refine ⟨?_, ?_, ?_, ?_, by omega⟩
          · simp [s2, s1, stayDir, Function.update_of_ne hne, dStep, hin, hj_eq, hp, nextSub]
          · have htp : s2.tape (oracleTape K oracles o j) =
                fun x => if subSnap.position j = x then
                  encO oracles o (match decO oracles o (s.tape (oracleTape K oracles o j) (subSnap.position j)) with
                    | some (orig, _) => orig | none => false) (sw j)
                else s.tape (oracleTape K oracles o j) x := by
              funext x
              simp only [s2, Function.update_of_ne hne]
              have : (if s1.position (oracleTape K oracles o j) = x then
                  s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))
                else s1.tape (oracleTape K oracles o j) x) = s1.tape (oracleTape K oracles o j) x := by
                split_ifs with h <;> [subst h; rfl]; rfl
              rw [this]
              simp [s1, wStep, hin, hj_eq, hp]
            rw [htp]
            exact hi.write ⟨hpL, hpR⟩ (sw j)
          · dsimp [nextSub]; omega
          · dsimp [nextSub]; omega
        obtain ⟨k3, hk3, s', hr3, hsc, hse, hsout, hsother, hL', hR', horig', hinv'⟩ :=
          ih (B + 1) nextSub (fun j => min (L j) (subSnap.position j))
            (fun j => max (R j) (subSnap.position j)) s2 hrun rfl hs2_out hs2_inv
        refine ⟨2 + k3, by omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse, hsout, ?_,
          hL', hR', horig', fun j => ?_⟩
        · intro tIdx hto1 hto2
          have h1 := hsother tIdx hto1 hto2
          have hnot : ¬(oracleOff K oracles o ≤ tIdx.val ∧ tIdx.val < oracleOff K oracles o + ((oracles o).t + 1)) := by
            intro ⟨h1, h2⟩
            exact hto2 ⟨tIdx.val - oracleOff K oracles o, by omega⟩ (Fin.ext (by simp [oracleTape]; omega))
          have hps : s2.position tIdx = s.position tIdx := by
            simp [s2, s1, stayDir, Function.update_of_ne hto1, dStep, hnot]
          have hts : s2.tape tIdx = s.tape tIdx := by
            funext x
            simp only [s2, Function.update_of_ne hto1]
            rw [ite_self_tape]
            dsimp only [s1]; simp only [wStep, hnot, ↓reduceIte]; exact ite_self_tape _ _ _
          rw [hps, hts] at h1; exact h1
        · obtain ⟨a, b, c, d⟩ := hinv' j
          exact ⟨a, b, c, by omega⟩

-- Cost of one oracle call
def callCost (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat) (o : Fin 2) (len : Nat) : Nat :=
  1 + (2 * len + 3) + (2 * budget (co o) (do_ o) len + 1) +
    ((oracles o).t + 1) * (3 * (len + budget (co o) (do_ o) len) + 5)

-- Simulate one StackMachine step
lemma smStep_reaches (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (q q' : Q) (op : StackOp K) (st : StackState K)
    (hstep : sm.step q (tops st.stk) = some (q', op))
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hinv : SMInv oracles q st s) :
    ∃ k ≤ stackOpCost (callCost oracles co do_) op st,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      SMInv oracles q' (applyStackOp f op st) s' := by
  rcases hinv with ⟨hctrl, hemit, hstacks, hclean⟩
  have htops : (fun i : Fin K => symToBit (s.tape (stackTape oracles i) (s.position (stackTape oracles i)))) =
      tops st.stk := by
    funext i; exact (hstacks i).head_sym
  cases op with
  | nop =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm q', fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : s.position (stackTape oracles i) + ((stayDir (stackTape oracles i)).val : Int) - 1 =
          s.position (stackTape oracles i) := by simp [stayDir]
      have htp : (fun x => if s.position (stackTape oracles i) = x then
          s.tape (stackTape oracles i) (s.position (stackTape oracles i)) else s.tape (stackTape oracles i) x) =
          s.tape (stackTape oracles i) := by funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact hstacks i
    · intro o j
      refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
      dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
  | emit b =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm q', fun i => s.tape i (s.position i), stayDir, some b) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : s.position (stackTape oracles i) + ((stayDir (stackTape oracles i)).val : Int) - 1 =
          s.position (stackTape oracles i) := by simp [stayDir]
      have htp : (fun x => if s.position (stackTape oracles i) = x then
          s.tape (stackTape oracles i) (s.position (stackTape oracles i)) else s.tape (stackTape oracles i) x) =
          s.tape (stackTape oracles i) := by funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact hstacks i
    · intro o j
      refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
      dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
  | push i b =>
    have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
        some (.pushW q' i b, fun j => s.tape j (s.position j),
          Function.update stayDir (stackTape oracles i) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .pushW q' i b
        position := fun j => s.position j + ((Function.update stayDir (stackTape oracles i) 2 j).val : Int) - 1
        tape := fun j x => if s.position j = x then s.tape j (s.position j) else s.tape j x
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun j => s1.tape j (s1.position j)) =
        some (.sm q',
          Function.update (fun j => s1.tape j (s1.position j)) (stackTape oracles i) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    refine ⟨2, le_rfl, _, hr1.trans hr2, rfl, by simp [s1, hemit, applyStackOp], ?_, ?_⟩
    · intro i'
      by_cases hi : i' = i
      · subst hi
        have hpos : s1.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') + 1 := by
          dsimp only [s1]; rw [Function.update_self, int_add_fin3_two]; exact int_add_fin3_one _
        have htp1 : s1.tape (stackTape oracles i') = s.tape (stackTape oracles i') := by
          funext x; dsimp only [s1]; exact ite_self_tape _ _ _
        have htp : (fun x => if s1.position (stackTape oracles i') = x then bitSym oracles b
            else s1.tape (stackTape oracles i') x) =
            fun x => if s.position (stackTape oracles i') + 1 = x then bitSym oracles b
              else s.tape (stackTape oracles i') x := by
          funext x
          have hp1 : s1.position (stackTape oracles i') = s.position (stackTape oracles i') + 1 := by
            dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
          rw [hp1, htp1]
        dsimp only
        simp only [applyStackOp, Function.update_self, hpos, htp]
        exact (hstacks i').push b
      · have hne : stackTape oracles i' ≠ stackTape oracles i := fun e => hi (stackTape_inj oracles e)
        have hpos : s1.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') := by simp [s1, stayDir, hne]
        have htp : (fun x => if s1.position (stackTape oracles i') = x then
            Function.update (fun j => s1.tape j (s1.position j)) (stackTape oracles i) (bitSym oracles b)
              (stackTape oracles i')
            else s1.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
          funext x; simp only [Function.update_of_ne hne]
          have : (if s1.position (stackTape oracles i') = x then
              s1.tape (stackTape oracles i') (s1.position (stackTape oracles i'))
            else s1.tape (stackTape oracles i') x) = s1.tape (stackTape oracles i') x := by
            split_ifs with h <;> [subst h; rfl]; rfl
          rw [this]; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
        simp only [applyStackOp, Function.update_of_ne hi, hpos, htp]
        exact hstacks i'
    · intro o j
      have hne : oracleTape K oracles o j ≠ stackTape oracles i :=
        (stackTape_ne_oracleTape (K := K) oracles i o j).symm
      refine ⟨by simp [s1, stayDir, hne, (hclean o j).1], fun x => ?_⟩
      simp only [Function.update_of_ne hne]
      have : (if s1.position (oracleTape K oracles o j) = x then
          s1.tape (oracleTape K oracles o j) (s1.position (oracleTape K oracles o j))
        else s1.tape (oracleTape K oracles o j) x) = s1.tape (oracleTape K oracles o j) x := by
        split_ifs with h <;> [subst h; rfl]; rfl
      rw [this]; dsimp [s1]; split_ifs <;> simp [(hclean o j).2]
  | pop i =>
    cases hw : st.stk i with
    | nil =>
      have hz : (s.tape (stackTape oracles i) (s.position (stackTape oracles i))).val = 0 :=
        (hstacks i).val_zero_iff.mpr hw
      have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
          some (.sm q', fun j => s.tape j (s.position j), stayDir, none) := by
        simp [compileSM, compileSMStep, hctrl, htops, hstep, hz]
      refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
      · intro i'
        dsimp only
        have hpos : s.position (stackTape oracles i') + ((stayDir (stackTape oracles i')).val : Int) - 1 =
            s.position (stackTape oracles i') := by simp [stayDir]
        have htp : (fun x => if s.position (stackTape oracles i') = x then
            s.tape (stackTape oracles i') (s.position (stackTape oracles i'))
            else s.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
          funext x; exact ite_self_tape _ _ _
        rw [hpos, htp]
        by_cases hi : i' = i
        · subst hi; simp [applyStackOp, hw]; exact hw ▸ hstacks i'
        · simp [applyStackOp, hi]; exact hstacks i'
      · intro o j
        refine ⟨by simp [stayDir, (hclean o j).1], fun x => ?_⟩
        dsimp only; rw [ite_self_tape]; exact (hclean o j).2 x
    | cons b rest =>
      have hnz : (s.tape (stackTape oracles i) (s.position (stackTape oracles i))).val ≠ 0 := by
        intro hz; exact List.cons_ne_nil b rest (hw ▸ (hstacks i).val_zero_iff.mp hz)
      have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
          some (.sm q',
            Function.update (fun j => s.tape j (s.position j)) (stackTape oracles i) 0,
            Function.update stayDir (stackTape oracles i) 0, none) := by
        simp [compileSM, compileSMStep, hctrl, htops, hstep, hnz]
      refine ⟨1, le_rfl, _, TReaches.single hs1, rfl, by simp [hemit, applyStackOp], ?_, ?_⟩
      · intro i'
        dsimp only
        by_cases hi : i' = i
        · subst hi
          simp only [applyStackOp, Function.update_self, hw, List.tail_cons]
          rw [int_add_fin3_zero]
          exact (hw ▸ hstacks i').pop
        · have hne : stackTape oracles i' ≠ stackTape oracles i := fun e => hi (stackTape_inj oracles e)
          have hpos : s.position (stackTape oracles i') +
              ((Function.update stayDir (stackTape oracles i) 0 (stackTape oracles i')).val : Int) - 1 =
              s.position (stackTape oracles i') := by simp [hne, stayDir]
          have htp : (fun x => if s.position (stackTape oracles i') = x then
              Function.update (fun j => s.tape j (s.position j)) (stackTape oracles i) 0 (stackTape oracles i')
              else s.tape (stackTape oracles i') x) = s.tape (stackTape oracles i') := by
            funext x; simp only [Function.update_of_ne hne]; split_ifs with h <;> [subst h; rfl]; rfl
          simp only [applyStackOp, Function.update_of_ne hi, hpos, htp]
          exact hstacks i'
      · intro o j
        have hne : oracleTape K oracles o j ≠ stackTape oracles i :=
          (stackTape_ne_oracleTape (K := K) oracles i o j).symm
        refine ⟨by simp [stayDir, hne, (hclean o j).1], fun x => ?_⟩
        simp only [Function.update_of_ne hne]; split_ifs <;> simp [(hclean o j).2]
  | call o inp out =>
    -- Step 1: enter oLoad0
    have hs1 : (compileSM hK oracles sm).step s.control (fun j => s.tape j (s.position j)) =
        some (.oLoad0 o q' inp out, fun j => s.tape j (s.position j), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, htops, hstep]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .oLoad0 o q' inp out
        position := fun j => s.position j + ((stayDir j).val : Int) - 1
        tape := fun j x => if s.position j = x then s.tape j (s.position j) else s.tape j x
        emitted := s.emitted ++ Option.toList none }
    have hs1_pos : s1.position = s.position := by funext j; simp [s1, stayDir]
    have hs1_tape : s1.tape = s.tape := by funext j x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    -- Step 2: oLoad
    obtain ⟨k2, hk2, s2, hr2, hs2c, hs2e, hs2inp, hs2other, hs2o⟩ :=
      oLoad_reaches hK oracles sm o q' inp out (st.stk inp) s1 rfl
        (by rw [hs1_pos, hs1_tape]; exact hstacks inp)
        (by rw [hs1_pos, hs1_tape]; exact hclean o)
    -- Step 3: oRun
    let st1 := Function.update st.stk inp []
    have hs2_out : StackTapeInv oracles ((startState (oracles o) (st.stk inp)).emitted.reverse ++ st1 out)
        (s2.position (stackTape oracles out)) (s2.tape (stackTape oracles out)) := by
      simp only [startState, List.reverse_nil, List.nil_append, st1]
      by_cases hoi : out = inp
      · subst hoi; simp [hs2inp]
      · simp only [Function.update_of_ne hoi]
        have h := hs2other (stackTape oracles out) (fun e => hoi (stackTape_inj oracles e))
          (stackTape_ne_oracleTape (K := K) oracles out o)
        rw [h.1, h.2, hs1_pos, hs1_tape]
        exact hstacks out
    choose R0 hR0 using fun j => (hs2o j).2
    have hs2_oinv : ∀ j : Fin ((oracles o).t + 1),
        s2.position (oracleTape K oracles o j) = (startState (oracles o) (st.stk inp)).position j ∧
        OracleTapeInv oracles o 0 (R0 j) (s2.tape (oracleTape K oracles o j))
          ((startState (oracles o) (st.stk inp)).tape j) ∧
        (0 : Int) - 1 ≤ (startState (oracles o) (st.stk inp)).position j ∧
        (startState (oracles o) (st.stk inp)).position j ≤ R0 j + 1 ∧
        (R0 j - 0).toNat ≤ (st.stk inp).length := by
      intro j
      obtain ⟨h0, hle, hinvj⟩ := hR0 j
      refine ⟨(hs2o j).1, hinvj, by simp [startState], by simp [startState]; omega, by omega⟩
    obtain ⟨k3, hk3, s3, hr3, hs3c, hs3e, hs3out, hs3other, L', R', orig', hs3o⟩ :=
      oRun_reaches hK oracles sm o q' out (budget (co o) (do_ o) (st.stk inp).length)
        (st.stk inp).length (st1 out) (f o (st.stk inp))
        (startState (oracles o) (st.stk inp)) (fun _ => 0) R0 s2
        (horacles o (st.stk inp)) hs2c hs2_out hs2_oinv
    -- Step 4: oCleanAll
    obtain ⟨k4, hk4, s4, hr4, hs4c, hs4e, hs4clean, hs4other⟩ :=
      oCleanAll_reaches hK oracles sm o q' ((st.stk inp).length + budget (co o) (do_ o) (st.stk inp).length)
        L' R' orig' 0 (Nat.succ_pos _) s3 hs3c (fun j hj => by omega) (fun j _ => hs3o j)
    refine ⟨1 + k2 + k3 + k4, ?_, s4, ((hr1.trans hr2).trans hr3).trans hr4, hs4c, ?_, ?_, ?_⟩
    · simp only [stackOpCost, callCost]; simp only [Nat.sub_zero] at hk4; omega
    · simp [applyStackOp, hs4e, hs3e, hs2e, s1, hemit]
    · intro i
      have h4 := hs4other (stackTape oracles i) (stackTape_ne_oracleTape (K := K) oracles i o)
      rw [h4.1, h4.2]
      by_cases hi_out : i = out
      · subst hi_out
        simpa [applyStackOp, st1] using hs3out
      · have h3 := hs3other (stackTape oracles i) (fun e => hi_out (stackTape_inj oracles e))
          (stackTape_ne_oracleTape (K := K) oracles i o)
        rw [h3.1, h3.2]
        by_cases hi_inp : i = inp
        · subst hi_inp
          simpa [applyStackOp, st1, Function.update_of_ne hi_out] using hs2inp
        · have h2 := hs2other (stackTape oracles i) (fun e => hi_inp (stackTape_inj oracles e))
            (stackTape_ne_oracleTape (K := K) oracles i o)
          rw [h2.1, h2.2, hs1_pos, hs1_tape]
          simpa [applyStackOp, st1, Function.update_of_ne hi_out, Function.update_of_ne hi_inp] using hstacks i
    · intro o'
      by_cases ho' : o' = o
      · subst ho'; exact hs4clean
      · intro j
        have hneo : ∀ j', oracleTape K oracles o' j ≠ oracleTape K oracles o j' := by
          intro j' e; exact ho' (oracleTape_inj (K := K) oracles e).1
        have h4 := hs4other (oracleTape K oracles o' j) hneo
        have h3 := hs3other (oracleTape K oracles o' j) (stackTape_ne_oracleTape (K := K) oracles out o' j).symm hneo
        have h2 := hs2other (oracleTape K oracles o' j) (stackTape_ne_oracleTape (K := K) oracles inp o' j).symm hneo
        rw [h4.1, h4.2, h3.1, h3.2, h2.1, h2.2, hs1_pos, hs1_tape]
        exact hclean o' j

-- Init phase: moves input x from tape 0 (cells 0..n-1) to stack 0 (cells 1..n, head at n)
lemma initRev_reaches (sm : StackMachine Q K) (u v : Bits)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRev)
    (ht0 : StackTapeInv oracles v (s.position (stackTape oracles ⟨0, by omega⟩))
      (s.tape (stackTape oracles ⟨0, by omega⟩)))
    (ht1 : StackTapeInv oracles u (s.position (stackTape oracles ⟨1, by omega⟩))
      (s.tape (stackTape oracles ⟨1, by omega⟩))) :
    ∃ k ≤ 2 * u.length + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .sm sm.init ∧
      s'.emitted = s.emitted ∧
      StackTapeInv oracles (u.reverse ++ v) (s'.position (stackTape oracles ⟨0, by omega⟩))
        (s'.tape (stackTape oracles ⟨0, by omega⟩)) ∧
      StackTapeInv oracles [] (s'.position (stackTape oracles ⟨1, by omega⟩))
        (s'.tape (stackTape oracles ⟨1, by omega⟩)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles ⟨0, by omega⟩ → tIdx ≠ stackTape oracles ⟨1, by omega⟩ →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  induction u generalizing v s with
  | nil =>
    have hhead : symToBit (s.tape (stackTape oracles ⟨1, by omega⟩)
        (s.position (stackTape oracles ⟨1, by omega⟩))) = none := ht1.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.sm sm.init, fun i => s.tape i (s.position i), stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp, ?_, ?_, ?_⟩
    · dsimp only
      have hpos : s.position (stackTape oracles ⟨0, by omega⟩) +
          ((stayDir (stackTape oracles (⟨0, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles ⟨0, by omega⟩) := int_add_fin3_one _
      have htp : (fun x => if s.position (stackTape oracles ⟨0, by omega⟩) = x then
          s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩))
          else s.tape (stackTape oracles ⟨0, by omega⟩) x) = s.tape (stackTape oracles ⟨0, by omega⟩) := by
        funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; simpa using ht0
    · dsimp only
      have hpos : s.position (stackTape oracles ⟨1, by omega⟩) +
          ((stayDir (stackTape oracles (⟨1, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles ⟨1, by omega⟩) := int_add_fin3_one _
      have htp : (fun x => if s.position (stackTape oracles ⟨1, by omega⟩) = x then
          s.tape (stackTape oracles ⟨1, by omega⟩) (s.position (stackTape oracles ⟨1, by omega⟩))
          else s.tape (stackTape oracles ⟨1, by omega⟩) x) = s.tape (stackTape oracles ⟨1, by omega⟩) := by
        funext x; exact ite_self_tape _ _ _
      rw [hpos, htp]; exact ht1
    · intro tIdx _ _
      refine ⟨by simp [stayDir], ?_⟩
      funext x; dsimp only; exact ite_self_tape _ _ _
  | cons b rest ih =>
    have hhead : symToBit (s.tape (stackTape oracles ⟨1, by omega⟩)
        (s.position (stackTape oracles ⟨1, by omega⟩))) = some b := ht1.head_sym
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRevW b,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨1, by omega⟩) 0,
          Function.update (Function.update stayDir (stackTape oracles ⟨1, by omega⟩) 0)
            (stackTape oracles ⟨0, by omega⟩) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, hhead]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRevW b
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨1, by omega⟩) 0)
            (stackTape oracles ⟨0, by omega⟩) 2 i).val : Int) - 1
        tape := fun i x => if s.position i = x then
            Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨1, by omega⟩) 0 i
          else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRev,
          Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨0, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRev
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i x => if s1.position i = x then
            Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨0, by omega⟩) (bitSym oracles b) i
          else s1.tape i x
        emitted := s1.emitted ++ Option.toList none }
    have hs2_t0 : StackTapeInv oracles (b :: v) (s2.position (stackTape oracles ⟨0, by omega⟩))
        (s2.tape (stackTape oracles ⟨0, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨0, by omega⟩) = s.position (stackTape oracles ⟨0, by omega⟩) + 1 := by
        dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
      have hpos : s2.position (stackTape oracles ⟨0, by omega⟩) = s.position (stackTape oracles ⟨0, by omega⟩) + 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
      have htp1 : s1.tape (stackTape oracles ⟨0, by omega⟩) = s.tape (stackTape oracles ⟨0, by omega⟩) := by
        funext x; dsimp only [s1]; rw [Function.update_of_ne h01]; exact ite_self_tape _ _ _
      have htp : s2.tape (stackTape oracles ⟨0, by omega⟩) =
          fun x => if s.position (stackTape oracles ⟨0, by omega⟩) + 1 = x then bitSym oracles b
            else s.tape (stackTape oracles ⟨0, by omega⟩) x := by
        funext x; simp [s2, hp1, htp1]
      rw [hpos, htp]; exact ht0.push b
    have hs2_t1 : StackTapeInv oracles rest (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) - 1 := by
        dsimp only [s2, s1]; rw [Function.update_of_ne h01.symm, Function.update_self, int_add_fin3_zero]; exact int_add_fin3_one _
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun x => if s.position (stackTape oracles ⟨1, by omega⟩) = x then 0
            else s.tape (stackTape oracles ⟨1, by omega⟩) x := by
        funext x; simp only [s2, Function.update_of_ne h01.symm]
        have : (if s1.position (stackTape oracles ⟨1, by omega⟩) = x then
            s1.tape (stackTape oracles ⟨1, by omega⟩) (s1.position (stackTape oracles ⟨1, by omega⟩))
          else s1.tape (stackTape oracles ⟨1, by omega⟩) x) = s1.tape (stackTape oracles ⟨1, by omega⟩) x := by
          split_ifs with h <;> [subst h; rfl]; rfl
        rw [this]; simp [s1]
      rw [hpos, htp]; exact ht1.pop
    obtain ⟨k3, hk3, s', hr3, hsc, hse, hst0, hst1, hsother⟩ := ih (b :: v) s2 rfl hs2_t0 hs2_t1
    refine ⟨2 + k3, by simp; omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse,
      by simpa [List.reverse_cons, List.append_assoc] using hst0, hst1, ?_⟩
    intro tIdx hne0 hne1
    have h := hsother tIdx hne0 hne1
    have hps : s2.position tIdx = s.position tIdx := by simp [s2, s1, stayDir, hne0, hne1]
    have hts : s2.tape tIdx = s.tape tIdx := by
      funext x; simp only [s2, Function.update_of_ne hne0]
      have : (if s1.position tIdx = x then s1.tape tIdx (s1.position tIdx) else s1.tape tIdx x) =
          s1.tape tIdx x := by split_ifs with h <;> [subst h; rfl]; rfl
      rw [this]; simp only [s1, Function.update_of_ne hne1]; split_ifs with h <;> [subst h; rfl]; rfl
    rw [hps, hts] at h; exact h

lemma initRet_reaches (sm : StackMachine Q K)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRet)
    (hp0 : 0 ≤ s.position (stackTape oracles ⟨0, by omega⟩))
    (htp0 : s.tape (stackTape oracles ⟨0, by omega⟩) = fun x => if x = 0 then markSym oracles else 0) :
    ∃ k ≤ (s.position (stackTape oracles ⟨0, by omega⟩)).toNat + 1,
    TReaches (compileSM hK oracles sm) k s
      { s with
        control := .initRev
        position := Function.update s.position (stackTape oracles ⟨0, by omega⟩) 0
        tape := Function.update s.tape (stackTape oracles ⟨0, by omega⟩) (fun _ => 0) } := by
  set n := (s.position (stackTape oracles ⟨0, by omega⟩)).toNat with hn
  have hpeq : s.position (stackTape oracles ⟨0, by omega⟩) = n := by omega
  clear_value n; clear hn
  induction n generalizing s with
  | zero =>
    have hpz : s.position (stackTape oracles ⟨0, by omega⟩) = 0 := by omega
    have hmk : s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩)) =
        markSym oracles := by rw [htp0, hpz]; simp
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRev,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0,
          stayDir, none) := by
      simp [compileSM, compileSMStep, hctrl, hmk]
    refine ⟨1, by omega, (TReaches.single hs1).congr_end rfl ?_ ?_ (by simp)⟩
    · funext i
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp [hpz, stayDir]
      · simp [hi, stayDir]
    · funext i x
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp only [Function.update_self, hpz]
        split_ifs with hx
        · rfl
        · rw [htp0]; simp [Ne.symm hx]
      · simp only [Function.update_of_ne hi]; split_ifs with h <;> [subst h; rfl]; rfl
  | succ m ih =>
    have hpne : s.position (stackTape oracles ⟨0, by omega⟩) ≠ 0 := by omega
    have hmk : s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩)) ≠
        markSym oracles := by
      rw [htp0]; simp only [hpne, ↓reduceIte]
      intro e; have := congrArg Fin.val e; simp [markSym] at this
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRet, fun i => s.tape i (s.position i),
          Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hmk]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRet
        position := fun i => s.position i +
          ((Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0 i).val : Int) - 1
        tape := fun i x => if s.position i = x then s.tape i (s.position i) else s.tape i x
        emitted := s.emitted ++ Option.toList none }
    have hs1_tape : s1.tape = s.tape := by funext i x; dsimp [s1]; split_ifs with h <;> [subst h; rfl]; rfl
    have hs1_pos : s1.position = Function.update s.position (stackTape oracles ⟨0, by omega⟩) m := by
      funext i; dsimp [s1]
      by_cases hi : i = stackTape oracles ⟨0, by omega⟩
      · subst hi; simp; omega
      · simp [hi, stayDir]
    obtain ⟨k2, hk2, hr2⟩ := ih s1 rfl (by rw [hs1_pos, Function.update_self]; omega)
      (by rw [hs1_tape]; exact htp0) (by rw [hs1_pos, Function.update_self])
    refine ⟨1 + k2, by omega, (hr1.trans hr2).congr_end rfl ?_ (by rw [hs1_tape]) (by simp [s1])⟩
    funext i
    by_cases hi : i = stackTape oracles ⟨0, by omega⟩
    · subst hi; simp [hs1_pos]
    · simp [hi, hs1_pos]

lemma initRead_reaches (sm : StackMachine Q K) (x : Bits) (idx : Nat)
    (hidx : 1 ≤ idx) (hle : idx ≤ x.length)
    (s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hctrl : s.control = .initRead)
    (hp0 : s.position (stackTape oracles ⟨0, by omega⟩) = (idx : Int))
    (htp0 : ∀ j : Int, s.tape (stackTape oracles ⟨0, by omega⟩) j =
      if j = 0 then markSym oracles
      else if (idx : Int) ≤ j then
        match x[j.toNat]? with | some b => bitSym oracles b | none => 0
      else 0)
    (ht1 : StackTapeInv oracles (x.take idx).reverse
      (s.position (stackTape oracles ⟨1, by omega⟩))
      (s.tape (stackTape oracles ⟨1, by omega⟩))) :
    ∃ k ≤ 2 * (x.length - idx) + 1,
    ∃ s' : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k s s' ∧
      s'.control = .initRet ∧
      s'.emitted = s.emitted ∧
      s'.position (stackTape oracles ⟨0, by omega⟩) = (x.length : Int) - 1 ∧
      s'.tape (stackTape oracles ⟨0, by omega⟩) = (fun j => if j = 0 then markSym oracles else 0) ∧
      StackTapeInv oracles x.reverse
        (s'.position (stackTape oracles ⟨1, by omega⟩))
        (s'.tape (stackTape oracles ⟨1, by omega⟩)) ∧
      (∀ tIdx : Fin (totalT K oracles + 1),
        tIdx ≠ stackTape oracles ⟨0, by omega⟩ → tIdx ≠ stackTape oracles ⟨1, by omega⟩ →
        s'.position tIdx = s.position tIdx ∧ s'.tape tIdx = s.tape tIdx) := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  set rem := x.length - idx with hrem
  have hrem_eq : x.length - idx = rem := hrem.symm
  clear_value rem; clear hrem
  induction rem generalizing idx s with
  | zero =>
    have heq : idx = x.length := by omega
    subst heq
    have hnone : x[x.length]? = none := List.getElem?_eq_none le_rfl
    have hsym : symToBit (s.tape (stackTape oracles ⟨0, by omega⟩)
        (s.position (stackTape oracles ⟨0, by omega⟩))) = none := by
      rw [htp0, hp0]
      have hne0 : (x.length : Int) ≠ 0 := by omega
      have hne_nil : x ≠ [] := by intro h; simp [h] at hidx
      simp [hne0, hnone, hne_nil, symToBit]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initRet, fun i => s.tape i (s.position i),
          Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 0, none) := by
      simp [compileSM, compileSMStep, hctrl, hsym]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp, by simp [hp0], ?_, ?_, ?_⟩
    · dsimp only
      funext j
      have : (if s.position (stackTape oracles ⟨0, by omega⟩) = j then
          s.tape (stackTape oracles ⟨0, by omega⟩) (s.position (stackTape oracles ⟨0, by omega⟩))
        else s.tape (stackTape oracles ⟨0, by omega⟩) j) = s.tape (stackTape oracles ⟨0, by omega⟩) j := by
        split_ifs with h <;> [subst h; rfl]; rfl
      rw [this, htp0 j]
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte]
        split_ifs with hge
        · have hge' : x.length ≤ j.toNat := by omega
          simp [List.getElem?_eq_none hge']
        · rfl
    · dsimp only
      have hpos : s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) +
          ((Function.update stayDir (stackTape oracles (⟨0, by omega⟩ : Fin K)) 0
            (stackTape oracles (⟨1, by omega⟩ : Fin K))).val : Int) - 1 =
          s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) := by
        rw [Function.update_of_ne h01.symm]; simp [stayDir, int_add_fin3_one]
      have htp : (fun j => if s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)) = j then
          s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) (s.position (stackTape oracles (⟨1, by omega⟩ : Fin K)))
          else s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) j) =
          s.tape (stackTape oracles (⟨1, by omega⟩ : Fin K)) := by
        funext j; split_ifs with h <;> [subst h; rfl]; rfl
      rw [hpos, htp]; simpa using ht1
    · intro tIdx hne0 _
      dsimp only
      refine ⟨by rw [Function.update_of_ne hne0]; simp [stayDir, int_add_fin3_one], ?_⟩
      funext j; split_ifs with h <;> [subst h; rfl]; rfl
  | succ m ih =>
    have hlt : idx < x.length := by omega
    set b := x[idx]
    have hsome : x[idx]? = some b := List.getElem?_eq_getElem hlt
    have hsym : symToBit (s.tape (stackTape oracles ⟨0, by omega⟩)
        (s.position (stackTape oracles ⟨0, by omega⟩))) = some b := by
      rw [htp0, hp0]
      have hne0 : idx ≠ 0 := by omega
      simp [hne0, hsome, symToBit_bitSym]
    have hs1 : (compileSM hK oracles sm).step s.control (fun i => s.tape i (s.position i)) =
        some (.initWrite b,
          Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0,
          Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2, none) := by
      simp [compileSM, compileSMStep, hctrl, hsym]
    have hr1 := TReaches.single hs1
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initWrite b
        position := fun i => s.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2 i).val : Int) - 1
        tape := fun i j => if s.position i = j then
            Function.update (fun i => s.tape i (s.position i)) (stackTape oracles ⟨0, by omega⟩) 0 i
          else s.tape i j
        emitted := s.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRead,
          Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRead
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i j => if s1.position i = j then
            Function.update (fun i => s1.tape i (s1.position i)) (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b) i
          else s1.tape i j
        emitted := s1.emitted ++ Option.toList none }
    have hs2_p0 : s2.position (stackTape oracles ⟨0, by omega⟩) = ((idx + 1 : Nat) : Int) := by
      dsimp only [s2, s1, stayDir]; rw [Function.update_of_ne h01, Function.update_self, hp0, int_add_fin3_two, int_add_fin3_one]; omega
    have hs2_tp0 : ∀ j : Int, s2.tape (stackTape oracles ⟨0, by omega⟩) j =
        if j = 0 then markSym oracles
        else if ((idx + 1 : Nat) : Int) ≤ j then
          match x[j.toNat]? with | some b => bitSym oracles b | none => 0
        else 0 := by
      intro j
      simp only [s2, Function.update_of_ne h01]
      rw [ite_self_tape]
      simp only [s1, Function.update_self, hp0]
      by_cases hj : (idx : Int) = j
      · subst hj
        have hne0 : idx ≠ 0 := by omega
        have hnot : ¬(((idx + 1 : Nat) : Int) ≤ (idx : Int)) := by omega
        simp [hne0, hnot]
      · simp only [hj, ↓reduceIte, htp0 j]
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          by_cases h1 : (idx : Int) ≤ j
          · have h2 : ((idx + 1 : Nat) : Int) ≤ j := by omega
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬(((idx + 1 : Nat) : Int) ≤ j) := by omega
            simp only [h1, h2, ↓reduceIte]
    have hs2_t1 : StackTapeInv oracles (x.take (idx + 1)).reverse
        (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) + 1 := by
        dsimp only [s1]; rw [Function.update_self]; exact int_add_fin3_two _
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = s.position (stackTape oracles ⟨1, by omega⟩) + 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
      have htp1 : s1.tape (stackTape oracles ⟨1, by omega⟩) = s.tape (stackTape oracles ⟨1, by omega⟩) := by
        funext j; dsimp only [s1]; rw [Function.update_of_ne h01.symm]; exact ite_self_tape _ _ _
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun j => if s.position (stackTape oracles ⟨1, by omega⟩) + 1 = j then bitSym oracles b
            else s.tape (stackTape oracles ⟨1, by omega⟩) j := by
        funext j; simp [s2, hp1, htp1]
      rw [hpos, htp]
      have htake : (x.take (idx + 1)).reverse = b :: (x.take idx).reverse := by
        rw [List.take_succ, hsome]; simp
      rw [htake]
      exact ht1.push b
    obtain ⟨k3, hk3, s', hr3, hsc, hse, hsp0, hstp0, hst1, hsother⟩ :=
      ih (idx + 1) (by omega) (by omega) s2 rfl hs2_p0 hs2_tp0 hs2_t1 (by omega) (by omega)
    refine ⟨2 + k3, by omega, s', (hr1.trans hr2).trans hr3, hsc, by simpa [s2, s1] using hse,
      hsp0, hstp0, hst1, ?_⟩
    intro tIdx hne0 hne1
    have h := hsother tIdx hne0 hne1
    have hps : s2.position tIdx = s.position tIdx := by
      have hp1 : s1.position tIdx = s.position tIdx := by
        dsimp only [s1]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one _
      dsimp only [s2]; rw [hp1]; exact int_add_fin3_one _
    have hts : s2.tape tIdx = s.tape tIdx := by
      funext j; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
      dsimp only [s1]; rw [Function.update_of_ne hne0]; exact ite_self_tape _ _ _
    rw [hps, hts] at h; exact h

lemma init_reaches (sm : StackMachine Q K) (x : Bits) :
    ∃ k ≤ 5 * x.length + 4,
    ∃ s : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k (tStart (compileSM hK oracles sm) x) s ∧
      SMInv oracles sm.init (initStackState K hK x) s := by
  have h01 : stackTape oracles (⟨0, by omega⟩ : Fin K) ≠ stackTape oracles ⟨1, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp [stackTape] at this
  cases x with
  | nil =>
    have hsym : symToBit ((tStart (compileSM hK oracles sm) []).tape (stackTape oracles ⟨0, by omega⟩)
        ((tStart (compileSM hK oracles sm) []).position (stackTape oracles ⟨0, by omega⟩))) = none := by
      simp [tStart, stackTape, symToBit]
    have hs1 : (compileSM hK oracles sm).step (tStart (compileSM hK oracles sm) []).control
        (fun i => (tStart (compileSM hK oracles sm) []).tape i ((tStart (compileSM hK oracles sm) []).position i)) =
        some (.sm sm.init, fun i => (tStart (compileSM hK oracles sm) []).tape i
          ((tStart (compileSM hK oracles sm) []).position i), stayDir, none) := by
      dsimp only [compileSM, compileSMStep, tStart]; simp [stackTape, symToBit]
    refine ⟨1, by simp, _, TReaches.single hs1, rfl, by simp [tStart, initStackState], ?_, ?_⟩
    · intro i
      dsimp only
      have hpos : (tStart (compileSM hK oracles sm) []).position (stackTape oracles i) +
          ((stayDir (stackTape oracles i)).val : Int) - 1 = 0 := by simp [tStart, stayDir]
      have htp : (fun j => if (tStart (compileSM hK oracles sm) []).position (stackTape oracles i) = j then
          (tStart (compileSM hK oracles sm) []).tape (stackTape oracles i)
            ((tStart (compileSM hK oracles sm) []).position (stackTape oracles i))
          else (tStart (compileSM hK oracles sm) []).tape (stackTape oracles i) j) = fun _ => 0 := by
        funext j; simp [tStart]
      rw [hpos, htp]; simp only [initStackState, ite_self]; exact StackTapeInv.empty oracles
    · intro o j
      refine ⟨by simp [tStart, stayDir], fun y => ?_⟩
      have hnz : (oracleTape K oracles o j).val ≠ 0 := by
        simp only [oracleTape, oracleOff]; fin_cases o <;> simp <;> omega
      simp [tStart, hnz]
  | cons b rest =>
    have hsym : symToBit ((tStart (compileSM hK oracles sm) (b :: rest)).tape (stackTape oracles ⟨0, by omega⟩)
        ((tStart (compileSM hK oracles sm) (b :: rest)).position (stackTape oracles ⟨0, by omega⟩))) = some b := by
      simp only [tStart, stackTape, le_refl, and_self, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero]
      cases b
      · simp [symToBit]
      · have h2 : ((2 : Fin (totalB oracles + 3)).val) = 2 := by
          change 2 % (totalB oracles + 3) = 2
          exact Nat.mod_eq_of_lt (by unfold totalB; omega)
        simp only [symToBit]; rw [h2]; simp
    have hs1 : (compileSM hK oracles sm).step (tStart (compileSM hK oracles sm) (b :: rest)).control
        (fun i => (tStart (compileSM hK oracles sm) (b :: rest)).tape i
          ((tStart (compileSM hK oracles sm) (b :: rest)).position i)) =
        some (.initWrite b,
          Function.update (fun i => (tStart (compileSM hK oracles sm) (b :: rest)).tape i
            ((tStart (compileSM hK oracles sm) (b :: rest)).position i))
            (stackTape oracles ⟨0, by omega⟩) (markSym oracles),
          Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2, none) := by
      dsimp only [compileSM, compileSMStep]
      change (match symToBit ((tStart (compileSM hK oracles sm) (b :: rest)).tape (stackTape oracles ⟨0, by omega⟩)
          ((tStart (compileSM hK oracles sm) (b :: rest)).position (stackTape oracles ⟨0, by omega⟩))) with
        | none => _ | some b => _) = _
      rw [hsym]
    have hr1 := TReaches.single hs1
    set s0 := tStart (compileSM hK oracles sm) (b :: rest)
    set s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initWrite b
        position := fun i => s0.position i +
          ((Function.update (Function.update stayDir (stackTape oracles ⟨0, by omega⟩) 2)
            (stackTape oracles ⟨1, by omega⟩) 2 i).val : Int) - 1
        tape := fun i j => if s0.position i = j then
            Function.update (fun i => s0.tape i (s0.position i))
              (stackTape oracles ⟨0, by omega⟩) (markSym oracles) i
          else s0.tape i j
        emitted := s0.emitted ++ Option.toList none }
    have hs2 : (compileSM hK oracles sm).step s1.control (fun i => s1.tape i (s1.position i)) =
        some (.initRead,
          Function.update (fun i => s1.tape i (s1.position i))
            (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b),
          stayDir, none) := by
      simp [compileSM, compileSMStep, s1]
    have hr2 := TReaches.single hs2
    set s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { control := .initRead
        position := fun i => s1.position i + ((stayDir i).val : Int) - 1
        tape := fun i j => if s1.position i = j then
            Function.update (fun i => s1.tape i (s1.position i))
              (stackTape oracles ⟨1, by omega⟩) (bitSym oracles b) i
          else s1.tape i j
        emitted := s1.emitted ++ Option.toList none }
    have hs2_p0 : s2.position (stackTape oracles ⟨0, by omega⟩) = ((1 : Nat) : Int) := by
      dsimp only [s2, s1, s0, tStart, stayDir]; rw [Function.update_of_ne h01, Function.update_self, int_add_fin3_two, int_add_fin3_one]; rfl
    have hs2_tp0 : ∀ j : Int, s2.tape (stackTape oracles ⟨0, by omega⟩) j =
        if j = 0 then markSym oracles
        else if ((1 : Nat) : Int) ≤ j then
          match (b :: rest)[j.toNat]? with | some bit => bitSym oracles bit | none => 0
        else 0 := by
      intro j
      simp only [s2, Function.update_of_ne h01]
      rw [ite_self_tape]
      simp only [s1, s0, tStart, stackTape, Function.update_self]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp only [hj0, Ne.symm hj0, ↓reduceIte, true_and, Nat.cast_one]
        by_cases h1 : (1 : Int) ≤ j
        · have h0 : 0 ≤ j := by omega
          simp only [h1, h0, ↓reduceIte]
          cases (b :: rest)[j.toNat]? with
          | none => rfl
          | some bit => cases bit <;> rfl
        · have h0 : ¬(0 ≤ j) := by omega
          simp only [h1, h0, ↓reduceIte]
    have hs2_t1 : StackTapeInv oracles ((b :: rest).take 1).reverse
        (s2.position (stackTape oracles ⟨1, by omega⟩))
        (s2.tape (stackTape oracles ⟨1, by omega⟩)) := by
      have hp1 : s1.position (stackTape oracles ⟨1, by omega⟩) = 1 := by
        dsimp only [s1, s0, tStart]; rw [Function.update_self]; exact int_add_fin3_two 0
      have hpos : s2.position (stackTape oracles ⟨1, by omega⟩) = 1 := by
        dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 1
      have htp1 : s1.tape (stackTape oracles ⟨1, by omega⟩) = fun _ => 0 := by
        funext j; simp [s1, s0, tStart, stackTape, h01.symm]
      have htp : s2.tape (stackTape oracles ⟨1, by omega⟩) =
          fun j => if (0 : Int) + 1 = j then bitSym oracles b else 0 := by
        funext j; simp [s2, hp1, htp1]
      rw [hpos, htp]
      simpa using (StackTapeInv.empty oracles).push b
    obtain ⟨k3, hk3, s3, hr3, hs3c, hs3e, hs3p0, hs3tp0, hs3t1, hs3other⟩ :=
      initRead_reaches hK oracles sm (b :: rest) 1 le_rfl (by simp) s2 rfl hs2_p0 hs2_tp0 hs2_t1
    obtain ⟨k4, hk4, hr4⟩ := initRet_reaches hK oracles sm s3 hs3c (by simp [hs3p0]) hs3tp0
    set s4 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles) :=
      { s3 with
        control := .initRev
        position := Function.update s3.position (stackTape oracles ⟨0, by omega⟩) 0
        tape := Function.update s3.tape (stackTape oracles ⟨0, by omega⟩) (fun _ => 0) }
    obtain ⟨k5, hk5, s5, hr5, hs5c, hs5e, hs5t0, hs5t1, hs5other⟩ :=
      initRev_reaches hK oracles sm (b :: rest).reverse [] s4 rfl
        (by simp [s4]; exact StackTapeInv.empty oracles)
        (by simp only [s4, Function.update_of_ne h01.symm]; exact hs3t1)
    have hk4' : k4 ≤ rest.length + 1 := by simp [hs3p0] at hk4; omega
    have hk5' : k5 ≤ 2 * (rest.length + 1) + 1 := by simpa using hk5
    refine ⟨2 + k3 + k4 + k5, by simp at hk3 ⊢; omega, s5,
      (((hr1.trans hr2).trans hr3).trans hr4).trans hr5, hs5c,
      by simp [hs5e, s4, hs3e, s2, s1, s0, tStart, initStackState], ?_, ?_⟩
    · intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simpa [initStackState] using hs5t0
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi]; simpa [initStackState, hi0] using hs5t1
        · have hne0 : stackTape oracles i ≠ stackTape oracles ⟨0, by omega⟩ := by
            intro e; exact hi0 (congrArg Fin.val e)
          have hne1 : stackTape oracles i ≠ stackTape oracles ⟨1, by omega⟩ := by
            intro e; exact hi1 (congrArg Fin.val e)
          have h5 := hs5other (stackTape oracles i) hne0 hne1
          have h3 := hs3other (stackTape oracles i) hne0 hne1
          have hs2_o : s2.position (stackTape oracles i) = 0 ∧ s2.tape (stackTape oracles i) = fun _ => 0 := by
            have hp1 : s1.position (stackTape oracles i) = 0 := by
              dsimp only [s1, s0, tStart]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one 0
            refine ⟨by dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 0, ?_⟩
            funext j; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
            dsimp only [s1]; rw [Function.update_of_ne hne0, ite_self_tape]
            simp [s0, tStart, stackTape, hi0]
          rw [h5.1, h5.2]
          simp only [s4, Function.update_of_ne hne0]
          rw [h3.1, h3.2, hs2_o.1, hs2_o.2]
          simpa [initStackState, hi0] using StackTapeInv.empty oracles
    · intro o j
      have hne0 : oracleTape K oracles o j ≠ stackTape oracles ⟨0, by omega⟩ :=
        (stackTape_ne_oracleTape (K := K) oracles ⟨0, by omega⟩ o j).symm
      have hne1 : oracleTape K oracles o j ≠ stackTape oracles ⟨1, by omega⟩ :=
        (stackTape_ne_oracleTape (K := K) oracles ⟨1, by omega⟩ o j).symm
      have hnz : (oracleTape K oracles o j).val ≠ 0 := by
        simp only [oracleTape, oracleOff]; fin_cases o <;> simp <;> omega
      have h5 := hs5other (oracleTape K oracles o j) hne0 hne1
      have h3 := hs3other (oracleTape K oracles o j) hne0 hne1
      have hs2_o : s2.position (oracleTape K oracles o j) = 0 ∧
          s2.tape (oracleTape K oracles o j) = fun _ => 0 := by
        have hp1 : s1.position (oracleTape K oracles o j) = 0 := by
          dsimp only [s1, s0, tStart]; rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact int_add_fin3_one 0
        refine ⟨by dsimp only [s2]; rw [hp1]; exact int_add_fin3_one 0, ?_⟩
        funext y; dsimp only [s2]; rw [Function.update_of_ne hne1, ite_self_tape]
        dsimp only [s1]; rw [Function.update_of_ne hne0, ite_self_tape]
        have hnz' : oracleTape K oracles o j ≠ 0 := fun e => hnz (by simp [e])
        simp [s0, tStart, hnz']
      rw [h5.1, h5.2]
      simp only [s4, Function.update_of_ne hne0]
      rw [h3.1, h3.2, hs2_o.1, hs2_o.2]
      exact ⟨rfl, fun _ => rfl⟩

lemma compileSM_reaches (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    {k : Nat} {q1 q2 : Q} {st1 st2 : StackState K}
    (hr : SMReaches sm f (callCost oracles co do_) k q1 st1 q2 st2)
    (s1 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles))
    (hinv1 : SMInv oracles q1 st1 s1) :
    ∃ k' ≤ k, ∃ s2 : TSnap (SMTag Q K oracles) (totalT K oracles) (totalB oracles),
      TReaches (compileSM hK oracles sm) k' s1 s2 ∧
      SMInv oracles q2 st2 s2 := by
  induction hr generalizing s1 with
  | refl => exact ⟨0, le_rfl, s1, TReaches.refl s1, hinv1⟩
  | step hs _ ih =>
    obtain ⟨k1, hk1, sMid, hr1, hinvMid⟩ := smStep_reaches hK oracles sm f co do_ horacles _ _ _ _ hs s1 hinv1
    obtain ⟨k2, hk2, s2, hr2, hinv2⟩ := ih sMid hinvMid
    exact ⟨k1 + k2, Nat.add_le_add hk1 hk2, s2, hr1.trans hr2, hinv2⟩

lemma compileSM_feasible (sm : StackMachine Q K)
    (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (P : Bits → Bits) (C D : Nat)
    (hP : ∀ x : Bits, ∃ k ≤ budget C D x.length, ∃ qEnd stEnd,
      SMReaches sm f (callCost oracles co do_) k sm.init (initStackState K hK x) qEnd stEnd ∧
      sm.step qEnd (tops stEnd.stk) = none ∧
      stEnd.emitted = P x) :
    feasible P := by
  refine (compileSM hK oracles sm).feasible_of_reaches P (C + 5) (max D 1) fun x => ?_
  obtain ⟨k1, hk1, s1, hr1, hinv1⟩ := init_reaches hK oracles sm x
  obtain ⟨k2, hk2, qEnd, stEnd, hsm, hhalt, hout⟩ := hP x
  obtain ⟨k3, hk3, s2, hr2, hinv2⟩ := compileSM_reaches hK oracles sm f co do_ horacles hsm s1 hinv1
  have hstep_none : (compileSM hK oracles sm).step s2.control (fun i => s2.tape i (s2.position i)) = none := by
    have htops : (fun i : Fin K => symToBit (s2.tape (stackTape oracles i) (s2.position (stackTape oracles i)))) =
        tops stEnd.stk := by
      funext i; exact (hinv2.2.2.1 i).head_sym
    simp [compileSM, compileSMStep, hinv2.1, htops, hhalt]
  have hbound : k1 + k3 ≤ budget (C + 5) (max D 1) x.length := by
    have hb1 : 5 * x.length + 4 ≤ budget 5 1 x.length := by unfold budget; simp; omega
    have hb2 : budget C D x.length + budget 5 1 x.length ≤ budget (C + 5) (max D 1) x.length :=
      budget_add_le C D 5 1 x.length
    omega
  exact ⟨k1 + k3, hbound, s2, hr1.trans hr2, hstep_none, hinv2.2.1.trans hout⟩

end CompileSMProof

-- ============================================================
-- LAYER 2: Structured Cmd DSL -> StackMachine
-- ============================================================

inductive Cmd (K : Nat) where
  | skip
  | op (o : StackOp K)
  | seq (c1 c2 : Cmd K)
  | branch (i : Fin K) (onEmpty onFalse onTrue : Cmd K)
  | whileNE (i : Fin K) (body : Cmd K)

inductive CmdRuns {K : Nat} (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat) :
    Cmd K → StackState K → StackState K → Nat → Prop where
  | skip (s : StackState K) : CmdRuns f costFn .skip s s 0
  | op (o : StackOp K) (s : StackState K) :
      CmdRuns f costFn (.op o) s (applyStackOp f o s) (stackOpCost costFn o s)
  | seq {c1 c2 : Cmd K} {s1 s2 s3 : StackState K} {k1 k2 : Nat} :
      CmdRuns f costFn c1 s1 s2 k1 →
      CmdRuns f costFn c2 s2 s3 k2 →
      CmdRuns f costFn (.seq c1 c2) s1 s3 (k1 + 1 + k2)
  | branchEmpty {i : Fin K} {ce cf ct : Cmd K} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = [] →
      CmdRuns f costFn ce s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | branchFalse {i : Fin K} {ce cf ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = false :: rest →
      CmdRuns f costFn cf s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | branchTrue {i : Fin K} {ce cf ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {k : Nat} :
      s1.stk i = true :: rest →
      CmdRuns f costFn ct s1 s2 k →
      CmdRuns f costFn (.branch i ce cf ct) s1 s2 (1 + k + 1)
  | whileEmpty {i : Fin K} {body : Cmd K} {s : StackState K} :
      s.stk i = [] →
      CmdRuns f costFn (.whileNE i body) s s 1
  | whileStep {i : Fin K} {body : Cmd K} {s1 s2 s3 : StackState K} {k1 k2 : Nat} :
      s1.stk i ≠ [] →
      CmdRuns f costFn body s1 s2 k1 →
      CmdRuns f costFn (.whileNE i body) s2 s3 k2 →
      CmdRuns f costFn (.whileNE i body) s1 s3 (1 + k1 + 1 + k2)

def CmdState {K : Nat} : Cmd K → Type
  | .skip => Unit
  | .op _ => Bool
  | .seq c1 c2 => CmdState c1 ⊕ CmdState c2
  | .branch _ ce cf ct => Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit
  | .whileNE _ body => Unit ⊕ CmdState body ⊕ Unit

noncomputable def cmdStateFintype {K : Nat} : (c : Cmd K) → Fintype (CmdState c)
  | .skip => inferInstanceAs (Fintype Unit)
  | .op _ => inferInstanceAs (Fintype Bool)
  | .seq c1 c2 => @instFintypeSum _ _ (cmdStateFintype c1) (cmdStateFintype c2)
  | .branch _ ce cf ct =>
      let _ := cmdStateFintype ce
      let _ := cmdStateFintype cf
      let _ := cmdStateFintype ct
      inferInstanceAs (Fintype (Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit))
  | .whileNE _ body =>
      let _ := cmdStateFintype body
      inferInstanceAs (Fintype (Unit ⊕ CmdState body ⊕ Unit))

def cmdStateDecEq {K : Nat} : (c : Cmd K) → DecidableEq (CmdState c)
  | .skip => inferInstanceAs (DecidableEq Unit)
  | .op _ => inferInstanceAs (DecidableEq Bool)
  | .seq c1 c2 => @instDecidableEqSum _ _ (cmdStateDecEq c1) (cmdStateDecEq c2)
  | .branch _ ce cf ct =>
      let _ := cmdStateDecEq ce
      let _ := cmdStateDecEq cf
      let _ := cmdStateDecEq ct
      inferInstanceAs (DecidableEq (Unit ⊕ CmdState ce ⊕ CmdState cf ⊕ CmdState ct ⊕ Unit))
  | .whileNE _ body =>
      let _ := cmdStateDecEq body
      inferInstanceAs (DecidableEq (Unit ⊕ CmdState body ⊕ Unit))

def cmdEntry {K : Nat} : (c : Cmd K) → CmdState c
  | .skip => ()
  | .op _ => false
  | .seq c1 _ => .inl (cmdEntry c1)
  | .branch _ _ _ _ => .inl ()
  | .whileNE _ _ => .inl ()

def cmdExit {K : Nat} : (c : Cmd K) → CmdState c
  | .skip => ()
  | .op _ => true
  | .seq _ c2 => .inr (cmdExit c2)
  | .branch _ _ _ _ => .inr (.inr (.inr (.inr ())))
  | .whileNE _ _ => .inr (.inr ())

def cmdStep {K : Nat} : (c : Cmd K) → CmdState c → (Fin K → Option Bool) →
    Option (CmdState c × StackOp K)
  | .skip, (), _ => none
  | .op o, false, _ => some (true, o)
  | .op _, true, _ => none
  | .seq c1 c2, .inl q, tps =>
      match cmdStep c1 q tps with
      | some (q', o) => some (.inl q', o)
      | none => some (.inr (cmdEntry c2), .nop)
  | .seq _ c2, .inr q, tps =>
      (cmdStep c2 q tps).map fun (q', o) => (.inr q', o)
  | .branch i ce cf ct, .inl (), tps =>
      match tps i with
      | none => some (.inr (.inl (cmdEntry ce)), .nop)
      | some false => some (.inr (.inr (.inl (cmdEntry cf))), .nop)
      | some true => some (.inr (.inr (.inr (.inl (cmdEntry ct)))), .nop)
  | .branch _ ce _ _, .inr (.inl q), tps =>
      match cmdStep ce q tps with
      | some (q', o) => some (.inr (.inl q'), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ cf _, .inr (.inr (.inl q)), tps =>
      match cmdStep cf q tps with
      | some (q', o) => some (.inr (.inr (.inl q')), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ _ ct, .inr (.inr (.inr (.inl q))), tps =>
      match cmdStep ct q tps with
      | some (q', o) => some (.inr (.inr (.inr (.inl q'))), o)
      | none => some (.inr (.inr (.inr (.inr ()))), .nop)
  | .branch _ _ _ _, .inr (.inr (.inr (.inr ()))), _ => none
  | .whileNE i body, .inl (), tps =>
      match tps i with
      | none => some (.inr (.inr ()), .nop)
      | some _ => some (.inr (.inl (cmdEntry body)), .nop)
  | .whileNE _ body, .inr (.inl q), tps =>
      match cmdStep body q tps with
      | some (q', o) => some (.inr (.inl q'), o)
      | none => some (.inl (), .nop)
  | .whileNE _ _, .inr (.inr ()), _ => none

def compileCmd {K : Nat} (c : Cmd K) : StackMachine (CmdState c) K where
  init := cmdEntry c
  step := cmdStep c

lemma cmdStep_exit {K : Nat} (c : Cmd K) (tps : Fin K → Option Bool) :
    cmdStep c (cmdExit c) tps = none := by
  induction c with
  | skip => rfl
  | op _ => rfl
  | seq c1 c2 _ ih2 => simp [cmdExit, cmdStep, ih2]
  | branch _ _ _ _ => rfl
  | whileNE _ _ => rfl

lemma SMReaches.map {Q1 Q2 : Type} {K : Nat}
    {sm1 : StackMachine Q1 K} {sm2 : StackMachine Q2 K}
    {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    (emb : Q1 → Q2)
    (hemb : ∀ q tps q' op, sm1.step q tps = some (q', op) → sm2.step (emb q) tps = some (emb q', op))
    {k : Nat} {q1 q2 : Q1} {s1 s2 : StackState K}
    (hr : SMReaches sm1 f costFn k q1 s1 q2 s2) :
    SMReaches sm2 f costFn k (emb q1) s1 (emb q2) s2 := by
  induction hr with
  | refl => exact SMReaches.refl _ _
  | step hs _ ih => exact SMReaches.step (hemb _ _ _ _ hs) ih

lemma compileCmd_sound {K : Nat} {f : Fin 2 → Bits → Bits} {costFn : Fin 2 → Nat → Nat}
    {c : Cmd K} {s1 s2 : StackState K} {k : Nat}
    (h : CmdRuns f costFn c s1 s2 k) :
    SMReaches (compileCmd c) f costFn k (cmdEntry c) s1 (cmdExit c) s2 := by
  induction h with
  | skip s => exact SMReaches.refl _ _
  | op o s =>
    have h1 := SMReaches.step (sm := compileCmd (.op o)) (f := f) (costFn := costFn)
      (by rfl : (compileCmd (.op o)).step false (tops s.stk) = some (true, o))
      (SMReaches.refl _ _)
    simpa [cmdEntry, cmdExit] using h1
  | @seq c1 c2 s1 s2 s3 k1 k2 _ _ ih1 ih2 =>
    have r1 : SMReaches (compileCmd (.seq c1 c2)) f costFn k1
        (.inl (cmdEntry c1)) s1 (.inl (cmdExit c1)) s2 :=
      ih1.map Sum.inl fun q tps q' op hs => by
        dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]; rfl
    have rMid : SMReaches (compileCmd (.seq c1 c2)) f costFn 1
        (.inl (cmdExit c1)) s2 (.inr (cmdEntry c2)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    have r2 : SMReaches (compileCmd (.seq c1 c2)) f costFn k2
        (.inr (cmdEntry c2)) s2 (.inr (cmdExit c2)) s3 :=
      ih2.map Sum.inr fun q tps q' op hs => by
        dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]; rfl
    exact (r1.trans rMid).trans r2
  | @branchEmpty i ce cf ct s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inl (cmdEntry ce))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inl q)) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inl (cmdExit ce))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @branchFalse i ce cf ct rest s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inr (.inl (cmdEntry cf)))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inr (Sum.inl q))) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inr (.inl (cmdExit cf)))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @branchTrue i ce cf ct rest s1 s2 k hi _ ih =>
    have r0 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inl ()) s1 (.inr (.inr (.inr (.inl (cmdEntry ct))))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hi]; rfl) (SMReaches.refl _ _)
    have r1 := ih.map (sm2 := compileCmd (.branch i ce cf ct)) (fun q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have r2 : SMReaches (compileCmd (.branch i ce cf ct)) f costFn 1
        (.inr (.inr (.inr (.inl (cmdExit ct))))) s2 (cmdExit (.branch i ce cf ct)) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, cmdExit]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact (r0.trans r1).trans r2
  | @whileEmpty i body s hi =>
    exact SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops, cmdEntry, cmdExit]; rw [hi]; rfl) (SMReaches.refl _ _)
  | @whileStep i body s1 s2 s3 k1 k2 hi _ _ ih1 ih2 =>
    obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hi
    have r0 : SMReaches (compileCmd (.whileNE i body)) f costFn 1
        (.inl ()) s1 (.inr (.inl (cmdEntry body))) s1 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep, tops]; rw [hb]; rfl) (SMReaches.refl _ _)
    have r1 := ih1.map (sm2 := compileCmd (.whileNE i body)) (fun q => Sum.inr (Sum.inl q)) fun q tps q' op hs => by
      dsimp only [compileCmd, cmdStep] at hs ⊢; rw [hs]
    have rBack : SMReaches (compileCmd (.whileNE i body)) f costFn 1
        (.inr (.inl (cmdExit body))) s2 (.inl ()) s2 :=
      SMReaches.step (op := .nop) (by dsimp only [compileCmd, cmdStep]; rw [cmdStep_exit]) (SMReaches.refl _ _)
    exact ((r0.trans r1).trans rBack).trans ih2

lemma Cmd.feasible_of_runs {K : Nat} (hK : 2 ≤ K) (c : Cmd K)
    (oracles : Fin 2 → Machine) (f : Fin 2 → Bits → Bits) (co do_ : Fin 2 → Nat)
    (horacles : ∀ o x, runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x))
    (P : Bits → Bits) (C D : Nat)
    (hP : ∀ x : Bits, ∃ k ≤ budget C D x.length, ∃ stEnd,
      CmdRuns f (callCost oracles co do_) c (initStackState K hK x) stEnd k ∧
      stEnd.emitted = P x) :
    feasible P := by
  letI : Fintype (CmdState c) := cmdStateFintype c
  letI : DecidableEq (CmdState c) := cmdStateDecEq c
  refine compileSM_feasible hK oracles (compileCmd c) f co do_ horacles P C D fun x => ?_
  obtain ⟨k, hk, stEnd, hruns, hout⟩ := hP x
  exact ⟨k, hk, cmdExit c, stEnd, compileCmd_sound hruns, cmdStep_exit c _, hout⟩

-- ============================================================
-- LAYER 3: Cmd Macros and Hoare-Style Frame Specifications
-- ============================================================

def CmdExec {K : Nat} (f : Fin 2 → Bits → Bits) (costFn : Fin 2 → Nat → Nat)
    (c : Cmd K) (s1 s2 : StackState K) (bound : Nat) : Prop :=
  ∃ k ≤ bound, CmdRuns f costFn c s1 s2 k

lemma CmdExec.mono {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {c : Cmd K} {s1 s2 : StackState K} {b1 b2 : Nat}
    (h : CmdExec f cf c s1 s2 b1) (hle : b1 ≤ b2) : CmdExec f cf c s1 s2 b2 :=
  let ⟨k, hk, hr⟩ := h; ⟨k, hk.trans hle, hr⟩

lemma CmdExec.skip {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    (s : StackState K) : CmdExec f cf .skip s s 0 :=
  ⟨0, le_rfl, CmdRuns.skip s⟩

lemma CmdExec.op {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    (o : StackOp K) (s : StackState K) :
    CmdExec f cf (.op o) s (applyStackOp f o s) (stackOpCost cf o s) :=
  ⟨stackOpCost cf o s, le_rfl, CmdRuns.op o s⟩

lemma CmdExec.seq {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {c1 c2 : Cmd K} {s1 s2 s3 : StackState K} {b1 b2 : Nat}
    (h1 : CmdExec f cf c1 s1 s2 b1) (h2 : CmdExec f cf c2 s2 s3 b2) :
    CmdExec f cf (.seq c1 c2) s1 s3 (b1 + 1 + b2) := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  exact ⟨k1 + 1 + k2, by omega, CmdRuns.seq hr1 hr2⟩

lemma CmdExec.branchEmpty {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = []) (h : CmdExec f cf ce s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchEmpty hi hr⟩

lemma CmdExec.branchFalse {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = false :: rest) (h : CmdExec f cf cf' s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchFalse hi hr⟩

lemma CmdExec.branchTrue {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {ce cf' ct : Cmd K} {rest : Bits} {s1 s2 : StackState K} {b : Nat}
    (hi : s1.stk i = true :: rest) (h : CmdExec f cf ct s1 s2 b) :
    CmdExec f cf (.branch i ce cf' ct) s1 s2 (b + 2) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨1 + k + 1, by omega, CmdRuns.branchTrue hi hr⟩

lemma CmdExec.whileEmpty {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s : StackState K} (hi : s.stk i = []) :
    CmdExec f cf (.whileNE i body) s s 1 :=
  ⟨1, le_rfl, CmdRuns.whileEmpty hi⟩

lemma CmdExec.whileStep {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s1 s2 s3 : StackState K} {b1 b2 : Nat}
    (hi : s1.stk i ≠ []) (h1 : CmdExec f cf body s1 s2 b1)
    (h2 : CmdExec f cf (.whileNE i body) s2 s3 b2) :
    CmdExec f cf (.whileNE i body) s1 s3 (b1 + b2 + 2) := by
  obtain ⟨k1, hk1, hr1⟩ := h1
  obtain ⟨k2, hk2, hr2⟩ := h2
  exact ⟨1 + k1 + 1 + k2, by omega, CmdRuns.whileStep hi hr1 hr2⟩

-- Macro definitions
def cSeqs {K : Nat} : List (Cmd K) → Cmd K
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (cSeqs cs)

def cPush {K : Nat} (i : Fin K) (b : Bool) : Cmd K := .op (.push i b)
def cPop {K : Nat} (i : Fin K) : Cmd K := .op (.pop i)
def cEmit {K : Nat} (b : Bool) : Cmd K := .op (.emit b)
def cCall {K : Nat} (o : Fin 2) (inp out : Fin K) : Cmd K := .op (.call o inp out)

def cClear {K : Nat} (i : Fin K) : Cmd K := .whileNE i (cPop i)

def cIfFlag {K : Nat} (fl : Fin K) (body : Cmd K) : Cmd K :=
  .branch fl .skip .skip body

def cRevMove {K : Nat} (src dst : Fin K) : Cmd K :=
  .whileNE src (.branch src .skip
    (.seq (cPop src) (cPush dst false))
    (.seq (cPop src) (cPush dst true)))

def cCopyRev {K : Nat} (src dst tmp : Fin K) : Cmd K :=
  .seq
    (.whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush dst false, cPush tmp false])
      (cSeqs [cPop src, cPush dst true, cPush tmp true])))
    (cRevMove tmp src)

def cPrependCopy {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  .seq (cCopyRev src t1 t2) (cRevMove t1 dst)

def cCopyTo {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  .seq (cClear dst) (cPrependCopy src dst t1 t2)

def cEmitStack {K : Nat} (src : Fin K) : Cmd K :=
  .whileNE src (.branch src .skip
    (.seq (cPop src) (cEmit false))
    (.seq (cPop src) (cEmit true)))

def cPrependPack {K : Nat} (src dst t1 t2 : Fin K) : Cmd K :=
  cSeqs [
    cPrependCopy src dst t1 t2,
    cPush dst false,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cPush dst true])
      (cSeqs [cPop src, cPush t1 true, cPush dst true])),
    cRevMove t1 src
  ]

def cCheckAllOnes {K : Nat} (src flag t1 : Fin K) : Cmd K :=
  cSeqs [
    cClear flag, cPush flag true, cClear t1,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cClear flag])
      (cSeqs [cPop src, cPush t1 true])),
    cRevMove t1 src
  ]

def cEqStacks {K : Nat} (s1 s2 flag t1 t2 lf : Fin K) : Cmd K :=
  cSeqs [
    cClear flag, cPush flag true, cClear t1, cClear t2, cClear lf, cPush lf true,
    .whileNE lf (.branch s1
      (.branch s2 (cClear lf) (.seq (cClear flag) (cClear lf)) (.seq (cClear flag) (cClear lf)))
      (.branch s2 (.seq (cClear flag) (cClear lf))
        (cSeqs [cPop s1, cPop s2, cPush t1 false, cPush t2 false])
        (.seq (cClear flag) (cClear lf)))
      (.branch s2 (.seq (cClear flag) (cClear lf))
        (.seq (cClear flag) (cClear lf))
        (cSeqs [cPop s1, cPop s2, cPush t1 true, cPush t2 true]))),
    cRevMove t1 s1,
    cRevMove t2 s2
  ]

def cUnpackOne {K : Nat} (src dst flag t1 t2 lf : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear flag, cClear t1, cClear t2, cClear lf, cPush lf true,
    .whileNE lf (.branch src (cClear lf) (cClear lf) (.seq (cPop src) (cPush t1 true))),
    .branch src
      (cClear t1)
      (cSeqs [
        cPop src, cPush flag true,
        .whileNE t1 (.seq (cPop t1) (.branch src
          (.seq (cClear flag) (cClear t1))
          (.seq (cPop src) (cPush t2 false))
          (.seq (cPop src) (cPush t2 true)))),
        .branch flag (cClear t2) (cClear t2) (cRevMove t2 dst)
      ])
      (cClear t1)
  ]

def cPowLoop {K : Nat} (base acc dst t1 t2 : Fin K) : Nat → Cmd K
  | 0 => .skip
  | e + 1 => cSeqs [
      cPowLoop base acc dst t1 t2 e,
      .whileNE acc (.seq (cPop acc) (cPrependCopy base dst t1 t2)),
      cRevMove dst acc
    ]

def cRepeatCopy {K : Nat} (src dst t1 t2 : Fin K) : Nat → Cmd K
  | 0 => .skip
  | c + 1 => .seq (cRepeatCopy src dst t1 t2 c) (cPrependCopy src dst t1 t2)

def cComputeBudget {K : Nat} (coeff exp : Nat) (src dst base acc t1 t2 : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear base, cClear acc, cClear t1, cClear t2,
    .whileNE src (.branch src .skip
      (cSeqs [cPop src, cPush t1 false, cPush base true])
      (cSeqs [cPop src, cPush t1 true, cPush base true])),
    cRevMove t1 src,
    cPush base true,
    cPush acc true,
    cPowLoop base acc dst t1 t2 exp,
    cRepeatCopy acc dst t1 t2 coeff,
    cClear base, cClear acc
  ]

def cTakePrefix {K : Nat} (src cnt dst flag t1 : Fin K) : Cmd K :=
  cSeqs [
    cClear dst, cClear flag, cPush flag true, cClear t1,
    .whileNE cnt (.seq (cPop cnt) (.branch src
      (.seq (cClear flag) (cClear cnt))
      (.seq (cPop src) (cPush t1 false))
      (.seq (cPop src) (cPush t1 true)))),
    .branch flag (cClear t1) (cClear t1) (cRevMove t1 dst)
  ]

def cCallFwd {K : Nat} (o : Fin 2) (inp out t1 : Fin K) : Cmd K :=
  cSeqs [cClear out, cClear t1, cCall o inp t1, cRevMove t1 out]

-- Pure specs for unpackOne
def splitOnes : Bits → Nat × Bits
  | true :: rest => let p := splitOnes rest; (p.1 + 1, p.2)
  | bs => (0, bs)

def unpackOneSpec (bs : Bits) : Option (Bits × Bits) :=
  let (len, rest) := splitOnes bs
  match rest with
  | false :: tail =>
      if len ≤ tail.length then some (tail.take len, tail.drop len) else none
  | _ => none

lemma splitOnes_length (bs : Bits) :
    (splitOnes bs).1 + (splitOnes bs).2.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [splitOnes]
    · simp [splitOnes]; omega

lemma splitOnes_ones_false (n : Nat) (rest : Bits) :
    splitOnes (ones n ++ false :: rest) = (n, false :: rest) := by
  induction n with
  | zero => simp [ones, splitOnes]
  | succ n ih =>
    have h1 : ones (n + 1) ++ false :: rest = true :: (ones n ++ false :: rest) := by
      simp [ones, List.replicate_succ]
    rw [h1, splitOnes, ih]

lemma unpackOneSpec_pack_cons (w : Bits) (rest : Bits) :
    unpackOneSpec (pack [w] ++ rest) = some (w, rest) := by
  have hp : pack [w] ++ rest = ones w.length ++ false :: (w ++ rest) := by
    simp [pack, List.append_assoc]
  rw [hp, unpackOneSpec, splitOnes_ones_false]
  simp

lemma unpackOneSpec_pack_append (w : Bits) (ws : List Bits) :
    unpackOneSpec (pack (w :: ws)) = some (w, pack ws) := by
  have hp : pack (w :: ws) = pack [w] ++ pack ws := by simp [pack]
  rw [hp]
  exact unpackOneSpec_pack_cons w (pack ws)

lemma unpackOneSpec_some_length {bs w rest : Bits} (h : unpackOneSpec bs = some (w, rest)) :
    2 * w.length + 1 + rest.length = bs.length := by
  unfold unpackOneSpec at h
  have hlen := splitOnes_length bs
  rcases hsp : splitOnes bs with ⟨n, r⟩
  rw [hsp] at h hlen
  cases r with
  | nil => simp at h
  | cons b tail =>
    cases b with
    | true => simp at h
    | false =>
      simp only [List.length_cons] at hlen
      simp only at h
      split_ifs at h with hle
      injection h with hpair
      injection hpair with hw hr
      subst hw hr
      simp [List.length_take, List.length_drop]; omega

-- ============================================================
-- Macro Hoare specifications (all polymorphic in K, f, cf)
-- ============================================================

section MacroSpecs

variable {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}

lemma cClear_exec (i : Fin K) (s : StackState K) :
    ∃ s', CmdExec f cf (cClear i) s s' (3 * (s.stk i).length + 1) ∧
      s'.emitted = s.emitted ∧
      s'.stk i = [] ∧
      (∀ idx, idx ≠ i → s'.stk idx = s.stk idx) := by
  set w := s.stk i with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, rfl, hw.symm, fun _ _ => rfl⟩
  | cons b rest ih =>
    have hne : s.stk i ≠ [] := by rw [← hw]; simp
    have hstep := CmdExec.op (f := f) (cf := cf) (.pop i) s
    set s1 := applyStackOp f (.pop i) s
    have hs1i : s1.stk i = rest := by simp [s1, applyStackOp, ← hw]
    obtain ⟨s', hex, hem, hsi, hfr⟩ := ih s1 hs1i.symm
    refine ⟨s', (CmdExec.whileStep hne hstep hex).mono (by simp [stackOpCost]; omega),
      hem, hsi, fun idx hidx => ?_⟩
    rw [hfr idx hidx]
    simp [s1, applyStackOp, hidx]

lemma cRevMove_exec {src dst : Fin K} (hne : src ≠ dst) (s : StackState K) :
    ∃ s', CmdExec f cf (cRevMove src dst) s s' (10 * (s.stk src).length + 1) ∧
      s'.emitted = s.emitted ∧
      s'.stk src = [] ∧
      s'.stk dst = (s.stk src).reverse ++ s.stk dst ∧
      (∀ idx, idx ≠ src → idx ≠ dst → s'.stk idx = s.stk idx) := by
  set w := s.stk src with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, rfl, hw.symm, by simp [← hw], fun _ _ _ => rfl⟩
  | cons b rest ih =>
    have hnes : s.stk src ≠ [] := by rw [← hw]; simp
    have hbody : CmdExec f cf (.branch src .skip
        (.seq (cPop src) (cPush dst false))
        (.seq (cPop src) (cPush dst true))) s
        { s with stk := Function.update (Function.update s.stk src rest) dst (b :: s.stk dst) } 6 := by
      cases b
      · have h1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.push dst false) _)
        have heq : applyStackOp f (.push dst false) (applyStackOp f (.pop src) s) =
            { s with stk := Function.update (Function.update s.stk src rest) dst (false :: s.stk dst) } := by
          simp [applyStackOp, ← hw, Function.update_of_ne hne.symm]
        rw [heq] at h1
        exact (CmdExec.branchFalse hw.symm h1).mono (by simp [stackOpCost])
      · have h1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.push dst true) _)
        have heq : applyStackOp f (.push dst true) (applyStackOp f (.pop src) s) =
            { s with stk := Function.update (Function.update s.stk src rest) dst (true :: s.stk dst) } := by
          simp [applyStackOp, ← hw, Function.update_of_ne hne.symm]
        rw [heq] at h1
        exact (CmdExec.branchTrue hw.symm h1).mono (by simp [stackOpCost])
    set s1 : StackState K := { s with stk := Function.update (Function.update s.stk src rest) dst (b :: s.stk dst) }
    have hs1src : s1.stk src = rest := by simp [s1, hne]
    obtain ⟨s', hex, hem, hss, hsd, hfr⟩ := ih s1 hs1src.symm
    refine ⟨s', (CmdExec.whileStep hnes hbody hex).mono (by simp; omega), hem, hss, ?_, ?_⟩
    · rw [hsd]; simp [s1]
    · intro idx h1 h2; rw [hfr idx h1 h2]; simp [s1, h1, h2]

lemma cCopyRev_exec {src dst tmp : Fin K}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (s : StackState K) (htmp : s.stk tmp = []) :
    ∃ s', CmdExec f cf (cCopyRev src dst tmp) s s' (25 * (s.stk src).length + 5) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = (s.stk src).reverse ++ s.stk dst ∧
      s'.stk tmp = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ tmp → s'.stk idx = s.stk idx) := by
  -- First prove the loop moves src reversed into both dst and tmp
  have hloop : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st1, CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush dst false, cPush tmp false])
        (cSeqs [cPop src, cPush dst true, cPush tmp true]))) st st1 (13 * w.length + 1) ∧
        st1.emitted = st.emitted ∧
        st1.stk src = [] ∧
        st1.stk dst = w.reverse ++ st.stk dst ∧
        st1.stk tmp = w.reverse ++ st.stk tmp ∧
        (∀ idx, idx ≠ src → idx ≠ dst → idx ≠ tmp → st1.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hst
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp, fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st hst
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      set st1 : StackState K :=
        { st with stk := Function.update (Function.update (Function.update st.stk src rest)
            dst (b :: st.stk dst)) tmp (b :: st.stk tmp) }
      have hbody : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush dst false, cPush tmp false])
          (cSeqs [cPop src, cPush dst true, cPush tmp true])) st st1 10 := by
        cases b
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push dst false) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push tmp false) _))
          have heq : applyStackOp f (.push tmp false)
              (applyStackOp f (.push dst false) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
              Function.update_of_ne h3.symm]
          rw [heq] at e1
          exact (CmdExec.branchFalse hst e1).mono (by simp [stackOpCost])
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push dst true) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push tmp true) _))
          have heq : applyStackOp f (.push tmp true)
              (applyStackOp f (.push dst true) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
              Function.update_of_ne h3.symm]
          rw [heq] at e1
          exact (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
      have hst1s : st1.stk src = rest := by simp [st1, h1, h2]
      obtain ⟨st2, hex2, hem2, hs2, hd2, ht2, hfr2⟩ := ih st1 hst1s
      refine ⟨st2, (CmdExec.whileStep hne hbody hex2).mono (by simp; omega), hem2, hs2, ?_, ?_, ?_⟩
      · rw [hd2]; simp [st1, h3]
      · rw [ht2]; simp [st1]
      · intro idx i1 i2 i3; rw [hfr2 idx i1 i2 i3]; simp [st1, i1, i2, i3]
  obtain ⟨s1, hex1, hem1, hs1s, hs1d, hs1t, hfr1⟩ := hloop (s.stk src) s rfl
  obtain ⟨s2, hex2, hem2, hs2t, hs2s, hfr2⟩ := cRevMove_exec (f := f) (cf := cf) h2.symm s1
  have hlen1 : (s1.stk tmp).length = (s.stk src).length := by rw [hs1t, htmp]; simp
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hlen1]; omega), hem2.trans hem1, ?_, hs2t, ?_⟩
  · rw [hfr2 dst h3 h1.symm, hs1d]
  · intro idx id1 id2
    by_cases his : idx = src
    · subst his; rw [hs2s, hs1t, htmp, hs1s]; simp
    · rw [hfr2 idx id2 his, hfr1 idx his id1 id2]

lemma cPrependCopy_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cPrependCopy src dst t1 t2) s s' (40 * (s.stk src).length + 10) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = s.stk src ++ s.stk dst ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1t1, hs1t2, hfr1⟩ := cCopyRev_exec (f := f) (cf := cf) h13 h14 h34 s ht2
  obtain ⟨s2, hex2, hem2, hs2t1, hs2d, hfr2⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm s1
  have hlen : (s1.stk t1).length = (s.stk src).length := by rw [hs1t1, ht1]; simp
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hlen]; omega), hem2.trans hem1, ?_, hs2t1, ?_, ?_⟩
  · rw [hs2d, hs1t1, ht1, hfr1 dst h23 h24]; simp
  · rw [hfr2 t2 h34.symm h24.symm, hs1t2]
  · intro idx i1 i2 i3
    rw [hfr2 idx i2 i1, hfr1 idx i2 i3]

lemma cCopyTo_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cCopyTo src dst t1 t2) s s' (3 * (s.stk dst).length + 40 * (s.stk src).length + 15) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = s.stk src ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1d, hfr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨s2, hex2, hem2, hs2d, hs2t1, hs2t2, hfr2⟩ := cPrependCopy_exec (f := f) (cf := cf)
    h12 h13 h14 h23 h24 h34 s1 (by rw [hfr1 t1 h23.symm, ht1]) (by rw [hfr1 t2 h24.symm, ht2])
  have hs1s : s1.stk src = s.stk src := hfr1 src h12
  refine ⟨s2, (hex1.seq hex2).mono (by rw [hs1s]; omega), hem2.trans hem1, ?_, hs2t1, hs2t2, ?_⟩
  · rw [hs2d, hs1s, hs1d]; simp
  · intro idx i1 i2 i3; rw [hfr2 idx i1 i2 i3, hfr1 idx i1]

lemma cEmitStack_exec (src : Fin K) (s : StackState K) :
    ∃ s', CmdExec f cf (cEmitStack src) s s' (10 * (s.stk src).length + 1) ∧
      s'.emitted = s.emitted ++ s.stk src ∧
      s'.stk src = [] ∧
      (∀ idx, idx ≠ src → s'.stk idx = s.stk idx) := by
  set w := s.stk src with hw
  clear_value w
  induction w generalizing s with
  | nil =>
    exact ⟨s, CmdExec.whileEmpty hw.symm, by simp [← hw], hw.symm, fun _ _ => rfl⟩
  | cons b rest ih =>
    have hnes : s.stk src ≠ [] := by rw [← hw]; simp
    set s1 : StackState K := { stk := Function.update s.stk src rest, emitted := s.emitted ++ [b] }
    have hbody : CmdExec f cf (.branch src .skip
        (.seq (cPop src) (cEmit false)) (.seq (cPop src) (cEmit true))) s s1 5 := by
      cases b
      · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.emit false) _)
        have heq : applyStackOp f (.emit false) (applyStackOp f (.pop src) s) = s1 := by
          simp [s1, applyStackOp, ← hw]
        rw [heq] at e1
        exact (CmdExec.branchFalse hw.symm e1).mono (by simp [stackOpCost])
      · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) s).seq
          (CmdExec.op (f := f) (cf := cf) (.emit true) _)
        have heq : applyStackOp f (.emit true) (applyStackOp f (.pop src) s) = s1 := by
          simp [s1, applyStackOp, ← hw]
        rw [heq] at e1
        exact (CmdExec.branchTrue hw.symm e1).mono (by simp [stackOpCost])
    have hs1s : s1.stk src = rest := by simp [s1]
    obtain ⟨s', hex, hem, hss, hfr⟩ := ih s1 hs1s.symm
    refine ⟨s', (CmdExec.whileStep hnes hbody hex).mono (by simp; omega), ?_, hss, ?_⟩
    · rw [hem]; simp [s1, ← hw]
    · intro idx hidx; rw [hfr idx hidx]; simp [s1, hidx]

lemma cPrependPack_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (s : StackState K) (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = []) :
    ∃ s', CmdExec f cf (cPrependPack src dst t1 t2) s s' (70 * (s.stk src).length + 25) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = pack [s.stk src] ++ s.stk dst ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  -- Step 1: prependCopy src dst t1 t2
  obtain ⟨s1, hex1, hem1, hs1d, hs1t1, hs1t2, hfr1⟩ :=
    cPrependCopy_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2
  -- Step 2: push dst false
  have hex2 := CmdExec.op (f := f) (cf := cf) (.push dst false) s1
  set s2 := applyStackOp f (.push dst false) s1
  -- Step 3: while loop pushing src.length trues onto dst and moving src reversed to t1
  have hloop : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st1, CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cPush dst true])
        (cSeqs [cPop src, cPush t1 true, cPush dst true]))) st st1 (13 * w.length + 1) ∧
        st1.emitted = st.emitted ∧
        st1.stk src = [] ∧
        st1.stk t1 = w.reverse ++ st.stk t1 ∧
        st1.stk dst = ones w.length ++ st.stk dst ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ dst → st1.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hst
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp [ones], fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st hst
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      set st1 : StackState K :=
        { st with stk := Function.update (Function.update (Function.update st.stk src rest)
            t1 (b :: st.stk t1)) dst (true :: st.stk dst) }
      have hbody : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush t1 false, cPush dst true])
          (cSeqs [cPop src, cPush t1 true, cPush dst true])) st st1 10 := by
        cases b
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push t1 false) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push dst true) _))
          have heq : applyStackOp f (.push dst true)
              (applyStackOp f (.push t1 false) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h13.symm, Function.update_of_ne h12.symm,
              Function.update_of_ne h23]
          rw [heq] at e1
          exact (CmdExec.branchFalse hst e1).mono (by simp [stackOpCost])
        · have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
            ((CmdExec.op (f := f) (cf := cf) (.push t1 true) _).seq
              (CmdExec.op (f := f) (cf := cf) (.push dst true) _))
          have heq : applyStackOp f (.push dst true)
              (applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)) = st1 := by
            simp [st1, applyStackOp, hst, Function.update_of_ne h13.symm, Function.update_of_ne h12.symm,
              Function.update_of_ne h23]
          rw [heq] at e1
          exact (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
      have hst1s : st1.stk src = rest := by simp [st1, h13, h12]
      obtain ⟨st2, hex, hem, hs2, ht2', hd2, hfr⟩ := ih st1 hst1s
      refine ⟨st2, (CmdExec.whileStep hne hbody hex).mono (by simp; omega), hem, hs2, ?_, ?_, ?_⟩
      · rw [ht2']; simp [st1, h23.symm]
      · rw [hd2]; simp only [st1, Function.update_self, ones, List.length_cons, List.replicate_succ, List.cons_append]
        rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · intro idx i1 i2 i3; rw [hfr idx i1 i2 i3]; simp [st1, i1, i2, i3]
  have hs2s : s2.stk src = s.stk src := by simp [s2, applyStackOp, h12, hfr1 src h12 h13 h14]
  have hs2t1 : s2.stk t1 = [] := by simp [s2, applyStackOp, h23.symm, hs1t1]
  have hs2d : s2.stk dst = false :: (s.stk src ++ s.stk dst) := by simp [s2, applyStackOp, hs1d]
  obtain ⟨s3, hex3, hem3, hs3s, hs3t1, hs3d, hfr3⟩ := hloop (s.stk src) s2 hs2s
  -- Step 4: revMove t1 src
  obtain ⟨s4, hex4, hem4, hs4t1, hs4s, hfr4⟩ := cRevMove_exec (f := f) (cf := cf) h13.symm s3
  have hlen3 : (s3.stk t1).length = (s.stk src).length := by rw [hs3t1, hs2t1]; simp
  refine ⟨s4, (hex1.seq (hex2.seq (hex3.seq hex4))).mono (by rw [hlen3]; simp [stackOpCost]; omega),
    by simp [hem4, hem3, s2, applyStackOp, hem1], ?_, hs4t1, ?_, ?_⟩
  · rw [hfr4 dst h23 h12.symm, hs3d, hs2d]
    simp [pack, List.append_assoc]
  · rw [hfr4 t2 h34.symm h14.symm, hfr3 t2 h14.symm h34.symm h24.symm]
    simp [s2, applyStackOp, h24.symm, hs1t2]
  · intro idx i1 i2 i3
    by_cases his : idx = src
    · subst his; rw [hs4s, hs3t1, hs2t1, hs3s]; simp
    · rw [hfr4 idx i2 his, hfr3 idx his i2 i1]
      simp [s2, applyStackOp, i1, hfr1 idx i1 i2 i3]

lemma cCheckAllOnes_exec {src flag t1 : Fin K}
    (h12 : src ≠ flag) (h13 : src ≠ t1) (h23 : flag ≠ t1) (s : StackState K) :
    ∃ s', CmdExec f cf (cCheckAllOnes src flag t1) s s'
        (30 * (s.stk src).length + 3 * (s.stk flag).length + 3 * (s.stk t1).length + 25) ∧
      s'.emitted = s.emitted ∧
      s'.stk flag = (if s.stk src = ones (s.stk src).length then [true] else []) ∧
      s'.stk t1 = [] ∧
      (∀ idx, idx ≠ flag → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨s1, hex1, hem1, hs1f, hfr1⟩ := cClear_exec (f := f) (cf := cf) flag s
  have hex2 := CmdExec.op (f := f) (cf := cf) (.push flag true) s1
  set s2 := applyStackOp f (.push flag true) s1
  obtain ⟨s3, hex3, hem3, hs3t1, hfr3⟩ := cClear_exec (f := f) (cf := cf) t1 s2
  -- Loop over src
  have hloop : ∀ (w : Bits) (st : StackState K) (ok : Bool),
      st.stk src = w → st.stk flag = (if ok then [true] else []) →
      ∃ st', CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cClear flag])
        (cSeqs [cPop src, cPush t1 true]))) st st' (15 * w.length + 1) ∧
        st'.emitted = st.emitted ∧
        st'.stk src = [] ∧
        st'.stk t1 = w.reverse ++ st.stk t1 ∧
        st'.stk flag = (if ok && decide (w = ones w.length) then [true] else []) ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ flag → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st ok hst hfl
      exact ⟨st, CmdExec.whileEmpty hst, rfl, hst, by simp, by simp [hfl, ones], fun _ _ _ _ => rfl⟩
    | cons b rest ih =>
      intro st ok hst hfl
      have hne : st.stk src ≠ [] := by rw [hst]; simp
      cases b with
      | false =>
        have e1 := CmdExec.op (f := f) (cf := cf) (.pop src) st
        set st1 := applyStackOp f (.pop src) st
        have e2 := CmdExec.op (f := f) (cf := cf) (.push t1 false) st1
        set st2 := applyStackOp f (.push t1 false) st1
        obtain ⟨st3, e3, hem3', hst3f, hfr3'⟩ := cClear_exec (f := f) (cf := cf) flag st2
        have hfl2 : (st2.stk flag).length ≤ 1 := by
          simp only [st2, st1, applyStackOp, Function.update_of_ne h23, Function.update_of_ne h12.symm, hfl]
          cases ok <;> simp
        have hbody : CmdExec f cf (.branch src .skip
            (cSeqs [cPop src, cPush t1 false, cClear flag])
            (cSeqs [cPop src, cPush t1 true])) st st3 11 :=
          (CmdExec.branchFalse hst (e1.seq (e2.seq e3))).mono (by simp [stackOpCost]; omega)
        have hst3s : st3.stk src = rest := by
          rw [hfr3' src h12]; simp [st2, st1, applyStackOp, h13, hst]
        obtain ⟨st', hex', hem', hs', ht', hf', hfr'⟩ := ih st3 false hst3s (by simp [hst3f])
        refine ⟨st', (CmdExec.whileStep hne hbody hex').mono (by simp; omega),
          by simp [hem', hem3', st2, st1, applyStackOp], hs', ?_, ?_, ?_⟩
        · rw [ht', hfr3' t1 h23.symm]; simp [st2, st1, applyStackOp, h13.symm]
        · rw [hf']; simp [ones, List.replicate_succ]
        · intro idx i1 i2 i3; rw [hfr' idx i1 i2 i3, hfr3' idx i3]; simp [st2, st1, applyStackOp, i1, i2]
      | true =>
        have e1 := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          (CmdExec.op (f := f) (cf := cf) (.push t1 true) _)
        set st2 := applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)
        have hbody : CmdExec f cf (.branch src .skip
            (cSeqs [cPop src, cPush t1 false, cClear flag])
            (cSeqs [cPop src, cPush t1 true])) st st2 6 :=
          (CmdExec.branchTrue hst e1).mono (by simp [stackOpCost])
        have hst2s : st2.stk src = rest := by simp [st2, applyStackOp, h13, hst]
        have hst2f : st2.stk flag = if ok then [true] else [] := by
          simp [st2, applyStackOp, h23, h12.symm, hfl]
        obtain ⟨st', hex', hem', hs', ht', hf', hfr'⟩ := ih st2 ok hst2s hst2f
        refine ⟨st', (CmdExec.whileStep hne hbody hex').mono (by simp; omega),
          by simp [hem', st2, applyStackOp], hs', ?_, ?_, ?_⟩
        · rw [ht']; simp [st2, applyStackOp, h13.symm]
        · rw [hf']
          have hiff : (true :: rest = ones (rest.length + 1)) ↔ (rest = ones rest.length) := by
            simp [ones, List.replicate_succ]
          simp [hiff]
        · intro idx i1 i2 i3; rw [hfr' idx i1 i2 i3]; simp [st2, applyStackOp, i1, i2]
  have hs3s : s3.stk src = s.stk src := by
    rw [hfr3 src h13]; simp [s2, applyStackOp, h12, hfr1 src h12]
  have hs3f : s3.stk flag = [true] := by
    rw [hfr3 flag h23]; simp [s2, applyStackOp, hs1f]
  have hs2t1_len : (s2.stk t1).length = (s.stk t1).length := by
    simp [s2, applyStackOp, h23.symm, hfr1 t1 h23.symm]
  obtain ⟨s4, hex4, hem4, hs4s, hs4t1, hs4f, hfr4⟩ := hloop (s.stk src) s3 true hs3s (by simpa using hs3f)
  obtain ⟨s5, hex5, hem5, hs5t1, hs5s, hfr5⟩ := cRevMove_exec (f := f) (cf := cf) h13.symm s4
  have hlen4 : (s4.stk t1).length = (s.stk src).length := by rw [hs4t1, hs3t1]; simp
  refine ⟨s5, (hex1.seq (hex2.seq (hex3.seq (hex4.seq hex5)))).mono
    (by rw [hs2t1_len, hlen4]; simp [stackOpCost]; omega),
    by simp [hem5, hem4, hem3, s2, applyStackOp, hem1], ?_, hs5t1, ?_⟩
  · rw [hfr5 flag h23 h12.symm, hs4f]; simp
  · intro idx i1 i2
    by_cases his : idx = src
    · subst his; rw [hs5s, hs4t1, hs3t1, hs4s]; simp
    · rw [hfr5 idx i2 his, hfr4 idx his i2 i1, hfr3 idx i2]
      simp [s2, applyStackOp, i1, hfr1 idx i1]

lemma cEqStacks_exec {s1 s2 flag t1 t2 lf : Fin K}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ flag) (h14 : s1 ≠ t1) (h15 : s1 ≠ t2) (h16 : s1 ≠ lf)
    (h23 : s2 ≠ flag) (h24 : s2 ≠ t1) (h25 : s2 ≠ t2) (h26 : s2 ≠ lf)
    (h34 : flag ≠ t1) (h35 : flag ≠ t2) (h36 : flag ≠ lf)
    (h45 : t1 ≠ t2) (h46 : t1 ≠ lf) (h56 : t2 ≠ lf)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cEqStacks s1 s2 flag t1 t2 lf) s s'
        (40 * ((s.stk s1).length + (s.stk s2).length) +
          3 * ((s.stk flag).length + (s.stk t1).length + (s.stk t2).length + (s.stk lf).length) + 45) ∧
      s'.emitted = s.emitted ∧
      s'.stk flag = (if s.stk s1 = s.stk s2 then [true] else []) ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧ s'.stk lf = [] ∧
      (∀ idx, idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1f, fr1⟩ := cClear_exec (f := f) (cf := cf) flag s
  have e2 := CmdExec.op (f := f) (cf := cf) (.push flag true) st1
  set st2 := applyStackOp f (.push flag true) st1
  obtain ⟨st3, e3, em3, h3t1, fr3⟩ := cClear_exec (f := f) (cf := cf) t1 st2
  obtain ⟨st4, e4, em4, h4t2, fr4⟩ := cClear_exec (f := f) (cf := cf) t2 st3
  obtain ⟨st5, e5, em5, h5lf, fr5⟩ := cClear_exec (f := f) (cf := cf) lf st4
  have e6 := CmdExec.op (f := f) (cf := cf) (.push lf true) st5
  set st6 := applyStackOp f (.push lf true) st5
  -- Main comparison loop
  let eqBody : Cmd K := .branch s1
    (.branch s2 (cClear lf) (.seq (cClear flag) (cClear lf)) (.seq (cClear flag) (cClear lf)))
    (.branch s2 (.seq (cClear flag) (cClear lf))
      (cSeqs [cPop s1, cPop s2, cPush t1 false, cPush t2 false])
      (.seq (cClear flag) (cClear lf)))
    (.branch s2 (.seq (cClear flag) (cClear lf))
      (.seq (cClear flag) (cClear lf))
      (cSeqs [cPop s1, cPop s2, cPush t1 true, cPush t2 true]))
  have hloop : ∀ (w1 w2 : Bits) (st : StackState K),
      st.stk s1 = w1 → st.stk s2 = w2 → st.stk flag = [true] → st.stk lf = [true] →
      ∃ st', CmdExec f cf (.whileNE lf eqBody) st st'
          (18 * (w1.length + w2.length) + 18) ∧
        st'.emitted = st.emitted ∧
        st'.stk lf = [] ∧
        st'.stk flag = (if w1 = w2 then [true] else []) ∧
        (st'.stk t1).reverse ++ st'.stk s1 = (st.stk t1).reverse ++ w1 ∧
        (st'.stk t2).reverse ++ st'.stk s2 = (st.stk t2).reverse ++ w2 ∧
        (st'.stk t1).length ≤ (st.stk t1).length + w1.length ∧
        (st'.stk t2).length ≤ (st.stk t2).length + w2.length ∧
        (∀ idx, idx ≠ s1 → idx ≠ s2 → idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → st'.stk idx = st.stk idx) := by
    intro w1
    induction w1 with
    | nil =>
      intro w2 st hw1 hw2 hfl hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases w2 with
      | nil =>
        obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
        refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchEmpty hw1 (CmdExec.branchEmpty hw2 ea))
          (CmdExec.whileEmpty ha_lf)).mono
          (by rw [hlf]; simp), ema, ha_lf,
          by rw [fra flag h36, hfl]; simp, by rw [fra t1 h46, fra s1 h16, hw1],
          by rw [fra t2 h56, fra s2 h26, hw2], by rw [fra t1 h46]; simp, by rw [fra t2 h56]; simp,
          fun idx _ _ _ _ _ i6 => fra idx i6⟩
      | cons b2 r2 =>
        obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
        obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
        have hbody : CmdExec f cf eqBody st stb 15 := by
          cases b2
          · exact (CmdExec.branchEmpty hw1 (CmdExec.branchFalse hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
          · exact (CmdExec.branchEmpty hw1 (CmdExec.branchTrue hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
        refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
          by rw [frb flag h36, ha_fl]; simp,
          by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
          by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
          by rw [frb t1 h46, fra t1 h34.symm]; omega,
          by rw [frb t2 h56, fra t2 h35.symm]; omega,
          fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
    | cons b1 r1 ih =>
      intro w2 st hw1 hw2 hfl hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases w2 with
      | nil =>
        obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
        obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
        have hbody : CmdExec f cf eqBody st stb 15 := by
          cases b1
          · exact (CmdExec.branchFalse hw1 (CmdExec.branchEmpty hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
          · exact (CmdExec.branchTrue hw1 (CmdExec.branchEmpty hw2 (ea.seq eb))).mono
              (by rw [hfl, fra lf h36.symm, hlf]; simp)
        refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
          by rw [frb flag h36, ha_fl]; simp,
          by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
          by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
          by rw [frb t1 h46, fra t1 h34.symm]; omega,
          by rw [frb t2 h56, fra t2 h35.symm]; omega,
          fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
      | cons b2 r2 =>
        by_cases hbb : b1 = b2
        · subst hbb
          set stb := applyStackOp f (.push t2 b1) (applyStackOp f (.push t1 b1)
            (applyStackOp f (.pop s2) (applyStackOp f (.pop s1) st)))
          have hbody : CmdExec f cf eqBody st stb 14 := by
            have eseq := (CmdExec.op (f := f) (cf := cf) (.pop s1) st).seq
              ((CmdExec.op (f := f) (cf := cf) (.pop s2) _).seq
                ((CmdExec.op (f := f) (cf := cf) (.push t1 b1) _).seq
                  (CmdExec.op (f := f) (cf := cf) (.push t2 b1) _)))
            cases b1
            · exact (CmdExec.branchFalse hw1 (CmdExec.branchFalse hw2 eseq)).mono (by simp [stackOpCost])
            · exact (CmdExec.branchTrue hw1 (CmdExec.branchTrue hw2 eseq)).mono (by simp [stackOpCost])
          have hstb1 : stb.stk s1 = r1 := by simp [stb, applyStackOp, h15, h14, h12, hw1]
          have hstb2 : stb.stk s2 = r2 := by simp [stb, applyStackOp, h25, h24, h12.symm, hw2]
          have hstbf : stb.stk flag = [true] := by simp [stb, applyStackOp, h35, h34, h23.symm, h13.symm, hfl]
          have hstbl : stb.stk lf = [true] := by simp [stb, applyStackOp, h56.symm, h46.symm, h26.symm, h16.symm, hlf]
          obtain ⟨st', ex', em', hlf', hfl', ht1', ht2', hl1', hl2', hfr'⟩ := ih r2 stb hstb1 hstb2 hstbf hstbl
          have hstbt1 : stb.stk t1 = b1 :: st.stk t1 := by simp [stb, applyStackOp, h45, h24.symm, h14.symm]
          have hstbt2 : stb.stk t2 = b1 :: st.stk t2 := by simp [stb, applyStackOp, h45.symm, h25.symm, h15.symm]
          refine ⟨st', (CmdExec.whileStep hne hbody ex').mono (by simp; omega), em', hlf',
            by rw [hfl']; simp,
            by rw [ht1', hstbt1]; simp,
            by rw [ht2', hstbt2]; simp,
            by rw [hstbt1] at hl1'; simp at hl1' ⊢; omega,
            by rw [hstbt2] at hl2'; simp at hl2' ⊢; omega,
            fun idx i1 i2 i3 i4 i5 i6 => by rw [hfr' idx i1 i2 i3 i4 i5 i6]; simp [stb, applyStackOp, i1, i2, i4, i5]⟩
        · obtain ⟨sta, ea, ema, ha_fl, fra⟩ := cClear_exec (f := f) (cf := cf) flag st
          obtain ⟨stb, eb, emb, hb_lf, frb⟩ := cClear_exec (f := f) (cf := cf) lf sta
          have hbody : CmdExec f cf eqBody st stb 15 := by
            cases b1 <;> cases b2
            · exact (hbb rfl).elim
            · exact (CmdExec.branchFalse hw1 (CmdExec.branchTrue hw2 (ea.seq eb))).mono
                (by rw [hfl, fra lf h36.symm, hlf]; simp)
            · exact (CmdExec.branchTrue hw1 (CmdExec.branchFalse hw2 (ea.seq eb))).mono
                (by rw [hfl, fra lf h36.symm, hlf]; simp)
            · exact (hbb rfl).elim
          refine ⟨stb, (CmdExec.whileStep hne hbody (CmdExec.whileEmpty hb_lf)).mono (by omega), emb.trans ema, hb_lf,
            by rw [frb flag h36, ha_fl]; simp [hbb],
            by rw [frb t1 h46, fra t1 h34.symm, frb s1 h16, fra s1 h13, hw1],
            by rw [frb t2 h56, fra t2 h35.symm, frb s2 h26, fra s2 h23, hw2],
            by rw [frb t1 h46, fra t1 h34.symm]; omega,
            by rw [frb t2 h56, fra t2 h35.symm]; omega,
            fun idx _ _ i3 _ _ i6 => by rw [frb idx i6, fra idx i3]⟩
  have hst6_s1 : st6.stk s1 = s.stk s1 := by
    simp [st6, applyStackOp, h16, fr5 s1 h16, fr4 s1 h15, fr3 s1 h14, st2, h13, fr1 s1 h13]
  have hst6_s2 : st6.stk s2 = s.stk s2 := by
    simp [st6, applyStackOp, h26, fr5 s2 h26, fr4 s2 h25, fr3 s2 h24, st2, h23, fr1 s2 h23]
  have hst6_fl : st6.stk flag = [true] := by
    simp [st6, applyStackOp, h36, fr5 flag h36, fr4 flag h35, fr3 flag h34, st2, h1f]
  have hst6_lf : st6.stk lf = [true] := by simp [st6, applyStackOp, h5lf]
  have hst6_t1 : st6.stk t1 = [] := by
    simp [st6, applyStackOp, h46, fr5 t1 h46, fr4 t1 h45, h3t1]
  have hst6_t2 : st6.stk t2 = [] := by
    simp [st6, applyStackOp, h56, fr5 t2 h56, h4t2]
  obtain ⟨st7, e7, em7, h7lf, h7fl, h7r1, h7r2, h7l1, h7l2, fr7⟩ :=
    hloop (s.stk s1) (s.stk s2) st6 hst6_s1 hst6_s2 hst6_fl hst6_lf
  obtain ⟨st8, e8, em8, h8t1, h8s1, fr8⟩ := cRevMove_exec (f := f) (cf := cf) h14.symm st7
  obtain ⟨st9, e9, em9, h9t2, h9s2, fr9⟩ := cRevMove_exec (f := f) (cf := cf) h25.symm st8
  have hst2_t1 : st2.stk t1 = s.stk t1 := by simp [st2, applyStackOp, h34.symm, fr1 t1 h34.symm]
  have hst3_t2 : st3.stk t2 = s.stk t2 := by rw [fr3 t2 h45.symm]; simp [st2, applyStackOp, h35.symm, fr1 t2 h35.symm]
  have hst4_lf : st4.stk lf = s.stk lf := by rw [fr4 lf h56.symm, fr3 lf h46.symm]; simp [st2, applyStackOp, h36.symm, fr1 lf h36.symm]
  have hst8_t2 : st8.stk t2 = st7.stk t2 := fr8 t2 h45.symm h15.symm
  rw [hst6_t1, List.length_nil, Nat.zero_add] at h7l1
  rw [hst6_t2, List.length_nil, Nat.zero_add] at h7l2
  refine ⟨st9, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9)))))))).mono
    (by rw [hst2_t1, hst3_t2, hst4_lf, hst8_t2]; simp [stackOpCost]; omega),
    by simp [em9, em8, em7, st6, em5, em4, em3, st2, applyStackOp, em1],
    by rw [fr9 flag h35 h23.symm, fr8 flag h34 h13.symm, h7fl],
    by rw [fr9 t1 h45 h24.symm, h8t1],
    h9t2,
    by rw [fr9 lf h56.symm h26.symm, fr8 lf h46.symm h16.symm, h7lf], ?_⟩
  intro idx i3 i4 i5 i6
  by_cases hi1 : idx = s1
  · rw [hi1, fr9 s1 h15 h12, h8s1, h7r1, hst6_t1]; simp
  · by_cases hi2 : idx = s2
    · rw [hi2, h9s2, hst8_t2, fr8 s2 h24 h12.symm, h7r2, hst6_t2]; simp
    · rw [fr9 idx i5 hi2, fr8 idx i4 hi1, fr7 idx hi1 hi2 i3 i4 i5 i6]
      simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, st2, i3, fr1 idx i3]

lemma cTakePrefix_exec {src cnt dst flag t1 : Fin K}
    (h12 : src ≠ cnt) (h13 : src ≠ dst) (h14 : src ≠ flag) (h15 : src ≠ t1)
    (h23 : cnt ≠ dst) (h24 : cnt ≠ flag) (h25 : cnt ≠ t1)
    (h34 : dst ≠ flag) (h35 : dst ≠ t1) (h45 : flag ≠ t1)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cTakePrefix src cnt dst flag t1) s s'
        (25 * (s.stk cnt).length + 3 * ((s.stk dst).length + (s.stk flag).length + (s.stk t1).length) + 35) ∧
      s'.emitted = s.emitted ∧
      s'.stk cnt = [] ∧ s'.stk t1 = [] ∧
      (if (s.stk cnt).length ≤ (s.stk src).length then
        s'.stk flag = [true] ∧ s'.stk dst = (s.stk src).take (s.stk cnt).length ∧
        s'.stk src = (s.stk src).drop (s.stk cnt).length
      else
        s'.stk flag = [] ∧ s'.stk dst = [] ∧ s'.stk src = []) ∧
      (∀ idx, idx ≠ src → idx ≠ cnt → idx ≠ dst → idx ≠ flag → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2f, fr2⟩ := cClear_exec (f := f) (cf := cf) flag st1
  have e3 := CmdExec.op (f := f) (cf := cf) (.push flag true) st2
  set st3 := applyStackOp f (.push flag true) st2
  obtain ⟨st4, e4, em4, h4t1, fr4⟩ := cClear_exec (f := f) (cf := cf) t1 st3
  -- Loop consuming cnt
  have hloop : ∀ (c w : Bits) (st : StackState K),
      st.stk cnt = c → st.stk src = w → st.stk flag = [true] →
      ∃ st', CmdExec f cf (.whileNE cnt (.seq (cPop cnt) (.branch src
        (.seq (cClear flag) (cClear cnt))
        (.seq (cPop src) (cPush t1 false))
        (.seq (cPop src) (cPush t1 true))))) st st' (12 * c.length + 10) ∧
        st'.emitted = st.emitted ∧
        st'.stk cnt = [] ∧
        (st'.stk t1).length ≤ (st.stk t1).length + c.length ∧
        (if c.length ≤ w.length then
          st'.stk flag = [true] ∧
          st'.stk t1 = (w.take c.length).reverse ++ st.stk t1 ∧
          st'.stk src = w.drop c.length
        else
          st'.stk flag = [] ∧ st'.stk src = []) ∧
        (∀ idx, idx ≠ src → idx ≠ cnt → idx ≠ flag → idx ≠ t1 → st'.stk idx = st.stk idx) := by
    intro c
    induction c with
    | nil =>
      intro w st hc hw hfl
      refine ⟨st, (CmdExec.whileEmpty hc).mono (by omega), rfl, hc, by simp, ?_, fun _ _ _ _ _ => rfl⟩
      simp [hfl, hw]
    | cons _ cr ih =>
      intro w st hc hw hfl
      have hne : st.stk cnt ≠ [] := by rw [hc]; simp
      have ep := CmdExec.op (f := f) (cf := cf) (.pop cnt) st
      set sta := applyStackOp f (.pop cnt) st
      have hsta_c : sta.stk cnt = cr := by simp [sta, applyStackOp, hc]
      have hsta_s : sta.stk src = w := by simp [sta, applyStackOp, h12, hw]
      have hsta_f : sta.stk flag = [true] := by simp [sta, applyStackOp, h24.symm, hfl]
      cases w with
      | nil =>
        obtain ⟨stb, eb, emb, hbf, frb⟩ := cClear_exec (f := f) (cf := cf) flag sta
        obtain ⟨stc, ec, emc, hcc, frc⟩ := cClear_exec (f := f) (cf := cf) cnt stb
        have hstbc : stb.stk cnt = cr := by rw [frb cnt h24, hsta_c]
        refine ⟨stc, (CmdExec.whileStep hne (ep.seq (CmdExec.branchEmpty hsta_s (eb.seq ec)))
          (CmdExec.whileEmpty hcc)).mono
          (by rw [hsta_f, hstbc]; simp [stackOpCost]; omega),
          by simp [emc, emb, sta, applyStackOp], hcc,
          by rw [frc t1 h25.symm, frb t1 h45.symm]; simp [sta, applyStackOp, h25.symm],
          by simp [frc flag h24.symm, hbf, frc src h12, frb src h14, hsta_s],
          fun idx i1 i2 i3 i4 => by rw [frc idx i2, frb idx i3]; simp [sta, applyStackOp, i2]⟩
      | cons b wr =>
        set stb := applyStackOp f (.push t1 b) (applyStackOp f (.pop src) sta)
        have hbr : CmdExec f cf (.branch src
            (.seq (cClear flag) (cClear cnt))
            (.seq (cPop src) (cPush t1 false))
            (.seq (cPop src) (cPush t1 true))) sta stb 6 := by
          have es := (CmdExec.op (f := f) (cf := cf) (.pop src) sta).seq
            (CmdExec.op (f := f) (cf := cf) (.push t1 b) _)
          cases b
          · exact (CmdExec.branchFalse hsta_s es).mono (by simp [stackOpCost])
          · exact (CmdExec.branchTrue hsta_s es).mono (by simp [stackOpCost])
        have hstb_c : stb.stk cnt = cr := by simp [stb, applyStackOp, h25, h12.symm, hsta_c]
        have hstb_s : stb.stk src = wr := by simp [stb, applyStackOp, h15, hsta_s]
        have hstb_f : stb.stk flag = [true] := by simp [stb, applyStackOp, h45, h14.symm, hsta_f]
        have hstb_t1 : stb.stk t1 = b :: st.stk t1 := by simp [stb, applyStackOp, h15.symm, sta, h25.symm]
        obtain ⟨st', ex', em', hc', hl', hres', fr'⟩ := ih wr stb hstb_c hstb_s hstb_f
        refine ⟨st', (CmdExec.whileStep hne (ep.seq hbr) ex').mono (by simp [stackOpCost]; omega),
          by simp [em', stb, sta, applyStackOp], hc',
          by rw [hstb_t1] at hl'; simp at hl' ⊢; omega, ?_, ?_⟩
        · by_cases hle : cr.length ≤ wr.length
          · have hle' : (cr.length + 1) ≤ (wr.length + 1) := by omega
            simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
            rcases hres' with ⟨hf', ht1', hs'⟩
            refine ⟨hf', ?_, by simpa using hs'⟩
            rw [ht1', hstb_t1]; simp
          · have hle' : ¬((cr.length + 1) ≤ (wr.length + 1)) := by omega
            simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
            exact hres'
        · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4]; simp [stb, sta, applyStackOp, i1, i2, i4]
  have hst4_c : st4.stk cnt = s.stk cnt := by
    rw [fr4 cnt h25]; simp [st3, applyStackOp, h24, fr2 cnt h24, fr1 cnt h23]
  have hst4_s : st4.stk src = s.stk src := by
    rw [fr4 src h15]; simp [st3, applyStackOp, h14, fr2 src h14, fr1 src h13]
  have hst4_f : st4.stk flag = [true] := by
    rw [fr4 flag h45]; simp [st3, applyStackOp, h2f]
  have hst4_d : st4.stk dst = [] := by
    rw [fr4 dst h35]; simp [st3, applyStackOp, h34, fr2 dst h34, h1d]
  have hst1_f : st1.stk flag = s.stk flag := fr1 flag h34.symm
  have hst3_t1 : st3.stk t1 = s.stk t1 := by simp [st3, applyStackOp, h45.symm, fr2 t1 h45.symm, fr1 t1 h35.symm]
  obtain ⟨st5, e5, em5, h5c, h5l, h5res, fr5⟩ := hloop (s.stk cnt) (s.stk src) st4 hst4_c hst4_s hst4_f
  rw [h4t1, List.length_nil, Nat.zero_add] at h5l
  by_cases hle : (s.stk cnt).length ≤ (s.stk src).length
  · simp only [hle, ↓reduceIte] at h5res
    rcases h5res with ⟨h5f, h5t1, h5s⟩
    obtain ⟨st6, e6, em6, h6t1, h6d, fr6⟩ := cRevMove_exec (f := f) (cf := cf) h35.symm st5
    have hbr := CmdExec.branchTrue (ce := cClear t1) (cf' := cClear t1) h5f e6
    refine ⟨st6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hbr))))).mono
      (by rw [hst1_f, hst3_t1]; simp [stackOpCost]; omega),
      by simp [em6, em5, em4, st3, applyStackOp, em2, em1],
      by rw [fr6 cnt h25 h23, h5c], h6t1, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]
      refine ⟨by rw [fr6 flag h45 h34.symm, h5f], ?_, by rw [fr6 src h15 h13, h5s]⟩
      rw [h6d, h5t1, h4t1, fr5 dst h13.symm h23.symm h34 h35, hst4_d]; simp
    · intro idx i1 i2 i3 i4 i5
      rw [fr6 idx i5 i3, fr5 idx i1 i2 i4 i5, fr4 idx i5]
      simp [st3, applyStackOp, i4, fr2 idx i4, fr1 idx i3]
  · simp only [hle, ↓reduceIte] at h5res
    obtain ⟨st6, e6, em6, h6t1, fr6⟩ := cClear_exec (f := f) (cf := cf) t1 st5
    have hbr := CmdExec.branchEmpty (cf' := cClear t1) (ct := cRevMove t1 dst) h5res.1 e6
    refine ⟨st6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hbr))))).mono
      (by rw [hst1_f, hst3_t1]; simp [stackOpCost]; omega),
      by simp [em6, em5, em4, st3, applyStackOp, em2, em1],
      by rw [fr6 cnt h25, h5c], h6t1, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨by rw [fr6 flag h45, h5res.1],
        by rw [fr6 dst h35, fr5 dst h13.symm h23.symm h34 h35, hst4_d],
        by rw [fr6 src h15, h5res.2]⟩
    · intro idx i1 i2 i3 i4 i5
      rw [fr6 idx i5, fr5 idx i1 i2 i4 i5, fr4 idx i5]
      simp [st3, applyStackOp, i4, fr2 idx i4, fr1 idx i3]

lemma cUnpackOne_exec {src dst flag t1 t2 lf : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ flag) (h14 : src ≠ t1) (h15 : src ≠ t2) (h16 : src ≠ lf)
    (h23 : dst ≠ flag) (h24 : dst ≠ t1) (h25 : dst ≠ t2) (h26 : dst ≠ lf)
    (h34 : flag ≠ t1) (h35 : flag ≠ t2) (h36 : flag ≠ lf)
    (h45 : t1 ≠ t2) (h46 : t1 ≠ lf) (h56 : t2 ≠ lf)
    (s : StackState K) :
    ∃ s', CmdExec f cf (cUnpackOne src dst flag t1 t2 lf) s s'
        (50 * (s.stk src).length +
          3 * ((s.stk dst).length + (s.stk flag).length + (s.stk t1).length + (s.stk t2).length + (s.stk lf).length) + 75) ∧
      s'.emitted = s.emitted ∧
      s'.stk t1 = [] ∧ s'.stk t2 = [] ∧ s'.stk lf = [] ∧
      (match unpackOneSpec (s.stk src) with
        | some (w, rest) => s'.stk flag = [true] ∧ s'.stk dst = w ∧ s'.stk src = rest
        | none => s'.stk flag = [] ∧ s'.stk dst = [] ∧ (s'.stk src).length ≤ (s.stk src).length) ∧
      (∀ idx, idx ≠ src → idx ≠ dst → idx ≠ flag → idx ≠ t1 → idx ≠ t2 → idx ≠ lf → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2f, fr2⟩ := cClear_exec (f := f) (cf := cf) flag st1
  obtain ⟨st3, e3, em3, h3t1, fr3⟩ := cClear_exec (f := f) (cf := cf) t1 st2
  obtain ⟨st4, e4, em4, h4t2, fr4⟩ := cClear_exec (f := f) (cf := cf) t2 st3
  obtain ⟨st5, e5, em5, h5lf, fr5⟩ := cClear_exec (f := f) (cf := cf) lf st4
  have e6 := CmdExec.op (f := f) (cf := cf) (.push lf true) st5
  set st6 := applyStackOp f (.push lf true) st5
  -- Phase 1 loop: consumes leading trues of src into t1
  have hloop1 : ∀ (w : Bits) (st : StackState K),
      st.stk src = w → st.stk lf = [true] →
      ∃ st', CmdExec f cf (.whileNE lf (.branch src (cClear lf) (cClear lf) (.seq (cPop src) (cPush t1 true))))
        st st' (10 * w.length + 12) ∧
        st'.emitted = st.emitted ∧
        st'.stk lf = [] ∧
        st'.stk src = (splitOnes w).2 ∧
        st'.stk t1 = ones (splitOnes w).1 ++ st.stk t1 ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ lf → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil =>
      intro st hw hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
      refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchEmpty hw ea) (CmdExec.whileEmpty ha_lf)).mono (by rw [hlf]; simp),
        ema, ha_lf, by rw [fra src h16, hw]; rfl, by rw [fra t1 h46]; simp [splitOnes, ones],
        fun idx _ _ i3 => fra idx i3⟩
    | cons b wr ih =>
      intro st hw hlf
      have hne : st.stk lf ≠ [] := by rw [hlf]; simp
      cases b with
      | false =>
        obtain ⟨sta, ea, ema, ha_lf, fra⟩ := cClear_exec (f := f) (cf := cf) lf st
        refine ⟨sta, (CmdExec.whileStep hne (CmdExec.branchFalse hw ea) (CmdExec.whileEmpty ha_lf)).mono (by rw [hlf]; simp),
          ema, ha_lf, by rw [fra src h16, hw]; rfl, by rw [fra t1 h46]; simp [splitOnes, ones],
          fun idx _ _ i3 => fra idx i3⟩
      | true =>
        have es := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          (CmdExec.op (f := f) (cf := cf) (.push t1 true) _)
        set sta := applyStackOp f (.push t1 true) (applyStackOp f (.pop src) st)
        have hsta_s : sta.stk src = wr := by simp [sta, applyStackOp, h14, hw]
        have hsta_lf : sta.stk lf = [true] := by simp [sta, applyStackOp, h46.symm, h16.symm, hlf]
        have hsta_t1 : sta.stk t1 = true :: st.stk t1 := by simp [sta, applyStackOp, h14.symm]
        obtain ⟨st', ex', em', hlf', hs', ht1', fr'⟩ := ih sta hsta_s hsta_lf
        refine ⟨st', (CmdExec.whileStep hne (CmdExec.branchTrue hw es) ex').mono (by simp [stackOpCost]; omega),
          by simp [em', sta, applyStackOp], hlf', hs', ?_, ?_⟩
        · rw [ht1', hsta_t1]; simp only [splitOnes, ones, List.replicate_succ, List.cons_append]
          rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]
        · intro idx i1 i2 i3; rw [fr' idx i1 i2 i3]; simp [sta, applyStackOp, i1, i2]
  have hst6_s : st6.stk src = s.stk src := by
    simp [st6, applyStackOp, h16, fr5 src h16, fr4 src h15, fr3 src h14, fr2 src h13, fr1 src h12]
  have hst6_lf : st6.stk lf = [true] := by simp [st6, applyStackOp, h5lf]
  have hst6_t1 : st6.stk t1 = [] := by
    simp [st6, applyStackOp, h46, fr5 t1 h46, fr4 t1 h45, h3t1]
  have hst6_t2 : st6.stk t2 = [] := by simp [st6, applyStackOp, h56, fr5 t2 h56, h4t2]
  have hst6_d : st6.stk dst = [] := by
    simp [st6, applyStackOp, h26, fr5 dst h26, fr4 dst h25, fr3 dst h24, fr2 dst h23, h1d]
  have hst6_f : st6.stk flag = [] := by
    simp [st6, applyStackOp, h36, fr5 flag h36, fr4 flag h35, fr3 flag h34, h2f]
  have hst1_f : st1.stk flag = s.stk flag := fr1 flag h23.symm
  have hst2_t1 : st2.stk t1 = s.stk t1 := by rw [fr2 t1 h34.symm, fr1 t1 h24.symm]
  have hst3_t2 : st3.stk t2 = s.stk t2 := by rw [fr3 t2 h45.symm, fr2 t2 h35.symm, fr1 t2 h25.symm]
  have hst4_lf : st4.stk lf = s.stk lf := by rw [fr4 lf h56.symm, fr3 lf h46.symm, fr2 lf h36.symm, fr1 lf h26.symm]
  obtain ⟨st7, e7, em7, h7lf, h7s, h7t1, fr7⟩ := hloop1 (s.stk src) st6 hst6_s hst6_lf
  rw [hst6_t1, List.append_nil] at h7t1
  have hspl := splitOnes_length (s.stk src)
  set sp := splitOnes (s.stk src)
  -- Phase 2: branch on st7.stk src = sp.2
  cases hsp2 : sp.2 with
  | nil =>
    have h7s' : st7.stk src = [] := h7s.trans hsp2
    obtain ⟨st8, e8, em8, h8t1, fr8⟩ := cClear_exec (f := f) (cf := cf) t1 st7
    refine ⟨st8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (CmdExec.branchEmpty h7s' e8)))))))).mono
      (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, h7t1]; simp [stackOpCost, ones]; omega),
      by simp [em8, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
      h8t1, by rw [fr8 t2 h45.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2],
      by rw [fr8 lf h46.symm, h7lf], ?_, ?_⟩
    · have hsp2' : (splitOnes (s.stk src)).2 = [] := hsp2
      simp only [unpackOneSpec, hsp2']
      exact ⟨by rw [fr8 flag h34, fr7 flag h13.symm h34 h36, hst6_f],
        by rw [fr8 dst h24, fr7 dst h12.symm h24 h26, hst6_d],
        by rw [fr8 src h14, h7s']; simp⟩
    · intro idx i1 i2 i3 i4 i5 i6
      rw [fr8 idx i4, fr7 idx i1 i4 i6]
      simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
  | cons b tail =>
    cases b with
    | true =>
      have h7s' : st7.stk src = true :: tail := h7s.trans hsp2
      obtain ⟨st8, e8, em8, h8t1, fr8⟩ := cClear_exec (f := f) (cf := cf) t1 st7
      refine ⟨st8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (CmdExec.branchTrue h7s' e8)))))))).mono
        (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, h7t1]; simp [stackOpCost, ones]; omega),
        by simp [em8, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
        h8t1, by rw [fr8 t2 h45.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2],
        by rw [fr8 lf h46.symm, h7lf], ?_, ?_⟩
      · have hsp2' : (splitOnes (s.stk src)).2 = true :: tail := hsp2
        simp only [unpackOneSpec, hsp2']
        exact ⟨by rw [fr8 flag h34, fr7 flag h13.symm h34 h36, hst6_f],
          by rw [fr8 dst h24, fr7 dst h12.symm h24 h26, hst6_d],
          by rw [fr8 src h14, h7s']; have : sp.2.length ≤ (s.stk src).length := by omega
             rw [hsp2] at this; exact this⟩
      · intro idx i1 i2 i3 i4 i5 i6
        rw [fr8 idx i4, fr7 idx i1 i4 i6]
        simp [st6, applyStackOp, i6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
    | false =>
      have h7s' : st7.stk src = false :: tail := h7s.trans hsp2
      -- pop src, push flag true, then run exact same takePrefix body with cnt=t1, t1=t2!
      have ea := CmdExec.op (f := f) (cf := cf) (.pop src) st7
      set sta := applyStackOp f (.pop src) st7
      have eb := CmdExec.op (f := f) (cf := cf) (.push flag true) sta
      set stb := applyStackOp f (.push flag true) sta
      -- Inner loop consuming t1
      have hloop2 : ∀ (c w : Bits) (st : StackState K),
          st.stk t1 = c → st.stk src = w → st.stk flag = [true] →
          ∃ st', CmdExec f cf (.whileNE t1 (.seq (cPop t1) (.branch src
            (.seq (cClear flag) (cClear t1))
            (.seq (cPop src) (cPush t2 false))
            (.seq (cPop src) (cPush t2 true))))) st st' (12 * c.length + 10) ∧
            st'.emitted = st.emitted ∧
            st'.stk t1 = [] ∧
            (st'.stk t2).length ≤ (st.stk t2).length + c.length ∧
            (if c.length ≤ w.length then
              st'.stk flag = [true] ∧
              st'.stk t2 = (w.take c.length).reverse ++ st.stk t2 ∧
              st'.stk src = w.drop c.length
            else
              st'.stk flag = [] ∧ st'.stk src = []) ∧
            (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ flag → idx ≠ t2 → st'.stk idx = st.stk idx) := by
        intro c
        induction c with
        | nil =>
          intro w st hc hw hfl
          exact ⟨st, (CmdExec.whileEmpty hc).mono (by omega), rfl, hc, by simp, by simp [hfl, hw], fun _ _ _ _ _ => rfl⟩
        | cons _ cr ih =>
          intro w st hc hw hfl
          have hne : st.stk t1 ≠ [] := by rw [hc]; simp
          have ep := CmdExec.op (f := f) (cf := cf) (.pop t1) st
          set su := applyStackOp f (.pop t1) st
          have hsu_c : su.stk t1 = cr := by simp [su, applyStackOp, hc]
          have hsu_s : su.stk src = w := by simp [su, applyStackOp, h14, hw]
          have hsu_f : su.stk flag = [true] := by simp [su, applyStackOp, h34, hfl]
          cases w with
          | nil =>
            obtain ⟨sv, ev, emv, hvf, frv⟩ := cClear_exec (f := f) (cf := cf) flag su
            obtain ⟨sw, ew, emw, hwc, frw⟩ := cClear_exec (f := f) (cf := cf) t1 sv
            have hsvc : sv.stk t1 = cr := by rw [frv t1 h34.symm, hsu_c]
            refine ⟨sw, (CmdExec.whileStep hne (ep.seq (CmdExec.branchEmpty hsu_s (ev.seq ew)))
              (CmdExec.whileEmpty hwc)).mono
              (by rw [hsu_f, hsvc]; simp [stackOpCost]; omega),
              by simp [emw, emv, su, applyStackOp], hwc,
              by rw [frw t2 h45.symm, frv t2 h35.symm]; simp [su, applyStackOp, h45.symm],
              by simp [frw flag h34, hvf, frw src h14, frv src h13, hsu_s],
              fun idx i1 i2 i3 i4 => by rw [frw idx i2, frv idx i3]; simp [su, applyStackOp, i2]⟩
          | cons bit wr =>
            set sv := applyStackOp f (.push t2 bit) (applyStackOp f (.pop src) su)
            have hbr2 : CmdExec f cf (.branch src
                (.seq (cClear flag) (cClear t1))
                (.seq (cPop src) (cPush t2 false))
                (.seq (cPop src) (cPush t2 true))) su sv 6 := by
              have es := (CmdExec.op (f := f) (cf := cf) (.pop src) su).seq
                (CmdExec.op (f := f) (cf := cf) (.push t2 bit) _)
              cases bit
              · exact (CmdExec.branchFalse hsu_s es).mono (by simp [stackOpCost])
              · exact (CmdExec.branchTrue hsu_s es).mono (by simp [stackOpCost])
            have hsv_c : sv.stk t1 = cr := by simp [sv, applyStackOp, h45, h14.symm, hsu_c]
            have hsv_s : sv.stk src = wr := by simp [sv, applyStackOp, h15, hsu_s]
            have hsv_f : sv.stk flag = [true] := by simp [sv, applyStackOp, h35, h13.symm, hsu_f]
            have hsv_t2 : sv.stk t2 = bit :: st.stk t2 := by simp [sv, applyStackOp, h15.symm, su, h45.symm]
            obtain ⟨st', ex', em', hc', hl', hres', fr'⟩ := ih wr sv hsv_c hsv_s hsv_f
            refine ⟨st', (CmdExec.whileStep hne (ep.seq hbr2) ex').mono (by simp [stackOpCost]; omega),
              by simp [em', sv, su, applyStackOp], hc',
              by rw [hsv_t2] at hl'; simp at hl' ⊢; omega, ?_, ?_⟩
            · by_cases hle : cr.length ≤ wr.length
              · have hle' : cr.length + 1 ≤ wr.length + 1 := by omega
                simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
                rcases hres' with ⟨hf', ht2', hs'⟩
                refine ⟨hf', ?_, by simpa using hs'⟩
                rw [ht2', hsv_t2]; simp
              · have hle' : ¬(cr.length + 1 ≤ wr.length + 1) := by omega
                simp only [List.length_cons, hle, hle', ↓reduceIte] at hres' ⊢
                exact hres'
            · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4]; simp [sv, su, applyStackOp, i1, i2, i4]
      have hstb_t1 : stb.stk t1 = ones sp.1 := by simp [stb, sta, applyStackOp, h34.symm, h14.symm, h7t1]
      have hstb_s : stb.stk src = tail := by simp [stb, sta, applyStackOp, h13, h7s']
      have hstb_f : stb.stk flag = [true] := by
        simp [stb, sta, applyStackOp, h13.symm, fr7 flag h13.symm h34 h36, hst6_f]
      have hstb_t2 : stb.stk t2 = [] := by
        simp [stb, sta, applyStackOp, h35.symm, h15.symm, fr7 t2 h15.symm h45.symm h56, hst6_t2]
      have hstb_d : stb.stk dst = [] := by
        simp [stb, sta, applyStackOp, h23, h12.symm, fr7 dst h12.symm h24 h26, hst6_d]
      have hstb_lf : stb.stk lf = [] := by simp [stb, sta, applyStackOp, h36.symm, h16.symm, h7lf]
      obtain ⟨stc, ec, emc, hct1, hcl, hcres, frc⟩ := hloop2 (ones sp.1) tail stb hstb_t1 hstb_s hstb_f
      rw [hstb_t2, List.length_nil, Nat.zero_add] at hcl
      have hones_len : (ones sp.1).length = sp.1 := List.length_replicate
      rw [hones_len] at hcl hcres
      by_cases hle : sp.1 ≤ tail.length
      · simp only [hle, ↓reduceIte] at hcres
        rcases hcres with ⟨hcf, hct2, hcs⟩
        obtain ⟨std, ed, emd, hdt2, hdd, frd⟩ := cRevMove_exec (f := f) (cf := cf) h25.symm stc
        have hbr3 := CmdExec.branchTrue (ce := cClear t2) (cf' := cClear t2) hcf ed
        refine ⟨std, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
          (CmdExec.branchFalse h7s' (ea.seq (eb.seq (ec.seq hbr3))))))))))).mono
          (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, hones_len]; simp [stackOpCost]; omega),
          by simp [emd, emc, stb, sta, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
          by rw [frd t1 h45 h24.symm, hct1], hdt2,
          by rw [frd lf h56.symm h26.symm, frc lf h16.symm h46.symm h36.symm h56.symm, hstb_lf], ?_, ?_⟩
        · have hsp2' : (splitOnes (s.stk src)).2 = false :: tail := hsp2
          have hle' : (splitOnes (s.stk src)).1 ≤ tail.length := hle
          simp only [unpackOneSpec, hsp2', hle', ↓reduceIte]
          refine ⟨by rw [frd flag h35 h23.symm, hcf], ?_, by rw [frd src h15 h12, hcs]⟩
          rw [hdd, hct2, hstb_t2, frc dst h12.symm h24 h23 h25, hstb_d]; simp [sp]
        · intro idx i1 i2 i3 i4 i5 i6
          rw [frd idx i5 i2, frc idx i1 i4 i3 i5]
          simp [stb, sta, applyStackOp, i3, i1, i6, fr7 idx i1 i4 i6, st6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]
      · simp only [hle, ↓reduceIte] at hcres
        obtain ⟨std, ed, emd, hdt2, frd⟩ := cClear_exec (f := f) (cf := cf) t2 stc
        have hbr3 := CmdExec.branchEmpty (cf' := cClear t2) (ct := cRevMove t2 dst) hcres.1 ed
        refine ⟨std, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq
          (CmdExec.branchFalse h7s' (ea.seq (eb.seq (ec.seq hbr3))))))))))).mono
          (by rw [hst1_f, hst2_t1, hst3_t2, hst4_lf, hones_len]; simp [stackOpCost]; omega),
          by simp [emd, emc, stb, sta, em7, st6, applyStackOp, em5, em4, em3, em2, em1],
          by rw [frd t1 h45, hct1], hdt2,
          by rw [frd lf h56.symm, frc lf h16.symm h46.symm h36.symm h56.symm, hstb_lf], ?_, ?_⟩
        · have hsp2' : (splitOnes (s.stk src)).2 = false :: tail := hsp2
          have hle' : ¬((splitOnes (s.stk src)).1 ≤ tail.length) := hle
          simp only [unpackOneSpec, hsp2', hle', ↓reduceIte]
          exact ⟨by rw [frd flag h35, hcres.1],
            by rw [frd dst h25, frc dst h12.symm h24 h23 h25, hstb_d],
            by rw [frd src h15, hcres.2]; simp⟩
        · intro idx i1 i2 i3 i4 i5 i6
          rw [frd idx i5, frc idx i1 i4 i3 i5]
          simp [stb, sta, applyStackOp, i3, i1, i6, fr7 idx i1 i4 i6, st6, fr5 idx i6, fr4 idx i5, fr3 idx i4, fr2 idx i3, fr1 idx i2]

lemma cCallFwd_exec {o : Fin 2} {inp out t1 : Fin K}
    (h12 : inp ≠ out) (h13 : inp ≠ t1) (h23 : out ≠ t1) (s : StackState K) :
    ∃ s', CmdExec f cf (cCallFwd o inp out t1) s s'
        (cf o (s.stk inp).length + 10 * (f o (s.stk inp)).length +
          3 * ((s.stk out).length + (s.stk t1).length) + 15) ∧
      s'.emitted = s.emitted ∧
      s'.stk inp = [] ∧
      s'.stk out = f o (s.stk inp) ∧
      s'.stk t1 = [] ∧
      (∀ idx, idx ≠ inp → idx ≠ out → idx ≠ t1 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1o, fr1⟩ := cClear_exec (f := f) (cf := cf) out s
  obtain ⟨st2, e2, em2, h2t1, fr2⟩ := cClear_exec (f := f) (cf := cf) t1 st1
  have e3 := CmdExec.op (f := f) (cf := cf) (.call o inp t1) st2
  set st3 := applyStackOp f (.call o inp t1) st2
  obtain ⟨st4, e4, em4, h4t1, h4o, fr4⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm st3
  have hst2_inp : st2.stk inp = s.stk inp := by rw [fr2 inp h13, fr1 inp h12]
  have hst3_t1 : st3.stk t1 = (f o (s.stk inp)).reverse := by
    simp [st3, applyStackOp, h13.symm, hst2_inp, h2t1]
  have hst3_out : st3.stk out = [] := by
    simp [st3, applyStackOp, h23, h12.symm, fr2 out h23, h1o]
  refine ⟨st4, (e1.seq (e2.seq (e3.seq e4))).mono
    (by rw [fr1 t1 h23.symm, hst3_t1]; simp [stackOpCost, hst2_inp]; omega),
    by simp [em4, st3, applyStackOp, em2, em1],
    by rw [fr4 inp h13 h12]; simp [st3, applyStackOp, h13],
    by rw [h4o, hst3_t1, hst3_out]; simp,
    h4t1,
    fun idx i1 i2 i3 => by rw [fr4 idx i3 i2]; simp [st3, applyStackOp, i3, i1, fr2 idx i3, fr1 idx i2]⟩

lemma cPowLoop_exec {base acc dst t1 t2 : Fin K}
    (h12 : base ≠ acc) (h13 : base ≠ dst) (h14 : base ≠ t1) (h15 : base ≠ t2)
    (h23 : acc ≠ dst) (h24 : acc ≠ t1) (h25 : acc ≠ t2)
    (h34 : dst ≠ t1) (h35 : dst ≠ t2) (h45 : t1 ≠ t2)
    (exp : Nat) :
    ∀ (s : StackState K) (B : Nat),
      s.stk base = ones B → s.stk acc = ones 1 →
      s.stk dst = [] → s.stk t1 = [] → s.stk t2 = [] →
      ∃ s', CmdExec f cf (cPowLoop base acc dst t1 t2 exp) s s'
          (60 * (exp + 1) * (B + 1) ^ (exp + 1)) ∧
        s'.emitted = s.emitted ∧
        s'.stk base = ones B ∧
        s'.stk acc = ones (B ^ exp) ∧
        s'.stk dst = [] ∧ s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
        (∀ idx, idx ≠ acc → idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  induction exp with
  | zero =>
    intro s B hb ha hd ht1 ht2
    exact ⟨s, (CmdExec.skip s).mono (by omega), rfl, hb, by simpa using ha, hd, ht1, ht2, fun _ _ _ _ _ => rfl⟩
  | succ e ih =>
    intro s B hb ha hd ht1 ht2
    obtain ⟨st1, e1, em1, h1b, h1a, h1d, h1t1, h1t2, fr1⟩ := ih s B hb ha hd ht1 ht2
    -- Inner multiply loop: pops acc (k times), prepends base (ones B) onto dst
    have hmul : ∀ (k : Nat) (st : StackState K),
        st.stk base = ones B → st.stk acc = ones k →
        st.stk t1 = [] → st.stk t2 = [] →
        ∃ st', CmdExec f cf (.whileNE acc (.seq (cPop acc) (cPrependCopy base dst t1 t2))) st st'
            (k * (40 * B + 15) + 1) ∧
          st'.emitted = st.emitted ∧
          st'.stk acc = [] ∧
          st'.stk dst = ones (k * B) ++ st.stk dst ∧
          st'.stk t1 = [] ∧ st'.stk t2 = [] ∧
          (∀ idx, idx ≠ acc → idx ≠ dst → idx ≠ t1 → idx ≠ t2 → st'.stk idx = st.stk idx) := by
      intro k
      induction k with
      | zero =>
        intro st _ ha' ht1' ht2'
        exact ⟨st, (CmdExec.whileEmpty ha').mono (by simp), rfl, ha', by simp [ones], ht1', ht2', fun _ _ _ _ _ => rfl⟩
      | succ m ihm =>
        intro st hb' ha' ht1' ht2'
        have hne : st.stk acc ≠ [] := by rw [ha']; simp [ones, List.replicate_succ]
        have ep := CmdExec.op (f := f) (cf := cf) (.pop acc) st
        set sta := applyStackOp f (.pop acc) st
        have hsta_b : sta.stk base = ones B := by simp [sta, applyStackOp, h12, hb']
        have hsta_a : sta.stk acc = ones m := by simp [sta, applyStackOp, ha', ones, List.replicate_succ]
        have hsta_t1 : sta.stk t1 = [] := by simp [sta, applyStackOp, h24.symm, ht1']
        have hsta_t2 : sta.stk t2 = [] := by simp [sta, applyStackOp, h25.symm, ht2']
        obtain ⟨stb, eb, emb, hbd, hbt1, hbt2, frb⟩ := cPrependCopy_exec (f := f) (cf := cf)
          h13 h14 h15 h34 h35 h45 sta hsta_t1 hsta_t2
        have hstb_b : stb.stk base = ones B := by rw [frb base h13 h14 h15, hsta_b]
        have hstb_a : stb.stk acc = ones m := by rw [frb acc h23 h24 h25, hsta_a]
        obtain ⟨st', ex', em', ha'', hd'', ht1'', ht2'', fr'⟩ := ihm stb hstb_b hstb_a hbt1 hbt2
        have hblen : (sta.stk base).length = B := by rw [hsta_b]; simp [ones]
        refine ⟨st', (CmdExec.whileStep hne (ep.seq eb) ex').mono
          (by rw [hblen]; simp [stackOpCost]; nlinarith),
          by simp [em', emb, sta, applyStackOp], ha'', ?_, ht1'', ht2'', ?_⟩
        · rw [hd'', hbd, hsta_b]
          have hstad : sta.stk dst = st.stk dst := by simp [sta, applyStackOp, h23.symm]
          rw [hstad, ← List.append_assoc]
          congr 1
          simp only [ones, ← List.replicate_add]
          congr 1; ring
        · intro idx i1 i2 i3 i4; rw [fr' idx i1 i2 i3 i4, frb idx i2 i3 i4]; simp [sta, applyStackOp, i1]
    obtain ⟨st2, e2, em2, h2a, h2d, h2t1, h2t2, fr2⟩ := hmul (B ^ e) st1 h1b h1a h1t1 h1t2
    rw [h1d, List.append_nil] at h2d
    obtain ⟨st3, e3, em3, h3d, h3a, fr3⟩ := cRevMove_exec (f := f) (cf := cf) h23.symm st2
    have hpow_eq : B ^ e * B = B ^ (e + 1) := by rw [pow_succ]
    have h2d_len : (st2.stk dst).length = B ^ (e + 1) := by rw [h2d, hpow_eq]; simp [ones]
    have hbound : 60 * (e + 1) * (B + 1) ^ (e + 1) + 1 +
        (B ^ e * (40 * B + 15) + 1 + 1 + (10 * B ^ (e + 1) + 1)) ≤
        60 * (e + 1 + 1) * (B + 1) ^ (e + 1 + 1) := by
      have h1 : B ^ e ≤ (B + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ B) e
      have h2 : B ^ (e + 1) ≤ (B + 1) ^ (e + 1) := Nat.pow_le_pow_left (Nat.le_succ B) (e + 1)
      have h3 : (B + 1) ^ (e + 1) ≤ (B + 1) ^ (e + 2) := Nat.pow_le_pow_right (Nat.succ_pos B) (by omega)
      have h4 : 1 ≤ (B + 1) ^ (e + 1) := Nat.one_le_pow _ _ (Nat.succ_pos B)
      have h5 : B ^ e * (40 * B + 15) ≤ 40 * (B + 1) ^ (e + 1) := by
        calc B ^ e * (40 * B + 15) ≤ (B + 1) ^ e * (40 * (B + 1)) :=
              Nat.mul_le_mul h1 (by omega)
          _ = 40 * (B + 1) ^ (e + 1) := by rw [pow_succ]; ring
      have h6 : (B + 1) ^ (e + 1 + 1) = (B + 1) ^ (e + 1) * (B + 1) := pow_succ _ _
      nlinarith
    refine ⟨st3, (e1.seq (e2.seq e3)).mono (by rw [h2d_len]; exact hbound),
      by rw [em3, em2, em1],
      by rw [fr3 base h13 h12, fr2 base h12 h13 h14 h15, h1b],
      by rw [h3a, h2d, hpow_eq, h2a]; simp [ones],
      h3d,
      by rw [fr3 t1 h34.symm h24.symm, h2t1],
      by rw [fr3 t2 h35.symm h25.symm, h2t2],
      fun idx i1 i2 i3 i4 => by rw [fr3 idx i2 i1, fr2 idx i1 i2 i3 i4, fr1 idx i1 i2 i3 i4]⟩

lemma cRepeatCopy_exec {src dst t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ t1) (h14 : src ≠ t2)
    (h23 : dst ≠ t1) (h24 : dst ≠ t2) (h34 : t1 ≠ t2)
    (c : Nat) :
    ∀ (s : StackState K) (M : Nat),
      s.stk src = ones M → s.stk t1 = [] → s.stk t2 = [] →
      ∃ s', CmdExec f cf (cRepeatCopy src dst t1 t2 c) s s' (c * (40 * M + 15)) ∧
        s'.emitted = s.emitted ∧
        s'.stk dst = ones (c * M) ++ s.stk dst ∧
        s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
        (∀ idx, idx ≠ dst → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  induction c with
  | zero =>
    intro s _ _ ht1 ht2
    exact ⟨s, (CmdExec.skip s).mono (by omega), rfl, by simp [ones], ht1, ht2, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro s M hs ht1 ht2
    obtain ⟨st1, e1, em1, h1d, h1t1, h1t2, fr1⟩ := ih s M hs ht1 ht2
    have hst1_s : st1.stk src = ones M := by rw [fr1 src h12 h13 h14, hs]
    obtain ⟨st2, e2, em2, h2d, h2t1, h2t2, fr2⟩ := cPrependCopy_exec (f := f) (cf := cf)
      h12 h13 h14 h23 h24 h34 st1 h1t1 h1t2
    have hmlen : (st1.stk src).length = M := by rw [hst1_s]; simp [ones]
    refine ⟨st2, (e1.seq e2).mono (by rw [hmlen]; nlinarith), em2.trans em1, ?_, h2t1, h2t2, ?_⟩
    · rw [h2d, hst1_s, h1d, ← List.append_assoc]
      congr 1; simp only [ones, ← List.replicate_add]; congr 1; ring
    · intro idx i1 i2 i3; rw [fr2 idx i1 i2 i3, fr1 idx i1 i2 i3]

lemma cComputeBudget_exec {src dst base acc t1 t2 : Fin K}
    (h12 : src ≠ dst) (h13 : src ≠ base) (h14 : src ≠ acc) (h15 : src ≠ t1) (h16 : src ≠ t2)
    (h23 : dst ≠ base) (h24 : dst ≠ acc) (h25 : dst ≠ t1) (h26 : dst ≠ t2)
    (h34 : base ≠ acc) (h35 : base ≠ t1) (h36 : base ≠ t2)
    (h45 : acc ≠ t1) (h46 : acc ≠ t2) (h56 : t1 ≠ t2)
    (coeff exp : Nat) (s : StackState K) :
    ∃ s', CmdExec f cf (cComputeBudget coeff exp src dst base acc t1 t2) s s'
        ((60 * (exp + 1) * 2 ^ (exp + 1) + 55 * coeff + 60) * ((s.stk src).length + 1) ^ (exp + 1) +
          3 * ((s.stk dst).length + (s.stk base).length + (s.stk acc).length +
            (s.stk t1).length + (s.stk t2).length) + 40) ∧
      s'.emitted = s.emitted ∧
      s'.stk dst = ones (budget coeff exp (s.stk src).length) ∧
      s'.stk base = [] ∧ s'.stk acc = [] ∧ s'.stk t1 = [] ∧ s'.stk t2 = [] ∧
      (∀ idx, idx ≠ dst → idx ≠ base → idx ≠ acc → idx ≠ t1 → idx ≠ t2 → s'.stk idx = s.stk idx) := by
  obtain ⟨st1, e1, em1, h1d, fr1⟩ := cClear_exec (f := f) (cf := cf) dst s
  obtain ⟨st2, e2, em2, h2b, fr2⟩ := cClear_exec (f := f) (cf := cf) base st1
  obtain ⟨st3, e3, em3, h3a, fr3⟩ := cClear_exec (f := f) (cf := cf) acc st2
  obtain ⟨st4, e4, em4, h4t1, fr4⟩ := cClear_exec (f := f) (cf := cf) t1 st3
  obtain ⟨st5, e5, em5, h5t2, fr5⟩ := cClear_exec (f := f) (cf := cf) t2 st4
  -- Loop counting src.length into base and moving src reversed to t1
  have hcnt : ∀ (w : Bits) (st : StackState K), st.stk src = w →
      ∃ st', CmdExec f cf (.whileNE src (.branch src .skip
        (cSeqs [cPop src, cPush t1 false, cPush base true])
        (cSeqs [cPop src, cPush t1 true, cPush base true]))) st st' (13 * w.length + 1) ∧
        st'.emitted = st.emitted ∧
        st'.stk src = [] ∧
        st'.stk t1 = w.reverse ++ st.stk t1 ∧
        st'.stk base = ones w.length ++ st.stk base ∧
        (∀ idx, idx ≠ src → idx ≠ t1 → idx ≠ base → st'.stk idx = st.stk idx) := by
    intro w
    induction w with
    | nil => intro st hw; exact ⟨st, CmdExec.whileEmpty hw, rfl, hw, by simp, by simp [ones], fun _ _ _ _ => rfl⟩
    | cons b wr ih =>
      intro st hw
      have hne : st.stk src ≠ [] := by rw [hw]; simp
      set sta := applyStackOp f (.push base true) (applyStackOp f (.push t1 b) (applyStackOp f (.pop src) st))
      have hbr : CmdExec f cf (.branch src .skip
          (cSeqs [cPop src, cPush t1 false, cPush base true])
          (cSeqs [cPop src, cPush t1 true, cPush base true])) st sta 10 := by
        have es := (CmdExec.op (f := f) (cf := cf) (.pop src) st).seq
          ((CmdExec.op (f := f) (cf := cf) (.push t1 b) _).seq (CmdExec.op (f := f) (cf := cf) (.push base true) _))
        cases b
        · exact (CmdExec.branchFalse hw es).mono (by simp [stackOpCost])
        · exact (CmdExec.branchTrue hw es).mono (by simp [stackOpCost])
      have hsta_s : sta.stk src = wr := by simp [sta, applyStackOp, h13, h15, hw]
      obtain ⟨st', ex', em', hs', ht1', hb', fr'⟩ := ih sta hsta_s
      refine ⟨st', (CmdExec.whileStep hne hbr ex').mono (by simp; omega),
        by simp [em', sta, applyStackOp], hs',
        by rw [ht1']; simp [sta, applyStackOp, h35.symm, h15.symm],
        by
          rw [hb']
          have hst_b : sta.stk base = true :: st.stk base := by
            simp [sta, applyStackOp, h35, h13.symm]
          rw [hst_b]
          simp only [ones, List.length_cons, List.replicate_succ, List.cons_append]
          rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append],
        fun idx i1 i2 i3 => by rw [fr' idx i1 i2 i3]; simp [sta, applyStackOp, i1, i2, i3]⟩
  have hst5_s : st5.stk src = s.stk src := by
    rw [fr5 src h16, fr4 src h15, fr3 src h14, fr2 src h13, fr1 src h12]
  have hst5_b : st5.stk base = [] := by rw [fr5 base h36, fr4 base h35, fr3 base h34, h2b]
  have hst5_a : st5.stk acc = [] := by rw [fr5 acc h46, fr4 acc h45, h3a]
  have hst5_d : st5.stk dst = [] := by rw [fr5 dst h26, fr4 dst h25, fr3 dst h24, fr2 dst h23, h1d]
  have hst5_t1 : st5.stk t1 = [] := by rw [fr5 t1 h56, h4t1]
  obtain ⟨st6, e6, em6, h6s, h6t1, h6b, fr6⟩ := hcnt (s.stk src) st5 hst5_s
  obtain ⟨st7, e7, em7, h7t1, h7s, fr7⟩ := cRevMove_exec (f := f) (cf := cf) h15.symm st6
  have e8 := CmdExec.op (f := f) (cf := cf) (.push base true) st7
  set st8 := applyStackOp f (.push base true) st7
  have e9 := CmdExec.op (f := f) (cf := cf) (.push acc true) st8
  set st9 := applyStackOp f (.push acc true) st8
  set N := (s.stk src).length
  have hst9_b : st9.stk base = ones (N + 1) := by
    simp [st9, st8, applyStackOp, h34, fr7 base h35 h13.symm, h6b, hst5_b, ones, List.replicate_succ]
  have hst9_a : st9.stk acc = ones 1 := by
    simp [st9, st8, applyStackOp, h34.symm, fr7 acc h45 h14.symm, fr6 acc h14.symm h45 h34.symm, hst5_a, ones]
  have hst9_d : st9.stk dst = [] := by
    simp [st9, st8, applyStackOp, h24, h23, fr7 dst h25 h12.symm, fr6 dst h12.symm h25 h23, hst5_d]
  have hst9_t1 : st9.stk t1 = [] := by simp [st9, st8, applyStackOp, h45.symm, h35.symm, h7t1]
  have hst9_t2 : st9.stk t2 = [] := by
    simp [st9, st8, applyStackOp, h46.symm, h36.symm, fr7 t2 h56.symm h16.symm, fr6 t2 h16.symm h56.symm h36.symm, h5t2]
  obtain ⟨st10, e10, em10, h10b, h10a, h10d, h10t1, h10t2, fr10⟩ :=
    cPowLoop_exec (f := f) (cf := cf) h34 h23.symm h35 h36 h24.symm h45 h46 h25 h26 h56
      exp st9 (N + 1) hst9_b hst9_a hst9_d hst9_t1 hst9_t2
  obtain ⟨st11, e11, em11, h11d, h11t1, h11t2, fr11⟩ :=
    cRepeatCopy_exec (f := f) (cf := cf) h24.symm h45 h46 h25 h26 h56
      coeff st10 ((N + 1) ^ exp) h10a h10t1 h10t2
  obtain ⟨st12, e12, em12, h12b, fr12⟩ := cClear_exec (f := f) (cf := cf) base st11
  obtain ⟨st13, e13, em13, h13a, fr13⟩ := cClear_exec (f := f) (cf := cf) acc st12
  have hst1_b : st1.stk base = s.stk base := fr1 base h23.symm
  have hst2_a : st2.stk acc = s.stk acc := by rw [fr2 acc h34.symm, fr1 acc h24.symm]
  have hst3_t1 : st3.stk t1 = s.stk t1 := by rw [fr3 t1 h45.symm, fr2 t1 h35.symm, fr1 t1 h25.symm]
  have hst4_t2 : st4.stk t2 = s.stk t2 := by rw [fr4 t2 h56.symm, fr3 t2 h46.symm, fr2 t2 h36.symm, fr1 t2 h26.symm]
  have h6t1_len : (st6.stk t1).length = N := by rw [h6t1, hst5_t1]; simp [N]
  have h11b_len : (st11.stk base).length = N + 1 := by rw [fr11 base h23.symm h35 h36, h10b]; simp [ones]
  have h12a_len : (st12.stk acc).length = (N + 1) ^ exp := by
    rw [fr12 acc h34.symm, fr11 acc h24.symm h45 h46, h10a]; simp [ones]
  have hpow_ge1 : 1 ≤ (N + 1) ^ exp := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have hpow_le : (N + 1) ^ exp ≤ (N + 1) ^ (exp + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hN_le : N + 1 ≤ (N + 1) ^ (exp + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.succ_le_succ (Nat.zero_le exp))
  have hpow_s : (N + 1) ^ (exp + 1) = (N + 1) ^ exp * (N + 1) := pow_succ _ _
  have hstep_b : 13 * N + 1 + (10 * N + 1) + 60 * (exp + 1) * ((N + 1) + 1) ^ (exp + 1) ≥ 0 := Nat.zero_le _
  -- Wait: cPowLoop used B = N + 1, so its bound is 60*(exp+1)*(N+2)^(exp+1)!
  -- We can keep the cleaner bound directly via (N+1) by adjusting cComputeBudget's bound or cPowLoop's bound!
  refine ⟨st13, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq e13)))))))))))).mono ?_,
    by simp [em13, em12, em11, em10, st9, st8, applyStackOp, em7, em6, em5, em4, em3, em2, em1],
    by rw [fr13 dst h24, fr12 dst h23, h11d, h10d]; simp [budget, N],
    by rw [fr13 base h34, h12b],
    h13a,
    by rw [fr13 t1 h45.symm, fr12 t1 h35.symm, h11t1],
    by rw [fr13 t2 h46.symm, fr12 t2 h36.symm, h11t2],
    ?_⟩
  · rw [hst1_b, hst2_a, hst3_t1, hst4_t2, h6t1_len, h11b_len, h12a_len]
    simp only [stackOpCost]
    have hpow2 : (N + 1 + 1) ^ (exp + 1) ≤ 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) (exp + 1)
    have h1 : 60 * (exp + 1) * (N + 1 + 1) ^ (exp + 1) ≤
        60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by
      calc 60 * (exp + 1) * (N + 1 + 1) ^ (exp + 1)
          ≤ 60 * (exp + 1) * (2 ^ (exp + 1) * (N + 1) ^ (exp + 1)) := Nat.mul_le_mul_left _ hpow2
        _ = 60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) := by ring
    have h2 : coeff * (40 * (N + 1) ^ exp + 15) ≤ 55 * coeff * (N + 1) ^ (exp + 1) := by
      have : 40 * (N + 1) ^ exp + 15 ≤ 55 * (N + 1) ^ (exp + 1) := by nlinarith
      calc coeff * (40 * (N + 1) ^ exp + 15)
          ≤ coeff * (55 * (N + 1) ^ (exp + 1)) := Nat.mul_le_mul_left _ this
        _ = 55 * coeff * (N + 1) ^ (exp + 1) := by ring
    have h3 : 13 * N + 10 * N + 3 * (N + 1) + 3 * (N + 1) ^ exp ≤ 60 * (N + 1) ^ (exp + 1) := by nlinarith
    have h4 : (60 * (exp + 1) * 2 ^ (exp + 1) + 55 * coeff + 60) * (N + 1) ^ (exp + 1) =
        60 * (exp + 1) * 2 ^ (exp + 1) * (N + 1) ^ (exp + 1) +
        55 * coeff * (N + 1) ^ (exp + 1) + 60 * (N + 1) ^ (exp + 1) := by ring
    linarith
  · intro idx i1 i2 i3 i4 i5
    rw [fr13 idx i3, fr12 idx i2, fr11 idx i1 i4 i5, fr10 idx i3 i1 i4 i5]
    simp only [st9, st8, applyStackOp, Function.update_of_ne i3, Function.update_of_ne i2]
    by_cases his : idx = src
    · subst his; rw [h7s, h6t1, hst5_t1, h6s]; simp [N]
    · rw [fr7 idx i4 his, fr6 idx his i4 i2, fr5 idx i5, fr4 idx i4, fr3 idx i3, fr2 idx i2, fr1 idx i1]

end MacroSpecs

-- ============================================================
-- LAYER 4: H4 Program, Pure Specs, Hoare Proofs, and H4 Assembly
-- ============================================================

-- Stack layout (K = 26)
def sIn    : Fin 26 := 0
def sM     : Fin 26 := 1
def sK     : Fin 26 := 2
def sP     : Fin 26 := 3
def sPairs : Fin 26 := 4
def sA     : Fin 26 := 5
def sN     : Fin 26 := 6
def sU     : Fin 26 := 7
def sW     : Fin 26 := 8
def sR     : Fin 26 := 9
def sH     : Fin 26 := 10
def sZ     : Fin 26 := 11
def sB     : Fin 26 := 12
def sRB    : Fin 26 := 13
def sOutS  : Fin 26 := 14
def sY1    : Fin 26 := 15
def sY2    : Fin 26 := 16
def sV     : Fin 26 := 17
def sCand  : Fin 26 := 18
def sDig   : Fin 26 := 19
def sInner : Fin 26 := 20
def sT1    : Fin 26 := 21
def sT2    : Fin 26 := 22
def sT3    : Fin 26 := 23
def sFlag  : Fin 26 := 24
def sLF    : Fin 26 := 25

-- Control-flow helper lemmas
lemma cIfFlag_exec_true {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {fl : Fin K} {body : Cmd K} {s s' : StackState K} {b : Nat}
    (hfl : s.stk fl = [true]) (hb : CmdExec f cf body s s' b) :
    CmdExec f cf (cIfFlag fl body) s s' (b + 2) :=
  CmdExec.branchTrue hfl hb

lemma cIfFlag_exec_false {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {fl : Fin K} {body : Cmd K} {s : StackState K}
    (hfl : s.stk fl = []) :
    CmdExec f cf (cIfFlag fl body) s s 2 :=
  CmdExec.branchEmpty hfl (CmdExec.skip s)

lemma cIfEmpty_exec_empty {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s s' : StackState K} {b : Nat}
    (hi : s.stk i = []) (hb : CmdExec f cf body s s' b) :
    CmdExec f cf (.branch i body .skip .skip) s s' (b + 2) :=
  CmdExec.branchEmpty hi hb

lemma cIfEmpty_exec_ne {K : Nat} {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}
    {i : Fin K} {body : Cmd K} {s : StackState K}
    (hi : s.stk i ≠ []) :
    CmdExec f cf (.branch i body .skip .skip) s s 2 := by
  obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hi
  cases b
  · exact CmdExec.branchFalse hb (CmdExec.skip s)
  · exact CmdExec.branchTrue hb (CmdExec.skip s)

-- Pure specifications
def packPairs (ps : List (Bits × Bits)) : Bits :=
  ps.flatMap fun p => pack [p.1, p.2]

lemma packPairs_nil : packPairs [] = [] := rfl

lemma packPairs_cons (u d : Bits) (ps : List (Bits × Bits)) :
    packPairs ((u, d) :: ps) = pack [u] ++ pack [d] ++ packPairs ps := by
  simp [packPairs, pack, List.append_assoc]

lemma packPairs_append (ps qs : List (Bits × Bits)) :
    packPairs (ps ++ qs) = packPairs ps ++ packPairs qs := by
  simp [packPairs, List.flatMap_append]

lemma packPairs_length_le (ps : List (Bits × Bits)) (B : Nat)
    (hB : ∀ p ∈ ps, p.1.length + p.2.length ≤ B) :
    (packPairs ps).length ≤ ps.length * (2 * B + 2) := by
  induction ps with
  | nil => simp [packPairs]
  | cons p rest ih =>
    have hp := hB p (by simp)
    have hrest := ih (fun q hq => hB q (by simp [hq]))
    rw [packPairs_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, pack, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ones, List.length_replicate]
    nlinarith

def trBits (F : Bits → Bits) (m : Nat) (k : Bits) (x : Bits) : List Bits :=
  List.zipWith (fun v e => v ++ [e])
    (x.scanl (fun v e => F (pack [ones m, k, v ++ [e]])) (ones m)) x

def tracePairsAux (F : Bits → Bits) (m : Nat) (k : Bits) :
    Bits → Bits → List (Bits × Bits) → List (Bits × Bits)
  | _, [], acc => acc
  | v, b :: rest, acc =>
    let cand := v ++ [b]
    let dig := F (pack [ones m, k, cand])
    tracePairsAux F m k dig rest ((cand, dig) :: acc)

lemma tracePairsAux_append (F : Bits → Bits) (m : Nat) (k : Bits)
    (v y : Bits) (acc1 acc2 : List (Bits × Bits)) :
    tracePairsAux F m k v y (acc1 ++ acc2) = tracePairsAux F m k v y acc1 ++ acc2 := by
  induction y generalizing v acc1 with
  | nil => rfl
  | cons b rest ih =>
    simp only [tracePairsAux]
    exact ih _ ((v ++ [b], F (pack [ones m, k, v ++ [b]])) :: acc1)

lemma tracePairsAux_length (F : Bits → Bits) (m : Nat) (k : Bits)
    (v y : Bits) (acc : List (Bits × Bits)) :
    (tracePairsAux F m k v y acc).length = y.length + acc.length := by
  induction y generalizing v acc with
  | nil => simp [tracePairsAux]
  | cons b rest ih =>
    simp only [tracePairsAux, ih, List.length_cons]
    omega

lemma tracePairsAux_map_fst (F : Bits → Bits) (m : Nat) (k : Bits)
    (v y : Bits) (acc : List (Bits × Bits)) :
    (tracePairsAux F m k v y acc).map Prod.fst =
      (List.zipWith (fun u e => u ++ [e])
        (y.scanl (fun u e => F (pack [ones m, k, u ++ [e]])) v) y).reverse ++ acc.map Prod.fst := by
  induction y generalizing v acc with
  | nil => simp [tracePairsAux]
  | cons b rest ih =>
    simp only [tracePairsAux, List.scanl_cons, List.zipWith_cons_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    rw [ih]
    rfl

lemma tracePairsAux_mem_spec (F : Bits → Bits)
    (hF_len : ∀ m k x, x.length = m + 1 → (F (pack [ones m, k, x])).length = m)
    (m : Nat) (k v y : Bits) (hv : v.length = m)
    (acc : List (Bits × Bits))
    (hacc : ∀ p ∈ acc, p.1.length = m + 1 ∧ p.2 = F (pack [ones m, k, p.1])) :
    ∀ p ∈ tracePairsAux F m k v y acc, p.1.length = m + 1 ∧ p.2 = F (pack [ones m, k, p.1]) := by
  induction y generalizing v acc with
  | nil => exact hacc
  | cons b rest ih =>
    simp only [tracePairsAux]
    have hclen : (v ++ [b]).length = m + 1 := by simp [hv]
    have hdiglen : (F (pack [ones m, k, v ++ [b]])).length = m := hF_len m k (v ++ [b]) hclen
    refine ih _ hdiglen _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hclen, rfl⟩
    · exact hacc p hp'

def unpackExact : Nat → Bits → Option (List Bits)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, bs =>
    match unpackOneSpec bs with
    | some (w, rest) => (unpackExact n rest).map (w :: ·)
    | none => none

lemma unpackExact_pack (xs : List Bits) : unpackExact xs.length (pack xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, unpackExact, unpackOneSpec_pack_append, ih, Option.map_some]

def pairsOfA (F fS : Bits → Bits) (s_coeff s_exp m : Nat) (k a : Bits) : List (Bits × Bits) :=
  match unpackExact 5 a with
  | some [n_ones, u, w, r, h_n] =>
    let mid := u ++ pack [k] ++ w
    let z := pack [n_ones, mid, h_n]
    let b := budget s_coeff s_exp z.length
    if b ≤ r.length then
      let rb := r.take b
      let outS := fS (pack [z, rb])
      match unpackExact 2 outS with
      | some [y1, y2] =>
        tracePairsAux F m k (ones m) y2 (tracePairsAux F m k (ones m) y1 [])
      | _ => []
    else []
  | _ => []

lemma pairsOfA_mem_spec (F fS : Bits → Bits)
    (hF_len : ∀ m k x, x.length = m + 1 → (F (pack [ones m, k, x])).length = m)
    (s_coeff s_exp m : Nat) (k a : Bits) :
    ∀ p ∈ pairsOfA F fS s_coeff s_exp m k a,
      p.1.length = m + 1 ∧ p.2 = F (pack [ones m, k, p.1]) := by
  unfold pairsOfA
  cases unpackExact 5 a with
  | none => intro p hp; cases hp
  | some xs =>
    match xs with
    | [n_ones, u, w, r, h_n] =>
      dsimp only
      split_ifs with hle
      · cases unpackExact 2 (fS (pack [pack [n_ones, u ++ pack [k] ++ w, h_n], r.take (budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length)])) with
        | none => intro p hp; cases hp
        | some ys =>
          match ys with
          | [y1, y2] =>
            dsimp only
            have h1 := tracePairsAux_mem_spec F hF_len m k (ones m) y1 (by simp [ones]) [] (by intro p hp; cases hp)
            exact tracePairsAux_mem_spec F hF_len m k (ones m) y2 (by simp [ones]) _ h1
          | [] | [_] | _ :: _ :: _ :: _ => intro p hp; cases hp
      · intro p hp; cases hp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      intro p hp; cases hp

def pairsOfList (F fS : Bits → Bits) (s_coeff s_exp m : Nat) (k : Bits) :
    List Bits → List (Bits × Bits) → List (Bits × Bits)
  | [], acc => acc
  | a :: rest, acc => pairsOfList F fS s_coeff s_exp m k rest (pairsOfA F fS s_coeff s_exp m k a ++ acc)

lemma pairsOfList_mem (F fS : Bits → Bits) (s_coeff s_exp m : Nat) (k : Bits)
    (As : List Bits) (acc : List (Bits × Bits)) (p : Bits × Bits) :
    p ∈ pairsOfList F fS s_coeff s_exp m k As acc ↔
      p ∈ acc ∨ ∃ a ∈ As, p ∈ pairsOfA F fS s_coeff s_exp m k a := by
  induction As generalizing acc with
  | nil => simp [pairsOfList]
  | cons a rest ih =>
    simp only [pairsOfList, ih, List.mem_append, List.mem_cons]
    constructor
    · rintro ((hp | hp) | ⟨a', ha', hp⟩)
      · exact Or.inr ⟨a, Or.inl rfl, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨a', Or.inr ha', hp⟩
    · rintro (hp | ⟨a', rfl | ha', hp⟩)
      · exact Or.inl (Or.inr hp)
      · exact Or.inl (Or.inl hp)
      · exact Or.inr ⟨a', ha', hp⟩

def unpackListFuel : Nat → Bits → List Bits
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, bs =>
    match unpackOneSpec bs with
    | some (w, rest) => w :: unpackListFuel n rest
    | none => []

lemma unpackListFuel_pack (As : List Bits) :
    ∀ n, As.length ≤ n → unpackListFuel n (pack As) = As := by
  induction As with
  | nil =>
    intro n _; cases n <;> rfl
  | cons a rest ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      have hne : pack (a :: rest) ≠ [] := by
        simp [pack, ones]
      cases hpk : pack (a :: rest) with
      | nil => exact (hne hpk).elim
      | cons b bs =>
        have hspec : unpackOneSpec (b :: bs) = some (a, pack rest) := by
          rw [← hpk]; exact unpackOneSpec_pack_append a rest
        simp only [unpackListFuel, hspec, ih m (by simp at hn; omega)]

lemma pack_length_ge_len (As : List Bits) : As.length ≤ (pack As).length := by
  induction As with
  | nil => simp [pack]
  | cons a rest ih =>
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons, ones,
      List.length_replicate] at ih ⊢
    omega

def hasCollision (ps : List (Bits × Bits)) : Prop :=
  ∃ p1 ∈ ps, ∃ p2 ∈ ps, p1.1 ≠ p2.1 ∧ p1.2 = p2.2

-- ============================================================
-- H4 Cmd 26 Programs
-- ============================================================

def cRunTrace (sY : Fin 26) : Cmd 26 :=
  .seq (cCopyTo sM sV sT1 sT2)
    (.whileNE sY (cSeqs [
      cClear sCand,
      .branch sY .skip (.seq (cPop sY) (cPush sCand false)) (.seq (cPop sY) (cPush sCand true)),
      cPrependCopy sV sCand sT1 sT2,
      cClear sT3,
      cPrependPack sCand sT3 sT1 sT2,
      cPrependPack sK sT3 sT1 sT2,
      cPrependPack sM sT3 sT1 sT2,
      cCallFwd 0 sT3 sDig sT1,
      cPrependPack sDig sPairs sT1 sT2,
      cPrependPack sCand sPairs sT1 sT2,
      cCopyTo sDig sV sT1 sT2
    ]))

def cProcessAOracle : Cmd 26 :=
  cIfFlag sFlag (cSeqs [
    cClear sT3,
    cPrependPack sRB sT3 sT1 sT2,
    cPrependPack sZ sT3 sT1 sT2,
    cCallFwd 1 sT3 sOutS sT1,
    cUnpackOne sOutS sY1 sFlag sT1 sT2 sLF,
    cIfFlag sFlag (cSeqs [
      cUnpackOne sOutS sY2 sFlag sT1 sT2 sLF,
      cIfFlag sFlag (.branch sOutS (.seq (cRunTrace sY1) (cRunTrace sY2)) .skip .skip)
    ])
  ])

def cProcessABody (s_coeff s_exp : Nat) : Cmd 26 :=
  cSeqs [
    cClear sT3,
    cPrependCopy sW sT3 sT1 sT2,
    cPrependPack sK sT3 sT1 sT2,
    cPrependCopy sU sT3 sT1 sT2,
    cClear sZ,
    cPrependPack sH sZ sT1 sT2,
    cPrependPack sT3 sZ sT1 sT2,
    cPrependPack sN sZ sT1 sT2,
    cComputeBudget s_coeff s_exp sZ sB sY1 sY2 sT1 sT2,
    cTakePrefix sR sB sRB sFlag sT1,
    cProcessAOracle
  ]

def cProcessA (s_coeff s_exp : Nat) : Cmd 26 :=
  .seq (cUnpackOne sA sN sFlag sT1 sT2 sLF) (cIfFlag sFlag (
    .seq (cUnpackOne sA sU sFlag sT1 sT2 sLF) (cIfFlag sFlag (
      .seq (cUnpackOne sA sW sFlag sT1 sT2 sLF) (cIfFlag sFlag (
        .seq (cUnpackOne sA sR sFlag sT1 sT2 sLF) (cIfFlag sFlag (
          .seq (cUnpackOne sA sH sFlag sT1 sT2 sLF) (cIfFlag sFlag (
            .branch sA (cProcessABody s_coeff s_exp) .skip .skip
          ))
        ))
      ))
    ))
  ))

def cInnerSearch : Cmd 26 :=
  .whileNE sInner (cSeqs [
    cUnpackOne sInner sY1 sFlag sT1 sT2 sLF,
    .branch sFlag (cClear sInner) (cClear sInner) (cSeqs [
      cUnpackOne sInner sY2 sFlag sT1 sT2 sLF,
      .branch sFlag (cClear sInner) (cClear sInner) (cSeqs [
        cEqStacks sU sY1 sFlag sT1 sT2 sLF,
        .branch sFlag (cSeqs [
          cEqStacks sW sY2 sFlag sT1 sT2 sLF,
          cIfFlag sFlag (cSeqs [
            cClear sT3,
            cPrependPack sY1 sT3 sT1 sT2,
            cPrependPack sU sT3 sT1 sT2,
            cEmitStack sT3,
            cClear sInner,
            cClear sPairs
          ])
        ]) .skip .skip
      ])
    ])
  ])

def cSearchPairs : Cmd 26 :=
  .whileNE sPairs (cSeqs [
    cUnpackOne sPairs sU sFlag sT1 sT2 sLF,
    .branch sFlag (cClear sPairs) (cClear sPairs) (cSeqs [
      cUnpackOne sPairs sW sFlag sT1 sT2 sLF,
      .branch sFlag (cClear sPairs) (cClear sPairs) (cSeqs [
        cCopyTo sPairs sInner sT1 sT2,
        cInnerSearch
      ])
    ])
  ])

def cH4Prog (s_coeff s_exp : Nat) : Cmd 26 :=
  .seq (cUnpackOne sIn sM sFlag sT1 sT2 sLF) (cIfFlag sFlag (
    .seq (cUnpackOne sIn sK sFlag sT1 sT2 sLF) (cIfFlag sFlag (
      .seq (cUnpackOne sIn sP sFlag sT1 sT2 sLF) (cIfFlag sFlag (
        .branch sIn (cSeqs [
          cCheckAllOnes sM sFlag sT1,
          cIfFlag sFlag (cSeqs [
            .whileNE sP (cSeqs [
              cUnpackOne sP sA sFlag sT1 sT2 sLF,
              .branch sFlag (cClear sP) (cClear sP) (cProcessA s_coeff s_exp)
            ]),
            cSearchPairs
          ])
        ]) .skip .skip
      ))
    ))
  ))

-- ============================================================
-- Hoare Specifications for H4 Subroutines
-- ============================================================

section H4Specs

variable {f : Fin 2 → Bits → Bits} {cf : Fin 2 → Nat → Nat}

def CleanWork (s : StackState 26) (B : Nat) : Prop :=
  s.stk sT1 = [] ∧ s.stk sT2 = [] ∧ s.stk sLF = [] ∧
  ∀ i : Fin 26, i ≠ sIn → i ≠ sM → i ≠ sK → i ≠ sP → i ≠ sPairs → (s.stk i).length ≤ B

lemma CleanWork.mono {s : StackState 26} {B1 B2 : Nat} (h : CleanWork s B1) (hle : B1 ≤ B2) :
    CleanWork s B2 :=
  ⟨h.1, h.2.1, h.2.2.1, fun i h1 h2 h3 h4 h5 => (h.2.2.2 i h1 h2 h3 h4 h5).trans hle⟩

def h4CopyTo (src dst t1 t2 : Fin 26) (s : StackState 26)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cCopyTo_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h4PrependCopy (src dst t1 t2 : Fin 26) (s : StackState 26)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cPrependCopy_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h4PrependPack (src dst t1 t2 : Fin 26) (s : StackState 26)
    (ht1 : s.stk t1 = []) (ht2 : s.stk t2 = [])
    (h12 : src ≠ dst := by decide) (h13 : src ≠ t1 := by decide) (h14 : src ≠ t2 := by decide)
    (h23 : dst ≠ t1 := by decide) (h24 : dst ≠ t2 := by decide) (h34 : t1 ≠ t2 := by decide) :=
  cPrependPack_exec (f := f) (cf := cf) h12 h13 h14 h23 h24 h34 s ht1 ht2

def h4CallFwd (o : Fin 2) (inp out t1 : Fin 26) (s : StackState 26)
    (h12 : inp ≠ out := by decide) (h13 : inp ≠ t1 := by decide) (h23 : out ≠ t1 := by decide) :=
  cCallFwd_exec (f := f) (cf := cf) (o := o) h12 h13 h23 s

def h4CheckAllOnes (src flag t1 : Fin 26) (s : StackState 26)
    (h12 : src ≠ flag := by decide) (h13 : src ≠ t1 := by decide) (h23 : flag ≠ t1 := by decide) :=
  cCheckAllOnes_exec (f := f) (cf := cf) h12 h13 h23 s

def h4TakePrefix (src cnt dst flag t1 : Fin 26) (s : StackState 26)
    (h12 : src ≠ cnt := by decide) (h13 : src ≠ dst := by decide) (h14 : src ≠ flag := by decide) (h15 : src ≠ t1 := by decide)
    (h23 : cnt ≠ dst := by decide) (h24 : cnt ≠ flag := by decide) (h25 : cnt ≠ t1 := by decide)
    (h34 : dst ≠ flag := by decide) (h35 : dst ≠ t1 := by decide) (h45 : flag ≠ t1 := by decide) :=
  cTakePrefix_exec (f := f) (cf := cf) h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s

def h4ComputeBudget (coeff exp : Nat) (src dst base acc t1 t2 : Fin 26) (s : StackState 26)
    (h12 : src ≠ dst := by decide) (h13 : src ≠ base := by decide) (h14 : src ≠ acc := by decide) (h15 : src ≠ t1 := by decide) (h16 : src ≠ t2 := by decide)
    (h23 : dst ≠ base := by decide) (h24 : dst ≠ acc := by decide) (h25 : dst ≠ t1 := by decide) (h26 : dst ≠ t2 := by decide)
    (h34 : base ≠ acc := by decide) (h35 : base ≠ t1 := by decide) (h36 : base ≠ t2 := by decide)
    (h45 : acc ≠ t1 := by decide) (h46 : acc ≠ t2 := by decide) (h56 : t1 ≠ t2 := by decide) :=
  cComputeBudget_exec (f := f) (cf := cf) h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 coeff exp s

def h4UnpackOne (src dst flag t1 t2 lf : Fin 26) (s : StackState 26)
    (h12 : src ≠ dst := by decide) (h13 : src ≠ flag := by decide) (h14 : src ≠ t1 := by decide) (h15 : src ≠ t2 := by decide) (h16 : src ≠ lf := by decide)
    (h23 : dst ≠ flag := by decide) (h24 : dst ≠ t1 := by decide) (h25 : dst ≠ t2 := by decide) (h26 : dst ≠ lf := by decide)
    (h34 : flag ≠ t1 := by decide) (h35 : flag ≠ t2 := by decide) (h36 : flag ≠ lf := by decide)
    (h45 : t1 ≠ t2 := by decide) (h46 : t1 ≠ lf := by decide) (h56 : t2 ≠ lf := by decide) :=
  cUnpackOne_exec (f := f) (cf := cf) h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 s

def h4EqStacks (s1 s2 flag t1 t2 lf : Fin 26) (s : StackState 26)
    (h12 : s1 ≠ s2 := by decide) (h13 : s1 ≠ flag := by decide) (h14 : s1 ≠ t1 := by decide) (h15 : s1 ≠ t2 := by decide) (h16 : s1 ≠ lf := by decide)
    (h23 : s2 ≠ flag := by decide) (h24 : s2 ≠ t1 := by decide) (h25 : s2 ≠ t2 := by decide) (h26 : s2 ≠ lf := by decide)
    (h34 : flag ≠ t1 := by decide) (h35 : flag ≠ t2 := by decide) (h36 : flag ≠ lf := by decide)
    (h45 : t1 ≠ t2 := by decide) (h46 : t1 ≠ lf := by decide) (h56 : t2 ≠ lf := by decide) :=
  cEqStacks_exec (f := f) (cf := cf) h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 s

lemma unpackExact_length_sum : ∀ n bs xs, unpackExact n bs = some xs →
    (xs.map List.length).sum ≤ bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs xs h
    cases bs with
    | nil => simp [unpackExact] at h; subst h; simp
    | cons _ _ => simp [unpackExact] at h
  | succ n ih =>
    intro bs xs h
    simp only [unpackExact] at h
    cases hu : unpackOneSpec bs with
    | none => rw [hu] at h; simp at h
    | some p =>
      rcases p with ⟨w, rest⟩
      rw [hu] at h; dsimp only at h
      cases h2 : unpackExact n rest with
      | none => rw [h2] at h; simp at h
      | some ys =>
        rw [h2] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hl1 := unpackOneSpec_some_length hu
        have hl2 := ih rest ys h2
        simp only [List.map_cons, List.sum_cons]; omega

lemma cRunTrace_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    {sY : Fin 26}
    (hyM : sY ≠ sM) (hyK : sY ≠ sK) (hyP : sY ≠ sPairs)
    (hyV : sY ≠ sV) (hyC : sY ≠ sCand) (hyD : sY ≠ sDig)
    (hyT1 : sY ≠ sT1) (hyT2 : sY ≠ sT2) (hyT3 : sY ≠ sT3)
    {m B : Nat} {k y : Bits} {acc : List (Bits × Bits)}
    (hmB : m + 1 ≤ B) (s : StackState 26)
    (hsM : s.stk sM = ones m) (hsK : s.stk sK = k)
    (hsY : s.stk sY = y) (hsPairs : s.stk sPairs = packPairs acc)
    (hsT1 : s.stk sT1 = []) (hsT2 : s.stk sT2 = [])
    (hV : (s.stk sV).length ≤ B) (hC : (s.stk sCand).length ≤ B)
    (hD : (s.stk sDig).length ≤ B) (hT3 : (s.stk sT3).length ≤ B) :
    ∃ s', CmdExec f cf (cRunTrace sY) s s'
        (y.length * (cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300) +
          40 * m + 3 * B + 20) ∧
      s'.emitted = s.emitted ∧
      s'.stk sY = [] ∧
      s'.stk sPairs = packPairs (tracePairsAux (f 0) m k (ones m) y acc) ∧
      s'.stk sT1 = [] ∧ s'.stk sT2 = [] ∧
      (s'.stk sV).length ≤ B ∧ (s'.stk sCand).length ≤ B ∧
      (s'.stk sDig).length ≤ B ∧ (s'.stk sT3).length ≤ B ∧
      (∀ idx, idx ≠ sY → idx ≠ sPairs → idx ≠ sV → idx ≠ sCand → idx ≠ sDig →
        idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → s'.stk idx = s.stk idx) := by
  -- Step 1: cCopyTo sM sV sT1 sT2
  obtain ⟨st1, e1, em1, h1V, h1T1, h1T2, fr1⟩ := h4CopyTo (f := f) (cf := cf) sM sV sT1 sT2 s hsT1 hsT2
  -- Step 2: loop over y
  have hloop : ∀ (rem : Bits) (v : Bits) (ac : List (Bits × Bits)) (st : StackState 26),
      v.length = m →
      st.stk sM = ones m → st.stk sK = k → st.stk sY = rem →
      st.stk sV = v → st.stk sPairs = packPairs ac →
      st.stk sT1 = [] → st.stk sT2 = [] →
      (st.stk sCand).length ≤ B → (st.stk sDig).length ≤ B → (st.stk sT3).length ≤ B →
      ∃ st', CmdExec f cf (.whileNE sY (cSeqs [
          cClear sCand,
          .branch sY .skip (.seq (cPop sY) (cPush sCand false)) (.seq (cPop sY) (cPush sCand true)),
          cPrependCopy sV sCand sT1 sT2,
          cClear sT3,
          cPrependPack sCand sT3 sT1 sT2,
          cPrependPack sK sT3 sT1 sT2,
          cPrependPack sM sT3 sT1 sT2,
          cCallFwd 0 sT3 sDig sT1,
          cPrependPack sDig sPairs sT1 sT2,
          cPrependPack sCand sPairs sT1 sT2,
          cCopyTo sDig sV sT1 sT2
        ])) st st'
          (rem.length * (cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300) + 1) ∧
        st'.emitted = st.emitted ∧
        st'.stk sY = [] ∧
        st'.stk sPairs = packPairs (tracePairsAux (f 0) m k v rem ac) ∧
        st'.stk sT1 = [] ∧ st'.stk sT2 = [] ∧
        (st'.stk sV).length ≤ B ∧ (st'.stk sCand).length ≤ B ∧
        (st'.stk sDig).length ≤ B ∧ (st'.stk sT3).length ≤ B ∧
        (∀ idx, idx ≠ sY → idx ≠ sPairs → idx ≠ sV → idx ≠ sCand → idx ≠ sDig →
          idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → st'.stk idx = st.stk idx) := by
    intro rem
    induction rem with
    | nil =>
      intro v ac st hv _ _ hsy hsv hsp ht1 ht2 hc hd ht3
      exact ⟨st, (CmdExec.whileEmpty hsy).mono (by omega), rfl, hsy, hsp, ht1, ht2,
        by rw [hsv, hv]; omega, hc, hd, ht3, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons b r ih =>
      intro v ac st hv hsm hsk hsy hsv hsp ht1 ht2 hc hd ht3
      have hne : st.stk sY ≠ [] := by rw [hsy]; simp
      -- 1. cClear sCand
      obtain ⟨u1, eu1, emu1, hu1C, fru1⟩ := cClear_exec (f := f) (cf := cf) sCand st
      -- 2. branch sY pop & push b to sCand
      have hu1Y : u1.stk sY = b :: r := by rw [fru1 sY hyC, hsy]
      set u2 := applyStackOp f (.push sCand b) (applyStackOp f (.pop sY) u1)
      have eu2 : CmdExec f cf (.branch sY .skip (.seq (cPop sY) (cPush sCand false)) (.seq (cPop sY) (cPush sCand true))) u1 u2 6 := by
        have es := (CmdExec.op (f := f) (cf := cf) (.pop sY) u1).seq (CmdExec.op (f := f) (cf := cf) (.push sCand b) _)
        cases b
        · exact (CmdExec.branchFalse hu1Y es).mono (by simp [stackOpCost])
        · exact (CmdExec.branchTrue hu1Y es).mono (by simp [stackOpCost])
      have hu2C : u2.stk sCand = [b] := by simp [u2, applyStackOp, hyC.symm, hu1C]
      have hu2Y : u2.stk sY = r := by simp [u2, applyStackOp, hyC, hu1Y]
      have hu2V : u2.stk sV = v := by simp [u2, applyStackOp, (by decide : sV ≠ sCand), hyV.symm, fru1 sV (by decide), hsv]
      have hu2T1 : u2.stk sT1 = [] := by simp [u2, applyStackOp, (by decide : sT1 ≠ sCand), hyT1.symm, fru1 sT1 (by decide), ht1]
      have hu2T2 : u2.stk sT2 = [] := by simp [u2, applyStackOp, (by decide : sT2 ≠ sCand), hyT2.symm, fru1 sT2 (by decide), ht2]
      -- 3. cPrependCopy sV sCand sT1 sT2
      obtain ⟨u3, eu3, emu3, hu3C, hu3T1, hu3T2, fru3⟩ := h4PrependCopy (f := f) (cf := cf) sV sCand sT1 sT2 u2 hu2T1 hu2T2
      rw [hu2V, hu2C] at hu3C
      set cand := v ++ [b]
      have hcand_len : cand.length = m + 1 := by simp [cand, hv]
      -- 4. cClear sT3
      obtain ⟨u4, eu4, emu4, hu4T3, fru4⟩ := cClear_exec (f := f) (cf := cf) sT3 u3
      have hu4T1 : u4.stk sT1 = [] := by rw [fru4 sT1 (by decide), hu3T1]
      have hu4T2 : u4.stk sT2 = [] := by rw [fru4 sT2 (by decide), hu3T2]
      have hu4C : u4.stk sCand = cand := by rw [fru4 sCand (by decide), hu3C]
      -- 5. cPrependPack sCand sT3 sT1 sT2
      obtain ⟨u5, eu5, emu5, hu5T3, hu5T1, hu5T2, fru5⟩ := h4PrependPack (f := f) (cf := cf) sCand sT3 sT1 sT2 u4 hu4T1 hu4T2
      -- 6. cPrependPack sK sT3 sT1 sT2
      obtain ⟨u6, eu6, emu6, hu6T3, hu6T1, hu6T2, fru6⟩ := h4PrependPack (f := f) (cf := cf) sK sT3 sT1 sT2 u5 hu5T1 hu5T2
      -- 7. cPrependPack sM sT3 sT1 sT2
      obtain ⟨u7, eu7, emu7, hu7T3, hu7T1, hu7T2, fru7⟩ := h4PrependPack (f := f) (cf := cf) sM sT3 sT1 sT2 u6 hu6T1 hu6T2
      -- Collect sK, sM, sT3 values at u5, u6, u7
      have hu5K : u5.stk sK = k := by
        rw [fru5 sK (by decide) (by decide) (by decide), fru4 sK (by decide), fru3 sK (by decide) (by decide) (by decide)]
        simp [u2, applyStackOp, (by decide : sK ≠ sCand), hyK.symm, fru1 sK (by decide), hsk]
      have hu6M : u6.stk sM = ones m := by
        rw [fru6 sM (by decide) (by decide) (by decide), fru5 sM (by decide) (by decide) (by decide),
          fru4 sM (by decide), fru3 sM (by decide) (by decide) (by decide)]
        simp [u2, applyStackOp, (by decide : sM ≠ sCand), hyM.symm, fru1 sM (by decide), hsm]
      have hu7T3_eq : u7.stk sT3 = pack [ones m, k, cand] := by
        rw [hu7T3, hu6M, hu6T3, hu5K, hu5T3, hu4C, hu4T3]
        simp [pack, List.append_assoc]
      have harg_len : (u7.stk sT3).length = 4 * m + 2 * k.length + 5 := by
        rw [hu7T3_eq]; simp [pack, ones, hcand_len]; omega
      -- 8. cCallFwd 0 sT3 sDig sT1
      obtain ⟨u8, eu8, emu8, hu8T3, hu8D, hu8T1, fru8⟩ := h4CallFwd (f := f) (cf := cf) 0 sT3 sDig sT1 u7
      rw [hu7T3_eq] at hu8D
      set dig := f 0 (pack [ones m, k, cand])
      have hdig_len : dig.length = m := hF_len m k cand hcand_len
      have hu8T2 : u8.stk sT2 = [] := by rw [fru8 sT2 (by decide) (by decide) (by decide), hu7T2]
      -- 9. cPrependPack sDig sPairs sT1 sT2
      obtain ⟨u9, eu9, emu9, hu9P, hu9T1, hu9T2, fru9⟩ := h4PrependPack (f := f) (cf := cf) sDig sPairs sT1 sT2 u8 hu8T1 hu8T2
      -- 10. cPrependPack sCand sPairs sT1 sT2
      obtain ⟨u10, eu10, emu10, hu10P, hu10T1, hu10T2, fru10⟩ := h4PrependPack (f := f) (cf := cf) sCand sPairs sT1 sT2 u9 hu9T1 hu9T2
      -- 11. cCopyTo sDig sV sT1 sT2
      obtain ⟨u11, eu11, emu11, hu11V, hu11T1, hu11T2, fru11⟩ := h4CopyTo (f := f) (cf := cf) sDig sV sT1 sT2 u10 hu10T1 hu10T2
      -- Check all invariants at u11
      have hframe_u11 : ∀ idx, idx ≠ sY → idx ≠ sPairs → idx ≠ sV → idx ≠ sCand → idx ≠ sDig →
          idx ≠ sT1 → idx ≠ sT2 → idx ≠ sT3 → u11.stk idx = st.stk idx := by
        intro idx iY iP iV iC iD i1 i2 i3
        rw [fru11 idx iV i1 i2, fru10 idx iP i1 i2, fru9 idx iP i1 i2, fru8 idx i3 iD i1,
          fru7 idx i3 i1 i2, fru6 idx i3 i1 i2, fru5 idx i3 i1 i2, fru4 idx i3, fru3 idx iC i1 i2]
        simp [u2, applyStackOp, iC, iY, fru1 idx iC]
      have hu9C : u9.stk sCand = cand := by
        rw [fru9 sCand (by decide) (by decide) (by decide), fru8 sCand (by decide) (by decide) (by decide),
          fru7 sCand (by decide) (by decide) (by decide), fru6 sCand (by decide) (by decide) (by decide),
          fru5 sCand (by decide) (by decide) (by decide), hu4C]
      have hu10D : u10.stk sDig = dig := by
        rw [fru10 sDig (by decide) (by decide) (by decide), fru9 sDig (by decide) (by decide) (by decide), hu8D]
      have hu8P : u8.stk sPairs = packPairs ac := by
        rw [fru8 sPairs (by decide) (by decide) (by decide), fru7 sPairs (by decide) (by decide) (by decide),
          fru6 sPairs (by decide) (by decide) (by decide), fru5 sPairs (by decide) (by decide) (by decide),
          fru4 sPairs (by decide), fru3 sPairs (by decide) (by decide) (by decide)]
        simp [u2, applyStackOp, (by decide : sPairs ≠ sCand), hyP.symm, fru1 sPairs (by decide), hsp]
      have hu11P : u11.stk sPairs = packPairs ((cand, dig) :: ac) := by
        rw [fru11 sPairs (by decide) (by decide) (by decide), hu10P, hu9C, hu9P, hu8D, hu8P, packPairs_cons]
        simp [List.append_assoc]
      have hu11Y : u11.stk sY = r := by
        rw [fru11 sY hyV hyT1 hyT2, fru10 sY hyP hyT1 hyT2, fru9 sY hyP hyT1 hyT2,
          fru8 sY hyT3 hyD hyT1, fru7 sY hyT3 hyT1 hyT2, fru6 sY hyT3 hyT1 hyT2,
          fru5 sY hyT3 hyT1 hyT2, fru4 sY hyT3, fru3 sY hyC hyT1 hyT2, hu2Y]
      have hu11V' : u11.stk sV = dig := by rw [hu11V, hu10D]
      have hu11C : (u11.stk sCand).length ≤ B := by
        rw [fru11 sCand (by decide) (by decide) (by decide), fru10 sCand (by decide) (by decide) (by decide), hu9C, hcand_len]
        exact hmB
      have hu11D : (u11.stk sDig).length ≤ B := by
        rw [fru11 sDig (by decide) (by decide) (by decide), hu10D, hdig_len]; omega
      have hu11T3 : (u11.stk sT3).length ≤ B := by
        rw [fru11 sT3 (by decide) (by decide) (by decide), fru10 sT3 (by decide) (by decide) (by decide),
          fru9 sT3 (by decide) (by decide) (by decide), hu8T3]; simp
      have hu3T3_len : (u3.stk sT3).length ≤ B := by
        rw [fru3 sT3 (by decide) (by decide) (by decide)]
        simp [u2, applyStackOp, (by decide : sT3 ≠ sCand), hyT3.symm, fru1 sT3 (by decide)]; exact ht3
      have hu7D_len : (u7.stk sDig).length ≤ B := by
        rw [fru7 sDig (by decide) (by decide) (by decide), fru6 sDig (by decide) (by decide) (by decide),
          fru5 sDig (by decide) (by decide) (by decide), fru4 sDig (by decide),
          fru3 sDig (by decide) (by decide) (by decide)]
        simp [u2, applyStackOp, (by decide : sDig ≠ sCand), hyD.symm, fru1 sDig (by decide)]; exact hd
      have hu10V_len : (u10.stk sV).length = m := by
        rw [fru10 sV (by decide) (by decide) (by decide), fru9 sV (by decide) (by decide) (by decide),
          fru8 sV (by decide) (by decide) (by decide), fru7 sV (by decide) (by decide) (by decide),
          fru6 sV (by decide) (by decide) (by decide), fru5 sV (by decide) (by decide) (by decide),
          fru4 sV (by decide), fru3 sV (by decide) (by decide) (by decide), hu2V, hv]
      have hbody := eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq (eu9.seq (eu10.seq eu11)))))))))
      obtain ⟨st', ex', em', hsY', hsP', hsT1', hsT2', hsV', hsC', hsD', hsT3', fr'⟩ :=
        ih dig ((cand, dig) :: ac) u11 hdig_len
          (by rw [hframe_u11 sM hyM.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsm])
          (by rw [hframe_u11 sK hyK.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsk])
          hu11Y hu11V' hu11P hu11T1 hu11T2 hu11C hu11D hu11T3
      have hcost_step :
          3 * (st.stk sCand).length + 1 + 1 + (6 + 1 + (40 * (u2.stk sV).length + 10 + 1 +
          (3 * (u3.stk sT3).length + 1 + 1 + (70 * (u4.stk sCand).length + 30 + 1 +
          (70 * (u5.stk sK).length + 30 + 1 + (70 * (u6.stk sM).length + 30 + 1 +
          (cf 0 (u7.stk sT3).length + 10 * (f 0 (u7.stk sT3)).length +
            3 * ((u7.stk sDig).length + (u7.stk sT1).length) + 15 + 1 +
          (70 * (u8.stk sDig).length + 30 + 1 + (70 * (u9.stk sCand).length + 30 + 1 +
          (40 * (u10.stk sDig).length + 3 * (u10.stk sV).length + 15)))))))))) + 2 ≤
          cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300 := by
        rw [hu2V, hv, hu4C, hcand_len, hu5K, hu6M, hu7T3_eq, hu7T1, hu8D, hu9C, hu10D, hu10V_len]
        have h1 : (pack [ones m, k, cand]).length = 4 * m + 2 * k.length + 5 := by
          rw [← hu7T3_eq]; exact harg_len
        rw [h1]
        have h2 : (ones m).length = m := List.length_replicate
        have hdig' : (f 0 (pack [ones m, k, cand])).length = m := hdig_len
        rw [h2, hcand_len, hdig']
        simp only [List.length_nil]
        omega
      refine ⟨st', (CmdExec.whileStep hne hbody ex').mono (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega),
        by simp [em', emu11, emu10, emu9, emu8, emu7, emu6, emu5, emu4, emu3, u2, applyStackOp, emu1],
        hsY', hsP', hsT1', hsT2', hsV', hsC', hsD', hsT3',
        fun idx iY iP iV iC iD i1 i2 i3 => by
          rw [fr' idx iY iP iV iC iD i1 i2 i3, hframe_u11 idx iY iP iV iC iD i1 i2 i3]⟩
  -- Combine Step 1 and Step 2
  have h1M : st1.stk sM = ones m := by rw [fr1 sM (by decide) (by decide) (by decide), hsM]
  have h1K : st1.stk sK = k := by rw [fr1 sK (by decide) (by decide) (by decide), hsK]
  have h1Y : st1.stk sY = y := by rw [fr1 sY hyV hyT1 hyT2, hsY]
  have h1P : st1.stk sPairs = packPairs acc := by rw [fr1 sPairs (by decide) (by decide) (by decide), hsPairs]
  have h1C : (st1.stk sCand).length ≤ B := by rw [fr1 sCand (by decide) (by decide) (by decide)]; exact hC
  have h1D : (st1.stk sDig).length ≤ B := by rw [fr1 sDig (by decide) (by decide) (by decide)]; exact hD
  have h1T3 : (st1.stk sT3).length ≤ B := by rw [fr1 sT3 (by decide) (by decide) (by decide)]; exact hT3
  obtain ⟨st2, e2, em2, h2Y, h2P, h2T1, h2T2, h2V, h2C, h2D, h2T3, fr2⟩ :=
    hloop y (ones m) acc st1 (List.length_replicate) h1M h1K h1Y (by rw [h1V, hsM]) h1P h1T1 h1T2 h1C h1D h1T3
  refine ⟨st2, (e1.seq e2).mono (by simp only [hsM, ones, List.length_replicate]; omega),
    em2.trans em1, h2Y, h2P, h2T1, h2T2, h2V, h2C, h2D, h2T3,
    fun idx iY iP iV iC iD i1 i2 i3 => by rw [fr2 idx iY iP iV iC iD i1 i2 i3, fr1 idx iV i1 i2]⟩

def workBound (cf : Fin 2 → Nat → Nat) (s_coeff s_exp L : Nat) : Nat :=
  20 * L + 20 + budget s_coeff s_exp (8 * L + 5) + cf 1 (18 * L + 12)

def processACost (cf : Fin 2 → Nat → Nat) (s_coeff s_exp L : Nat) : Nat :=
  let B := workBound cf s_coeff s_exp L
  let cBud := (60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) * (8 * L + 6) ^ (s_exp + 1)
  cBud + 1000 * B + 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) + 2000

lemma pairsOfA_length_le
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hf_len : ∀ o w, (f o w).length ≤ cf o w.length)
    (s_coeff s_exp m L : Nat) (k a : Bits)
    (hkL : k.length ≤ L) (haL : a.length ≤ L) :
    (pairsOfA (f 0) (f 1) s_coeff s_exp m k a).length ≤ cf 1 (18 * L + 12) := by
  unfold pairsOfA
  cases hu5 : unpackExact 5 a with
  | none => simp
  | some xs =>
    match xs with
    | [n_ones, u, w, r, h_n] =>
      dsimp only
      have hsum5 := unpackExact_length_sum 5 a [n_ones, u, w, r, h_n] hu5
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum5
      split_ifs with hle
      · set z := pack [n_ones, u ++ pack [k] ++ w, h_n]
        set rb := r.take (budget s_coeff s_exp z.length)
        have hz_len : z.length ≤ 8 * L + 5 := by
          simp only [z, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]
          omega
        have harg_len : (pack [z, rb]).length ≤ 18 * L + 12 := by
          simp only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate, rb,
            List.length_take]
          omega
        have hout_len : (f 1 (pack [z, rb])).length ≤ cf 1 (18 * L + 12) :=
          (hf_len 1 _).trans (hcf_mono 1 _ _ harg_len)
        cases hu2 : unpackExact 2 (f 1 (pack [z, rb])) with
        | none => simp
        | some ys =>
          match ys with
          | [y1, y2] =>
            dsimp only
            have hsum2 := unpackExact_length_sum 2 _ [y1, y2] hu2
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum2
            rw [tracePairsAux_length, tracePairsAux_length]
            simp only [List.length_nil]
            omega
          | [] | [_] | _ :: _ :: _ :: _ => simp
      · simp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp

def pairsOfFive (F fS : Bits → Bits) (s_coeff s_exp m : Nat) (k n_ones u w r h_n : Bits) :
    List (Bits × Bits) :=
  let mid := u ++ pack [k] ++ w
  let z := pack [n_ones, mid, h_n]
  let b := budget s_coeff s_exp z.length
  if b ≤ r.length then
    let rb := r.take b
    let outS := fS (pack [z, rb])
    match unpackExact 2 outS with
    | some [y1, y2] =>
      tracePairsAux F m k (ones m) y2 (tracePairsAux F m k (ones m) y1 [])
    | _ => []
  else []

lemma pairsOfFive_of_u1_none {F fS : Bits → Bits} {s_coeff s_exp m : Nat} {k n_ones u w r h_n : Bits}
    (hle : budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length ≤ r.length)
    (hu1 : unpackOneSpec (fS (pack [pack [n_ones, u ++ pack [k] ++ w, h_n],
      r.take (budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length)])) = none) :
    pairsOfFive F fS s_coeff s_exp m k n_ones u w r h_n = [] := by
  simp only [pairsOfFive, hle, ↓reduceIte, unpackExact, hu1]

lemma pairsOfFive_of_u2_none {F fS : Bits → Bits} {s_coeff s_exp m : Nat} {k n_ones u w r h_n y1 rem1 : Bits}
    (hle : budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length ≤ r.length)
    (hu1 : unpackOneSpec (fS (pack [pack [n_ones, u ++ pack [k] ++ w, h_n],
      r.take (budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length)])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = none) :
    pairsOfFive F fS s_coeff s_exp m k n_ones u w r h_n = [] := by
  simp only [pairsOfFive, hle, ↓reduceIte, unpackExact, hu1, hu2, Option.map_none]

lemma pairsOfFive_of_u2_cons {F fS : Bits → Bits} {s_coeff s_exp m : Nat} {k n_ones u w r h_n y1 rem1 y2 rest2 : Bits}
    {bit : Bool}
    (hle : budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length ≤ r.length)
    (hu1 : unpackOneSpec (fS (pack [pack [n_ones, u ++ pack [k] ++ w, h_n],
      r.take (budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length)])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = some (y2, bit :: rest2)) :
    pairsOfFive F fS s_coeff s_exp m k n_ones u w r h_n = [] := by
  simp only [pairsOfFive, hle, ↓reduceIte, unpackExact, hu1, hu2, Option.map_none]

lemma pairsOfFive_of_u2_nil {F fS : Bits → Bits} {s_coeff s_exp m : Nat} {k n_ones u w r h_n y1 rem1 y2 : Bits}
    (hle : budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length ≤ r.length)
    (hu1 : unpackOneSpec (fS (pack [pack [n_ones, u ++ pack [k] ++ w, h_n],
      r.take (budget s_coeff s_exp (pack [n_ones, u ++ pack [k] ++ w, h_n]).length)])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = some (y2, [])) :
    pairsOfFive F fS s_coeff s_exp m k n_ones u w r h_n =
      tracePairsAux F m k (ones m) y2 (tracePairsAux F m k (ones m) y1 []) := by
  simp only [pairsOfFive, hle, ↓reduceIte, unpackExact, hu1, hu2, Option.map_some]

lemma cUnpackOne_clean (src dst : Fin 26)
    {B : Nat} (hB1 : 1 ≤ B) (s : StackState 26) (hclean : CleanWork s B)
    (h12 : src ≠ dst := by decide) (h13 : src ≠ sFlag := by decide) (h14 : src ≠ sT1 := by decide)
    (h15 : src ≠ sT2 := by decide) (h16 : src ≠ sLF := by decide)
    (h23 : dst ≠ sFlag := by decide) (h24 : dst ≠ sT1 := by decide) (h25 : dst ≠ sT2 := by decide)
    (h26 : dst ≠ sLF := by decide)
    (hsrc_w : src ≠ sIn ∧ src ≠ sM ∧ src ≠ sK ∧ src ≠ sP ∧ src ≠ sPairs := by decide)
    (hdst_w : dst ≠ sIn ∧ dst ≠ sM ∧ dst ≠ sK ∧ dst ≠ sP ∧ dst ≠ sPairs := by decide) :
    ∃ s', CmdExec f cf (cUnpackOne src dst sFlag sT1 sT2 sLF) s s'
        (50 * (s.stk src).length + 6 * B + 75) ∧
      s'.emitted = s.emitted ∧
      CleanWork s' B ∧
      (match unpackOneSpec (s.stk src) with
        | some (w, rest) => s'.stk sFlag = [true] ∧ s'.stk dst = w ∧ s'.stk src = rest
        | none => s'.stk sFlag = [] ∧ s'.stk dst = []) ∧
      (∀ idx, idx ≠ src → idx ≠ dst → idx ≠ sFlag → idx ≠ sT1 → idx ≠ sT2 → idx ≠ sLF → s'.stk idx = s.stk idx) := by
  obtain ⟨s', ex, em, hT1, hT2, hLF, hres, fr⟩ := cUnpackOne_exec (f := f) (cf := cf)
    h12 h13 h14 h15 h16 h23 h24 h25 h26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
  have hsrc_len : (s.stk src).length ≤ B := hclean.2.2.2 src hsrc_w.1 hsrc_w.2.1 hsrc_w.2.2.1 hsrc_w.2.2.2.1 hsrc_w.2.2.2.2
  have hdst_len : (s.stk dst).length ≤ B := hclean.2.2.2 dst hdst_w.1 hdst_w.2.1 hdst_w.2.2.1 hdst_w.2.2.2.1 hdst_w.2.2.2.2
  have hfl_len : (s.stk sFlag).length ≤ B := hclean.2.2.2 sFlag (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨s', ex.mono (by rw [hclean.1, hclean.2.1, hclean.2.2.1]; simp; omega), em, ?_, ?_, fr⟩
  · refine ⟨hT1, hT2, hLF, fun i hI hM hK hP hPa => ?_⟩
    by_cases hi1 : i = src
    · rw [hi1]
      cases hu : unpackOneSpec (s.stk src) with
      | none => rw [hu] at hres; exact hres.2.2.trans hsrc_len
      | some p =>
        rcases p with ⟨w, rest⟩; rw [hu] at hres
        have := unpackOneSpec_some_length hu
        rw [hres.2.2]; omega
    · by_cases hi2 : i = dst
      · rw [hi2]
        cases hu : unpackOneSpec (s.stk src) with
        | none => rw [hu] at hres; rw [hres.2.1]; simp
        | some p =>
          rcases p with ⟨w, rest⟩; rw [hu] at hres
          have := unpackOneSpec_some_length hu
          rw [hres.2.1]; omega
      · by_cases hi3 : i = sFlag
        · rw [hi3]
          cases hu : unpackOneSpec (s.stk src) with
          | none => rw [hu] at hres; rw [hres.1]; simp
          | some p => rw [hu] at hres; rw [hres.1]; simpa using hB1
        · by_cases hi4 : i = sT1
          · rw [hi4, hT1]; simp
          · by_cases hi5 : i = sT2
            · rw [hi5, hT2]; simp
            · by_cases hi6 : i = sLF
              · rw [hi6, hLF]; simp
              · rw [fr i hi1 hi2 hi3 hi4 hi5 hi6]
                exact hclean.2.2.2 i hI hM hK hP hPa
  · cases hu : unpackOneSpec (s.stk src) with
    | none => rw [hu] at hres; exact ⟨hres.1, hres.2.1⟩
    | some p => rw [hu] at hres; exact hres

def pairsOfOracle (F fS : Bits → Bits) (m : Nat) (k z rb : Bits) : List (Bits × Bits) :=
  match unpackExact 2 (fS (pack [z, rb])) with
  | some [y1, y2] =>
    tracePairsAux F m k (ones m) y2 (tracePairsAux F m k (ones m) y1 [])
  | _ => []

lemma pairsOfOracle_u1_none {F fS : Bits → Bits} {m : Nat} {k z rb : Bits}
    (hu1 : unpackOneSpec (fS (pack [z, rb])) = none) :
    pairsOfOracle F fS m k z rb = [] := by
  simp only [pairsOfOracle, unpackExact, hu1]

lemma pairsOfOracle_u2_none {F fS : Bits → Bits} {m : Nat} {k z rb y1 rem1 : Bits}
    (hu1 : unpackOneSpec (fS (pack [z, rb])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = none) :
    pairsOfOracle F fS m k z rb = [] := by
  simp only [pairsOfOracle, unpackExact, hu1, hu2, Option.map_none]

lemma pairsOfOracle_u2_cons {F fS : Bits → Bits} {m : Nat} {k z rb y1 rem1 y2 rest2 : Bits} {bit : Bool}
    (hu1 : unpackOneSpec (fS (pack [z, rb])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = some (y2, bit :: rest2)) :
    pairsOfOracle F fS m k z rb = [] := by
  simp only [pairsOfOracle, unpackExact, hu1, hu2, Option.map_none]

lemma pairsOfOracle_u2_nil {F fS : Bits → Bits} {m : Nat} {k z rb y1 rem1 y2 : Bits}
    (hu1 : unpackOneSpec (fS (pack [z, rb])) = some (y1, rem1))
    (hu2 : unpackOneSpec rem1 = some (y2, [])) :
    pairsOfOracle F fS m k z rb =
      tracePairsAux F m k (ones m) y2 (tracePairsAux F m k (ones m) y1 []) := by
  simp only [pairsOfOracle, unpackExact, hu1, hu2, Option.map_some]

lemma cProcessAOracle_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hf_len : ∀ o w, (f o w).length ≤ cf o w.length)
    (s_coeff s_exp m L : Nat) (k z rb : Bits) (acc : List (Bits × Bits))
    (hmL : m ≤ L) (hkL : k.length ≤ L) (hzL : z.length ≤ 8 * L + 5) (hrbL : rb.length ≤ L)
    (st10 : StackState 26)
    (hsFl : st10.stk sFlag = [true]) (hsZ : st10.stk sZ = z) (hsRB : st10.stk sRB = rb)
    (hsM : st10.stk sM = ones m) (hsK : st10.stk sK = k) (hsPairs : st10.stk sPairs = packPairs acc)
    (hclean10 : CleanWork st10 (workBound cf s_coeff s_exp L)) :
    ∃ s', CmdExec f cf cProcessAOracle st10 s'
        (550 * workBound cf s_coeff s_exp L +
          2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * workBound cf s_coeff s_exp L) + 750) ∧
      s'.emitted = st10.emitted ∧
      s'.stk sPairs = packPairs (pairsOfOracle (f 0) (f 1) m k z rb ++ acc) ∧
      CleanWork s' (workBound cf s_coeff s_exp L) ∧
      s'.stk sIn = st10.stk sIn ∧ s'.stk sM = ones m ∧ s'.stk sK = k ∧ s'.stk sP = st10.stk sP := by
  set B := workBound cf s_coeff s_exp L
  have hB_ge : 20 * L + 20 ≤ B := by dsimp only [B, workBound]; omega
  have hB_S : cf 1 (18 * L + 12) ≤ B := by dsimp only [B, workBound]; omega
  have hB1 : 1 ≤ B := by omega
  obtain ⟨st11, e11, em11, h11T3, fr11⟩ := cClear_exec (f := f) (cf := cf) sT3 st10
  obtain ⟨st12, e12, em12, h12T3, h12T1, h12T2, fr12⟩ := h4PrependPack (f := f) (cf := cf) sRB sT3 sT1 sT2 st11
    (by rw [fr11 sT1 (by decide), hclean10.1]) (by rw [fr11 sT2 (by decide), hclean10.2.1])
  obtain ⟨st13, e13, em13, h13T3, h13T1, h13T2, fr13⟩ := h4PrependPack (f := f) (cf := cf) sZ sT3 sT1 sT2 st12 h12T1 h12T2
  have hst11RB : st11.stk sRB = rb := by rw [fr11 sRB (by decide), hsRB]
  have hst12Z : st12.stk sZ = z := by rw [fr12 sZ (by decide) (by decide) (by decide), fr11 sZ (by decide), hsZ]
  have h13T3_eq : st13.stk sT3 = pack [z, rb] := by
    rw [h13T3, hst12Z, h12T3, hst11RB, h11T3]; simp [pack, List.append_assoc]
  have hargS_len : (pack [z, rb]).length ≤ 18 * L + 12 := by
    simp only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]; omega
  obtain ⟨st14, e14, em14, h14T3, h14OutS, h14T1, fr14⟩ := h4CallFwd (f := f) (cf := cf) 1 sT3 sOutS sT1 st13
  rw [h13T3_eq] at h14OutS
  set outS := f 1 (pack [z, rb])
  have houtS_len : outS.length ≤ cf 1 (18 * L + 12) := (hf_len 1 _).trans (hcf_mono 1 _ _ hargS_len)
  have hclean14 : CleanWork st14 B := by
    refine ⟨h14T1, by rw [fr14 sT2 (by decide) (by decide) (by decide), h13T2],
      by rw [fr14 sLF (by decide) (by decide) (by decide), fr13 sLF (by decide) (by decide) (by decide),
        fr12 sLF (by decide) (by decide) (by decide), fr11 sLF (by decide), hclean10.2.2.1], fun i hI hM hK hP hPa => ?_⟩
    by_cases hiT3 : i = sT3
    · rw [hiT3, h14T3]; simp
    · by_cases hiO : i = sOutS
      · rw [hiO, h14OutS]; exact houtS_len.trans hB_S
      · by_cases hiT1 : i = sT1
        · rw [hiT1, h14T1]; simp
        · rw [fr14 i hiT3 hiO hiT1]
          by_cases hiT2 : i = sT2
          · rw [hiT2, h13T2]; simp
          · rw [fr13 i hiT3 hiT1 hiT2, fr12 i hiT3 hiT1 hiT2, fr11 i hiT3]
            exact hclean10.2.2.2 i hI hM hK hP hPa
  have hfr14 : ∀ idx, idx ≠ sT3 → idx ≠ sOutS → idx ≠ sT1 → idx ≠ sT2 → st14.stk idx = st10.stk idx := by
    intro idx i3 iO i1 i2
    rw [fr14 idx i3 iO i1, fr13 idx i3 i1 i2, fr12 idx i3 i1 i2, fr11 idx i3]
  have hcost14 :
      (3 * (st10.stk sT3).length + 1) + 1 +
      ((70 * (st11.stk sRB).length + 30) + 1 +
      ((70 * (st12.stk sZ).length + 30) + 1 +
      (cf 1 (st13.stk sT3).length + 10 * (f 1 (st13.stk sT3)).length +
        3 * ((st13.stk sOutS).length + (st13.stk sT1).length) + 15))) ≤ 120 * B + 100 := by
    have h10T3 := hclean10.2.2.2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13O : (st13.stk sOutS).length ≤ B := by
      rw [fr13 sOutS (by decide) (by decide) (by decide), fr12 sOutS (by decide) (by decide) (by decide),
        fr11 sOutS (by decide)]
      exact hclean10.2.2.2 sOutS (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcf1 : cf 1 (pack [z, rb]).length ≤ cf 1 (18 * L + 12) := hcf_mono 1 _ _ hargS_len
    have houtS' : (f 1 (pack [z, rb])).length ≤ cf 1 (18 * L + 12) := houtS_len
    rw [hst11RB, hst12Z, h13T3_eq, h13T1]
    simp only [List.length_nil]
    omega
  let cTail14 : Cmd 26 := cSeqs [
    cUnpackOne sOutS sY1 sFlag sT1 sT2 sLF,
    cIfFlag sFlag (cSeqs [
      cUnpackOne sOutS sY2 sFlag sT1 sT2 sLF,
      cIfFlag sFlag (.branch sOutS (.seq (cRunTrace sY1) (cRunTrace sY2)) .skip .skip)
    ])
  ]
  have wrap14 : ∀ {st' : StackState 26} {bTail : Nat},
      CmdExec f cf cTail14 st14 st' bTail →
      CmdExec f cf cProcessAOracle st10 st' (120 * B + 100 + 1 + bTail + 2) := fun {st' bTail} hT =>
    (cIfFlag_exec_true hsFl (e11.seq (e12.seq (e13.seq (e14.seq hT))))).mono (by linarith [hcost14])
  -- Unpack y1 from sOutS
  obtain ⟨st15, e15, em15, hclean15, h15res, fr15⟩ := cUnpackOne_clean (f := f) (cf := cf) sOutS sY1 hB1 st14 hclean14
  rw [h14OutS] at h15res
  cases hu1 : unpackOneSpec outS with
  | none =>
    rw [hu1] at h15res
    have hpo : pairsOfOracle (f 0) (f 1) m k z rb = [] := pairsOfOracle_u1_none hu1
    refine ⟨st15, (wrap14 (e15.seq (cIfFlag_exec_false h15res.1))).mono (by rw [h14OutS]; omega),
      by rw [em15, em14, em13, em12, em11],
      by rw [hpo, List.nil_append, fr15 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr14 sPairs (by decide) (by decide) (by decide) (by decide), hsPairs],
      hclean15,
      by rw [fr15 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr14 sIn (by decide) (by decide) (by decide) (by decide)],
      by rw [fr15 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr14 sM (by decide) (by decide) (by decide) (by decide), hsM],
      by rw [fr15 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr14 sK (by decide) (by decide) (by decide) (by decide), hsK],
      by rw [fr15 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr14 sP (by decide) (by decide) (by decide) (by decide)]⟩
  | some q1 =>
    rcases q1 with ⟨y1, rem1⟩
    rw [hu1] at h15res
    have hlq1 := unpackOneSpec_some_length hu1
    obtain ⟨st16, e16, em16, hclean16, h16res, fr16⟩ := cUnpackOne_clean (f := f) (cf := cf) sOutS sY2 hB1 st15 hclean15
    rw [h15res.2.2] at h16res
    cases hu2 : unpackOneSpec rem1 with
    | none =>
      rw [hu2] at h16res
      have hpo : pairsOfOracle (f 0) (f 1) m k z rb = [] := pairsOfOracle_u2_none hu1 hu2
      refine ⟨st16, (wrap14 (e15.seq (cIfFlag_exec_true h15res.1 (e16.seq (cIfFlag_exec_false h16res.1))))).mono
        (by rw [h14OutS, h15res.2.2]; omega),
        by rw [em16, em15, em14, em13, em12, em11],
        by rw [hpo, List.nil_append,
          fr16 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr15 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr14 sPairs (by decide) (by decide) (by decide) (by decide), hsPairs],
        hclean16,
        by rw [fr16 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr15 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr14 sIn (by decide) (by decide) (by decide) (by decide)],
        by rw [fr16 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr15 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr14 sM (by decide) (by decide) (by decide) (by decide), hsM],
        by rw [fr16 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr15 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr14 sK (by decide) (by decide) (by decide) (by decide), hsK],
        by rw [fr16 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr15 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr14 sP (by decide) (by decide) (by decide) (by decide)]⟩
    | some q2 =>
      rcases q2 with ⟨y2, rem2⟩
      rw [hu2] at h16res
      have hlq2 := unpackOneSpec_some_length hu2
      cases rem2 with
      | cons bit rest2 =>
        have hpo : pairsOfOracle (f 0) (f 1) m k z rb = [] := pairsOfOracle_u2_cons hu1 hu2
        refine ⟨st16, (wrap14 (e15.seq (cIfFlag_exec_true h15res.1
          (e16.seq (cIfFlag_exec_true h16res.1 (cIfEmpty_exec_ne (by rw [h16res.2.2]; simp))))))).mono
          (by rw [h14OutS, h15res.2.2]; omega),
          by rw [em16, em15, em14, em13, em12, em11],
          by rw [hpo, List.nil_append,
            fr16 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sPairs (by decide) (by decide) (by decide) (by decide), hsPairs],
          hclean16,
          by rw [fr16 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sIn (by decide) (by decide) (by decide) (by decide)],
          by rw [fr16 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sM (by decide) (by decide) (by decide) (by decide), hsM],
          by rw [fr16 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sK (by decide) (by decide) (by decide) (by decide), hsK],
          by rw [fr16 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sP (by decide) (by decide) (by decide) (by decide)]⟩
      | nil =>
        have h16M : st16.stk sM = ones m := by
          rw [fr16 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sM (by decide) (by decide) (by decide) (by decide), hsM]
        have h16K : st16.stk sK = k := by
          rw [fr16 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sK (by decide) (by decide) (by decide) (by decide), hsK]
        have h16Y1 : st16.stk sY1 = y1 := by
          rw [fr16 sY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15res.2.1]
        have h16P : st16.stk sPairs = packPairs acc := by
          rw [fr16 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sPairs (by decide) (by decide) (by decide) (by decide), hsPairs]
        obtain ⟨st17, e17, em17, h17Y1, h17P, h17T1, h17T2, h17V, h17C, h17D, h17T3, fr17⟩ :=
          cRunTrace_exec (f := f) (cf := cf) hF_len
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega : m + 1 ≤ B) st16 h16M h16K h16Y1 h16P hclean16.1 hclean16.2.1
            (hclean16.2.2.2 sV (by decide) (by decide) (by decide) (by decide) (by decide))
            (hclean16.2.2.2 sCand (by decide) (by decide) (by decide) (by decide) (by decide))
            (hclean16.2.2.2 sDig (by decide) (by decide) (by decide) (by decide) (by decide))
            (hclean16.2.2.2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide))
        have h17M : st17.stk sM = ones m := by
          rw [fr17 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h16M]
        have h17K : st17.stk sK = k := by
          rw [fr17 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h16K]
        have h17Y2 : st17.stk sY2 = y2 := by
          rw [fr17 sY2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h16res.2.1]
        obtain ⟨st18, e18, em18, h18Y2, h18P, h18T1, h18T2, h18V, h18C, h18D, h18T3, fr18⟩ :=
          cRunTrace_exec (f := f) (cf := cf) hF_len
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega : m + 1 ≤ B) st17 h17M h17K h17Y2 h17P h17T1 h17T2 h17V h17C h17D h17T3
        have hpo : pairsOfOracle (f 0) (f 1) m k z rb =
            tracePairsAux (f 0) m k (ones m) y2 (tracePairsAux (f 0) m k (ones m) y1 []) :=
          pairsOfOracle_u2_nil hu1 hu2
        refine ⟨st18, (wrap14 (e15.seq (cIfFlag_exec_true h15res.1
          (e16.seq (cIfFlag_exec_true h16res.1 (cIfEmpty_exec_empty h16res.2.2 (e17.seq e18))))))).mono ?_,
          by rw [em18, em17, em16, em15, em14, em13, em12, em11],
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h14OutS, h15res.2.2]
          have hcf0 : cf 0 (4 * m + 2 * k.length + 5) ≤ cf 0 (6 * L + 5) := hcf_mono 0 _ _ (by omega)
          have hterm : cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300 ≤
              cf 0 (6 * L + 5) + 500 * B := by omega
          have htr1 : y1.length * (cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300) ≤
              cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) :=
            Nat.mul_le_mul (by omega) hterm
          have htr2 : y2.length * (cf 0 (4 * m + 2 * k.length + 5) + 400 * (m + k.length + 1) + 10 * B + 300) ≤
              cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) :=
            Nat.mul_le_mul (by omega) hterm
          have h2g : 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) =
              2 * (cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B)) := by ring
          change _ ≤ 550 * B + 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) + 750
          rw [h2g]; omega
        · rw [h18P, hpo]
          congr 1
          rw [← tracePairsAux_append, ← tracePairsAux_append, List.nil_append]
        · refine ⟨h18T1, h18T2,
            by rw [fr18 sLF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr17 sLF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hclean16.2.2.1],
            fun i hI hM hK hP hPa => ?_⟩
          by_cases hiY2 : i = sY2
          · rw [hiY2, h18Y2]; simp
          · by_cases hiV : i = sV
            · rw [hiV]; exact h18V
            · by_cases hiC : i = sCand
              · rw [hiC]; exact h18C
              · by_cases hiD : i = sDig
                · rw [hiD]; exact h18D
                · by_cases hiT1 : i = sT1
                  · rw [hiT1, h18T1]; simp
                  · by_cases hiT2 : i = sT2
                    · rw [hiT2, h18T2]; simp
                    · by_cases hiT3 : i = sT3
                      · rw [hiT3]; exact h18T3
                      · rw [fr18 i hiY2 hPa hiV hiC hiD hiT1 hiT2 hiT3]
                        by_cases hiY1 : i = sY1
                        · rw [hiY1, h17Y1]; simp
                        · rw [fr17 i hiY1 hPa hiV hiC hiD hiT1 hiT2 hiT3]
                          exact hclean16.2.2.2 i hI hM hK hP hPa
        · rw [fr18 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr17 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr16 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sIn (by decide) (by decide) (by decide) (by decide)]
        · rw [fr18 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17M]
        · rw [fr18 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17K]
        · rw [fr18 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr17 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr16 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr15 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hfr14 sP (by decide) (by decide) (by decide) (by decide)]

lemma cProcessABody_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hf_len : ∀ o w, (f o w).length ≤ cf o w.length)
    (s_coeff s_exp m L : Nat) (k n_ones u w r h_n : Bits) (acc : List (Bits × Bits))
    (hmL : m ≤ L) (hkL : k.length ≤ L)
    (hsumL : n_ones.length + u.length + w.length + r.length + h_n.length ≤ L)
    (s : StackState 26)
    (hsM : s.stk sM = ones m) (hsK : s.stk sK = k)
    (hsN : s.stk sN = n_ones) (hsU : s.stk sU = u) (hsW : s.stk sW = w)
    (hsR : s.stk sR = r) (hsH : s.stk sH = h_n)
    (hsPairs : s.stk sPairs = packPairs acc)
    (hclean : CleanWork s (workBound cf s_coeff s_exp L)) :
    ∃ s', CmdExec f cf (cProcessABody s_coeff s_exp) s s'
        ((60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) * (8 * L + 6) ^ (s_exp + 1) +
          800 * workBound cf s_coeff s_exp L +
          2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * workBound cf s_coeff s_exp L) + 1200) ∧
      s'.emitted = s.emitted ∧
      s'.stk sPairs = packPairs (pairsOfFive (f 0) (f 1) s_coeff s_exp m k n_ones u w r h_n ++ acc) ∧
      CleanWork s' (workBound cf s_coeff s_exp L) ∧
      s'.stk sIn = s.stk sIn ∧ s'.stk sM = ones m ∧ s'.stk sK = k ∧ s'.stk sP = s.stk sP := by
  set B := workBound cf s_coeff s_exp L
  have hB_ge : 20 * L + 20 ≤ B := by dsimp only [B, workBound]; omega
  have hB_bud : budget s_coeff s_exp (8 * L + 5) ≤ B := by dsimp only [B, workBound]; omega
  have hB_S : cf 1 (18 * L + 12) ≤ B := by dsimp only [B, workBound]; omega
  have hB1 : 1 ≤ B := by omega
  set mid := u ++ pack [k] ++ w
  set z := pack [n_ones, mid, h_n]
  set b := budget s_coeff s_exp z.length
  have hmid_len : mid.length ≤ L + 2 * k.length + 1 := by
    simp only [mid, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]; omega
  have hz_len : z.length ≤ 8 * L + 5 := by
    simp only [z, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]; omega
  have hb_le : b ≤ budget s_coeff s_exp (8 * L + 5) := budget_mono hz_len
  -- Steps 1-4: build mid in sT3
  obtain ⟨st1, e1, em1, h1T3, fr1⟩ := cClear_exec (f := f) (cf := cf) sT3 s
  obtain ⟨st2, e2, em2, h2T3, h2T1, h2T2, fr2⟩ := h4PrependCopy (f := f) (cf := cf) sW sT3 sT1 sT2 st1
    (by rw [fr1 sT1 (by decide), hclean.1]) (by rw [fr1 sT2 (by decide), hclean.2.1])
  obtain ⟨st3, e3, em3, h3T3, h3T1, h3T2, fr3⟩ := h4PrependPack (f := f) (cf := cf) sK sT3 sT1 sT2 st2 h2T1 h2T2
  obtain ⟨st4, e4, em4, h4T3, h4T1, h4T2, fr4⟩ := h4PrependCopy (f := f) (cf := cf) sU sT3 sT1 sT2 st3 h3T1 h3T2
  -- Steps 5-8: build z in sZ
  obtain ⟨st5, e5, em5, h5Z, fr5⟩ := cClear_exec (f := f) (cf := cf) sZ st4
  obtain ⟨st6, e6, em6, h6Z, h6T1, h6T2, fr6⟩ := h4PrependPack (f := f) (cf := cf) sH sZ sT1 sT2 st5
    (by rw [fr5 sT1 (by decide), h4T1]) (by rw [fr5 sT2 (by decide), h4T2])
  obtain ⟨st7, e7, em7, h7Z, h7T1, h7T2, fr7⟩ := h4PrependPack (f := f) (cf := cf) sT3 sZ sT1 sT2 st6 h6T1 h6T2
  obtain ⟨st8, e8, em8, h8Z, h8T1, h8T2, fr8⟩ := h4PrependPack (f := f) (cf := cf) sN sZ sT1 sT2 st7 h7T1 h7T2
  -- Collect values through st8
  have hst1W : st1.stk sW = w := by rw [fr1 sW (by decide), hsW]
  have hst2K : st2.stk sK = k := by rw [fr2 sK (by decide) (by decide) (by decide), fr1 sK (by decide), hsK]
  have hst3U : st3.stk sU = u := by
    rw [fr3 sU (by decide) (by decide) (by decide), fr2 sU (by decide) (by decide) (by decide), fr1 sU (by decide), hsU]
  have h4T3_eq : st4.stk sT3 = mid := by
    rw [h4T3, hst3U, h3T3, hst2K, h2T3, hst1W, h1T3]; simp [mid, List.append_assoc]
  have hfr8 : ∀ idx, idx ≠ sT3 → idx ≠ sZ → idx ≠ sT1 → idx ≠ sT2 → st8.stk idx = s.stk idx := by
    intro idx i3 iZ i1 i2
    rw [fr8 idx iZ i1 i2, fr7 idx iZ i1 i2, fr6 idx iZ i1 i2, fr5 idx iZ,
      fr4 idx i3 i1 i2, fr3 idx i3 i1 i2, fr2 idx i3 i1 i2, fr1 idx i3]
  have hst5H : st5.stk sH = h_n := by
    rw [fr5 sH (by decide), fr4 sH (by decide) (by decide) (by decide), fr3 sH (by decide) (by decide) (by decide),
      fr2 sH (by decide) (by decide) (by decide), fr1 sH (by decide), hsH]
  have hst6T3 : st6.stk sT3 = mid := by
    rw [fr6 sT3 (by decide) (by decide) (by decide), fr5 sT3 (by decide), h4T3_eq]
  have hst7N : st7.stk sN = n_ones := by
    rw [fr7 sN (by decide) (by decide) (by decide), fr6 sN (by decide) (by decide) (by decide),
      fr5 sN (by decide), fr4 sN (by decide) (by decide) (by decide), fr3 sN (by decide) (by decide) (by decide),
      fr2 sN (by decide) (by decide) (by decide), fr1 sN (by decide), hsN]
  have h8Z_eq : st8.stk sZ = z := by
    rw [h8Z, hst7N, h7Z, hst6T3, h6Z, hst5H, h5Z]; simp [z, pack, List.append_assoc]
  -- Step 9: cComputeBudget s_coeff s_exp sZ sB sY1 sY2 sT1 sT2
  obtain ⟨st9, e9, em9, h9B, h9Y1, h9Y2, h9T1, h9T2, fr9⟩ :=
    h4ComputeBudget (f := f) (cf := cf) s_coeff s_exp sZ sB sY1 sY2 sT1 sT2 st8
  rw [h8Z_eq] at h9B
  -- Step 10: cTakePrefix sR sB sRB sFlag sT1
  obtain ⟨st10, e10, em10, h10B, h10T1, h10res, fr10⟩ :=
    h4TakePrefix (f := f) (cf := cf) sR sB sRB sFlag sT1 st9
  have hst9R : st9.stk sR = r := by
    rw [fr9 sR (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr8 sR (by decide) (by decide) (by decide) (by decide), hsR]
  rw [h9B, hst9R] at h10res
  have honesb_len : (ones b).length = b := List.length_replicate
  rw [honesb_len] at h10res
  have hst9Z : st9.stk sZ = z := by
    rw [fr9 sZ (by decide) (by decide) (by decide) (by decide) (by decide), h8Z_eq]
  have hst10Z : st10.stk sZ = z := by
    rw [fr10 sZ (by decide) (by decide) (by decide) (by decide) (by decide), hst9Z]
  have hst10T2 : st10.stk sT2 = [] := by
    rw [fr10 sT2 (by decide) (by decide) (by decide) (by decide) (by decide), h9T2]
  have hst10LF : st10.stk sLF = [] := by
    rw [fr10 sLF (by decide) (by decide) (by decide) (by decide) (by decide),
      fr9 sLF (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr8 sLF (by decide) (by decide) (by decide) (by decide), hclean.2.2.1]
  -- Bound cost of steps 1..10
  have hcost10 :
      (3 * (s.stk sT3).length + 1) + 1 +
      ((40 * (st1.stk sW).length + 10) + 1 +
      ((70 * (st2.stk sK).length + 30) + 1 +
      ((40 * (st3.stk sU).length + 10) + 1 +
      ((3 * (st4.stk sZ).length + 1) + 1 +
      ((70 * (st5.stk sH).length + 30) + 1 +
      ((70 * (st6.stk sT3).length + 30) + 1 +
      ((70 * (st7.stk sN).length + 30) + 1 +
      (((60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) * ((st8.stk sZ).length + 1) ^ (s_exp + 1) +
        3 * ((st8.stk sB).length + (st8.stk sY1).length + (st8.stk sY2).length +
          (st8.stk sT1).length + (st8.stk sT2).length) + 40) + 1 +
      (25 * (st9.stk sB).length + 3 * ((st9.stk sRB).length + (st9.stk sFlag).length + (st9.stk sT1).length) + 35))))))))) ≤
      (60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) * (8 * L + 6) ^ (s_exp + 1) +
        200 * B + 400 := by
    have hpow : ((st8.stk sZ).length + 1) ^ (s_exp + 1) ≤ (8 * L + 6) ^ (s_exp + 1) := by
      rw [h8Z_eq]; exact Nat.pow_le_pow_left (by omega) _
    have hmul := Nat.mul_le_mul_left (60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) hpow
    have hT3s : (s.stk sT3).length ≤ B := hclean.2.2.2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hZs : (st4.stk sZ).length ≤ B := by
      rw [fr4 sZ (by decide) (by decide) (by decide), fr3 sZ (by decide) (by decide) (by decide),
        fr2 sZ (by decide) (by decide) (by decide), fr1 sZ (by decide)]
      exact hclean.2.2.2 sZ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hBs : (st8.stk sB).length ≤ B := by
      rw [hfr8 sB (by decide) (by decide) (by decide) (by decide)]
      exact hclean.2.2.2 sB (by decide) (by decide) (by decide) (by decide) (by decide)
    have hY1s : (st8.stk sY1).length ≤ B := by
      rw [hfr8 sY1 (by decide) (by decide) (by decide) (by decide)]
      exact hclean.2.2.2 sY1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hY2s : (st8.stk sY2).length ≤ B := by
      rw [hfr8 sY2 (by decide) (by decide) (by decide) (by decide)]
      exact hclean.2.2.2 sY2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hRBs : (st9.stk sRB).length ≤ B := by
      rw [fr9 sRB (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sRB (by decide) (by decide) (by decide) (by decide)]
      exact hclean.2.2.2 sRB (by decide) (by decide) (by decide) (by decide) (by decide)
    have hFls : (st9.stk sFlag).length ≤ B := by
      rw [fr9 sFlag (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sFlag (by decide) (by decide) (by decide) (by decide)]
      exact hclean.2.2.2 sFlag (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hst1W, hst2K, hst3U, hst5H, hst6T3, hst7N, h8T1, h8T2, h9B, honesb_len, h9T1]
    simp only [List.length_nil]
    omega
  -- CleanWork at st10
  have hclean10 : CleanWork st10 B := by
    refine ⟨h10T1, hst10T2, hst10LF, fun i hI hM hK hP hPa => ?_⟩
    by_cases hiR : i = sR
    · subst hiR
      split_ifs at h10res with hle
      · rw [h10res.2.2, List.length_drop]; omega
      · rw [h10res.2.2]; simp
    · by_cases hiB : i = sB
      · subst hiB; rw [h10B]; simp
      · by_cases hiRB : i = sRB
        · subst hiRB
          split_ifs at h10res with hle
          · rw [h10res.2.1, List.length_take]; omega
          · rw [h10res.2.1]; simp
        · by_cases hiFl : i = sFlag
          · subst hiFl
            split_ifs at h10res with hle
            · rw [h10res.1]; simpa using hB1
            · rw [h10res.1]; simp
          · by_cases hiT1 : i = sT1
            · subst hiT1; rw [h10T1]; simp
            · rw [fr10 i hiR hiB hiRB hiFl hiT1]
              by_cases hiY1 : i = sY1
              · subst hiY1; rw [h9Y1]; simp
              · by_cases hiY2 : i = sY2
                · subst hiY2; rw [h9Y2]; simp
                · by_cases hiT2 : i = sT2
                  · subst hiT2; rw [h9T2]; simp
                  · rw [fr9 i hiB hiY1 hiY2 hiT1 hiT2]
                    by_cases hiZ : i = sZ
                    · subst hiZ; rw [h8Z_eq]; omega
                    · by_cases hiT3 : i = sT3
                      · subst hiT3
                        rw [fr8 sT3 (by decide) (by decide) (by decide), fr7 sT3 (by decide) (by decide) (by decide), hst6T3]
                        omega
                      · rw [hfr8 i hiT3 hiZ hiT1 hiT2]
                        exact hclean.2.2.2 i hI hM hK hP hPa
  have h10_pres : st10.stk sIn = s.stk sIn ∧ st10.stk sM = ones m ∧ st10.stk sK = k ∧
      st10.stk sP = s.stk sP ∧ st10.stk sPairs = packPairs acc := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fr10 sIn (by decide) (by decide) (by decide) (by decide) (by decide),
        fr9 sIn (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sIn (by decide) (by decide) (by decide) (by decide)]
    · rw [fr10 sM (by decide) (by decide) (by decide) (by decide) (by decide),
        fr9 sM (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sM (by decide) (by decide) (by decide) (by decide), hsM]
    · rw [fr10 sK (by decide) (by decide) (by decide) (by decide) (by decide),
        fr9 sK (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sK (by decide) (by decide) (by decide) (by decide), hsK]
    · rw [fr10 sP (by decide) (by decide) (by decide) (by decide) (by decide),
        fr9 sP (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sP (by decide) (by decide) (by decide) (by decide)]
    · rw [fr10 sPairs (by decide) (by decide) (by decide) (by decide) (by decide),
        fr9 sPairs (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr8 sPairs (by decide) (by decide) (by decide) (by decide), hsPairs]
  have hem10 : st10.emitted = s.emitted := by
    rw [em10, em9, em8, em7, em6, em5, em4, em3, em2, em1]
  have wrap10 : ∀ {st' : StackState 26} {b11 : Nat},
      CmdExec f cf cProcessAOracle st10 st' b11 →
      CmdExec f cf (cProcessABody s_coeff s_exp) s st'
        (((60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60) * (8 * L + 6) ^ (s_exp + 1) +
          200 * B + 400) + 1 + b11) := fun {st' b11} h11 =>
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq h11)))))))))).mono
      (by linarith [hcost10])
  -- Step 11: branch on b ≤ r.length
  by_cases hle : b ≤ r.length
  · simp only [hle, ↓reduceIte] at h10res
    set rb := r.take b
    have hrb_len : rb.length ≤ L := by simp only [rb, List.length_take]; omega
    obtain ⟨st', eO, emO, hOP, hclO, hOIn, hOM, hOK, hOSP⟩ :=
      cProcessAOracle_exec (f := f) (cf := cf) hF_len hcf_mono hf_len s_coeff s_exp m L
        k z rb acc hmL hkL hz_len hrb_len st10 h10res.1 hst10Z h10res.2.1
        h10_pres.2.1 h10_pres.2.2.1 h10_pres.2.2.2.2 hclean10
    have hpf : pairsOfFive (f 0) (f 1) s_coeff s_exp m k n_ones u w r h_n =
        pairsOfOracle (f 0) (f 1) m k z rb := by
      unfold pairsOfFive pairsOfOracle; dsimp only; exact if_pos hle
    refine ⟨st', (wrap10 eO).mono (by
        change _ + (550 * B + 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) + 750) ≤
          _ + 800 * B + 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) + 1200
        omega),
      emO.trans hem10, by rw [hpf, hOP], hclO,
      hOIn.trans h10_pres.1, hOM, hOK, hOSP.trans h10_pres.2.2.2.1⟩
  · simp only [hle, ↓reduceIte] at h10res
    have hpf : pairsOfFive (f 0) (f 1) s_coeff s_exp m k n_ones u w r h_n = [] := by
      unfold pairsOfFive; dsimp only; exact if_neg hle
    refine ⟨st10, (wrap10 (cIfFlag_exec_false h10res.1)).mono (by
        change _ + 2 ≤ _ + 800 * B + 2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B) + 1200
        omega), hem10,
      by rw [hpf, List.nil_append, h10_pres.2.2.2.2],
      hclean10, h10_pres.1, h10_pres.2.1, h10_pres.2.2.1, h10_pres.2.2.2.1⟩

lemma cProcessA_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hf_len : ∀ o w, (f o w).length ≤ cf o w.length)
    (s_coeff s_exp m L : Nat) (k a : Bits) (acc : List (Bits × Bits))
    (hmL : m ≤ L) (hkL : k.length ≤ L) (haL : a.length ≤ L)
    (s : StackState 26)
    (hsM : s.stk sM = ones m) (hsK : s.stk sK = k)
    (hsA : s.stk sA = a) (hsPairs : s.stk sPairs = packPairs acc)
    (hclean : CleanWork s (workBound cf s_coeff s_exp L)) :
    ∃ s', CmdExec f cf (cProcessA s_coeff s_exp) s s' (processACost cf s_coeff s_exp L) ∧
      s'.emitted = s.emitted ∧
      s'.stk sPairs = packPairs (pairsOfA (f 0) (f 1) s_coeff s_exp m k a ++ acc) ∧
      CleanWork s' (workBound cf s_coeff s_exp L) ∧
      s'.stk sIn = s.stk sIn ∧ s'.stk sM = ones m ∧ s'.stk sK = k ∧ s'.stk sP = s.stk sP := by
  set B := workBound cf s_coeff s_exp L
  have hB_ge : 20 * L + 20 ≤ B := by dsimp only [B, workBound]; omega
  have hB1 : 1 ≤ B := by omega
  -- Unpack 1: sA -> sN
  obtain ⟨st1, e1, em1, hc1, hr1, fr1⟩ := cUnpackOne_clean (f := f) (cf := cf) sA sN hB1 s hclean
  rw [hsA] at hr1
  cases hu1 : unpackOneSpec a with
  | none =>
    rw [hu1] at hr1
    have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by simp [pairsOfA, unpackExact, hu1]
    refine ⟨st1, (e1.seq (cIfFlag_exec_false hr1.1)).mono (by rw [hsA]; simp only [processACost, B]; omega), em1,
      by rw [hpa, List.nil_append, fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
      hc1, fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
      by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
      fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | some p1 =>
    rcases p1 with ⟨n_ones, r1⟩; rw [hu1] at hr1
    have hl1 := unpackOneSpec_some_length hu1
    -- Unpack 2: sA -> sU
    obtain ⟨st2, e2, em2, hc2, hr2, fr2⟩ := cUnpackOne_clean (f := f) (cf := cf) sA sU hB1 st1 hc1
    rw [hr1.2.2] at hr2
    cases hu2 : unpackOneSpec r1 with
    | none =>
      rw [hu2] at hr2
      have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by simp [pairsOfA, unpackExact, hu1, hu2]
      refine ⟨st2, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_false hr2.1)))).mono
        (by rw [hsA, hr1.2.2]; simp only [processACost, B]; omega), em2.trans em1,
        by rw [hpa, List.nil_append,
          fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
        hc2,
        by rw [fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
        by rw [fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
        by rw [fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
        by rw [fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
    | some p2 =>
      rcases p2 with ⟨u, r2⟩; rw [hu2] at hr2
      have hl2 := unpackOneSpec_some_length hu2
      -- Unpack 3: sA -> sW
      obtain ⟨st3, e3, em3, hc3, hr3, fr3⟩ := cUnpackOne_clean (f := f) (cf := cf) sA sW hB1 st2 hc2
      rw [hr2.2.2] at hr3
      cases hu3 : unpackOneSpec r2 with
      | none =>
        rw [hu3] at hr3
        have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by simp [pairsOfA, unpackExact, hu1, hu2, hu3]
        refine ⟨st3, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_true hr2.1 (e3.seq (cIfFlag_exec_false hr3.1)))))).mono
          (by rw [hsA, hr1.2.2, hr2.2.2]; simp only [processACost, B]; omega),
          by rw [em3, em2, em1],
          by rw [hpa, List.nil_append,
            fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
          hc3,
          by rw [fr3 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
          by rw [fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
          by rw [fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
          by rw [fr3 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
      | some p3 =>
        rcases p3 with ⟨w, r3⟩; rw [hu3] at hr3
        have hl3 := unpackOneSpec_some_length hu3
        -- Unpack 4: sA -> sR
        obtain ⟨st4, e4, em4, hc4, hr4, fr4⟩ := cUnpackOne_clean (f := f) (cf := cf) sA sR hB1 st3 hc3
        rw [hr3.2.2] at hr4
        cases hu4 : unpackOneSpec r3 with
        | none =>
          rw [hu4] at hr4
          have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by simp [pairsOfA, unpackExact, hu1, hu2, hu3, hu4]
          refine ⟨st4, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_true hr2.1 (e3.seq (cIfFlag_exec_true hr3.1 (e4.seq (cIfFlag_exec_false hr4.1)))))))).mono
            (by rw [hsA, hr1.2.2, hr2.2.2, hr3.2.2]; simp only [processACost, B]; omega),
            by rw [em4, em3, em2, em1],
            by rw [hpa, List.nil_append,
              fr4 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
            hc4,
            by rw [fr4 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by rw [fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
            by rw [fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
            by rw [fr4 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr3 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
        | some p4 =>
          rcases p4 with ⟨r, r4⟩; rw [hu4] at hr4
          have hl4 := unpackOneSpec_some_length hu4
          -- Unpack 5: sA -> sH
          obtain ⟨st5, e5, em5, hc5, hr5, fr5⟩ := cUnpackOne_clean (f := f) (cf := cf) sA sH hB1 st4 hc4
          rw [hr4.2.2] at hr5
          cases hu5 : unpackOneSpec r4 with
          | none =>
            rw [hu5] at hr5
            have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by simp [pairsOfA, unpackExact, hu1, hu2, hu3, hu4, hu5]
            refine ⟨st5, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_true hr2.1
              (e3.seq (cIfFlag_exec_true hr3.1 (e4.seq (cIfFlag_exec_true hr4.1 (e5.seq (cIfFlag_exec_false hr5.1)))))))))).mono
              (by rw [hsA, hr1.2.2, hr2.2.2, hr3.2.2, hr4.2.2]; simp only [processACost, B]; omega),
              by rw [em5, em4, em3, em2, em1],
              by rw [hpa, List.nil_append,
                fr5 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr4 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
              hc5,
              by rw [fr5 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr4 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
              by rw [fr5 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
              by rw [fr5 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
              by rw [fr5 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr4 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr3 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
          | some p5 =>
            rcases p5 with ⟨h_n, r5⟩; rw [hu5] at hr5
            have hl5 := unpackOneSpec_some_length hu5
            cases r5 with
            | cons bit rest5 =>
              have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a = [] := by
                simp [pairsOfA, unpackExact, hu1, hu2, hu3, hu4, hu5]
              have e6 := cIfEmpty_exec_ne (f := f) (cf := cf) (body := cProcessABody s_coeff s_exp) (by rw [hr5.2.2]; simp)
              refine ⟨st5, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_true hr2.1
                (e3.seq (cIfFlag_exec_true hr3.1 (e4.seq (cIfFlag_exec_true hr4.1 (e5.seq (cIfFlag_exec_true hr5.1 e6)))))))))).mono
                (by rw [hsA, hr1.2.2, hr2.2.2, hr3.2.2, hr4.2.2]; simp only [processACost, B]; omega),
                by rw [em5, em4, em3, em2, em1],
                by rw [hpa, List.nil_append,
                  fr5 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs],
                hc5,
                by rw [fr5 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
                by rw [fr5 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM],
                by rw [fr5 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK],
                by rw [fr5 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            | nil =>
              -- Exact 5-tuple! Call cProcessABody_exec
              have h5M : st5.stk sM = ones m := by
                rw [fr5 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM]
              have h5K : st5.stk sK = k := by
                rw [fr5 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK]
              have h5N : st5.stk sN = n_ones := by
                rw [fr5 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr1.2.1]
              have h5U : st5.stk sU = u := by
                rw [fr5 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2.2.1]
              have h5W : st5.stk sW = w := by
                rw [fr5 sW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr3.2.1]
              have h5R : st5.stk sR = r := by
                rw [fr5 sR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr4.2.1]
              have h5Pairs : st5.stk sPairs = packPairs acc := by
                rw [fr5 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPairs]
              obtain ⟨st6, e6, em6, h6P, hc6, h6In, h6M, h6K, h6SP⟩ :=
                cProcessABody_exec (f := f) (cf := cf) hF_len hcf_mono hf_len s_coeff s_exp m L
                  k n_ones u w r h_n acc hmL hkL (by omega) st5 h5M h5K h5N h5U h5W h5R hr5.2.1 h5Pairs hc5
              have hpa : pairsOfA (f 0) (f 1) s_coeff s_exp m k a =
                  pairsOfFive (f 0) (f 1) s_coeff s_exp m k n_ones u w r h_n := by
                simp [pairsOfA, pairsOfFive, unpackExact, hu1, hu2, hu3, hu4, hu5]
              refine ⟨st6, (e1.seq (cIfFlag_exec_true hr1.1 (e2.seq (cIfFlag_exec_true hr2.1
                (e3.seq (cIfFlag_exec_true hr3.1 (e4.seq (cIfFlag_exec_true hr4.1 (e5.seq (cIfFlag_exec_true hr5.1
                  (cIfEmpty_exec_empty hr5.2.2 e6))))))))))).mono
                (by rw [hsA, hr1.2.2, hr2.2.2, hr3.2.2, hr4.2.2]; simp only [processACost, B]; omega),
                by rw [em6, em5, em4, em3, em2, em1],
                by rw [hpa, h6P], hc6,
                by rw [h6In, fr5 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sIn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
                h6M, h6K,
                by rw [h6SP, fr5 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr4 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr3 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩

lemma cInnerSearch_exec {B : Nat} (hB1 : 1 ≤ B) {u du : Bits} (huB : u.length + du.length ≤ B)
    (qs : List (Bits × Bits)) (hqsB : ∀ q ∈ qs, q.1.length + q.2.length ≤ B) :
    ∀ (s : StackState 26),
      s.stk sU = u → s.stk sW = du → s.stk sInner = packPairs qs →
      s.stk sT1 = [] → s.stk sT2 = [] → s.stk sLF = [] →
      (s.stk sY1).length ≤ B → (s.stk sY2).length ≤ B →
      (s.stk sT3).length ≤ 3 * B + 2 → (s.stk sFlag).length ≤ B →
      ∃ s', CmdExec f cf cInnerSearch s s'
          (qs.length * (110 * (packPairs qs).length + 500 * B + 500) + 3 * (s.stk sPairs).length + 100) ∧
        s'.stk sInner = [] ∧ s'.stk sT1 = [] ∧ s'.stk sT2 = [] ∧ s'.stk sLF = [] ∧
        (s'.stk sY1).length ≤ B ∧ (s'.stk sY2).length ≤ B ∧
        (s'.stk sT3).length ≤ 3 * B + 2 ∧ (s'.stk sFlag).length ≤ B ∧
        s'.stk sU = u ∧ s'.stk sW = du ∧
        ((∃ q ∈ qs, u ≠ q.1 ∧ du = q.2) →
          s'.stk sPairs = [] ∧ ∃ q ∈ qs, u ≠ q.1 ∧ du = q.2 ∧ s'.emitted = s.emitted ++ pack [u, q.1]) ∧
        ((∀ q ∈ qs, u = q.1 ∨ du ≠ q.2) →
          s'.stk sPairs = s.stk sPairs ∧ s'.emitted = s.emitted) := by
  induction qs with
  | nil =>
    intro s hsU hsW hsIn hT1 hT2 hLF hY1 hY2 hT3 hFl
    refine ⟨s, (CmdExec.whileEmpty hsIn).mono (by omega), hsIn, hT1, hT2, hLF, hY1, hY2, hT3, hFl, hsU, hsW,
      (by rintro ⟨q, hq, _⟩; cases hq), fun _ => ⟨rfl, rfl⟩⟩
  | cons q rest ih =>
    intro s hsU hsW hsIn hT1 hT2 hLF hY1 hY2 hT3 hFl
    rcases q with ⟨y1, y2⟩
    have hqB : y1.length + y2.length ≤ B := hqsB (y1, y2) (by simp)
    have hrestB : ∀ q' ∈ rest, q'.1.length + q'.2.length ≤ B := fun q' hq' => hqsB q' (by simp [hq'])
    have hne : s.stk sInner ≠ [] := by
      rw [hsIn, packPairs_cons]; simp [pack, ones]
    have hrest_le : (packPairs rest).length ≤ (packPairs ((y1, y2) :: rest)).length := by
      rw [packPairs_cons]; simp only [List.length_append]; omega
    -- Step 1: unpack y1 from sInner
    obtain ⟨st1, e1, em1, h1T1, h1T2, h1LF, h1res, fr1⟩ := h4UnpackOne (f := f) (cf := cf) sInner sY1 sFlag sT1 sT2 sLF s
    have hu1 : unpackOneSpec (s.stk sInner) = some (y1, pack [y2] ++ packPairs rest) := by
      rw [hsIn, packPairs_cons, List.append_assoc]; exact unpackOneSpec_pack_cons y1 _
    rw [hu1] at h1res
    -- Step 2: unpack y2 from sInner
    obtain ⟨st2, e2, em2, h2T1, h2T2, h2LF, h2res, fr2⟩ := h4UnpackOne (f := f) (cf := cf) sInner sY2 sFlag sT1 sT2 sLF st1
    have hu2 : unpackOneSpec (st1.stk sInner) = some (y2, packPairs rest) := by
      rw [h1res.2.2]; exact unpackOneSpec_pack_cons y2 _
    rw [hu2] at h2res
    -- Step 3: cEqStacks sU sY1
    obtain ⟨st3, e3, em3, h3Fl, h3T1, h3T2, h3LF, fr3⟩ := h4EqStacks (f := f) (cf := cf) sU sY1 sFlag sT1 sT2 sLF st2
    have hst2U : st2.stk sU = u := by
      rw [fr2 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsU]
    have hst2Y1 : st2.stk sY1 = y1 := by
      rw [fr2 sY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1res.2.1]
    have hst2W : st2.stk sW = du := by
      rw [fr2 sW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsW]
    have hst3U : st3.stk sU = u := by rw [fr3 sU (by decide) (by decide) (by decide) (by decide), hst2U]
    have hst3W : st3.stk sW = du := by rw [fr3 sW (by decide) (by decide) (by decide) (by decide), hst2W]
    have hst3Y1 : st3.stk sY1 = y1 := by rw [fr3 sY1 (by decide) (by decide) (by decide) (by decide), hst2Y1]
    have hst3Y2 : st3.stk sY2 = y2 := by rw [fr3 sY2 (by decide) (by decide) (by decide) (by decide), h2res.2.1]
    have hst3In : st3.stk sInner = packPairs rest := by
      rw [fr3 sInner (by decide) (by decide) (by decide) (by decide), h2res.2.2]
    have hst3P : st3.stk sPairs = s.stk sPairs := by
      rw [fr3 sPairs (by decide) (by decide) (by decide) (by decide),
        fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hst3T3 : (st3.stk sT3).length ≤ 3 * B + 2 := by
      rw [fr3 sT3 (by decide) (by decide) (by decide) (by decide),
        fr2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT3
    have hst1Y2_len : (st1.stk sY2).length ≤ B := by
      rw [fr1 sY2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hY2
    have hst1In_len : (st1.stk sInner).length ≤ (packPairs ((y1, y2) :: rest)).length := by
      rw [h1res.2.2, packPairs_cons, List.append_assoc]; simp only [List.length_append]; omega
    rw [hst2U, hst2Y1] at h3Fl
    -- Branch on u = y1
    by_cases huy : u = y1
    · -- Equal: skip inner check, recurse on rest!
      simp only [huy, ↓reduceIte] at h3Fl
      obtain ⟨s', ex', hsIn', hT1', hT2', hLF', hY1', hY2', hT3', hFl', hsU', hsW', hfound', hnone'⟩ :=
        ih hrestB st3 hst3U hst3W hst3In h3T1 h3T2 h3LF (by rw [hst3Y1]; omega) (by rw [hst3Y2]; omega)
          hst3T3 (by rw [h3Fl]; simpa using hB1)
      have hrest_step : rest.length * (110 * (packPairs rest).length + 500 * B + 500) ≤
          rest.length * (110 * (packPairs ((y1, y2) :: rest)).length + 500 * B + 500) :=
        Nat.mul_le_mul_left _ (by omega)
      refine ⟨s', (CmdExec.whileStep hne
        (e1.seq (CmdExec.branchTrue h1res.1 (e2.seq (CmdExec.branchTrue h2res.1
          (e3.seq (CmdExec.branchTrue h3Fl (CmdExec.skip st3))))))) ex').mono ?_,
        hsIn', hT1', hT2', hLF', hY1', hY2', hT3', hFl', hsU', hsW', ?_, ?_⟩
      · rw [hsIn, hT1, hT2, hLF, h1res.1, h1T1, h1T2, h1LF, hst2U, hst2Y1, h2res.1, h2T1, h2T2, h2LF, hst3P]
        simp only [List.length_nil, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro ⟨q, hq, hne_q, heq_q⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact (hne_q huy).elim
        · obtain ⟨hP', q', hq'', hne', heq', hem'⟩ := hfound' ⟨q, hq', hne_q, heq_q⟩
          exact ⟨hP', q', List.mem_cons_of_mem _ hq'', hne', heq', by rw [hem', em3, em2, em1]⟩
      · intro hall
        have ⟨hP', hem'⟩ := hnone' (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        exact ⟨hP'.trans hst3P, by rw [hem', em3, em2, em1]⟩
    · -- u ≠ y1: h3Fl : st3.stk sFlag = []! Check cEqStacks sW sY2
      simp only [huy, ↓reduceIte] at h3Fl
      obtain ⟨st4, e4, em4, h4Fl, h4T1, h4T2, h4LF, fr4⟩ := h4EqStacks (f := f) (cf := cf) sW sY2 sFlag sT1 sT2 sLF st3
      rw [hst3W, hst3Y2] at h4Fl
      have hst4U : st4.stk sU = u := by rw [fr4 sU (by decide) (by decide) (by decide) (by decide), hst3U]
      have hst4W : st4.stk sW = du := by rw [fr4 sW (by decide) (by decide) (by decide) (by decide), hst3W]
      have hst4Y1 : st4.stk sY1 = y1 := by rw [fr4 sY1 (by decide) (by decide) (by decide) (by decide), hst3Y1]
      have hst4Y2 : st4.stk sY2 = y2 := by rw [fr4 sY2 (by decide) (by decide) (by decide) (by decide), hst3Y2]
      have hst4In : st4.stk sInner = packPairs rest := by rw [fr4 sInner (by decide) (by decide) (by decide) (by decide), hst3In]
      have hst4P : st4.stk sPairs = s.stk sPairs := by rw [fr4 sPairs (by decide) (by decide) (by decide) (by decide), hst3P]
      have hst4T3 : (st4.stk sT3).length ≤ 3 * B + 2 := by rw [fr4 sT3 (by decide) (by decide) (by decide) (by decide)]; exact hst3T3
      by_cases hdy : du = y2
      · -- COLLISION FOUND!! Emit pack [u, y1], clear sInner and sPairs, exit loop!
        simp only [hdy, ↓reduceIte] at h4Fl
        obtain ⟨st5, e5, em5, h5T3, fr5⟩ := cClear_exec (f := f) (cf := cf) sT3 st4
        obtain ⟨st6, e6, em6, h6T3, h6T1, h6T2, fr6⟩ := h4PrependPack (f := f) (cf := cf) sY1 sT3 sT1 sT2 st5
          (by rw [fr5 sT1 (by decide), h4T1]) (by rw [fr5 sT2 (by decide), h4T2])
        obtain ⟨st7, e7, em7, h7T3, h7T1, h7T2, fr7⟩ := h4PrependPack (f := f) (cf := cf) sU sT3 sT1 sT2 st6 h6T1 h6T2
        have hst5Y1 : st5.stk sY1 = y1 := by rw [fr5 sY1 (by decide), hst4Y1]
        have hst6U : st6.stk sU = u := by rw [fr6 sU (by decide) (by decide) (by decide), fr5 sU (by decide), hst4U]
        have h7T3_eq : st7.stk sT3 = pack [u, y1] := by
          rw [h7T3, hst6U, h6T3, hst5Y1, h5T3]; simp [pack, List.append_assoc]
        obtain ⟨st8, e8, em8, h8T3, fr8⟩ := cEmitStack_exec (f := f) (cf := cf) sT3 st7
        obtain ⟨st9, e9, em9, h9In, fr9⟩ := cClear_exec (f := f) (cf := cf) sInner st8
        obtain ⟨st10, e10, em10, h10P, fr10⟩ := cClear_exec (f := f) (cf := cf) sPairs st9
        have hst8In : st8.stk sInner = packPairs rest := by
          rw [fr8 sInner (by decide), fr7 sInner (by decide) (by decide) (by decide),
            fr6 sInner (by decide) (by decide) (by decide), fr5 sInner (by decide), hst4In]
        have hst9P : st9.stk sPairs = s.stk sPairs := by
          rw [fr9 sPairs (by decide), fr8 sPairs (by decide),
            fr7 sPairs (by decide) (by decide) (by decide), fr6 sPairs (by decide) (by decide) (by decide),
            fr5 sPairs (by decide), hst4P]
        have hst10In : st10.stk sInner = [] := by rw [fr10 sInner (by decide), h9In]
        have hpk_len : (pack [u, y1]).length ≤ 4 * B + 2 := by
          simp only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]; omega
        refine ⟨st10, (CmdExec.whileStep hne
          (e1.seq (CmdExec.branchTrue h1res.1 (e2.seq (CmdExec.branchTrue h2res.1
            (e3.seq (CmdExec.branchEmpty h3Fl (e4.seq (cIfFlag_exec_true h4Fl
              (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10)))))))))))))
          (CmdExec.whileEmpty hst10In)).mono ?_,
          hst10In,
          by rw [fr10 sT1 (by decide), fr9 sT1 (by decide), fr8 sT1 (by decide), h7T1],
          by rw [fr10 sT2 (by decide), fr9 sT2 (by decide), fr8 sT2 (by decide), h7T2],
          by rw [fr10 sLF (by decide), fr9 sLF (by decide), fr8 sLF (by decide),
            fr7 sLF (by decide) (by decide) (by decide), fr6 sLF (by decide) (by decide) (by decide),
            fr5 sLF (by decide), h4LF],
          by rw [fr10 sY1 (by decide), fr9 sY1 (by decide), fr8 sY1 (by decide),
            fr7 sY1 (by decide) (by decide) (by decide), fr6 sY1 (by decide) (by decide) (by decide), hst5Y1]; omega,
          by rw [fr10 sY2 (by decide), fr9 sY2 (by decide), fr8 sY2 (by decide),
            fr7 sY2 (by decide) (by decide) (by decide), fr6 sY2 (by decide) (by decide) (by decide),
            fr5 sY2 (by decide), hst4Y2]; omega,
          by rw [fr10 sT3 (by decide), fr9 sT3 (by decide), h8T3]; simp,
          by rw [fr10 sFlag (by decide), fr9 sFlag (by decide), fr8 sFlag (by decide),
            fr7 sFlag (by decide) (by decide) (by decide), fr6 sFlag (by decide) (by decide) (by decide),
            fr5 sFlag (by decide), h4Fl]; simpa using hB1,
          by rw [fr10 sU (by decide), fr9 sU (by decide), fr8 sU (by decide),
            fr7 sU (by decide) (by decide) (by decide), hst6U],
          by rw [fr10 sW (by decide), fr9 sW (by decide), fr8 sW (by decide),
            fr7 sW (by decide) (by decide) (by decide), fr6 sW (by decide) (by decide) (by decide),
            fr5 sW (by decide), hst4W],
          fun _ => ⟨h10P, (y1, y2), by simp, huy, hdy, by
            rw [em10, em9, em8, h7T3_eq, em7, em6, em5, em4, em3, em2, em1]⟩,
          fun hall => by rcases hall (y1, y2) (by simp) with h | h; exact (huy h).elim; exact (h hdy).elim⟩
        · rw [hsIn, hT1, hT2, hLF, h1res.1, h1T1, h1T2, h1LF, hst2U, hst2Y1, h2res.1, h2T1, h2T2, h2LF,
            hst3W, hst3Y2, h3Fl, h3T1, h3T2, h3LF, hst5Y1, hst6U, h7T3_eq, hst8In, hst9P]
          simp only [List.length_nil, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      · -- u ≠ y1, du ≠ y2: no match on q, recurse on rest!
        simp only [hdy, ↓reduceIte] at h4Fl
        obtain ⟨s', ex', hsIn', hT1', hT2', hLF', hY1', hY2', hT3', hFl', hsU', hsW', hfound', hnone'⟩ :=
          ih hrestB st4 hst4U hst4W hst4In h4T1 h4T2 h4LF (by rw [hst4Y1]; omega) (by rw [hst4Y2]; omega)
            hst4T3 (by rw [h4Fl]; simp)
        have hrest_step : rest.length * (110 * (packPairs rest).length + 500 * B + 500) ≤
            rest.length * (110 * (packPairs ((y1, y2) :: rest)).length + 500 * B + 500) :=
          Nat.mul_le_mul_left _ (by omega)
        refine ⟨s', (CmdExec.whileStep hne
          (e1.seq (CmdExec.branchTrue h1res.1 (e2.seq (CmdExec.branchTrue h2res.1
            (e3.seq (CmdExec.branchEmpty h3Fl (e4.seq (cIfFlag_exec_false h4Fl)))))))) ex').mono ?_,
          hsIn', hT1', hT2', hLF', hY1', hY2', hT3', hFl', hsU', hsW', ?_, ?_⟩
        · rw [hsIn, hT1, hT2, hLF, h1res.1, h1T1, h1T2, h1LF, hst2U, hst2Y1, h2res.1, h2T1, h2T2, h2LF,
            hst3W, hst3Y2, h3Fl, h3T1, h3T2, h3LF, hst4P]
          simp only [List.length_nil, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · intro ⟨q, hq, hne_q, heq_q⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact (hdy heq_q).elim
          · obtain ⟨hP', q', hq'', hne', heq', hem'⟩ := hfound' ⟨q, hq', hne_q, heq_q⟩
            exact ⟨hP', q', List.mem_cons_of_mem _ hq'', hne', heq', by rw [hem', em4, em3, em2, em1]⟩
        · intro hall
          have ⟨hP', hem'⟩ := hnone' (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          exact ⟨hP'.trans hst4P, by rw [hem', em4, em3, em2, em1]⟩

lemma cSearchPairs_exec {B : Nat} (hB1 : 1 ≤ B)
    (ps : List (Bits × Bits)) (hpsB : ∀ p ∈ ps, p.1.length + p.2.length ≤ B) :
    ∀ (s : StackState 26),
      s.stk sPairs = packPairs ps →
      s.stk sT1 = [] → s.stk sT2 = [] → s.stk sLF = [] →
      (s.stk sU).length ≤ B → (s.stk sW).length ≤ B →
      (s.stk sY1).length ≤ B → (s.stk sY2).length ≤ B →
      (s.stk sInner).length ≤ B → (s.stk sT3).length ≤ 3 * B + 2 → (s.stk sFlag).length ≤ B →
      ∃ s', CmdExec f cf cSearchPairs s s'
          (ps.length * ((ps.length + 1) * (150 * (packPairs ps).length + 550 * B + 700) + 100) + 10) ∧
        (hasCollision ps →
          ∃ p1 ∈ ps, ∃ p2 ∈ ps, p1.1 ≠ p2.1 ∧ p1.2 = p2.2 ∧ s'.emitted = s.emitted ++ pack [p1.1, p2.1]) := by
  induction ps with
  | nil =>
    intro s hsP _ _ _ _ _ _ _ _ _ _
    exact ⟨s, (CmdExec.whileEmpty hsP).mono (by omega), fun ⟨p, hp, _⟩ => by cases hp⟩
  | cons p rest ih =>
    intro s hsP hT1 hT2 hLF hU hW hY1 hY2 hIn hT3 hFl
    rcases p with ⟨u, du⟩
    have hpB : u.length + du.length ≤ B := hpsB (u, du) (by simp)
    have hrestB : ∀ q ∈ rest, q.1.length + q.2.length ≤ B := fun q hq => hpsB q (by simp [hq])
    have hne : s.stk sPairs ≠ [] := by rw [hsP, packPairs_cons]; simp [pack, ones]
    have hrest_le : (packPairs rest).length ≤ (packPairs ((u, du) :: rest)).length := by
      rw [packPairs_cons]; simp only [List.length_append]; omega
    -- Step 1: unpack u from sPairs
    obtain ⟨st1, e1, em1, h1T1, h1T2, h1LF, h1res, fr1⟩ := h4UnpackOne (f := f) (cf := cf) sPairs sU sFlag sT1 sT2 sLF s
    have hu1 : unpackOneSpec (s.stk sPairs) = some (u, pack [du] ++ packPairs rest) := by
      rw [hsP, packPairs_cons, List.append_assoc]; exact unpackOneSpec_pack_cons u _
    rw [hu1] at h1res
    -- Step 2: unpack du from sPairs
    obtain ⟨st2, e2, em2, h2T1, h2T2, h2LF, h2res, fr2⟩ := h4UnpackOne (f := f) (cf := cf) sPairs sW sFlag sT1 sT2 sLF st1
    have hu2 : unpackOneSpec (st1.stk sPairs) = some (du, packPairs rest) := by
      rw [h1res.2.2]; exact unpackOneSpec_pack_cons du _
    rw [hu2] at h2res
    -- Step 3: cCopyTo sPairs sInner sT1 sT2
    obtain ⟨st3, e3, em3, h3In, h3T1, h3T2, fr3⟩ := h4CopyTo (f := f) (cf := cf) sPairs sInner sT1 sT2 st2 h2T1 h2T2
    rw [h2res.2.2] at h3In
    have hst3U : st3.stk sU = u := by
      rw [fr3 sU (by decide) (by decide) (by decide),
        fr2 sU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1res.2.1]
    have hst3W : st3.stk sW = du := by rw [fr3 sW (by decide) (by decide) (by decide), h2res.2.1]
    have hst3P : st3.stk sPairs = packPairs rest := by
      rw [fr3 sPairs (by decide) (by decide) (by decide), h2res.2.2]
    have hst3LF : st3.stk sLF = [] := by rw [fr3 sLF (by decide) (by decide) (by decide), h2LF]
    have hst3Y1 : (st3.stk sY1).length ≤ B := by
      rw [fr3 sY1 (by decide) (by decide) (by decide),
        fr2 sY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hY1
    have hst3Y2 : (st3.stk sY2).length ≤ B := by
      rw [fr3 sY2 (by decide) (by decide) (by decide),
        fr2 sY2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sY2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hY2
    have hst3T3 : (st3.stk sT3).length ≤ 3 * B + 2 := by
      rw [fr3 sT3 (by decide) (by decide) (by decide),
        fr2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT3
    have hst3Fl : (st3.stk sFlag).length ≤ B := by
      rw [fr3 sFlag (by decide) (by decide) (by decide), h2res.1]; simpa using hB1
    have hst1W_len : (st1.stk sW).length ≤ B := by
      rw [fr1 sW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hW
    have hst2In_len : (st2.stk sInner).length ≤ B := by
      rw [fr2 sInner (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fr1 sInner (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hIn
    have hst1P_len : (st1.stk sPairs).length ≤ (packPairs ((u, du) :: rest)).length := by
      rw [h1res.2.2, packPairs_cons, List.append_assoc]; simp only [List.length_append]; omega
    -- Step 4: cInnerSearch
    obtain ⟨st4, e4, h4In, h4T1, h4T2, h4LF, h4Y1, h4Y2, h4T3, h4Fl, h4U, h4W, h4found, h4none⟩ :=
      cInnerSearch_exec (f := f) (cf := cf) hB1 hpB rest hrestB st3 hst3U hst3W h3In h3T1 h3T2 hst3LF
        hst3Y1 hst3Y2 hst3T3 hst3Fl
    have hbody_m : CmdExec f cf (cSeqs [
        cUnpackOne sPairs sU sFlag sT1 sT2 sLF,
        .branch sFlag (cClear sPairs) (cClear sPairs) (cSeqs [
          cUnpackOne sPairs sW sFlag sT1 sT2 sLF,
          .branch sFlag (cClear sPairs) (cClear sPairs) (cSeqs [
            cCopyTo sPairs sInner sT1 sT2,
            cInnerSearch
          ])
        ])
      ]) s st4 ((rest.length + 1 + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) + 90) := by
      refine (e1.seq (CmdExec.branchTrue h1res.1 (e2.seq (CmdExec.branchTrue h2res.1 (e3.seq e4))))).mono ?_
      rw [hsP, hT1, hT2, hLF, h1res.1, h1T1, h1T2, h1LF, h2res.2.2, hst3P]
      simp only [List.length_nil, List.length_cons]
      have h1 : rest.length * (110 * (packPairs rest).length + 500 * B + 500) ≤
          rest.length * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (rest.length + 1 + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) =
          rest.length * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) +
          2 * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) := by ring
      omega
    by_cases hex : ∃ q ∈ rest, u ≠ q.1 ∧ du = q.2
    · -- Collision found in inner search: st4.stk sPairs = []!
      obtain ⟨h4P, q, hq, hne_q, heq_q, hem4⟩ := h4found hex
      refine ⟨st4, (CmdExec.whileStep hne hbody_m (CmdExec.whileEmpty h4P)).mono ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · intro _
        exact ⟨(u, du), by simp, q, List.mem_cons_of_mem _ hq, hne_q, heq_q, by rw [hem4, em3, em2, em1]⟩
    · -- No collision with (u, du): st4.stk sPairs = packPairs rest, recurse on rest!
      have hall : ∀ q ∈ rest, u = q.1 ∨ du ≠ q.2 := by
        intro q hq; by_contra h; push_neg at h; exact hex ⟨q, hq, h⟩
      obtain ⟨h4P, hem4⟩ := h4none hall
      rw [hst3P] at h4P
      obtain ⟨s', ex', hcoll'⟩ := ih hrestB st4 h4P h4T1 h4T2 h4LF
        (by rw [h4U]; omega) (by rw [h4W]; omega) h4Y1 h4Y2 (by rw [h4In]; simp) h4T3 h4Fl
      have hih_le : rest.length * ((rest.length + 1) * (150 * (packPairs rest).length + 550 * B + 700) + 100) ≤
          rest.length * ((rest.length + 1 + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) + 100) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul (by omega) (by omega)
      refine ⟨s', (CmdExec.whileStep hne hbody_m ex').mono ?_, ?_⟩
      · have hsplit :
            ((u, du) :: rest).length * ((((u, du) :: rest).length + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) + 100) =
            rest.length * ((rest.length + 1 + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) + 100) +
            ((rest.length + 1 + 1) * (150 * (packPairs ((u, du) :: rest)).length + 550 * B + 700) + 100) := by
          simp only [List.length_cons]; ring
        rw [hsplit]; omega
      · intro hcol
        have hcol_rest : hasCollision rest := by
          rcases hcol with ⟨p1, hp1, p2, hp2, hne12, heq12⟩
          rcases List.mem_cons.mp hp1 with rfl | hp1'
          · rcases List.mem_cons.mp hp2 with rfl | hp2'
            · exact (hne12 rfl).elim
            · rcases hall p2 hp2' with h | h
              · exact (hne12 h).elim
              · exact (h heq12).elim
          · rcases List.mem_cons.mp hp2 with rfl | hp2'
            · rcases hall p1 hp1' with h | h
              · exact (hne12 h.symm).elim
              · exact (h heq12.symm).elim
            · exact ⟨p1, hp1', p2, hp2', hne12, heq12⟩
        obtain ⟨p1, hp1, p2, hp2, hne12, heq12, hem'⟩ := hcoll' hcol_rest
        exact ⟨p1, List.mem_cons_of_mem _ hp1, p2, List.mem_cons_of_mem _ hp2, hne12, heq12,
          by rw [hem', hem4, em3, em2, em1]⟩

def h4TotalCost (cf : Fin 2 → Nat → Nat) (s_coeff s_exp L : Nat) : Nat :=
  let B := workBound cf s_coeff s_exp L
  let maxP := L * cf 1 (18 * L + 12)
  let searchC := maxP * ((maxP + 1) * (150 * (maxP * (2 * B + 2)) + 550 * B + 700) + 100) + 10
  L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) + searchC + 200 * B + 1000

lemma h4TotalCost_poly (cf : Fin 2 → Nat → Nat)
    (hcf_poly : ∃ C0 D0, ∀ o n, cf o n ≤ budget C0 D0 n) (s_coeff s_exp : Nat) :
    ∃ C D : Nat, ∀ L, h4TotalCost cf s_coeff s_exp L ≤ budget C D L := by
  obtain ⟨C0, D0, hC0⟩ := hcf_poly
  let cF' := C0 * (6 + 1) ^ D0
  let dF' := D0 * 1
  let cS' := C0 * (18 + 1) ^ D0
  let dS' := D0 * 1
  let cB' := s_coeff * (8 + 1) ^ s_exp
  let dB' := s_exp * 1
  have hcf0_b : ∀ L, cf 0 (6 * L + 5) ≤ cF' * (L + 1) ^ dF' := fun L =>
    (hC0 0 _).trans ((budget_mono (by simp [budget]; omega)).trans (budget_comp_le C0 D0 6 1 L))
  have hcf1_b : ∀ L, cf 1 (18 * L + 12) ≤ cS' * (L + 1) ^ dS' := fun L =>
    (hC0 1 _).trans ((budget_mono (by simp [budget]; omega)).trans (budget_comp_le C0 D0 18 1 L))
  have hbud_b : ∀ L, budget s_coeff s_exp (8 * L + 5) ≤ cB' * (L + 1) ^ dB' := fun L =>
    (budget_mono (by simp [budget]; omega)).trans (budget_comp_le s_coeff s_exp 8 1 L)
  let cB1 := 20 + cB' + cS' + 1
  let dB1 := max 1 (max dB' dS')
  have hB_le : ∀ L, workBound cf s_coeff s_exp L ≤ cB1 * (L + 1) ^ dB1 := fun L => by
    have h1 : 20 * L + 20 ≤ 20 * (L + 1) ^ dB1 := by
      have hp : L + 1 ≤ (L + 1) ^ dB1 := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos L) (le_max_left 1 (max dB' dS'))
      omega
    have h2 : budget s_coeff s_exp (8 * L + 5) ≤ cB' * (L + 1) ^ dB1 :=
      (hbud_b L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h3 : cf 1 (18 * L + 12) ≤ cS' * (L + 1) ^ dB1 :=
      (hcf1_b L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    calc workBound cf s_coeff s_exp L
        = (20 * L + 20) + budget s_coeff s_exp (8 * L + 5) + cf 1 (18 * L + 12) := rfl
      _ ≤ 20 * (L + 1) ^ dB1 + cB' * (L + 1) ^ dB1 + cS' * (L + 1) ^ dB1 := by omega
      _ ≤ (20 + cB' + cS' + 1) * (L + 1) ^ dB1 := by
          have : 20 * (L + 1) ^ dB1 + cB' * (L + 1) ^ dB1 + cS' * (L + 1) ^ dB1 =
              (20 + cB' + cS') * (L + 1) ^ dB1 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  let D := max (s_exp + 2) (3 * dB1 + 3 * dS' + dF' + 4)
  let cK := 60 * (s_exp + 1) * 2 ^ (s_exp + 1) + 55 * s_coeff + 60
  let C1 := cK * 8 ^ (s_exp + 1) + 1006 * cB1 + 2 * cS' * (cF' + 500 * cB1) + 2145
  let C2 := 150 * (cS' + 1) ^ 3 * (2 * cB1 + 2) + 550 * (cS' + 1) ^ 2 * cB1 + 800 * (cS' + 1) ^ 2 + 10
  let C := C1 + C2 + 200 * cB1 + 1000
  refine ⟨C, D, fun L => ?_⟩
  set P := (L + 1) ^ D
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hpow_le : ∀ e, e ≤ D → (L + 1) ^ e ≤ P := fun e he => Nat.pow_le_pow_right (Nat.succ_pos L) he
  have hD_exp : s_exp + 2 ≤ D := le_max_left _ _
  have hD_rest : 3 * dB1 + 3 * dS' + dF' + 4 ≤ D := le_max_right _ _
  set B := workBound cf s_coeff s_exp L
  set maxP := L * cf 1 (18 * L + 12)
  have hBL : B ≤ cB1 * (L + 1) ^ dB1 := hB_le L
  have hSL : cf 1 (18 * L + 12) ≤ cS' * (L + 1) ^ dS' := hcf1_b L
  have hFL : cf 0 (6 * L + 5) ≤ cF' * (L + 1) ^ dF' := hcf0_b L
  have hP8 : (8 * L + 6) ^ (s_exp + 1) ≤ 8 ^ (s_exp + 1) * (L + 1) ^ (s_exp + 1) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  -- Part 1: L * (50*L + 6*B + 75 + processACost + 20) ≤ C1 * P
  have hpart1 : L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) ≤ C1 * P := by
    have ht1 : (L + 1) * (cK * (8 * L + 6) ^ (s_exp + 1)) ≤ cK * 8 ^ (s_exp + 1) * P := by
      calc (L + 1) * (cK * (8 * L + 6) ^ (s_exp + 1))
          ≤ (L + 1) * (cK * (8 ^ (s_exp + 1) * (L + 1) ^ (s_exp + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP8)
        _ = cK * 8 ^ (s_exp + 1) * (L + 1) ^ (s_exp + 2) := by rw [pow_succ]; ring
        _ ≤ cK * 8 ^ (s_exp + 1) * P := Nat.mul_le_mul_left _ (hpow_le _ hD_exp)
    have ht2 : (L + 1) * (1006 * B) ≤ 1006 * cB1 * P := by
      calc (L + 1) * (1006 * B)
          ≤ (L + 1) * (1006 * (cB1 * (L + 1) ^ dB1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBL)
        _ = 1006 * cB1 * (L + 1) ^ (dB1 + 1) := by rw [pow_succ]; ring
        _ ≤ 1006 * cB1 * P := Nat.mul_le_mul_left _ (hpow_le _ (by omega))
    have ht3 : (L + 1) * (2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B)) ≤
        2 * cS' * (cF' + 500 * cB1) * P := by
      have hsum : cf 0 (6 * L + 5) + 500 * B ≤ (cF' + 500 * cB1) * (L + 1) ^ (dF' + dB1) := by
        have ha : cf 0 (6 * L + 5) ≤ cF' * (L + 1) ^ (dF' + dB1) :=
          hFL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)))
        have hb : 500 * B ≤ 500 * cB1 * (L + 1) ^ (dF' + dB1) := by
          calc 500 * B ≤ 500 * (cB1 * (L + 1) ^ dB1) := Nat.mul_le_mul_left _ hBL
            _ = 500 * cB1 * (L + 1) ^ dB1 := by ring
            _ ≤ 500 * cB1 * (L + 1) ^ (dF' + dB1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
        calc cf 0 (6 * L + 5) + 500 * B
            ≤ cF' * (L + 1) ^ (dF' + dB1) + 500 * cB1 * (L + 1) ^ (dF' + dB1) := Nat.add_le_add ha hb
          _ = (cF' + 500 * cB1) * (L + 1) ^ (dF' + dB1) := by ring
      calc (L + 1) * (2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B))
          ≤ (L + 1) * (2 * (cS' * (L + 1) ^ dS') * ((cF' + 500 * cB1) * (L + 1) ^ (dF' + dB1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hSL) hsum)
        _ = 2 * cS' * (cF' + 500 * cB1) * (L + 1) ^ (dS' + dF' + dB1 + 1) := by
            rw [pow_succ, pow_add, pow_add]; ring
        _ ≤ 2 * cS' * (cF' + 500 * cB1) * P := Nat.mul_le_mul_left _ (hpow_le _ (by omega))
    have ht4 : (L + 1) * (50 * L + 2095) ≤ 2145 * P := by
      have hsq : (L + 1) * (L + 1) ≤ P := by
        calc (L + 1) * (L + 1) = (L + 1) ^ 2 := by ring
          _ ≤ P := hpow_le 2 (by omega)
      calc (L + 1) * (50 * L + 2095)
          ≤ (L + 1) * (2145 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2145 * ((L + 1) * (L + 1)) := by ring
        _ ≤ 2145 * P := Nat.mul_le_mul_left _ hsq
    calc L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20)
        ≤ (L + 1) * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) :=
          Nat.mul_le_mul_right _ (Nat.le_succ L)
      _ = (L + 1) * (cK * (8 * L + 6) ^ (s_exp + 1)) + (L + 1) * (1006 * B) +
          (L + 1) * (2 * cf 1 (18 * L + 12) * (cf 0 (6 * L + 5) + 500 * B)) +
          (L + 1) * (50 * L + 2095) := by simp only [processACost, B, cK]; ring
      _ ≤ cK * 8 ^ (s_exp + 1) * P + 1006 * cB1 * P + 2 * cS' * (cF' + 500 * cB1) * P + 2145 * P := by omega
      _ = C1 * P := by simp only [C1]; ring
  -- Part 2: searchC ≤ C2 * P
  have hpart2 : maxP * ((maxP + 1) * (150 * (maxP * (2 * B + 2)) + 550 * B + 700) + 100) + 10 ≤ C2 * P := by
    have hmp1 : maxP + 1 ≤ (cS' + 1) * (L + 1) ^ (dS' + 1) := by
      have h0 : maxP ≤ cS' * (L + 1) ^ (dS' + 1) := by
        calc maxP = L * cf 1 (18 * L + 12) := rfl
          _ ≤ (L + 1) * (cS' * (L + 1) ^ dS') := Nat.mul_le_mul (by omega) hSL
          _ = cS' * (L + 1) ^ (dS' + 1) := by rw [pow_succ]; ring
      have h1 : 1 ≤ (L + 1) ^ (dS' + 1) := Nat.one_le_pow _ _ (Nat.succ_pos L)
      calc maxP + 1 ≤ cS' * (L + 1) ^ (dS' + 1) + (L + 1) ^ (dS' + 1) := Nat.add_le_add h0 h1
        _ = (cS' + 1) * (L + 1) ^ (dS' + 1) := by ring
    have hmp : maxP ≤ (cS' + 1) * (L + 1) ^ (dS' + 1) := (Nat.le_succ maxP).trans hmp1
    have hmp2 : maxP * (maxP + 1) ≤ (cS' + 1) ^ 2 * (L + 1) ^ (2 * dS' + 2) := by
      calc maxP * (maxP + 1)
          ≤ ((cS' + 1) * (L + 1) ^ (dS' + 1)) * ((cS' + 1) * (L + 1) ^ (dS' + 1)) := Nat.mul_le_mul hmp hmp1
        _ = (cS' + 1) ^ 2 * (L + 1) ^ (2 * dS' + 2) := by
            rw [show 2 * dS' + 2 = (dS' + 1) + (dS' + 1) by omega, pow_add]; ring
    have hmp3 : maxP * (maxP + 1) * maxP ≤ (cS' + 1) ^ 3 * (L + 1) ^ (3 * dS' + 3) := by
      calc maxP * (maxP + 1) * maxP
          ≤ ((cS' + 1) ^ 2 * (L + 1) ^ (2 * dS' + 2)) * ((cS' + 1) * (L + 1) ^ (dS' + 1)) := Nat.mul_le_mul hmp2 hmp
        _ = (cS' + 1) ^ 3 * (L + 1) ^ (3 * dS' + 3) := by
            rw [show 3 * dS' + 3 = (2 * dS' + 2) + (dS' + 1) by omega, pow_add]; ring
    have h2B2 : 2 * B + 2 ≤ (2 * cB1 + 2) * (L + 1) ^ dB1 := by
      have h1 : 1 ≤ (L + 1) ^ dB1 := Nat.one_le_pow _ _ (Nat.succ_pos L)
      calc 2 * B + 2 ≤ 2 * (cB1 * (L + 1) ^ dB1) + 2 * (L + 1) ^ dB1 := by omega
        _ = (2 * cB1 + 2) * (L + 1) ^ dB1 := by ring
    have ht1 : maxP * (maxP + 1) * (150 * (maxP * (2 * B + 2))) ≤ 150 * (cS' + 1) ^ 3 * (2 * cB1 + 2) * P := by
      calc maxP * (maxP + 1) * (150 * (maxP * (2 * B + 2)))
          = 150 * (maxP * (maxP + 1) * maxP) * (2 * B + 2) := by ring
        _ ≤ 150 * ((cS' + 1) ^ 3 * (L + 1) ^ (3 * dS' + 3)) * ((2 * cB1 + 2) * (L + 1) ^ dB1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 150 hmp3) h2B2
        _ = 150 * (cS' + 1) ^ 3 * (2 * cB1 + 2) * (L + 1) ^ (3 * dS' + 3 + dB1) := by rw [pow_add]; ring
        _ ≤ 150 * (cS' + 1) ^ 3 * (2 * cB1 + 2) * P := Nat.mul_le_mul_left _ (hpow_le _ (by omega))
    have ht2 : maxP * (maxP + 1) * (550 * B) ≤ 550 * (cS' + 1) ^ 2 * cB1 * P := by
      calc maxP * (maxP + 1) * (550 * B)
          = 550 * (maxP * (maxP + 1)) * B := by ring
        _ ≤ 550 * ((cS' + 1) ^ 2 * (L + 1) ^ (2 * dS' + 2)) * (cB1 * (L + 1) ^ dB1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 550 hmp2) hBL
        _ = 550 * (cS' + 1) ^ 2 * cB1 * (L + 1) ^ (2 * dS' + 2 + dB1) := by rw [pow_add]; ring
        _ ≤ 550 * (cS' + 1) ^ 2 * cB1 * P := Nat.mul_le_mul_left _ (hpow_le _ (by omega))
    have ht3 : maxP * (maxP + 1) * 700 + maxP * 100 ≤ 800 * (cS' + 1) ^ 2 * P := by
      have hle1 : maxP ≤ maxP * (maxP + 1) := Nat.le_mul_of_pos_right maxP (Nat.succ_pos maxP)
      have hle2 : maxP * (maxP + 1) ≤ (cS' + 1) ^ 2 * P :=
        hmp2.trans (Nat.mul_le_mul_left _ (hpow_le _ (by omega)))
      calc maxP * (maxP + 1) * 700 + maxP * 100
          ≤ maxP * (maxP + 1) * 700 + maxP * (maxP + 1) * 100 := Nat.add_le_add_left (Nat.mul_le_mul_right 100 hle1) _
        _ = 800 * (maxP * (maxP + 1)) := by ring
        _ ≤ 800 * ((cS' + 1) ^ 2 * P) := Nat.mul_le_mul_left 800 hle2
        _ = 800 * (cS' + 1) ^ 2 * P := by ring
    calc maxP * ((maxP + 1) * (150 * (maxP * (2 * B + 2)) + 550 * B + 700) + 100) + 10
        = maxP * (maxP + 1) * (150 * (maxP * (2 * B + 2))) +
          maxP * (maxP + 1) * (550 * B) +
          (maxP * (maxP + 1) * 700 + maxP * 100) + 10 := by ring
      _ ≤ 150 * (cS' + 1) ^ 3 * (2 * cB1 + 2) * P +
          550 * (cS' + 1) ^ 2 * cB1 * P + 800 * (cS' + 1) ^ 2 * P + 10 * P := by
          have : 10 ≤ 10 * P := by omega
          omega
      _ = C2 * P := by simp only [C2]; ring
  -- Part 3: 200 * B + 1000 ≤ (200 * cB1 + 1000) * P
  have hpart3 : 200 * B + 1000 ≤ (200 * cB1 + 1000) * P := by
    have h200 : 200 * B ≤ 200 * cB1 * P := by
      calc 200 * B ≤ 200 * (cB1 * (L + 1) ^ dB1) := Nat.mul_le_mul_left 200 hBL
        _ = 200 * cB1 * (L + 1) ^ dB1 := by ring
        _ ≤ 200 * cB1 * P := Nat.mul_le_mul_left _ (hpow_le dB1 (by omega))
    have h1000 : 1000 ≤ 1000 * P := by omega
    calc 200 * B + 1000 ≤ 200 * cB1 * P + 1000 * P := Nat.add_le_add h200 h1000
      _ = (200 * cB1 + 1000) * P := by ring
  calc h4TotalCost cf s_coeff s_exp L
      = L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) +
        (maxP * ((maxP + 1) * (150 * (maxP * (2 * B + 2)) + 550 * B + 700) + 100) + 10) +
        (200 * B + 1000) := by simp only [h4TotalCost, B, maxP]; ring
    _ ≤ C1 * P + C2 * P + (200 * cB1 + 1000) * P := Nat.add_le_add (Nat.add_le_add hpart1 hpart2) hpart3
    _ = budget C D L := by simp only [budget, C, P]; ring

-- Main theorem for cH4Prog on ALL inputs x : Bits
theorem cH4Prog_exec
    (hF_len : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m)
    (hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b)
    (hf_len : ∀ o w, (f o w).length ≤ cf o w.length)
    (hcf_poly : ∃ C0 D0, ∀ o n, cf o n ≤ budget C0 D0 n)
    (s_coeff s_exp : Nat) :
    ∃ C D : Nat, ∀ x : Bits,
      ∃ stEnd, CmdExec f cf (cH4Prog s_coeff s_exp) (initStackState 26 (by omega) x) stEnd (budget C D x.length) ∧
        (∀ (m : Nat) (k : Bits) (As : List Bits),
          x = pack [ones m, k, pack As] →
          let ps := pairsOfList (f 0) (f 1) s_coeff s_exp m k As []
          hasCollision ps →
          ∃ p1 ∈ ps, ∃ p2 ∈ ps, p1.1 ≠ p2.1 ∧ p1.2 = p2.2 ∧ stEnd.emitted = pack [p1.1, p2.1]) := by
  obtain ⟨C, D, hCD⟩ := h4TotalCost_poly cf hcf_poly s_coeff s_exp
  set totalCost := h4TotalCost cf s_coeff s_exp
  refine ⟨C, D, fun x => ?_⟩
  set L := x.length
  set B := workBound cf s_coeff s_exp L
  have hB_ge : 20 * L + 20 ≤ B := by dsimp only [B, workBound]; omega
  have hB1 : 1 ≤ B := by omega
  set s0 := initStackState 26 (by omega) x
  have hclean0 : CleanWork s0 B := by
    refine ⟨rfl, rfl, rfl, fun i hI _ _ _ _ => ?_⟩
    simp [s0, initStackState, show i ≠ 0 from hI]
  have hs0_ne : ∀ j : Fin 26, j ≠ sIn → s0.stk j = [] := fun j hj => by
    simp [s0, initStackState, show j ≠ 0 from hj]
  have hs0In : s0.stk sIn = x := by simp [s0, initStackState, sIn]
  have hs0P : s0.stk sPairs = [] := hs0_ne sPairs (by decide)
  have hs0M : s0.stk sM = [] := hs0_ne sM (by decide)
  have hs0Fl : s0.stk sFlag = [] := hs0_ne sFlag (by decide)
  have hs0T1 : s0.stk sT1 = [] := hs0_ne sT1 (by decide)
  have hs0T2 : s0.stk sT2 = [] := hs0_ne sT2 (by decide)
  have hs0LF : s0.stk sLF = [] := hs0_ne sLF (by decide)
  have hs0em : s0.emitted = [] := rfl
  have htot_ge : 200 * B + 1000 ≤ totalCost L := by dsimp only [totalCost, h4TotalCost, B]; omega
  -- Unpack 1: sIn -> sM
  obtain ⟨st1, e1, em1, h1T1, h1T2, h1LF, h1res, fr1⟩ := h4UnpackOne (f := f) (cf := cf) sIn sM sFlag sT1 sT2 sLF s0
  rw [hs0In] at h1res
  cases hu1 : unpackOneSpec x with
  | none =>
    rw [hu1] at h1res
    refine ⟨st1, (e1.seq (cIfFlag_exec_false h1res.1)).mono ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
    · rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF]; simp only [List.length_nil]; omega
    · intro m k As hx
      rw [hx, unpackOneSpec_pack_append] at hu1; cases hu1
  | some p1 =>
    rcases p1 with ⟨m_bits, r1⟩; rw [hu1] at h1res
    have hl1 := unpackOneSpec_some_length hu1
    -- Unpack 2: sIn -> sK
    obtain ⟨st2, e2, em2, h2T1, h2T2, h2LF, h2res, fr2⟩ := h4UnpackOne (f := f) (cf := cf) sIn sK sFlag sT1 sT2 sLF st1
    rw [h1res.2.2] at h2res
    cases hu2 : unpackOneSpec r1 with
    | none =>
      rw [hu2] at h2res
      refine ⟨st2, (e1.seq (cIfFlag_exec_true h1res.1 (e2.seq (cIfFlag_exec_false h2res.1)))).mono
        ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
      · have h1K : st1.stk sK = [] := by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sK (by decide)
        rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF, h1res.2.2, h1K, h1res.1, h1T1, h1T2, h1LF]
        simp only [List.length_nil, List.length_cons]; omega
      · intro m k As hx
        rw [hx, unpackOneSpec_pack_append] at hu1; injection hu1 with hp; injection hp with _ hr1
        rw [← hr1, unpackOneSpec_pack_append] at hu2; cases hu2
    | some p2 =>
      rcases p2 with ⟨k, r2⟩; rw [hu2] at h2res
      have hl2 := unpackOneSpec_some_length hu2
      -- Unpack 3: sIn -> sP
      obtain ⟨st3, e3, em3, h3T1, h3T2, h3LF, h3res, fr3⟩ := h4UnpackOne (f := f) (cf := cf) sIn sP sFlag sT1 sT2 sLF st2
      rw [h2res.2.2] at h3res
      cases hu3 : unpackOneSpec r2 with
      | none =>
        rw [hu3] at h3res
        refine ⟨st3, (e1.seq (cIfFlag_exec_true h1res.1 (e2.seq (cIfFlag_exec_true h2res.1 (e3.seq (cIfFlag_exec_false h3res.1)))))).mono
          ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
        · have h1K : st1.stk sK = [] := by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sK (by decide)
          have h2P : st2.stk sP = [] := by
            rw [fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sP (by decide)
          rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF, h1res.2.2, h2res.2.2, h1K, h2P, h1res.1, h2res.1, h1T1, h1T2, h1LF, h2T1, h2T2, h2LF]
          simp only [List.length_nil, List.length_cons]; omega
        · intro m k' As hx
          rw [hx, unpackOneSpec_pack_append] at hu1; injection hu1 with hp1; injection hp1 with _ hr1
          rw [← hr1, unpackOneSpec_pack_append] at hu2; injection hu2 with hp2; injection hp2 with _ hr2
          rw [← hr2, unpackOneSpec_pack_append] at hu3; cases hu3
      | some p3 =>
        rcases p3 with ⟨p, r3⟩; rw [hu3] at h3res
        have hl3 := unpackOneSpec_some_length hu3
        cases r3 with
        | cons bit rest3 =>
          refine ⟨st3, (e1.seq (cIfFlag_exec_true h1res.1 (e2.seq (cIfFlag_exec_true h2res.1
            (e3.seq (cIfFlag_exec_true h3res.1 (cIfEmpty_exec_ne (by rw [h3res.2.2]; simp)))))))).mono
            ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
          · have h1K : st1.stk sK = [] := by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sK (by decide)
            have h2P : st2.stk sP = [] := by
              rw [fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sP (by decide)
            rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF, h1res.2.2, h2res.2.2, h1K, h2P, h1res.1, h2res.1, h1T1, h1T2, h1LF, h2T1, h2T2, h2LF]
            simp only [List.length_nil, List.length_cons]; omega
          · intro m k' As hx
            rw [hx, unpackOneSpec_pack_append] at hu1; injection hu1 with hp1; injection hp1 with _ hr1
            rw [← hr1, unpackOneSpec_pack_append] at hu2; injection hu2 with hp2; injection hp2 with _ hr2
            rw [← hr2, unpackOneSpec_pack_append] at hu3; injection hu3 with hp3; injection hp3 with _ hr3
            simp [pack] at hr3
        | nil =>
          -- Exact 3-tuple [m_bits, k, p]! Check all ones on sM!
          have h3M : st3.stk sM = m_bits := by
            rw [fr3 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              fr2 sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1res.2.1]
          have h3K : st3.stk sK = k := by
            rw [fr3 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2res.2.1]
          obtain ⟨st4, e4, em4, h4Fl, h4T1, fr4⟩ := h4CheckAllOnes (f := f) (cf := cf) sM sFlag sT1 st3
          rw [h3M] at h4Fl
          by_cases hm_ones : m_bits = ones m_bits.length
          · rw [if_pos hm_ones] at h4Fl
            set m := m_bits.length
            have h4M : st4.stk sM = ones m := by
              rw [fr4 sM (by decide) (by decide), h3M]; exact hm_ones
            have h4K : st4.stk sK = k := by rw [fr4 sK (by decide) (by decide), h3K]
            have h4P : st4.stk sP = p := by rw [fr4 sP (by decide) (by decide), h3res.2.1]
            have h4Pairs : st4.stk sPairs = packPairs [] := by
              rw [fr4 sPairs (by decide) (by decide),
                fr3 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr2 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                fr1 sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0P]; rfl
            have hclean4 : CleanWork st4 B := by
              refine ⟨h4T1, by rw [fr4 sT2 (by decide) (by decide), h3T2],
                by rw [fr4 sLF (by decide) (by decide), h3LF], fun i hI hM hK hP hPa => ?_⟩
              by_cases hiFl : i = sFlag
              · subst hiFl; rw [h4Fl]; simpa using hB1
              · by_cases hiT1 : i = sT1
                · subst hiT1; rw [h4T1]; simp
                · rw [fr4 i hiFl hiT1]
                  by_cases hiT2 : i = sT2
                  · subst hiT2; rw [h3T2]; simp
                  · by_cases hiLF : i = sLF
                    · subst hiLF; rw [h3LF]; simp
                    · rw [fr3 i hI hP hiFl hiT1 hiT2 hiLF, fr2 i hI hK hiFl hiT1 hiT2 hiLF, fr1 i hI hM hiFl hiT1 hiT2 hiLF]
                      exact hclean0.2.2.2 i hI hM hK hP hPa
            -- While loop over sP, proved by induction on fuel `n` with `p_cur.length ≤ n`
            have hloopP : ∀ (n : Nat) (p_cur : Bits) (acc : List (Bits × Bits)) (st : StackState 26),
                p_cur.length ≤ n → p_cur.length ≤ L →
                st.stk sM = ones m → st.stk sK = k → st.stk sP = p_cur →
                st.stk sPairs = packPairs acc → CleanWork st B →
                ∃ st', CmdExec f cf (.whileNE sP (cSeqs [
                    cUnpackOne sP sA sFlag sT1 sT2 sLF,
                    .branch sFlag (cClear sP) (cClear sP) (cProcessA s_coeff s_exp)
                  ])) st st' (p_cur.length * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) + 1) ∧
                  st'.emitted = st.emitted ∧
                  st'.stk sP = [] ∧
                  st'.stk sPairs = packPairs (pairsOfList (f 0) (f 1) s_coeff s_exp m k (unpackListFuel n p_cur) acc) ∧
                  (pairsOfList (f 0) (f 1) s_coeff s_exp m k (unpackListFuel n p_cur) acc).length ≤
                    p_cur.length * cf 1 (18 * L + 12) + acc.length ∧
                  (∀ q ∈ pairsOfList (f 0) (f 1) s_coeff s_exp m k (unpackListFuel n p_cur) acc,
                    q ∈ acc ∨ (q.1.length = m + 1 ∧ q.2 = f 0 (pack [ones m, k, q.1]))) ∧
                  CleanWork st' B := by
              intro n
              induction n with
              | zero =>
                intro p_cur acc st hpn _ _ _ hsP hsPa hcl
                have hnil : p_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil
                exact ⟨st, (CmdExec.whileEmpty hsP).mono (by simp), rfl, hsP, hsPa, by simp [unpackListFuel, pairsOfList],
                  fun q hq => Or.inl hq, hcl⟩
              | succ n' ih =>
                intro p_cur acc st hpn hpL hsM' hsK' hsP' hsPa' hcl
                cases p_cur with
                | nil =>
                  exact ⟨st, (CmdExec.whileEmpty hsP').mono (by simp), rfl, hsP', hsPa', by simp [unpackListFuel, pairsOfList],
                    fun q hq => Or.inl hq, hcl⟩
                | cons b0 rest0 =>
                  have hneP : st.stk sP ≠ [] := by rw [hsP']; simp
                  obtain ⟨sta, ea, ema, haT1, haT2, haLF, hares, fra⟩ := h4UnpackOne (f := f) (cf := cf) sP sA sFlag sT1 sT2 sLF st
                  rw [hsP'] at hares
                  have hstA_len : (st.stk sA).length ≤ B := hcl.2.2.2 sA (by decide) (by decide) (by decide) (by decide) (by decide)
                  have hstFl_len : (st.stk sFlag).length ≤ B := hcl.2.2.2 sFlag (by decide) (by decide) (by decide) (by decide) (by decide)
                  cases hu : unpackOneSpec (b0 :: rest0) with
                  | none =>
                    rw [hu] at hares
                    obtain ⟨stb, eb, emb, hbP, frb⟩ := cClear_exec (f := f) (cf := cf) sP sta
                    have hcl_b : CleanWork stb B := by
                      refine ⟨by rw [frb sT1 (by decide), haT1], by rw [frb sT2 (by decide), haT2],
                        by rw [frb sLF (by decide), haLF], fun i hI hM hK hP hPa => ?_⟩
                      rw [frb i hP]
                      by_cases hiA : i = sA
                      · rw [hiA, hares.2.1]; simp
                      · by_cases hiFl : i = sFlag
                        · rw [hiFl, hares.1]; simp
                        · by_cases hiT1 : i = sT1
                          · rw [hiT1, haT1]; simp
                          · by_cases hiT2 : i = sT2
                            · rw [hiT2, haT2]; simp
                            · by_cases hiLF : i = sLF
                              · rw [hiLF, haLF]; simp
                              · rw [fra i hP hiA hiFl hiT1 hiT2 hiLF]
                                exact hcl.2.2.2 i hI hM hK hP hPa
                    refine ⟨stb, (CmdExec.whileStep hneP (ea.seq (CmdExec.branchEmpty hares.1 eb)) (CmdExec.whileEmpty hbP)).mono ?_,
                      emb.trans ema, hbP,
                      by rw [frb sPairs (by decide), fra sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPa']
                         simp [unpackListFuel, hu, pairsOfList],
                      by simp [unpackListFuel, hu, pairsOfList],
                      fun q hq => by simp [unpackListFuel, hu, pairsOfList] at hq; exact Or.inl hq,
                      hcl_b⟩
                    · have hstaP_le : (sta.stk sP).length ≤ (b0 :: rest0).length := hares.2.2
                      have hproc_ge : 1000 * B + 2000 ≤ processACost cf s_coeff s_exp L := by
                        dsimp only [processACost, B]; omega
                      rw [hsP', hcl.1, hcl.2.1, hcl.2.2.1]
                      simp only [List.length_nil, List.length_cons, Nat.add_mul, Nat.one_mul] at hstaP_le hpL ⊢
                      omega
                  | some pr =>
                    rcases pr with ⟨a, p_rest⟩; rw [hu] at hares
                    have hlu := unpackOneSpec_some_length hu
                    have hcl_a : CleanWork sta B := by
                      refine ⟨haT1, haT2, haLF, fun i hI hM hK hP hPa => ?_⟩
                      by_cases hiA : i = sA
                      · subst hiA; rw [hares.2.1]; omega
                      · by_cases hiFl : i = sFlag
                        · subst hiFl; rw [hares.1]; simpa using hB1
                        · by_cases hiT1 : i = sT1
                          · subst hiT1; rw [haT1]; simp
                          · by_cases hiT2 : i = sT2
                            · subst hiT2; rw [haT2]; simp
                            · by_cases hiLF : i = sLF
                              · subst hiLF; rw [haLF]; simp
                              · rw [fra i hP hiA hiFl hiT1 hiT2 hiLF]
                                exact hcl.2.2.2 i hI hM hK hP hPa
                    have haM : sta.stk sM = ones m := by
                      rw [fra sM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsM']
                    have haK : sta.stk sK = k := by
                      rw [fra sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsK']
                    have haPa : sta.stk sPairs = packPairs acc := by
                      rw [fra sPairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPa']
                    obtain ⟨stb, eb, emb, hbPa, hcl_b, _, hbM, hbK, hbP⟩ :=
                      cProcessA_exec (f := f) (cf := cf) hF_len hcf_mono hf_len s_coeff s_exp m L k a acc
                        (by omega) (by omega) (by omega) sta haM haK hares.2.1 haPa hcl_a
                    rw [hares.2.2] at hbP
                    obtain ⟨st', ex', em', hsP'', hsPa'', hlen', hmem', hcl'⟩ :=
                      ih p_rest (pairsOfA (f 0) (f 1) s_coeff s_exp m k a ++ acc) stb
                        (by simp only [List.length_cons] at hpn hlu; omega)
                        (by simp only [List.length_cons] at hpL hlu; omega)
                        hbM hbK hbP hbPa hcl_b
                    have hpa_len : (pairsOfA (f 0) (f 1) s_coeff s_exp m k a).length ≤ cf 1 (18 * L + 12) :=
                      pairsOfA_length_le hcf_mono hf_len s_coeff s_exp m L k a (by omega) (by omega)
                    refine ⟨st', (CmdExec.whileStep hneP (ea.seq (CmdExec.branchTrue hares.1 eb)) ex').mono ?_,
                      by rw [em', emb, ema], hsP'',
                      by simpa [unpackListFuel, hu, pairsOfList] using hsPa'',
                      ?_, ?_, hcl'⟩
                    · rw [hsP', hcl.1, hcl.2.1, hcl.2.2.1]
                      simp only [List.length_nil]
                      have hmul_le : (p_rest.length + 1) * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) ≤
                          (b0 :: rest0).length * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) :=
                        Nat.mul_le_mul_right _ (by omega)
                      simp only [Nat.add_mul, Nat.one_mul] at hmul_le
                      omega
                    · simp only [unpackListFuel, hu, pairsOfList]
                      rw [List.length_append] at hlen'
                      have hmul_le : (p_rest.length + 1) * cf 1 (18 * L + 12) ≤ (b0 :: rest0).length * cf 1 (18 * L + 12) :=
                        Nat.mul_le_mul_right _ (by omega)
                      simp only [Nat.add_mul, Nat.one_mul] at hmul_le
                      omega
                    · intro q hq
                      simp only [unpackListFuel, hu, pairsOfList] at hq
                      rcases hmem' q hq with hq' | hspec
                      · rcases List.mem_append.mp hq' with hqa | hqacc
                        · exact Or.inr (pairsOfA_mem_spec (f 0) (f 1) hF_len s_coeff s_exp m k a q hqa)
                        · exact Or.inl hqacc
                      · exact Or.inr hspec
            -- Execute hloopP on st4
            obtain ⟨st5, e5, em5, _, h5Pairs, h5len, h5mem, hclean5⟩ :=
              hloopP p.length p [] st4 le_rfl (by omega) h4M h4K h4P h4Pairs hclean4
            set ps := pairsOfList (f 0) (f 1) s_coeff s_exp m k (unpackListFuel p.length p) []
            have hpsB : ∀ q ∈ ps, q.1.length + q.2.length ≤ B := by
              intro q hq
              rcases h5mem q hq with h | ⟨h1, h2⟩
              · cases h
              · have hdig_len : q.2.length = m := by rw [h2]; exact hF_len m k q.1 h1
                omega
            obtain ⟨st6, e6, h6coll⟩ := cSearchPairs_exec (f := f) (cf := cf) hB1 ps hpsB st5
              h5Pairs hclean5.1 hclean5.2.1 hclean5.2.2.1
              (hclean5.2.2.2 sU (by decide) (by decide) (by decide) (by decide) (by decide))
              (hclean5.2.2.2 sW (by decide) (by decide) (by decide) (by decide) (by decide))
              (hclean5.2.2.2 sY1 (by decide) (by decide) (by decide) (by decide) (by decide))
              (hclean5.2.2.2 sY2 (by decide) (by decide) (by decide) (by decide) (by decide))
              (hclean5.2.2.2 sInner (by decide) (by decide) (by decide) (by decide) (by decide))
              (by have := hclean5.2.2.2 sT3 (by decide) (by decide) (by decide) (by decide) (by decide); omega)
              (hclean5.2.2.2 sFlag (by decide) (by decide) (by decide) (by decide) (by decide))
            refine ⟨st6, (e1.seq (cIfFlag_exec_true h1res.1 (e2.seq (cIfFlag_exec_true h2res.1
              (e3.seq (cIfFlag_exec_true h3res.1 (cIfEmpty_exec_empty h3res.2.2
                (e4.seq (cIfFlag_exec_true h4Fl (e5.seq e6)))))))))).mono ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
            · have h1K : st1.stk sK = [] := by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sK (by decide)
              have h2P : st2.stk sP = [] := by
                rw [fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sP (by decide)
              rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF, h1res.2.2, h2res.2.2, h1K, h2P, h1res.1, h2res.1, h3M, h3res.1,
                h1T1, h1T2, h1LF, h2T1, h2T2, h2LF, h3T1]
              simp only [List.length_nil, List.length_cons]
              have hps_len : ps.length ≤ L * cf 1 (18 * L + 12) := by
                simp only [List.length_nil, Nat.add_zero] at h5len
                exact h5len.trans (Nat.mul_le_mul_right _ (by omega))
              have hpk_le : (packPairs ps).length ≤ (L * cf 1 (18 * L + 12)) * (2 * B + 2) :=
                (packPairs_length_le ps B hpsB).trans (Nat.mul_le_mul_right _ hps_len)
              have hloop_le : p.length * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) ≤
                  L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) :=
                Nat.mul_le_mul_right _ (by omega)
              have hsrch_le : ps.length * ((ps.length + 1) * (150 * (packPairs ps).length + 550 * B + 700) + 100) + 10 ≤
                  (L * cf 1 (18 * L + 12)) * (((L * cf 1 (18 * L + 12)) + 1) * (150 * ((L * cf 1 (18 * L + 12)) * (2 * B + 2)) + 550 * B + 700) + 100) + 10 := by
                apply Nat.add_le_add_right
                apply Nat.mul_le_mul hps_len
                apply Nat.add_le_add_right
                exact Nat.mul_le_mul (Nat.add_le_add_right hps_len 1) (by omega)
              have htot_unfold : totalCost L =
                  L * (50 * L + 6 * B + 75 + processACost cf s_coeff s_exp L + 20) +
                  ((L * cf 1 (18 * L + 12)) * (((L * cf 1 (18 * L + 12)) + 1) * (150 * ((L * cf 1 (18 * L + 12)) * (2 * B + 2)) + 550 * B + 700) + 100) + 10) +
                  200 * B + 1000 := rfl
              rw [htot_unfold]
              omega
            · intro m' k' As hx
              dsimp only
              intro hcol
              rw [hx, unpackOneSpec_pack_append] at hu1
              injection hu1 with hp1; injection hp1 with hm_eq hr1
              rw [← hr1, unpackOneSpec_pack_append] at hu2
              injection hu2 with hp2; injection hp2 with hk_eq hr2
              rw [← hr2, unpackOneSpec_pack_append] at hu3
              injection hu3 with hp3; injection hp3 with hp_eq _
              have hm' : m = m' := by dsimp only [m]; rw [← hm_eq]; exact List.length_replicate
              subst hm'
              have hunp : unpackListFuel (pack As).length (pack As) = As :=
                unpackListFuel_pack As (pack As).length (pack_length_ge_len As)
              have hps_eq : ps = pairsOfList (f 0) (f 1) s_coeff s_exp m k' As [] := by
                simp only [ps, ← hk_eq, ← hp_eq, hunp]
              rw [← hps_eq] at hcol
              obtain ⟨p1, hp1, p2, hp2, hne12, heq12, hem6⟩ := h6coll hcol
              rw [hps_eq] at hp1 hp2
              refine ⟨p1, hp1, p2, hp2, hne12, heq12, ?_⟩
              rw [hem6, em5, em4, em3, em2, em1, hs0em, List.nil_append]
          · rw [if_neg hm_ones] at h4Fl
            refine ⟨st4, (e1.seq (cIfFlag_exec_true h1res.1 (e2.seq (cIfFlag_exec_true h2res.1
              (e3.seq (cIfFlag_exec_true h3res.1 (cIfEmpty_exec_empty h3res.2.2
                (e4.seq (cIfFlag_exec_false h4Fl))))))))).mono ((?_ : _ ≤ totalCost L).trans (hCD L)), ?_⟩
            · have h1K : st1.stk sK = [] := by rw [fr1 sK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sK (by decide)
              have h2P : st2.stk sP = [] := by
                rw [fr2 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  fr1 sP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0_ne sP (by decide)
              rw [hs0In, hs0M, hs0Fl, hs0T1, hs0T2, hs0LF, h1res.2.2, h2res.2.2, h1K, h2P, h1res.1, h2res.1, h3M, h3res.1,
                h1T1, h1T2, h1LF, h2T1, h2T2, h2LF, h3T1]
              simp only [List.length_nil, List.length_cons]; omega
            · intro m' k' As hx
              rw [hx, unpackOneSpec_pack_append] at hu1
              injection hu1 with hp1; injection hp1 with hm_eq _
              exact (hm_ones (by rw [← hm_eq]; simp [ones])).elim

end H4Specs


-- ============================================================
-- Final H4 Assembly Lemmas
-- ============================================================

lemma callCost_mono (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat)
    (o : Fin 2) {a b : Nat} (h : a ≤ b) :
    callCost oracles co do_ o a ≤ callCost oracles co do_ o b := by
  unfold callCost
  have h1 : budget (co o) (do_ o) a ≤ budget (co o) (do_ o) b := budget_mono h
  have h2 : ((oracles o).t + 1) * (3 * (a + budget (co o) (do_ o) a) + 5) ≤
      ((oracles o).t + 1) * (3 * (b + budget (co o) (do_ o) b) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma budget_le_callCost (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat) (o : Fin 2) (n : Nat) :
    budget (co o) (do_ o) n ≤ callCost oracles co do_ o n := by
  unfold callCost; omega

lemma callCost_poly (oracles : Fin 2 → Machine) (co do_ : Fin 2 → Nat) :
    ∃ C0 D0 : Nat, ∀ o n, callCost oracles co do_ o n ≤ budget C0 D0 n := by
  let T := max (oracles 0).t (oracles 1).t + 1
  let C0 := (3 * T + 2) * (co 0 + co 1) + 8 * T + 7
  let D0 := max 1 (max (do_ 0) (do_ 1))
  refine ⟨C0, D0, fun o n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ D0 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn : n + 1 ≤ (n + 1) ^ D0 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 (max (do_ 0) (do_ 1)))
  have hoT : (oracles o).t + 1 ≤ T := by
    fin_cases o
    · exact Nat.add_le_add_right (le_max_left _ _) 1
    · exact Nat.add_le_add_right (le_max_right _ _) 1
  have hdo : do_ o ≤ D0 := by
    fin_cases o
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hco : co o ≤ co 0 + co 1 := by
    fin_cases o <;> simp
  have hbud : budget (co o) (do_ o) n ≤ (co 0 + co 1) * (n + 1) ^ D0 := by
    calc budget (co o) (do_ o) n = co o * (n + 1) ^ do_ o := rfl
      _ ≤ (co 0 + co 1) * (n + 1) ^ D0 :=
        Nat.mul_le_mul hco (Nat.pow_le_pow_right (Nat.succ_pos n) hdo)
  have hmulT : ((oracles o).t + 1) * (3 * (n + budget (co o) (do_ o) n) + 5) ≤
      T * (3 * (n + budget (co o) (do_ o) n) + 5) :=
    Nat.mul_le_mul_right _ hoT
  have h3T : (3 * T + 2) * budget (co o) (do_ o) n ≤ (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 := by
    calc (3 * T + 2) * budget (co o) (do_ o) n
        ≤ (3 * T + 2) * ((co 0 + co 1) * (n + 1) ^ D0) := Nat.mul_le_mul_left _ hbud
      _ = (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 := by ring
  have hlin : (3 * T + 2) * n + (5 * T + 5) ≤ (8 * T + 7) * (n + 1) ^ D0 := by
    have ha : (3 * T + 2) * n ≤ (3 * T + 2) * (n + 1) ^ D0 := Nat.mul_le_mul_left _ (by omega)
    have hb : 5 * T + 5 ≤ (5 * T + 5) * (n + 1) ^ D0 := Nat.le_mul_of_pos_right _ (by omega)
    calc (3 * T + 2) * n + (5 * T + 5)
        ≤ (3 * T + 2) * (n + 1) ^ D0 + (5 * T + 5) * (n + 1) ^ D0 := Nat.add_le_add ha hb
      _ = (8 * T + 7) * (n + 1) ^ D0 := by ring
  calc callCost oracles co do_ o n
      = 1 + (2 * n + 3) + (2 * budget (co o) (do_ o) n + 1) +
        ((oracles o).t + 1) * (3 * (n + budget (co o) (do_ o) n) + 5) := rfl
    _ ≤ 1 + (2 * n + 3) + (2 * budget (co o) (do_ o) n + 1) +
        T * (3 * (n + budget (co o) (do_ o) n) + 5) := by omega
    _ = (3 * T + 2) * budget (co o) (do_ o) n + ((3 * T + 2) * n + (5 * T + 5)) := by ring
    _ ≤ (3 * T + 2) * (co 0 + co 1) * (n + 1) ^ D0 + (8 * T + 7) * (n + 1) ^ D0 :=
        Nat.add_le_add h3T hlin
    _ = budget C0 D0 n := by simp only [budget, C0]; ring

lemma pack_length_le_mul (xs : List Bits) (M : Nat) (hM : ∀ w ∈ xs, w.length ≤ M) :
    (pack xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [pack]
  | cons w rest ih =>
    have hw := hM w (by simp)
    have hr := ih (fun u hu => hM u (by simp [hu]))
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      ones, List.length_replicate, Nat.add_mul, Nat.one_mul] at hr ⊢
    omega

lemma sqrt3_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ n.sqrt.sqrt.sqrt := by
  have h1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

lemma lt_pow8_sqrt3 (n : Nat) : n < (n.sqrt.sqrt.sqrt + 1) ^ 8 := by
  have h1 : n < (n.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n; rw [sq]; exact this
  have h2 : n.sqrt < (n.sqrt.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n.sqrt; rw [sq]; exact this
  have h3 : n.sqrt.sqrt < (n.sqrt.sqrt.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n.sqrt.sqrt; rw [sq]; exact this
  have h2' : n.sqrt + 1 ≤ (n.sqrt.sqrt + 1) ^ 2 := h2
  have h3' : n.sqrt.sqrt + 1 ≤ (n.sqrt.sqrt.sqrt + 1) ^ 2 := h3
  calc n < (n.sqrt + 1) ^ 2 := h1
    _ ≤ ((n.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2' 2
    _ = (n.sqrt.sqrt + 1) ^ 4 := by ring
    _ ≤ ((n.sqrt.sqrt.sqrt + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h3' 4
    _ = (n.sqrt.sqrt.sqrt + 1) ^ 8 := by ring

lemma mul_pow_le_pow {C D t : Nat} (ht : 1 ≤ t) :
    C * (t + 1) ^ D ≤ (t + 1) ^ (C + D) := by
  have hC : C ≤ (t + 1) ^ C := by
    calc C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (t + 1) ^ C := Nat.pow_le_pow_left (by omega) C
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hC

end OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H4

open OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way
  OMA.P_tcs500_6547_collision_resistant_hashing_from_one_way_R1_H4 in
theorem OMA.solution : OMA.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1.H4 := by
  intro F hF_feas hF_len s hs_fast h hh_bnd c
  obtain ⟨mF, cF, dF, hmF⟩ := hF_feas
  obtain ⟨fS, hfS_feas, hfS_eq⟩ := hs_fast
  obtain ⟨mS, cS, dS, hmS⟩ := hfS_feas
  obtain ⟨ch, dh, hch⟩ := hh_bnd
  let oracles : Fin 2 → Machine := ![mF, mS]
  let f : Fin 2 → Bits → Bits := ![F, fS]
  let co : Fin 2 → Nat := ![cF, cS]
  let do_ : Fin 2 → Nat := ![dF, dS]
  let cf := callCost oracles co do_
  have horacles : ∀ o x,
      runFor (oracles o) (budget (co o) (do_ o) x.length) (startState (oracles o) x) = some (f o x) := by
    intro o x; fin_cases o
    · exact hmF x
    · exact hmS x
  have hcf_mono : ∀ o a b, a ≤ b → cf o a ≤ cf o b := fun o _ _ hab => callCost_mono oracles co do_ o hab
  have hf_len : ∀ o w, (f o w).length ≤ cf o w.length := fun o w => by
    have h1 := runFor_length_le (horacles o w)
    simp only [startState, List.length_nil, Nat.zero_add] at h1
    exact h1.trans (budget_le_callCost oracles co do_ o w.length)
  have hcf_poly : ∃ C0 D0, ∀ o n, cf o n ≤ budget C0 D0 n := callCost_poly oracles co do_
  have hF_len' : ∀ m k x, x.length = m + 1 → (f 0 (pack [ones m, k, x])).length = m := hF_len
  obtain ⟨C, D, hExec⟩ := cH4Prog_exec (f := f) (cf := cf) hF_len' hcf_mono hf_len hcf_poly s.coeff s.exponent
  let T : Nat → Bits → Bits → List Bits :=
    fun m k a => ((pairsOfA F fS s.coeff s.exponent m k a).map Prod.fst).reverse
  let P : Bits → Bits := fun x => (Classical.choose (hExec x)).emitted
  have hP_feas : feasible P := by
    refine Cmd.feasible_of_runs (by omega : 2 ≤ 26) (cH4Prog s.coeff s.exponent)
      oracles f co do_ horacles P C D fun x => ?_
    have hsp := Classical.choose_spec (hExec x)
    obtain ⟨k, hk, hruns⟩ := hsp.1
    exact ⟨k, hk, Classical.choose (hExec x), hruns, rfl⟩
  refine ⟨T, P, hP_feas, ?_, ?_⟩
  · -- Part 1: Bundle any finite set A into p = pack A.toList
    intro d
    refine ⟨2 * d + 2, fun t m ht _ _ A hAcard hAlen => ?_⟩
    let p := pack A.toList
    have hp_len : p.length ≤ (t + 1) ^ (2 * d + 2) := by
      have h1 : p.length ≤ A.toList.length * (2 * (t + 1) ^ d + 1) :=
        pack_length_le_mul A.toList ((t + 1) ^ d) fun a ha => hAlen a (Finset.mem_toList.mp ha)
      have hcard : A.toList.length = A.card := Finset.length_toList A
      rw [hcard] at h1
      have h1pow : 1 ≤ (t + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos t)
      have hsq : 3 ≤ (t + 1) ^ 2 := by
        have : 2 ≤ t + 1 := by omega
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left this 2
      calc p.length ≤ A.card * (2 * (t + 1) ^ d + 1) := h1
        _ ≤ (t + 1) ^ d * (3 * (t + 1) ^ d) := Nat.mul_le_mul hAcard (by omega)
        _ = 3 * (t + 1) ^ (2 * d) := by rw [two_mul, pow_add]; ring
        _ ≤ (t + 1) ^ 2 * (t + 1) ^ (2 * d) := Nat.mul_le_mul_right _ hsq
        _ = (t + 1) ^ (2 * d + 2) := by rw [← pow_add]; congr 1; omega
    refine ⟨p, hp_len, fun k => ?_⟩
    dsimp only
    rintro ⟨x, y, ⟨_, a1, ha1A, hxT⟩, ⟨_, a2, ha2A, hyT⟩, hxy, hfeq⟩
    let ps := pairsOfList F fS s.coeff s.exponent m k A.toList []
    have hx_ps : (x, F (pack [ones m, k, x])) ∈ ps := by
      have hx' : x ∈ (pairsOfA F fS s.coeff s.exponent m k a1).map Prod.fst := List.mem_reverse.mp hxT
      obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hx'
      have hqspec := pairsOfA_mem_spec F fS hF_len s.coeff s.exponent m k a1 q hq
      have hqeq : q = (x, F (pack [ones m, k, x])) := by
        rcases q with ⟨q1, q2⟩; dsimp only at hqx hqspec; subst hqx; exact congrArg (Prod.mk _) hqspec.2
      rw [← hqeq]
      exact (pairsOfList_mem F fS s.coeff s.exponent m k A.toList [] q).mpr
        (Or.inr ⟨a1, Finset.mem_toList.mpr ha1A, hq⟩)
    have hy_ps : (y, F (pack [ones m, k, y])) ∈ ps := by
      have hy' : y ∈ (pairsOfA F fS s.coeff s.exponent m k a2).map Prod.fst := List.mem_reverse.mp hyT
      obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hy'
      have hqspec := pairsOfA_mem_spec F fS hF_len s.coeff s.exponent m k a2 q hq
      have hqeq : q = (y, F (pack [ones m, k, y])) := by
        rcases q with ⟨q1, q2⟩; dsimp only at hqy hqspec; subst hqy; exact congrArg (Prod.mk _) hqspec.2
      rw [← hqeq]
      exact (pairsOfList_mem F fS s.coeff s.exponent m k A.toList [] q).mpr
        (Or.inr ⟨a2, Finset.mem_toList.mpr ha2A, hq⟩)
    have hcol : hasCollision ps := ⟨(x, F (pack [ones m, k, x])), hx_ps, (y, F (pack [ones m, k, y])), hy_ps, hxy, hfeq⟩
    have hsp := (Classical.choose_spec (hExec (pack [ones m, k, p]))).2 m k A.toList rfl
    dsimp only at hsp
    have hps_f : pairsOfList (f 0) (f 1) s.coeff s.exponent m k A.toList [] = ps := rfl
    rw [hps_f] at hsp
    obtain ⟨p1, hp1, p2, hp2, hne12, heq12, hem⟩ := hsp hcol
    have hp1_spec : p1.1.length = m + 1 ∧ p1.2 = F (pack [ones m, k, p1.1]) := by
      rcases (pairsOfList_mem F fS s.coeff s.exponent m k A.toList [] p1).mp hp1 with h | ⟨a, _, hpa⟩
      · cases h
      · exact pairsOfA_mem_spec F fS hF_len s.coeff s.exponent m k a p1 hpa
    have hp2_spec : p2.1.length = m + 1 ∧ p2.2 = F (pack [ones m, k, p2.1]) := by
      rcases (pairsOfList_mem F fS s.coeff s.exponent m k A.toList [] p2).mp hp2 with h | ⟨a, _, hpa⟩
      · cases h
      · exact pairsOfA_mem_spec F fS hF_len s.coeff s.exponent m k a p2 hpa
    exact ⟨p1.1, p2.1, hem, hne12, hp1_spec.1, hp2_spec.1, by rw [← hp1_spec.2, ← hp2_spec.2, heq12]⟩
  · -- Part 2: Advice encoding for any n >= 1, r : Block L, u, w
    let cZ := 4 * c + 2 * ch + 7
    let dZ := max 1 (max c dh)
    let cL := s.coeff * (cZ + 1) ^ s.exponent
    let dL := s.exponent * dZ
    let cA := 2 + 2 * c + 2 * cL + 2 * ch + 5
    let dA := max 1 (max c (max dL dh))
    refine ⟨cA + 8 * dA, fun n hn => ?_⟩
    dsimp only
    set t := n.sqrt.sqrt.sqrt
    intro m _ _
    let Zmax := 2 * n + 4 * budget c c n + 2 * budget ch dh n + 5
    let L := budget s.coeff s.exponent Zmax
    have hZmax_le : Zmax ≤ budget cZ dZ n := by
      have h1 : 2 * n + 5 ≤ 7 * (n + 1) ^ dZ := by
        have hp : n + 1 ≤ (n + 1) ^ dZ := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 (max c dh))
        omega
      have h2 : 4 * budget c c n ≤ 4 * c * (n + 1) ^ dZ := by
        calc 4 * budget c c n = 4 * c * (n + 1) ^ c := by unfold budget; ring
          _ ≤ 4 * c * (n + 1) ^ dZ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h3 : 2 * budget ch dh n ≤ 2 * ch * (n + 1) ^ dZ := by
        calc 2 * budget ch dh n = 2 * ch * (n + 1) ^ dh := by unfold budget; ring
          _ ≤ 2 * ch * (n + 1) ^ dZ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_right _ _)))
      calc Zmax = (2 * n + 5) + 4 * budget c c n + 2 * budget ch dh n := by dsimp only [Zmax]; ring
        _ ≤ 7 * (n + 1) ^ dZ + 4 * c * (n + 1) ^ dZ + 2 * ch * (n + 1) ^ dZ := by omega
        _ = budget cZ dZ n := by simp only [budget, cZ]; ring
    have hL_le : L ≤ budget cL dL n :=
      (budget_mono hZmax_le).trans (budget_comp_le s.coeff s.exponent cZ dZ n)
    refine ⟨L, fun r u w => ?_⟩
    by_cases huw : u.length + w.length ≤ budget c c n
    · let a := pack [ones n, u, w, List.ofFn r, h n]
      have ha_len : a.length ≤ (t + 1) ^ (cA + 8 * dA) := by
        have hlen1 : a.length ≤ 2 * n + 2 * budget c c n + 2 * L + 2 * budget ch dh n + 5 := by
          have hh := hch n
          simp only [a, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate,
            List.length_ofFn]
          omega
        have hlen2 : 2 * n + 2 * budget c c n + 2 * L + 2 * budget ch dh n + 5 ≤ cA * (n + 1) ^ dA := by
          have hp1 : 2 * n + 5 ≤ 7 * (n + 1) ^ dA := by
            have hp : n + 1 ≤ (n + 1) ^ dA := by
              simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 _)
            omega
          have hp2 : 2 * budget c c n ≤ 2 * c * (n + 1) ^ dA := by
            calc 2 * budget c c n = 2 * c * (n + 1) ^ c := by unfold budget; ring
              _ ≤ 2 * c * (n + 1) ^ dA :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _)))
          have hp3 : 2 * L ≤ 2 * cL * (n + 1) ^ dA := by
            calc 2 * L ≤ 2 * (cL * (n + 1) ^ dL) := Nat.mul_le_mul_left 2 hL_le
              _ = 2 * cL * (n + 1) ^ dL := by ring
              _ ≤ 2 * cL * (n + 1) ^ dA :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
                  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          have hp4 : 2 * budget ch dh n ≤ 2 * ch * (n + 1) ^ dA := by
            calc 2 * budget ch dh n = 2 * ch * (n + 1) ^ dh := by unfold budget; ring
              _ ≤ 2 * ch * (n + 1) ^ dA :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          calc 2 * n + 2 * budget c c n + 2 * L + 2 * budget ch dh n + 5
              = (2 * n + 5) + 2 * budget c c n + 2 * L + 2 * budget ch dh n := by ring
            _ ≤ 7 * (n + 1) ^ dA + 2 * c * (n + 1) ^ dA + 2 * cL * (n + 1) ^ dA + 2 * ch * (n + 1) ^ dA := by omega
            _ = cA * (n + 1) ^ dA := by simp only [cA]; ring
        have hnt : n + 1 ≤ (t + 1) ^ 8 := lt_pow8_sqrt3 n
        calc a.length ≤ cA * (n + 1) ^ dA := hlen1.trans hlen2
          _ ≤ cA * ((t + 1) ^ 8) ^ dA := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnt dA)
          _ = cA * (t + 1) ^ (8 * dA) := by rw [← pow_mul]
          _ ≤ (t + 1) ^ (cA + 8 * dA) := mul_pow_le_pow (sqrt3_pos hn)
      refine ⟨a, ha_len, fun k hk => ?_⟩
      set z := pack [ones n, u ++ pack [k] ++ w, h n]
      set b := coins s id z
      have hz_le : z.length ≤ Zmax := by
        have hh := hch n
        simp only [z, Zmax, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_cons, List.length_nil, ones, List.length_replicate]
        omega
      have hbL : b ≤ L := budget_mono hz_le
      refine ⟨hbL, ?_⟩
      have hu5 : unpackExact 5 a = some [ones n, u, w, List.ofFn r, h n] :=
        unpackExact_pack [ones n, u, w, List.ofFn r, h n]
      have hrb_le : b ≤ (List.ofFn r).length := by rw [List.length_ofFn]; exact hbL
      have hrb_len : ((List.ofFn r).take b).length = coins s id z := by
        rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left hbL
      have hfS_val : fS (pack [z, (List.ofFn r).take b]) =
          pack [(s.apply z ((List.ofFn r).take b)).1, (s.apply z ((List.ofFn r).take b)).2] :=
        hfS_eq z ((List.ofFn r).take b) hrb_len
      have hu2 : unpackExact 2 (fS (pack [z, (List.ofFn r).take b])) =
          some [(s.apply z ((List.ofFn r).take b)).1, (s.apply z ((List.ofFn r).take b)).2] := by
        rw [hfS_val]
        exact unpackExact_pack [(s.apply z ((List.ofFn r).take b)).1, (s.apply z ((List.ofFn r).take b)).2]
      have hpa : pairsOfA F fS s.coeff s.exponent m k a =
          tracePairsAux F m k (ones m) (s.apply z ((List.ofFn r).take b)).2
            (tracePairsAux F m k (ones m) (s.apply z ((List.ofFn r).take b)).1 []) := by
        unfold pairsOfA
        rw [hu5]
        dsimp only
        have hrb_le' : budget s.coeff s.exponent (pack [ones n, u ++ pack [k] ++ w, h n]).length ≤ (List.ofFn r).length := hrb_le
        have hu2' : unpackExact 2 (fS (pack [pack [ones n, u ++ pack [k] ++ w, h n],
            (List.ofFn r).take (budget s.coeff s.exponent (pack [ones n, u ++ pack [k] ++ w, h n]).length)])) =
            some [(s.apply z ((List.ofFn r).take b)).1, (s.apply z ((List.ofFn r).take b)).2] := hu2
        rw [if_pos hrb_le', hu2']
      dsimp only [T]
      rw [hpa, tracePairsAux_map_fst, tracePairsAux_map_fst]
      simp only [List.map_nil, List.append_nil, List.reverse_append, List.reverse_reverse]
    · refine ⟨[], by simp, fun k hk => by omega⟩
