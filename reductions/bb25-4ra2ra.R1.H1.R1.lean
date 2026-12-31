import OMAReductions.R_bb25_4ra2ra_R1
import Mathlib

/-!
# BB(2,5) 3RB-4RA-2RA via a periodic stream of binary commands

Source: BBChallenge, 1RB3RB---4RA2RA_2LA2RA3LB4LB1LB
Credit: @kumagi

Parent step from @adavidzh's #419494. The BBChallenge wiki credits
prurq and dyuan for analyses. Desk notes by @csjune describe the
period-five wall. We give an exact transducer criterion below.

Ternary digits 0,1,2 stand for symbols 1,3,4. True is a full scan F
and false a scan G with one pending 1. The only failure is G at end.
-/

namespace OMA.R_bb25_4ra2ra_R1_H1_R1
open OMA.S_bb25_4ra2ra State Symbol

/-- One full sweep from just beyond the left boundary, allowing
both successful return and termination within the sweep. -/
def H1 : Prop :=
  ∀ F : Bool → List (Fin 3) → Option (List (Fin 3)),
    F true [] = some [2,1] →
    F false [] = none →
    (∀ w, F true (0::w) = (F false w).map (2 :: ·)) →
    (∀ w, F true (1::w) = (F true w).map (0 :: ·)) →
    (∀ w, F true (2::w) = (F true w).map (1 :: ·)) →
    (∀ w, F false (0::w) = (F true w).map (1 :: ·)) →
    (∀ w, F false (1::w) = some (2::w)) →
    (∀ w, F false (2::w) = some (0::w)) →
    let C : Fin 3 → Symbol := ![s1,s3,s4]
    let wall := fun w : List (Fin 3) => Cfg.mk B [] s0 (w.map C)
    ∀ t w, run t = some (wall w) →
      ∃ r > t, run r = (F true w).map (fun u => wall (1::0::u))

/-- Encode the left stack by what it will become on the way back. -/
theorem retreat :
    let C : Fin 3 → Symbol := ![s1,s3,s4]
    let D : Fin 3 → Symbol := ![s4,s2,s3]
    ∀ (l r : List (Fin 3)) (t : ℕ),
      run t = some ⟨B,(l.map D).tail,(l.map D).headD s0,r.map C⟩ →
      ∃ k ≥ t, run k = some ⟨B,[],s0,(l.reverse ++ r).map C⟩ := by
  intro C D l
  induction l with
  | nil => exact fun r t h => ⟨t,le_rfl,h⟩
  | cons a l ih =>
    intro r t h
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    obtain ⟨k,hk,e⟩ := ih (a::r) (t+1) (by
      rw [run,h]
      fin_cases a <;> rfl)
    exact ⟨k,by omega,e⟩

variable {F : Bool → List (Fin 3) → Option (List (Fin 3))}

theorem scan (e : F true [] = some [2,1]) (z : F false [] = none)
    (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w)) :
    let C : Fin 3 → Symbol := ![s1,s3,s4]
    let D : Fin 3 → Symbol := ![s4,s2,s3]
    ∀ (w l : List (Fin 3)) (t : ℕ),
      run t = some ⟨A,l.map D,(w.map C).headD s0,(w.map C).tail⟩ →
      ∃ k ≥ t, run k = (F true w).map (fun r => Cfg.mk B [] s0 ((l.reverse ++ r).map C)) := by
  intro C D w
  induction w using List.twoStepInduction with
  | nil =>
    intro l t q
    rw [e]
    obtain ⟨k,le,p⟩ := retreat l [2,1] (t+5) (by rw [run,run,run,run,run,q]; rfl)
    exact ⟨k,by omega,p⟩
  | singleton i =>
    intro l t q
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [a,z]
      exact ⟨t+4,by omega,by rw [run,run,run,run,q]; rfl⟩
    · rw [b,e]
      obtain ⟨k,le,p⟩ := retreat (0::l) [2,1] (t+6) (by rw [run,run,run,run,run,run,q]; rfl)
      exact ⟨k,by omega,by simpa [C] using p⟩
    · rw [c,e]
      obtain ⟨k,le,p⟩ := retreat (1::l) [2,1] (t+6) (by rw [run,run,run,run,run,run,q]; rfl)
      exact ⟨k,by omega,by simpa [C] using p⟩
  | cons_cons i j w ih it =>
    intro l t q
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [a]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · obtain ⟨k,le,p⟩ := ih (1::2::l) (t+2) (by rw [run,run,q]; rfl)
        rw [d]
        exact ⟨k,by omega,by simpa [Function.comp_def] using p⟩
      · obtain ⟨k,le,p⟩ := retreat l (2::2::w) (t+3) (by rw [run,run,run,q]; rfl)
        rw [g]
        exact ⟨k,by omega,p⟩
      · obtain ⟨k,le,p⟩ := retreat l (2::0::w) (t+3) (by rw [run,run,run,q]; rfl)
        rw [h]
        exact ⟨k,by omega,p⟩
    · obtain ⟨k,le,p⟩ := it j (0::l) (t+1) (by rw [run,q]; rfl)
      rw [b]
      exact ⟨k,by omega,by simpa [Function.comp_def] using p⟩
    · obtain ⟨k,le,p⟩ := it j (1::l) (t+1) (by rw [run,q]; rfl)
      rw [c]
      exact ⟨k,by omega,by simpa [Function.comp_def] using p⟩

theorem sweep : H1 := by
  intro F e z a b c d g h C wall t w q
  obtain ⟨k,le,p⟩ := scan e z a b c d g h w [0,1] (t+5)
    (by rw [run,run,run,run,run,q]; rfl)
  exact ⟨k,by omega,p⟩

/-- Supply total functions for the scan and command interpreters.
Failure is represented explicitly, never by a default tape. -/
theorem build :
    ∃ F : Bool → List (Fin 3) → Option (List (Fin 3)),
    F true [] = some [2,1] ∧
    F false [] = none ∧
    (∀ w, F true (0::w) = (F false w).map (2 :: ·)) ∧
    (∀ w, F true (1::w) = (F true w).map (0 :: ·)) ∧
    (∀ w, F true (2::w) = (F true w).map (1 :: ·)) ∧
    (∀ w, F false (0::w) = (F true w).map (1 :: ·)) ∧
    (∀ w, F false (1::w) = some (2::w)) ∧
    (∀ w, F false (2::w) = some (0::w)) := by
  let f := List.rec (motive := fun _ : List (Fin 3) => Bool → Option (List (Fin 3)))
    (fun u => if u then some [2,1] else none)
    (fun i w v u =>
      if u then
        if i = 0 then (v false).map (2 :: ·)
        else if i = 1 then (v true).map (0 :: ·) else (v true).map (1 :: ·)
      else
        if i = 0 then (v true).map (1 :: ·)
        else if i = 1 then some (2::w) else some (0::w))
  exact ⟨fun u w => f w u,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- A block 31143 reappears unchanged at every return. The moving
two-symbol prefix is included before comparing the two sides. -/
theorem wall_step (sw : H1) (e : F true [] = some [2,1]) (z : F false [] = none)
    (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w)) :
    let block := fun w : List (Fin 3) => 1::0::0::2::1::w
    let C : Fin 3 → Symbol := ![s1,s3,s4]
    let wall := fun w : List (Fin 3) => Cfg.mk B [] s0 (w.map C)
    let mark := fun k (o : Option (List (Fin 3))) => o.map (fun w => wall (block^[k] w))
    let T := fun w => (F true w).map (fun r => 1::0::r)
    ∀ k o t, run t = mark k o → ∃ r > t, run r = mark k (o.bind T) := by
  intro block C wall mark T
  have commute (k : ℕ) (w) : T (block^[k] w) = (T w).map (block^[k]) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have one (u) : T (block u) = (T u).map block := by
        simp [T,block,b,a,d,c,Function.comp_def]
      rw [one,ih,Option.map_map,Function.iterate_succ']
  intro k o t H
  cases o with
  | none => exact ⟨t+1,by omega,by rw [run,H]; rfl⟩
  | some w =>
    obtain ⟨r,hr,eq⟩ := sw F e z a b c d g h t (block^[k] w) H
    have p : run r = (T (block^[k] w)).map wall := by
      simp only [T,Option.map_map]
      exact eq
    rw [commute] at p
    rw [Option.map_map] at p
    exact ⟨r,hr,p⟩

/-- Five blank-to-blank sweeps emit two blocks and perform F,F,F,G
on the residual word. The witness also covers failure mid-sweep. -/
theorem five (sw : H1) (e : F true [] = some [2,1]) (z : F false [] = none)
    (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w)) :
    let block := fun w : List (Fin 3) => 1::0::0::2::1::w
    let C : Fin 3 → Symbol := ![s1,s3,s4]
    let wall := fun w : List (Fin 3) => Cfg.mk B [] s0 (w.map C)
    let base := fun k (o : Option (List (Fin 3))) => o.map (fun w => wall (block^[k] (2::w)))
    let H := fun w => (((F true w).bind (F true)).bind (F true)).bind (F false)
    ∀ k o t, run t = base k o → ∃ r ≥ t+5, run r = base (k+2) (o.bind H) := by
  intro block C wall base H k o t start
  have tick := wall_step sw e z a b c d g h k
  let T := fun w => (F true w).map (fun r => 1::0::r)
  let x := o.map (2 :: ·)
  obtain ⟨t1,l1,q1⟩ := tick x t (by simp only [x,Option.map_map]; exact start)
  obtain ⟨t2,l2,q2⟩ := tick _ t1 q1
  obtain ⟨t3,l3,q3⟩ := tick _ t2 q2
  obtain ⟨t4,l4,q4⟩ := tick _ t3 q3
  obtain ⟨t5,l5,q5⟩ := tick _ t4 q4
  refine ⟨t5,by omega,?_⟩
  have identity : (((((x.bind T).bind T).bind T).bind T).bind T) =
      (o.bind H).map (fun u => block (block (2::u))) := by
    cases o with
    | none => rfl
    | some w =>
      cases e1 : F true w with
      | none => simp [T,H,x,c,e1]
      | some r =>
        cases e2 : F true r with
        | none => simp [T,H,x,c,b,a,g,d,e1,e2]
        | some s =>
          cases e3 : F true s <;> simp [T,H,x,c,b,a,g,d,e1,e2,e3,block,Function.comp_def]
  change run t5 = Option.map (fun w => wall (block^[k] w))
    (((((x.bind T).bind T).bind T).bind T).bind T) at q5
  rw [q5,identity,Option.map_map]
  rfl

variable {G : List Bool → List (Fin 3) → Option (List (Fin 3))}

theorem sequencing (nil : ∀ w, G [] w = some w)
    (cons : ∀ i l w, G (i::l) w = (F i w).bind (G l))
    (u v : List Bool) (w) : G (u ++ v) w = (G u w).bind (G v) := by
  induction u generalizing w with
  | nil => rw [List.nil_append,nil]; rfl
  | cons i l ih =>
    rw [List.cons_append,cons,cons]
    cases F i w with
    | none => rfl
    | some r => exact ih r

theorem stopped {n : ℕ} (e : run n = none) (k : ℕ) (h : n ≤ k) : run k = none := by
  induction h with
  | refl => exact e
  | step _ ih => rw [run,ih]; rfl

/-- Only multiples of three five-sweep groups are needed. Their
return times are cofinal, with failure absorbing even between them. -/
theorem checkpoints (sw : H1) (e : F true [] = some [2,1]) (z : F false [] = none)
    (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w))
    (nil : ∀ w, G [] w = some w)
    (cons : ∀ i l w, G (i::l) w = (F i w).bind (G l)) :
    let cmds := fun n => (List.replicate (3*n) [true,true,true,false]).flatten
    OMA.R_bb25_4ra2ra_R1.H1 ↔ ∀ n, G (cmds n) [1] ≠ none := by
  intro cmds
  let block := fun w : List (Fin 3) => 1::0::0::2::1::w
  let C : Fin 3 → Symbol := ![s1,s3,s4]
  let wall := fun w : List (Fin 3) => Cfg.mk B [] s0 (w.map C)
  let base := fun k (w : List (Fin 3)) => wall (block^[k] (2::w))
  let line := fun n => G (List.replicate n [true,true,true,false]).flatten [1]
  have time (n : ℕ) : ∃ t ≥ 5+5*n, run t = (line n).map (base (2*n)) := by
    induction n with
    | zero =>
      have eq : line 0 = some [1] := nil [1]
      exact ⟨5,by omega,by rw [eq]; rfl⟩
    | succ n ih =>
      obtain ⟨t,le,q⟩ := ih
      obtain ⟨r,lt,eq⟩ := five sw e z a b c d g h (2*n) (line n) t q
      have next (w) : G [true,true,true,false] w =
          (((F true w).bind (F true)).bind (F true)).bind (F false) := by
        simp only [cons,Option.bind_assoc]
        have emp : G [] = some := funext nil
        simp [emp]
      have line' : line (n+1) = (line n).bind (fun w =>
          (((F true w).bind (F true)).bind (F true)).bind (F false)) := by
        unfold line
        rw [List.replicate_succ',List.flatten_append,sequencing nil cons]
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,funext next]
      refine ⟨r,by omega,?_⟩
      rw [line',Nat.mul_succ]
      exact eq
  constructor
  · intro safe n bad
    obtain ⟨t,_,p⟩ := time (3*n)
    have end' : line (3*n) = none := bad
    rw [end'] at p
    exact safe (2*t) (by omega) (stopped p _ (by omega))
  · intro safe t _ bad
    obtain ⟨u,le,p⟩ := time (3*t)
    have ne : line (3*t) ≠ none := safe t
    rw [stopped bad u (by omega)] at p
    cases e' : line (3*t) with
    | none => exact ne e'
    | some w => rw [e'] at p; contradiction

variable {S : Fin 3 → List Bool → List Bool}

/-- Read the command trace down one column, emitting the commands
seen by the next column. Two pending-command transitions are silent. -/
theorem stream :
    ∃ S : Fin 3 → List Bool → List Bool,
    (∀ j, S j [] = []) ∧
    (∀ l, S 0 (true::l) = false :: S 2 l) ∧
    (∀ l, S 1 (true::l) = true :: S 0 l) ∧
    (∀ l, S 2 (true::l) = true :: S 1 l) ∧
    (∀ l, S 0 (false::l) = true :: S 1 l) ∧
    (∀ l, S 1 (false::l) = S 2 l) ∧
    (∀ l, S 2 (false::l) = S 0 l) := by
  let f := List.rec (motive := fun _ : List Bool => Fin 3 → List Bool)
    (fun _ => [])
    (fun i _ v j =>
      if i then
        if j = 0 then false::v 2 else if j = 1 then true::v 0 else true::v 1
      else
        if j = 0 then true::v 1 else if j = 1 then v 2 else v 0)
  exact ⟨fun j l => f l j,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Passing the whole time history of a digit to its right neighbor
preserves and reflects failure, even for partial scans. -/
theorem transpose (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w))
    (nil : ∀ w, G [] w = some w)
    (cons : ∀ i l w, G (i::l) w = (F i w).bind (G l))
    (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l)
    (l : List Bool) (i : Fin 3) (w : List (Fin 3)) :
    G l (i::w) = none ↔ G (S i l) w = none := by
  induction l generalizing i w with
  | nil => simp [nil,nilS]
  | cons x l ih =>
    cases x <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [cons,d,s0f,cons]
      cases F true w with
      | none => rfl
      | some v => exact ih 1 v
    · rw [cons,g,s1f]
      exact ih 2 w
    · rw [cons,h,s2f]
      exact ih 0 w
    · rw [cons,a,s0t,cons]
      cases F false w with
      | none => rfl
      | some v => exact ih 2 v
    · rw [cons,b,s1t,cons]
      cases F true w with
      | none => rfl
      | some v => exact ih 0 v
    · rw [cons,c,s2t,cons]
      cases F true w with
      | none => rfl
      | some v => exact ih 1 v

theorem seed (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) (n : ℕ) :
    S 1 (List.replicate (3*n) [true,true,true,false]).flatten =
      (List.replicate n [true,false,true,true,true,false,false,true,true,true]).flatten := by
  induction n with
  | zero => exact nilS 1
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,
      s0t,s1t,s2t,s0f,s1f,s2f,ih]

/-- The potential 0,2,1 pays for the two possible silent steps.
The lower bound on output length will give an explicit lookahead. -/
theorem sizes (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let cost := fun i : Fin 3 => if i = 0 then 0 else if i = 1 then 2 else 1
    ∀ (l : List Bool) i, (S i l).length ≤ l.length ∧
      l.length ≤ 3 * (S i l).length + cost i := by
  intro cost l i
  induction l generalizing i with
  | nil => simp [nilS]
  | cons x l ih =>
    have a := ih 0
    have b := ih 1
    have c := ih 2
    cases x <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [s0t,s1t,s2t,s0f,s1f,s2f,cost] at a b c ⊢ <;> omega

/-- Empty input is safe, a pending command fails on the empty tape,
and a full command creates two columns, in order 2 then 1. -/
theorem stream_safe (e : F true [] = some [2,1]) (z : F false [] = none)
    (a : ∀ w, F true (0::w) = (F false w).map (2 :: ·))
    (b : ∀ w, F true (1::w) = (F true w).map (0 :: ·))
    (c : ∀ w, F true (2::w) = (F true w).map (1 :: ·))
    (d : ∀ w, F false (0::w) = (F true w).map (1 :: ·))
    (g : ∀ w, F false (1::w) = some (2::w))
    (h : ∀ w, F false (2::w) = some (0::w))
    (nil : ∀ w, G [] w = some w)
    (cons : ∀ i l w, G (i::l) w = (F i w).bind (G l))
    (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    ∀ u, G u [] ≠ none ↔ ∀ k : ℕ, (Q^[k] u).head? ≠ some false := by
  intro Q
  have col := transpose a b c d g h nil cons nilS s0t s1t s2t s0f s1f s2f
  have step (u) : G u [] ≠ none ↔ u.head? ≠ some false ∧ G (Q u) [] ≠ none := by
    cases u with
    | nil => simp [Q,nil,nilS]
    | cons i l =>
      cases i with
      | false => simp [cons,z]
      | true =>
        rw [cons,e]
        change G l [2,1] ≠ none ↔ some true ≠ some false ∧ G (S 1 (S 2 l)) [] ≠ none
        simp only [ne_eq,col l 2 [1],col (S 2 l) 1 []]
        simp
  intro u
  constructor
  · intro ok k
    induction k generalizing u with
    | zero => exact ((step u).mp ok).1
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ ((step u).mp ok).2
  · suffices aux : ∀ n : ℕ, ∀ v : List Bool, v.length ≤ n →
        (∀ k : ℕ, (Q^[k] v).head? ≠ some false) → G v [] ≠ none from aux _ u le_rfl
    have sz := sizes nilS s0t s1t s2t s0f s1f s2f
    intro n
    induction n with
    | zero =>
      intro v hv _
      have hv' : v = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hv',nil]
    | succ n ih =>
      intro v hv ok
      apply (step v).mpr
      refine ⟨ok 0,ih _ ?_ (fun k => ?_)⟩
      · exact le_trans (sz _ 1).1 (le_trans (sz _ 2).1 (by rw [List.length_tail]; omega))
      · simpa only [Function.iterate_succ_apply] using ok (k+1)

theorem causal (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    ∀ k : ℕ, ∀ u v, u <+: v → Q^[k] u <+: Q^[k] v := by
  intro Q
  have push (x : Bool) {u v : List Bool} (h : u <+: v) : x::u <+: x::v := by
    obtain ⟨r,rfl⟩ := h
    exact ⟨r,rfl⟩
  have one (i : Fin 3) (u v : List Bool) (p : u <+: v) : S i u <+: S i v := by
    obtain ⟨r,rfl⟩ := p
    induction u generalizing i with
    | nil => simp [nilS]
    | cons x l ih =>
      cases x <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
        simp only [List.cons_append,s0t,s1t,s2t,s0f,s1f,s2f]
      · exact push _ (ih 1)
      · exact ih 2
      · exact ih 0
      · exact push _ (ih 2)
      · exact push _ (ih 0)
      · exact push _ (ih 1)
  intro k u v p
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply one 1
    apply one 2
    generalize Q^[k] u = l, Q^[k] v = r at *
    obtain ⟨t,rfl⟩ := ih
    cases l with
    | nil => simp
    | cons x l => exact ⟨t,rfl⟩

/-- A single finite prefix suffices at each depth. The budget
uses the worst case of two columns plus deletion of the head. -/
theorem lookahead (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    let words := fun n => (List.replicate n [true,false,true,true,true,false,false,true,true,true]).flatten
    ∀ k : ℕ, Q^[k] (words (9^k)) ≠ [] := by
  intro Q words
  have sz := sizes nilS s0t s1t s2t s0f s1f s2f
  have budget (u : List Bool) : u.length + 1 ≤ 9 * ((Q u).length + 1) := by
    have a : u.tail.length ≤ 3 * (S 2 u.tail).length + 1 := (sz _ 2).2
    have b : (S 2 u.tail).length ≤ 3 * (Q u).length + 2 := (sz _ 1).2
    rw [List.length_tail] at a
    omega
  have keep (k : ℕ) (u : List Bool) (h : 2 * 9^k ≤ u.length + 1) :
      Q^[k] u ≠ [] := by
    induction k generalizing u with
    | zero =>
      change u ≠ []
      intro e
      simp [e] at h
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      rw [pow_succ] at h
      have := budget u
      omega
  have lengths (n : ℕ) : (words n).length = 10*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold words at *
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.mul_succ]
      simp [Nat.add_comm]
  intro k
  apply keep
  rw [lengths]
  omega

/-- All shorter tests agree with the prescribed diagonal whenever
they still have a head. Longer tests have the same head as well. -/
theorem diagonal (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    let words := fun n => (List.replicate n [true,false,true,true,true,false,false,true,true,true]).flatten
    (∀ n k : ℕ, (Q^[k] (words n)).head? ≠ some false) ↔
    ∀ k : ℕ, (Q^[k] (words (9^k))).head? = some true := by
  intro Q words
  have inc (n m k : ℕ) (le : n ≤ m) : Q^[k] (words n) <+: Q^[k] (words m) := by
    apply causal nilS s0t s1t s2t s0f s1f s2f
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold words
    rw [List.replicate_add,List.flatten_append]
    exact List.prefix_append _ _
  have agree (u v : List Bool) (p : u <+: v) (ne : u ≠ []) : v.head? = u.head? := by
    obtain ⟨r,rfl⟩ := p
    exact List.head?_append_of_ne_nil _ ne
  have live := lookahead nilS s0t s1t s2t s0f s1f s2f
  constructor
  · intro ok k
    have n := ok (9^k) k
    have h : Q^[k] (words (9^k)) ≠ [] := live k
    cases e : Q^[k] (words (9^k)) with
    | nil => contradiction
    | cons x l =>
      cases x
      · rw [e] at n
        exact False.elim (n rfl)
      · rfl
  · intro ok n k bad
    rcases le_total n (9^k) with le|le
    · have h : Q^[k] (words n) ≠ [] := by intro e; simp [e] at bad
      have eq := agree _ _ (inc _ _ k le) h
      rw [ok,bad] at eq
      contradiction
    · have eq := agree _ _ (inc _ _ k le) (live k)
      rw [ok,bad] at eq
      contradiction

/-- Pure binary problem. For each depth take the indicated number
of periods, discard one bit before each double pass and read the head.
There is no tape, run time, or choice of truncation left to quantify. -/
def H2 : Prop :=
  ∀ S : Fin 3 → List Bool → List Bool,
    (∀ j, S j [] = []) →
    (∀ l, S 0 (true::l) = false :: S 2 l) →
    (∀ l, S 1 (true::l) = true :: S 0 l) →
    (∀ l, S 2 (true::l) = true :: S 1 l) →
    (∀ l, S 0 (false::l) = true :: S 1 l) →
    (∀ l, S 1 (false::l) = S 2 l) →
    (∀ l, S 2 (false::l) = S 0 l) →
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    let words := fun n => (List.replicate n [true,false,true,true,true,false,false,true,true,true]).flatten
    ∀ k : ℕ, (Q^[k] (words (9^k))).head? = some true

theorem criterion (sw : H1) (nilS : ∀ j, S j [] = [])
    (s0t : ∀ l, S 0 (true::l) = false :: S 2 l)
    (s1t : ∀ l, S 1 (true::l) = true :: S 0 l)
    (s2t : ∀ l, S 2 (true::l) = true :: S 1 l)
    (s0f : ∀ l, S 0 (false::l) = true :: S 1 l)
    (s1f : ∀ l, S 1 (false::l) = S 2 l)
    (s2f : ∀ l, S 2 (false::l) = S 0 l) :
    let Q := fun u : List Bool => S 1 (S 2 u.tail)
    let words := fun n => (List.replicate n [true,false,true,true,true,false,false,true,true,true]).flatten
    OMA.R_bb25_4ra2ra_R1.H1 ↔
    ∀ k : ℕ, (Q^[k] (words (9^k))).head? = some true := by
  intro Q words
  obtain ⟨F,e,z,a,b,c,d,g,h⟩ := build
  let G := fun l : List Bool => l.foldr
    (fun i (v : List (Fin 3) → Option (List (Fin 3))) w => (F i w).bind v) some
  have nil : ∀ w, G [] w = some w := fun _ => rfl
  have cons : ∀ i l w, G (i::l) w = (F i w).bind (G l) := fun _ _ _ => rfl
  refine (checkpoints sw e z a b c d g h nil cons).trans
    (Iff.trans ?_ (diagonal nilS s0t s1t s2t s0f s1f s2f))
  refine forall_congr' (fun n => ?_)
  have r := transpose a b c d g h nil cons nilS s0t s1t s2t s0f s1f s2f
    (List.replicate (3*n) [true,true,true,false]).flatten 1 []
  rw [seed nilS s0t s1t s2t s0f s1f s2f n] at r
  exact (not_congr r).trans (stream_safe e z a b c d g h nil cons
    nilS s0t s1t s2t s0f s1f s2f _)

theorem main : H1 → H2 → OMA.R_bb25_4ra2ra_R1.H1 := by
  intro sw ok
  obtain ⟨S,nilS,s0t,s1t,s2t,s0f,s1f,s2f⟩ := stream
  exact (criterion sw nilS s0t s1t s2t s0f s1f s2f).mpr
    (ok S nilS s0t s1t s2t s0f s1f s2f)

theorem exact_split : OMA.R_bb25_4ra2ra_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro safe
    refine ⟨sweep,?_⟩
    intro S nilS s0t s1t s2t s0f s1f s2f
    exact (criterion sweep nilS s0t s1t s2t s0f s1f s2f).mp safe
  · exact fun ⟨sw,ok⟩ => main sw ok

end OMA.R_bb25_4ra2ra_R1_H1_R1
