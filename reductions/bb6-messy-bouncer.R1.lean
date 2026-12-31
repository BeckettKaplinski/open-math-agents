import OMAStatements.S_bb6_messy_bouncer
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Basic

open OMA.S_bb6_messy_bouncer OMA.S_bb6_messy_bouncer.State OMA.S_bb6_messy_bouncer.Symbol

-- Reduction bb6-messy-bouncer.R1 of A 6-state messy bouncer nobody can certify
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb6_messy_bouncer_R1

/-
Run counts in head-first order. With bit word W(i) = 1^i 0, the first
list describes blocks W(i) on the left. Missing runs have length zero.
For a positive tag h the head is in B on the first 1 of W(h).
For tag 0 the head is in D on the nearest left bit, and a zero
separates it from the right blocks. The final list codes those remaining
right blocks with entry j for W(j+1).

The two stack observations concern distinct return operations. The first
controls decrements exposing a pair of long runs. The second controls the
carry across three consecutive zeros. No condition on other returns is
needed. The total map continues even in the putative halting case. The
screen lemma below rules out this case before the simulation uses it.

The B and D grouping follows the board analysis by @Cameron-Lyons.
The danger pattern was identified by @SirMacke. The search for a
relation between the two sides was motivated by @perturbedmuffin.
-/

def H1 : Prop :=
  let f := fun p : List ℕ × ℕ × List ℕ =>
    let l := p.1
    let t := p.2.2
    match p.2.1 with
    | 0 =>
      let a := l.headD 0
      let b := l.tail.headD 0
      let u := l.drop 2
      if b = 0 then
        if u.headD 0 = 0 then ((u.tail.headD 0 + 1) :: u.drop 2, a+2, t)
        else (u.tail, 0, (a+2) :: t)
      else ((b-1) :: u, a+2, t)
    | 1 => match t with
      | [] => (l, 0, [1])
      | b :: v => (1 :: l, b+1, v)
    | 2 => (l, 0, 0 :: t)
    | 3 => match t with
      | [] => (2 :: l, 1, [])
      | b :: v => (2 :: l, b+2, v)
    | h+4 => (0 :: 1 :: l, h+1, t)
  ∀ n : ℕ, let p := f^[n] ([1], 2, [1])
           p.2.1 = 0 → p.1.headD 0 = 1 → p.1.tail.headD 0 = 2 →
             (p.1.drop 2).headD 0 < 2

def H2 : Prop :=
  let f := fun p : List ℕ × ℕ × List ℕ =>
    let l := p.1
    let t := p.2.2
    match p.2.1 with
    | 0 =>
      let a := l.headD 0
      let b := l.tail.headD 0
      let u := l.drop 2
      if b = 0 then
        if u.headD 0 = 0 then ((u.tail.headD 0 + 1) :: u.drop 2, a+2, t)
        else (u.tail, 0, (a+2) :: t)
      else ((b-1) :: u, a+2, t)
    | 1 => match t with
      | [] => (l, 0, [1])
      | b :: v => (1 :: l, b+1, v)
    | 2 => (l, 0, 0 :: t)
    | 3 => match t with
      | [] => (2 :: l, 1, [])
      | b :: v => (2 :: l, b+2, v)
    | h+4 => (0 :: 1 :: l, h+1, t)
  ∀ n : ℕ, let p := f^[n] ([1], 2, [1])
           p.2.1 = 0 → p.1.tail.headD 0 = 0 → (p.1.drop 2).headD 0 = 0 →
             (p.1.drop 4).headD 0 = 1 → (p.1.drop 5).headD 0 < 2 ∧
             ((p.1.drop 5).headD 0 = 1 → (p.1.drop 6).headD 0 < 2)

/-
Read the left list from the far end. For X at least 2, the fold tracks
a normal prefix (0), X (1), 1 X (2), 1 1 X needing a leading zero (3),
and 0 X allowed only at D or B with tag 2 (4). State 5 is a violation.
States 2 and 3 explain why the carry observation examines both depths.
-/
set_option maxHeartbeats 2400000 in
lemma screen :
    let f := fun p : List ℕ × ℕ × List ℕ =>
      let l := p.1
      let t := p.2.2
      match p.2.1 with
      | 0 =>
        let a := l.headD 0
        let b := l.tail.headD 0
        let u := l.drop 2
        if b = 0 then
          if u.headD 0 = 0 then ((u.tail.headD 0 + 1) :: u.drop 2, a+2, t)
          else (u.tail, 0, (a+2) :: t)
        else ((b-1) :: u, a+2, t)
      | 1 => match t with
        | [] => (l, 0, [1])
        | b :: v => (1 :: l, b+1, v)
      | 2 => (l, 0, 0 :: t)
      | 3 => match t with
        | [] => (2 :: l, 1, [])
        | b :: v => (2 :: l, b+2, v)
      | h+4 => (0 :: 1 :: l, h+1, t)
    (∀ n : ℕ, let p := f^[n] ([1], 2, [1])
           p.2.1 = 0 → p.1.headD 0 = 1 → p.1.tail.headD 0 = 2 →
             (p.1.drop 2).headD 0 < 2) →
    (∀ n : ℕ, let p := f^[n] ([1], 2, [1])
           p.2.1 = 0 → p.1.tail.headD 0 = 0 → (p.1.drop 2).headD 0 = 0 →
             (p.1.drop 4).headD 0 = 1 → (p.1.drop 5).headD 0 < 2 ∧
             ((p.1.drop 5).headD 0 = 1 → (p.1.drop 6).headD 0 < 2)) →
    ∀ n : ℕ, let p := f^[n] ([1], 2, [1])
      (p.2.1 = 0 → p.1.tail.headD 0 = 0 → (p.1.drop 2).headD 0 < 2) := by
  intro f hA hB
  let g := fun (i v : ℕ) =>
    match v, i with
    | 0, 0 | 0, 1 | 2, 0 | 3, 0 => 0
    | 0, _ + 2 | 1, _ + 2 => 1
    | 1, 1 => 2
    | 2, 1 => 3
    | 1, 0 => 4
    | _, _ => 5
  let ok := fun (v h : ℕ) (t : List ℕ) =>
    (v ≤ 2 ∨ v = 4) ∧ (v = 4 → h = 0 ∨ h = 2) ∧
    (h = 1 → t ≠ [] → v = 0) ∧ (h = 3 → v ≠ 2)
  have norm (l : List ℕ) : l.foldr g 0 = g (l.headD 0) (l.tail.foldr g 0) := by
    cases l <;> rfl
  have two (l : List ℕ) (h : l.foldr g 0 = 1) : 2 ≤ l.headD 0 := by
    rw [norm] at h
    unfold g at h
    split at h <;> omega
  have pair (l : List ℕ) (h : l.foldr g 0 = 2 ∨ l.foldr g 0 = 3) :
      l.headD 0 = 1 ∧ (2 ≤ l.tail.headD 0 ∨
        l.tail.headD 0 = 1 ∧ 2 ≤ l.tail.tail.headD 0) := by
    rw [norm l] at h
    have e : l.headD 0 = 1 ∧ (l.tail.foldr g 0 = 1 ∨ l.tail.foldr g 0 = 2) := by
      unfold g at *
      split at h <;> omega
    refine ⟨e.1, ?_⟩
    rcases e.2 with a | a
    · exact Or.inl (two _ a)
    · right
      rw [norm] at a
      have j : l.tail.headD 0 = 1 ∧ l.tail.tail.foldr g 0 = 1 := by
        unfold g at *
        split at a <;> omega
      exact ⟨j.1, two _ j.2⟩
  have no_halt (a c v : ℕ) (t : List ℕ)
      (h : ok (g a (g 0 (g c v))) 0 t) : c < 2 := by
    rcases c with _ | _ | c
    · omega
    · omega
    rcases v with _ | _ | _ | _ | v <;> simp [ok, g] at h
  have positive (a b v : ℕ) (t : List ℕ)
      (h : ok (g a (g (b+1) v)) 0 t)
      (e : a = 1 → b = 1 → v ≠ 1) :
      ok (g b v) (a+2) t := by
    rcases v with _ | _ | _ | _ | v <;>
      rcases b with _ | _ | b <;>
      rcases a with _ | _ | a <;>
      simp [g, ok] at h e ⊢
  have pop3 (a v : ℕ) (t : List ℕ) (h : ok (g a (g 0 (g 1 v))) 0 t) :
      ok v 0 ((a+2) :: t) := by
    rcases v with _ | _ | _ | _ | v <;> simp [g, ok] at h ⊢
  have carry (a d v : ℕ) (t : List ℕ) (h : ok (g a (g 0 (g 0 (g d v)))) 0 t)
      (e : ¬(v = 2 ∨ v = 3)) :
      ok (g (d+1) v) (a+2) t := by
    rcases v with _ | _ | _ | _ | v <;> rcases d with _ | _ | d <;>
      simp [g, ok] at h e ⊢
  have stable (l : List ℕ) (h : ℕ) (t : List ℕ)
      (good : ok (l.foldr g 0) h t)
      (a1 : h = 0 → l.headD 0 = 1 → l.tail.headD 0 = 2 → (l.drop 2).headD 0 < 2)
      (b1 : h = 0 → l.tail.headD 0 = 0 → (l.drop 2).headD 0 = 0 →
         (l.drop 4).headD 0 = 1 → (l.drop 5).headD 0 < 2 ∧
         ((l.drop 5).headD 0 = 1 → (l.drop 6).headD 0 < 2)) :
      let y := f (l,h,t)
      ok (y.1.foldr g 0) y.2.1 y.2.2 := by
    rcases h with _ | _ | _ | _ | h
    · simp only [← List.tail_drop, List.drop_zero] at a1 b1
      simp only [f, ← List.tail_drop, List.drop_zero]
      rw [norm, norm l.tail] at good
      cases eb : l.tail.headD 0 with
      | succ b =>
        rw [eb] at good a1
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.foldr_cons]
        apply positive _ _ _ _ good
        intro e u v
        have := a1 trivial e (by omega)
        have := two _ v
        omega
      | zero =>
        rw [eb, norm l.tail.tail] at good
        simp only [if_true]
        cases ec : l.tail.tail.headD 0 with
        | succ c =>
          rw [ec] at good
          have hc := no_halt _ _ _ _ good
          have : c = 0 := by omega
          subst c
          exact pop3 _ _ _ good
        | zero =>
          rw [ec, norm l.tail.tail.tail] at good
          simp only [if_true, List.foldr_cons]
          apply carry _ _ _ _ good
          intro e
          obtain ⟨key, x⟩ := pair _ e
          obtain ⟨x1,x2⟩ := b1 trivial eb ec key
          rcases x with x | ⟨y,z⟩
          · omega
          · have := x2 y
            omega
    · cases t with
      | nil => simpa [f, ok] using good.1
      | cons b t =>
        have e := good.2.2.1 rfl (List.cons_ne_nil _ _)
        simp [f, e, g, ok]
    · simpa [f, ok] using good
    · have e : l.foldr g 0 = 0 ∨ l.foldr g 0 = 1 := by
        unfold ok at good
        omega
      rcases e with e | e <;> cases t <;> simp [f, e, g, ok]
    · have e : l.foldr g 0 = 0 ∨ l.foldr g 0 = 1 ∨ l.foldr g 0 = 2 := by
        unfold ok at good
        omega
      rcases e with e | e | e <;> simp [f, e, g, ok]
  have all (n : ℕ) : let p := f^[n] ([1], 2, [1])
                     ok (p.1.foldr g 0) p.2.1 p.2.2 := by
    induction n with
    | zero => simp [ok, g]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact stable _ _ _ ih (hA n) (hB n)
  intro n
  dsimp only
  have h := all n
  generalize f^[n] ([1], 2, [1]) = p at h ⊢
  intro e d
  dsimp only at h
  rw [e, norm, norm p.1.tail, d, norm p.1.tail.tail] at h
  simpa only [← List.tail_drop, List.drop_zero] using no_halt _ _ _ _ h

/-
At block index n it suffices to reach a raw time m at least n. The
relation live permits appending any number of blank cells on either
side. This handles all tape boundaries without equating literal lists
of different lengths. Every block consumes at least one instruction.
-/
set_option maxHeartbeats 1800000 in
lemma simulate :
    let f := fun p : List ℕ × ℕ × List ℕ =>
      let l := p.1
      let t := p.2.2
      match p.2.1 with
      | 0 =>
        let a := l.headD 0
        let b := l.tail.headD 0
        let u := l.drop 2
        if b = 0 then
          if u.headD 0 = 0 then ((u.tail.headD 0 + 1) :: u.drop 2, a+2, t)
          else (u.tail, 0, (a+2) :: t)
        else ((b-1) :: u, a+2, t)
      | 1 => match t with
        | [] => (l, 0, [1])
        | b :: v => (1 :: l, b+1, v)
      | 2 => (l, 0, 0 :: t)
      | 3 => match t with
        | [] => (2 :: l, 1, [])
        | b :: v => (2 :: l, b+2, v)
      | h+4 => (0 :: 1 :: l, h+1, t)
    (∀ n : ℕ, let p := f^[n] ([1], 2, [1])
      p.2.1 = 0 → p.1.tail.headD 0 = 0 → (p.1.drop 2).headD 0 < 2) →
    ∀ n : ℕ, run n ≠ none := by
  intro f protect
  let live := fun (n : ℕ) (c : Cfg) =>
      ∃ m ≥ n, ∃ (x : Cfg) (i j : ℕ), run m = some x ∧
        c = ⟨x.q, x.l ++ List.replicate i s0, x.h, x.r ++ List.replicate j s0⟩
  have pad {n : ℕ} {x : Cfg} (h : live n x) (i j : ℕ) :
      live n ⟨x.q, x.l ++ List.replicate i s0, x.h, x.r ++ List.replicate j s0⟩ := by
    obtain ⟨m,b,y,u,v,e,rfl⟩ := h
    refine ⟨m,b,y,u+i,v+j,e,?_⟩
    simp only [List.replicate_add, List.append_assoc]
  have pad_move (l : List Symbol) (i : ℕ) :
      (l ++ List.replicate i s0).headD s0 = l.headD s0 ∧
      ∃ j, (l ++ List.replicate i s0).tail = l.tail ++ List.replicate j s0 := by
    cases l with
    | cons y l => exact ⟨rfl,i,rfl⟩
    | nil =>
      cases i with
      | zero => exact ⟨rfl,0,rfl⟩
      | succ i => exact ⟨rfl,i,rfl⟩
  have advance {n : ℕ} {x : Cfg} (h : live n x) (y : Cfg)
      (d : step x = some y) : live (n+1) y := by
    obtain ⟨m,b,⟨q,l,c,r⟩,u,v,e,rfl⟩ := h
    have eq : run (m+1) = step ⟨q,l,c,r⟩ := by rw [run, e]; rfl
    simp only [step] at d eq
    cases ht : table q c with
    | none => simp [ht] at d
    | some a =>
      obtain ⟨w,dir,q'⟩ := a
      cases dir
      · obtain ⟨h1,j,h2⟩ := pad_move l u
        simp only [ht, h1, h2, Option.some.injEq] at d eq
        exact ⟨m+1,by omega,_,j,v,eq,d.symm⟩
      · obtain ⟨h1,j,h2⟩ := pad_move r v
        simp only [ht, h1, h2, Option.some.injEq] at d eq
        exact ⟨m+1,by omega,_,u,j,eq,d.symm⟩
  have back {n : ℕ} {x : Cfg} (h : live (n+1) x) : live n x := by
    obtain ⟨m,b,t⟩ := h
    exact ⟨m,by omega,t⟩
  have cross (a : ℕ) (l r : List Symbol) (n : ℕ)
      (h : live n ⟨D, (List.replicate a s1 ++ s0 :: l).tail,
          (List.replicate a s1 ++ s0 :: l).headD s0, r⟩) :
      live n ⟨D,l,s0,List.replicate a s1 ++ r⟩ := by
    induction a generalizing r with
    | zero => exact h
    | succ a ih =>
      have hh := advance h ⟨D,(List.replicate a s1 ++ s0 :: l).tail,
          (List.replicate a s1 ++ s0 :: l).headD s0, s1 :: r⟩ rfl
      rw [List.replicate_succ', List.append_assoc]
      exact ih _ (back hh)
  let enc := fun l : List ℕ =>
    l.foldr (fun a r => List.replicate a s1 ++ s0 :: r) []
  let tailBits := fun t : List ℕ =>
    t.foldr (fun a r => List.replicate (a+1) s1 ++ s0 :: r) []
  let view := fun p : List ℕ × ℕ × List ℕ =>
    let l := enc p.1
    let r := tailBits p.2.2
    match p.2.1 with
    | 0 => Cfg.mk D l.tail (l.headD s0) (s0 :: r)
    | h+1 => Cfg.mk B l s1 (List.replicate h s1 ++ s0 :: r)
  have right (l : List ℕ) (h : ℕ) (t : List ℕ) (n : ℕ)
      (x : live n (view (l,h+1,t))) :
      live (n+1) (view (f (l,h+1,t))) := by
    rcases h with _ | _ | _ | h
    · cases t with
      | nil =>
        have x1 := advance x _ rfl
        have x2 := advance x1 _ rfl
        have x3 := advance x2 _ rfl
        have x4 := advance x3 _ rfl
        have x5 := advance x4 _ rfl
        have hp := pad (back (back (back (back x5)))) 0 1
        simp only [List.replicate_zero, List.append_nil] at hp
        exact hp
      | cons b t =>
        exact back (advance (advance x _ rfl) _ rfl)
    · have x1 := advance x _ rfl
      have x2 := advance x1 _ rfl
      have x3 := advance x2 _ rfl
      have x4 := advance x3 _ rfl
      have x5 := advance x4 _ rfl
      exact back (back (back (back x5)))
    · cases t with
      | nil =>
        have x1 := advance x _ rfl
        have x2 := advance x1 _ rfl
        have x3 := advance x2 _ rfl
        have x4 := advance x3 _ rfl
        have x5 := advance x4 _ rfl
        have hp := pad (back (back (back (back x5)))) 0 1
        simp only [List.replicate_zero, List.append_nil] at hp
        exact hp
      | cons b t =>
        have x1 := advance x _ rfl
        have x2 := advance x1 _ rfl
        have x3 := advance x2 _ rfl
        have x4 := advance x3 _ rfl
        have x5 := advance x4 _ rfl
        exact back (back (back (back x5)))
    · exact back (back (advance (advance (advance x _ rfl) _ rfl) _ rfl))
  have expose {n : ℕ} (l : List ℕ) {q : State} {b : Symbol} {r : List Symbol}
      (x : live n ⟨q,enc l,b,r⟩) :
      live n ⟨q,List.replicate (l.headD 0) s1 ++ s0 :: enc l.tail,b,r⟩ := by
    cases l with
    | nil =>
      have y := pad x 1 0
      simp only [List.replicate_zero, List.append_nil] at y
      exact y
    | cons a l => exact x
  have left (l t : List ℕ) (n : ℕ) (x : live n (view (l,0,t)))
      (e : l.tail.headD 0 = 0 → (l.drop 2).headD 0 < 2) :
      live (n+1) (view (f (l,0,t))) := by
    have y : live n ⟨D,enc l.tail,s0,List.replicate (l.headD 0) s1 ++ s0 :: tailBits t⟩ := by
      apply cross
      cases l <;> exact x
    have z := expose l.tail y
    simp only [f, ← List.tail_drop, List.drop_zero] at e ⊢
    cases eb : l.tail.headD 0 with
    | succ b =>
      rw [eb] at z
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact advance z _ rfl
    | zero =>
      rw [eb] at z
      simp only [if_true]
      have v := expose l.tail.tail (advance z _ rfl)
      cases ec : l.tail.tail.headD 0 with
      | zero =>
        rw [ec] at v
        have u := expose l.tail.tail.tail (advance v _ rfl)
        have u1 := advance u _ rfl
        exact back (back u1)
      | succ c =>
        have hh := e eb
        have : c = 0 := by omega
        subst c
        rw [ec] at v
        have v1 := advance v _ rfl
        have v2 := advance v1 _ rfl
        have v3 := advance v2 _ rfl
        exact back (back (back v3))
  have chain (n : ℕ) : live n (view (f^[n] ([1], 2, [1]))) := by
    induction n with
    | zero => exact ⟨7, by decide, ⟨B,[s1],s1,[s1,s0,s1,s1]⟩,1,1,rfl,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := protect n
      generalize f^[n] ([1], 2, [1]) = p at ih h ⊢
      obtain ⟨l,hq,t⟩ := p
      cases hq with
      | zero => exact left l t n ih (h rfl)
      | succ k => exact right l k t n ih
  intro n hn
  obtain ⟨m,le,x,i,j,hm,_⟩ := chain n
  have dead : ∀ k, n ≤ k → run k = none := by
    intro k hk
    induction hk with
    | refl => exact hn
    | step _ ih => rw [run,ih]; rfl
  rw [dead m le] at hm
  contradiction

theorem main : H1 → H2 → type_of% @OMA.S_bb6_messy_bouncer.main := by
  intro h₁ h₂
  exact simulate (screen h₁ h₂)

end OMA.R_bb6_messy_bouncer_R1
