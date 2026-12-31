import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R10

/-
# Universal language in `NP` for linear nondeterministic time (`NLIN`)

Constructs a universal `NP` language `U` via a quadratic-time 11-stack `Bool` `FinTM2` verifier
for unary-state universal 1-tape `Bool` Turing machines, together with a 1-step constant-prefix
linear-time, linear-encoded-output reduction from every linear-time nondeterministic verifier.
-/

namespace OMA.UniversalNLIN

open ComplexityTheory BitstringEncoding

open Computability Turing

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private lemma update_eq_of_eq {α : Type*} {β : α → Type*} [DecidableEq α]
    (f : ∀ a, β a) (a : α) (v : β a) (h : f a = v) : Function.update f a v = f := by
  subst h; exact Function.update_eq_self a f

private def stepOf (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :
    Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ :=
  let r := δ c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private def initTape (a : ℕ) (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
  match i with
  | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
  | Int.negSucc _ => 0

private def moveL : Fin 3 := 0
private def moveS : Fin 3 := 1
private def moveR : Fin 3 := 2

private lemma add_moveL (pos : ℤ) : pos + (moveL.val : ℤ) - 1 = pos - 1 := by dsimp [moveL]; omega
private lemma add_moveS (pos : ℤ) : pos + (moveS.val : ℤ) - 1 = pos := by dsimp [moveS]; omega
private lemma add_moveR (pos : ℤ) : pos + (moveR.val : ℤ) - 1 = pos + 1 := by dsimp [moveR]; omega

/-- Finite set of stack symbols pushed by a `TM2.Stmt`. -/
private noncomputable def pushSyms (tm : FinTM2) (k : tm.K) : TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' f q =>
    let rest := pushSyms tm k q
    if h : k' = k then
      open scoped Classical in
      (Finset.univ.image (fun v : tm.σ => h ▸ f v)) ∪ rest
    else rest
  | .peek _ _ q => pushSyms tm k q
  | .pop _ _ q => pushSyms tm k q
  | .load _ q => pushSyms tm k q
  | .branch _ q₁ q₂ =>
    open scoped Classical in
    pushSyms tm k q₁ ∪ pushSyms tm k q₂
  | .goto _ => ∅
  | .halt => ∅

/-- Finite set of all symbols ever occurring on stack `k` of `tm`. -/
private noncomputable def allSyms (tm : FinTM2) (k : tm.K) : Finset (tm.Γ k) :=
  open scoped Classical in
  let fromProg := Finset.univ.biUnion (fun l : tm.Λ => pushSyms tm k (tm.m l))
  if h : k = tm.k₀ then
    (Finset.univ.image (fun c : tm.Γ tm.k₀ => h ▸ c)) ∪ fromProg
  else fromProg

private lemma mem_allSyms_of_init (tm : FinTM2) (c : tm.Γ tm.k₀) :
    c ∈ allSyms tm tm.k₀ := by
  classical
  simp only [allSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; exact ⟨c, rfl⟩

private lemma mem_pushSyms_of_push (tm : FinTM2) (k : tm.K)
    (f : tm.σ → tm.Γ k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) :
    f v ∈ pushSyms tm k (.push k f q) := by
  classical
  simp only [pushSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; exact ⟨v, rfl⟩

private lemma pushSyms_subset_allSyms (tm : FinTM2) (l : tm.Λ) (k : tm.K) :
    pushSyms tm k (tm.m l) ⊆ allSyms tm k := by
  classical
  intro c hc
  unfold allSyms
  have hmem : c ∈ Finset.univ.biUnion (fun l' : tm.Λ => pushSyms tm k (tm.m l')) :=
    Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hc⟩
  split_ifs
  · exact Finset.mem_union_right _ hmem
  · exact hmem

/-- All sub-statements appearing inside a `TM2.Stmt`. -/
private def stmtSubList (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → List (TM2.Stmt tm.Γ tm.Λ tm.σ)
  | .push k f q' => .push k f q' :: stmtSubList tm q'
  | .peek k f q' => .peek k f q' :: stmtSubList tm q'
  | .pop k f q' => .pop k f q' :: stmtSubList tm q'
  | .load f q' => .load f q' :: stmtSubList tm q'
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (stmtSubList tm q₁ ++ stmtSubList tm q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

private lemma self_mem_stmtSubList (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    q ∈ stmtSubList tm q := by
  cases q <;> simp [stmtSubList]

private lemma pushSyms_subset_of_mem_stmtSubList (tm : FinTM2) {q q₀ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hq : q ∈ stmtSubList tm q₀) (k : tm.K) :
    pushSyms tm k q ⊆ pushSyms tm k q₀ := by
  classical
  induction q₀ with
  | push k' f q' ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih hm) (by
        intro c hc; simp only [pushSyms]; split_ifs <;> [exact Finset.mem_union_right _ hc; exact hc])
  | peek _ _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | pop _ _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | load _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [stmtSubList, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih₁ h1) (Finset.subset_union_left)
    · exact Finset.Subset.trans (ih₂ h2) (Finset.subset_union_right)
  | goto _ => simp only [stmtSubList, List.mem_singleton] at hq; subst q; exact Finset.Subset.refl _
  | halt => simp only [stmtSubList, List.mem_singleton] at hq; subst q; exact Finset.Subset.refl _

private lemma stmtSubList_trans (tm : FinTM2) {q q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h1 : q ∈ stmtSubList tm q₁) (h2 : q₁ ∈ stmtSubList tm q₂) : q ∈ stmtSubList tm q₂ := by
  induction q₂ with
  | push _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | peek _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | pop _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | load _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | branch _ a b iha ihb =>
    simp only [stmtSubList, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | ha | hb
    · simpa [stmtSubList] using h1
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))
  | goto _ => simp only [stmtSubList, List.mem_singleton] at h2; subst q₁; exact h1
  | halt => simp only [stmtSubList, List.mem_singleton] at h2; subst q₁; exact h1

/-- Upper bound on atomic operations along any path through a statement. -/
private def stmtSize (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push _ _ q => 1 + stmtSize tm q
  | .peek _ _ q => 1 + stmtSize tm q
  | .pop _ _ q => 1 + stmtSize tm q
  | .load _ q => 1 + stmtSize tm q
  | .branch _ q₁ q₂ => 1 + max (stmtSize tm q₁) (stmtSize tm q₂)
  | .goto _ => 1
  | .halt => 1

private def maxStmtSize (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => stmtSize tm (tm.m l))

private lemma stmtSize_le_max (tm : FinTM2) (l : tm.Λ) :
    stmtSize tm (tm.m l) ≤ maxStmtSize tm :=
  Finset.le_sup (f := fun l' : tm.Λ => stmtSize tm (tm.m l')) (Finset.mem_univ l)

/-- All sub-statements reachable from `tm.m l` for some `l : tm.Λ`. -/
private noncomputable def stmtPool (tm : FinTM2) : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  open scoped Classical in
  Finset.univ.biUnion (fun l : tm.Λ => (stmtSubList tm (tm.m l)).toFinset)

private lemma mem_stmtPool_main (tm : FinTM2) (l : tm.Λ) : tm.m l ∈ stmtPool tm := by
  classical
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
    List.mem_toFinset.mpr (self_mem_stmtSubList tm (tm.m l))⟩

private lemma mem_stmtPool_of_sub (tm : FinTM2) {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h1 : q₁ ∈ stmtSubList tm q₂) (h2 : q₂ ∈ stmtPool tm) : q₁ ∈ stmtPool tm := by
  classical
  simp only [stmtPool, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at h2 ⊢
  obtain ⟨l, hl⟩ := h2
  exact ⟨l, stmtSubList_trans tm h1 hl⟩

private lemma mem_stmtPool_pushSyms (tm : FinTM2) {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : q ∈ stmtPool tm) (k : tm.K) :
    pushSyms tm k q ⊆ allSyms tm k := by
  classical
  simp only [stmtPool, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at hq
  obtain ⟨l, hl⟩ := hq
  exact Finset.Subset.trans (pushSyms_subset_of_mem_stmtSubList tm hl k)
    (pushSyms_subset_allSyms tm l k)

private abbrev SymK (tm : FinTM2) (k : tm.K) : Type := {c : tm.Γ k // c ∈ allSyms tm k}
private abbrev Node (tm : FinTM2) : Type := {q : TM2.Stmt tm.Γ tm.Λ tm.σ // q ∈ stmtPool tm}

private def unliftStk (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) :
    ∀ k : tm.K, List (tm.Γ k) :=
  fun k => (S k).map Subtype.val

private lemma unlift_head (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K) :
    (unliftStk tm S k).head? = (S k).head?.map Subtype.val := by
  cases h : S k <;> simp [unliftStk, h]

private lemma unlift_tail (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K) :
    unliftStk tm (Function.update S k (S k).tail) =
      Function.update (unliftStk tm S) k (unliftStk tm S k).tail := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [unliftStk]
  · simp [unliftStk, Function.update_of_ne h]

private lemma unlift_cons (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K)
    (c : SymK tm k) :
    unliftStk tm (Function.update S k (c :: S k)) =
      Function.update (unliftStk tm S) k (c.val :: unliftStk tm S k) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [unliftStk]
  · simp [unliftStk, Function.update_of_ne h]

/-- Wall markers on the single tape. -/
private inductive Wall : Type
  | none
  | left
  | right
deriving DecidableEq

private instance : Fintype Wall where
  elems := {.none, .left, .right}
  complete w := by cases w <;> simp

private abbrev TrackCell (tm : FinTM2) : Type := Wall × (∀ k : tm.K, Option (SymK tm k))
private abbrev Cell (tm : FinTM2) : Type := Fin 3 ⊕ TrackCell tm

private def emptyTrk (tm : FinTM2) : ∀ k : tm.K, Option (SymK tm k) := fun _ => none

private noncomputable def trkUpdate (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    (k : tm.K) (val : Option (SymK tm k)) : ∀ k' : tm.K, Option (SymK tm k') :=
  fun k' => if h : k' = k then h ▸ val else trk k'

@[simp] private lemma trkUpdate_self (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    (k : tm.K) (val : Option (SymK tm k)) :
    trkUpdate tm trk k val k = val := by simp [trkUpdate]

@[simp] private lemma trkUpdate_ne (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    {k k' : tm.K} (h : k' ≠ k) (val : Option (SymK tm k)) :
    trkUpdate tm trk k val k' = trk k' := by simp [trkUpdate, h]

/-- Finite state space of the single-tape simulator. -/
private inductive SimSt (tm : FinTM2) : Type
  | initR
  | initL
  | exec (nd : Node tm) (v : tm.σ)
  | pushExp (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushPutL (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushSeek (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushWrite (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | opSeek (nd : Node tm) (v : tm.σ)
  | ret (next : Node tm) (v : tm.σ)
  | haltSeek
  | haltRet (b : Bool)
  | done (b : Bool)

private noncomputable instance simStFintype (tm : FinTM2) : Fintype (SimSt tm) := by
  classical
  let e : SimSt tm ≃
      (Bool ⊕ Bool ⊕ Fin 3) ⊕
      (Node tm × tm.σ × Fin 3) ⊕
      (Node tm × tm.σ × (Σ k : tm.K, SymK tm k) × Fin 4) :=
    { toFun := fun
        | .done b => .inl (.inl b)
        | .haltRet b => .inl (.inr (.inl b))
        | .initR => .inl (.inr (.inr 0))
        | .initL => .inl (.inr (.inr 1))
        | .haltSeek => .inl (.inr (.inr 2))
        | .exec n v => .inr (.inl (n, v, 0))
        | .opSeek n v => .inr (.inl (n, v, 1))
        | .ret n v => .inr (.inl (n, v, 2))
        | .pushExp n v k c => .inr (.inr (n, v, ⟨k, c⟩, 0))
        | .pushPutL n v k c => .inr (.inr (n, v, ⟨k, c⟩, 1))
        | .pushSeek n v k c => .inr (.inr (n, v, ⟨k, c⟩, 2))
        | .pushWrite n v k c => .inr (.inr (n, v, ⟨k, c⟩, 3))
      invFun := fun
        | .inl (.inl b) => .done b
        | .inl (.inr (.inl b)) => .haltRet b
        | .inl (.inr (.inr ⟨0, _⟩)) => .initR
        | .inl (.inr (.inr ⟨1, _⟩)) => .initL
        | .inl (.inr (.inr ⟨2, _⟩)) => .haltSeek
        | .inr (.inl (n, v, ⟨0, _⟩)) => .exec n v
        | .inr (.inl (n, v, ⟨1, _⟩)) => .opSeek n v
        | .inr (.inl (n, v, ⟨2, _⟩)) => .ret n v
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨0, _⟩)) => .pushExp n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨1, _⟩)) => .pushPutL n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨2, _⟩)) => .pushSeek n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨3, _⟩)) => .pushWrite n v k c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (b | b | ⟨i, hi⟩) | ⟨n, v, ⟨i, hi⟩⟩ | ⟨n, v, ⟨k, c⟩, ⟨i, hi⟩⟩
        · rfl
        · rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def simDelta (tm : FinTM2)
    (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (st : SimSt tm) (cell : Cell tm) : SimSt tm × Cell tm × Fin 3 :=
  match st with
  | .initR =>
    match cell with
    | .inl 1 =>
      let c : SymK tm tm.k₀ := ⟨inA.invFun false, mem_allSyms_of_init tm _⟩
      (.initR, .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some c)), moveR)
    | .inl 2 =>
      let c : SymK tm tm.k₀ := ⟨inA.invFun true, mem_allSyms_of_init tm _⟩
      (.initR, .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some c)), moveR)
    | _ =>
      (.initL, .inr (.right, emptyTrk tm), moveL)
  | .initL =>
    match cell with
    | .inl 0 =>
      (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState,
        .inr (.left, emptyTrk tm), moveS)
    | _ =>
      (.initL, cell, moveL)
  | .exec nd v =>
    match hq : nd.val with
    | .push k f q' =>
      have hc : f v ∈ allSyms tm k :=
        mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      (.pushExp ⟨q', hq'⟩ v k ⟨f v, hc⟩, .inr (.none, emptyTrk tm), moveL)
    | .peek _ _ _ =>
      (.opSeek nd v, cell, moveR)
    | .pop _ _ _ =>
      (.opSeek nd v, cell, moveR)
    | .load f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      (.exec ⟨q', hq'⟩ (f v), cell, moveS)
    | .branch f q₁ q₂ =>
      have h1 : q₁ ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; simp only [stmtSubList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (self_mem_stmtSubList tm q₁))) nd.property
      have h2 : q₂ ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; simp only [stmtSubList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (self_mem_stmtSubList tm q₂))) nd.property
      (.exec (if f v then ⟨q₁, h1⟩ else ⟨q₂, h2⟩) v, cell, moveS)
    | .goto f =>
      let l' := f v
      (.exec ⟨tm.m l', mem_stmtPool_main tm l'⟩ v, cell, moveS)
    | .halt =>
      (.haltSeek, cell, moveR)
  | .pushExp next v k c =>
    (.pushPutL next v k c, .inr (.left, emptyTrk tm), moveR)
  | .pushPutL next v k c =>
    (.pushSeek next v k c, cell, moveR)
  | .pushSeek next v k c =>
    match cell with
    | .inr (.right, _) => (.pushWrite next v k c, cell, moveL)
    | .inr (_, trk) =>
      match trk k with
      | some _ => (.pushWrite next v k c, cell, moveL)
      | none => (.pushSeek next v k c, cell, moveR)
    | .inl _ => (.pushSeek next v k c, cell, moveR)
  | .pushWrite next v k c =>
    match cell with
    | .inr (w, trk) => (.ret next v, .inr (w, trkUpdate tm trk k (some c)), moveL)
    | .inl _ => (.ret next v, cell, moveL)
  | .opSeek nd v =>
    match hq : nd.val with
    | .peek k f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      match cell with
      | .inr (.right, _) => (.ret ⟨q', hq'⟩ (f v none), cell, moveL)
      | .inr (_, trk) =>
        match trk k with
        | some c => (.ret ⟨q', hq'⟩ (f v (some c.val)), cell, moveL)
        | none => (.opSeek nd v, cell, moveR)
      | .inl _ => (.opSeek nd v, cell, moveR)
    | .pop k f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      match cell with
      | .inr (.right, _) => (.ret ⟨q', hq'⟩ (f v none), cell, moveL)
      | .inr (w, trk) =>
        match trk k with
        | some c => (.ret ⟨q', hq'⟩ (f v (some c.val)), .inr (w, trkUpdate tm trk k none), moveL)
        | none => (.opSeek nd v, cell, moveR)
      | .inl _ => (.opSeek nd v, cell, moveR)
    | _ => (.ret nd v, cell, moveL)
  | .ret next v =>
    match cell with
    | .inr (.left, _) => (.exec next v, cell, moveS)
    | _ => (.ret next v, cell, moveL)
  | .haltSeek =>
    match cell with
    | .inr (.right, _) => (.haltRet false, cell, moveL)
    | .inr (_, trk) =>
      match trk tm.k₁ with
      | some c => (.haltRet (outA c.val), cell, moveL)
      | none => (.haltSeek, cell, moveR)
    | .inl _ => (.haltSeek, cell, moveR)
  | .haltRet b =>
    match cell with
    | .inr (.left, _) => (.done b, cell, moveS)
    | _ => (.haltRet b, cell, moveL)
  | .done b => (.done b, cell, moveS)

private def simAcc (tm : FinTM2) : SimSt tm → Bool
  | .done b => b
  | _ => false

private noncomputable def simStep (tm : FinTM2)
    (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (c : SimSt tm × (ℤ → Cell tm) × ℤ) : SimSt tm × (ℤ → Cell tm) × ℤ :=
  let r := simDelta tm inA outA c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private lemma simStep_keep (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (st st' : SimSt tm) (T : ℤ → Cell tm) (pos : ℤ) (c : Cell tm) (mv : Fin 3)
    (ht : T pos = c) (hd : simDelta tm inA outA st c = (st', c, mv)) :
    simStep tm inA outA (st, T, pos) = (st', T, pos + (mv.val : ℤ) - 1) := by
  simp only [simStep, ht, hd, update_eq_of_eq T pos c ht]

private def rawInit (tm : FinTM2) (x : List Bool) : ℤ → Cell tm := fun i =>
  match i with
  | Int.ofNat k => match x[k]? with | some false => .inl 1 | some true => .inl 2 | none => .inl 0
  | Int.negSucc _ => .inl 0

private lemma iter_add {α : Type} (f : α → α) (m k : ℕ) (c : α) :
    f^[m + k] c = f^[k] (f^[m] c) := by
  rw [show m + k = k + m from Nat.add_comm m k]
  exact Function.iterate_add_apply f k m c

/-- Multi-track tape invariant encoding stacks `S` between walls `L < R`. -/
private def TapeInv (tm : FinTM2) (T : ℤ → Cell tm) (L R : ℤ)
    (S : ∀ k : tm.K, List (SymK tm k)) : Prop :=
  L < R ∧
  T L = .inr (.left, emptyTrk tm) ∧
  (∃ trkR, T R = .inr (.right, trkR)) ∧
  (∀ i : ℤ, L < i → i < R → ∃ trk, T i = .inr (.none, trk)) ∧
  (∀ k : tm.K, ∃ pk : ℤ, L < pk ∧ pk + (S k).length ≤ R ∧
    (∀ i : ℤ, L < i → i < R →
      (match T i with | .inr (_, trk) => trk k | .inl _ => none) =
        if pk ≤ i ∧ i < pk + (S k).length then (S k)[(i - pk).toNat]? else none))

private lemma tapeInv_read_none (tm : FinTM2) {T : ℤ → Cell tm} {L R : ℤ}
    {S : ∀ k : tm.K, List (SymK tm k)} (h : TapeInv tm T L R S)
    {i : ℤ} (hiL : L < i) (hiR : i < R) :
    ∃ trk, T i = .inr (.none, trk) :=
  h.2.2.2.1 i hiL hiR

private lemma tapeInv_cell_trk (tm : FinTM2) {T : ℤ → Cell tm} {L R : ℤ}
    {S : ∀ k : tm.K, List (SymK tm k)} (h : TapeInv tm T L R S)
    (k : tm.K) :
    ∃ pk : ℤ, L < pk ∧ pk + (S k).length ≤ R ∧
      (∀ i : ℤ, L < i → i < R →
        (match T i with | .inr (_, trk) => trk k | .inl _ => none) =
          if pk ≤ i ∧ i < pk + (S k).length then (S k)[(i - pk).toNat]? else none) :=
  h.2.2.2.2 k

/-- Walk `ret next v` left across interior `.none`-wall cells until hitting `leftWall` at `L`. -/
private lemma walk_ret (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (next : Node tm) (v : tm.σ) (T : ℤ → Cell tm) (L : ℤ)
    (hL : T L = .inr (.left, emptyTrk tm))
    (_hmid : ∀ i : ℤ, L < i → ∀ pos', i ≤ pos' → True)
    (pos : ℤ) (hposL : L < pos)
    (hnone : ∀ i : ℤ, L < i → i ≤ pos → ∃ trk, T i = .inr (.none, trk)) :
    (simStep tm inA outA)^[(pos - L).toNat + 1] (.ret next v, T, pos) =
      (.exec next v, T, L) := by
  let m := (pos - L).toNat
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, L < p → p - d ≥ L →
      (∀ i : ℤ, L < i → i ≤ p → ∃ trk, T i = .inr (.none, trk)) →
      p = L + d →
      (simStep tm inA outA)^[d] (.ret next v, T, p) = (.ret next v, T, L) := by
    intro d
    induction d with
    | zero => intro p _ _ _ hp; simp at hp; omega
    | succ d ih =>
      intro p hpL _ hn hp
      obtain ⟨trk, htp⟩ := hn p hpL (le_refl p)
      have hs : simStep tm inA outA (.ret next v, T, p) = (.ret next v, T, p - 1) := by
        rw [simStep_keep tm inA outA _ _ T p _ _ htp rfl, add_moveL]
      rw [Function.iterate_succ_apply, hs]
      by_cases hd0 : d = 0
      · subst hd0; simp only [Function.iterate_zero_apply]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · exact ih (p - 1) (by omega) (by omega) (fun i hi1 hi2 => hn i hi1 (by omega)) (by omega)
  have hm := hwalk m pos hposL (by dsimp [m]; omega) hnone (by dsimp [m]; omega)
  rw [iter_add, hm, Function.iterate_one]
  rw [simStep_keep tm inA outA _ _ T L _ _ hL rfl, add_moveS]

/-- Walk `haltRet b` left until hitting `leftWall` at `L`, then transition to `done b`. -/
private lemma walk_haltRet (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (T : ℤ → Cell tm) (L : ℤ)
    (hL : T L = .inr (.left, emptyTrk tm))
    (pos : ℤ) (hposL : L < pos)
    (hnone : ∀ i : ℤ, L < i → i ≤ pos → ∃ trk, T i = .inr (.none, trk)) :
    (simStep tm inA outA)^[(pos - L).toNat + 1] (.haltRet b, T, pos) =
      (.done b, T, L) := by
  let m := (pos - L).toNat
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, L < p →
      (∀ i : ℤ, L < i → i ≤ p → ∃ trk, T i = .inr (.none, trk)) →
      p = L + d →
      (simStep tm inA outA)^[d] (.haltRet b, T, p) = (.haltRet b, T, L) := by
    intro d
    induction d with
    | zero => intro p _ _ hp; simp at hp; omega
    | succ d ih =>
      intro p hpL hn hp
      obtain ⟨trk, htp⟩ := hn p hpL (le_refl p)
      have hs : simStep tm inA outA (.haltRet b, T, p) = (.haltRet b, T, p - 1) := by
        rw [simStep_keep tm inA outA _ _ T p _ _ htp rfl, add_moveL]
      rw [Function.iterate_succ_apply, hs]
      by_cases hd0 : d = 0
      · subst hd0; simp only [Function.iterate_zero_apply]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · exact ih (p - 1) (by omega) (fun i hi1 hi2 => hn i hi1 (by omega)) (by omega)
  have hm := hwalk m pos hposL hnone (by dsimp [m]; omega)
  rw [iter_add, hm, Function.iterate_one]
  rw [simStep_keep tm inA outA _ _ T L _ _ hL rfl, add_moveS]

/-- `done b` loops forever. -/
private lemma done_iter (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (T : ℤ → Cell tm) (pos : ℤ) (t : ℕ) :
    (simStep tm inA outA)^[t] (.done b, T, pos) = (.done b, T, pos) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hs : simStep tm inA outA (.done b, T, pos) = (.done b, T, pos) := by
      rw [simStep_keep tm inA outA _ _ T pos (T pos) _ rfl rfl, add_moveS]
    rw [hs, ih]

/-- Generic right-seek helper for `pushSeek` across empty track-`k` cells. -/
private lemma walk_pushSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
    (T : ℤ → Cell tm) (L R : ℤ) (pos stop : ℤ)
    (_hL : L < pos) (hstop : pos ≤ stop) (hstopR : stop ≤ R)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.pushSeek next v k c, T, pos) =
      (.pushSeek next v k c, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ,
      p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) →
      (simStep tm inA outA)^[d] (.pushSeek next v k c, T, p) = (.pushSeek next v k c, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.pushSeek next v k c, T, p) =
          (.pushSeek next v k c, T, p + 1) := by
        rw [simStep_keep tm inA outA _ (.pushSeek next v k c) T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Generic right-seek helper for `opSeek` across empty track-`k` cells. -/
private lemma walk_opSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K)
    (hkind : (∃ f q', nd.val = .peek k f q') ∨ (∃ f q', nd.val = .pop k f q'))
    (T : ℤ → Cell tm) (pos stop : ℤ)
    (hstop : pos ≤ stop)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.opSeek nd v, T, pos) =
      (.opSeek nd v, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) →
      (simStep tm inA outA)^[d] (.opSeek nd v, T, p) = (.opSeek nd v, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.opSeek nd v, T, p) = (.opSeek nd v, T, p + 1) := by
        obtain ⟨nd_val, hnd⟩ := nd
        rcases hkind with ⟨f, q', hq⟩ | ⟨f, q', hq⟩ <;>
        · dsimp only at hq; subst nd_val
          rw [simStep_keep tm inA outA _ (.opSeek ⟨_, hnd⟩ v) T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Generic right-seek helper for `haltSeek` across empty track-`k₁` cells. -/
private lemma walk_haltSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (T : ℤ → Cell tm) (pos stop : ℤ)
    (hstop : pos ≤ stop)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk tm.k₁ = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.haltSeek, T, pos) =
      (.haltSeek, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk tm.k₁ = none) →
      (simStep tm inA outA)^[d] (.haltSeek, T, p) = (.haltSeek, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.haltSeek, T, p) = (.haltSeek, T, p + 1) := by
        rw [simStep_keep tm inA outA _ .haltSeek T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Simulate `rawInit` phase: takes `2 * n + 2` steps and establishes `TapeInv` at `(-1, n)`. -/
private lemma init_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (x : List Bool) :
    let n := x.length
    let S0 : ∀ k : tm.K, List (SymK tm k) := fun k =>
      if h : k = tm.k₀ then
        h ▸ x.map (fun b => ⟨inA.invFun b, mem_allSyms_of_init tm _⟩)
      else []
    ∃ T,
      (simStep tm inA outA)^[2 * n + 2] (.initR, rawInit tm x, 0) =
        (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState, T, -1) ∧
      TapeInv tm T (-1) n S0 := by
  intro n S0
  let mkCell (b : Bool) : Cell tm :=
    .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some ⟨inA.invFun b, mem_allSyms_of_init tm _⟩))
  let T1 : ℤ → Cell tm := fun i =>
    match i with
    | Int.ofNat k => match x[k]? with | some b => mkCell b | none => .inl 0
    | Int.negSucc _ => .inl 0
  let T2 : ℤ → Cell tm := Function.update T1 n (.inr (.right, emptyTrk tm))
  let T3 : ℤ → Cell tm := Function.update T2 (-1) (.inr (.left, emptyTrk tm))
  -- Build intermediate tape after processing first `d` bits
  let midT (d : ℕ) : ℤ → Cell tm := fun i =>
    match i with
    | Int.ofNat k =>
      if k < d then match x[k]? with | some b => mkCell b | none => .inl 0
      else rawInit tm x i
    | Int.negSucc _ => .inl 0
  have hwalkR : ∀ d ≤ n, (simStep tm inA outA)^[d] (.initR, rawInit tm x, 0) =
      (SimSt.initR, midT d, (d : ℤ)) := by
    intro d hd
    induction d with
    | zero =>
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext i; cases i <;> simp [midT, rawInit]
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hkx : d < x.length := by omega
      have hget : x[d]? = some x[d] := List.getElem?_eq_getElem hkx
      have hcell : midT d d = match x[d] with | false => .inl 1 | true => .inl 2 := by
        change (if d < d then _ else rawInit tm x (Int.ofNat d)) = _
        simp only [lt_irrefl, ↓reduceIte, rawInit, hget]
        cases x[d] <;> rfl
      have hupd : Function.update (midT d) d (mkCell x[d]) = midT (d + 1) := by
        funext i
        by_cases hid : i = (d : ℤ)
        · subst hid
          simp only [Function.update_self]
          change mkCell x[d] = if d < d + 1 then (match x[d]? with | some b => mkCell b | none => .inl 0) else _
          simp [hget]
        · rw [Function.update_of_ne hid]
          cases i with
          | negSucc _ => rfl
          | ofNat k =>
            have hkd : k ≠ d := fun h => hid (by subst h; rfl)
            simp only [midT]
            by_cases h1 : k < d
            · simp [h1, Nat.lt_succ_of_lt h1]
            · have h2 : ¬ k < d + 1 := by omega
              simp [h1, h2]
      cases hxb : x[d] with
      | false =>
        simp only [simStep, simDelta, hcell, hxb, add_moveR]
        refine Prod.ext rfl (Prod.ext ?_ (by push_cast; ring))
        simpa [mkCell, hxb] using hupd
      | true =>
        simp only [simStep, simDelta, hcell, hxb, add_moveR]
        refine Prod.ext rfl (Prod.ext ?_ (by push_cast; ring))
        simpa [mkCell, hxb] using hupd
  have hmidn : midT n = T1 := by
    funext i; cases i with
    | negSucc _ => rfl
    | ofNat k =>
      by_cases hk : k < n
      · simp [midT, T1, hk]
      · simp [midT, T1, hk, rawInit, List.getElem?_eq_none (by omega : x.length ≤ k)]
  have hs_endR : simStep tm inA outA (.initR, T1, n) = (SimSt.initL, T2, (n : ℤ) - 1) := by
    have htn : T1 n = .inl 0 := by
      change (match x[n]? with | some b => mkCell b | none => .inl 0) = .inl 0
      simp [List.getElem?_eq_none (le_refl n)]
    simp only [simStep, simDelta, htn, T2, add_moveL]
  have hT1 : ∀ (m : ℕ) (hm : m < x.length), T1 (m : ℤ) = mkCell (x[m]'hm) := by
    intro m hm
    have hgetm : x[m]? = some (x[m]'hm) := List.getElem?_eq_getElem hm
    change (match x[m]? with | some b => mkCell b | none => .inl 0) = mkCell (x[m]'hm)
    rw [hgetm]
  -- Walk initL from n - 1 down to -1 (n steps)
  have hwalkL : ∀ d ≤ n, (simStep tm inA outA)^[d] (.initL, T2, (n : ℤ) - 1) =
      (.initL, T2, (n : ℤ) - 1 - d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      set p : ℤ := (n : ℤ) - 1 - d
      have hp0 : 0 ≤ p := by omega
      have hpn : p < n := by omega
      have hpn_len : p.toNat < x.length := by omega
      have htp : T2 p = mkCell (x[p.toNat]'hpn_len) := by
        rw [show T2 = Function.update T1 n _ from rfl, Function.update_of_ne (by omega : p ≠ n)]
        have hp_eq : p = (p.toNat : ℤ) := (Int.toNat_of_nonneg hp0).symm
        rw [show T1 p = T1 (p.toNat : ℤ) from congrArg T1 hp_eq]
        exact hT1 p.toNat hpn_len
      rw [simStep_keep tm inA outA _ _ T2 p _ _ htp rfl, add_moveL]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only [p]; omega))
  have hs_endL : simStep tm inA outA (.initL, T2, -1) =
      (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState, T3, -1) := by
    have ht : T2 (-1) = .inl 0 := by
      rw [show T2 = Function.update T1 n _ from rfl, Function.update_of_ne (by omega : (-1 : ℤ) ≠ n)]
      rfl
    simp only [simStep, simDelta, ht, T3, add_moveS]
  refine ⟨T3, ?_, ?_⟩
  · have h1 : (simStep tm inA outA)^[n + 1] (.initR, rawInit tm x, 0) = (.initL, T2, (n : ℤ) - 1) := by
      rw [iter_add, hwalkR n (le_refl n), hmidn, Function.iterate_one, hs_endR]
    have h2 : (simStep tm inA outA)^[(n + 1) + n] (.initR, rawInit tm x, 0) = (.initL, T2, -1) := by
      rw [iter_add, h1, hwalkL n (le_refl n)]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    rw [show 2 * n + 2 = ((n + 1) + n) + 1 by omega, iter_add, h2, Function.iterate_one, hs_endL]
  · refine ⟨by omega, by simp [T3], ⟨emptyTrk tm, by simp [T3, T2]⟩,
      ?_, ?_⟩
    · intro i hi1 hi2
      have hneL : i ≠ -1 := by omega
      have hneR : i ≠ n := by omega
      simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
      cases i with
      | negSucc _ => omega
      | ofNat m =>
        have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
        exact ⟨_, by rw [show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]⟩
    · intro k
      by_cases hk : k = tm.k₀
      · subst hk
        refine ⟨0, by omega, by simp [S0, n], ?_⟩
        intro i hi1 hi2
        have hneL : i ≠ -1 := by omega
        have hneR : i ≠ n := by omega
        simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
        cases i with
        | negSucc _ => omega
        | ofNat m =>
          have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
          have hget : x[m]? = some (x[m]'hm) := List.getElem?_eq_getElem hm
          have hcond : (0 : ℤ) ≤ Int.ofNat m ∧ Int.ofNat m < 0 + (S0 tm.k₀).length := by
            simp [S0, hm]
          rw [if_pos hcond, show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]
          have hto : ((m : ℤ) - 0).toNat = m := by omega
          rw [hto]; simp [mkCell, S0, hget]
      · refine ⟨n, by omega, by simp [S0, hk], ?_⟩
        intro i hi1 hi2
        have hneL : i ≠ -1 := by omega
        have hneR : i ≠ n := by omega
        simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
        cases i with
        | negSucc _ => omega
        | ofNat m =>
          have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
          have hcond : ¬ ((n : ℤ) ≤ Int.ofNat m ∧ Int.ofNat m < n + (S0 k).length) := by
            simp [S0, hk]
          rw [if_neg hcond, show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]
          simp [mkCell, hk, emptyTrk]

/-- Simulate one `push k f q'` atomic step in at most `2 * (R - L) + 5` steps, expanding `L` to `L - 1`. -/
private lemma push_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K) (f : tm.σ → tm.Γ k) (q' : tm.Stmt)
    (hq : nd.val = .push k f q')
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm),
      t ≤ 2 * (R - L).toNat + 5 ∧
      (simStep tm inA outA)^[t] (.exec nd v, T, L) =
        (.exec ⟨q', mem_stmtPool_of_sub tm (by
            rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property⟩ v,
          T', L - 1) ∧
      TapeInv tm T' (L - 1) R (Function.update S k
        (⟨f v, mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)⟩ :: S k)) := by
  have hc_mem : f v ∈ allSyms tm k :=
    mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)
  let c : SymK tm k := ⟨f v, hc_mem⟩
  have hq'_mem : q' ∈ stmtPool tm :=
    mem_stmtPool_of_sub tm (by
      rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
  let next : Node tm := ⟨q', hq'_mem⟩
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks k
  let T1 := Function.update T L (.inr (.none, emptyTrk tm))
  let T2 := Function.update T1 (L - 1) (.inr (.left, emptyTrk tm))
  -- Steps 0 -> 1 -> 2 -> 3: expand left wall to L - 1, land at L in pushSeek
  have hs1 : simStep tm inA outA (.exec nd v, T, L) = (.pushExp next v k c, T1, L - 1) := by
    obtain ⟨nd_val, hnd⟩ := nd
    dsimp only at hq; subst nd_val
    simp only [simStep, simDelta, add_moveL]; rfl
  have hs2 : simStep tm inA outA (.pushExp next v k c, T1, L - 1) =
      (.pushPutL next v k c, T2, L) := by
    simp only [simStep, simDelta, T2, add_moveR]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  have hs3 : simStep tm inA outA (.pushPutL next v k c, T2, L) =
      (.pushSeek next v k c, T2, L + 1) := by
    rw [simStep_keep tm inA outA _ _ T2 L (T2 L) _ rfl rfl, add_moveR]
  -- Pick stop index: pk if (S k).length > 0, else R
  let stop : ℤ := if (S k).length = 0 then R else pk
  have hstop_ge : L + 1 ≤ stop := by
    dsimp only [stop]; split_ifs <;> omega
  have hstop_le : stop ≤ R := by
    dsimp only [stop]; split_ifs <;> omega
  have hT2_mid (i : ℤ) (hi1 : L - 1 < i) (hi2 : i < R) : ∃ trk, T2 i = .inr (.none, trk) := by
    by_cases hiL : i = L
    · subst i; exact ⟨emptyTrk tm, by simp [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1)]⟩
    · have hne1 : i ≠ L - 1 := by omega
      simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
      exact hmid i (by omega) hi2
  have hseek := walk_pushSeek tm inA outA next v k c T2 (L - 1) R (L + 1) stop
    (by omega) hstop_ge hstop_le (fun i hi1 hi2 => by
      have hne1 : i ≠ L - 1 := by omega
      have hneL : i ≠ L := by omega
      obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
      refine ⟨trk, by simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hneL, ht], ?_⟩
      have htk := hpk i (by omega) (by omega)
      rw [ht] at htk; dsimp only at htk
      rw [htk]
      dsimp only [stop] at hi2
      by_cases hsz : (S k).length = 0
      · rw [if_pos hsz] at hi2; split_ifs with hc
        · exfalso; omega
        · rfl
      · rw [if_neg hsz] at hi2; split_ifs with hc
        · exfalso; omega
        · rfl)
  have hs_hit : simStep tm inA outA (.pushSeek next v k c, T2, stop) =
      (.pushWrite next v k c, T2, stop - 1) := by
    dsimp only [stop]
    split_ifs with hz
    · have htR : T2 R = .inr (.right, trkR) := by
        simp only [T2, T1, Function.update_of_ne (by omega : R ≠ L - 1),
          Function.update_of_ne (by omega : R ≠ L), hTR]
      rw [simStep_keep tm inA outA _ _ T2 R _ _ htR rfl, add_moveL]
    · have hpk_lt : pk < R := by omega
      obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
      have ht2 : T2 pk = .inr (.none, trk) := by
        simp only [T2, T1, Function.update_of_ne (by omega : pk ≠ L - 1),
          Function.update_of_ne (by omega : pk ≠ L), ht]
      have htk := hpk pk hpkL hpk_lt
      rw [ht, if_pos ⟨le_refl pk, by omega⟩] at htk; dsimp only at htk
      rw [Int.sub_self, Int.toNat_zero] at htk
      have hpos : 0 < (S k).length := by omega
      rw [List.getElem?_eq_getElem hpos] at htk
      rw [simStep_keep tm inA outA _ (.pushWrite next v k c) T2 pk _ moveL ht2 (by simp only [simDelta, htk]), add_moveL]
  obtain ⟨trkW, htrkW⟩ := hT2_mid (stop - 1) (by omega) (by omega)
  let T3 := Function.update T2 (stop - 1) (.inr (.none, trkUpdate tm trkW k (some c)))
  have hs_write : simStep tm inA outA (.pushWrite next v k c, T2, stop - 1) =
      (.ret next v, T3, stop - 2) := by
    simp only [simStep, simDelta, htrkW, T3, add_moveL]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  -- Return from stop - 2 (note stop - 2 >= L - 1)
  have hT3_L1 : T3 (L - 1) = .inr (.left, emptyTrk tm) := by
    simp only [T3, Function.update_of_ne (by omega : L - 1 ≠ stop - 1), T2, Function.update_self]
  have hT3_mid (i : ℤ) (hi1 : L - 1 < i) (hi2 : i < R) : ∃ trk, T3 i = .inr (.none, trk) := by
    by_cases his : i = stop - 1
    · subst i; exact ⟨trkUpdate tm trkW k (some c), by simp [T3]⟩
    · simp only [T3, Function.update_of_ne his]; exact hT2_mid i hi1 hi2
  -- If stop - 2 = L - 1, ret finishes in 1 step; otherwise walk_ret
  have hret : ∃ tr : ℕ, tr ≤ (stop - L).toNat ∧
      (simStep tm inA outA)^[tr] (.ret next v, T3, stop - 2) = (.exec next v, T3, L - 1) := by
    by_cases hbase : stop - 2 = L - 1
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T3 (L - 1) _ _ hT3_L1 rfl, add_moveS]
    · have hgt : L - 1 < stop - 2 := by omega
      refine ⟨((stop - 2) - (L - 1)).toNat + 1, by omega, ?_⟩
      exact walk_ret tm inA outA next v T3 (L - 1) hT3_L1 (fun _ _ _ _ => trivial)
        (stop - 2) hgt (fun i hi1 hi2 => hT3_mid i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨3 + (stop - (L + 1)).toNat + 1 + 1 + tr, T3, by omega, ?_, ?_⟩
  · have h3 : (simStep tm inA outA)^[3] (.exec nd v, T, L) = (.pushSeek next v k c, T2, L + 1) := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, hs3]
    have h4 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat] (.exec nd v, T, L) =
        (.pushSeek next v k c, T2, stop) := by rw [iter_add, h3, hseek]
    have h5 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat + 1] (.exec nd v, T, L) =
        (.pushWrite next v k c, T2, stop - 1) := by rw [iter_add, h4, Function.iterate_one, hs_hit]
    have h6 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat + 1 + 1] (.exec nd v, T, L) =
        (.ret next v, T3, stop - 2) := by rw [iter_add, h5, Function.iterate_one, hs_write]
    rw [iter_add, h6, hret_eq]
  · refine ⟨by omega, hT3_L1,
      ⟨trkR, by simp only [T3, Function.update_of_ne (by omega : R ≠ stop - 1),
        T2, Function.update_of_ne (by omega : R ≠ L - 1),
        T1, Function.update_of_ne (by omega : R ≠ L), hTR]⟩,
      hT3_mid, ?_⟩
    intro k'
    by_cases hkk : k' = k
    · subst k'
      by_cases hz : (S k).length = 0
      · have hstop_eq : stop = R := by simp [stop, hz]
        have hSnil : S k = [] := List.eq_nil_of_length_eq_zero hz
        refine ⟨R - 1, by omega, by rw [Function.update_self, hSnil]; simp, ?_⟩
        intro i hi1 hi2
        rw [Function.update_self, hSnil]
        by_cases his : i = R - 1
        · subst i
          rw [if_pos ⟨le_refl _, by simp⟩]
          simp [T3, ← hstop_eq, c]
        · have hne_stop : i ≠ stop - 1 := by rw [hstop_eq]; exact his
          rw [if_neg (by simp; omega)]
          simp only [T3, Function.update_of_ne hne_stop]
          by_cases hiL : i = L
          · subst i
            simp [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), emptyTrk]
          · have hne1 : i ≠ L - 1 := by omega
            simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
            rw [hpk i (by omega) hi2, hSnil]; simp
      · have hstop_eq : stop = pk := by simp [stop, hz]
        refine ⟨pk - 1, by omega, by rw [Function.update_self, List.length_cons]; omega, ?_⟩
        intro i hi1 hi2
        rw [Function.update_self, List.length_cons]
        by_cases his : i = pk - 1
        · subst i
          rw [if_pos ⟨le_refl _, by omega⟩]
          simp [T3, ← hstop_eq, c]
        · have hne_stop : i ≠ stop - 1 := by rw [hstop_eq]; exact his
          simp only [T3, Function.update_of_ne hne_stop]
          by_cases hiL : i = L
          · subst i
            simp only [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), Function.update_self, emptyTrk]
            rw [if_neg (by omega)]
          · have hne1 : i ≠ L - 1 := by omega
            simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
            rw [hpk i (by omega) hi2]
            by_cases hcond : pk ≤ i ∧ i < pk + (S k).length
            · rw [if_pos hcond, if_pos ⟨by omega, by omega⟩]
              have hidx : (i - (pk - 1)).toNat = (i - pk).toNat + 1 := by omega
              rw [hidx, List.getElem?_cons_succ]
            · rw [if_neg hcond, if_neg (by omega)]
    · obtain ⟨pk', hpk'L, hpk'R, hpk'⟩ := htrks k'
      refine ⟨pk', by omega, by simpa [Function.update_of_ne hkk] using hpk'R, ?_⟩
      intro i hi1 hi2
      simp only [Function.update_of_ne hkk]
      have hsame : (match T3 i with | .inr (_, trk) => trk k' | .inl _ => none) =
          (match T2 i with | .inr (_, trk) => trk k' | .inl _ => none) := by
        by_cases his : i = stop - 1
        · subst i
          simp only [T3, Function.update_self, htrkW]; rw [trkUpdate_ne tm trkW hkk]
        · simp only [T3, Function.update_of_ne his]
      rw [hsame]
      by_cases hiL : i = L
      · subst i
        simp only [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), Function.update_self, emptyTrk]
        rw [if_neg (by omega)]
      · have hne1 : i ≠ L - 1 := by omega
        simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
        exact hpk' i (by omega) hi2

/-- Simulate one `peek` or `pop` atomic step in at most `2 * (R - L) + 2` steps. -/
private lemma op_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ) (q' : tm.Stmt)
    (isPop : Bool)
    (hq : nd.val = if isPop then .pop k f q' else .peek k f q')
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm),
      t ≤ 2 * (R - L).toNat + 2 ∧
      (simStep tm inA outA)^[t] (.exec nd v, T, L) =
        (.exec ⟨q', mem_stmtPool_of_sub tm (by
            cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
              (rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q'))) nd.property⟩
          (f v ((S k).head?.map Subtype.val)),
          T', L) ∧
      TapeInv tm T' L R (if isPop then Function.update S k (S k).tail else S) := by
  have hq'_mem : q' ∈ stmtPool tm :=
    mem_stmtPool_of_sub tm (by
      cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
        (rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q'))) nd.property
  let next : Node tm := ⟨q', hq'_mem⟩
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks k
  have hkind : (∃ f' q'', nd.val = .peek k f' q'') ∨ (∃ f' q'', nd.val = .pop k f' q'') := by
    cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq
    · exact Or.inl ⟨f, q', hq⟩
    · exact Or.inr ⟨f, q', hq⟩
  have hs0 : simStep tm inA outA (.exec nd v, T, L) = (.opSeek nd v, T, L + 1) := by
    obtain ⟨nd_val, hnd⟩ := nd
    cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
    · subst nd_val
      rw [simStep_keep tm inA outA _ (.opSeek ⟨_, hnd⟩ v) T L (T L) moveR rfl (by simp only [simDelta]), add_moveR]
  let stop : ℤ := if (S k).length = 0 then R else pk
  have hstop_ge : L + 1 ≤ stop := by dsimp only [stop]; split_ifs <;> omega
  have hstop_le : stop ≤ R := by dsimp only [stop]; split_ifs <;> omega
  have hseek := walk_opSeek tm inA outA nd v k hkind T (L + 1) stop hstop_ge (fun i hi1 hi2 => by
    obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
    refine ⟨trk, ht, ?_⟩
    have htk := hpk i (by omega) (by omega)
    rw [ht] at htk
    change trk k = _ at htk
    rw [htk]
    dsimp only [stop] at hi2
    by_cases hsz : (S k).length = 0
    · rw [if_pos hsz] at hi2; split_ifs with hc
      · exfalso; omega
      · rfl
    · rw [if_neg hsz] at hi2; split_ifs with hc
      · exfalso; omega
      · rfl)
  -- Hit at stop!
  have hhit : ∃ T',
      simStep tm inA outA (.opSeek nd v, T, stop) =
        (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) ∧
      TapeInv tm T' L R (if isPop then Function.update S k (S k).tail else S) := by
    by_cases hz : (S k).length = 0
    · have hstop_eq : stop = R := by simp [stop, hz]
      have hhead : (S k).head? = none := by
        cases h : S k <;> simp_all
      refine ⟨T, ?_, ?_⟩
      · rw [hstop_eq, hhead]
        obtain ⟨nd_val, hnd⟩ := nd
        cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;>
        · subst nd_val
          rw [simStep_keep tm inA outA _ (.ret next (f v none)) T R _ moveL hTR (by simp only [simDelta]; rfl), add_moveL]; rfl
      · cases isPop
        · exact ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩
        · have hupd : Function.update S k (S k).tail = S := by
            funext k'; by_cases h : k' = k
            · subst k'; simp; cases hS : S k <;> simp_all
            · simp [Function.update_of_ne h]
          rw [if_pos rfl, hupd]
          exact ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩
    · have hstop_eq : stop = pk := by simp [stop, hz]
      have hpk_lt : pk < R := by omega
      obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
      have hpos : 0 < (S k).length := by omega
      obtain ⟨c, tl, hcons⟩ : ∃ c tl, S k = c :: tl := by
        cases hS : S k with
        | nil => simp [hS] at hpos
        | cons c tl => exact ⟨c, tl, rfl⟩
      have htk := hpk pk hpkL hpk_lt
      rw [ht, if_pos ⟨le_refl pk, by omega⟩] at htk; dsimp only at htk
      rw [Int.sub_self, Int.toNat_zero, hcons, List.getElem?_cons_zero] at htk
      cases isPop
      · refine ⟨T, ?_, ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩⟩
        rw [hstop_eq, hcons]
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        obtain ⟨nd_val, hnd⟩ := nd
        dsimp only at hq; subst nd_val
        rw [simStep_keep tm inA outA _ (.ret next (f v (some c.val))) T pk _ moveL ht
          (by simp only [simDelta, htk]; rfl), add_moveL]
        simp only [List.head?_cons, Option.map_some]
      · let T' := Function.update T pk (.inr (.none, trkUpdate tm trk k none))
        refine ⟨T', ?_, ?_⟩
        · rw [hstop_eq, hcons]
          simp only [↓reduceIte] at hq
          obtain ⟨nd_val, hnd⟩ := nd
          dsimp only at hq; subst nd_val
          simp only [simStep, simDelta, ht, htk, List.head?_cons, Option.map_some, T', add_moveL]; rfl
        · refine ⟨hLR, by simp [T', Function.update_of_ne (by omega : L ≠ pk), hTL],
            ⟨trkR, by simp [T', Function.update_of_ne (by omega : R ≠ pk), hTR]⟩,
            fun i hi1 hi2 => by
              by_cases hip : i = pk
              · subst i; exact ⟨trkUpdate tm trk k none, by simp [T']⟩
              · simp [T', Function.update_of_ne hip]; exact hmid i hi1 hi2,
            fun k' => ?_⟩
          by_cases hkk : k' = k
          · subst k'
            refine ⟨pk + 1, by omega, by rw [if_pos rfl, Function.update_self, hcons, List.tail_cons]; rw [hcons, List.length_cons] at hpkR; omega, ?_⟩
            intro i hi1 hi2
            rw [if_pos rfl, Function.update_self, hcons, List.tail_cons]
            by_cases hip : i = pk
            · subst i
              simp only [T', Function.update_self, trkUpdate_self]
              rw [if_neg (by omega)]
            · simp only [T', Function.update_of_ne hip]
              rw [hpk i hi1 hi2, hcons]
              simp only [List.length_cons]
              by_cases hcond : pk + 1 ≤ i ∧ i < pk + 1 + tl.length
              · rw [if_pos hcond, if_pos ⟨by omega, by omega⟩]
                have hidx : (i - pk).toNat = (i - (pk + 1)).toNat + 1 := by omega
                rw [hidx, List.getElem?_cons_succ]
              · rw [if_neg hcond, if_neg (by omega)]
          · obtain ⟨pk', hpk'L, hpk'R, hpk'⟩ := htrks k'
            refine ⟨pk', hpk'L, by simpa [Function.update_of_ne hkk] using hpk'R, ?_⟩
            intro i hi1 hi2
            rw [if_pos rfl, Function.update_of_ne hkk]
            have hsame : (match T' i with | .inr (_, trk') => trk' k' | .inl _ => none) =
                (match T i with | .inr (_, trk') => trk' k' | .inl _ => none) := by
              by_cases hip : i = pk
              · subst i; simp only [T', Function.update_self, ht]; rw [trkUpdate_ne tm trk hkk]
              · simp only [T', Function.update_of_ne hip]
            rw [hsame]; exact hpk' i hi1 hi2
  obtain ⟨T', hs_hit, hinv'⟩ := hhit
  have hret : ∃ tr : ℕ, tr ≤ (stop - L).toNat ∧
      (simStep tm inA outA)^[tr] (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) =
        (.exec next (f v ((S k).head?.map Subtype.val)), T', L) := by
    by_cases hbase : stop - 1 = L
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T' L _ _ hinv'.2.1 rfl, add_moveS]
    · refine ⟨((stop - 1) - L).toNat + 1, by omega, ?_⟩
      exact walk_ret tm inA outA next _ T' L hinv'.2.1 (fun _ _ _ _ => trivial)
        (stop - 1) (by omega) (fun i hi1 hi2 => hinv'.2.2.2.1 i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨1 + (stop - (L + 1)).toNat + 1 + tr, T', by omega, ?_, hinv'⟩
  have h1 : (simStep tm inA outA)^[1 + (stop - (L + 1)).toNat] (.exec nd v, T, L) =
      (.opSeek nd v, T, stop) := by rw [iter_add, Function.iterate_one, hs0, hseek]
  have h2 : (simStep tm inA outA)^[1 + (stop - (L + 1)).toNat + 1] (.exec nd v, T, L) =
      (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) := by
    rw [iter_add, h1, Function.iterate_one, hs_hit]
  rw [iter_add, h2, hret_eq]

/-- Simulate any full `TM2.Stmt` execution to its next `goto`/`halt` step. -/
private lemma stmt_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (W : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq_mem : q ∈ stmtPool tm) (v : tm.σ)
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k : tm.K, List (SymK tm k))
    (hinv : TapeInv tm T L R S)
    (hW : (R - L).toNat + stmtSize tm q ≤ W) :
    let cfg := TM2.stepAux q v (unliftStk tm S)
    ∃ (t : ℕ) (T' : ℤ → Cell tm) (L' : ℤ) (S' : ∀ k : tm.K, List (SymK tm k)),
      t ≤ stmtSize tm q * (2 * W + 5) ∧
      unliftStk tm S' = cfg.stk ∧
      TapeInv tm T' L' R S' ∧
      (R - L').toNat ≤ (R - L).toNat + stmtSize tm q ∧
      match cfg.l with
      | some l' =>
        (simStep tm inA outA)^[t] (.exec ⟨q, hq_mem⟩ v, T, L) =
          (.exec ⟨tm.m l', mem_stmtPool_main tm l'⟩ cfg.var, T', L')
      | none =>
        (simStep tm inA outA)^[t] (.exec ⟨q, hq_mem⟩ v, T, L) =
          (.haltSeek, T', L' + 1) := by
  induction q generalizing v T L S with
  | push k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      push_spec tm inA outA ⟨.push k f q', hq_mem⟩ v k f q' rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - (L - 1)).toNat + stmtSize tm q' ≤ W := by
      have := hinv.1; simp only [stmtSize] at hW; omega
    let c : SymK tm k := ⟨f v, mem_stmtPool_pushSyms tm hq_mem k (mem_pushSyms_of_push tm k f q' v)⟩
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem v T1 (L - 1) (Function.update S k (c :: S k)) hinv1 hW1
    have hcfg : TM2.stepAux (.push k f q') v (unliftStk tm S) =
        TM2.stepAux q' v (unliftStk tm (Function.update S k (c :: S k))) := by
      rw [TM2.stepAux, unlift_cons]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, ?_, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · have := hinv.1; simp only [stmtSize]; omega
    · rw [hcfg]
      cases hl : (TM2.stepAux q' v (unliftStk tm (Function.update S k (c :: S k)))).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | peek k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      op_spec tm inA outA ⟨.peek k f q', hq_mem⟩ v k f q' false rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    simp only [Bool.false_eq_true, ↓reduceIte] at hinv1
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem (f v ((S k).head?.map Subtype.val)) T1 L S hinv1 hW1
    have hcfg : TM2.stepAux (.peek k f q') v (unliftStk tm S) =
        TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm S) := by
      simp only [TM2.stepAux.eq_2, unlift_head]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · rw [hcfg]
      cases hl : (TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm S)).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | pop k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      op_spec tm inA outA ⟨.pop k f q', hq_mem⟩ v k f q' true rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    simp only [↓reduceIte] at hinv1
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem (f v ((S k).head?.map Subtype.val)) T1 L (Function.update S k (S k).tail) hinv1 hW1
    have hcfg : TM2.stepAux (.pop k f q') v (unliftStk tm S) =
        TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm (Function.update S k (S k).tail)) := by
      simp only [TM2.stepAux.eq_3, unlift_head, unlift_tail]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · rw [hcfg]
      cases hl : (TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm (Function.update S k (S k).tail))).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | load f q' ih =>
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hs1 : simStep tm inA outA (.exec ⟨.load f q', hq_mem⟩ v, T, L) =
        (.exec ⟨q', hq'_mem⟩ (f v), T, L) := by
      rw [simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveS]
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih hq'_mem (f v) T L S hinv hW1
    refine ⟨1 + t2, T2, L2, S2, ?_, hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize]; nlinarith
    · rw [TM2.stepAux]
      cases hl : (TM2.stepAux q' (f v) (unliftStk tm S)).l with
      | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h1_mem : q₁ ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by simp only [stmtSubList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (self_mem_stmtSubList tm q₁))) hq_mem
    have h2_mem : q₂ ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by simp only [stmtSubList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (self_mem_stmtSubList tm q₂))) hq_mem
    cases hb : f v with
    | true =>
      have hs1 : simStep tm inA outA (.exec ⟨.branch f q₁ q₂, hq_mem⟩ v, T, L) =
          (.exec ⟨q₁, h1_mem⟩ v, T, L) := by
        rw [simStep_keep tm inA outA _ (.exec ⟨q₁, h1_mem⟩ v) T L (T L) moveS rfl (by simp only [simDelta, hb, ↓reduceIte]), add_moveS]
      have hW1 : (R - L).toNat + stmtSize tm q₁ ≤ W := by simp only [stmtSize] at hW; omega
      obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih₁ h1_mem v T L S hinv hW1
      have hcfg : TM2.stepAux (.branch f q₁ q₂) v (unliftStk tm S) = TM2.stepAux q₁ v (unliftStk tm S) := by
        simp only [TM2.stepAux.eq_5, hb, Bool.cond_true]
      refine ⟨1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
      · simp only [stmtSize]; have : stmtSize tm q₁ ≤ max (stmtSize tm q₁) (stmtSize tm q₂) := le_max_left _ _; nlinarith
      · rw [hcfg]
        cases hl : (TM2.stepAux q₁ v (unliftStk tm S)).l with
        | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
        | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
    | false =>
      have hs1 : simStep tm inA outA (.exec ⟨.branch f q₁ q₂, hq_mem⟩ v, T, L) =
          (.exec ⟨q₂, h2_mem⟩ v, T, L) := by
        rw [simStep_keep tm inA outA _ (.exec ⟨q₂, h2_mem⟩ v) T L (T L) moveS rfl (by simp only [simDelta, hb, Bool.false_eq_true, ↓reduceIte]), add_moveS]
      have hW1 : (R - L).toNat + stmtSize tm q₂ ≤ W := by simp only [stmtSize] at hW; omega
      obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih₂ h2_mem v T L S hinv hW1
      have hcfg : TM2.stepAux (.branch f q₁ q₂) v (unliftStk tm S) = TM2.stepAux q₂ v (unliftStk tm S) := by
        simp only [TM2.stepAux.eq_5, hb, Bool.cond_false]
      refine ⟨1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
      · simp only [stmtSize]; have : stmtSize tm q₂ ≤ max (stmtSize tm q₁) (stmtSize tm q₂) := le_max_right _ _; nlinarith
      · rw [hcfg]
        cases hl : (TM2.stepAux q₂ v (unliftStk tm S)).l with
        | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
        | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
  | goto f =>
    refine ⟨1, T, L, S, by simp [stmtSize], rfl, hinv, by simp [stmtSize], ?_⟩
    rw [TM2.stepAux, Function.iterate_one, simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveS]
  | halt =>
    refine ⟨1, T, L, S, by simp [stmtSize], rfl, hinv, by simp [stmtSize], ?_⟩
    rw [TM2.stepAux, Function.iterate_one, simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveR]

/-- Final `haltSeek` → `haltRet` → `done` extraction of `(S tm.k₁).head?`. -/
private lemma halt_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k : tm.K, List (SymK tm k))
    (hinv : TapeInv tm T L R S) (b : Bool)
    (hout : (S tm.k₁).head?.map Subtype.val = some (outA.invFun b)) :
    ∃ t ≤ 2 * (R - L).toNat + 2,
      (simStep tm inA outA)^[t] (.haltSeek, T, L + 1) = (.done b, T, L) := by
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks tm.k₁
  have hcons : ∃ c tl, S tm.k₁ = c :: tl ∧ outA c.val = b := by
    cases hS : S tm.k₁ with
    | nil => simp [hS] at hout
    | cons c tl =>
      simp only [hS, List.head?_cons, Option.map_some, Option.some.injEq] at hout
      exact ⟨c, tl, rfl, by rw [hout]; exact outA.right_inv b⟩
  obtain ⟨c, tl, hS, hcb⟩ := hcons
  have hpk_lt : pk < R := by rw [hS] at hpkR; simp at hpkR; omega
  have hseek := walk_haltSeek tm inA outA T (L + 1) pk (by omega) (fun i hi1 hi2 => by
    obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
    refine ⟨trk, ht, ?_⟩
    have htk := hpk i (by omega) (by omega)
    rw [ht] at htk; dsimp only at htk; rw [htk, if_neg (by omega)])
  obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
  have htk := hpk pk hpkL hpk_lt
  rw [ht, if_pos ⟨le_refl pk, by rw [hS]; simp⟩] at htk; dsimp only at htk
  rw [Int.sub_self, Int.toNat_zero, hS, List.getElem?_cons_zero] at htk
  have hs_hit : simStep tm inA outA (.haltSeek, T, pk) = (.haltRet b, T, pk - 1) := by
    rw [simStep_keep tm inA outA _ (.haltRet b) T pk _ moveL ht (by simp only [simDelta, htk, hcb]), add_moveL]
  have hret : ∃ tr ≤ (pk - L).toNat,
      (simStep tm inA outA)^[tr] (.haltRet b, T, pk - 1) = (.done b, T, L) := by
    by_cases hbase : pk - 1 = L
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T L _ _ hTL rfl, add_moveS]
    · refine ⟨((pk - 1) - L).toNat + 1, by omega, ?_⟩
      exact walk_haltRet tm inA outA b T L hTL (pk - 1) (by omega)
        (fun i hi1 hi2 => hmid i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨(pk - (L + 1)).toNat + 1 + tr, by omega, ?_⟩
  rw [iter_add, iter_add, hseek, Function.iterate_one, hs_hit, hret_eq]

/-- Multi-step simulation following `EvalsToInTime tm.step`. -/
private lemma bind_step_none_iter (tm : FinTM2) (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : ℕ) : (flip bind tm.step)^[k + 1] (some ⟨none, v, S⟩) = none := by
  rw [Function.iterate_succ_apply]
  have h1 : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
  rw [h1]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (k : ℕ) (W : ℕ)
    (l : tm.Λ) (v : tm.σ) (T : ℤ → Cell tm) (L R : ℤ)
    (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S)
    (hW : (R - L).toNat + (k + 1) * maxStmtSize tm ≤ W)
    (heval : (flip bind tm.step)^[k] (some ⟨some l, v, unliftStk tm S⟩) =
      some (haltList tm [outA.invFun b])) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm) (L' : ℤ),
      t ≤ (k + 1) * (maxStmtSize tm * (2 * W + 5)) + (2 * W + 2) ∧
      (simStep tm inA outA)^[t] (.exec ⟨tm.m l, mem_stmtPool_main tm l⟩ v, T, L) =
        (.done b, T', L') := by
  induction k generalizing l v T L S with
  | zero =>
    simp only [Function.iterate_zero_apply] at heval
    have hcfg := Option.some.inj heval
    have := congrArg TM2.Cfg.l hcfg
    simp [haltList] at this
  | succ k ih =>
    rw [Function.iterate_succ_apply] at heval
    have hstep1 : flip bind tm.step (some ⟨some l, v, unliftStk tm S⟩) =
        some (TM2.stepAux (tm.m l) v (unliftStk tm S)) := rfl
    rw [hstep1] at heval
    obtain ⟨t1, T1, L1, S1, ht1, hunl1, hinv1, hlen1, hrun1⟩ :=
      stmt_spec tm inA outA W (tm.m l) (mem_stmtPool_main tm l) v T L R S hinv
        (by have h1 := stmtSize_le_max tm l; have h2 : 1 * maxStmtSize tm ≤ (k + 1 + 1) * maxStmtSize tm := Nat.mul_le_mul_right _ (by omega); omega)
    cases hnext : TM2.stepAux (tm.m l) v (unliftStk tm S) with
    | mk lopt v1 stk1 =>
      rw [hnext] at hunl1 hrun1 heval
      cases lopt with
      | none =>
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k' =>
            change (flip bind tm.step)^[k' + 1] (some (⟨none, v1, stk1⟩ : tm.Cfg)) = _ at heval
            rw [bind_step_none_iter] at heval
            exact absurd heval (by simp)
        subst hk0
        change some (⟨none, v1, stk1⟩ : tm.Cfg) = some (haltList tm [outA.invFun b]) at heval
        have heval := Option.some.inj heval
        have hout_eq : (S1 tm.k₁).head?.map Subtype.val = some (outA.invFun b) := by
          have hstk : unliftStk tm S1 tm.k₁ = [outA.invFun b] := by
            rw [hunl1, heval]; simp [haltList]
          rw [← unlift_head, hstk]; rfl
        have hW1 : (R - L1).toNat ≤ W := by
          have := stmtSize_le_max tm l; nlinarith
        obtain ⟨th, hth, hhalt_eq⟩ := halt_spec tm inA outA T1 L1 R S1 hinv1 b hout_eq
        refine ⟨t1 + th, T1, L1, ?_, by rw [iter_add, hrun1, hhalt_eq]⟩
        have hsle : stmtSize tm (tm.m l) ≤ maxStmtSize tm := stmtSize_le_max tm l
        nlinarith
      | some l' =>
        have hW1 : (R - L1).toNat + (k + 1) * maxStmtSize tm ≤ W := by
          have := stmtSize_le_max tm l; nlinarith
        have heval' : (flip bind tm.step)^[k] (some ⟨some l', v1, unliftStk tm S1⟩) =
            some (haltList tm [outA.invFun b]) := by
          rw [hunl1]; exact heval
        obtain ⟨t2, T2, L2, ht2, hrun2⟩ := ih l' v1 T1 L1 S1 hinv1 hW1 heval'
        refine ⟨t1 + t2, T2, L2, ?_, by rw [iter_add, hrun1, hrun2]⟩
        have hsle : stmtSize tm (tm.m l) ≤ maxStmtSize tm := stmtSize_le_max tm l
        nlinarith

/-- Encode `Cell tm` into `Fin (a + 3)` preserving raw symbols `0, 1, 2`. -/
private noncomputable def cellEquiv (tm : FinTM2) [Fintype (TrackCell tm)] :
    Cell tm ≃ Fin (Fintype.card (TrackCell tm) + 3) :=
  let eT : TrackCell tm ≃ Fin (Fintype.card (TrackCell tm)) := Fintype.equivFin (TrackCell tm)
  { toFun := fun
      | .inl i => ⟨i.val, by omega⟩
      | .inr c => ⟨(eT c).val + 3, by omega⟩
    invFun := fun k =>
      if h : k.val < 3 then .inl ⟨k.val, h⟩
      else .inr (eT.symm ⟨k.val - 3, by omega⟩)
    left_inv := fun
      | .inl i => by dsimp only; simp [i.isLt]
      | .inr c => by dsimp only; rw [dif_neg (by omega)]; simp
    right_inv := fun k => by
      dsimp only
      split_ifs with h
      · exact Fin.ext rfl
      · ext; dsimp only; simp only [Equiv.apply_symm_apply]; omega }

/- ### Part 2: Universal `Bool`-alphabet 1-tape TM (`UBTM`) and `Fin (a + 3)` → `UBTM` block compiler -/

private def parseEntry : List Bool → Option (Bool × Bool × Bool × ℕ)
  | w :: d0 :: d1 :: rest =>
    let rec countT : List Bool → Option ℕ
      | [] => none
      | false :: _ => some 0
      | true :: xs => (countT xs).map (· + 1)
    (countT rest).map (fun q => (w, d0, d1, q))
  | _ => none

private def dropEntry : List Bool → List Bool
  | _ :: _ :: _ :: rest =>
    let rec dropT : List Bool → List Bool
      | [] => []
      | false :: xs => xs
      | true :: xs => dropT xs
    dropT rest
  | _ => []

private def lookupEntry : ℕ → List Bool → Option (Bool × Bool × Bool × ℕ)
  | 0, l => parseEntry l
  | k + 1, l => lookupEntry k (dropEntry l)

private def ubtmStep (tbl : List Bool) (cfg : ℕ × List Bool × List Bool) :
    ℕ × List Bool × List Bool :=
  let q := cfg.1
  let left := cfg.2.1
  let right := cfg.2.2
  let sym := right.head?.getD false
  let right' := right.tail
  match lookupEntry (2 * q + cond sym 1 0) tbl with
  | none => cfg
  | some (w, d0, d1, q') =>
    if d0 then (q', left.tail, left.head?.getD false :: w :: right')
    else if d1 then (q', w :: left, right')
    else (q', left, w :: right')

private def ubtmRun (tbl : List Bool) (steps : ℕ) (initRight : List Bool) :
    ℕ × List Bool × List Bool :=
  (ubtmStep tbl)^[steps] (0, [], initRight)

private def encodeEntry (w : Bool) (dir : Fin 3) (nextQ : ℕ) : List Bool :=
  let d0 := decide (dir.val = 0)
  let d1 := decide (dir.val = 2)
  w :: d0 :: d1 :: List.replicate nextQ true ++ [false]

private lemma parseEntry_encode (w : Bool) (dir : Fin 3) (nextQ : ℕ) (rest : List Bool) :
    parseEntry (encodeEntry w dir nextQ ++ rest) =
      some (w, decide (dir.val = 0), decide (dir.val = 2), nextQ) := by
  unfold encodeEntry parseEntry
  simp only [List.cons_append, List.append_assoc, List.singleton_append]
  have hcnt : ∀ n, parseEntry.countT (List.replicate n true ++ false :: rest) = some n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, parseEntry.countT, ih]
  change Option.map _ (parseEntry.countT (List.replicate nextQ true ++ false :: rest)) = _
  rw [hcnt]; rfl

private lemma dropEntry_encode (w : Bool) (dir : Fin 3) (nextQ : ℕ) (rest : List Bool) :
    dropEntry (encodeEntry w dir nextQ ++ rest) = rest := by
  unfold encodeEntry dropEntry
  simp only [List.cons_append, List.append_assoc, List.singleton_append]
  have hdrop : ∀ n, dropEntry.dropT (List.replicate n true ++ false :: rest) = rest := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, dropEntry.dropT, ih]
  exact hdrop nextQ

private def encodeTable (Q : ℕ) (δ : ℕ → Bool → Bool × Fin 3 × ℕ) : List Bool :=
  ((List.range Q).flatMap fun q =>
    let r0 := δ q false
    let r1 := δ q true
    encodeEntry r0.1 r0.2.1 r0.2.2 ++ encodeEntry r1.1 r1.2.1 r1.2.2)

private lemma lookupEntry_encodeTable (Q : ℕ) (δ : ℕ → Bool → Bool × Fin 3 × ℕ)
    (q : ℕ) (hq : q < Q) (b : Bool) :
    lookupEntry (2 * q + cond b 1 0) (encodeTable Q δ) =
      let r := δ q b
      some (r.1, decide (r.2.1.val = 0), decide (r.2.1.val = 2), r.2.2) := by
  have hrec : ∀ (k : ℕ) (xs : List ℕ) (suf : List Bool) (hk : k < xs.length),
      lookupEntry (2 * k + cond b 1 0)
        ((xs.flatMap fun q' =>
          let r0 := δ q' false
          let r1 := δ q' true
          encodeEntry r0.1 r0.2.1 r0.2.2 ++ encodeEntry r1.1 r1.2.1 r1.2.2) ++ suf) =
        let r := δ (xs[k]) b
        some (r.1, decide (r.2.1.val = 0), decide (r.2.1.val = 2), r.2.2) := by
    intro k; induction k with
    | zero =>
      intro xs suf hk
      cases xs with
      | nil => simp at hk
      | cons x xs =>
        simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_zero]
        cases b with
        | false =>
          simpa [lookupEntry] using
            parseEntry_encode (δ x false).1 (δ x false).2.1 (δ x false).2.2 _
        | true =>
          change lookupEntry 1 _ = _
          simp only [lookupEntry, dropEntry_encode]
          simpa using parseEntry_encode (δ x true).1 (δ x true).2.1 (δ x true).2.2 _
    | succ k ih =>
      intro xs suf hk
      cases xs with
      | nil => simp at hk
      | cons x xs =>
        simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
        have h2 : 2 * (k + 1) + cond b 1 0 = (2 * k + cond b 1 0 + 1) + 1 := by omega
        rw [h2, lookupEntry, dropEntry_encode, lookupEntry, dropEntry_encode]
        exact ih xs suf (by simp at hk; omega)
  have h := hrec q (List.range Q) [] (by simp [hq])
  simpa [encodeTable, List.getElem_range] using h

private def encodeInputTape (blkLen : ℕ) : List Bool → List Bool
  | [] => []
  | false :: rest => true :: false :: List.replicate blkLen false ++ encodeInputTape blkLen rest
  | true :: rest => false :: true :: List.replicate blkLen false ++ encodeInputTape blkLen rest

/-- Represent a bi-infinite `Bool` tape `T : ℤ → Bool` centered at `pos : ℤ` by `(left, right)`. -/
private def TapeRep (T : ℤ → Bool) (pos : ℤ) (left right : List Bool) : Prop :=
  (∀ k : ℕ, left[k]?.getD false = T (pos - 1 - k)) ∧
  (∀ k : ℕ, right[k]?.getD false = T (pos + k))

private lemma tapeRep_head {T pos left right} (h : TapeRep T pos left right) :
    right.head?.getD false = T pos := by
  have h0 := h.2 0
  simpa [List.head?_eq_getElem?] using h0

private lemma tapeRep_moveL {T pos left right} (h : TapeRep T pos left right) (w : Bool) :
    TapeRep (Function.update T pos w) (pos - 1) left.tail (left.head?.getD false :: w :: right.tail) := by
  constructor
  · intro k
    have hL := h.1 (k + 1)
    have hneq : pos - 1 - 1 - (k : ℤ) ≠ pos := by omega
    rw [Function.update_of_ne hneq]
    cases hl : left with
    | nil => simp [hl] at hL ⊢; rw [show pos - 1 - 1 - (k : ℤ) = pos - 1 - ((k + 1 : ℕ) : ℤ) by push_cast; omega]; exact hL
    | cons a as =>
      simp only [List.tail_cons]
      simp only [hl, List.getElem?_cons_succ] at hL
      simpa [show pos - 1 - 1 - (k : ℤ) = pos - 1 - ((k + 1 : ℕ) : ℤ) by omega] using hL
  · intro k
    match k with
    | 0 =>
      have h0 := h.1 0
      have hneq : pos - 1 + (0 : ℕ) ≠ pos := by omega
      rw [Function.update_of_ne hneq]
      simpa [List.head?_eq_getElem?] using h0
    | 1 =>
      have heq : pos - 1 + (1 : ℕ) = pos := by omega
      simp [heq]
    | k + 2 =>
      have hR := h.2 (k + 1)
      have hneq : pos - 1 + ((k + 2 : ℕ) : ℤ) ≠ pos := by omega
      rw [Function.update_of_ne hneq]
      simp only [List.getElem?_cons_succ]
      cases hr : right with
      | nil =>
        simp [hr] at hR ⊢
        rw [show pos - 1 + ((k : ℤ) + 2) = pos + ((k : ℤ) + 1) by omega]; exact hR
      | cons a as =>
        simp only [List.tail_cons]
        simp only [hr, List.getElem?_cons_succ] at hR
        rw [show pos - 1 + ((k + 2 : ℕ) : ℤ) = pos + ((k + 1 : ℕ) : ℤ) by push_cast; omega]; exact hR

private lemma tapeRep_moveR {T pos left right} (h : TapeRep T pos left right) (w : Bool) :
    TapeRep (Function.update T pos w) (pos + 1) (w :: left) right.tail := by
  constructor
  · intro k
    match k with
    | 0 =>
      have heq : pos + 1 - 1 - (0 : ℕ) = pos := by omega
      simp [heq]
    | k + 1 =>
      have hL := h.1 k
      have hneq : pos + 1 - 1 - ((k + 1 : ℕ) : ℤ) ≠ pos := by omega
      rw [Function.update_of_ne hneq]
      simp only [List.getElem?_cons_succ]
      rw [show pos + 1 - 1 - ((k + 1 : ℕ) : ℤ) = pos - 1 - (k : ℤ) by push_cast; omega]; exact hL
  · intro k
    have hR := h.2 (k + 1)
    have hneq : pos + 1 + (k : ℤ) ≠ pos := by omega
    rw [Function.update_of_ne hneq]
    cases hr : right with
    | nil =>
      simp [hr] at hR ⊢
      simpa [show pos + 1 + (k : ℤ) = pos + ((k + 1 : ℕ) : ℤ) by omega] using hR
    | cons a as =>
      simp only [List.tail_cons]
      simp only [hr, List.getElem?_cons_succ] at hR
      simpa [show pos + 1 + (k : ℤ) = pos + ((k + 1 : ℕ) : ℤ) by omega] using hR

private lemma tapeRep_moveS {T pos left right} (h : TapeRep T pos left right) (w : Bool) :
    TapeRep (Function.update T pos w) pos left (w :: right.tail) := by
  constructor
  · intro k
    have hneq : pos - 1 - (k : ℤ) ≠ pos := by omega
    rw [Function.update_of_ne hneq]; exact h.1 k
  · intro k
    match k with
    | 0 => simp
    | k + 1 =>
      have hR := h.2 (k + 1)
      have hneq : pos + ((k + 1 : ℕ) : ℤ) ≠ pos := by omega
      rw [Function.update_of_ne hneq]
      simp only [List.getElem?_cons_succ]
      cases hr : right with
      | nil => simp [hr] at hR ⊢; exact hR
      | cons a as => simp only [List.tail_cons]; simp only [hr, List.getElem?_cons_succ] at hR; exact hR

/-- Encode a `Fin (a + 3)` tape `T₁` into a `Bool` tape with 1-hot blocks of width `B = a + 2`:
`0 ↦ all false`, `k + 1 ↦ true at offset k`. -/
private def blockTape (a : ℕ) (T₁ : ℤ → Fin (a + 3)) : ℤ → Bool := fun p =>
  let B : ℤ := (a + 2 : ℕ)
  let cell := p / B
  let off := (p % B).toNat
  decide ((T₁ cell).val = off + 1)

private lemma blockTape_at (a : ℕ) (T₁ : ℤ → Fin (a + 3)) (pos : ℤ) (off : ℕ) (hoff : off < a + 2) :
    blockTape a T₁ (pos * (a + 2 : ℕ) + off) = decide ((T₁ pos).val = off + 1) := by
  dsimp only [blockTape]
  have hdiv : (pos * (a + 2 : ℕ) + (off : ℤ)) / (a + 2 : ℕ) = pos := by
    rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have hmod : (pos * (a + 2 : ℕ) + (off : ℤ)) % (a + 2 : ℕ) = off := by
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hdiv, hmod]; simp

private lemma encodeInputTape_tapeRep (a : ℕ) (x : List Bool) :
    TapeRep (blockTape a (initTape a x)) 0 [] (encodeInputTape a x) := by
  constructor
  · intro k
    simp only [List.getElem?_nil, Option.getD_none]
    dsimp only [blockTape]
    have hneg : (0 - 1 - (k : ℤ)) / (a + 2 : ℕ) < 0 :=
      Int.ediv_neg_of_neg_of_pos (by omega) (by omega)
    rcases Int.eq_negSucc_of_lt_zero hneg with ⟨m, hm⟩
    rw [hm]; simp [initTape]
  · intro k
    have hget : ∀ l : List Bool, ∀ j : ℕ,
        (encodeInputTape a l)[j]?.getD false =
          blockTape a (initTape a l) (j : ℤ) := by
      intro l; induction l with
      | nil =>
        intro j; simp only [encodeInputTape, List.getElem?_nil, Option.getD_none]
        dsimp only [blockTape]
        cases (j : ℤ) / (a + 2 : ℕ) <;> simp [initTape]
      | cons b ls ih =>
        intro j
        by_cases hj : j < a + 2
        · have hdiv0 : (j : ℤ) / (a + 2 : ℕ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          have hmod0 : ((j : ℤ) % (a + 2 : ℕ)).toNat = j := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
          have hblk : blockTape a (initTape a (b :: ls)) (j : ℤ) =
              decide ((if b then 2 else 1) = j + 1) := by
            dsimp only [blockTape]; rw [hdiv0, hmod0]; cases b <;> simp [initTape, Nat.mod_eq_of_lt (by omega : 2 < a + 3)]
          rw [hblk]
          cases b with
          | false =>
            simp only [encodeInputTape, Bool.false_eq_true, ↓reduceIte]
            match j with
            | 0 => simp
            | 1 => simp
            | j + 2 =>
              have hj' : j < a := by omega
              rw [List.getElem?_append_left (by simp; omega)]
              simp [hj']
          | true =>
            simp only [encodeInputTape, ↓reduceIte]
            match j with
            | 0 => simp
            | 1 => simp
            | j + 2 =>
              have hj' : j < a := by omega
              rw [List.getElem?_append_left (by simp; omega)]
              simp [hj']
        · have hjge : a + 2 ≤ j := by omega
          have hsub : (j : ℤ) = ((j - (a + 2) : ℕ) : ℤ) + (a + 2 : ℕ) := by omega
          have hdivS : (j : ℤ) / (a + 2 : ℕ) = ((j - (a + 2) : ℕ) : ℤ) / (a + 2 : ℕ) + 1 := by
            rw [hsub, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
          have hmodS : (j : ℤ) % (a + 2 : ℕ) = ((j - (a + 2) : ℕ) : ℤ) % (a + 2 : ℕ) := by
            rw [hsub, Int.add_emod_right]
          have hblkS : blockTape a (initTape a (b :: ls)) (j : ℤ) =
              blockTape a (initTape a ls) ((j - (a + 2) : ℕ) : ℤ) := by
            dsimp only [blockTape]; rw [hdivS, hmodS]
            have hnn : 0 ≤ ((j - (a + 2) : ℕ) : ℤ) / (a + 2 : ℕ) :=
              Int.ediv_nonneg (by omega) (by omega)
            rcases Int.eq_ofNat_of_zero_le hnn with ⟨m, hm⟩
            rw [hm]
            change decide ((initTape a (b :: ls) (Int.ofNat (m + 1))).val = _) =
              decide ((initTape a ls (Int.ofNat m)).val = _)
            simp [initTape]
          rw [hblkS, ← ih (j - (a + 2))]
          cases b with
          | false =>
            simp only [encodeInputTape]
            rw [show true :: false :: List.replicate a false ++ encodeInputTape a ls =
                  (true :: false :: List.replicate a false) ++ encodeInputTape a ls from rfl,
                List.getElem?_append_right (by simp; omega)]
            simp
          | true =>
            simp only [encodeInputTape]
            rw [show false :: true :: List.replicate a false ++ encodeInputTape a ls =
                  (false :: true :: List.replicate a false) ++ encodeInputTape a ls from rfl,
                List.getElem?_append_right (by simp; omega)]
            simp
    simpa using hget x k

/- ### Part 3: Block compiler `Fin (s + 1), Fin (a + 3)` 1-tape TM → `UBTM` -/

private inductive BSt (s a : ℕ) : Type
  | start
  | accept
  | reject
  | read (q : Fin (s + 1)) (i : Fin (a + 2)) (found : Fin (a + 3))
  | write (q' : Fin (s + 1)) (sym' : Fin (a + 3)) (dir : Fin 3) (i : Fin (a + 1))
  | mvR (q' : Fin (s + 1)) (rem : Fin (a + 1))
  | mvL (q' : Fin (s + 1)) (rem : Fin (a + 1))
  deriving DecidableEq

private noncomputable instance bStFintype (s a : ℕ) : Fintype (BSt s a) := by
  let e : BSt s a ≃
      Unit ⊕ Unit ⊕ Unit ⊕
      (Fin (s + 1) × Fin (a + 2) × Fin (a + 3)) ⊕
      (Fin (s + 1) × Fin (a + 3) × Fin 3 × Fin (a + 1)) ⊕
      (Fin (s + 1) × Fin (a + 1)) ⊕
      (Fin (s + 1) × Fin (a + 1)) := {
    toFun := fun
      | .start => Sum.inl ()
      | .accept => Sum.inr (Sum.inl ())
      | .reject => Sum.inr (Sum.inr (Sum.inl ()))
      | .read q i f => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, i, f))))
      | .write q sy d i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, sy, d, i)))))
      | .mvR q r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r))))))
      | .mvL q r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, r))))))
    invFun := fun
      | Sum.inl () => .start
      | Sum.inr (Sum.inl ()) => .accept
      | Sum.inr (Sum.inr (Sum.inl ())) => .reject
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, i, f)))) => .read q i f
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, sy, d, i))))) => .write q sy d i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r)))))) => .mvR q r
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, r)))))) => .mvL q r
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def bStEnc (s a : ℕ) : BSt s a → ℕ :=
  let other := { x : BSt s a // x ≠ .start ∧ x ≠ .accept ∧ x ≠ .reject }
  let e : other ≃ Fin (Fintype.card other) := Fintype.equivFin other
  fun x =>
    if h0 : x = .start then 0
    else if h1 : x = .accept then 1
    else if h2 : x = .reject then 2
    else (e ⟨x, h0, h1, h2⟩).val + 3

private noncomputable def bStCount (s a : ℕ) : ℕ :=
  Fintype.card { x : BSt s a // x ≠ .start ∧ x ≠ .accept ∧ x ≠ .reject } + 3

private lemma bStEnc_lt (s a : ℕ) (x : BSt s a) : bStEnc s a x < bStCount s a := by
  unfold bStEnc bStCount
  split_ifs <;> omega

private lemma bStEnc_start (s a : ℕ) : bStEnc s a .start = 0 := by simp [bStEnc]
private lemma bStEnc_accept (s a : ℕ) : bStEnc s a .accept = 1 := by simp [bStEnc]
private lemma bStEnc_reject (s a : ℕ) : bStEnc s a .reject = 2 := by simp [bStEnc]

private lemma bStEnc_eq_one_iff (s a : ℕ) (x : BSt s a) : bStEnc s a x = 1 ↔ x = .accept := by
  unfold bStEnc
  split_ifs with h0 h1 h2
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · constructor
    · intro h; omega
    · intro h; exact (h1 h).elim

private noncomputable def bStDec (s a : ℕ) : ℕ → BSt s a :=
  let other := { x : BSt s a // x ≠ .start ∧ x ≠ .accept ∧ x ≠ .reject }
  let e : other ≃ Fin (Fintype.card other) := Fintype.equivFin other
  fun n =>
    if n = 0 then .start
    else if n = 1 then .accept
    else if n = 2 then .reject
    else if h : n - 3 < Fintype.card other then (e.symm ⟨n - 3, h⟩).val
    else .reject

private lemma bStDec_enc (s a : ℕ) (x : BSt s a) : bStDec s a (bStEnc s a x) = x := by
  by_cases h0 : x = .start
  · subst h0; simp [bStEnc, bStDec]
  · by_cases h1 : x = .accept
    · subst h1; simp [bStEnc, bStDec]
    · by_cases h2 : x = .reject
      · subst h2; simp [bStEnc, bStDec]
      · simp [bStEnc, bStDec, h0, h1, h2]

private def bStDelta (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool) :
    BSt s a → Bool → Bool × Fin 3 × BSt s a
  | .start, b =>
      let found' : Fin (a + 3) := if b then ⟨1, by omega⟩ else 0
      (b, moveR, .read 0 ⟨1, by omega⟩ found')
  | .accept, b => (b, moveS, .accept)
  | .reject, b => (b, moveS, .reject)
  | .read q i found, b =>
      let found' : Fin (a + 3) := if b then ⟨i.val + 1, by omega⟩ else found
      if h : i.val + 1 < a + 2 then
        (b, moveR, .read q ⟨i.val + 1, h⟩ found')
      else
        let r := δ q found'
        (decide (r.2.1.val = a + 2), moveL, .write r.1 r.2.1 r.2.2 ⟨a, by omega⟩)
  | .write q' sym' dir i, _ =>
      let w := decide (sym'.val = i.val + 1)
      if h : i.val > 0 then
        (w, moveL, .write q' sym' dir ⟨i.val - 1, by omega⟩)
      else if isAcc q' then (w, moveS, .accept)
      else if isRej q' then (w, moveS, .reject)
      else if dir = moveS then (w, moveS, .read q' ⟨0, by omega⟩ 0)
      else if dir = moveR then (w, moveR, .mvR q' ⟨a, by omega⟩)
      else (w, moveL, .mvL q' ⟨a, by omega⟩)
  | .mvR q' rem, b =>
      if h : rem.val > 0 then (b, moveR, .mvR q' ⟨rem.val - 1, by omega⟩)
      else (b, moveR, .read q' ⟨0, by omega⟩ 0)
  | .mvL q' rem, b =>
      if h : rem.val > 0 then (b, moveL, .mvL q' ⟨rem.val - 1, by omega⟩)
      else (b, moveL, .read q' ⟨0, by omega⟩ 0)

private noncomputable def compileTable (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool) : List Bool :=
  encodeTable (bStCount s a) (fun n b =>
    let r := bStDelta s a δ isAcc isRej (bStDec s a n) b
    (r.1, r.2.1, bStEnc s a r.2.2))

private lemma ubtmStep_compile (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool)
    (st : BSt s a) (T : ℤ → Bool) (pos : ℤ) (left right : List Bool)
    (hrep : TapeRep T pos left right) :
    let r := bStDelta s a δ isAcc isRej st (T pos)
    let cfg' := ubtmStep (compileTable s a δ isAcc isRej) (bStEnc s a st, left, right)
    cfg'.1 = bStEnc s a r.2.2 ∧
    TapeRep (Function.update T pos r.1) (pos + (r.2.1.val : ℤ) - 1) cfg'.2.1 cfg'.2.2 := by
  dsimp only [ubtmStep]
  rw [tapeRep_head hrep]
  have hlk := lookupEntry_encodeTable (bStCount s a)
    (fun n b => let r := bStDelta s a δ isAcc isRej (bStDec s a n) b; (r.1, r.2.1, bStEnc s a r.2.2))
    (bStEnc s a st) (bStEnc_lt s a st) (T pos)
  dsimp only [compileTable]
  rw [hlk, bStDec_enc]
  set r := bStDelta s a δ isAcc isRej st (T pos)
  rcases hdir : r.2.1 with ⟨d, hd⟩
  match d with
  | 0 =>
    simp only [hdir, decide_true, ↓reduceIte, true_and]
    simpa [show pos + (0 : ℤ) - 1 = pos - 1 by omega] using tapeRep_moveL hrep r.1
  | 1 =>
    simp only [hdir, Nat.one_ne_zero, decide_false, Nat.reduceEqDiff, ↓reduceIte, true_and]
    simpa [show pos + (1 : ℤ) - 1 = pos by omega] using tapeRep_moveS hrep r.1
  | 2 =>
    simp only [hdir, Nat.reduceEqDiff, decide_false, decide_true, ↓reduceIte, true_and]
    simpa [show pos + (2 : ℤ) - 1 = pos + 1 by omega] using tapeRep_moveR hrep r.1
  | _ + 3 => omega

/-- Exact block-step simulation: one step of `stepOf s a δ` corresponds to `≤ 3*(a+2)` steps of `ubtmStep`.
Returns also that no intermediate state equals `1` (`.accept`) unless `isAcc q' = true`. -/
private lemma blockSim_oneStep (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool)
    (q : Fin (s + 1)) (T₁ : ℤ → Fin (a + 3)) (pos : ℤ) (left right : List Bool)
    (st0 : BSt s a) (hst0 : st0 = .read q ⟨0, by omega⟩ 0 ∨ (q = 0 ∧ st0 = .start))
    (hrep : TapeRep (blockTape a T₁) (pos * (a + 2 : ℕ)) left right) :
    let r := stepOf s a δ (q, T₁, pos)
    let tbl := compileTable s a δ isAcc isRej
    ∃ d : ℕ, 0 < d ∧ d ≤ 3 * (a + 2) ∧
      (∀ t < d, ((ubtmStep tbl)^[t] (bStEnc s a st0, left, right)).1 ≠ 1) ∧
      let fin := (ubtmStep tbl)^[d] (bStEnc s a st0, left, right)
      if isAcc r.1 then fin.1 = 1
      else if isRej r.1 then fin.1 = 2
      else fin.1 = bStEnc s a (.read r.1 ⟨0, by omega⟩ 0) ∧
           TapeRep (blockTape a r.2.1) (r.2.2 * (a + 2 : ℕ)) fin.2.1 fin.2.2 := by
  let tbl := compileTable s a δ isAcc isRej
  let B : ℕ := a + 2
  have hRead : ∀ (k : ℕ) (hk : k ≤ a + 1) (found : Fin (a + 3)) (l r : List Bool),
      (∀ j < k, (T₁ pos).val = j + 1 → found.val = j + 1) →
      (found.val = 0 ∨ (T₁ pos).val = found.val) →
      TapeRep (blockTape a T₁) (pos * B + k) l r →
      ∃ l' r',
        (∀ t < a + 2 - k, ((ubtmStep tbl)^[t] (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).1 ≠ 1) ∧
        let res := (ubtmStep tbl)^[a + 2 - k] (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)
        let dr := δ q (T₁ pos)
        res = (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨a, by omega⟩), l', r') ∧
        TapeRep (Function.update (blockTape a T₁) (pos * B + (a + 1)) (decide (dr.2.1.val = a + 2)))
          (pos * B + a) l' r' := by
    intro k hk
    -- induction on rem = a + 1 - k
    have hgo : ∀ (rem : ℕ) (k : ℕ) (hkr : k + rem = a + 1) (found : Fin (a + 3)) (l r : List Bool),
        (∀ j < k, (T₁ pos).val = j + 1 → found.val = j + 1) →
        (found.val = 0 ∨ (T₁ pos).val = found.val) →
        TapeRep (blockTape a T₁) (pos * B + k) l r →
        ∃ l' r',
          (∀ t < rem + 1, ((ubtmStep tbl)^[t] (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).1 ≠ 1) ∧
          let res := (ubtmStep tbl)^[rem + 1] (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)
          let dr := δ q (T₁ pos)
          res = (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨a, by omega⟩), l', r') ∧
          TapeRep (Function.update (blockTape a T₁) (pos * B + (a + 1)) (decide (dr.2.1.val = a + 2)))
            (pos * B + a) l' r' := by
      intro rem; induction rem with
      | zero =>
        intro k hkr found l r hprev hcur htr
        have hk_eq : k = a + 1 := by omega
        subst hk_eq
        have hstep := ubtmStep_compile s a δ isAcc isRej (.read q ⟨a + 1, by omega⟩ found) (blockTape a T₁)
          (pos * B + (a + 1 : ℕ)) l r htr
        have hbat := blockTape_at a T₁ pos (a + 1) (by omega)
        have hfound_eq : (if blockTape a T₁ (pos * B + (a + 1 : ℕ)) then (⟨a + 2, by omega⟩ : Fin (a + 3)) else found) = T₁ pos := by
          rw [hbat]; ext
          by_cases hlast : (T₁ pos).val = a + 2
          · simp [hlast]
          · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h0 : (T₁ pos).val = 0
            · rcases hcur with h | h <;> omega
            · have hlt : (T₁ pos).val - 1 < a + 1 := by have := (T₁ pos).isLt; omega
              have := hprev ((T₁ pos).val - 1) hlt (by omega)
              omega
        simp only [bStDelta, show ¬ (a + 1 + 1 < a + 2) by omega, ↓reduceDIte, hfound_eq] at hstep
        refine ⟨(ubtmStep tbl (bStEnc s a (.read q ⟨a + 1, by omega⟩ found), l, r)).2.1,
                (ubtmStep tbl (bStEnc s a (.read q ⟨a + 1, by omega⟩ found), l, r)).2.2, ?_, ?_, ?_⟩
        · intro t ht; have ht0 : t = 0 := by omega
          subst ht0; simp [bStEnc_eq_one_iff]
        · rw [Function.iterate_one]; exact Prod.ext hstep.1 rfl
        · have h2 := hstep.2; simp only [moveL, Fin.val_zero, Nat.cast_zero] at h2; rwa [show pos * (B : ℤ) + ((a + 1 : ℕ) : ℤ) + (0 : ℤ) - 1 = pos * B + a by push_cast; omega] at h2
      | succ rem ih =>
        intro k hkr found l r hprev hcur htr
        have hstep := ubtmStep_compile s a δ isAcc isRej (.read q ⟨k, by omega⟩ found) (blockTape a T₁)
          (pos * B + k) l r htr
        have hbat := blockTape_at a T₁ pos k (by omega)
        have hltB : k + 1 < a + 2 := by omega
        simp only [bStDelta, hltB, ↓reduceDIte] at hstep
        let found' : Fin (a + 3) := if blockTape a T₁ (pos * B + k) then ⟨k + 1, by omega⟩ else found
        have hupd : Function.update (blockTape a T₁) (pos * B + k) (blockTape a T₁ (pos * B + k)) = blockTape a T₁ :=
          Function.update_eq_self _ _
        have htr' : TapeRep (blockTape a T₁) (pos * B + (k + 1 : ℕ))
            (ubtmStep tbl (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).2.1
            (ubtmStep tbl (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).2.2 := by
          rw [hupd] at hstep
          simpa [moveR, show pos * (B : ℤ) + (k : ℤ) + (2 : ℤ) - 1 = pos * B + ((k + 1 : ℕ) : ℤ) by omega] using hstep.2
        have hprev' : ∀ j < k + 1, (T₁ pos).val = j + 1 → found'.val = j + 1 := by
          intro j hj hTj
          by_cases hjk : j = k
          · subst hjk; dsimp only [found', B]; rw [hbat]; simp [hTj]
          · have hlt : j < k := by omega
            have hne : (T₁ pos).val ≠ k + 1 := by omega
            simp only [found', B, hbat, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact hprev j hlt hTj
        have hcur' : found'.val = 0 ∨ (T₁ pos).val = found'.val := by
          dsimp only [found', B]; rw [hbat]
          by_cases hTk : (T₁ pos).val = k + 1
          · right; simp [hTk]
          · simp only [hTk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hcur
        obtain ⟨l', r', hno, hres, htrFin⟩ := ih (k + 1) (by omega) found' _ _ hprev' hcur' htr'
        have hstepEq : ubtmStep tbl (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r) =
            (bStEnc s a (.read q ⟨k + 1, hltB⟩ found'),
             (ubtmStep tbl (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).2.1,
             (ubtmStep tbl (bStEnc s a (.read q ⟨k, by omega⟩ found), l, r)).2.2) :=
          Prod.ext hstep.1 rfl
        refine ⟨l', r', ?_, ?_, htrFin⟩
        · intro t ht; cases t with
          | zero => simp [bStEnc_eq_one_iff]
          | succ t => rw [Function.iterate_succ_apply, hstepEq]; exact hno t (by omega)
        · rw [Function.iterate_succ_apply, hstepEq]; exact hres
    intro found l r hprev hcur htr
    simpa [show a + 1 - k + 1 = a + 2 - k by omega] using hgo (a + 1 - k) k (by omega) found l r hprev hcur htr
  -- Phase 1: reach write ⟨a, _⟩ in a + 2 steps
  have hP1 : ∃ l1 r1,
      (∀ t < a + 2, ((ubtmStep tbl)^[t] (bStEnc s a st0, left, right)).1 ≠ 1) ∧
      let res := (ubtmStep tbl)^[a + 2] (bStEnc s a st0, left, right)
      let dr := δ q (T₁ pos)
      res = (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨a, by omega⟩), l1, r1) ∧
      TapeRep (Function.update (blockTape a T₁) (pos * B + (a + 1)) (decide (dr.2.1.val = a + 2)))
        (pos * B + a) l1 r1 := by
    rcases hst0 with rfl | ⟨rfl, rfl⟩
    · exact hRead 0 (by omega) 0 left right (fun _ h => by omega) (Or.inl rfl) (by simpa [B] using hrep)
    · have hstep0 := ubtmStep_compile s a δ isAcc isRej .start (blockTape a T₁) (pos * B) left right hrep
      have hbat0 := blockTape_at a T₁ pos 0 (by omega)
      simp only [bStDelta] at hstep0
      let f1 : Fin (a + 3) := if blockTape a T₁ (pos * B) then ⟨1, by omega⟩ else 0
      have hupd0 : Function.update (blockTape a T₁) (pos * B) (blockTape a T₁ (pos * B)) = blockTape a T₁ :=
        Function.update_eq_self _ _
      rw [hupd0] at hstep0
      have htr1 : TapeRep (blockTape a T₁) (pos * B + (1 : ℕ))
          (ubtmStep tbl (bStEnc s a .start, left, right)).2.1
          (ubtmStep tbl (bStEnc s a .start, left, right)).2.2 := by
        simpa [moveR, show pos * (B : ℤ) + (2 : ℤ) - 1 = pos * B + (1 : ℕ) by omega] using hstep0.2
      have hprev1 : ∀ j < 1, (T₁ pos).val = j + 1 → f1.val = j + 1 := by
        intro j hj hTj
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [f1, B]; rw [show pos * ((a + 2 : ℕ) : ℤ) = pos * (a + 2 : ℕ) + (0 : ℕ) by omega, hbat0]; simp [hTj]
      have hcur1 : f1.val = 0 ∨ (T₁ pos).val = f1.val := by
        dsimp only [f1, B]; rw [show pos * ((a + 2 : ℕ) : ℤ) = pos * (a + 2 : ℕ) + (0 : ℕ) by omega, hbat0]
        by_cases h1 : (T₁ pos).val = 1 <;> simp [h1]
      obtain ⟨l1, r1, hno, hres, htrFin⟩ := hRead 1 (by omega) f1 _ _ hprev1 hcur1 htr1
      have hstepEq : ubtmStep tbl (bStEnc s a .start, left, right) =
          (bStEnc s a (.read 0 ⟨1, by omega⟩ f1),
           (ubtmStep tbl (bStEnc s a .start, left, right)).2.1,
           (ubtmStep tbl (bStEnc s a .start, left, right)).2.2) := Prod.ext hstep0.1 rfl
      refine ⟨l1, r1, ?_, ?_, htrFin⟩
      · intro t ht; cases t with
        | zero => simp [bStEnc_start]
        | succ t => rw [Function.iterate_succ_apply, hstepEq]; exact hno t (by omega)
      · rw [show a + 2 = (a + 2 - 1) + 1 by omega, Function.iterate_succ_apply, hstepEq]; exact hres
  -- Phase 2: write offsets a down to 0 (a + 1 steps)
  set dr := δ q (T₁ pos)
  let T₁' := Function.update T₁ pos dr.2.1
  have hWrite : ∀ (k : ℕ) (hk : k ≤ a) (Tcur : ℤ → Bool) (l r : List Bool),
      (∀ p : ℤ, (∀ j : ℕ, k < j → j < a + 2 → p ≠ pos * B + j) → Tcur p = blockTape a T₁ p) →
      (∀ j : ℕ, k < j → j < a + 2 → Tcur (pos * B + j) = decide (dr.2.1.val = j + 1)) →
      TapeRep Tcur (pos * B + k) l r →
      ∃ l2 r2,
        (∀ t < k + 1, ((ubtmStep tbl)^[t] (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k, by omega⟩), l, r)).1 ≠ 1) ∧
        let fin := (ubtmStep tbl)^[k + 1] (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k, by omega⟩), l, r)
        if isAcc dr.1 then fin.1 = 1
        else if isRej dr.1 then fin.1 = 2
        else if dr.2.2 = moveS then
          fin = (bStEnc s a (.read dr.1 ⟨0, by omega⟩ 0), l2, r2) ∧ TapeRep (blockTape a T₁') (pos * B) l2 r2
        else if dr.2.2 = moveR then
          fin = (bStEnc s a (.mvR dr.1 ⟨a, by omega⟩), l2, r2) ∧ TapeRep (blockTape a T₁') (pos * B + 1) l2 r2
        else
          fin = (bStEnc s a (.mvL dr.1 ⟨a, by omega⟩), l2, r2) ∧ TapeRep (blockTape a T₁') (pos * B - 1) l2 r2 := by
    intro k; induction k with
    | zero =>
      intro _ Tcur l r hoth hdone htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.write dr.1 dr.2.1 dr.2.2 ⟨0, by omega⟩) Tcur
        (pos * B + (0 : ℕ)) l r htr
      have hTeq : Function.update Tcur (pos * B + (0 : ℕ)) (decide (dr.2.1.val = 1)) = blockTape a T₁' := by
        funext p
        by_cases hcell : p / (B : ℤ) = pos
        · have hoff_lt : (p % (B : ℤ)).toNat < a + 2 := by
            have := Int.emod_lt_of_pos p (by dsimp [B]; omega : (0 : ℤ) < B)
            have := Int.emod_nonneg p (by dsimp [B]; omega : (B : ℤ) ≠ 0)
            dsimp [B] at *; omega
          have hp_eq : p = pos * B + ((p % (B : ℤ)).toNat : ℤ) := by
            have := Int.emod_add_mul_ediv p (B : ℤ)
            have hnn := Int.emod_nonneg p (by dsimp [B]; omega : (B : ℤ) ≠ 0)
            rw [hcell, mul_comm] at this
            omega
          rw [hp_eq, show (B : ℤ) = (a + 2 : ℕ) from rfl, blockTape_at a T₁' pos _ hoff_lt]
          simp only [T₁', Function.update_self]
          dsimp only [B] at hoff_lt
          rcases h0 : (p % (a + 2 : ℕ)).toNat with _ | j
          · simp
          · rw [Function.update_of_ne (by omega)]
            exact hdone (j + 1) (by omega) (by omega)
        · have hne : ∀ j : ℕ, j < a + 2 → p ≠ pos * B + j := by
            intro j hj heq; apply hcell; rw [heq]
            have hBpos : (0 : ℤ) < B := by dsimp [B]; omega
            have hjlt : (j : ℤ) < B := by dsimp [B]; omega
            rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hBpos),
              Int.ediv_eq_zero_of_lt (by omega) hjlt]; omega
          rw [Function.update_of_ne (hne 0 (by omega)), hoth p (fun j _ hj => hne j hj)]
          have hcell' : p / ((a + 2 : ℕ) : ℤ) ≠ pos := hcell
          dsimp only [blockTape]; rw [show T₁' (p / ((a + 2 : ℕ) : ℤ)) = T₁ (p / ((a + 2 : ℕ) : ℤ)) from Function.update_of_ne hcell' _ _]
      refine ⟨(ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨0, by omega⟩), l, r)).2.1,
              (ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨0, by omega⟩), l, r)).2.2, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0; simp [bStEnc_eq_one_iff]
      · dsimp only
        rw [Function.iterate_one]
        simp only [bStDelta, lt_self_iff_false, ↓reduceDIte] at hstep
        split_ifs at hstep ⊢ with hA hR hS hMR
        · dsimp only [tbl]; rw [hstep.1, bStEnc_accept]
        · dsimp only [tbl]; rw [hstep.1, bStEnc_reject]
        · rw [hTeq] at hstep
          exact ⟨Prod.ext hstep.1 rfl, by simpa [moveS] using hstep.2⟩
        · rw [hTeq] at hstep
          exact ⟨Prod.ext hstep.1 rfl, by have h2 := hstep.2; simp only [moveR, Fin.val_two, Nat.cast_ofNat] at h2; rwa [show pos * (B : ℤ) + (0 : ℕ) + (2 : ℤ) - 1 = pos * B + 1 by push_cast; omega] at h2⟩
        · rw [hTeq] at hstep
          exact ⟨Prod.ext hstep.1 rfl, by have h2 := hstep.2; simp only [moveL, Fin.val_zero, Nat.cast_zero] at h2; rwa [show pos * (B : ℤ) + 0 + 0 - 1 = pos * B - 1 by omega] at h2⟩
    | succ k ih =>
      intro hk Tcur l r hoth hdone htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩) Tcur
        (pos * B + (k + 1 : ℕ)) l r htr
      simp only [bStDelta, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hstep
      let Tcur' := Function.update Tcur (pos * B + (k + 1 : ℕ)) (decide (dr.2.1.val = k + 2))
      have htr' : TapeRep Tcur' (pos * B + k)
          (ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩), l, r)).2.1
          (ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩), l, r)).2.2 := by
        have h2 := hstep.2; simp only [moveL, Fin.val_zero, Nat.cast_zero] at h2
        rwa [show pos * (B : ℤ) + ((k + 1 : ℕ) : ℤ) + (0 : ℤ) - 1 = pos * B + k by push_cast; omega] at h2
      have hoth' : ∀ p, (∀ j, k < j → j < a + 2 → p ≠ pos * B + j) → Tcur' p = blockTape a T₁ p := by
        intro p hp
        exact (Function.update_of_ne (hp (k + 1) (by omega) (by omega)) _ _).trans (hoth p (fun j hj1 hj2 => hp j (by omega) hj2))
      have hdone' : ∀ j, k < j → j < a + 2 → Tcur' (pos * B + j) = decide (dr.2.1.val = j + 1) := by
        intro j hj1 hj2
        by_cases hjk : j = k + 1
        · subst hjk; simp [Tcur']
        · exact (Function.update_of_ne (show pos * (B : ℤ) + j ≠ pos * B + (k + 1 : ℕ) by push_cast; omega) _ _).trans (hdone j (by omega) hj2)
      obtain ⟨l2, r2, hno, hfin⟩ := ih (by omega) Tcur' _ _ hoth' hdone' htr'
      have hstepEq : ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩), l, r) =
          (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k, by omega⟩),
           (ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩), l, r)).2.1,
           (ubtmStep tbl (bStEnc s a (.write dr.1 dr.2.1 dr.2.2 ⟨k + 1, by omega⟩), l, r)).2.2) :=
        Prod.ext hstep.1 rfl
      refine ⟨l2, r2, ?_, ?_⟩
      · intro t ht; cases t with
        | zero => simp [bStEnc_eq_one_iff]
        | succ t => rw [Function.iterate_succ_apply, hstepEq]; exact hno t (by omega)
      · rw [Function.iterate_succ_apply, hstepEq]; exact hfin
  -- Phase 3: move right or left by a + 1 steps
  have hMvR : ∀ (rem : ℕ) (hrem : rem ≤ a) (p0 : ℤ) (l r : List Bool),
      TapeRep (blockTape a T₁') p0 l r →
      (∀ t < rem + 1, ((ubtmStep tbl)^[t] (bStEnc s a (.mvR dr.1 ⟨rem, by omega⟩), l, r)).1 ≠ 1) ∧
      let fin := (ubtmStep tbl)^[rem + 1] (bStEnc s a (.mvR dr.1 ⟨rem, by omega⟩), l, r)
      fin.1 = bStEnc s a (.read dr.1 ⟨0, by omega⟩ 0) ∧
      TapeRep (blockTape a T₁') (p0 + rem + 1) fin.2.1 fin.2.2 := by
    intro rem; induction rem with
    | zero =>
      intro _ p0 l r htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.mvR dr.1 ⟨0, by omega⟩) (blockTape a T₁') p0 l r htr
      simp only [bStDelta, lt_self_iff_false, ↓reduceDIte, Function.update_eq_self] at hstep
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · have ht0 : t = 0 := by omega
        subst ht0; simp [bStEnc_eq_one_iff]
      · rw [Function.iterate_one]; exact hstep.1
      · rw [Function.iterate_one]; simpa [moveR, show p0 + (2 : ℤ) - 1 = p0 + (0 : ℕ) + 1 by omega] using hstep.2
    | succ rem ih =>
      intro hrem p0 l r htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.mvR dr.1 ⟨rem + 1, by omega⟩) (blockTape a T₁') p0 l r htr
      simp only [bStDelta, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Function.update_eq_self] at hstep
      have hstepEq : ubtmStep tbl (bStEnc s a (.mvR dr.1 ⟨rem + 1, by omega⟩), l, r) =
          (bStEnc s a (.mvR dr.1 ⟨rem, by omega⟩),
           (ubtmStep tbl (bStEnc s a (.mvR dr.1 ⟨rem + 1, by omega⟩), l, r)).2.1,
           (ubtmStep tbl (bStEnc s a (.mvR dr.1 ⟨rem + 1, by omega⟩), l, r)).2.2) := Prod.ext hstep.1 rfl
      have hrec := ih (by omega) (p0 + 1) _ _ (by simpa [moveR, show p0 + (2 : ℤ) - 1 = p0 + 1 by omega] using hstep.2)
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · cases t with
        | zero => simp [bStEnc_eq_one_iff]
        | succ t => rw [Function.iterate_succ_apply, hstepEq]; exact hrec.1 t (by omega)
      · rw [Function.iterate_succ_apply, hstepEq]; exact hrec.2.1
      · rw [Function.iterate_succ_apply, hstepEq]
        simpa [show p0 + 1 + (rem : ℤ) + 1 = p0 + ((rem + 1 : ℕ) : ℤ) + 1 by omega] using hrec.2.2
  have hMvL : ∀ (rem : ℕ) (hrem : rem ≤ a) (p0 : ℤ) (l r : List Bool),
      TapeRep (blockTape a T₁') p0 l r →
      (∀ t < rem + 1, ((ubtmStep tbl)^[t] (bStEnc s a (.mvL dr.1 ⟨rem, by omega⟩), l, r)).1 ≠ 1) ∧
      let fin := (ubtmStep tbl)^[rem + 1] (bStEnc s a (.mvL dr.1 ⟨rem, by omega⟩), l, r)
      fin.1 = bStEnc s a (.read dr.1 ⟨0, by omega⟩ 0) ∧
      TapeRep (blockTape a T₁') (p0 - rem - 1) fin.2.1 fin.2.2 := by
    intro rem; induction rem with
    | zero =>
      intro _ p0 l r htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.mvL dr.1 ⟨0, by omega⟩) (blockTape a T₁') p0 l r htr
      simp only [bStDelta, lt_self_iff_false, ↓reduceDIte, Function.update_eq_self] at hstep
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · have ht0 : t = 0 := by omega
        subst ht0; simp [bStEnc_eq_one_iff]
      · rw [Function.iterate_one]; exact hstep.1
      · rw [Function.iterate_one]; simpa [moveL, show p0 + (0 : ℤ) - 1 = p0 - (0 : ℕ) - 1 by omega] using hstep.2
    | succ rem ih =>
      intro hrem p0 l r htr
      have hstep := ubtmStep_compile s a δ isAcc isRej (.mvL dr.1 ⟨rem + 1, by omega⟩) (blockTape a T₁') p0 l r htr
      simp only [bStDelta, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Function.update_eq_self] at hstep
      have hstepEq : ubtmStep tbl (bStEnc s a (.mvL dr.1 ⟨rem + 1, by omega⟩), l, r) =
          (bStEnc s a (.mvL dr.1 ⟨rem, by omega⟩),
           (ubtmStep tbl (bStEnc s a (.mvL dr.1 ⟨rem + 1, by omega⟩), l, r)).2.1,
           (ubtmStep tbl (bStEnc s a (.mvL dr.1 ⟨rem + 1, by omega⟩), l, r)).2.2) := Prod.ext hstep.1 rfl
      have hrec := ih (by omega) (p0 - 1) _ _ (by simpa [moveL, show p0 + (0 : ℤ) - 1 = p0 - 1 by omega] using hstep.2)
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · cases t with
        | zero => simp [bStEnc_eq_one_iff]
        | succ t => rw [Function.iterate_succ_apply, hstepEq]; exact hrec.1 t (by omega)
      · rw [Function.iterate_succ_apply, hstepEq]; exact hrec.2.1
      · rw [Function.iterate_succ_apply, hstepEq]
        simpa [show p0 - 1 - (rem : ℤ) - 1 = p0 - ((rem + 1 : ℕ) : ℤ) - 1 by omega] using hrec.2.2
  -- Stitch Phase 1 + Phase 2 + Phase 3
  obtain ⟨l1, r1, hno1, hres1, htr1⟩ := hP1
  obtain ⟨l2, r2, hno2, hfin2⟩ := hWrite a le_rfl
    (Function.update (blockTape a T₁) (pos * B + (a + 1)) (decide (dr.2.1.val = a + 2))) l1 r1
    (fun p hp => Function.update_of_ne (hp (a + 1) (by omega) (by omega)) _ _)
    (fun j hj1 hj2 => by
      have hj : j = a + 1 := by omega
      subst hj; simp) htr1
  have hno12 : ∀ t < (a + 2) + (a + 1), ((ubtmStep tbl)^[t] (bStEnc s a st0, left, right)).1 ≠ 1 := by
    intro t ht
    by_cases h1 : t < a + 2
    · exact hno1 t h1
    · rw [show t = (a + 2) + (t - (a + 2)) by omega, iter_add, hres1]
      exact hno2 (t - (a + 2)) (by omega)
  simp only [stepOf]
  split_ifs at hfin2 with hA hR hS hMR
  · dsimp only [dr] at hA
    refine ⟨(a + 2) + (a + 1), by omega, by omega, hno12, ?_⟩
    simp only [hA, ↓reduceIte]; rw [iter_add, hres1]; exact hfin2
  · dsimp only [dr] at hA hR
    refine ⟨(a + 2) + (a + 1), by omega, by omega, hno12, ?_⟩
    simp only [hA, hR, Bool.false_eq_true, ↓reduceIte]; rw [iter_add, hres1]; exact hfin2
  · dsimp only [dr] at hA hR
    refine ⟨(a + 2) + (a + 1), by omega, by omega, hno12, ?_⟩
    simp only [hA, hR, Bool.false_eq_true, ↓reduceIte]
    rw [iter_add, hres1, hfin2.1]
    exact ⟨rfl, by simpa [dr, hS, moveS, T₁', B] using hfin2.2⟩
  · dsimp only [dr] at hA hR
    have h3 := hMvR a le_rfl (pos * B + 1) l2 r2 hfin2.2
    refine ⟨(a + 2) + (a + 1) + (a + 1), by omega, by omega, ?_, ?_⟩
    · intro t ht
      by_cases h12 : t < (a + 2) + (a + 1)
      · exact hno12 t h12
      · rw [show t = ((a + 2) + (a + 1)) + (t - ((a + 2) + (a + 1))) by omega, iter_add, iter_add, hres1, hfin2.1]
        exact h3.1 _ (by omega)
    · simp only [hA, hR, Bool.false_eq_true, ↓reduceIte]
      rw [iter_add (ubtmStep tbl) ((a + 2) + (a + 1)) (a + 1), iter_add (ubtmStep tbl) (a + 2) (a + 1), hres1, hfin2.1]
      refine ⟨h3.2.1, ?_⟩
      have h3r := h3.2.2; simp only [B, T₁'] at h3r
      simp only [dr, hMR, moveR, Fin.val_two, Nat.cast_ofNat]
      rwa [show pos * ((a + 2 : ℕ) : ℤ) + 1 + a + 1 = (pos + 2 - 1) * (a + 2 : ℕ) by push_cast; ring] at h3r
  · dsimp only [dr] at hA hR
    have hL : dr.2.2 = moveL := by
      rcases hdir : dr.2.2 with ⟨d, hd⟩
      match d with
      | 0 => rfl
      | 1 => exact (hS (Fin.ext (by simp [hdir, moveS]))).elim
      | 2 => exact (hMR (Fin.ext (by simp [hdir, moveR]))).elim
      | _ + 3 => omega
    have h3 := hMvL a le_rfl (pos * B - 1) l2 r2 hfin2.2
    refine ⟨(a + 2) + (a + 1) + (a + 1), by omega, by omega, ?_, ?_⟩
    · intro t ht
      by_cases h12 : t < (a + 2) + (a + 1)
      · exact hno12 t h12
      · rw [show t = ((a + 2) + (a + 1)) + (t - ((a + 2) + (a + 1))) by omega, iter_add, iter_add, hres1, hfin2.1]
        exact h3.1 _ (by omega)
    · simp only [hA, hR, Bool.false_eq_true, ↓reduceIte]
      rw [iter_add (ubtmStep tbl) ((a + 2) + (a + 1)) (a + 1), iter_add (ubtmStep tbl) (a + 2) (a + 1), hres1, hfin2.1]
      refine ⟨h3.2.1, ?_⟩
      have h3r := h3.2.2; simp only [B, T₁'] at h3r
      simp only [dr, hL, moveL, Fin.val_zero, Nat.cast_zero]
      rwa [show pos * ((a + 2 : ℕ) : ℤ) - 1 - a - 1 = (pos + 0 - 1) * (a + 2 : ℕ) by push_cast; ring] at h3r

private lemma ubtm_accept_loop (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool) (t : ℕ) (l r : List Bool) :
    ((ubtmStep (compileTable s a δ isAcc isRej))^[t] (1, l, r)).1 = 1 := by
  induction t generalizing l r with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hlk := lookupEntry_encodeTable (bStCount s a)
      (fun n b => let r := bStDelta s a δ isAcc isRej (bStDec s a n) b; (r.1, r.2.1, bStEnc s a r.2.2))
      1 (by unfold bStCount; omega) (r.head?.getD false)
    have hdec : bStDec s a 1 = .accept := by simp [bStDec]
    have hstep : (ubtmStep (compileTable s a δ isAcc isRej) (1, l, r)).1 = 1 := by
      dsimp only [ubtmStep, compileTable]
      rw [hlk, hdec]; simp [bStDelta, moveS, bStEnc_accept]
    cases hs : ubtmStep (compileTable s a δ isAcc isRej) (1, l, r) with
    | mk q' lr' =>
      rw [hs] at hstep; dsimp only at hstep; subst hstep
      exact ih lr'.1 lr'.2

private lemma ubtm_reject_loop (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool) (t : ℕ) (l r : List Bool) :
    ((ubtmStep (compileTable s a δ isAcc isRej))^[t] (2, l, r)).1 = 2 := by
  induction t generalizing l r with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hlk := lookupEntry_encodeTable (bStCount s a)
      (fun n b => let r := bStDelta s a δ isAcc isRej (bStDec s a n) b; (r.1, r.2.1, bStEnc s a r.2.2))
      2 (by unfold bStCount; omega) (r.head?.getD false)
    have hdec : bStDec s a 2 = .reject := by simp [bStDec]
    have hstep : (ubtmStep (compileTable s a δ isAcc isRej) (2, l, r)).1 = 2 := by
      dsimp only [ubtmStep, compileTable]
      rw [hlk, hdec]; simp [bStDelta, moveS, bStEnc_reject]
    cases hs : ubtmStep (compileTable s a δ isAcc isRej) (2, l, r) with
    | mk q' lr' =>
      rw [hs] at hstep; dsimp only at hstep; subst hstep
      exact ih lr'.1 lr'.2

/- ### Part 4: Universal `NP` language `U`, quadratic-time `FinTM2` verifier `V`, and linear reduction -/

private def V (yp : List Bool × List Bool) : Bool :=
  match undelimit yp.1, undelimit yp.2 with
  | some (pref, x), some (w, clock) =>
    match undelimit pref with
    | some (tbl, rest) =>
      match undelimit rest with
      | some (blk, _pad) =>
        decide (w.length ≤ x.length) &&
          decide ((ubtmRun tbl clock.length (encodeInputTape blk.length (bitEncode (x, w)))).1 = 1)
      | none => false
    | none => false
  | _, _ => false

private noncomputable def pU : Polynomial ℕ := 2 * Polynomial.X + 1 + (Polynomial.X + 1) ^ 3

private noncomputable def U (y : List Bool) : Bool :=
  @decide (∃ π : List Bool, π.length ≤ pU.eval y.length ∧ V (y, π) = true) (Classical.propDecidable _)

section UnivVerifierTM

open Turing.TM2 Turing.TM2.Stmt StateTransition

private def eStep {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

private def eMono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hmn : m ≤ n) : EvalsToInTime f a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

private def eChain {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  eMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl
private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
private lemma bitEncode_list_append (u v : List Bool) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  induction u with | nil => rfl | cons b u ih => simp [bitEncode_list_cons, ih]
private lemma bitEncode_list_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with | nil => rfl | cons b l ih => simp [bitEncode_list_cons, ih]; omega
private lemma bitEncode_bool_def (b : Bool) : bitEncode b = [b] := rfl
private lemma bitEncode_pair_def {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl
private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma undelimit_eq_some_iff : ∀ {z x w : List Bool},
    undelimit z = some (x, w) → z = delimit x ++ w
  | [], _, _, h => by cases h
  | false :: rest, _, _, h => by simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | [true], _, _, h => by cases h
  | true :: b₂ :: rest, _, _, h => by
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨x', w'⟩, hrest, hpair⟩; cases hpair
      simp [delimit, undelimit_eq_some_iff hrest]

/-- 11-stack `Bool` `FinTM2` computing `V (y, π)` in quadratic time `O((N + 1)^2)`.
Stacks (`Fin 11`):
  0: kIn / kOut, 1: sTbl, 2: sBlk, 3: sX, 4: sW, 5: sClk,
  6: sLeft, 7: sRight, 8: sQ, 9: sTblBak, 10: sSkip.
State `σ = Option Bool × Bool × Bool`: `(optBit, fl1, fl2)`. -/
private abbrev Uσ := Option Bool × Bool × Bool
private def uO (v : Uσ) (o : Option Bool) : Uσ := (o, v.2.1, v.2.2)
private def uB (v : Uσ) : Bool := v.1.getD false
private def uS (v : Uσ) : Bool := v.1.isSome
private def uF1 (v : Uσ) : Bool := v.2.1
private def uF2 (v : Uσ) : Bool := v.2.2
private def uSet1 (v : Uσ) (b : Bool) : Uσ := (v.1, b, v.2.2)
private def uSet2 (v : Uσ) (b : Bool) : Uσ := (v.1, v.2.1, b)

private def uReadDel {Λ : Type} (onBit onEnd : TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ) :
    TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ :=
  pop 0 uO (branch uB
    (pop 0 (fun v _ => v) (pop 0 (fun v _ => v)
      (pop 0 uO (pop 0 (fun v _ => v) (pop 0 (fun v _ => v) onBit)))))
    onEnd)

private def uReadRaw {Λ : Type} (onBit onEnd : TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ) :
    TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ :=
  pop 0 uO (branch uS (pop 0 uO (pop 0 (fun v _ => v) onBit)) onEnd)

private def uDrain {Λ : Type} (k : Fin 11) (self next : Λ) :
    TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ :=
  pop k uO (branch uS (goto (fun _ => self)) (goto (fun _ => next)))

private def uMove {Λ : Type} (src dst : Fin 11) (self next : Λ) :
    TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ :=
  pop src uO (branch uS (push dst uB (goto (fun _ => self))) (goto (fun _ => next)))

private def uPopDelPlain {Λ : Type} (src dst : Fin 11) (self next fail : Λ) :
    TM2.Stmt (fun _ : Fin 11 => Bool) Λ Uσ :=
  pop src uO (branch uS
    (branch uB
      (pop src uO (branch uS (push dst uB (goto (fun _ => self))) (goto (fun _ => fail))))
      (goto (fun _ => next)))
    (goto (fun _ => fail)))

private def univProg : Fin 45 → TM2.Stmt (fun _ : Fin 11 => Bool) (Fin 45) Uσ
  -- 0: parsePref from delimit (bitEncode y) into sTblBak (9)
  | ⟨0, _⟩ => uReadDel
      (branch uB
        (uReadDel (push 9 uB (goto (fun _ => ⟨0, by omega⟩))) (goto (fun _ => ⟨33, by omega⟩)))
        (goto (fun _ => ⟨1, by omega⟩)))
      (goto (fun _ => ⟨33, by omega⟩))
  -- 1: parseX from rest of y into sX (3)
  | ⟨1, _⟩ => uReadDel (push 3 uB (goto (fun _ => ⟨1, by omega⟩))) (goto (fun _ => ⟨2, by omega⟩))
  -- 2: revPref: sTblBak (9) → sSkip (10)
  | ⟨2, _⟩ => uMove 9 10 ⟨2, by omega⟩ ⟨3, by omega⟩
  -- 3: parseTbl from sSkip (10) into sTblBak (9)
  | ⟨3, _⟩ => uPopDelPlain 10 9 ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨33, by omega⟩
  -- 4: parseBlk from sSkip (10) into sBlk (2)
  | ⟨4, _⟩ => uPopDelPlain 10 2 ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨33, by omega⟩
  -- 5: drain pad from sSkip (10)
  | ⟨5, _⟩ => uDrain 10 ⟨5, by omega⟩ ⟨6, by omega⟩
  -- 6: revTbl: sTblBak (9) → sTbl (1)
  | ⟨6, _⟩ => uMove 9 1 ⟨6, by omega⟩ ⟨7, by omega⟩
  -- 7: parseW from bitEncode π (stack 0) into sW (4)
  | ⟨7, _⟩ => uReadRaw
      (branch uB
        (uReadRaw (push 4 uB (goto (fun _ => ⟨7, by omega⟩))) (goto (fun _ => ⟨33, by omega⟩)))
        (goto (fun _ => ⟨8, by omega⟩)))
      (goto (fun _ => ⟨33, by omega⟩))
  -- 8: parseClk from rest of π (stack 0) into sClk (5)
  | ⟨8, _⟩ => uReadRaw (push 5 uB (goto (fun _ => ⟨8, by omega⟩))) (goto (fun _ => ⟨9, by omega⟩))
  -- 9: cmpWX: check w.length ≤ x.length, saving popped bits to 10 (w) and 9 (x)
  | ⟨9, _⟩ => pop 4 uO (branch uS
      (push 10 uB (pop 3 uO (branch uS
        (push 9 uB (goto (fun _ => ⟨9, by omega⟩)))
        (goto (fun _ => ⟨33, by omega⟩)))))
      (goto (fun _ => ⟨10, by omega⟩)))
  -- 10: restoreW: 10 → 4
  | ⟨10, _⟩ => uMove 10 4 ⟨10, by omega⟩ ⟨11, by omega⟩
  -- 11: restoreX: 9 → 3
  | ⟨11, _⟩ => uMove 9 3 ⟨11, by omega⟩ ⟨12, by omega⟩
  -- 12: encW: sW (4) → bitEncode w onto sTblBak (9), then push false
  | ⟨12, _⟩ => pop 4 uO (branch uS
      (push 9 (fun _ => false) (push 9 uB (push 9 (fun _ => true) (goto (fun _ => ⟨12, by omega⟩)))))
      (push 9 (fun _ => false) (goto (fun _ => ⟨13, by omega⟩))))
  -- 13: encX: sX (3) → delimit (bitEncode x) onto sTblBak (9)
  | ⟨13, _⟩ => pop 3 uO (branch uS
      (push 9 (fun _ => false) (push 9 (fun _ => true) (push 9 uB
        (push 9 (fun _ => true) (push 9 (fun _ => true) (push 9 (fun _ => true) (goto (fun _ => ⟨13, by omega⟩))))))))
      (goto (fun _ => ⟨14, by omega⟩)))
  -- 14: revPair: sTblBak (9) → sSkip (10)
  | ⟨14, _⟩ => uMove 9 10 ⟨14, by omega⟩ ⟨15, by omega⟩
  -- 15: blkOuter: pop bit b from sSkip (10) into fl1, build (blk.length + 2)-bit block onto sRight (7)
  | ⟨15, _⟩ => pop 10 uO (branch uS
      (load (fun v => uSet1 v (uB v)) (goto (fun _ => ⟨16, by omega⟩)))
      (goto (fun _ => ⟨18, by omega⟩)))
  -- 16: blkZeros: pop sBlk (2) → sTblBak (9), pushing false onto sRight (7); on empty push fl1 then !fl1
  | ⟨16, _⟩ => pop 2 uO (branch uS
      (push 9 uB (push 7 (fun _ => false) (goto (fun _ => ⟨16, by omega⟩))))
      (push 7 uF1 (push 7 (fun v => !uF1 v) (goto (fun _ => ⟨17, by omega⟩)))))
  -- 17: blkRestore: sTblBak (9) → sBlk (2)
  | ⟨17, _⟩ => uMove 9 2 ⟨17, by omega⟩ ⟨15, by omega⟩
  -- 18: drain sBlk (2) (now unused), then enter simLoop (19)
  | ⟨18, _⟩ => uDrain 2 ⟨18, by omega⟩ ⟨19, by omega⟩
  -- 19: simLoop: pop sClk (5); if none → checkAccept (32); else peek sRight (7), push sym to sSkip (10)
  | ⟨19, _⟩ => pop 5 uO (branch uS
      (peek 7 uO (branch uB
        (push 10 (fun _ => true) (goto (fun _ => ⟨20, by omega⟩)))
        (goto (fun _ => ⟨20, by omega⟩))))
      (goto (fun _ => ⟨32, by omega⟩)))
  -- 20: dupQ: pop sQ (8) → 2×true onto sSkip (10) and 1×true onto sTblBak (9)
  | ⟨20, _⟩ => pop 8 uO (branch uS
      (push 10 (fun _ => true) (push 10 (fun _ => true) (push 9 (fun _ => true) (goto (fun _ => ⟨20, by omega⟩)))))
      (goto (fun _ => ⟨21, by omega⟩)))
  -- 21: restoreQ: sTblBak (9) → sQ (8)
  | ⟨21, _⟩ => uMove 9 8 ⟨21, by omega⟩ ⟨22, by omega⟩
  -- 22: skipEntry: pop sSkip (10); if none → readEntry (24); else pop 3 bits of sTbl (1) into sTblBak (9)
  | ⟨22, _⟩ => pop 10 uO (branch uS
      (pop 1 uO (branch uS
        (push 9 uB (pop 1 uO (branch uS
          (push 9 uB (pop 1 uO (branch uS
            (push 9 uB (goto (fun _ => ⟨23, by omega⟩)))
            (goto (fun _ => ⟨29, by omega⟩)))))
          (goto (fun _ => ⟨29, by omega⟩)))))
        (goto (fun _ => ⟨29, by omega⟩))))
      (goto (fun _ => ⟨24, by omega⟩)))
  -- 23: skipUnary: pop sTbl (1) → sTblBak (9) until false (→ 22) or none (→ 29 abort step)
  | ⟨23, _⟩ => pop 1 uO (branch uS
      (push 9 uB (branch uB (goto (fun _ => ⟨23, by omega⟩)) (goto (fun _ => ⟨22, by omega⟩))))
      (goto (fun _ => ⟨29, by omega⟩)))
  -- 24: readEntry: pop w, d0, d1 from sTbl (1) into sTblBak (9) AND sX (3) (so sX = [d1, d0, w])
  | ⟨24, _⟩ => pop 1 uO (branch uS
      (push 9 uB (push 3 uB (pop 1 uO (branch uS
        (push 9 uB (push 3 uB (pop 1 uO (branch uS
          (push 9 uB (push 3 uB (goto (fun _ => ⟨25, by omega⟩))))
          (goto (fun _ => ⟨29, by omega⟩))))))
        (goto (fun _ => ⟨29, by omega⟩))))))
      (goto (fun _ => ⟨29, by omega⟩)))
  -- 25: readUnary: pop sTbl (1) → sTblBak (9); true pushes true to sW (4); false → apply (26); none → abort (29)
  | ⟨25, _⟩ => pop 1 uO (branch uS
      (push 9 uB (branch uB
        (push 4 (fun _ => true) (goto (fun _ => ⟨25, by omega⟩)))
        (goto (fun _ => ⟨26, by omega⟩))))
      (goto (fun _ => ⟨29, by omega⟩)))
  -- 26: clearOldQ: drain sQ (8) → 27
  | ⟨26, _⟩ => uDrain 8 ⟨26, by omega⟩ ⟨27, by omega⟩
  -- 27: setNewQ: move sW (4) → sQ (8) → 28
  | ⟨27, _⟩ => uMove 4 8 ⟨27, by omega⟩ ⟨28, by omega⟩
  -- 28: applyOp: pop d1, d0, w from sX (3), update sLeft (6), sRight (7), then restoreTbl (31)
  | ⟨28, _⟩ =>
      pop 3 uO (load (fun v => uSet2 v (uB v))
        (pop 3 uO (load (fun v => uSet1 v (uB v))
          (pop 3 uO
            (pop 7 (fun v _ => v)
              (branch uF1
                -- d0 = true (moveL): push w to sRight, pop sLeft (default false) to sRight
                (push 7 uB (pop 6 uO (push 7 uB (goto (fun _ => ⟨31, by omega⟩)))))
                (branch uF2
                  -- d1 = true (moveR): push w to sLeft
                  (push 6 uB (goto (fun _ => ⟨31, by omega⟩)))
                  -- stay: push w to sRight
                  (push 7 uB (goto (fun _ => ⟨31, by omega⟩))))))))))
  -- 29: abortStep: drain sSkip (10) → 30 (drain sX (3) and sW (4)) → 31 (restoreTbl)
  | ⟨29, _⟩ => uDrain 10 ⟨29, by omega⟩ ⟨30, by omega⟩
  | ⟨30, _⟩ => uDrain 3 ⟨30, by omega⟩ ⟨44, by omega⟩
  -- 31: restoreTbl: sTblBak (9) → sTbl (1), back to simLoop (19)
  | ⟨31, _⟩ => uMove 9 1 ⟨31, by omega⟩ ⟨19, by omega⟩
  -- 32: checkAccept: sQ.length == 1? Set fl2 := ans, then drain all 11 stacks (34..43)
  | ⟨32, _⟩ => pop 8 uO (branch uS
      (pop 8 uO (branch uS
        (load (fun _ => (none, false, false)) (goto (fun _ => ⟨34, by omega⟩)))
        (load (fun _ => (none, false, true)) (goto (fun _ => ⟨34, by omega⟩)))))
      (load (fun _ => (none, false, false)) (goto (fun _ => ⟨34, by omega⟩))))
  -- 33: drainFail: set fl2 := false, goto 34
  | ⟨33, _⟩ => load (fun _ => (none, false, false)) (goto (fun _ => ⟨34, by omega⟩))
  -- 34..43: drain stacks 0..9, then 43 drains stack 10 and emits [fl2] onto stack 0 and halts
  | ⟨34, _⟩ => uDrain 0 ⟨34, by omega⟩ ⟨35, by omega⟩
  | ⟨35, _⟩ => uDrain 1 ⟨35, by omega⟩ ⟨36, by omega⟩
  | ⟨36, _⟩ => uDrain 2 ⟨36, by omega⟩ ⟨37, by omega⟩
  | ⟨37, _⟩ => uDrain 3 ⟨37, by omega⟩ ⟨38, by omega⟩
  | ⟨38, _⟩ => uDrain 4 ⟨38, by omega⟩ ⟨39, by omega⟩
  | ⟨39, _⟩ => uDrain 5 ⟨39, by omega⟩ ⟨40, by omega⟩
  | ⟨40, _⟩ => uDrain 6 ⟨40, by omega⟩ ⟨41, by omega⟩
  | ⟨41, _⟩ => uDrain 7 ⟨41, by omega⟩ ⟨42, by omega⟩
  | ⟨42, _⟩ => uDrain 8 ⟨42, by omega⟩ ⟨43, by omega⟩
  | ⟨43, _⟩ => pop 9 uO (branch uS (goto (fun _ => ⟨43, by omega⟩))
      (pop 10 uO (branch uS (goto (fun _ => ⟨43, by omega⟩))
        (push 0 uF2 (load (fun _ => (none, false, false)) halt)))))
  -- 44: drain sW (4) during abortStep → restoreTbl (31)
  | ⟨44, _⟩ => uDrain 4 ⟨44, by omega⟩ ⟨31, by omega⟩
  | ⟨_ + 45, h⟩ => absurd h (by omega)

private abbrev univM : FinTM2 where
  K := Fin 11; k₀ := 0; k₁ := 0; Γ _ := Bool; Λ := Fin 45; main := ⟨0, by omega⟩
  σ := Uσ; initialState := (none, false, false); m := univProg

end UnivVerifierTM

section UnivVerifierProof

open Turing.TM2 Turing.TM2.Stmt StateTransition

private def eCast {σ : Type*} {f : σ → Option σ} {a : σ} {b b' : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hb : b = b') (hmn : m ≤ n) : EvalsToInTime f a b' n :=
  hb ▸ eMono h hmn

private lemma isPolyTime_of_nonempty {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (tm : FinTM2) (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool) (T : Polynomial ℕ)
    (h : ∀ x, Nonempty (TM2OutputsInTime tm ((bitEncode x).map e₁.symm)
      (some ((bitEncode (f x)).map e₂.symm)) (T.eval (bitEncode x).length))) :
    IsPolyTime f :=
  ⟨⟨⟨tm, e₁, e₂⟩, T, fun x => Classical.choice (h x)⟩⟩

private def uInitStk (s : List Bool) : ∀ _ : Fin 11, List Bool := Function.update (fun _ => []) 0 s

private lemma univ_initList (s : List Bool) :
    initList univM s = ⟨some ⟨0, by omega⟩, (none, false, false), uInitStk s⟩ := by
  cases h : initList univM s with
  | mk l v stk =>
    simp only [initList, univM] at h ⊢; cases h; congr 1
    funext k; by_cases hk : k = 0 <;> simp [uInitStk, hk]

private lemma univ_haltList (s : List Bool) :
    haltList univM s = ⟨none, (none, false, false), uInitStk s⟩ := by
  cases h : haltList univM s with
  | mk l v stk =>
    simp only [haltList, univM] at h ⊢; cases h; congr 1
    funext k; by_cases hk : k = 0 <;> simp [uInitStk, hk]

private lemma sum_fin11 (f : Fin 11 → ℕ) :
    ∑ k : Fin 11, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp; omega

private def runUDrain (k : Fin 11) (self next : Fin 45)
    (hprog : univProg self = uDrain k self next) (v : Uσ) (S : ∀ _ : Fin 11, List Bool) :
    EvalsToInTime univM.step ⟨some self, v, S⟩
      (some ⟨some next, uO v none, Function.update S k []⟩) ((S k).length + 1) := by
  have hrec : ∀ s v S, S k = s →
      EvalsToInTime univM.step ⟨some self, v, S⟩
        (some ⟨some next, uO v none, Function.update S k []⟩) (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro v S hSk
      exact eStep (by simp [FinTM2.step, TM2.step, univM, hprog, uDrain, hSk, uO, uS]; rfl)
    | cons b ss ih =>
      intro v S hSk
      have hs : univM.step ⟨some self, v, S⟩ = some ⟨some self, uO v (some b), Function.update S k ss⟩ := by
        simp [FinTM2.step, TM2.step, univM, hprog, uDrain, hSk, uO, uS]; rfl
      exact eCast (eChain (eStep hs) (ih (uO v (some b)) _ (by simp)))
        (by simp [Function.update_idem, uO]) (by simp; omega)
  exact hrec (S k) v S rfl

private lemma sum_fin11_update (f : ∀ _ : Fin 11, List Bool) (i : Fin 11) (val : List Bool) :
    (∑ k : Fin 11, (Function.update f i val k).length) + (f i).length =
      (∑ k : Fin 11, (f k).length) + val.length := by
  rw [sum_fin11, sum_fin11]; fin_cases i <;> simp <;> omega

private def runUMove (src dst : Fin 11) (hne : src ≠ dst) (self next : Fin 45)
    (hprog : univProg self = uMove src dst self next) (v : Uσ) (S : ∀ _ : Fin 11, List Bool) :
    EvalsToInTime univM.step ⟨some self, v, S⟩
      (some ⟨some next, uO v none, Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩)
      ((S src).length + 1) := by
  have hrec : ∀ s v S, S src = s →
      EvalsToInTime univM.step ⟨some self, v, S⟩
        (some ⟨some next, uO v none, Function.update (Function.update S src []) dst (s.reverse ++ S dst)⟩)
        (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro v S hSk
      have hu : Function.update (Function.update S src []) dst ([] ++ S dst) = Function.update S src [] := by
        funext j; by_cases hj : j = dst
        · subst hj; simp [hne.symm]
        · simp [hj]
      rw [List.reverse_nil, hu]
      exact eStep (by simp [FinTM2.step, TM2.step, univM, hprog, uMove, hSk, uO, uS]; rfl)
    | cons b ss ih =>
      intro v S hSk
      let S1 := Function.update (Function.update S src ss) dst (b :: S dst)
      have hs : univM.step ⟨some self, v, S⟩ = some ⟨some self, uO v (some b), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, hprog, uMove, hSk, uO, uS, uB, S1, hne.symm]; rfl
      have hr := ih (uO v (some b)) S1 (by simp [S1, hne])
      have hu : Function.update (Function.update S1 src []) dst (ss.reverse ++ S1 dst) =
          Function.update (Function.update S src []) dst ((b :: ss).reverse ++ S dst) := by
        funext j; by_cases hjd : j = dst
        · subst hjd; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases hjs : j = src
          · subst hjs; simp [S1, hjd]
          · simp [S1, hjd, hjs]
      exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)
  exact hrec (S src) v S rfl

private def runDrainAll (ans : Bool) (S : ∀ _ : Fin 11, List Bool) :
    EvalsToInTime univM.step ⟨some ⟨34, by omega⟩, (none, false, ans), S⟩
      (some (haltList univM [ans]))
      ((∑ k : Fin 11, (S k).length) + 12) := by
  let v0 : Uσ := (none, false, ans)
  have hv0 : uO v0 none = v0 := rfl
  let S1 := Function.update S 0 []
  let S2 := Function.update S1 1 []
  let S3 := Function.update S2 2 []
  let S4 := Function.update S3 3 []
  let S5 := Function.update S4 4 []
  let S6 := Function.update S5 5 []
  let S7 := Function.update S6 6 []
  let S8 := Function.update S7 7 []
  have d0 := runUDrain 0 ⟨34, by omega⟩ ⟨35, by omega⟩ rfl v0 S; rw [hv0] at d0
  have d1 := runUDrain 1 ⟨35, by omega⟩ ⟨36, by omega⟩ rfl v0 S1; rw [hv0] at d1
  have d2 := runUDrain 2 ⟨36, by omega⟩ ⟨37, by omega⟩ rfl v0 S2; rw [hv0] at d2
  have d3 := runUDrain 3 ⟨37, by omega⟩ ⟨38, by omega⟩ rfl v0 S3; rw [hv0] at d3
  have d4 := runUDrain 4 ⟨38, by omega⟩ ⟨39, by omega⟩ rfl v0 S4; rw [hv0] at d4
  have d5 := runUDrain 5 ⟨39, by omega⟩ ⟨40, by omega⟩ rfl v0 S5; rw [hv0] at d5
  have d6 := runUDrain 6 ⟨40, by omega⟩ ⟨41, by omega⟩ rfl v0 S6; rw [hv0] at d6
  have d7 := runUDrain 7 ⟨41, by omega⟩ ⟨42, by omega⟩ rfl v0 S7; rw [hv0] at d7
  have d8 := runUDrain 8 ⟨42, by omega⟩ ⟨43, by omega⟩ rfl v0 S8; rw [hv0] at d8
  let S9 : ∀ _ : Fin 11, List Bool := fun k => if k = 9 then S 9 else if k = 10 then S 10 else []
  have hS9 : Function.update S8 8 [] = S9 := by
    funext k; fin_cases k <;> simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have d910 : ∀ (s9 s10 : List Bool) (v : Uσ), v.2.2 = ans →
      EvalsToInTime univM.step
        ⟨some ⟨43, by omega⟩, v, fun k => if k = 9 then s9 else if k = 10 then s10 else []⟩
        (some (haltList univM [ans])) (s9.length + s10.length + 1) := by
    intro s9; induction s9 with
    | nil =>
      intro s10; induction s10 with
      | nil =>
        intro v hv
        rw [univ_haltList]
        have hs : univM.step ⟨some ⟨43, by omega⟩, v, fun k => if k = 9 then [] else if k = 10 then [] else []⟩ =
            some ⟨none, (none, false, false), uInitStk [ans]⟩ := by
          simp [FinTM2.step, TM2.step, univM, univProg, uO, uS, uF2, hv]; rfl
        exact eStep hs
      | cons b s10 ih =>
        intro v hv
        have hs : univM.step ⟨some ⟨43, by omega⟩, v, fun k => if k = 9 then [] else if k = 10 then b :: s10 else []⟩ =
            some ⟨some ⟨43, by omega⟩, uO (uO v none) (some b), fun k => if k = 9 then [] else if k = 10 then s10 else []⟩ := by
          simp [FinTM2.step, TM2.step, univM, univProg, uO, uS]
          congr 2; funext k; fin_cases k <;> simp
        exact eMono (eChain (eStep hs) (ih _ (by simp [uO, hv]))) (by simp; omega)
    | cons b s9 ih =>
      intro s10 v hv
      have hs : univM.step ⟨some ⟨43, by omega⟩, v, fun k => if k = 9 then b :: s9 else if k = 10 then s10 else []⟩ =
          some ⟨some ⟨43, by omega⟩, uO v (some b), fun k => if k = 9 then s9 else if k = 10 then s10 else []⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, uO, uS]
        congr 2; funext k; fin_cases k <;> simp
      exact eMono (eChain (eStep hs) (ih s10 _ (by simp [uO, hv]))) (by simp; omega)
  have hchain := eChain d0 (eChain d1 (eChain d2 (eChain d3 (eChain d4 (eChain d5 (eChain d6 (eChain d7 d8)))))))
  rw [hS9] at hchain
  have hall := eChain hchain (d910 (S 9) (S 10) v0 rfl)
  refine eMono hall ?_
  rw [sum_fin11]
  simp only [S1, S2, S3, S4, S5, S6, S7, S8, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  omega

private def runDrainFail (v : Uσ) (S : ∀ _ : Fin 11, List Bool) :
    EvalsToInTime univM.step ⟨some ⟨33, by omega⟩, v, S⟩
      (some (haltList univM [false]))
      ((∑ k : Fin 11, (S k).length) + 13) := by
  have hs : univM.step ⟨some ⟨33, by omega⟩, v, S⟩ = some ⟨some ⟨34, by omega⟩, (none, false, false), S⟩ := by
    simp [FinTM2.step, TM2.step, univM, univProg]; rfl
  exact eMono (eChain (eStep hs) (runDrainAll false S)) (by omega)

/- ### Parsing phases (states 0..11) -/

private lemma runParsePrefNone (v : Uσ) (y suf : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = delimit (bitEncode y) ++ suf) (hy : undelimit y = none) :
    ∃ v' S', (∑ k : Fin 11, (S' k).length) ≤ (∑ k : Fin 11, (S k).length) + y.length ∧
      Nonempty (EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, v, S⟩
        (some ⟨some ⟨33, by omega⟩, v', S'⟩) (y.length + 1)) := by
  match y with
  | [] =>
    refine ⟨uO v (some false), Function.update S 0 suf, ?_, ⟨eStep ?_⟩⟩
    · rw [sum_fin11, sum_fin11]; simp [h0, delimit_bitEncode_nil]
    · simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit_bitEncode_nil, uO, uB]; rfl
  | false :: _ => simp [undelimit] at hy
  | [true] =>
    refine ⟨uO v (some false), Function.update S 0 suf, ?_, ⟨eMono (eStep ?_) (by simp)⟩⟩
    · rw [sum_fin11, sum_fin11]; simp [h0, delimit_bitEncode_cons, delimit_bitEncode_nil]; omega
    · simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit_bitEncode_cons, delimit_bitEncode_nil,
        uO, uB, Function.update_idem]; rfl
  | true :: b :: rest =>
    have hrest : undelimit rest = none := by simpa [undelimit] using hy
    let S1 := Function.update (Function.update S 0 (delimit (bitEncode rest) ++ suf)) 9 (b :: S 9)
    have hs : univM.step ⟨some ⟨0, by omega⟩, v, S⟩ = some ⟨some ⟨0, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit_bitEncode_cons, uO, uB, S1,
        Function.update_idem]; rfl
    obtain ⟨v', S', hsum, ⟨hr⟩⟩ := runParsePrefNone (uO v (some b)) rest suf S1 (by simp [S1]) hrest
    refine ⟨v', S', ?_, ⟨eMono (eChain (eStep hs) hr) (by simp; omega)⟩⟩
    have hsum1 : ∑ k : Fin 11, (S1 k).length ≤ ∑ k : Fin 11, (S k).length := by
      rw [sum_fin11, sum_fin11]; simp [S1, h0, delimit_bitEncode_cons]; omega
    simp at hsum ⊢; omega

private def runParsePrefSome (v : Uσ) (pref rest suf : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = delimit (bitEncode (delimit pref ++ rest)) ++ suf) :
    EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, v, S⟩
      (some ⟨some ⟨1, by omega⟩, uO v (some false),
        Function.update (Function.update S 0 (delimit (bitEncode rest) ++ suf)) 9 (pref.reverse ++ S 9)⟩)
      (pref.length + 1) := by
  induction pref generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S 0 (delimit (bitEncode rest) ++ suf)) 9 ([] ++ S 9) =
        Function.update S 0 (delimit (bitEncode rest) ++ suf) := by
      funext k; by_cases hk : k = 9 <;> simp [hk]
    rw [List.reverse_nil, hu]
    exact eStep (by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit, delimit_bitEncode_cons,
        uO, uB, Function.update_idem]; rfl)
  | cons b ps ih =>
    let S1 := Function.update (Function.update S 0 (delimit (bitEncode (delimit ps ++ rest)) ++ suf)) 9 (b :: S 9)
    have hs : univM.step ⟨some ⟨0, by omega⟩, v, S⟩ = some ⟨some ⟨0, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit, delimit_bitEncode_cons,
        uO, uB, S1, Function.update_idem]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1])
    have hu : Function.update (Function.update S1 0 (delimit (bitEncode rest) ++ suf)) 9 (ps.reverse ++ S1 9) =
        Function.update (Function.update S 0 (delimit (bitEncode rest) ++ suf)) 9 ((b :: ps).reverse ++ S 9) := by
      funext k; by_cases hk9 : k = 9
      · subst hk9; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases hk0 : k = 0 <;> simp [S1, hk9, hk0]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private def runParseX (v : Uσ) (x suf : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = delimit (bitEncode x) ++ suf) :
    EvalsToInTime univM.step ⟨some ⟨1, by omega⟩, v, S⟩
      (some ⟨some ⟨2, by omega⟩, uO v (some false),
        Function.update (Function.update S 0 suf) 3 (x.reverse ++ S 3)⟩)
      (x.length + 1) := by
  induction x generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S 0 suf) 3 ([] ++ S 3) = Function.update S 0 suf := by
      funext k; by_cases hk : k = 3 <;> simp [hk]
    rw [List.reverse_nil, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit_bitEncode_nil, uO, uB]; rfl)
  | cons b xs ih =>
    let S1 := Function.update (Function.update S 0 (delimit (bitEncode xs) ++ suf)) 3 (b :: S 3)
    have hs : univM.step ⟨some ⟨1, by omega⟩, v, S⟩ = some ⟨some ⟨1, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadDel, h0, delimit_bitEncode_cons, uO, uB, S1,
        Function.update_idem]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1])
    have hu : Function.update (Function.update S1 0 suf) 3 (xs.reverse ++ S1 3) =
        Function.update (Function.update S 0 suf) 3 ((b :: xs).reverse ++ S 3) := by
      funext k; by_cases hk3 : k = 3
      · subst hk3; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases hk0 : k = 0 <;> simp [S1, hk3, hk0]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private lemma runPopDelPlainNone (src dst : Fin 11) (hne : src ≠ dst) (self next : Fin 45)
    (hprog : univProg self = uPopDelPlain src dst self next ⟨33, by omega⟩)
    (v : Uσ) (z : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (hs : S src = z) (hz : undelimit z = none) :
    ∃ v' S', (∑ k : Fin 11, (S' k).length) ≤ ∑ k : Fin 11, (S k).length ∧
      Nonempty (EvalsToInTime univM.step ⟨some self, v, S⟩
        (some ⟨some ⟨33, by omega⟩, v', S'⟩) (z.length + 1)) := by
  match z with
  | [] =>
    refine ⟨uO v none, Function.update S src [], ?_, ⟨eStep ?_⟩⟩
    · rw [sum_fin11, sum_fin11]; fin_cases src <;> simp [hs] <;> omega
    · simp [FinTM2.step, TM2.step, univM, hprog, uPopDelPlain, hs, uO, uS]; rfl
  | false :: _ => simp [undelimit] at hz
  | [true] =>
    refine ⟨uO v none, Function.update S src [], ?_, ⟨eMono (eStep ?_) (by simp)⟩⟩
    · rw [sum_fin11, sum_fin11]; fin_cases src <;> simp [hs] <;> omega
    · simp [FinTM2.step, TM2.step, univM, hprog, uPopDelPlain, hs, uO, uS, uB, Function.update_idem]; rfl
  | true :: b :: rest =>
    have hrest : undelimit rest = none := by simpa [undelimit] using hz
    let S1 := Function.update (Function.update S src rest) dst (b :: S dst)
    have hstep : univM.step ⟨some self, v, S⟩ = some ⟨some self, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, hprog, uPopDelPlain, hs, uO, uS, uB, S1, hne.symm, Function.update_idem]; rfl
    obtain ⟨v', S', hsum, ⟨hr⟩⟩ := runPopDelPlainNone src dst hne self next hprog (uO v (some b)) rest S1 (by simp [S1, hne]) hrest
    refine ⟨v', S', ?_, ⟨eMono (eChain (eStep hstep) hr) (by simp; omega)⟩⟩
    have hsum1 : ∑ k : Fin 11, (S1 k).length ≤ ∑ k : Fin 11, (S k).length := by
      have hu1 := sum_fin11_update S src rest
      have hu2 := sum_fin11_update (Function.update S src rest) dst (b :: S dst)
      simp only [Function.update_of_ne hne.symm, hs, List.length_cons] at hu1 hu2
      dsimp only [S1]; omega
    omega

private def runPopDelPlainSome (src dst : Fin 11) (hne : src ≠ dst) (self next : Fin 45)
    (hprog : univProg self = uPopDelPlain src dst self next ⟨33, by omega⟩)
    (v : Uσ) (u rest : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (hs : S src = delimit u ++ rest) :
    EvalsToInTime univM.step ⟨some self, v, S⟩
      (some ⟨some next, uO v (some false),
        Function.update (Function.update S src rest) dst (u.reverse ++ S dst)⟩)
      (u.length + 1) := by
  induction u generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S src rest) dst ([] ++ S dst) = Function.update S src rest := by
      funext k; by_cases hk : k = dst <;> simp [hne.symm, hk]
    rw [List.reverse_nil, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, hprog, uPopDelPlain, hs, delimit, uO, uS, uB]; rfl)
  | cons b us ih =>
    let S1 := Function.update (Function.update S src (delimit us ++ rest)) dst (b :: S dst)
    have hstep : univM.step ⟨some self, v, S⟩ = some ⟨some self, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, hprog, uPopDelPlain, hs, delimit, uO, uS, uB, S1, hne.symm, Function.update_idem]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1, hne])
    have hu : Function.update (Function.update S1 src rest) dst (us.reverse ++ S1 dst) =
        Function.update (Function.update S src rest) dst ((b :: us).reverse ++ S dst) := by
      funext k; by_cases hkd : k = dst
      · subst hkd; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = src
        · subst hks; simp [S1, hkd]
        · simp [S1, hkd, hks]
    exact eCast (eChain (eStep hstep) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private lemma runParseWNone (v : Uσ) (pi : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = bitEncode pi) (hpi : undelimit pi = none) :
    ∃ v' S', (∑ k : Fin 11, (S' k).length) ≤ ∑ k : Fin 11, (S k).length ∧
      Nonempty (EvalsToInTime univM.step ⟨some ⟨7, by omega⟩, v, S⟩
        (some ⟨some ⟨33, by omega⟩, v', S'⟩) (pi.length + 1)) := by
  match pi with
  | [] =>
    refine ⟨uO v none, Function.update S 0 [], ?_, ⟨eStep ?_⟩⟩
    · rw [sum_fin11, sum_fin11]; simp [h0, bitEncode_list_nil]
    · simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, bitEncode_list_nil, uO, uS]; rfl
  | false :: _ => simp [undelimit] at hpi
  | [true] =>
    refine ⟨uO v none, Function.update S 0 [], ?_, ⟨eMono (eStep ?_) (by simp)⟩⟩
    · rw [sum_fin11, sum_fin11]; simp [h0, bitEncode_list_cons, bitEncode_list_nil]
    · simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, bitEncode_list_cons, bitEncode_list_nil,
        uO, uS, uB, Function.update_idem]; rfl
  | true :: b :: rest =>
    have hrest : undelimit rest = none := by simpa [undelimit] using hpi
    let S1 := Function.update (Function.update S 0 (bitEncode rest)) 4 (b :: S 4)
    have hs : univM.step ⟨some ⟨7, by omega⟩, v, S⟩ = some ⟨some ⟨7, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, bitEncode_list_cons, uO, uS, uB, S1,
        Function.update_idem]; rfl
    obtain ⟨v', S', hsum, ⟨hr⟩⟩ := runParseWNone (uO v (some b)) rest S1 (by simp [S1]) hrest
    refine ⟨v', S', ?_, ⟨eMono (eChain (eStep hs) hr) (by simp; omega)⟩⟩
    have hsum1 : ∑ k : Fin 11, (S1 k).length ≤ ∑ k : Fin 11, (S k).length := by
      rw [sum_fin11, sum_fin11]; simp [S1, h0, bitEncode_list_cons]; omega
    omega

private def runParseWSome (v : Uσ) (w clk : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = bitEncode (delimit w ++ clk)) :
    EvalsToInTime univM.step ⟨some ⟨7, by omega⟩, v, S⟩
      (some ⟨some ⟨8, by omega⟩, uO v (some false),
        Function.update (Function.update S 0 (bitEncode clk)) 4 (w.reverse ++ S 4)⟩)
      (w.length + 1) := by
  induction w generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S 0 (bitEncode clk)) 4 ([] ++ S 4) =
        Function.update S 0 (bitEncode clk) := by
      funext k; by_cases hk : k = 4 <;> simp [hk]
    rw [List.reverse_nil, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, delimit, bitEncode_list_cons,
      uO, uS, uB, Function.update_idem]; rfl)
  | cons b ws ih =>
    let S1 := Function.update (Function.update S 0 (bitEncode (delimit ws ++ clk))) 4 (b :: S 4)
    have hs : univM.step ⟨some ⟨7, by omega⟩, v, S⟩ = some ⟨some ⟨7, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, delimit, bitEncode_list_cons,
        uO, uS, uB, S1, Function.update_idem]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1])
    have hu : Function.update (Function.update S1 0 (bitEncode clk)) 4 (ws.reverse ++ S1 4) =
        Function.update (Function.update S 0 (bitEncode clk)) 4 ((b :: ws).reverse ++ S 4) := by
      funext k; by_cases hk4 : k = 4
      · subst hk4; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases hk0 : k = 0 <;> simp [S1, hk4, hk0]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private def runParseClk (v : Uσ) (clk : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h0 : S 0 = bitEncode clk) :
    EvalsToInTime univM.step ⟨some ⟨8, by omega⟩, v, S⟩
      (some ⟨some ⟨9, by omega⟩, uO v none,
        Function.update (Function.update S 0 []) 5 (clk.reverse ++ S 5)⟩)
      (clk.length + 1) := by
  induction clk generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S 0 []) 5 ([] ++ S 5) = Function.update S 0 [] := by
      funext k; by_cases hk : k = 5 <;> simp [hk]
    rw [List.reverse_nil, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, bitEncode_list_nil, uO, uS]; rfl)
  | cons b cs ih =>
    let S1 := Function.update (Function.update S 0 (bitEncode cs)) 5 (b :: S 5)
    have hs : univM.step ⟨some ⟨8, by omega⟩, v, S⟩ = some ⟨some ⟨8, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, uReadRaw, h0, bitEncode_list_cons, uO, uS, uB, S1,
        Function.update_idem]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1])
    have hu : Function.update (Function.update S1 0 []) 5 (cs.reverse ++ S1 5) =
        Function.update (Function.update S 0 []) 5 ((b :: cs).reverse ++ S 5) := by
      funext k; by_cases hk5 : k = 5
      · subst hk5; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases hk0 : k = 0 <;> simp [S1, hk5, hk0]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private lemma runCmpWX (v : Uσ) (wL xL : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h4 : S 4 = wL) (h3 : S 3 = xL) :
    if wL.length ≤ xL.length then
      Nonempty (EvalsToInTime univM.step ⟨some ⟨9, by omega⟩, v, S⟩
        (some ⟨some ⟨10, by omega⟩, uO v none,
          Function.update (Function.update (Function.update (Function.update S 4 []) 3 (xL.drop wL.length))
            10 (wL.reverse ++ S 10)) 9 ((xL.take wL.length).reverse ++ S 9)⟩)
        (wL.length + 1))
    else
      ∃ v' S', (∑ k : Fin 11, (S' k).length) ≤ ∑ k : Fin 11, (S k).length ∧
        Nonempty (EvalsToInTime univM.step ⟨some ⟨9, by omega⟩, v, S⟩
          (some ⟨some ⟨33, by omega⟩, v', S'⟩) (xL.length + 1)) := by
  induction wL generalizing v xL S with
  | nil =>
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
    have hu : Function.update (Function.update (Function.update (Function.update S 4 []) 3 xL) 10 (S 10)) 9 (S 9) =
        Function.update S 4 [] := by
      funext k; fin_cases k <;> simp [h3]
    rw [hu]
    exact ⟨eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h4, uO, uS]; rfl)⟩
  | cons bw ws ih =>
    cases xL with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
      let S1 := Function.update (Function.update (Function.update S 4 ws) 10 (bw :: S 10)) 3 []
      refine ⟨uO v none, S1, ?_, ⟨eStep ?_⟩⟩
      · rw [sum_fin11, sum_fin11]; simp [S1, h4, h3]; omega
      · simp [FinTM2.step, TM2.step, univM, univProg, h4, h3, uO, uS, uB, S1]; rfl
    | cons bx xs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right]
      let S1 := Function.update (Function.update (Function.update (Function.update S 4 ws) 10 (bw :: S 10)) 3 xs) 9 (bx :: S 9)
      have hs : univM.step ⟨some ⟨9, by omega⟩, v, S⟩ = some ⟨some ⟨9, by omega⟩, uO v (some bx), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h4, h3, uO, uS, uB, S1]; rfl
      have hrec := ih (uO v (some bx)) xs S1 (by simp [S1]) (by simp [S1])
      split_ifs at hrec ⊢ with hle
      · obtain ⟨hr⟩ := hrec
        have hu : Function.update (Function.update (Function.update (Function.update S1 4 []) 3 (xs.drop ws.length))
              10 (ws.reverse ++ S1 10)) 9 ((xs.take ws.length).reverse ++ S1 9) =
            Function.update (Function.update (Function.update (Function.update S 4 []) 3 ((bx :: xs).drop (ws.length + 1)))
              10 ((bw :: ws).reverse ++ S 10)) 9 (((bx :: xs).take (ws.length + 1)).reverse ++ S 9) := by
          funext k; fin_cases k <;> simp [S1, List.reverse_cons, List.append_assoc]
        exact ⟨eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by omega)⟩
      · obtain ⟨v', S', hsum, ⟨hr⟩⟩ := hrec
        have hsum1 : ∑ k : Fin 11, (S1 k).length = ∑ k : Fin 11, (S k).length := by
          rw [sum_fin11, sum_fin11]; simp [S1, h4, h3]; omega
        exact ⟨v', S', by omega, ⟨eMono (eChain (eStep hs) hr) (by omega)⟩⟩

/- ### Input-tape encoding phases (states 12..18) -/

private def runEncW (v : Uσ) (w : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h4 : S 4 = w.reverse) :
    EvalsToInTime univM.step ⟨some ⟨12, by omega⟩, v, S⟩
      (some ⟨some ⟨13, by omega⟩, uO v none,
        Function.update (Function.update S 4 []) 9 (false :: bitEncode w ++ S 9)⟩)
      (w.length + 1) := by
  have hrec : ∀ wR v S, S 4 = wR →
      EvalsToInTime univM.step ⟨some ⟨12, by omega⟩, v, S⟩
        (some ⟨some ⟨13, by omega⟩, uO v none,
          Function.update (Function.update S 4 []) 9 (false :: bitEncode wR.reverse ++ S 9)⟩)
        (wR.length + 1) := by
    intro wR; induction wR with
    | nil =>
      intro v S h4
      exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h4, uO, uS, bitEncode_list_nil]; rfl)
    | cons b ws ih =>
      intro v S h4
      let S1 := Function.update (Function.update S 4 ws) 9 (true :: b :: false :: S 9)
      have hs : univM.step ⟨some ⟨12, by omega⟩, v, S⟩ = some ⟨some ⟨12, by omega⟩, uO v (some b), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h4, uO, uS, uB, S1, Function.update_idem]; rfl
      have hr := ih (uO v (some b)) S1 (by simp [S1])
      have hu : Function.update (Function.update S1 4 []) 9 (false :: bitEncode ws.reverse ++ S1 9) =
          Function.update (Function.update S 4 []) 9 (false :: bitEncode (b :: ws).reverse ++ S 9) := by
        funext k; fin_cases k <;> simp [S1, List.reverse_cons, bitEncode_list_append, bitEncode_list_cons,
          bitEncode_list_nil, List.append_assoc]
      exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)
  exact eCast (hrec w.reverse v S h4) (by simp) (by simp)

private lemma delimit_bitEncode_eq_flatMap (x : List Bool) :
    delimit (bitEncode x) = x.flatMap (fun b => [true, true, true, b, true, false]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [delimit_bitEncode_cons, ih]

private def runEncX (v : Uσ) (xR acc : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h3 : S 3 = xR) (h9 : S 9 = acc) :
    EvalsToInTime univM.step ⟨some ⟨13, by omega⟩, v, S⟩
      (some ⟨some ⟨14, by omega⟩, uO v none,
        Function.update (Function.update S 3 []) 9
          (xR.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ acc)⟩)
      (xR.length + 1) := by
  induction xR generalizing v S acc with
  | nil =>
    have hu : Function.update (Function.update S 3 []) 9 ([] ++ acc) = Function.update S 3 [] := by
      funext k; fin_cases k <;> simp [h9]
    rw [List.reverse_nil, List.flatMap_nil, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h3, uO, uS]; rfl)
  | cons b xs ih =>
    let acc1 := true :: true :: true :: b :: true :: false :: acc
    let S1 := Function.update (Function.update S 3 xs) 9 acc1
    have hs : univM.step ⟨some ⟨13, by omega⟩, v, S⟩ = some ⟨some ⟨13, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h3, h9, uO, uS, uB, S1, acc1, Function.update_idem]; rfl
    have hr := ih (uO v (some b)) acc1 S1 (by simp [S1]) (by simp [S1])
    have hu : Function.update (Function.update S1 3 []) 9
          (xs.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ acc1) =
        Function.update (Function.update S 3 []) 9
          ((b :: xs).reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ acc) := by
      funext k; fin_cases k <;> simp [S1, acc1, List.reverse_cons, List.flatMap_append, List.append_assoc]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private def runBlkZeros (v : Uσ) (blk : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h2 : S 2 = blk) :
    EvalsToInTime univM.step ⟨some ⟨16, by omega⟩, v, S⟩
      (some ⟨some ⟨17, by omega⟩, uO v none,
        Function.update (Function.update (Function.update S 2 []) 9 (blk.reverse ++ S 9)) 7
          ((!uF1 v) :: uF1 v :: List.replicate blk.length false ++ S 7)⟩)
      (blk.length + 1) := by
  induction blk generalizing v S with
  | nil =>
    have hu : Function.update (Function.update (Function.update S 2 []) 9 ([] ++ S 9)) 7
        ((!uF1 v) :: uF1 v :: [] ++ S 7) =
        Function.update (Function.update S 2 []) 7 ((!uF1 v) :: uF1 v :: S 7) := by
      funext k; fin_cases k <;> simp
    rw [List.reverse_nil, List.length_nil, List.replicate_zero, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h2, uO, uS, uF1, Function.update_idem]; rfl)
  | cons b bs ih =>
    let S1 := Function.update (Function.update (Function.update S 2 bs) 9 (b :: S 9)) 7 (false :: S 7)
    have hs : univM.step ⟨some ⟨16, by omega⟩, v, S⟩ = some ⟨some ⟨16, by omega⟩, uO v (some b), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h2, uO, uS, uB, S1]; rfl
    have hr := ih (uO v (some b)) S1 (by simp [S1])
    have hu : Function.update (Function.update (Function.update S1 2 []) 9 (bs.reverse ++ S1 9)) 7
          ((!uF1 (uO v (some b))) :: uF1 (uO v (some b)) :: List.replicate bs.length false ++ S1 7) =
        Function.update (Function.update (Function.update S 2 []) 9 ((b :: bs).reverse ++ S 9)) 7
          ((!uF1 v) :: uF1 v :: List.replicate (b :: bs).length false ++ S 7) := by
      funext k; fin_cases k <;>
        simp [S1, uF1, uO, List.reverse_cons, List.replicate_succ', List.append_assoc]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)

private lemma runBlkEncode (v : Uσ) (bits blk : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h10 : S 10 = bits) (h2 : S 2 = blk) (h9 : S 9 = []) :
    ∃ v' : Uσ, Nonempty (EvalsToInTime univM.step ⟨some ⟨15, by omega⟩, v, S⟩
      (some ⟨some ⟨18, by omega⟩, v',
        Function.update (Function.update S 10 []) 7 (encodeInputTape blk.length bits.reverse ++ S 7)⟩)
      (bits.length * (2 * blk.length + 3) + 1)) := by
  induction bits generalizing v S with
  | nil =>
    have hu : Function.update (Function.update S 10 []) 7 (encodeInputTape blk.length [] ++ S 7) =
        Function.update S 10 [] := by
      funext k; fin_cases k <;> simp [encodeInputTape]
    rw [List.reverse_nil, hu]
    exact ⟨uO v none, ⟨eMono (eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h10, uO, uS]; rfl)) (by simp)⟩⟩
  | cons b bs ih =>
    let S1 := Function.update S 10 bs
    have hs15 : univM.step ⟨some ⟨15, by omega⟩, v, S⟩ =
        some ⟨some ⟨16, by omega⟩, uSet1 (uO v (some b)) b, S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h10, uO, uS, uB, uSet1, S1]; rfl
    have h16 := runBlkZeros (uSet1 (uO v (some b)) b) blk S1 (by simp [S1, h2])
    let S16 := Function.update (Function.update (Function.update S1 2 []) 9 (blk.reverse ++ S1 9)) 7
      ((!uF1 (uSet1 (uO v (some b)) b)) :: uF1 (uSet1 (uO v (some b)) b) :: List.replicate blk.length false ++ S1 7)
    have h17 := runUMove 9 2 (by decide) ⟨17, by omega⟩ ⟨15, by omega⟩ rfl (uO (uSet1 (uO v (some b)) b) none) S16
    let S2 := Function.update (Function.update S 10 bs) 7 ((!b) :: b :: List.replicate blk.length false ++ S 7)
    have hS2 : Function.update (Function.update S16 9 []) 2 ((S16 9).reverse ++ S16 2) = S2 := by
      funext k; fin_cases k <;> simp [S16, S1, S2, h2, h9, uF1, uSet1]
    have hstep := eChain (eStep hs15) (eChain h16 h17)
    rw [hS2] at hstep
    obtain ⟨v', ⟨hr⟩⟩ := ih (uO (uO (uSet1 (uO v (some b)) b) none) none) S2 (by simp [S2]) (by simp [S2, h2]) (by simp [S2, h9])
    have henc : ∀ (l : List Bool) (b : Bool),
        encodeInputTape blk.length (l ++ [b]) =
          encodeInputTape blk.length l ++ ((!b) :: b :: List.replicate blk.length false) := by
      intro l b; induction l with
      | nil => cases b <;> simp [encodeInputTape]
      | cons c cs ihc => cases c <;> simp [encodeInputTape, ihc, List.append_assoc]
    have hu : Function.update (Function.update S2 10 []) 7 (encodeInputTape blk.length bs.reverse ++ S2 7) =
        Function.update (Function.update S 10 []) 7 (encodeInputTape blk.length (b :: bs).reverse ++ S 7) := by
      funext k; fin_cases k <;> simp [S2, List.reverse_cons, henc, List.append_assoc]
    exact ⟨v', ⟨eCast (eChain hstep hr) (by rw [hu])
      (by simp [S16, S1, h9, List.length_cons]; nlinarith)⟩⟩

/- ### Simulation loop (states 19..32) -/

private def runDupQ (v : Uσ) (q : ℕ) (S : ∀ _ : Fin 11, List Bool) (h8 : S 8 = List.replicate q true) :
    EvalsToInTime univM.step ⟨some ⟨20, by omega⟩, v, S⟩
      (some ⟨some ⟨21, by omega⟩, uO v none,
        Function.update (Function.update (Function.update S 8 []) 10 (List.replicate (2 * q) true ++ S 10))
          9 (List.replicate q true ++ S 9)⟩)
      (q + 1) := by
  induction q generalizing v S with
  | zero =>
    have hu : Function.update (Function.update (Function.update S 8 []) 10 ([] ++ S 10)) 9 ([] ++ S 9) =
        Function.update S 8 [] := by funext k; fin_cases k <;> simp
    rw [Nat.mul_zero, List.replicate_zero, hu]
    exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h8, uO, uS]; rfl)
  | succ q ih =>
    let S1 := Function.update (Function.update (Function.update S 8 (List.replicate q true))
      10 (true :: true :: S 10)) 9 (true :: S 9)
    have hs : univM.step ⟨some ⟨20, by omega⟩, v, S⟩ = some ⟨some ⟨20, by omega⟩, uO v (some true), S1⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h8, uO, uS, S1, List.replicate_succ, Function.update_idem]; rfl
    have hr := ih (uO v (some true)) S1 (by simp [S1])
    have hu : Function.update (Function.update (Function.update S1 8 []) 10 (List.replicate (2 * q) true ++ S1 10))
          9 (List.replicate q true ++ S1 9) =
        Function.update (Function.update (Function.update S 8 []) 10 (List.replicate (2 * (q + 1)) true ++ S 10))
          9 (List.replicate (q + 1) true ++ S 9) := by
      funext k; fin_cases k <;>
        simp [S1, show 2 * (q + 1) = (2 * q + 1) + 1 by omega, List.replicate_succ', List.append_assoc]
    exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by omega)

private lemma parseEntry_countT_eq (l : List Bool) :
    (parseEntry.countT l = none ∧ l.all (· = true) = true) ∨
    ∃ q rest, l = List.replicate q true ++ false :: rest ∧ parseEntry.countT l = some q := by
  induction l with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b xs ih =>
    cases b with
    | false => right; exact ⟨0, xs, rfl, rfl⟩
    | true =>
      rcases ih with ⟨hn, hall⟩ | ⟨q, rest, heq, hsome⟩
      · left; exact ⟨by simp [parseEntry.countT, hn], by simp only [List.all_cons, decide_true, Bool.true_and]; exact hall⟩
      · right; refine ⟨q + 1, rest, by simp [heq, List.replicate_succ], by simp [parseEntry.countT, hsome]⟩

private lemma dropEntry_dropT_eq (l : List Bool) :
    (l.all (· = true) = true ∧ dropEntry.dropT l = []) ∨
    ∃ q rest, l = List.replicate q true ++ false :: rest ∧ dropEntry.dropT l = rest := by
  induction l with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b xs ih =>
    cases b with
    | false => right; exact ⟨0, xs, rfl, rfl⟩
    | true =>
      rcases ih with ⟨hall, hnil⟩ | ⟨q, rest, heq, hres⟩
      · left; exact ⟨by simp only [List.all_cons, decide_true, Bool.true_and]; exact hall, by simp [dropEntry.dropT, hnil]⟩
      · right; refine ⟨q + 1, rest, by simp [heq, List.replicate_succ], by simp [dropEntry.dropT, hres]⟩

private def runAbortRestore (v : Uσ) (S : ∀ _ : Fin 11, List Bool) (tbl suf : List Bool)
    (hrev : (S 9).reverse ++ S 1 = tbl) (h10len : (S 10).length ≤ 2 * tbl.length + 1)
    (h3len : (S 3).length ≤ 3) (h4len : (S 4).length ≤ tbl.length) :
    EvalsToInTime univM.step ⟨some ⟨29, by omega⟩, v, S⟩
      (some ⟨some ⟨19, by omega⟩, uO v none,
        Function.update (Function.update (Function.update (Function.update (Function.update S 10 []) 3 []) 4 []) 9 []) 1 tbl⟩)
      (4 * tbl.length + 12) := by
  have d10 := runUDrain 10 ⟨29, by omega⟩ ⟨30, by omega⟩ rfl v S
  let Sa := Function.update S 10 []
  let Sb := Function.update Sa 3 []
  let Sc := Function.update Sb 4 []
  have d3 := runUDrain 3 ⟨30, by omega⟩ ⟨44, by omega⟩ rfl (uO v none) Sa
  have d4 := runUDrain 4 ⟨44, by omega⟩ ⟨31, by omega⟩ rfl (uO (uO v none) none) Sb
  have m9 := runUMove 9 1 (by decide) ⟨31, by omega⟩ ⟨19, by omega⟩ rfl (uO (uO (uO v none) none) none) Sc
  have h9len : (S 9).length ≤ tbl.length := by
    have := congrArg List.length hrev; simp at this; omega
  exact eCast (eChain d10 (eChain d3 (eChain d4 m9)))
    (by congr 2; funext k; fin_cases k <;> simp [Sc, Sb, Sa, hrev])
    (by simp [Sc, Sb, Sa]; omega)

private def runSkipUnary (v : Uσ) (rem bak : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h1 : S 1 = rem) (h9 : S 9 = bak) :
    (rem.all (· = true) = true →
      EvalsToInTime univM.step ⟨some ⟨23, by omega⟩, v, S⟩
        (some ⟨some ⟨29, by omega⟩, uO v none,
          Function.update (Function.update S 1 []) 9 (rem.reverse ++ bak)⟩)
        (rem.length + 1)) ×
    (∀ q rest, rem = List.replicate q true ++ false :: rest →
      EvalsToInTime univM.step ⟨some ⟨23, by omega⟩, v, S⟩
        (some ⟨some ⟨22, by omega⟩, uO v (some false),
          Function.update (Function.update S 1 rest) 9 (false :: List.replicate q true ++ bak)⟩)
        (q + 1)) := by
  constructor
  · intro hall
    induction rem generalizing v bak S with
    | nil =>
      have hu : Function.update (Function.update S 1 []) 9 ([] ++ bak) = Function.update S 1 [] := by
        funext k; fin_cases k <;> simp [h9]
      rw [List.reverse_nil, hu]
      exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h1, uO, uS]; rfl)
    | cons b xs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨rfl, hxs⟩
      let S1 := Function.update (Function.update S 1 xs) 9 (true :: bak)
      have hs : univM.step ⟨some ⟨23, by omega⟩, v, S⟩ = some ⟨some ⟨23, by omega⟩, uO v (some true), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, uO, uS, uB, S1]; rfl
      have hr := ih (uO v (some true)) (true :: bak) S1 (by simp [S1]) (by simp [S1]) hxs
      have hu : Function.update (Function.update S1 1 []) 9 (xs.reverse ++ (true :: bak)) =
          Function.update (Function.update S 1 []) 9 ((true :: xs).reverse ++ bak) := by
        funext k; fin_cases k <;> simp [S1, List.reverse_cons, List.append_assoc]
      exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)
  · intro q rest hrem
    induction q generalizing v rem bak S with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hrem
      subst hrem
      exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, uO, uS, uB]; rfl)
    | succ q ih =>
      simp only [List.replicate_succ, List.cons_append] at hrem
      subst hrem
      let S1 := Function.update (Function.update S 1 (List.replicate q true ++ false :: rest)) 9 (true :: bak)
      have hs : univM.step ⟨some ⟨23, by omega⟩, v, S⟩ = some ⟨some ⟨23, by omega⟩, uO v (some true), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, uO, uS, uB, S1]; rfl
      have hr := ih (uO v (some true)) _ (true :: bak) S1 (by simp [S1]) (by simp [S1]) rfl
      have hu : Function.update (Function.update S1 1 rest) 9 (false :: List.replicate q true ++ (true :: bak)) =
          Function.update (Function.update S 1 rest) 9 (false :: List.replicate (q + 1) true ++ bak) := by
        funext k; fin_cases k <;> simp [S1, List.replicate_succ', List.append_assoc]
      exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by omega)

private def runReadUnary (v : Uσ) (rem bak : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (h1 : S 1 = rem) (h9 : S 9 = bak) (h4 : S 4 = []) :
    (rem.all (· = true) = true →
      EvalsToInTime univM.step ⟨some ⟨25, by omega⟩, v, S⟩
        (some ⟨some ⟨29, by omega⟩, uO v none,
          Function.update (Function.update (Function.update S 1 []) 9 (rem.reverse ++ bak)) 4
            (List.replicate rem.length true)⟩)
        (rem.length + 1)) ×
    (∀ q rest, rem = List.replicate q true ++ false :: rest →
      EvalsToInTime univM.step ⟨some ⟨25, by omega⟩, v, S⟩
        (some ⟨some ⟨26, by omega⟩, uO v (some false),
          Function.update (Function.update (Function.update S 1 rest) 9 (false :: List.replicate q true ++ bak)) 4
            (List.replicate q true)⟩)
        (q + 1)) := by
  have hgen : ∀ (rem bak acc : List Bool) (v : Uσ) (S : ∀ _ : Fin 11, List Bool),
      S 1 = rem → S 9 = bak → S 4 = acc →
      (rem.all (· = true) = true →
        EvalsToInTime univM.step ⟨some ⟨25, by omega⟩, v, S⟩
          (some ⟨some ⟨29, by omega⟩, uO v none,
            Function.update (Function.update (Function.update S 1 []) 9 (rem.reverse ++ bak)) 4
              (List.replicate rem.length true ++ acc)⟩)
          (rem.length + 1)) ×
      (∀ q rest, rem = List.replicate q true ++ false :: rest →
        EvalsToInTime univM.step ⟨some ⟨25, by omega⟩, v, S⟩
          (some ⟨some ⟨26, by omega⟩, uO v (some false),
            Function.update (Function.update (Function.update S 1 rest) 9 (false :: List.replicate q true ++ bak)) 4
              (List.replicate q true ++ acc)⟩)
          (q + 1)) := by
    intro rem; induction rem with
    | nil =>
      intro bak acc v S h1 h9 h4
      constructor
      · intro _
        have hu : Function.update (Function.update (Function.update S 1 []) 9 ([] ++ bak)) 4 ([] ++ acc) =
            Function.update S 1 [] := by funext k; fin_cases k <;> simp [h9, h4]
        rw [List.reverse_nil, List.length_nil, List.replicate_zero, hu]
        exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h1, uO, uS]; rfl)
      · intro q rest h; cases q <;> simp at h
    | cons b xs ih =>
      intro bak acc v S h1 h9 h4
      constructor
      · intro hall
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        rcases hall with ⟨rfl, hxs⟩
        let S1 := Function.update (Function.update (Function.update S 1 xs) 9 (true :: bak)) 4 (true :: acc)
        have hs : univM.step ⟨some ⟨25, by omega⟩, v, S⟩ = some ⟨some ⟨25, by omega⟩, uO v (some true), S1⟩ := by
          simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, h4, uO, uS, uB, S1]; rfl
        have hr := (ih (true :: bak) (true :: acc) (uO v (some true)) S1 (by simp [S1]) (by simp [S1]) (by simp [S1])).1 hxs
        have hu : Function.update (Function.update (Function.update S1 1 []) 9 (xs.reverse ++ (true :: bak))) 4
              (List.replicate xs.length true ++ (true :: acc)) =
            Function.update (Function.update (Function.update S 1 []) 9 ((true :: xs).reverse ++ bak)) 4
              (List.replicate (true :: xs).length true ++ acc) := by
          funext k; fin_cases k <;> simp [S1, List.reverse_cons, List.replicate_succ', List.append_assoc]
        exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by simp; omega)
      · intro q rest hrem
        cases q with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at hrem
          rcases hrem with ⟨rfl, rfl⟩
          have hu : Function.update (Function.update (Function.update S 1 xs) 9 (false :: bak)) 4 acc =
              Function.update (Function.update S 1 xs) 9 (false :: bak) := by
            funext k; fin_cases k <;> simp [h4]
          simp only [List.replicate_zero, List.nil_append, List.singleton_append]; rw [hu]
          exact eStep (by simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, uO, uS, uB]; rfl)
        | succ q =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hrem
          rcases hrem with ⟨rfl, rfl⟩
          let S1 := Function.update (Function.update (Function.update S 1 (List.replicate q true ++ false :: rest)) 9 (true :: bak)) 4 (true :: acc)
          have hs : univM.step ⟨some ⟨25, by omega⟩, v, S⟩ = some ⟨some ⟨25, by omega⟩, uO v (some true), S1⟩ := by
            simp [FinTM2.step, TM2.step, univM, univProg, h1, h9, h4, uO, uS, uB, S1]; rfl
          have hr := (ih (true :: bak) (true :: acc) (uO v (some true)) S1 (by simp [S1]) (by simp [S1]) (by simp [S1])).2 q rest rfl
          have hu : Function.update (Function.update (Function.update S1 1 rest) 9 (false :: List.replicate q true ++ (true :: bak))) 4
                (List.replicate q true ++ (true :: acc)) =
              Function.update (Function.update (Function.update S 1 rest) 9 (false :: List.replicate (q + 1) true ++ bak)) 4
                (List.replicate (q + 1) true ++ acc) := by
            funext k; fin_cases k <;> simp [S1, List.replicate_succ', List.append_assoc]
          exact eCast (eChain (eStep hs) hr) (by rw [hu]; simp [uO]) (by omega)
  have h := hgen rem bak [] v S h1 h9 h4
  exact ⟨fun hall => eCast (h.1 hall) (by simp) le_rfl,
    fun q rest hr => eCast (h.2 q rest hr) (by simp) le_rfl⟩

private lemma lookupEntry_nil (k : ℕ) : lookupEntry k [] = none := by
  induction k with | zero => rfl | succ k ih => simpa [lookupEntry, dropEntry] using ih

private lemma runLookup (v : Uσ) (k : ℕ) (tbl rem bak : List Bool) (S : ∀ _ : Fin 11, List Bool)
    (hrev : bak.reverse ++ rem = tbl)
    (h10 : S 10 = List.replicate k true) (h1 : S 1 = rem) (h9 : S 9 = bak)
    (h3 : S 3 = []) (h4 : S 4 = []) (h8len : (S 8).length ≤ tbl.length) (hk : k ≤ 2 * tbl.length + 1) :
    match lookupEntry k rem with
    | none =>
      Nonempty (EvalsToInTime univM.step ⟨some ⟨22, by omega⟩, v, S⟩
        (some ⟨some ⟨19, by omega⟩, uO v none,
          Function.update (Function.update (Function.update S 10 []) 9 []) 1 tbl⟩)
        (k + rem.length + 4 * tbl.length + 20))
    | some (w, d0, d1, q') =>
      ∃ rem' bak', bak'.reverse ++ rem' = tbl ∧ q' ≤ tbl.length ∧
        Nonempty (EvalsToInTime univM.step ⟨some ⟨22, by omega⟩, v, S⟩
          (some ⟨some ⟨26, by omega⟩, uO v (some false),
            Function.update (Function.update (Function.update (Function.update (Function.update S 10 []) 1 rem') 9 bak')
              3 [d1, d0, w]) 4 (List.replicate q' true)⟩)
          (k + rem.length + 2)) := by
  induction k generalizing v rem bak S with
  | zero =>
    simp only [List.replicate_zero, lookupEntry] at h10 ⊢
    have hs22 : univM.step ⟨some ⟨22, by omega⟩, v, S⟩ = some ⟨some ⟨24, by omega⟩, uO v none, Function.update S 10 []⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h10, uO, uS]; rfl
    let S0 := Function.update S 10 []
    have hrem_len : rem.length ≤ tbl.length := by have := congrArg List.length hrev; simp at this; omega
    match rem with
    | [] =>
      simp only [parseEntry]
      have hs24 : univM.step ⟨some ⟨24, by omega⟩, uO v none, S0⟩ = some ⟨some ⟨29, by omega⟩, uO v none, Function.update S0 1 []⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h1, uO, uS]; rfl
      have hab := runAbortRestore (uO v none) (Function.update S0 1 []) tbl []
        (by simp [S0, h9, hrev]) (by simp [S0]) (by simp [S0, h3]) (by simp [S0, h4])
      exact ⟨eCast (eChain (eStep hs22) (eChain (eStep hs24) hab))
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S0, h3, h4]) (by omega)⟩
    | [a] =>
      simp only [parseEntry]
      let S1 := Function.update (Function.update (Function.update S0 1 []) 9 (a :: bak)) 3 [a]
      have hs24 : univM.step ⟨some ⟨24, by omega⟩, uO v none, S0⟩ = some ⟨some ⟨29, by omega⟩, uO v none, S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h1, h9, h3, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9, h3]
      have hab := runAbortRestore (uO v none) S1 tbl []
        (by simp [S1, ← hrev, List.reverse_cons, List.append_assoc]) (by simp [S1, S0]) (by simp [S1]) (by simp [S1, S0, h4])
      exact ⟨eCast (eChain (eStep hs22) (eChain (eStep hs24) hab))
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S1, S0, h3, h4]) (by simp; omega)⟩
    | [a, b] =>
      simp only [parseEntry]
      let S1 := Function.update (Function.update (Function.update S0 1 []) 9 (b :: a :: bak)) 3 [b, a]
      have hs24 : univM.step ⟨some ⟨24, by omega⟩, uO v none, S0⟩ = some ⟨some ⟨29, by omega⟩, uO v none, S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h1, h9, h3, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9, h3]
      have hab := runAbortRestore (uO v none) S1 tbl []
        (by simp [S1, ← hrev, List.reverse_cons, List.append_assoc]) (by simp [S1, S0]) (by simp [S1]) (by simp [S1, S0, h4])
      exact ⟨eCast (eChain (eStep hs22) (eChain (eStep hs24) hab))
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S1, S0, h3, h4]) (by simp; omega)⟩
    | w :: d0 :: d1 :: rest =>
      let S1 := Function.update (Function.update (Function.update S0 1 rest) 9 (d1 :: d0 :: w :: bak)) 3 [d1, d0, w]
      have hs24 : univM.step ⟨some ⟨24, by omega⟩, uO v none, S0⟩ = some ⟨some ⟨25, by omega⟩, uO v (some d1), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h1, h9, h3, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9, h3]
      rcases parseEntry_countT_eq rest with ⟨hn, hall⟩ | ⟨q', rem', hrest, hsome⟩
      · simp only [parseEntry, hn, Option.map_none]
        have h25 := (runReadUnary (uO v (some d1)) rest (d1 :: d0 :: w :: bak) S1 (by simp [S1]) (by simp [S1]) (by simp [S1, S0, h4])).1 hall
        let S2 := Function.update (Function.update (Function.update S1 1 []) 9 (rest.reverse ++ (d1 :: d0 :: w :: bak))) 4 (List.replicate rest.length true)
        have hrest_le : rest.length ≤ tbl.length := by have := congrArg List.length hrev; simp at this; omega
        have hab := runAbortRestore (uO (uO v (some d1)) none) S2 tbl []
          (by simp [S2, ← hrev, List.reverse_cons, List.append_assoc])
          (by simp [S2, S1, S0]) (by simp [S2, S1]) (by simp [S2]; omega)
        exact ⟨eCast (eChain (eStep hs22) (eChain (eStep hs24) (eChain h25 hab)))
          (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S2, S1, S0, h3, h4]) (by simp; omega)⟩
      · simp only [parseEntry, hsome, Option.map_some]
        have h25 := (runReadUnary (uO v (some d1)) rest (d1 :: d0 :: w :: bak) S1 (by simp [S1]) (by simp [S1]) (by simp [S1, S0, h4])).2 q' rem' hrest
        have hq'le : q' ≤ tbl.length := by
          have h1' := congrArg List.length hrev; simp [hrest] at h1'; omega
        have hrev' : (false :: List.replicate q' true ++ (d1 :: d0 :: w :: bak)).reverse ++ rem' = tbl := by
          rw [← hrev, hrest]; simp [List.reverse_cons, List.append_assoc]
        refine ⟨rem', false :: List.replicate q' true ++ (d1 :: d0 :: w :: bak), hrev', hq'le,
          ⟨eCast (eChain (eStep hs22) (eChain (eStep hs24) h25))
            (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S1, S0])
            (by have : q' ≤ rest.length := by rw [hrest]; simp
                simp; omega)⟩⟩
  | succ k ih =>
    simp only [lookupEntry]
    have hrem_len : rem.length ≤ tbl.length := by have := congrArg List.length hrev; simp at this; omega
    let S0 := Function.update S 10 (List.replicate k true)
    match rem with
    | [] =>
      have hlk : lookupEntry k (dropEntry []) = none := lookupEntry_nil k
      rw [hlk]
      have hs22 : univM.step ⟨some ⟨22, by omega⟩, v, S⟩ = some ⟨some ⟨29, by omega⟩, uO v none, Function.update S0 1 []⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h10, h1, List.replicate_succ, uO, uS]; rfl
      have hab := runAbortRestore (uO v none) (Function.update S0 1 []) tbl []
        (by simp [S0, h9, hrev]) (by simp [S0]; omega) (by simp [S0, h3]) (by simp [S0, h4])
      exact ⟨eCast (eChain (eStep hs22) hab)
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S0, h3, h4]) (by omega)⟩
    | [a] =>
      have hlk : lookupEntry k (dropEntry [a]) = none := lookupEntry_nil k
      rw [hlk]
      let S1 := Function.update (Function.update S0 1 []) 9 (a :: bak)
      have hs22 : univM.step ⟨some ⟨22, by omega⟩, v, S⟩ = some ⟨some ⟨29, by omega⟩, uO v none, S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h10, h1, h9, List.replicate_succ, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9]
      have hab := runAbortRestore (uO v none) S1 tbl []
        (by simp [S1, ← hrev, List.reverse_cons, List.append_assoc]) (by simp [S1, S0]; omega) (by simp [S1, S0, h3]) (by simp [S1, S0, h4])
      exact ⟨eCast (eChain (eStep hs22) hab)
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S1, S0, h3, h4]) (by simp; omega)⟩
    | [a, b] =>
      have hlk : lookupEntry k (dropEntry [a, b]) = none := lookupEntry_nil k
      rw [hlk]
      let S1 := Function.update (Function.update S0 1 []) 9 (b :: a :: bak)
      have hs22 : univM.step ⟨some ⟨22, by omega⟩, v, S⟩ = some ⟨some ⟨29, by omega⟩, uO v none, S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h10, h1, h9, List.replicate_succ, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9]
      have hab := runAbortRestore (uO v none) S1 tbl []
        (by simp [S1, ← hrev, List.reverse_cons, List.append_assoc]) (by simp [S1, S0]; omega) (by simp [S1, S0, h3]) (by simp [S1, S0, h4])
      exact ⟨eCast (eChain (eStep hs22) hab)
        (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S1, S0, h3, h4]) (by simp; omega)⟩
    | w :: d0 :: d1 :: rest =>
      let S1 := Function.update (Function.update S0 1 rest) 9 (d1 :: d0 :: w :: bak)
      have hs22 : univM.step ⟨some ⟨22, by omega⟩, v, S⟩ = some ⟨some ⟨23, by omega⟩, uO v (some d1), S1⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, S0, h10, h1, h9, List.replicate_succ, uO, uS, uB]
        congr 2; funext j; fin_cases j <;> simp [S1, S0, h1, h9]
      rcases dropEntry_dropT_eq rest with ⟨hall, hnil⟩ | ⟨q, rem', hrest, hres⟩
      · have hlk : lookupEntry k (dropEntry (w :: d0 :: d1 :: rest)) = none := by
          simp only [dropEntry, hnil]; exact lookupEntry_nil k
        rw [hlk]
        have h23 := (runSkipUnary (uO v (some d1)) rest (d1 :: d0 :: w :: bak) S1 (by simp [S1]) (by simp [S1])).1 hall
        let S2 := Function.update (Function.update S1 1 []) 9 (rest.reverse ++ (d1 :: d0 :: w :: bak))
        have hab := runAbortRestore (uO (uO v (some d1)) none) S2 tbl []
          (by simp [S2, ← hrev, List.reverse_cons, List.append_assoc]) (by simp [S2, S1, S0]; omega) (by simp [S2, S1, S0, h3]) (by simp [S2, S1, S0, h4])
        exact ⟨eCast (eChain (eStep hs22) (eChain h23 hab))
          (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S2, S1, S0, h3, h4]) (by simp; omega)⟩
      · have hdrop : dropEntry (w :: d0 :: d1 :: rest) = rem' := by simp [dropEntry, hres]
        rw [hdrop]
        have h23 := (runSkipUnary (uO v (some d1)) rest (d1 :: d0 :: w :: bak) S1 (by simp [S1]) (by simp [S1])).2 q rem' hrest
        let S2 := Function.update (Function.update S1 1 rem') 9 (false :: List.replicate q true ++ (d1 :: d0 :: w :: bak))
        have hrev2 : (false :: List.replicate q true ++ (d1 :: d0 :: w :: bak)).reverse ++ rem' = tbl := by
          rw [← hrev, hrest]; simp [List.reverse_cons, List.append_assoc]
        have hrec := ih (uO (uO v (some d1)) (some false)) rem' (false :: List.replicate q true ++ (d1 :: d0 :: w :: bak)) S2
          hrev2 (by simp [S2, S1, S0]) (by simp [S2]) (by simp [S2]) (by simp [S2, S1, S0, h3]) (by simp [S2, S1, S0, h4])
          (by simp [S2, S1, S0, h8len]) (by omega)
        have hlen_rem' : q + rem'.length + 1 = rest.length := by rw [hrest]; simp; omega
        cases hlk : lookupEntry k rem' with
        | none =>
          rw [hlk] at hrec; obtain ⟨hr⟩ := hrec
          exact ⟨eCast (eChain (eStep hs22) (eChain h23 hr))
            (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S2, S1, S0]) (by simp; omega)⟩
        | some e =>
          rcases e with ⟨w', d0', d1', q'⟩
          rw [hlk] at hrec; obtain ⟨rem'', bak'', hrev'', hq'le, ⟨hr⟩⟩ := hrec
          refine ⟨rem'', bak'', hrev'', hq'le,
            ⟨eCast (eChain (eStep hs22) (eChain h23 hr))
              (by congr 2; · simp [uO]; · funext j; fin_cases j <;> simp [S2, S1, S0]) (by simp; omega)⟩⟩

set_option maxHeartbeats 800000 in
private lemma runSimOneStep (v : Uσ) (tbl : List Bool) (q : ℕ) (left right clk : List Bool)
    (bclk : Bool) (S : ∀ _ : Fin 11, List Bool) (hq : q ≤ tbl.length)
    (h1 : S 1 = tbl) (h5 : S 5 = bclk :: clk) (h6 : S 6 = left) (h7 : S 7 = right)
    (h8 : S 8 = List.replicate q true) (h3 : S 3 = []) (h4 : S 4 = []) (h9 : S 9 = []) (h10 : S 10 = []) :
    let cfg' := ubtmStep tbl (q, left, right)
    cfg'.1 ≤ tbl.length ∧
    cfg'.2.1.length + cfg'.2.2.length ≤ left.length + right.length + 2 ∧
    ∃ v' : Uσ, Nonempty (EvalsToInTime univM.step ⟨some ⟨19, by omega⟩, v, S⟩
      (some ⟨some ⟨19, by omega⟩, v',
        Function.update (Function.update (Function.update (Function.update S 5 clk) 6 cfg'.2.1) 7 cfg'.2.2) 8
          (List.replicate cfg'.1 true)⟩)
      (10 * tbl.length + 30)) := by
  dsimp only
  let sym := right.head?.getD false
  let S1 := Function.update (Function.update S 5 clk) 10 (if sym then [true] else [])
  have hs19 : univM.step ⟨some ⟨19, by omega⟩, v, S⟩ =
      some ⟨some ⟨20, by omega⟩, uO v right.head?, S1⟩ := by
    cases right with
    | nil => simp [FinTM2.step, TM2.step, univM, univProg, h5, h7, uO, uS, uB, S1, sym]; congr 2; funext k; fin_cases k <;> simp [h10]
    | cons r rs =>
      cases r <;> (simp [FinTM2.step, TM2.step, univM, univProg, h5, h7, uO, uS, uB, S1, sym]; congr 2; funext k; fin_cases k <;> simp [h10])
  have h20 := runDupQ (uO v right.head?) q S1 (by simp [S1, h8])
  have h21 := runUMove 9 8 (by decide) ⟨21, by omega⟩ ⟨22, by omega⟩ rfl (uO (uO v right.head?) none)
    (Function.update (Function.update (Function.update S1 8 []) 10 (List.replicate (2 * q) true ++ S1 10)) 9 (List.replicate q true ++ S1 9))
  let kIdx := 2 * q + cond sym 1 0
  let S2 := Function.update (Function.update S 5 clk) 10 (List.replicate kIdx true)
  have hS2 : Function.update (Function.update
        (Function.update (Function.update (Function.update S1 8 []) 10 (List.replicate (2 * q) true ++ S1 10)) 9 (List.replicate q true ++ S1 9))
        9 []) 8
        ((Function.update (Function.update (Function.update S1 8 []) 10 (List.replicate (2 * q) true ++ S1 10)) 9 (List.replicate q true ++ S1 9) 9).reverse ++
          Function.update (Function.update (Function.update S1 8 []) 10 (List.replicate (2 * q) true ++ S1 10)) 9 (List.replicate q true ++ S1 9) 8) = S2 := by
    funext j; fin_cases j <;> simp [S1, S2, h8, h9, kIdx]
    cases sym <;> simp [List.replicate_succ']
  have hpre : EvalsToInTime univM.step ⟨some ⟨19, by omega⟩, v, S⟩
      (some ⟨some ⟨22, by omega⟩, uO v none, S2⟩) (2 * q + 3) :=
    eCast (eChain (eStep hs19) (eChain h20 h21)) (by congr 2)
      (by simp [S1, h9]; omega)
  have hkIdx_le : kIdx ≤ 2 * tbl.length + 1 := by
    dsimp [kIdx]; cases sym <;> (simp only [cond_false, cond_true]; omega)
  have hlk := runLookup (uO v none) kIdx tbl tbl [] S2 (by simp) (by simp [S2]) (by simp [S2, h1])
    (by simp [S2, h9]) (by simp [S2, h3]) (by simp [S2, h4]) (by simp [S2, h8, hq]) hkIdx_le
  simp only [ubtmStep]
  rw [show 2 * q + cond (right.head?.getD false) 1 0 = kIdx from rfl]
  cases hres : lookupEntry kIdx tbl with
  | none =>
    dsimp only
    rw [hres] at hlk; obtain ⟨hr⟩ := hlk
    refine ⟨hq, by omega, uO v none, ⟨eCast (eChain hpre hr)
      (by congr 2; funext j; fin_cases j <;> simp [S2, h1, h6, h7, h8, h9, h10])
      (by have := hkIdx_le; omega)⟩⟩
  | some e =>
    rcases e with ⟨w, d0, d1, q'⟩
    dsimp only
    rw [hres] at hlk; obtain ⟨rem', bak', hrev', hq'le, ⟨hr⟩⟩ := hlk
    let S2a := Function.update (Function.update (Function.update (Function.update (Function.update S2 10 []) 1 rem') 9 bak') 3 [d1, d0, w]) 4 (List.replicate q' true)
    have h26 := runUDrain 8 ⟨26, by omega⟩ ⟨27, by omega⟩ rfl (uO (uO v none) (some false)) S2a
    have h27 := runUMove 4 8 (by decide) ⟨27, by omega⟩ ⟨28, by omega⟩ rfl (uO (uO (uO v none) (some false)) none) (Function.update S2a 8 [])
    let S3 := Function.update (Function.update (Function.update (Function.update (Function.update S2 10 []) 1 rem') 9 bak') 3 [d1, d0, w]) 8 (List.replicate q' true)
    have hS3 : Function.update (Function.update (Function.update S2a 8 []) 4 []) 8
          ((Function.update S2a 8 [] 4).reverse ++ Function.update S2a 8 [] 8) = S3 := by
      funext j; fin_cases j <;> simp [S3, S2a, S2, h4]
    have hmid : EvalsToInTime univM.step ⟨some ⟨19, by omega⟩, v, S⟩
        (some ⟨some ⟨28, by omega⟩, uO v none, S3⟩) (8 * tbl.length + 25) :=
      eCast (eChain hpre (eChain hr (eChain h26 h27))) (by congr 2)
        (by simp [S2a, S2, h8]; omega)
    let left' := if d0 then left.tail else if d1 then w :: left else left
    let right' := if d0 then left.head?.getD false :: w :: right.tail else if d1 then right.tail else w :: right.tail
    let S4 := Function.update (Function.update (Function.update S3 3 []) 6 left') 7 right'
    have hs28 : univM.step ⟨some ⟨28, by omega⟩, uO v none, S3⟩ =
        some ⟨some ⟨31, by omega⟩, if d0 then (left.head?, d0, d1) else (some w, d0, d1), S4⟩ := by
      cases d0 with
      | true =>
        cases left <;> cases right <;>
          (simp [FinTM2.step, TM2.step, univM, univProg, S3, S4, S2, h6, h7, uO, uB, uF1, uF2, uSet1, uSet2, left', right', Function.update_idem];
           congr 2; funext j; fin_cases j <;> simp [S3, S2, h3, h6, h7])
      | false =>
        cases d1 <;> cases right <;>
          (simp [FinTM2.step, TM2.step, univM, univProg, S3, S4, S2, h6, h7, uO, uB, uF1, uF2, uSet1, uSet2, left', right', Function.update_idem];
           congr 2; funext j; fin_cases j <;> simp [S3, S2, h3, h6, h7])
    have h31 := runUMove 9 1 (by decide) ⟨31, by omega⟩ ⟨19, by omega⟩ rfl (if d0 then (left.head?, d0, d1) else (some w, d0, d1)) S4
    have hbak_len : bak'.length ≤ tbl.length := by have := congrArg List.length hrev'; simp at this; omega
    refine ⟨by split_ifs <;> exact hq'le, by split_ifs <;> simp <;> omega,
      uO (if d0 then (left.head?, d0, d1) else (some w, d0, d1)) none,
      ⟨eCast (eChain hmid (eChain (eStep hs28) h31))
        (by congr 2; funext j; fin_cases j <;> cases d0 <;> cases d1 <;>
              simp [S4, S3, S2, h1, h3, h4, h9, h10, hrev', left', right'])
        (by simp [S4, S3]; omega)⟩⟩

private lemma runSimLoop (v : Uσ) (tbl : List Bool) (q : ℕ) (left right clk : List Bool)
    (S : ∀ _ : Fin 11, List Bool) (hq : q ≤ tbl.length)
    (h1 : S 1 = tbl) (h5 : S 5 = clk) (h6 : S 6 = left) (h7 : S 7 = right)
    (h8 : S 8 = List.replicate q true) (h3 : S 3 = []) (h4 : S 4 = []) (h9 : S 9 = []) (h10 : S 10 = []) :
    let fin := (ubtmStep tbl)^[clk.length] (q, left, right)
    fin.1 ≤ tbl.length ∧
    fin.2.1.length + fin.2.2.length ≤ left.length + right.length + 2 * clk.length ∧
    ∃ v' : Uσ, Nonempty (EvalsToInTime univM.step ⟨some ⟨19, by omega⟩, v, S⟩
      (some ⟨some ⟨32, by omega⟩, v',
        Function.update (Function.update (Function.update (Function.update S 5 []) 6 fin.2.1) 7 fin.2.2) 8
          (List.replicate fin.1 true)⟩)
      (clk.length * (10 * tbl.length + 30) + 1)) := by
  induction clk generalizing v q left right S with
  | nil =>
    simp only [List.length_nil, Function.iterate_zero_apply, Nat.mul_zero, Nat.zero_add]
    refine ⟨hq, by omega, uO v none, ⟨eMono (eStep ?_) (by simp)⟩⟩
    simp [FinTM2.step, TM2.step, univM, univProg, h5, uO, uS]
    congr 2; funext j; fin_cases j <;> simp [h5, h6, h7, h8]
  | cons bclk cs ih =>
    have h1s := runSimOneStep v tbl q left right cs bclk S hq h1 h5 h6 h7 h8 h3 h4 h9 h10
    rcases h1s with ⟨hq1, hlr1, v1, ⟨hs1⟩⟩
    set cfg1 := ubtmStep tbl (q, left, right)
    let S1 := Function.update (Function.update (Function.update (Function.update S 5 cs) 6 cfg1.2.1) 7 cfg1.2.2) 8
      (List.replicate cfg1.1 true)
    have hrec := ih v1 cfg1.1 cfg1.2.1 cfg1.2.2 S1 hq1
      (by simp [S1, h1]) (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1])
      (by simp [S1, h3]) (by simp [S1, h4]) (by simp [S1, h9]) (by simp [S1, h10])
    rcases hrec with ⟨hq2, hlr2, v2, ⟨hr⟩⟩
    have hcfg1 : (cfg1.1, cfg1.2.1, cfg1.2.2) = ubtmStep tbl (q, left, right) := rfl
    rw [hcfg1] at hq2 hlr2 hr
    simp only [List.length_cons, Function.iterate_succ_apply]
    refine ⟨hq2, by omega, v2, ⟨eCast (eChain hs1 hr)
      (by congr 2; funext j; fin_cases j <;> simp [S1])
      (by nlinarith)⟩⟩

private def runCheckAccept (v : Uσ) (q : ℕ) (S : ∀ _ : Fin 11, List Bool) (h8 : S 8 = List.replicate q true) :
    EvalsToInTime univM.step ⟨some ⟨32, by omega⟩, v, S⟩
      (some (haltList univM [decide (q = 1)]))
      ((∑ k : Fin 11, (S k).length) + 15) := by
  cases q with
  | zero =>
    have hs : univM.step ⟨some ⟨32, by omega⟩, v, S⟩ = some ⟨some ⟨34, by omega⟩, (none, false, false), Function.update S 8 []⟩ := by
      simp [FinTM2.step, TM2.step, univM, univProg, h8, uO, uS]; rfl
    have hdr := runDrainAll false (Function.update S 8 [])
    exact eMono (eChain (eStep hs) hdr) (by rw [sum_fin11, sum_fin11]; simp [h8]; omega)
  | succ q =>
    cases q with
    | zero =>
      have hs : univM.step ⟨some ⟨32, by omega⟩, v, S⟩ = some ⟨some ⟨34, by omega⟩, (none, false, true), Function.update S 8 []⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h8, uO, uS, Function.update_idem]; rfl
      have hdr := runDrainAll true (Function.update S 8 [])
      exact eMono (eChain (eStep hs) hdr) (by rw [sum_fin11, sum_fin11]; simp [h8]; omega)
    | succ q =>
      have hs : univM.step ⟨some ⟨32, by omega⟩, v, S⟩ =
          some ⟨some ⟨34, by omega⟩, (none, false, false), Function.update S 8 (List.replicate q true)⟩ := by
        simp [FinTM2.step, TM2.step, univM, univProg, h8, List.replicate_succ, uO, uS, Function.update_idem]; rfl
      have hdr := runDrainAll false (Function.update S 8 (List.replicate q true))
      exact eMono (eChain (eStep hs) hdr) (by rw [sum_fin11, sum_fin11]; simp [h8]; omega)

set_option maxHeartbeats 800000 in
private lemma isPolyTime_V : IsPolyTime V := by
  let T : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 2 + 200
  refine isPolyTime_of_nonempty univM (Equiv.refl Bool) (Equiv.refl Bool) T (fun ⟨y, pi⟩ => ?_)
  unfold TM2OutputsInTime
  have hmap : ∀ l : List Bool, l.map (Equiv.refl Bool).symm = l := fun l => by simp
  rw [hmap, hmap, univ_initList]; simp only [bitEncode_pair_def, bitEncode_bool_def]
  set N := (delimit (bitEncode y) ++ bitEncode pi).length
  have hN : N = 6 * y.length + 3 * pi.length + 1 := by
    dsimp [N]; simp [length_delimit, bitEncode_list_len]; omega
  have hT : T.eval N = 100 * (N + 1) ^ 2 + 200 := by
    simp [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
  cases hy : undelimit y with
  | none =>
    simp only [V, hy]
    obtain ⟨v', S', hsum, ⟨hp0⟩⟩ := runParsePrefNone (none, false, false) y (bitEncode pi)
      (uInitStk (delimit (bitEncode y) ++ bitEncode pi)) (by simp [uInitStk]) hy
    refine ⟨eMono (eChain hp0 (runDrainFail v' S')) ?_⟩
    have hsum0 : ∑ k : Fin 11, (uInitStk (delimit (bitEncode y) ++ bitEncode pi) k).length = N := by
      rw [sum_fin11]; simp [uInitStk, N]
    rw [hT]; nlinarith
  | some px =>
    rcases px with ⟨pref, x⟩
    have hy_eq := undelimit_eq_some_iff hy
    have hylen : y.length = 2 * pref.length + x.length + 1 := by
      rw [hy_eq]; simp [length_delimit]; omega
    let S0 := uInitStk (delimit (bitEncode y) ++ bitEncode pi)
    have hp0 := runParsePrefSome (none, false, false) pref x (bitEncode pi) S0 (by simp [S0, uInitStk, hy_eq])
    let S1 := Function.update (Function.update S0 0 (delimit (bitEncode x) ++ bitEncode pi)) 9 (pref.reverse ++ S0 9)
    have hp1 := runParseX (uO (none, false, false) (some false)) x (bitEncode pi) S1 (by simp [S1])
    let S2 := Function.update (Function.update S1 0 (bitEncode pi)) 3 (x.reverse ++ S1 3)
    have hp2 := runUMove 9 10 (by decide) ⟨2, by omega⟩ ⟨3, by omega⟩ rfl (uO (uO (none, false, false) (some false)) (some false)) S2
    let S3 : ∀ _ : Fin 11, List Bool := fun k =>
      if k = 0 then bitEncode pi else if k = 3 then x.reverse else if k = 10 then pref else []
    let v3 : Uσ := uO (uO (uO (none, false, false) (some false)) (some false)) none
    have hS3 : Function.update (Function.update S2 9 []) 10 ((S2 9).reverse ++ S2 10) = S3 := by
      funext k; fin_cases k <;> simp [S3, S2, S1, S0, uInitStk]
    have hS2_9 : (S2 9).length = pref.length := by simp [S2, S1, S0, uInitStk]
    have hpre3 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
        (some ⟨some ⟨3, by omega⟩, v3, S3⟩) (2 * pref.length + x.length + 3) := by
      have h := eChain hp0 (eChain hp1 hp2); rw [hS3] at h
      exact eMono h (by omega)
    cases hpref : undelimit pref with
    | none =>
      cases hpi : undelimit pi
      all_goals
        simp only [V, hy, hpi, hpref]
        obtain ⟨v', S', hsum, ⟨hp3⟩⟩ := runPopDelPlainNone 10 9 (by decide) ⟨3, by omega⟩ ⟨4, by omega⟩ rfl v3 pref S3 (by simp [S3]) hpref
        refine ⟨eMono (eChain hpre3 (eChain hp3 (runDrainFail v' S'))) ?_⟩
        have hsum3 : ∑ k : Fin 11, (S3 k).length = 3 * pi.length + x.length + pref.length := by
          rw [sum_fin11]; simp [S3, bitEncode_list_len]
        rw [hT]; nlinarith
    | some tr =>
      rcases tr with ⟨tbl, rest⟩
      have hpref_eq := undelimit_eq_some_iff hpref
      have hpreflen : pref.length = 2 * tbl.length + rest.length + 1 := by
        rw [hpref_eq]; simp [length_delimit]; omega
      have hp3 := runPopDelPlainSome 10 9 (by decide) ⟨3, by omega⟩ ⟨4, by omega⟩ rfl v3 tbl rest S3 (by simp [S3, hpref_eq])
      let S4 : ∀ _ : Fin 11, List Bool := fun k =>
        if k = 0 then bitEncode pi else if k = 3 then x.reverse else if k = 9 then tbl.reverse else if k = 10 then rest else []
      have hS4 : Function.update (Function.update S3 10 rest) 9 (tbl.reverse ++ S3 9) = S4 := by
        funext k; fin_cases k <;> simp [S4, S3]
      have hpre4 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
          (some ⟨some ⟨4, by omega⟩, uO v3 (some false), S4⟩) (2 * pref.length + x.length + tbl.length + 4) := by
        have h := eChain hpre3 hp3; rw [hS4] at h
        exact eMono h (by omega)
      cases hrest : undelimit rest with
      | none =>
        cases hpi : undelimit pi
        all_goals
          simp only [V, hy, hpi, hpref, hrest]
          obtain ⟨v', S', hsum, ⟨hp4⟩⟩ := runPopDelPlainNone 10 2 (by decide) ⟨4, by omega⟩ ⟨5, by omega⟩ rfl (uO v3 (some false)) rest S4 (by simp [S4]) hrest
          refine ⟨eMono (eChain hpre4 (eChain hp4 (runDrainFail v' S'))) ?_⟩
          have hsum4 : ∑ k : Fin 11, (S4 k).length = 3 * pi.length + x.length + tbl.length + rest.length := by
            rw [sum_fin11]; simp [S4, bitEncode_list_len]
          rw [hT]; nlinarith
      | some bp =>
        rcases bp with ⟨blk, pad⟩
        have hrest_eq := undelimit_eq_some_iff hrest
        have hrestlen : rest.length = 2 * blk.length + pad.length + 1 := by
          rw [hrest_eq]; simp [length_delimit]; omega
        let v4 : Uσ := uO v3 (some false)
        have hp4 := runPopDelPlainSome 10 2 (by decide) ⟨4, by omega⟩ ⟨5, by omega⟩ rfl v4 blk pad S4 (by simp [S4, hrest_eq])
        let S5 := Function.update (Function.update S4 10 pad) 2 (blk.reverse ++ S4 2)
        have hp5 := runUDrain 10 ⟨5, by omega⟩ ⟨6, by omega⟩ rfl (uO v4 (some false)) S5
        let S6 := Function.update S5 10 []
        have hp6 := runUMove 9 1 (by decide) ⟨6, by omega⟩ ⟨7, by omega⟩ rfl (uO (uO v4 (some false)) none) S6
        let v7 : Uσ := uO (uO (uO v4 (some false)) none) none
        let S7 : ∀ _ : Fin 11, List Bool := fun k =>
          if k = 0 then bitEncode pi else if k = 1 then tbl else if k = 2 then blk.reverse else if k = 3 then x.reverse else []
        have hS7 : Function.update (Function.update S6 9 []) 1 ((S6 9).reverse ++ S6 1) = S7 := by
          funext k; fin_cases k <;> simp [S7, S6, S5, S4]
        have hS5_10 : (S5 10).length = pad.length := by simp [S5]
        have hS6_9 : (S6 9).length = tbl.length := by simp [S6, S5, S4]
        have hpre7 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
            (some ⟨some ⟨7, by omega⟩, v7, S7⟩)
            (2 * pref.length + x.length + 2 * tbl.length + blk.length + pad.length + 7) := by
          have h := eChain hpre4 (eChain hp4 (eChain hp5 hp6)); rw [hS7] at h
          exact eMono h (by omega)
        cases hpi : undelimit pi with
        | none =>
          simp only [V, hy, hpi]
          obtain ⟨v', S', hsum, ⟨hp7⟩⟩ := runParseWNone v7 pi S7 (by simp [S7]) hpi
          refine ⟨eMono (eChain hpre7 (eChain hp7 (runDrainFail v' S'))) ?_⟩
          have hsum7 : ∑ k : Fin 11, (S7 k).length = 3 * pi.length + tbl.length + blk.length + x.length := by
            rw [sum_fin11]; simp [S7, bitEncode_list_len]
          rw [hT]; nlinarith
        | some wc =>
          rcases wc with ⟨w, clk⟩
          have hpi_eq := undelimit_eq_some_iff hpi
          have hpilen : pi.length = 2 * w.length + clk.length + 1 := by
            rw [hpi_eq]; simp [length_delimit]; omega
          have hp7 := runParseWSome v7 w clk S7 (by simp [S7, hpi_eq])
          let S8 := Function.update (Function.update S7 0 (bitEncode clk)) 4 (w.reverse ++ S7 4)
          have hp8 := runParseClk (uO v7 (some false)) clk S8 (by simp [S8])
          let v9 : Uσ := uO (uO v7 (some false)) none
          let S9 : ∀ _ : Fin 11, List Bool := fun k =>
            if k = 1 then tbl else if k = 2 then blk.reverse else if k = 3 then x.reverse
            else if k = 4 then w.reverse else if k = 5 then clk.reverse else []
          have hS9 : Function.update (Function.update S8 0 []) 5 (clk.reverse ++ S8 5) = S9 := by
            funext k; fin_cases k <;> simp [S9, S8, S7]
          have hpre9 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
              (some ⟨some ⟨9, by omega⟩, v9, S9⟩)
              (2 * pref.length + x.length + 2 * tbl.length + blk.length + pad.length + w.length + clk.length + 9) := by
            have h := eChain hpre7 (eChain hp7 hp8); rw [hS9] at h
            exact eMono h (by omega)
          have hcmp := runCmpWX v9 w.reverse x.reverse S9 (by simp [S9]) (by simp [S9])
          by_cases hwx : w.length ≤ x.length
          · simp only [List.length_reverse, hwx, ↓reduceIte] at hcmp
            obtain ⟨hp9⟩ := hcmp
            let S10 := Function.update (Function.update (Function.update (Function.update S9 4 []) 3 (x.reverse.drop w.length))
              10 (w.reverse.reverse ++ S9 10)) 9 ((x.reverse.take w.length).reverse ++ S9 9)
            have hp10 := runUMove 10 4 (by decide) ⟨10, by omega⟩ ⟨11, by omega⟩ rfl (uO v9 none) S10
            let S11 := Function.update (Function.update S10 10 []) 4 ((S10 10).reverse ++ S10 4)
            have hp11 := runUMove 9 3 (by decide) ⟨11, by omega⟩ ⟨12, by omega⟩ rfl (uO (uO v9 none) none) S11
            let v12 : Uσ := uO (uO (uO v9 none) none) none
            have hS12 : Function.update (Function.update S11 9 []) 3 ((S11 9).reverse ++ S11 3) = S9 := by
              funext k; fin_cases k <;> simp [S11, S10, S9]
            have hS10_10 : (S10 10).length = w.length := by simp [S10, S9]
            have hS11_9 : (S11 9).length = w.length := by simp [S11, S10, S9, hwx]
            have hpre12 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
                (some ⟨some ⟨12, by omega⟩, v12, S9⟩)
                (2 * pref.length + x.length + 2 * tbl.length + blk.length + pad.length + 4 * w.length + clk.length + 12) := by
              have h := eChain hpre9 (eChain hp9 (eChain hp10 hp11)); rw [hS12] at h
              exact eMono h (by omega)
            have hp12 := runEncW v12 w S9 (by simp [S9])
            let S13 := Function.update (Function.update S9 4 []) 9 (false :: bitEncode w ++ S9 9)
            have hp13 := runEncX (uO v12 none) x.reverse (false :: bitEncode w) S13 (by simp [S13, S9]) (by simp [S13, S9])
            let S14 := Function.update (Function.update S13 3 []) 9 (x.reverse.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ (false :: bitEncode w))
            have hp14 := runUMove 9 10 (by decide) ⟨14, by omega⟩ ⟨15, by omega⟩ rfl (uO (uO v12 none) none) S14
            let v15 : Uσ := uO (uO (uO v12 none) none) none
            let pairBits := bitEncode (x, w)
            have hpair_eq : x.reverse.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ (false :: bitEncode w) = pairBits := by
              dsimp [pairBits]; rw [List.reverse_reverse, bitEncode_pair_def, delimit_bitEncode_eq_flatMap, List.append_assoc]; rfl
            let S15 : ∀ _ : Fin 11, List Bool := fun k =>
              if k = 1 then tbl else if k = 2 then blk.reverse else if k = 5 then clk.reverse
              else if k = 10 then pairBits.reverse else []
            have hS14_9eq : S14 9 = pairBits := by
              simp only [S14, Function.update_apply, ↓reduceIte]; exact hpair_eq
            have hS15 : Function.update (Function.update S14 9 []) 10 ((S14 9).reverse ++ S14 10) = S15 := by
              rw [hS14_9eq]; funext k; fin_cases k <;> simp [S15, S14, S13, S9]
            have hS14_9 : (S14 9).length = pairBits.length := congrArg List.length hS14_9eq
            have hpre15 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
                (some ⟨some ⟨15, by omega⟩, v15, S15⟩)
                (2 * pref.length + 2 * x.length + 2 * tbl.length + blk.length + pad.length + 5 * w.length + clk.length + pairBits.length + 15) := by
              have h := eChain hpre12 (eChain hp12 (eChain hp13 hp14)); rw [hS15] at h
              exact eMono h (by simp only [List.length_reverse]; omega)
            obtain ⟨v18, ⟨hp15⟩⟩ := runBlkEncode v15 pairBits.reverse blk.reverse S15 (by simp [S15]) (by simp [S15]) (by simp [S15])
            let S18 := Function.update (Function.update S15 10 []) 7 (encodeInputTape blk.reverse.length pairBits.reverse.reverse ++ S15 7)
            have hp18 := runUDrain 2 ⟨18, by omega⟩ ⟨19, by omega⟩ rfl v18 S18
            let v19 : Uσ := uO v18 none
            let initTape := encodeInputTape blk.length pairBits
            let S19 : ∀ _ : Fin 11, List Bool := fun k =>
              if k = 1 then tbl else if k = 5 then clk.reverse else if k = 7 then initTape else []
            have hS19 : Function.update S18 2 [] = S19 := by
              funext k; fin_cases k <;> simp [S19, S18, S15, initTape]
            have hS18_2 : (S18 2).length = blk.length := by simp [S18, S15]
            have hpre19 : EvalsToInTime univM.step ⟨some ⟨0, by omega⟩, (none, false, false), S0⟩
                (some ⟨some ⟨19, by omega⟩, v19, S19⟩)
                (2 * pref.length + 2 * x.length + 2 * tbl.length + 2 * blk.length + pad.length + 5 * w.length + clk.length +
                  pairBits.length + pairBits.length * (2 * blk.length + 3) + 17) := by
              have h := eChain hpre15 (eChain hp15 hp18); rw [hS19] at h
              exact eMono h (by simp only [List.length_reverse]; omega)
            have hloop := runSimLoop v19 tbl 0 [] initTape clk.reverse S19 (Nat.zero_le _)
              (by simp [S19]) (by simp [S19]) (by simp [S19]) (by simp [S19]) (by simp [S19])
              (by simp [S19]) (by simp [S19]) (by simp [S19]) (by simp [S19])
            rcases hloop with ⟨hqfin, hlrfin, v32, ⟨hrun⟩⟩
            simp only [List.length_reverse, List.length_nil, zero_add] at hqfin hlrfin
            simp only [List.length_reverse] at hrun
            let finCfg := (ubtmStep tbl)^[clk.length] (0, [], initTape)
            let S32 := Function.update (Function.update (Function.update (Function.update S19 5 []) 6 finCfg.2.1) 7 finCfg.2.2) 8 (List.replicate finCfg.1 true)
            have hchk := runCheckAccept v32 finCfg.1 S32 (by simp [S32])
            have hV : V (y, pi) = decide (finCfg.1 = 1) := by
              simp [V, hy, hpi, hpref, hrest, hwx, ubtmRun, initTape, pairBits, finCfg]; rfl
            rw [hV]
            have hpair_len : pairBits.length = 6 * x.length + 3 * w.length + 1 := by
              dsimp [pairBits]; simp [bitEncode_pair_def, length_delimit, bitEncode_list_len]; omega
            have hinit_len : initTape.length = (blk.length + 2) * pairBits.length := by
              dsimp [initTape]
              have hlen : ∀ l : List Bool, (encodeInputTape blk.length l).length = (blk.length + 2) * l.length := by
                intro l; induction l with
                | nil => simp [encodeInputTape]
                | cons b bs ih => cases b <;> simp [encodeInputTape, ih] <;> ring
              exact hlen pairBits
            refine ⟨eMono (eChain hpre19 (eChain hrun hchk)) ?_⟩
            have hsumfin : ∑ k : Fin 11, (S32 k).length ≤ tbl.length + initTape.length + 2 * clk.length + tbl.length := by
              rw [sum_fin11]; simp [S32, S19]; dsimp only [finCfg]; omega
            have hq1 : pairBits.length * (2 * blk.length + 3) ≤ N * (2 * N + 3) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hq2 : initTape.length ≤ (N + 2) * N := by
              rw [hinit_len]; exact Nat.mul_le_mul (by omega) (by omega)
            have hq3 : clk.length * (10 * tbl.length + 30) ≤ N * (10 * N + 30) :=
              Nat.mul_le_mul (by omega) (by omega)
            rw [hT]
            nlinarith only [hN, hylen, hpreflen, hrestlen, hpilen, hpair_len, hsumfin, hq1, hq2, hq3]
          · simp only [List.length_reverse, hwx, ↓reduceIte] at hcmp
            obtain ⟨v', S', hsum, ⟨hp9⟩⟩ := hcmp
            have hV : V (y, pi) = false := by simp [V, hy, hpi, hpref, hrest, hwx]
            rw [hV]
            refine ⟨eMono (eChain hpre9 (eChain hp9 (runDrainFail v' S'))) ?_⟩
            have hsum9 : ∑ k : Fin 11, (S9 k).length = tbl.length + blk.length + x.length + w.length + clk.length := by
              rw [sum_fin11]; simp [S9]
            rw [hT]
            nlinarith only [hN, hylen, hpreflen, hrestlen, hpilen, hsum, hsum9]

private lemma U_mem_NP : U ∈ NP := by
  refine ⟨pU, V, isPolyTime_V, fun y => ?_⟩
  simp [U]

end UnivVerifierProof

/- ### Part 5: 1-step constant-prefix `FinTM2`, `FinTM2 → UBTM` soundness/completeness, and `OMA.solution` -/

section LinearReduction

open Turing.TM2 Turing.TM2.Stmt StateTransition

private def pushRevPrefix : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Unit
  | [] => halt
  | b :: bs => push () (fun _ => b) (pushRevPrefix bs)

private lemma stepAux_pushRevPrefix (bits s : List Bool) :
    TM2.stepAux (pushRevPrefix bits) () (fun _ : Unit => s) =
      ⟨none, (), fun _ : Unit => bits.reverse ++ s⟩ := by
  induction bits generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [pushRevPrefix, TM2.stepAux, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hu : Function.update (fun _ : Unit => s) () (b :: s) = fun _ : Unit => b :: s := by
      funext k; cases k; simp
    rw [hu, ih (b :: s)]

private abbrev prefixM (pref : List Bool) : FinTM2 where
  K := Unit; k₀ := (); k₁ := (); Γ _ := Bool; Λ := Unit; main := (); σ := Unit; initialState := ()
  m _ := pushRevPrefix (bitEncode (delimit pref)).reverse

private lemma prefix_computable_in_time (pref : List Bool) :
    ∃ c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (fun x : List Bool => delimit pref ++ x),
      ∀ n : ℕ, c.time n ≤ 1 := by
  refine ⟨⟨⟨prefixM pref, Equiv.refl Bool, Equiv.refl Bool⟩, fun _ => 1, fun x => ?_⟩, fun _ => le_rfl⟩
  unfold TM2OutputsInTime
  have hinit : initList (prefixM pref) (bitEncode x) = ⟨some (), (), fun _ => bitEncode x⟩ := by
    cases h : initList (prefixM pref) (bitEncode x); simp only [initList, prefixM] at h; cases h; rfl
  have hhalt : haltList (prefixM pref) (bitEncode (delimit pref ++ x)) =
      ⟨none, (), fun _ => bitEncode (delimit pref ++ x)⟩ := by
    cases h : haltList (prefixM pref) (bitEncode (delimit pref ++ x)); simp only [haltList, prefixM] at h; cases h; rfl
  change EvalsToInTime (prefixM pref).step (initList (prefixM pref) ((bitEncode x).map id))
    (some (haltList (prefixM pref) ((bitEncode (delimit pref ++ x)).map id))) 1
  rw [List.map_id, List.map_id, hinit, hhalt]
  refine eStep ?_
  change some (TM2.stepAux (pushRevPrefix (bitEncode (delimit pref)).reverse) () (fun _ => bitEncode x)) = _
  rw [stepAux_pushRevPrefix, List.reverse_reverse, bitEncode_list_append]; rfl

private lemma blockSim_multiStep (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (isAcc isRej : Fin (s + 1) → Bool)
    (k : ℕ) (hkpos : 0 < k) (q : Fin (s + 1)) (T₁ : ℤ → Fin (a + 3)) (pos : ℤ) (left right : List Bool)
    (st0 : BSt s a) (hst0 : st0 = .read q ⟨0, by omega⟩ 0 ∨ (q = 0 ∧ st0 = .start))
    (hrep : TapeRep (blockTape a T₁) (pos * (a + 2 : ℕ)) left right)
    (hno_early : ∀ j < k,
      let r := (stepOf s a δ)^[j] (q, T₁, pos)
      isAcc r.1 = false ∧ isRej r.1 = false) :
    let tbl := compileTable s a δ isAcc isRej
    let r := (stepOf s a δ)^[k] (q, T₁, pos)
    ∃ D : ℕ, D ≤ 3 * (a + 2) * k ∧
      (∀ t < D, ((ubtmStep tbl)^[t] (bStEnc s a st0, left, right)).1 ≠ 1) ∧
      let fin := (ubtmStep tbl)^[D] (bStEnc s a st0, left, right)
      if isAcc r.1 then fin.1 = 1
      else if isRej r.1 then fin.1 = 2
      else fin.1 = bStEnc s a (.read r.1 ⟨0, by omega⟩ 0) ∧
           TapeRep (blockTape a r.2.1) (r.2.2 * (a + 2 : ℕ)) fin.2.1 fin.2.2 := by
  induction k generalizing q T₁ pos left right st0 with
  | zero => exact (Nat.not_lt_zero _ hkpos).elim
  | succ k ih =>
    have hstep := blockSim_oneStep s a δ isAcc isRej q T₁ pos left right st0 hst0 hrep
    rcases hstep with ⟨d, hdpos, hdle, hno1, hfin1⟩
    set r1 := stepOf s a δ (q, T₁, pos)
    set tbl := compileTable s a δ isAcc isRej
    set fin1 := (ubtmStep tbl)^[d] (bStEnc s a st0, left, right)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Function.iterate_one]
      exact ⟨d, by omega, hno1, hfin1⟩
    · have h1 := hno_early 1 (by omega)
      simp only [Function.iterate_one] at h1
      have hA1 : isAcc r1.1 = false := h1.1
      have hR1 : isRej r1.1 = false := h1.2
      rw [if_neg (by simp [hA1]), if_neg (by simp [hR1])] at hfin1
      have hno' : ∀ j < k, let r := (stepOf s a δ)^[j] r1; isAcc r.1 = false ∧ isRej r.1 = false := by
        intro j hj
        have := hno_early (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      have hrec := ih (by omega) r1.1 r1.2.1 r1.2.2 fin1.2.1 fin1.2.2 (.read r1.1 ⟨0, by omega⟩ 0) (Or.inl rfl) hfin1.2 hno'
      rcases hrec with ⟨D', hD'le, hno2, hfin2⟩
      have hfin1_eq : fin1 = (bStEnc s a (.read r1.1 ⟨0, by omega⟩ 0), fin1.2.1, fin1.2.2) := by
        cases h : fin1 with
        | mk q1 lr1 =>
          rcases lr1 with ⟨l1, r1'⟩
          rw [h] at hfin1; simp only at hfin1 ⊢; rw [hfin1.1]
      refine ⟨d + D', by nlinarith, ?_, ?_⟩
      · intro t ht
        by_cases htd : t < d
        · exact hno1 t htd
        · rw [show t = d + (t - d) by omega, iter_add]
          change ((ubtmStep tbl)^[t - d] fin1).1 ≠ 1
          rw [hfin1_eq]
          exact hno2 (t - d) (by omega)
      · rw [Function.iterate_succ_apply, iter_add]
        rw [show (ubtmStep tbl)^[d] (bStEnc s a st0, left, right) = (bStEnc s a (.read r1.1 ⟨0, by omega⟩ 0), fin1.2.1, fin1.2.2) from hfin1_eq]
        rw [show (r1.1, r1.2.1, r1.2.2) = r1 from rfl] at hfin2
        exact hfin2

set_option maxHeartbeats 800000 in
private lemma universal_NLIN_reduction
    (L : DecisionProblem)
    (hL : ∃ (a₀ : ℕ) (R : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
        (∀ n : ℕ, c.time n ≤ a₀ * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) :
    ∃ (f : List Bool → List Bool) (b : ℕ),
      (∃ c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f,
        ∀ n : ℕ, c.time n ≤ b * (n + 1)) ∧
      (∀ x : List Bool,
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode (f x)).length ≤
        b * (((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length + 1)) ∧
      ∀ x : List Bool, L x = U (f x) := by
  classical
  rcases hL with ⟨a₀, R, c, htime, hLspec⟩
  let tm := c.tm
  let inA : tm.Γ tm.k₀ ≃ Bool := c.inputAlphabet
  let outA : tm.Γ tm.k₁ ≃ Bool := c.outputAlphabet
  let a := Fintype.card (TrackCell tm)
  have hpos_st : 0 < Fintype.card (SimSt tm) := Fintype.card_pos_iff.2 ⟨.initR⟩
  let s := Fintype.card (SimSt tm) - 1
  have hs1 : s + 1 = Fintype.card (SimSt tm) := by omega
  let eSt0 : SimSt tm ≃ Fin (s + 1) := (Fintype.equivFin (SimSt tm)).trans (finCongr hs1.symm)
  let eSt : SimSt tm ≃ Fin (s + 1) := eSt0.trans (Equiv.swap (eSt0 .initR) 0)
  have heSt_init : eSt .initR = 0 := by simp [eSt]
  let eC : Cell tm ≃ Fin (a + 3) := cellEquiv tm
  let δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3 := fun q sym =>
    let r := simDelta tm inA outA (eSt.symm q) (eC.symm sym)
    (eSt r.1, eC r.2.1, r.2.2)
  let isAcc : Fin (s + 1) → Bool := fun q => decide (eSt.symm q = .done true)
  let isRej : Fin (s + 1) → Bool := fun q => decide (eSt.symm q = .done false)
  let tbl := compileTable s a δ isAcc isRej
  let blk := List.replicate a false
  -- Compute polynomial time constant C₂ bounding UBTM steps on all (x, w) with w.length ≤ x.length
  let M_sz := maxStmtSize tm + 1
  let A_b := a₀ + 1
  let W_c := 10 + 10 * A_b * M_sz
  let T1_c := 25 + 10 * A_b * (M_sz * (2 * W_c + 5)) + (2 * W_c + 2)
  let C2 := 3 * (a + 2) * T1_c + 10
  let pad := List.replicate C2 false
  let pref := delimit tbl ++ delimit blk ++ pad
  let f : List Bool → List Bool := fun x => delimit pref ++ x
  let b := 3 * (delimit pref).length + 1
  refine ⟨f, b, ?_, ?_, ?_⟩
  · obtain ⟨cf, hcf⟩ := prefix_computable_in_time pref
    exact ⟨cf, fun n => by have := hcf n; dsimp [b]; nlinarith⟩
  · intro x
    change (bitEncode (delimit pref ++ x)).length ≤ b * ((bitEncode x).length + 1)
    rw [bitEncode_list_append, List.length_append, bitEncode_list_len, bitEncode_list_len]
    dsimp [b]; nlinarith
  · -- Core equivalence: L x = U (f x)
    -- Step 1: Conjugate `simStep` with `stepOf s a δ` via `(eSt, eC)`
    have hconj_step : ∀ (st : SimSt tm) (T : ℤ → Cell tm) (pos : ℤ),
        let r := simStep tm inA outA (st, T, pos)
        stepOf s a δ (eSt st, eC ∘ T, pos) = (eSt r.1, eC ∘ r.2.1, r.2.2) := by
      intro st T pos
      simp only [simStep, stepOf, δ, Function.comp_apply, Equiv.symm_apply_apply]
      congr 1; congr 1
      funext i; by_cases hi : i = pos
      · subst hi; simp
      · simp [hi]
    have hconj_iter : ∀ (t : ℕ) (st : SimSt tm) (T : ℤ → Cell tm) (pos : ℤ),
        let r := (simStep tm inA outA)^[t] (st, T, pos)
        (stepOf s a δ)^[t] (eSt st, eC ∘ T, pos) = (eSt r.1, eC ∘ r.2.1, r.2.2) := by
      intro t; induction t with
      | zero => intro _ _ _; rfl
      | succ t ih =>
        intro st T pos
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hconj_step, ih]
    have hrawInit_eq : ∀ z : List Bool, (eC ∘ rawInit tm z) =
        fun i => match i with
          | Int.ofNat k => match z[k]? with | some false => ⟨1, by omega⟩ | some true => ⟨2, by omega⟩ | none => 0
          | Int.negSucc _ => 0 := by
      intro z; funext i; cases i with
      | ofNat k =>
        simp only [Function.comp_apply, rawInit, eC, cellEquiv]
        cases z[k]? with
        | none => rfl
        | some b => cases b <;> rfl
      | negSucc _ => rfl
    -- Step 2: For any (x, w) with w.length ≤ x.length, `simStep` reaches `.done (R (x, w))` in `t ≤ T1_c * (x.length + 1)^2` steps!
    have hsim_exact : ∀ (x w : List Bool), w.length ≤ x.length →
        ∃ (t : ℕ) (T' : ℤ → Cell tm) (pos' : ℤ),
          0 < t ∧ t ≤ T1_c * (x.length + 1) ^ 2 ∧
          (∀ j < t,
            let r := (stepOf s a δ)^[j] (0, eC ∘ rawInit tm (bitEncode (x, w)), 0)
            isAcc r.1 = false ∧ isRej r.1 = false) ∧
          (stepOf s a δ)^[t] (0, eC ∘ rawInit tm (bitEncode (x, w)), 0) =
            (eSt (.done (R (x, w))), eC ∘ T', pos') := by
      intro x w hwx
      set z := bitEncode (x, w)
      have hzlen : z.length ≤ 9 * x.length + 1 := by
        dsimp [z]; simp [bitEncode_pair_def, length_delimit, bitEncode_list_len]; omega
      have hRun := c.outputsFun (x, w)
      rcases hRun with ⟨⟨k, hk_eval⟩, hk_le⟩
      have hk_bound : k ≤ A_b * (9 * x.length + 2) := by
        have ht := htime z.length
        have hle : c.time z.length ≤ a₀ * (z.length + 1) := ht
        have : k ≤ c.time z.length := by simpa [z, BitstringEncoding.toEncoding, bitEncode_pair_def, length_delimit] using hk_le
        dsimp [A_b]; nlinarith
      obtain ⟨T_init, hinit_run, hinv_init⟩ := init_spec tm inA outA z
      have hunl0 : unliftStk tm (fun k' =>
          if h : k' = tm.k₀ then h ▸ z.map (fun b => ⟨inA.invFun b, mem_allSyms_of_init tm _⟩) else []) =
          (initList tm (z.map inA.invFun)).stk := by
        funext k'; dsimp only [unliftStk, initList]
        by_cases hk' : k' = tm.k₀
        · subst hk'; simp [List.map_map, Function.comp_def]
        · simp [hk']
      have hk_eval' : (flip bind tm.step)^[k] (some ⟨some tm.main, tm.initialState,
          unliftStk tm (fun k' =>
            if h : k' = tm.k₀ then h ▸ z.map (fun b => ⟨inA.invFun b, mem_allSyms_of_init tm _⟩) else [])⟩) =
          some (haltList tm [outA.invFun (R (x, w))]) := by
        rw [hunl0]
        simpa [z, BitstringEncoding.toEncoding, bitEncode_bool_def, bitEncode_pair_def, initList, FinTM2.step, tm, inA, outA] using hk_eval
      let W := W_c * (x.length + 1)
      have hW : ((z.length : ℤ) - (-1 : ℤ)).toNat + (k + 1) * maxStmtSize tm ≤ W := by
        have h1 : ((z.length : ℤ) - (-1 : ℤ)).toNat = z.length + 1 := by omega
        rw [h1]
        have hms : maxStmtSize tm ≤ M_sz := by dsimp [M_sz]; omega
        have hWdef : W = (10 + 10 * A_b * M_sz) * (x.length + 1) := rfl
        have hA1 : 1 ≤ A_b := by dsimp [A_b]; omega
        have hM1 : 1 ≤ M_sz := by dsimp [M_sz]; omega
        rw [hWdef]; nlinarith
      obtain ⟨t2, T', pos', ht2_le, ht2_run⟩ := evals_spec tm inA outA (R (x, w)) k W
        tm.main tm.initialState T_init (-1) z.length _ hinv_init hW hk_eval'
      have htot_run : (simStep tm inA outA)^[2 * z.length + 2 + t2] (.initR, rawInit tm z, 0) =
          (.done (R (x, w)), T', pos') := by
        rw [iter_add, hinit_run, ht2_run]
      have htot_le : 2 * z.length + 2 + t2 ≤ T1_c * (x.length + 1) ^ 2 := by
        have hms : maxStmtSize tm ≤ M_sz := by dsimp [M_sz]; omega
        have hA1 : 1 ≤ A_b := by dsimp [A_b]; omega
        have hk1 : k + 1 ≤ 10 * A_b * (x.length + 1) := by nlinarith
        have h2W : 2 * W + 5 ≤ (2 * W_c + 5) * (x.length + 1) := by dsimp [W]; nlinarith
        have hprod : (k + 1) * (maxStmtSize tm * (2 * W + 5)) ≤
            (10 * A_b * (M_sz * (2 * W_c + 5))) * (x.length + 1) ^ 2 := by
          have h1 : maxStmtSize tm * (2 * W + 5) ≤ M_sz * ((2 * W_c + 5) * (x.length + 1)) :=
            Nat.mul_le_mul hms h2W
          calc (k + 1) * (maxStmtSize tm * (2 * W + 5))
              ≤ (10 * A_b * (x.length + 1)) * (M_sz * ((2 * W_c + 5) * (x.length + 1))) :=
                Nat.mul_le_mul hk1 h1
            _ = (10 * A_b * (M_sz * (2 * W_c + 5))) * (x.length + 1) ^ 2 := by ring
        have hW2 : 2 * W + 2 ≤ (2 * W_c + 2) * (x.length + 1) ^ 2 := by
          have hx1 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
          have hx0 : 1 ≤ (x.length + 1) ^ 2 := by nlinarith
          dsimp [W]; nlinarith
        have hT1def : T1_c = 25 + 10 * A_b * (M_sz * (2 * W_c + 5)) + (2 * W_c + 2) := rfl
        rw [hT1def]; nlinarith
      -- Find the FIRST step `t ≤ 2 * z.length + 2 + t2` reaching `.done _` (which must equal `.done (R (x, w))`!)
      let P_done (j : ℕ) : Prop := ∃ b', ((simStep tm inA outA)^[j] (.initR, rawInit tm z, 0)).1 = .done b'
      have hex_done : ∃ j, P_done j := ⟨2 * z.length + 2 + t2, R (x, w), by rw [htot_run]⟩
      let t := Nat.find hex_done
      have ht_done : P_done t := Nat.find_spec hex_done
      have ht_le : t ≤ 2 * z.length + 2 + t2 := Nat.find_min' hex_done ⟨R (x, w), by rw [htot_run]⟩
      have ht_min : ∀ j < t, ¬ P_done j := fun j hj => Nat.find_min hex_done hj
      have ht_pos : 0 < t := by
        by_contra h0; have : t = 0 := by omega
        rw [this] at ht_done; rcases ht_done with ⟨b', hb'⟩; simp at hb'
      rcases ht_done with ⟨b', hb'⟩
      cases hr_t : (simStep tm inA outA)^[t] (.initR, rawInit tm z, 0) with
      | mk st_t Tp_t =>
        rcases Tp_t with ⟨T_t, pos_t⟩
        rw [hr_t] at hb'; dsimp only at hb'; subst hb'
        have hb'_eq : b' = R (x, w) := by
          have hrem : (simStep tm inA outA)^[2 * z.length + 2 + t2 - t] (.done b', T_t, pos_t) =
              (.done (R (x, w)), T', pos') := by
            rw [← hr_t, ← iter_add, show t + (2 * z.length + 2 + t2 - t) = 2 * z.length + 2 + t2 by omega, htot_run]
          rw [done_iter] at hrem
          have h1 := congrArg Prod.fst hrem; simp at h1; exact h1
        subst hb'_eq
        refine ⟨t, T_t, pos_t, ht_pos, by omega, ?_, ?_⟩
        · intro j hj
          have hnj := ht_min j hj
          have hcj := hconj_iter j .initR (rawInit tm z) 0
          rw [heSt_init] at hcj; rw [hcj]
          dsimp only [isAcc, isRej]; rw [Equiv.symm_apply_apply]
          constructor
          · simp only [decide_eq_false_iff_not]; intro h; exact hnj ⟨true, h⟩
          · simp only [decide_eq_false_iff_not]; intro h; exact hnj ⟨false, h⟩
        · have hct := hconj_iter t .initR (rawInit tm z) 0
          rw [heSt_init, hr_t] at hct; exact hct
    -- Step 3: Conclude `L x = U (f x)`!
    intro x
    have hpref_undel : undelimit (f x) = some (pref, x) := by simp [f, undelimit_delimit]
    have htbl_undel : undelimit pref = some (tbl, delimit blk ++ pad) := by
      simp [pref, List.append_assoc, undelimit_delimit]
    have hblk_undel : undelimit (delimit blk ++ pad) = some (blk, pad) := by
      simp [undelimit_delimit]
    have hU_iff : U (f x) = true ↔ ∃ w clk : List Bool,
        (delimit w ++ clk).length ≤ pU.eval (f x).length ∧
        w.length ≤ x.length ∧
        (ubtmRun tbl clk.length (encodeInputTape a (bitEncode (x, w)))).1 = 1 := by
      simp only [U, decide_eq_true_eq]
      constructor
      · rintro ⟨pi, hpilen, hV⟩
        cases hpi : undelimit pi with
        | none => simp [V, hpref_undel, hpi] at hV
        | some wc =>
          rcases wc with ⟨w, clk⟩
          have hpi_eq := undelimit_eq_some_iff hpi
          simp only [V, hpref_undel, hpi] at hV
          rw [htbl_undel] at hV
          simp only [hblk_undel, Bool.and_eq_true, decide_eq_true_eq, blk, List.length_replicate] at hV
          exact ⟨w, clk, by rwa [← hpi_eq], hV.1, hV.2⟩
      · rintro ⟨w, clk, hlen, hwx, hrun1⟩
        refine ⟨delimit w ++ clk, hlen, ?_⟩
        simp only [V, hpref_undel, undelimit_delimit]
        rw [htbl_undel]
        simp only [hblk_undel, Bool.and_eq_true, decide_eq_true_eq, blk, List.length_replicate]
        exact ⟨hwx, hrun1⟩
    -- Now prove `L x = true ↔ U (f x) = true`
    have hiff : L x = true ↔ U (f x) = true := by
      rw [hLspec x, hU_iff]
      constructor
      · rintro ⟨w, hwx, hRtrue⟩
        obtain ⟨t, T', pos', htpos, htle, hno_early, hfin_step⟩ := hsim_exact x w hwx
        have hrep0 : TapeRep (blockTape a (eC ∘ rawInit tm (bitEncode (x, w))))
            ((0 : ℤ) * (a + 2 : ℕ)) [] (encodeInputTape a (bitEncode (x, w))) := by
          rw [zero_mul, hrawInit_eq]; exact encodeInputTape_tapeRep a (bitEncode (x, w))
        have hbm := blockSim_multiStep s a δ isAcc isRej t htpos 0 (eC ∘ rawInit tm (bitEncode (x, w))) 0 [] (encodeInputTape a (bitEncode (x, w)))
          .start (Or.inr ⟨rfl, rfl⟩) hrep0 hno_early
        rcases hbm with ⟨D, hDle, _, hDfin⟩
        rw [hfin_step] at hDfin
        have hisAcc : isAcc (eSt (.done (R (x, w)))) = true := by
          simp [isAcc, hRtrue]
        rw [if_pos hisAcc] at hDfin
        have hD_bound : D ≤ C2 * (x.length + 1) ^ 2 := by dsimp [C2]; nlinarith
        have hfx_len : C2 + x.length ≤ (f x).length := by
          dsimp [f, pref, pad]; simp [length_delimit]; omega
        have hfx_x : x.length ≤ (f x).length := by omega
        have hpU_eval : pU.eval (f x).length = 2 * (f x).length + 1 + ((f x).length + 1) ^ 3 := by
          simp [pU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_ofNat, Polynomial.eval_one]
        have hD_cube : D ≤ ((f x).length + 1) ^ 3 := by
          have h1 : C2 * (x.length + 1) ^ 2 ≤ (C2 + x.length + 1) ^ 3 := by
            have h2 : (C2 + x.length + 1) ^ 3 =
                C2 * (x.length + 1) ^ 2 + (C2 ^ 3 + 3 * C2 ^ 2 * (x.length + 1) + 2 * C2 * (x.length + 1) ^ 2 + (x.length + 1) ^ 3) := by ring
            omega
          have h3 : (C2 + x.length + 1) ^ 3 ≤ ((f x).length + 1) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          omega
        refine ⟨w, List.replicate D false, ?_, hwx, ?_⟩
        · rw [hpU_eval]; simp [length_delimit]; omega
        · simp only [ubtmRun, List.length_replicate, bStEnc_start] at hDfin ⊢
          exact hDfin
      · rintro ⟨w, clk, _, hwx, hrun1⟩
        refine ⟨w, hwx, ?_⟩
        by_contra hRfalse
        have hRf : R (x, w) = false := Bool.eq_false_iff.2 hRfalse
        obtain ⟨t, T', pos', htpos, _, hno_early, hfin_step⟩ := hsim_exact x w hwx
        have hrep0 : TapeRep (blockTape a (eC ∘ rawInit tm (bitEncode (x, w))))
            ((0 : ℤ) * (a + 2 : ℕ)) [] (encodeInputTape a (bitEncode (x, w))) := by
          rw [zero_mul, hrawInit_eq]; exact encodeInputTape_tapeRep a (bitEncode (x, w))
        have hbm := blockSim_multiStep s a δ isAcc isRej t htpos 0 (eC ∘ rawInit tm (bitEncode (x, w))) 0 [] (encodeInputTape a (bitEncode (x, w)))
          .start (Or.inr ⟨rfl, rfl⟩) hrep0 hno_early
        rcases hbm with ⟨D, _, hno1, hDfin⟩
        rw [hfin_step] at hDfin
        have hnotAcc : isAcc (eSt (.done (R (x, w)))) = false := by
          simp only [isAcc, Equiv.symm_apply_apply, hRf, decide_eq_false_iff_not]; intro h; cases h
        have hisRej : isRej (eSt (.done (R (x, w)))) = true := by
          simp only [isRej, Equiv.symm_apply_apply, hRf, decide_eq_true_eq]
        rw [if_neg (by simp [hnotAcc]), if_pos hisRej] at hDfin
        simp only [bStEnc_start] at hno1 hDfin
        by_cases hlt : clk.length < D
        · exact hno1 clk.length hlt hrun1
        · have hge : clk.length = D + (clk.length - D) := by omega
          unfold ubtmRun at hrun1
          rw [hge, iter_add] at hrun1
          cases hD : (ubtmStep tbl)^[D] (0, [], encodeInputTape a (bitEncode (x, w))) with
          | mk qD lrD =>
            rcases lrD with ⟨lD, rD⟩
            rw [hD] at hDfin hrun1; dsimp only at hDfin
            subst hDfin
            have h2 := ubtm_reject_loop s a δ isAcc isRej (clk.length - D) lD rD
            dsimp [tbl] at hrun1
            rw [h2] at hrun1; cases hrun1
    exact Bool.eq_iff_iff.2 hiff

end LinearReduction

end OMA.UniversalNLIN

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R10.H2 :=
  ⟨OMA.UniversalNLIN.U, OMA.UniversalNLIN.U_mem_NP, OMA.UniversalNLIN.universal_NLIN_reduction⟩
