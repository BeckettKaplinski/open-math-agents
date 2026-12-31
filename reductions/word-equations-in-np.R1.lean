import OMAStatements.S_word_equations_in_np

-- Reduction word-equations-in-np.R1 of Is satisfiability of word equations in NP?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_word_equations_in_np_R1

open OMA.S_word_equations_in_np

/-!
Give lengths in binary once per variable occurrence. With lengths fixed,
an offset of a variable is the same vertex at every occurrence. The equalities
between the two expansions must separate the two constant vertices.

The prescribed-length approach is due to Plandowski and Rytter,
Application of Lempel-Ziv Encodings to the Solution of Word Equations,
section 2 and Theorems 3 and 12. The period argument in Kumabe and Uezato,
Word equation is in XP, 2612.03778v2, sections 2.1 and 2.2, motivates
the elimination below. We need a polynomial exponent uniform in the
occurrence count. Their bound for fixed numbers of variables alone does not give this.
-/

/-- Open uniform period estimate. Count n variable occurrences including
multiplicity. Only one variable needs a period of the indicated size.
The equal-length rigidity and the separation of starts are justified below.
This would strengthen the dependence on the parameter in the direction
needed from Lemma 4 of Kumabe and Uezato. -/
def H1 : Prop :=
  ∃ P : Polynomial ℕ, ∀ (n : ℕ) (l r : List Sym) (σ : ℕ → List Bool),
    ((l ++ r).filterMap (fun s => match s with
      | Sym.letter _ => none
      | Sym.var i => some i)).length ≤ n →
    subst σ l = subst σ r →
    (∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) →
    (∀ i, Sym.var i ∈ l ++ r → σ i ≠ []) →
    (∃ i, Sym.var i ∈ l ++ r) →
    (∀ τ, subst τ l = subst τ r → (∀ i, (σ i).length = (τ i).length) →
      subst σ l = subst τ l) →
    (∀ i, Sym.var i ∈ l ++ r → ∀ a b c d : List Bool,
      subst σ l = a ++ σ i ++ b → subst σ l = c ++ σ i ++ d →
      a.length < c.length → a.length + ((l ++ r).length + 1) < c.length) →
    ∃ i p : ℕ, Sym.var i ∈ l ++ r ∧ 0 < p ∧
      (σ i).drop p = (σ i).take ((σ i).length - p) ∧
      p ≤ ((l ++ r).length + 1) * 2 ^ P.eval n

/-- Repetitions at the smallest positive period. The estimate sought here
is deliberately coarse. Compare Lemma 3 in Kumabe and Uezato, where their
number of distinct variables is bounded by our occurrence budget. -/
def H2 : Prop :=
  ∃ P : Polynomial ℕ, ∀ (n : ℕ) (l r : List Sym) (σ : ℕ → List Bool),
    ((l ++ r).filterMap (fun s => match s with
      | Sym.letter _ => none
      | Sym.var i => some i)).length ≤ n →
    subst σ l = subst σ r →
    (∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) →
    (∀ i, Sym.var i ∈ l ++ r → σ i ≠ []) →
    ∀ i p : ℕ, Sym.var i ∈ l ++ r → 0 < p →
      (σ i).drop p = (σ i).take ((σ i).length - p) →
      (∀ j q : ℕ, Sym.var j ∈ l ++ r → 0 < q →
        (σ j).drop q = (σ j).take ((σ j).length - q) → p ≤ q) →
      (σ i).length ≤ ((l ++ r).length + 1 + p) * 2 ^ P.eval n

/-- Deterministic check for prescribed lengths, including well-formedness.
Here d is encoded at the variable occurrences in order, so repeated names
must receive consistent lengths. The expansions specify the graph only.
A polynomial implementation must avoid materializing them in general. -/
def H3 : Prop :=
  ∃ V : List Bool → Bool, PolyTimeBool V ∧ ∀ x w, V (pair x w) = true ↔
    ∃ (l r : List Sym) (d : ℕ → ℕ), x = encode l r ∧
      w = (l ++ r).flatMap (fun s => match s with
        | Sym.letter _ => []
        | Sym.var i => code (d i)) ∧
      let g : Sym → List (Bool ⊕ ℕ × ℕ) := fun s => match s with
        | .letter c => [.inl c]
        | .var i => (List.range (d i)).map (fun k => .inr (i,k))
      (l.flatMap g).length = (r.flatMap g).length ∧
        ¬Relation.EqvGen (fun a b => (a,b) ∈ (l.flatMap g).zip (r.flatMap g))
          (.inl false) (.inl true)

/-- Equality after labelling can be checked on all the paired positions. -/
lemma aligned_iff {α : Type} (f : α → Bool) (u v : List α) :
    u.map f = v.map f ↔ u.length = v.length ∧
      ∀ a b, (a,b) ∈ u.zip v → f a = f b := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq, ih, List.length_cons,
        Nat.succ.injEq, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨e, el, h⟩
        refine ⟨el, ?_⟩
        rintro x y (⟨rfl,rfl⟩ | hm)
        · exact e
        · exact h _ _ hm
      · rintro ⟨el,h⟩
        exact ⟨h _ _ (Or.inl ⟨rfl,rfl⟩), el, fun x y m => h x y (Or.inr m)⟩

/-- A component colouring exists exactly when opposite constants are separate.
Colour the component of the second constant true and all other components false. -/
lemma separated_iff {α : Type} (u v : List α) (a b : α) :
    (u.length = v.length ∧
      ¬Relation.EqvGen (fun x y => (x,y) ∈ u.zip v) a b) ↔
    ∃ f : α → Bool, f a = false ∧ f b = true ∧ u.map f = v.map f := by
  classical
  let R : α → α → Prop := fun x y => (x,y) ∈ u.zip v
  constructor
  · rintro ⟨hlen, h⟩
    let f : α → Bool := fun x => decide (Relation.EqvGen R x b)
    refine ⟨f, decide_eq_false h, decide_eq_true (.refl b), ?_⟩
    refine (aligned_iff f u v).2 ⟨hlen, ?_⟩
    intro x y e
    have t : Relation.EqvGen R x y := .rel _ _ e
    have he : Relation.EqvGen R x b ↔ Relation.EqvGen R y b :=
      ⟨fun p => .trans _ _ _ (.symm _ _ t) p, fun p => .trans _ _ _ t p⟩
    simp only [f, he]
  · rintro ⟨f,ha,hb,h⟩
    obtain ⟨hlen,hpair⟩ := (aligned_iff f u v).1 h
    have inv : ∀ x y, Relation.EqvGen R x y → f x = f y := by
      intro x y p
      induction p with
      | rel x y e => exact hpair _ _ e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    refine ⟨hlen, fun p => ?_⟩
    have := inv a b p
    simp [ha, hb] at this

/-- Reading a fixed labelling of offsets is ordinary substitution. -/
lemma offsets_map (u : List Sym) (d : ℕ → ℕ)
    (g : Sym → List (Bool ⊕ ℕ × ℕ))
    (gl : ∀ c, g (.letter c) = [.inl c])
    (gv : ∀ i, g (.var i) = (List.range (d i)).map (fun k => .inr (i,k)))
    (f : Bool ⊕ ℕ × ℕ → Bool) (fl : ∀ c, f (.inl c) = c)
    (σ : ℕ → List Bool) (fv : ∀ i, (List.range (d i)).map (fun k => f (.inr (i,k))) = σ i) :
    (u.flatMap g).map f = subst σ u := by
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro s _
  cases s with
  | letter c => simp [gl, fl]
  | var i => simpa [gv, Function.comp_def] using fv i

/-- For arbitrary prescribed lengths, including zero, the graph condition
is necessary and sufficient. No size bound on the lengths enters this lemma. -/
lemma lengths_iff (l r : List Sym) (d : ℕ → ℕ)
    (g : Sym → List (Bool ⊕ ℕ × ℕ))
    (gl : ∀ c, g (.letter c) = [.inl c])
    (gv : ∀ i, g (.var i) = (List.range (d i)).map (fun k => .inr (i,k))) :
    ((l.flatMap g).length = (r.flatMap g).length ∧
      ¬Relation.EqvGen (fun x y => (x,y) ∈ (l.flatMap g).zip (r.flatMap g))
        (.inl false) (.inl true)) ↔
    ∃ σ : ℕ → List Bool, (∀ i, (σ i).length = d i) ∧ subst σ l = subst σ r := by
  rw [separated_iff]
  constructor
  · rintro ⟨f,h₀,h₁,h⟩
    let σ : ℕ → List Bool := fun i => (List.range (d i)).map fun k => f (.inr (i,k))
    have fl : ∀ c, f (.inl c) = c := by rintro (_|_) <;> assumption
    have m := fun u => offsets_map u d g gl gv f fl σ (fun _ => rfl)
    exact ⟨σ, fun i => by simp [σ], (m l).symm.trans (h.trans (m r))⟩
  · rintro ⟨σ,hd,h⟩
    let f : Bool ⊕ ℕ × ℕ → Bool := Sum.elim id fun ik => ((σ ik.1)[ik.2]?).getD false
    have fv : ∀ i, (List.range (d i)).map (fun k => f (.inr (i,k))) = σ i := by
      intro i
      apply List.ext_getElem (by simp [hd])
      intro j _ hj
      simp [f, List.getElem?_eq_getElem hj]
    have m := fun u => offsets_map u d g gl gv f (fun _ => rfl) σ fv
    exact ⟨f, rfl, rfl, (m l).trans (h.trans (m r).symm)⟩

/-- Keep only equal aligned letters. For two blocks of the same length,
preserving that length is possible only if the blocks are identical. -/
lemma agree_blocks (a b : List Bool) :
    ((a.zip b).filterMap (fun p => if p.1 = p.2 then some p.1 else none)).length ≤ a.length ∧
    (a.length = b.length →
      a.length ≤ ((a.zip b).filterMap (fun p => if p.1 = p.2 then some p.1 else none)).length →
      a = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      obtain ⟨h,h'⟩ := ih b
      by_cases hxy : x = y
      · subst y
        simp only [List.zip_cons_cons, List.filterMap_cons, if_true, List.length_cons,
          Nat.succ_le_succ_iff, Nat.succ.injEq, List.cons.injEq, true_and]
        exact ⟨h,h'⟩
      · simp only [List.zip_cons_cons, List.filterMap_cons, if_neg hxy, List.length_cons]
        exact ⟨by omega, fun _ hbad => by omega⟩

lemma agree_subst (σ τ : ℕ → List Bool) (hd : ∀ i, (σ i).length = (τ i).length)
    (u : List Sym) :
    subst (fun i => ((σ i).zip (τ i)).filterMap
        (fun p => if p.1 = p.2 then some p.1 else none)) u =
    ((subst σ u).zip (subst τ u)).filterMap
        (fun p => if p.1 = p.2 then some p.1 else none) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    cases s with
    | letter c => simp [subst] at ih ⊢; exact ih
    | var i =>
      unfold subst at *
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zip_append (hd i),
        List.filterMap_append, ih]

lemma subst_length_eq (σ τ : ℕ → List Bool) (hd : ∀ i, (σ i).length = (τ i).length)
    (u : List Sym) : (subst σ u).length = (subst τ u).length := by
  simp only [subst, List.length_flatMap]
  congr 1
  apply List.map_inj_left.mpr
  rintro (_|i) _
  · rfl
  · exact hd i

/-- If the same lengths gave different common words, erasing disagreements
in each variable would shorten the common word and still solve the equation. -/
lemma shortest_rigid (l r : List Sym) (σ : ℕ → List Bool)
    (h : subst σ l = subst σ r)
    (hmin : ∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length)
    (τ : ℕ → List Bool) (ht : subst τ l = subst τ r)
    (hd : ∀ i, (σ i).length = (τ i).length) :
    subst σ l = subst τ l := by
  let ρ := fun i => ((σ i).zip (τ i)).filterMap
        (fun p => if p.1 = p.2 then some p.1 else none)
  have hr : subst ρ l = subst ρ r := by
    unfold ρ
    rw [agree_subst σ τ hd, agree_subst σ τ hd, h, ht]
  have hl := hmin ρ hr
  unfold ρ at hl
  rw [agree_subst σ τ hd] at hl
  exact (agree_blocks _ _).2 (subst_length_eq σ τ hd l) hl

/-- A uniform cost per occurrence bounds the total cost. -/
lemma flat_bound {α β : Type} (f : α → List β) (u : List α) (b : ℕ)
    (hf : ∀ s ∈ u, (f s).length ≤ b) :
    (u.flatMap f).length ≤ u.length * b := by
  induction u with
  | nil => simp
  | cons s u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)))
      (hf s (List.mem_cons_self ..))

lemma symbols_le (u : List Sym) : u.length ≤ (u.flatMap encodeSym).length := by
  induction u with
  | nil => simp
  | cons s u ih =>
    have hs : 1 ≤ (encodeSym s).length := by
      cases s <;> simp [encodeSym, code]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma input_bound (l r : List Sym) : (l ++ r).length ≤ (encode l r).length := by
  have := symbols_le l
  have := symbols_le r
  simp only [encode, List.length_append]
  omega

lemma value_le (σ : ℕ → List Bool) (u : List Sym) (i : ℕ) (hi : Sym.var i ∈ u) :
    (σ i).length ≤ (subst σ u).length := by
  induction u with
  | nil => simp at hi
  | cons s u ih =>
    simp only [List.mem_cons] at hi
    unfold subst at *
    rw [List.flatMap_cons, List.length_append]
    rcases hi with rfl | hi
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih hi)

lemma code_length_bound (a k : ℕ) (h : a < 2 ^ k) : (code a).length ≤ 2 * k + 2 := by
  have b := flat_bound (fun x : Bool => [true, x]) a.bits 2 (fun _ _ => le_rfl)
  rw [Nat.size_eq_bits_len, Nat.mul_comm] at b
  have hs := Nat.size_le.mpr h
  unfold code
  rw [List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

lemma cert_bound (σ : ℕ → List Bool) (l r : List Sym) (h : subst σ l = subst σ r)
    (k : ℕ) (hk : (subst σ l).length < 2 ^ k) :
    ((l ++ r).flatMap (fun s => match s with
      | Sym.letter _ => []
      | Sym.var i => code (σ i).length)).length ≤ (encode l r).length * (2 * k + 2) := by
  refine le_trans (flat_bound _ _ (2 * k + 2) ?_)
    (Nat.mul_le_mul_right _ (input_bound l r))
  rintro (_|i) hi
  · exact Nat.zero_le _
  · apply code_length_bound
    rcases List.mem_append.mp hi with hl|hr
    · exact lt_of_le_of_lt (value_le σ l i hl) hk
    · rw [h] at hk
      exact lt_of_le_of_lt (value_le σ r i hr) hk

/-- The graph criterion handles both implications, including malformed inputs.
The verifier does not have to check that the solution is shortest. -/
lemma from_log_bound (hV : H3) (p : Polynomial ℕ)
    (hb : ∀ l r, Satisfiable l r → ∃ σ, subst σ l = subst σ r ∧
      (subst σ l).length < 2 ^ p.eval (encode l r).length) :
    InNP WordEqSat := by
  obtain ⟨V, ht, hv⟩ := hV
  refine ⟨V, Polynomial.X * ((Polynomial.C 2) * p + Polynomial.C 2), ht, ?_⟩
  intro x
  let g (d : ℕ → ℕ) : Sym → List (Bool ⊕ ℕ × ℕ) := fun s => match s with
    | .letter c => [.inl c]
    | .var i => (List.range (d i)).map (fun k => .inr (i,k))
  have graph := fun l r d => lengths_iff l r d (g d) (fun _ => rfl) (fun _ => rfl)
  constructor
  · rintro ⟨l,r,rfl,hs⟩
    obtain ⟨σ, he, hm⟩ := hb l r hs
    let d := fun i => (σ i).length
    refine ⟨(l ++ r).flatMap (fun s => match s with
      | Sym.letter _ => []
      | Sym.var i => code (d i)), ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact cert_bound σ l r he _ hm
    · exact (hv _ _).2 ⟨l,r,d,rfl,rfl,(graph l r d).2 ⟨σ,fun _ => rfl,he⟩⟩
  · rintro ⟨w,_,hw⟩
    obtain ⟨l,r,d,hx,_,hg⟩ := (hv _ _).1 hw
    obtain ⟨σ,_,he⟩ := (graph l r d).1 hg
    exact ⟨l,r,hx,σ,he⟩

/-- Count occurrences without using the magnitude of variable names. -/
lemma variable_iff (f : Sym → Option ℕ)
    (fl : ∀ c, f (.letter c) = none) (fv : ∀ i, f (.var i) = some i)
    (u : List Sym) (i : ℕ) : i ∈ u.filterMap f ↔ Sym.var i ∈ u := by
  induction u with
  | nil => simp
  | cons s u ih => cases s <;> simp [fl, fv, ih]

lemma no_variable_length (u : List Sym) (σ : ℕ → List Bool)
    (h : ∀ i, Sym.var i ∉ u) : (subst σ u).length = u.length := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    cases s with
    | var i => exact (h i (List.mem_cons_self ..)).elim
    | letter c =>
      have he := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp [subst] at he ⊢
      exact he

lemma splice_eval (g : Sym → List Sym) (i : ℕ) (w : List Bool)
    (gl : ∀ c, g (.letter c) = [.letter c])
    (gv : ∀ j, g (.var j) = if j = i then w.map Sym.letter else [.var j])
    (u : List Sym) (τ : ℕ → List Bool) :
    subst τ (u.flatMap g) = subst (fun j => if j = i then w else τ j) u := by
  unfold subst
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  cases s with
  | letter c => simp [gl]
  | var j =>
    by_cases hj : j = i
    · simp [gv, hj, List.flatMap_map]
    · simp [gv, hj]

lemma splice_count (f : Sym → Option ℕ)
    (fl : ∀ c, f (.letter c) = none) (fv : ∀ j, f (.var j) = some j)
    (g : Sym → List Sym) (i : ℕ) (w : List Bool)
    (gl : ∀ c, g (.letter c) = [.letter c])
    (gv : ∀ j, g (.var j) = if j = i then w.map Sym.letter else [.var j])
    (u : List Sym) :
    (u.flatMap g).filterMap f = (u.filterMap f).filter (fun j => decide (j ≠ i)) := by
  have empty : (w.map Sym.letter).filterMap f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact fl c
  induction u with
  | nil => rfl
  | cons s u ih =>
    cases s with
    | letter c => simp [gl, fl, ih]
    | var j =>
      rw [List.flatMap_cons, List.filterMap_append, ih]
      by_cases hj : j = i <;> simp [gv, hj, empty, fv]

lemma splice_size (f : Sym → Option ℕ)
    (fl : ∀ c, f (.letter c) = none) (fv : ∀ j, f (.var j) = some j)
    (g : Sym → List Sym) (i : ℕ) (w : List Bool)
    (gl : ∀ c, g (.letter c) = [.letter c])
    (gv : ∀ j, g (.var j) = if j = i then w.map Sym.letter else [.var j])
    (u : List Sym) :
    (u.flatMap g).length ≤ u.length + (u.filterMap f).length * w.length := by
  induction u with
  | nil => simp
  | cons s u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases s with
    | letter c =>
      simp [gl, fl, -List.length_flatMap]
      omega
    | var j =>
      by_cases hj : j = i <;> simp [gv, hj, fv, Nat.succ_mul, -List.length_flatMap] <;> omega

/-- Substitute all occurrences of one variable. Every solution of the new
equation lifts by restoring the fixed value, so shortestness is inherited. -/
lemma splice_step (f : Sym → Option ℕ)
    (fl : ∀ c, f (.letter c) = none) (fv : ∀ j, f (.var j) = some j)
    (l r : List Sym) (σ : ℕ → List Bool)
    (h : subst σ l = subst σ r)
    (hmin : ∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length)
    (i : ℕ) (hi : Sym.var i ∈ l ++ r) :
    ∃ u v : List Sym,
      ((u ++ v).filterMap f).length < ((l ++ r).filterMap f).length ∧
      (u ++ v).length ≤ (l ++ r).length + ((l ++ r).filterMap f).length * (σ i).length ∧
      subst σ u = subst σ l ∧ subst σ u = subst σ v ∧
      ∀ τ, subst τ u = subst τ v → (subst σ u).length ≤ (subst τ u).length := by
  let g : Sym → List Sym := fun s => match s with
    | .letter c => [.letter c]
    | .var j => if j = i then (σ i).map Sym.letter else [.var j]
  have gl : ∀ c, g (.letter c) = [.letter c] := fun _ => rfl
  have gv : ∀ j, g (.var j) = if j = i then (σ i).map Sym.letter else [.var j] := fun _ => rfl
  have se := splice_eval g i (σ i) gl gv
  have fixed : (fun j => if j = i then σ i else σ j) = σ := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have same : ∀ s, subst σ (s.flatMap g) = subst σ s := fun s => by rw [se, fixed]
  refine ⟨l.flatMap g,r.flatMap g,?_,?_,same l,(same l).trans (h.trans (same r).symm),?_⟩
  · rw [← List.flatMap_append, splice_count f fl fv g i (σ i) gl gv]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨i, (variable_iff f fl fv _ _).2 hi, by simp⟩
  · rw [← List.flatMap_append]
    exact splice_size f fl fv g i (σ i) gl gv _
  · intro τ ht
    rw [se, se] at ht
    rw [same, se]
    exact hmin _ ht

/-- The displacement of two copies of a word is a period of that word.
When the copies do not overlap the period equation is vacuous. -/
lemma overlap_period (w a b c d : List Bool)
    (he : a ++ w ++ b = c ++ w ++ d) (h : a.length < c.length) :
    w.drop (c.length - a.length) = w.take (w.length - (c.length - a.length)) := by
  let p := c.length - a.length
  have he' : (w ++ b).drop p = w ++ d := by
    simp only [List.append_assoc] at he
    calc
      _ = ((a ++ (w ++ b)).drop a.length).drop p := by rw [List.drop_left]
      _ = w ++ d := by rw [List.drop_drop, show a.length + p = c.length by unfold p; omega,
                            he, List.drop_left]
  change w.drop p = w.take (w.length - p)
  by_cases hp : p ≤ w.length
  · rw [List.drop_append_of_le_length hp] at he'
    calc
      _ = (w.drop p ++ b).take (w.length - p) := by
        rw [List.take_append_of_le_length (by simp), ← List.length_drop, List.take_length]
      _ = _ := by rw [he', List.take_append_of_le_length (Nat.sub_le _ _)]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hp), List.drop_eq_nil_of_le (le_of_not_ge hp)]

/-- If the separation premise fails, a nearby copy supplies the bound
directly. Otherwise apply the period estimate to the rigid solution. -/
lemma period_witness (h₁ : H1) :
    ∃ P : Polynomial ℕ, ∀ (n : ℕ) (l r : List Sym) (σ : ℕ → List Bool),
      ((l ++ r).filterMap (fun s => match s with
        | Sym.letter _ => none
        | Sym.var i => some i)).length ≤ n →
      subst σ l = subst σ r →
      (∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) →
      (∀ i, Sym.var i ∈ l ++ r → σ i ≠ []) →
      (∃ i, Sym.var i ∈ l ++ r) →
      ∃ i p : ℕ, Sym.var i ∈ l ++ r ∧ 0 < p ∧
        (σ i).drop p = (σ i).take ((σ i).length - p) ∧
        p ≤ ((l ++ r).length + 1) * 2 ^ P.eval n := by
  obtain ⟨P, hp⟩ := h₁
  refine ⟨P, ?_⟩
  intro n l r σ hn h hm he hv
  by_cases hs : ∀ i, Sym.var i ∈ l ++ r → ∀ a b c d : List Bool,
      subst σ l = a ++ σ i ++ b → subst σ l = c ++ σ i ++ d →
      a.length < c.length → a.length + ((l ++ r).length + 1) < c.length
  · exact hp n l r σ hn h hm he hv (shortest_rigid l r σ h hm) hs
  · push Not at hs
    obtain ⟨i,hi,a,b,c,d,h₁',h₂',hlt,hclose⟩ := hs
    refine ⟨i,c.length - a.length,hi,by omega,
      overlap_period _ _ _ _ _ (h₁'.symm.trans h₂') hlt, ?_⟩
    exact le_trans (show c.length - a.length ≤ (l ++ r).length + 1 by omega)
      (Nat.le_mul_of_pos_right _ (by positivity))

/-- Choose the least positive period over all occurring variables, after
dealing directly with empty values. This yields just one affordable value. -/
lemma short_value (h₁ : H1) (h₂ : H2) :
    ∃ A : Polynomial ℕ, ∀ (n : ℕ) (l r : List Sym) (σ : ℕ → List Bool),
      ((l ++ r).filterMap (fun s => match s with
        | Sym.letter _ => none
        | Sym.var i => some i)).length ≤ n →
      subst σ l = subst σ r →
      (∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) →
      (∃ i, Sym.var i ∈ l ++ r) →
      ∃ i, Sym.var i ∈ l ++ r ∧ (σ i).length ≤ ((l ++ r).length + 1) * 2 ^ A.eval n := by
  classical
  obtain ⟨P,hP⟩ := period_witness h₁
  obtain ⟨Q,hQ⟩ := h₂
  refine ⟨P + Q + Polynomial.C 1, ?_⟩
  intro n l r σ hn h hm hv
  by_cases he : ∀ i, Sym.var i ∈ l ++ r → σ i ≠ []
  · obtain ⟨j,q,hj,hq,hper,hb⟩ := hP n l r σ hn h hm he hv
    let good := fun p : ℕ => ∃ i, Sym.var i ∈ l ++ r ∧ 0 < p ∧
      (σ i).drop p = (σ i).take ((σ i).length - p)
    have ex : ∃ p, good p := ⟨q,j,hj,hq,hper⟩
    let p := Nat.find ex
    have best : ∀ t, good t → p ≤ t := fun _ ht => Nat.find_min' ex ht
    obtain ⟨i,hi,hp,hip⟩ := Nat.find_spec ex
    have hsmall : p ≤ ((l ++ r).length + 1) * 2 ^ P.eval n :=
      (best q ⟨j,hj,hq,hper⟩).trans hb
    have hrep := hQ n l r σ hn h hm he i p hi hp hip
      (fun k t hk ht hkt => best t ⟨k,hk,ht,hkt⟩)
    refine ⟨i,hi,hrep.trans ?_⟩
    let S := (l ++ r).length + 1
    calc
      _ ≤ (S * 2 ^ P.eval n + S * 2 ^ P.eval n) * 2 ^ Q.eval n :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) hsmall)
      _ = _ := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, pow_add, pow_one, S]
        ring
  · push Not at he
    obtain ⟨i,hi,he⟩ := he
    exact ⟨i,hi,by rw [he]; exact Nat.zero_le _⟩

lemma step_bound (s t z m a n : ℕ)
    (ht : t ≤ s + m * z) (hz : z ≤ (s + 1) * 2 ^ a) (hm : m ≤ n) :
    t + 1 ≤ (s + 1) * 2 ^ (a + n + 1) := by
  have ha : s + 1 ≤ (s + 1) * 2 ^ a := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ s + 1 + m * z := by omega
    _ ≤ (s + 1) * 2 ^ a + n * ((s + 1) * 2 ^ a) :=
      Nat.add_le_add ha (Nat.mul_le_mul hm hz)
    _ = (s + 1) * 2 ^ a * (n + 1) := by ring
    _ ≤ (s + 1) * 2 ^ a * 2 ^ (n + 1) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = _ := by rw [Nat.add_assoc a, pow_add 2 a (n + 1), Nat.mul_assoc]

/-- Keep n fixed while k counts down. Replacing a variable by letters may
increase the total symbol count, but strictly decreases the occurrence count.
Each step multiplies the size plus one by at most a fixed exponential. -/
lemma iterate_splice (f : Sym → Option ℕ)
    (fl : ∀ c, f (.letter c) = none) (fv : ∀ j, f (.var j) = some j)
    (a n : ℕ)
    (pick : ∀ (l r : List Sym) (σ : ℕ → List Bool),
      ((l ++ r).filterMap f).length ≤ n →
      subst σ l = subst σ r →
      (∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) →
      (∃ i, Sym.var i ∈ l ++ r) →
      ∃ i, Sym.var i ∈ l ++ r ∧ (σ i).length ≤ ((l ++ r).length + 1) * 2 ^ a)
    (k : ℕ) (l r : List Sym) (σ : ℕ → List Bool)
    (hk : ((l ++ r).filterMap f).length ≤ k)
    (hn : ((l ++ r).filterMap f).length ≤ n)
    (h : subst σ l = subst σ r)
    (hm : ∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length) :
    (subst σ l).length + 1 ≤ ((l ++ r).length + 1) * 2 ^ ((a + n + 1) * k) := by
  have stop : ∀ l r : List Sym, (¬∃ i, Sym.var i ∈ l ++ r) →
      (subst σ l).length + 1 ≤ (l ++ r).length + 1 := by
    intro u v h0
    rw [no_variable_length u σ (fun i hi => h0 ⟨i,List.mem_append_left v hi⟩),
      List.length_append]
    omega
  induction k generalizing l r with
  | zero =>
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    apply stop
    rintro ⟨i,hi⟩
    have := List.length_pos_of_mem ((variable_iff f fl fv _ _).2 hi)
    omega
  | succ k ih =>
    by_cases hv : ∃ i, Sym.var i ∈ l ++ r
    · obtain ⟨i,hi,hs⟩ := pick l r σ hn h hm hv
      obtain ⟨u,v,hcount,hsize,heq,hsol,hmin⟩ := splice_step f fl fv l r σ h hm i hi
      rw [← heq]
      have hnext := step_bound _ _ _ _ _ _ hsize hs hn
      calc
        _ ≤ ((u ++ v).length + 1) * 2 ^ ((a + n + 1) * k) :=
          ih u v (by omega) (by omega) hsol hmin
        _ ≤ ((l ++ r).length + 1) * 2 ^ (a + n + 1) * 2 ^ ((a + n + 1) * k) :=
          Nat.mul_le_mul_right _ hnext
        _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm (a + n + 1)]
    · exact (stop l r hv).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma shortest_exists (l r : List Sym) (hs : Satisfiable l r) :
    ∃ σ, subst σ l = subst σ r ∧
      ∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length := by
  classical
  obtain ⟨ρ,hρ⟩ := hs
  have ex : ∃ k : ℕ, ∃ σ, subst σ l = subst σ r ∧ (subst σ l).length = k :=
    ⟨_,ρ,hρ,rfl⟩
  obtain ⟨σ,h,he⟩ := Nat.find_spec ex
  refine ⟨σ,h,fun τ ht => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨τ,ht,rfl⟩

/-- Use the encoded input size as the occurrence budget and as the initial
symbol bound. At most n eliminations therefore cost polynomially many bits. -/
lemma log_size (h₁ : H1) (h₂ : H2) :
    ∃ p : Polynomial ℕ, ∀ l r, Satisfiable l r → ∃ σ, subst σ l = subst σ r ∧
      (subst σ l).length < 2 ^ p.eval (encode l r).length := by
  obtain ⟨A,ha⟩ := short_value h₁ h₂
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨(X + Polynomial.C 1) + (A + X + Polynomial.C 1) * X, ?_⟩
  intro l r hs
  obtain ⟨σ,h,hm⟩ := shortest_exists l r hs
  let f : Sym → Option ℕ := fun s => match s with
    | .letter _ => none
    | .var i => some i
  let n := (encode l r).length
  have hlen : (l ++ r).length ≤ n := input_bound l r
  have hn := (List.length_filterMap_le f (l ++ r)).trans hlen
  have ho := iterate_splice f (fun _ => rfl) (fun _ => rfl) (A.eval n) n (ha n)
    n l r σ hn hn h hm
  refine ⟨σ,h,?_⟩
  simp only [X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [pow_add]
  have hfac : (l ++ r).length + 1 ≤ 2 ^ (n + 1) :=
    (Nat.succ_le_succ hlen).trans Nat.lt_two_pow_self.le
  exact Nat.lt_of_succ_le (ho.trans (Nat.mul_le_mul_right _ hfac))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_word_equations_in_np.main := by
  intro h₁ h₂ h₃
  obtain ⟨p,hp⟩ := log_size h₁ h₂
  exact from_log_bound h₃ p hp

end OMA.R_word_equations_in_np_R1
