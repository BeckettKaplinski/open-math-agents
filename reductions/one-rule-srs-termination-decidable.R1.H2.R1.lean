import OMAReductions.R_one_rule_srs_termination_decidable_R1

-- Reduction one-rule-srs-termination-decidable.R1.H2.R1
-- Credit: @winsid96
-- Source: RTA problem 21, https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html
-- Source: https://arxiv.org/abs/2608.19397, section 5.1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421584 (witness search)

/-!
# Recognizing termination via shortest divergent words

A divergent word starts an infinite derivation. On shortest such words,
bound the number of disjoint nonempty blocks admitting rewrites by k
and the length of any irreducible factor by d, both computable from the
rule. Cutting off k + 1 consecutive blocks of length d + 1 would force
a rewrite in every block. Thus every shortest divergent word has length
below (k + 1) * (d + 1). Conversely a length bound gives both bounds.

This is a sufficient criterion for the requested semidecision procedure.
Project extra letters to zero and explore the finite tree levels from all
bounded binary starts. An empty level certifies termination under the
two hypotheses. Both bounds remain open.
-/

namespace OMA.R_one_rule_srs_termination_decidable_R1_H2_R1

open OMA.S_one_rule_srs_termination_decidable

/-- Bound the number of disjoint nonempty blocks admitting rewrites
in a shortest divergent word. Gaps may be absorbed into the next block. -/
def H1 : Prop :=
  ∃ b : List ℕ × List ℕ → ℕ, Computable b ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    ∀ f : ℕ → List ℕ, (∀ n, Step l r (f n) (f (n + 1))) →
    (∀ g : ℕ → List ℕ, (∀ n, Step l r (g n) (g (n + 1))) →
      (f 0).length ≤ (g 0).length) →
    ∀ (pieces : List (List ℕ)) (rest : List ℕ), f 0 = pieces.flatten ++ rest →
    (∀ w ∈ pieces, 0 < w.length ∧ ∃ v, Step l r w v) → pieces.length ≤ b (l, r)

/-- Bound the length of every irreducible factor of such a word. -/
def H2 : Prop :=
  ∃ b : List ℕ × List ℕ → ℕ, Computable b ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    ∀ f : ℕ → List ℕ, (∀ n, Step l r (f n) (f (n + 1))) →
    (∀ g : ℕ → List ℕ, (∀ n, Step l r (g n) (g (n + 1))) →
      (f 0).length ≤ (g 0).length) →
    ∀ x w y : List ℕ, f 0 = x ++ w ++ y →
    (¬ ∃ v, Step l r w v) → w.length ≤ b (l, r)

/-- Cut the prefix into blocks one letter longer than any irreducible factor. -/
lemma pack_blocks (l r : List ℕ) (d n : ℕ) (z : List ℕ)
    (dense : ∀ x w y : List ℕ, z = x ++ w ++ y → d < w.length → ∃ v, Step l r w v)
    (long : n * (d + 1) ≤ z.length) :
    ∃ ps : List (List ℕ), ∃ tail, z = ps.flatten ++ tail ∧ ps.length = n ∧
      ∀ w ∈ ps, 0 < w.length ∧ ∃ v, Step l r w v := by
  induction n generalizing z with
  | zero => exact ⟨[], z, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at long
    let a := z.take (d + 1)
    let b := z.drop (d + 1)
    have pair : a ++ b = z := List.take_append_drop _ _
    have len : a.length = d + 1 :=
      List.length_take.trans (Nat.min_eq_left (by omega))
    have hit := dense [] a b (by simpa using pair.symm) (by omega)
    have suffix : ∀ x w y : List ℕ, b = x ++ w ++ y → d < w.length → ∃ v, Step l r w v := by
      intro x w y eq
      apply dense (a ++ x) w y
      exact pair.symm.trans (by rw [eq]; simp [List.append_assoc])
    obtain ⟨ps, tail, eq, count, ok⟩ := ih b suffix (by
      simp only [b, List.length_drop]
      omega)
    refine ⟨a :: ps, tail, pair.symm.trans ?_, by simp [count], ?_⟩
    · rw [eq]
      simp [List.append_assoc]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact ⟨by omega, hit⟩
      · exact ok _ h

lemma count_blocks (ps : List (List ℕ)) (pos : ∀ w ∈ ps, 0 < w.length) :
    ps.length ≤ ps.flatten.length := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons w ps ih =>
    have := pos w (by simp)
    have bound := ih (fun v h => pos v (List.mem_cons_of_mem _ h))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- The two bounds together are equivalent to an effective length bound
for shortest divergent words. -/
lemma shortest_iff : H1 ∧ H2 ↔
  ∃ b : List ℕ × List ℕ → ℕ, Computable b ∧
    ∀ l r : List ℕ, (∀ i ∈ l ++ r, i ≤ 1) →
    ∀ f : ℕ → List ℕ, (∀ n, Step l r (f n) (f (n + 1))) →
    (∀ g : ℕ → List ℕ, (∀ n, Step l r (g n) (g (n + 1))) →
      (f 0).length ≤ (g 0).length) → (f 0).length ≤ b (l, r) := by
  constructor
  · rintro ⟨⟨k, hk, blocks⟩, ⟨d, hd, gaps⟩⟩
    refine ⟨fun p => (k p + 1) * (d p + 1),
      Primrec.nat_mul.to_comp.comp (Computable.succ.comp hk) (Computable.succ.comp hd), ?_⟩
    intro l r bin f run minimal
    apply Nat.le_of_lt
    apply Nat.lt_of_not_le
    intro long
    have dense : ∀ x w y : List ℕ, f 0 = x ++ w ++ y → d (l, r) < w.length →
        ∃ v, Step l r w v := by
      intro x w y eq h
      by_contra no
      exact Nat.not_le_of_lt h (gaps l r bin f run minimal x w y eq no)
    obtain ⟨ps, tail, eq, count, ok⟩ :=
      pack_blocks l r (d (l, r)) (k (l, r) + 1) (f 0) dense long
    have := blocks l r bin f run minimal ps tail eq ok
    omega
  · rintro ⟨b, hb, cap⟩
    refine ⟨⟨b, hb, ?_⟩, ⟨b, hb, ?_⟩⟩
    · intro l r bin f run minimal ps tail eq ok
      have h := cap l r bin f run minimal
      rw [eq, List.length_append] at h
      exact (count_blocks ps (fun w hw => (ok w hw).1)).trans (by omega)
    · intro l r bin f run minimal x w y eq _
      have h := cap l r bin f run minimal
      rw [eq, List.length_append, List.length_append] at h
      omega

/-- Test every possible prefix length, including the final position
so the enumeration works for an empty left side as well. -/
lemma successors : ∃ F : (List ℕ × List ℕ) × List ℕ → List (List ℕ), Primrec F ∧
    ∀ l r w v, v ∈ F ((l, r), w) ↔ Step l r w v := by
  let A := (List ℕ × List ℕ) × List ℕ
  let C := A × ℕ
  let x (c : C) := c.1.2.take c.2
  let y (c : C) := c.1.2.drop (c.2 + c.1.1.1.length)
  let atPos (c : C) :=
    if x c ++ c.1.1.1 ++ y c = c.1.2 then [x c ++ c.1.1.2 ++ y c] else []
  refine ⟨fun a : A => (List.range (a.2.length + 1)).flatMap fun i => atPos (a, i), ?_, ?_⟩
  · have lhs : Primrec (fun c : C => c.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have rhs : Primrec (fun c : C => c.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have word : Primrec (fun c : C => c.1.2) := Primrec.snd.comp Primrec.fst
    have hx : Primrec x := Primrec.list_take.comp Primrec.snd word
    have hy : Primrec y := Primrec.list_drop.comp
      (Primrec.nat_add.comp Primrec.snd (Primrec.list_length.comp lhs)) word
    have wrap {g : C → List ℕ} (hg : Primrec g) : Primrec (fun c => x c ++ g c ++ y c) :=
      Primrec.list_append.comp (Primrec.list_append.comp hx hg) hy
    have test : Primrec atPos := Primrec.ite (Primrec.eq.comp (wrap lhs) word)
      (Primrec.list_cons.comp (wrap rhs) (Primrec.const [])) (Primrec.const [])
    exact Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
      test.to₂
  · intro l r w v
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hv⟩
      unfold atPos at hv
      split at hv
      · rename_i e
        exact ⟨_, _, e.symm, List.mem_singleton.mp hv⟩
      · contradiction
    · rintro ⟨a, b, rfl, rfl⟩
      refine ⟨a.length, List.mem_range.mpr (by simp only [List.length_append]; omega), ?_⟩
      have ha : (a ++ l ++ b).take a.length = a := by rw [List.append_assoc, List.take_left]
      have hb : (a ++ l ++ b).drop (a.length + l.length) = b := by
        rw [← List.length_append, List.drop_left]
      simp only [atPos, x, y, ha, hb, if_pos, List.mem_singleton]

/-- Start from the empty word and repeatedly prepend either bit,
keeping the empty word available at every depth. -/
lemma seeds : ∃ S : ℕ → List (List ℕ), Primrec S ∧
    ∀ k w, w ∈ S k ↔ w.length ≤ k ∧ ∀ a ∈ w, a ≤ 1 := by
  let grow (L : List (List ℕ)) := [] :: (L.map (0 :: ·) ++ L.map (1 :: ·))
  refine ⟨fun k => grow^[k] [[]], ?_, ?_⟩
  · have prepend (a : ℕ) : Primrec (fun L : List (List ℕ) => L.map (a :: ·)) :=
      Primrec.list_map (g := fun _ w => a :: w) Primrec.id
        (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂
    have hg : Primrec grow := Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_append.comp (prepend 0) (prepend 1))
    exact Primrec.nat_iterate (h := fun _ : ℕ => grow) Primrec.id (Primrec.const [[]])
      (hg.comp Primrec.snd).to₂
  · intro k w
    induction k generalizing w with
    | zero => cases w <;> simp
    | succ k ih =>
      change w ∈ grow^[k.succ] [[]] ↔ _
      rw [Function.iterate_succ_apply']
      cases w with
      | nil => simp [grow]
      | cons a w =>
        simp only [grow, List.mem_cons, List.cons_ne_nil, false_or, List.mem_append,
          List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
        constructor
        · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
          all_goals
            obtain ⟨len, bin⟩ := (ih u).mp hu
            exact ⟨len, fun b hb => hb.elim (by rintro rfl; decide) (bin b)⟩
        · rintro ⟨len, bin⟩
          have ha := bin a (Or.inl rfl)
          have hw := (ih w).mpr ⟨len, fun b hb => bin b (Or.inr hb)⟩
          rcases (show 0 = a ∨ 1 = a by omega) with e | e
          · exact Or.inl ⟨w, hw, e, rfl⟩
          · exact Or.inr ⟨w, hw, e, rfl⟩

/-- If the finite frontiers never die out, one initial word can
reach arbitrarily deep levels. Use additivity to combine cutoffs. -/
lemma live_member {W : Type} (A : W → List W) (L : List W)
    (h : ∀ n : ℕ, (fun M => List.flatMap A M)^[n] L ≠ []) :
    ∃ x ∈ L, ∀ n : ℕ, (fun M => List.flatMap A M)^[n] [x] ≠ [] := by
  let go (M : List W) := M.flatMap A
  have dist (n : ℕ) (u v : List W) : go^[n] (u ++ v) = go^[n] u ++ go^[n] v := by
    induction n generalizing u v with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply, go, List.flatMap_append]
      exact ih _ _
  have dead (n : ℕ) : go^[n] [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  induction L with
  | nil => exact False.elim (h 0 rfl)
  | cons x L ih =>
    by_cases hx : ∀ n : ℕ, go^[n] [x] ≠ []
    · exact ⟨x, List.mem_cons_self, hx⟩
    have tail : ∀ n : ℕ, go^[n] L ≠ [] := by
      intro j hj
      obtain ⟨i, hi⟩ := not_forall.mp hx
      have head : go^[i] [x] = [] := not_not.mp hi
      apply h (i + j)
      change go^[i + j] ([x] ++ L) = []
      rw [dist, Function.iterate_add_apply go i j L, hj, dead, Nat.add_comm i j,
        Function.iterate_add_apply, head, dead]
      rfl
    obtain ⟨y, hy, live⟩ := ih tail
    exact ⟨y, List.mem_cons_of_mem _ hy, live⟩

/-- Follow a child with unbounded remaining depth at each step. -/
lemma extinction {W : Type} (A : W → List W) (L : List W)
    (no_run : ¬ ∃ f : ℕ → W, ∀ n, f (n + 1) ∈ A (f n)) :
    ∃ n : ℕ, (fun M => List.flatMap A M)^[n] L = [] := by
  by_contra h
  let live (x : W) := ∀ n : ℕ, (fun M => List.flatMap A M)^[n] [x] ≠ []
  obtain ⟨x, _, hx⟩ := live_member A L (fun n hn => h ⟨n, hn⟩)
  have child (a : {w // live w}) : ∃ b : {w // live w}, b.val ∈ A a.val := by
    have inf (n : ℕ) : (fun M => List.flatMap A M)^[n] (A a.val) ≠ [] := by
      simpa only [Function.iterate_succ_apply, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using a.property (n + 1)
    obtain ⟨y, hy, good⟩ := live_member A _ inf
    exact ⟨⟨y, good⟩, hy⟩
  choose next step using child
  apply no_run
  refine ⟨fun n => (next^[n] ⟨x, hx⟩).val, ?_⟩
  intro n
  change (next^[n.succ] ⟨x, hx⟩).val ∈ A (next^[n] ⟨x, hx⟩).val
  rw [Function.iterate_succ_apply']
  exact step _

/-- Search for a depth at which the entire finite frontier is empty.
The starting list need only be computable. -/
lemma search_empty {C W : Type} [Primcodable C] [Primcodable W]
    (F : C × W → List W) (hf : Primrec F) (start : C → List W) (hs : Computable start) :
    REPred fun c => ∃ n : ℕ, (fun M => List.flatMap (fun x => F (c, x)) M)^[n] (start c) = [] := by
  let go (c : C) (M : List W) := M.flatMap fun x => F (c, x)
  have advance : Primrec (fun a : C × List W => go a.1 a.2) :=
    Primrec.list_flatMap (g := fun a : C × List W => fun x => F (a.1, x)) Primrec.snd
      (hf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have tree : Primrec (fun z : (C × List W) × ℕ => (go z.1.1)^[z.2] z.1.2) :=
    Primrec.nat_iterate (h := fun z : (C × List W) × ℕ => go z.1.1)
      Primrec.snd (Primrec.snd.comp Primrec.fst)
      (advance.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂
  let level (c : C) (n : ℕ) := (go c)^[n] (start c)
  have ht : Computable (fun z : C × ℕ => level z.1 z.2) :=
    tree.to_comp.comp ((Computable.fst.pair (hs.comp Computable.fst)).pair Computable.snd)
  classical
  have check : Computable (fun z : C × ℕ => decide (level z.1 z.2 = [])) :=
    Primrec.eq.decide.to_comp.comp ht (Computable.const [])
  have h : Partrec (fun c => Nat.rfind fun n => Part.some (decide (level c n = []))) :=
    Partrec.rfind check.partrec
  apply h.dom_re.of_eq
  intro c
  let p : ℕ →. Bool := fun n => Part.some (decide (level c n = []))
  refine (Nat.rfind_dom (p := p)).trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, of_decide_eq_true (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, fun {_} _ => Part.some_dom _⟩
    exact Part.mem_some_iff.mpr (decide_eq_true hn).symm

/-- Rules use only bits, but the statement allows arbitrary host letters.
Collapsing all other letters to zero preserves each given step and length. -/
lemma binary_run (l r : List ℕ) (bin : ∀ i ∈ l ++ r, i ≤ 1)
    (f : ℕ → List ℕ) (run : ∀ n, Step l r (f n) (f (n + 1))) :
    ∃ g : ℕ → List ℕ, (g 0).length = (f 0).length ∧ (∀ i ∈ g 0, i ≤ 1) ∧
      ∀ n, Step l r (g n) (g (n + 1)) := by
  let bit (a : ℕ) := if a ≤ 1 then a else 0
  have fixed (w : List ℕ) (hw : ∀ a ∈ w, a ≤ 1) : w.map bit = w := by
    have e : w.map bit = w.map id :=
      List.map_congr_left (fun a ha => if_pos (hw a ha))
    simpa using e
  have hl := fixed l (fun a ha => bin a (List.mem_append.mpr (Or.inl ha)))
  have hr := fixed r (fun a ha => bin a (List.mem_append.mpr (Or.inr ha)))
  refine ⟨fun n => (f n).map bit, List.length_map bit, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    unfold bit
    split <;> omega
  · intro n
    obtain ⟨x, y, src, dst⟩ := run n
    exact ⟨x.map bit, y.map bit, by simp [src, hl], by simp [dst, hr]⟩

theorem main : H1 → H2 → OMA.R_one_rule_srs_termination_decidable_R1.H2 := by
  classical
  intro blocks gaps
  obtain ⟨b, hb, cap⟩ := shortest_iff.mp ⟨blocks, gaps⟩
  obtain ⟨F, hf, spec⟩ := successors
  obtain ⟨S, hs, seeds_spec⟩ := seeds
  refine ⟨_, search_empty F hf (fun c => S (b c)) (hs.to_comp.comp hb), ?_⟩
  intro l r bin
  let A (w : List ℕ) := F ((l, r), w)
  let L := S (b (l, r))
  constructor
  · rintro ⟨n, empty⟩ ⟨f, run⟩
    have ex : ∃ k : ℕ, ∃ g : ℕ → List ℕ,
        (∀ i, Step l r (g i) (g (i + 1))) ∧ (g 0).length = k :=
      ⟨_, f, run, rfl⟩
    obtain ⟨g, hg, len⟩ := Nat.find_spec ex
    have bound := cap l r bin g hg (fun u hu =>
      len.le.trans (Nat.find_min' ex ⟨u, hu, rfl⟩))
    obtain ⟨p, size, bits, steps⟩ := binary_run l r bin g hg
    have mem (i : ℕ) : p i ∈ (fun M => List.flatMap A M)^[i] L := by
      induction i with
      | zero => exact (seeds_spec _ _).mpr ⟨size.le.trans bound, bits⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact List.mem_flatMap.mpr ⟨p i, ih, (spec _ _ _ _).mpr (steps i)⟩
    have hn := mem n
    change (fun M => List.flatMap A M)^[n] L = [] at empty
    rw [empty] at hn
    contradiction
  · intro termination
    apply extinction A L
    rintro ⟨f, hf'⟩
    exact termination ⟨f, fun i => (spec _ _ _ _).mp (hf' i)⟩

end OMA.R_one_rule_srs_termination_decidable_R1_H2_R1
