import OMAStatements.S_mo_247518

-- Problem: mo-247518
-- Upstream: https://mathoverflow.net/questions/247518
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- Lemma U: a path in a tree lies in the union of any two walks from a common root to its ends. The outer end edge
-- comes from a farthest generator u outside A1 and A2 jointly: deleting u leaves the hull path-closed.

open SimpleGraph OMA.S_mo_247518

variable {G : SimpleGraph V} {A : Set V}

open Classical in
theorem U (g : G.IsTree) {a b r z} {p : G.Walk a b} (h : p.IsPath) (q : G.Walk r a) (s : G.Walk r b)
    (k : z ∈ p.support) : z ∈ q.support ∨ z ∈ s.support := by
  rw [(g.existsUnique_path a b).unique h (q.reverse.append s).bypass_isPath] at k
  simpa using Walk.support_bypass_subset_support _ k

theorem E (h : PathClosed G A) u v : EndEdge G A u v ↔ OnlyNeighbor G A u v := by
  refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun c =>
    ⟨fun k w i j => ?_, fun k z i n p j => ?_⟩
  · simpa [c.ne', eq_comm] using k w i j.ne' j.toWalk j.isPath_toWalk
  · cases p with
    | nil => cases n rfl
    | cons d q => simp [← k _ (h a i _ j (by simp)) d]

open Classical in
theorem D (g : G.IsTree) (h : PathClosed G A) u (a : u ∈ A) (b : ∃ z ∈ A, z ≠ u) :
    PathClosed G (A \ {u}) ↔ ∃! v, EndEdge G A u v := by
  simp_rw [E h]
  constructor
  · intro c
    obtain ⟨z, i, n⟩ := b
    obtain ⟨p, j⟩ := g.connected.exists_isPath u z
    cases p with
    | nil => cases n rfl
    | @cons _ v _ d q =>
      have e := h a i _ j (z := v) (by simp)
      have F w (k : w ∈ A) (l : G.Adj u w) : w = v := by
        by_contra m
        exact (c ⟨k, l.ne'⟩ ⟨e, d.ne'⟩ (.cons l.symm d.toWalk) (by simp [d.ne, l.ne', m]) (z := u) (by simp)).2 rfl
      exact ⟨v, ⟨a, e, d, F⟩, fun w k => F w k.2.1 k.2.2.1⟩
  · rintro ⟨v, c, -⟩ x y i j p k z l
    refine ⟨h i.1 j.1 p k l, ?_⟩
    rintro rfl
    have e := ((E h _ _).2 c).2.2.2
    exact (p.take_spec l ▸ k).ne_of_mem_support_of_append c.2.2.1.ne' (by simpa using e x i.1 i.2 _ (k.takeUntil l).reverse) (e y j.1 j.2 _ (k.dropUntil l)) rfl

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_247518.main := by
  refine fun G g => ⟨fun A => E, fun A => D g, fun S B C f n b c s => ?_⟩
  have H : PathClosed G (hull G S) := fun x y i j p k z l B a b => a (i B a b) (j B a b) p k l
  have K : S ⊆ hull G S := fun x h _ _ k => k h
  have P := g.connected.exists_isPath
  have I : PathClosed G (B ∩ C) := fun x y i j p k z l => ⟨b i.1 j.1 p k l, c i.2 j.2 p k l⟩
  have N u v B C (b : PathClosed G B) (c : PathClosed G C) (s : S ⊆ B ∪ C) (e : EndEdge G (hull G S) u v) (i : u ∈ B) (j : u ∉ C) : (B ∩ C).Nonempty → v ∈ B := by
    intro ⟨t, k, l⟩
    obtain ⟨z, m, o⟩ := n.exists_ne u
    obtain ⟨p, hp⟩ := P u z
    have w := e.2.2.2 z (K m) o p hp
    obtain h | h := s m
    · exact b i h p hp w
    obtain ⟨q, hq⟩ := P t u
    obtain ⟨r, hr⟩ := P t z
    by_contra x
    have y h := x (b k i q hq h)
    exact j (c l (c l h r hr ((U g hp q r w).resolve_left y)) _ (hq.concat y e.2.2.1) (by simp))
  constructor
  · intro u v e
    have : u ∈ S := by
      by_contra h
      have := (D g H u e.1 ⟨v, e.2.1, e.2.2.1.ne'⟩).2 ⟨v, e, fun w k => ((E H _ _).1 e).2.2.2 _ k.2.1 k.2.2.1⟩
      exact (e.1 _ this fun x k => ⟨K k, fun i => h (i ▸ k)⟩).2 rfl
    refine ⟨this, fun h => ?_⟩
    obtain i | i := s this
    · have j := fun j => h ⟨i, j⟩
      exact .inl ⟨⟨i, j⟩, N u v _ _ b c s e i j⟩
    · have j := fun j => h ⟨j, i⟩
      exact .inr ⟨⟨i, j⟩, Set.inter_comm .. ▸ N u v _ _ c b (Set.union_comm .. ▸ s) e i j⟩
  refine ⟨fun h => ?_, fun ⟨u, v, e, h⟩ k => h (e.1 _ I k)⟩
  obtain ⟨s, i, j⟩ := Set.not_subset.1 h
  obtain ⟨r, k, l, m⟩ : ∃ r ∈ S, r ≠ s ∧ ∀ w ∈ S, w ∈ B ∩ C → r ∈ B ∩ C := by
    by_cases h : ∃ r ∈ S, r ∈ B ∩ C
    · obtain ⟨r, k, l⟩ := h
      exact ⟨r, k, fun h => j (h ▸ l), fun _ _ _ => l⟩
    · obtain ⟨r, k, l⟩ := n.exists_ne s
      exact ⟨r, k, l, fun w a b => (h ⟨w, a, b⟩).elim⟩
  obtain ⟨u, a, o⟩ := (S \ (B ∩ C)).exists_max_image (G.dist r) (f.subset Set.sdiff_subset) ⟨s, i, j⟩
  have T {Q} (h : ∀ x ∈ Q, ∀ p : G.Walk r x, p.IsPath → ∀ z ∈ p.support, z ∈ Q) : PathClosed G Q := by
    intro x y i j p k z l
    obtain ⟨q, hq⟩ := P r x
    obtain ⟨t, ht⟩ := P r y
    exact (U g k q t l).elim (h x i q hq z) (h y j t ht z)
  have R : r ≠ u := by
    rintro rfl
    exact ((o s ⟨i, j⟩).trans_eq dist_self).not_gt (g.connected.pos_dist_of_ne l)
  have W x (h : x ∈ hull G S) : ∀ p : G.Walk r x, p.IsPath → u ∈ p.support → x = u := by
    refine h {x | ∀ p : G.Walk r x, p.IsPath → u ∈ p.support → x = u} (T fun x h p i z j q k l => ?_) fun x h p i j => ?_
    · by_contra m
      rw [(g.existsUnique_path r z).unique k (i.takeUntil j)] at l
      obtain rfl := h p i (p.support_takeUntil_subset_support _ l)
      exact Walk.endpoint_notMem_support_takeUntil i j (Ne.symm m) l
    · by_contra y
      by_cases q : x ∈ B ∩ C
      · exact a.2 (I (m x h q) q p i j)
      obtain ⟨t, ht, v⟩ := g.connected.exists_path_of_dist r x
      rw [(g.existsUnique_path r x).unique i ht] at j
      have := Walk.length_takeUntil_lt_length j (Ne.symm y)
      have := dist_le (t.takeUntil u j)
      have := o x ⟨h, q⟩
      omega
  obtain ⟨v, e, _⟩ := (D g H u (K a.1) ⟨r, K k, R⟩).1 (T fun x h p i z j => ⟨H (K k) h.1 p i j, fun l => h.2 (W x h.1 p i (l ▸ j))⟩)
  exact ⟨u, v, e, a.2⟩
