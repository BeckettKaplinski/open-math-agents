import OMAReductions.R_g_tree_edit_distance_quadratic_R1

-- Credit: @iKzN
/-!
Decompose a Tai mapping into maximal matched subtree pairs and their interiors.
Conversely, assemble independent interior witnesses along an ordered chain.
This preserves the set of attainable savings, including nonoptimal values.
-/

open OMA.S_g_tree_edit_distance_quadratic Finset
open scoped Classical

namespace TreeBlocks

private def Valid (T U : LTree) (x : ℕ × ℕ) : Prop :=
  x.1 < T.size ∧ x.2 < U.size

private def Desc (T U : LTree) (x y : ℕ × ℕ) : Prop :=
  T.isAnc x.1 y.1 ∧ U.isAnc x.2 y.2

private def Inside (T U : LTree) (p x : ℕ × ℕ) : Prop :=
  p = (T.size, U.size) ∨ Desc T U p x

private def LeftOf (T U : LTree) (x y : ℕ × ℕ) : Prop :=
  x.1 < y.1 ∧ x.2 < y.2 ∧ ¬ T.isAnc x.1 y.1 ∧ ¬ U.isAnc x.2 y.2

private def ChainOK (T U : LTree) (p : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ A, Valid T U x ∧ Inside T U p x) ∧
  (A : Set (ℕ × ℕ)).Pairwise (fun x y => LeftOf T U x y ∨ LeftOf T U y x)

private def gain (T U : LTree) (x : ℕ × ℕ) : ℕ :=
  if T.labelAt x.1 = U.labelAt x.2 then 2 else 1

private def Att (T U : LTree) (p : ℕ × ℕ) (z : ℕ) : Prop :=
  ∃ M : Finset (ℕ × ℕ), IsTaiMapping T U M ∧ (∀ x ∈ M, Inside T U p x) ∧
    ∑ x ∈ M, gain T U x = z

private def Compatible (T U : LTree) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 ↔ x.2 = y.2) ∧ (x.1 < y.1 ↔ x.2 < y.2) ∧
  (T.isAnc x.1 y.1 ↔ U.isAnc x.2 y.2)

variable {T U : LTree} {p x y a b : ℕ × ℕ} {M A : Finset (ℕ × ℕ)}

private lemma trans_anc {i j k : ℕ} (h : T.isAnc i j) (g : T.isAnc j k) : T.isAnc i k := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, ?_⟩
  intro l il lk
  rcases le_or_gt l j with lj|jl
  · exact h.2.2 _ il lj
  · exact h.2.1.trans (g.2.2 _ jl lk)

private lemma descend (h : Desc T U p x) (g : Desc T U x y) : Desc T U p y :=
  ⟨trans_anc h.1 g.1, trans_anc h.2 g.2⟩

private lemma strict (h : Valid T U x) (hi : Inside T U x y) : Desc T U x y :=
  Or.resolve_left hi (by rintro rfl; exact lt_irrefl _ h.1)

private lemma separate {i j k l : ℕ} (h : i < j) (hn : ¬ T.isAnc i j)
    (a : k = i ∨ T.isAnc i k) (b : l = j ∨ T.isAnc j l) :
    k < l ∧ ¬ T.isAnc k l := by
  have stop {v} (hiv : T.isAnc i v) (hjv : j ≤ v) : False :=
    hn ⟨h, hiv.2.2 j h hjv, fun r ir rj => hiv.2.2 r ir (rj.trans hjv)⟩
  have hkj : k < j := by
    rcases a with rfl|a
    · exact h
    · exact lt_of_not_ge (stop a)
  have hjl : j ≤ l := b.elim (fun h => h.ge) (fun h => h.1.le)
  refine ⟨hkj.trans_le hjl, fun e => ?_⟩
  rcases a with rfl|a
  · exact stop e hjl
  · exact stop (trans_anc a e) hjl

private lemma separated (h : LeftOf T U x y) (ha : a = x ∨ Desc T U x a)
    (hb : b = y ∨ Desc T U y b) : LeftOf T U a b := by
  obtain ⟨l₁,n₁⟩ := separate h.1 h.2.2.1
    (ha.imp (congrArg Prod.fst) And.left) (hb.imp (congrArg Prod.fst) And.left)
  obtain ⟨l₂,n₂⟩ := separate h.2.1 h.2.2.2
    (ha.imp (congrArg Prod.snd) And.right) (hb.imp (congrArg Prod.snd) And.right)
  exact ⟨l₁,l₂,n₁,n₂⟩

private lemma fwd (hx : x.1 < y.1) (hy : x.2 < y.2)
    (h : T.isAnc x.1 y.1 ↔ U.isAnc x.2 y.2) : Compatible T U x y :=
  ⟨iff_of_false hx.ne hy.ne, iff_of_true hx hy, h⟩

private lemma rev (hx : x.1 < y.1) (hy : x.2 < y.2) : Compatible T U y x :=
  ⟨iff_of_false hx.ne' hy.ne', iff_of_false hx.not_gt hy.not_gt,
    iff_of_false (fun q => hx.not_gt q.1) (fun q => hy.not_gt q.1)⟩

private lemma compat (h : IsTaiMapping T U M) (hx : x ∈ M) (hy : y ∈ M) :
    Compatible T U x y :=
  ⟨h.2.1 _ hx _ hy, h.2.2.1 _ hx _ hy, h.2.2.2 _ hx _ hy⟩

private lemma make (hv : ∀ x ∈ M, Valid T U x)
    (h : ∀ x ∈ M, ∀ y ∈ M, Compatible T U x y) : IsTaiMapping T U M :=
  ⟨hv, fun x a y b => (h x a y b).1, fun x a y b => (h x a y b).2.1,
    fun x a y b => (h x a y b).2.2⟩


private lemma attach_tip (vx : Valid T U x) (h : IsTaiMapping T U M)
    (hi : ∀ a ∈ M, Desc T U x a) : IsTaiMapping T U (insert x M) := by
  apply make
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact vx
    · exact h.1 _ ha
  · intro a ha b hb
    rcases mem_insert.mp ha with ea|ma <;> rcases mem_insert.mp hb with eb|mb
    · subst a b
      exact ⟨iff_of_true rfl rfl, iff_of_false (lt_irrefl _) (lt_irrefl _),
        iff_of_false (fun z => lt_irrefl _ z.1) (fun z => lt_irrefl _ z.1)⟩
    · subst a
      exact fwd (hi _ mb).1.1 (hi _ mb).2.1 (iff_of_true (hi _ mb).1 (hi _ mb).2)
    · subst b
      exact rev (hi _ ma).1.1 (hi _ ma).2.1
    · exact compat h ma mb

private lemma split_disjoint (ha : ChainOK T U p A) (F : ℕ × ℕ → Finset (ℕ × ℕ))
    (hf : ∀ x ∈ A, ∀ u ∈ F x, Desc T U x u) :
    (A : Set _).PairwiseDisjoint (fun x => insert x (F x)) := by
  intro x hx y hy hn
  apply disjoint_left.mpr
  intro u hu hv
  have hu' := (mem_insert.mp hu).imp id (hf x hx u)
  have hv' := (mem_insert.mp hv).imp id (hf y hy u)
  rcases ha.2 hx hy hn with h|h
  · exact lt_irrefl _ (separated h hu' hv').1
  · exact lt_irrefl _ (separated h hv' hu').1

private lemma sum_blocks (ha : ChainOK T U p A) (F : ℕ × ℕ → Finset (ℕ × ℕ))
    (hf : ∀ x ∈ A, ∀ u ∈ F x, Desc T U x u) :
    ∑ u ∈ A.biUnion (fun x => insert x (F x)), gain T U u =
    ∑ x ∈ A, (gain T U x + ∑ u ∈ F x, gain T U u) := by
  rw [sum_biUnion (split_disjoint ha F hf)]
  apply sum_congr rfl
  intro x hx
  rw [sum_insert (show x ∉ F x from fun h => lt_irrefl _ (hf x hx x h).1.1)]

private lemma before_outer (h : Compatible T U x y) (l : x.1 < y.1)
    (hn : ¬ Desc T U x y) : LeftOf T U x y :=
  ⟨l, h.2.1.mp l, fun a => hn ⟨a, h.2.2.mp a⟩, fun b => hn ⟨h.2.2.mpr b, b⟩⟩

private lemma decompose {z : ℕ} (h : Att T U p z) :
    ∃ (A : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℕ), ChainOK T U p A ∧
      (∀ x ∈ A, Att T U x (b x)) ∧ ∑ x ∈ A, (gain T U x + b x) = z := by
  obtain ⟨M, hm, hi, rfl⟩ := h
  let A := M.filter fun x => ∀ y ∈ M, ¬ Desc T U y x
  let F := fun x => M.filter fun u => Desc T U x u
  have ha : ChainOK T U p A := by
    constructor
    · intro x hx
      have mx := (mem_filter.mp hx).1
      exact ⟨hm.1 x mx, hi x mx⟩
    · intro x hx y hy ne
      obtain ⟨mx, ox⟩ := mem_filter.mp (show x ∈ A from hx)
      obtain ⟨my, oy⟩ := mem_filter.mp (show y ∈ A from hy)
      rcases lt_trichotomy x.1 y.1 with h|h|h
      · exact Or.inl (before_outer (compat hm mx my) h (oy x mx))
      · exact (ne (Prod.ext h ((compat hm mx my).1.mp h))).elim
      · exact Or.inr (before_outer (compat hm my mx) h (ox y my))
  have hf : ∀ x ∈ A, ∀ u ∈ F x, Desc T U x u :=
    fun _ _ _ hu => (mem_filter.mp hu).2
  have cover : M = A.biUnion (fun x => insert x (F x)) := by
    ext u
    constructor
    · intro hu
      let B := M.filter fun x => u = x ∨ Desc T U x u
      have hb : u ∈ B := mem_filter.mpr ⟨hu, Or.inl rfl⟩
      obtain ⟨x, hx, hmin⟩ := exists_min_image B Prod.fst ⟨u,hb⟩
      obtain ⟨mx, rel⟩ := mem_filter.mp hx
      have outer : x ∈ A := by
        refine mem_filter.mpr ⟨mx, ?_⟩
        intro y my anc
        have d : Desc T U y u := by
          rcases rel with eq|d
          · rw [eq]
            exact anc
          · exact descend anc d
        exact (hmin y (mem_filter.mpr ⟨my, Or.inr d⟩)).not_gt anc.1.1
      exact mem_biUnion.mpr ⟨x, outer, mem_insert.mpr
        (rel.imp id (fun e => mem_filter.mpr ⟨hu,e⟩))⟩
    · intro hu
      obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
      rcases mem_insert.mp ux with rfl|v
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp v).1
  refine ⟨A, fun x => ∑ u ∈ F x, gain T U u, ha, ?_, ?_⟩
  · intro x hx
    refine ⟨F x, ?_, fun u hu => Or.inr (hf x hx u hu), rfl⟩
    exact make (fun u hu => hm.1 u (mem_filter.mp hu).1)
      (fun _ hu _ hv => compat hm (mem_filter.mp hu).1 (mem_filter.mp hv).1)
  · exact (sum_blocks ha F hf).symm.trans (congrArg (fun N => ∑ u ∈ N, gain T U u) cover.symm)

private lemma glue {b : ℕ × ℕ → ℕ} (ha : ChainOK T U p A)
    (h : ∀ x ∈ A, Att T U x (b x)) :
    Att T U p (∑ x ∈ A, (gain T U x + b x)) := by
  unfold Att at h
  choose! F mapF inF valF using h
  have hf : ∀ x ∈ A, ∀ u ∈ F x, Desc T U x u :=
    fun x hx u hu => strict (ha.1 x hx).1 (inF x hx u hu)
  let L := fun x => insert x (F x)
  have each (x) (hx : x ∈ A) : IsTaiMapping T U (L x) :=
    attach_tip (ha.1 x hx).1 (mapF x hx) (hf x hx)
  have member (x) (hx : x ∈ A) (u) (hu : u ∈ L x) : u = x ∨ Desc T U x u :=
    (mem_insert.mp hu).imp id (hf x hx u)
  refine ⟨A.biUnion L, ?_, ?_, ?_⟩
  · apply make
    · intro u hu
      obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
      exact (each x hx).1 u ux
    · intro u hu v hv
      obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
      obtain ⟨y, hy, vy⟩ := mem_biUnion.mp hv
      by_cases eq : x = y
      · subst y
        exact compat (each x hx) ux vy
      rcases ha.2 hx hy eq with e|e
      · have d := separated e (member x hx u ux) (member y hy v vy)
        exact fwd d.1 d.2.1 (iff_of_false d.2.2.1 d.2.2.2)
      · have d := separated e (member y hy v vy) (member x hx u ux)
        exact rev d.1 d.2.1
  · intro u hu
    obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
    rcases member x hx u ux with rfl|d
    · exact (ha.1 _ hx).2
    · exact Or.imp id (fun e => descend e d) (ha.1 x hx).2
  · apply (sum_blocks ha F hf).trans
    exact sum_congr rfl fun x hx => congrArg (gain T U x + ·) (valF x hx)

end TreeBlocks

open TreeBlocks

theorem OMA.solution : OMA.R_g_tree_edit_distance_quadratic_R1.H1 := by
  intro T U
  change ∀ p z, Att T U p z ↔
    ∃ (A : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℕ), ChainOK T U p A ∧
      (∀ x ∈ A, Att T U x (b x)) ∧ ∑ x ∈ A, (gain T U x + b x) = z
  intro p z
  refine ⟨decompose, ?_⟩
  rintro ⟨A, b, ha, h, rfl⟩
  exact glue ha h
