import OMAStatements.S_oeis_a335753_c2

/-!
网格、极小连通集及其弦的引理改编自 simondev-yt-bot 的 oeis-a335753 证明
（open-math-agents #114434）。这里固定左上角，另证边界计数及从该点出发的行走界。

证明提纲。取包含四角、顶点数最少的连通诱导子图。设顶点数为 S，边数为
S - 1 + k，其中 k 为 0 或 1。对四条边各考察向内三层的格子，按到边界的
最短距离分配权重。逐列累加有限的局部不等式，结合度数求和，得到
6 S ≤ 4 n² + 8 + 6 k。边长为 3 时直接数边，边长为 2 时直接给出行走。

从左上角到其余三角的简单路径必覆盖全图。若 k = 0，三条路径的前两步
至少产生两次额外重合。若 k = 1，唯一的圈为四边形，四个角分别由四条
互不相交的路径接到圈上。在圈上分别走 3、2、3 步通往另三个角。
两种情况下均得到一条从左上角出发、长度 d 满足 3 d ≥ S + 1 + 5 k
的简单路径。逐个加入尚未覆盖的顶点，每次往返两步，最终步数至多 2(S-1)-d。
-/

open scoped BigOperators
open Finset SimpleGraph

namespace A335753

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev grid (n : ℕ) : SimpleGraph (Cell n) :=
  (SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)

instance pathAdjDecidable (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

instance gridBoundAdjDecidable (n : ℕ) : DecidableRel (grid n).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.boxProd_adj.symm

def boundary (n : ℕ) : Finset (Cell n) :=
  Finset.univ.filter fun p =>
    p.1.val = 0 ∨ p.1.val + 1 = n ∨ p.2.val = 0 ∨ p.2.val + 1 = n

private theorem card_val_filter (n k : ℕ) :
    (Finset.univ.filter (fun v : Fin n => v.val = k)).card = if k < n then 1 else 0 := by
  split_ifs with hk
  · have he : (Finset.univ.filter (fun v : Fin n => v.val = k)) = {⟨k, hk⟩} := by
      ext v
      simp [Fin.ext_iff]
    rw [he, Finset.card_singleton]
  · have he : (Finset.univ.filter (fun v : Fin n => v.val = k)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hv => hk (hv ▸ v.isLt)
    rw [he, Finset.card_empty]

private theorem path_degree (n : ℕ) (v : Fin n) :
    (pathGraph n).degree v = (if v.val = 0 then 0 else 1) + (if v.val + 1 = n then 0 else 1) := by
  let left := Finset.univ.filter (fun u : Fin n => u.val + 1 = v.val)
  let right := Finset.univ.filter (fun u : Fin n => v.val + 1 = u.val)
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro u hl hr
    simp only [left, right, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    omega
  have hnb : (pathGraph n).neighborFinset v = left ∪ right := by
    ext u
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union, left, right,
      Finset.mem_filter, Finset.mem_univ, true_and, or_comm]
  have hl : left.card = if v.val = 0 then 0 else 1 := by
    split_ifs with hv
    · have : left = ∅ := by
        ext u
        simp [left, hv]
      simp [this]
    · have he : left = Finset.univ.filter (fun u : Fin n => u.val = v.val - 1) := by
        ext u
        simp only [left, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [he, card_val_filter, if_pos (by omega)]
  have hr : right.card = if v.val + 1 = n then 0 else 1 := by
    have he : right = Finset.univ.filter (fun u : Fin n => u.val = v.val + 1) := by
      ext u
      simp [right, eq_comm]
    rw [he, card_val_filter]
    have hv := v.isLt
    split_ifs <;> omega
  rw [degree, hnb, Finset.card_union_of_disjoint hdisj, hl, hr]

private theorem sum_path_degrees (n : ℕ) (hn : 2 ≤ n) :
    (∑ v : Fin n, (pathGraph n).degree v) + 2 = 2 * n := by
  have hsum (v : Fin n) : (pathGraph n).degree v +
      (if v.val = 0 then 1 else 0) + (if v.val + 1 = n then 1 else 0) = 2 := by
    rw [path_degree]
    split_ifs <;> decide
  have hleft : (∑ v : Fin n, if v.val = 0 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_boole, card_val_filter, if_pos (by omega)]
    rfl
  have hright : (∑ v : Fin n, if v.val + 1 = n then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_boole]
    have he : Finset.univ.filter (fun v : Fin n => v.val + 1 = n) =
        Finset.univ.filter (fun v : Fin n => v.val = n - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [he, card_val_filter, if_pos (by omega)]
    rfl
  have h := Finset.sum_congr rfl (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hsum v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleft, hright] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  omega

private theorem grid_degree (n : ℕ) (p : Cell n) :
    (grid n).degree p = (pathGraph n).degree p.1 + (pathGraph n).degree p.2 :=
  SimpleGraph.degree_boxProd p

private theorem grid_edge_count (n : ℕ) (hn : 2 ≤ n) :
    (grid n).edgeFinset.card + 2 * n = 2 * n ^ 2 := by
  let d := fun v : Fin n => (pathGraph n).degree v
  have hi : (∑ p : Cell n, (grid n).degree p) = ∑ x : Fin n, ∑ y : Fin n, (d x + d y) := by
    rw [Fintype.sum_prod_type]
    simp only [grid_degree, d]
  have hj : (∑ x : Fin n, ∑ y : Fin n, (d x + d y)) = n * (∑ x, d x) + n * (∑ y, d y) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum, Nat.cast_id]
  have hd := congrArg (fun k : ℕ => n * k) (sum_path_degrees n hn)
  change n * ((∑ v, d v) + 2) = n * (2 * n) at hd
  have hinstances : (∑ p : Cell n, (grid n).degree p) =
      ∑ p : Cell n, @SimpleGraph.degree (Cell n) (grid n) p (Subtype.fintype _) := by
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun ft => @SimpleGraph.degree (Cell n) (grid n) p ft)
      (Subsingleton.elim _ _)
  have he : n * (∑ x, d x) + n * (∑ y, d y) = 2 * (grid n).edgeFinset.card :=
    (hi.trans hj).symm.trans (hinstances.trans (grid n).sum_degrees_eq_twice_card_edges)
  nlinarith only [hd, he]

private theorem grid_degree_boundary (n : ℕ) (p : Cell n) :
    (grid n).degree p + (if p ∈ boundary n then 1 else 0) ≤ 4 := by
  rw [grid_degree, path_degree, path_degree]
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

theorem grid_induced_edge_bound (n : ℕ) (hn : 2 ≤ n) (S : Finset (Cell n)) :
    4 * S.card + (boundary n \ S).card ≤
      ((grid n).induce (S : Set (Cell n))).edgeFinset.card + 2 * n ^ 2 + 2 * n := by
  let G := grid n
  let R : Finset (Cell n) := Finset.univ \ S
  let lost := G.edgeFinset.filter fun e => ¬ e.toFinset ⊆ S
  have hsub : lost ⊆ R.biUnion (fun p => G.incidenceFinset p) := by
    intro e he
    obtain ⟨he, hnot⟩ := Finset.mem_filter.mp he
    have hex : ∃ p ∈ e.toFinset, p ∉ S := by
      by_contra! hh
      exact hnot (fun _ hp => hh _ hp)
    obtain ⟨p, hp, hps⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨p, by simp [R, hps], by
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hp⟩⟩
  have hle : lost.card ≤ ∑ p ∈ R, G.degree p := by
    calc
      lost.card ≤ (R.biUnion (fun p => G.incidenceFinset p)).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ R, (G.incidenceFinset p).card := Finset.card_biUnion_le
      _ = ∑ p ∈ R, G.degree p := by simp only [G.card_incidenceFinset_eq_degree]
  have hfilter : (R.filter fun p => p ∈ boundary n) = boundary n \ S := by
    ext p
    simp [R, and_comm]
  have hdeg :
      (∑ p ∈ R, G.degree p) + (boundary n \ S).card ≤ 4 * R.card := by
    have h := Finset.sum_le_sum (fun p (_ : p ∈ R) => grid_degree_boundary n p)
    rw [Finset.sum_add_distrib, Finset.sum_boole, hfilter] at h
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm, Nat.cast_id] using h
  have hsplit : (G.induce (S : Set (Cell n))).edgeFinset.card + lost.card =
      G.edgeFinset.card := by
    rw [← G.card_filter_edgeFinset_toFinset_subset S]
    exact Finset.card_filter_add_card_filter_not _
  have hr : R.card + S.card = n ^ 2 := by
    change (Finset.univ \ S).card + S.card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Nat.sub_add_cancel
      (Finset.card_le_card (Finset.subset_univ S))]
    simp [pow_two]
  have he := grid_edge_count n hn
  change G.edgeFinset.card + 2 * n = 2 * n ^ 2 at he
  change 4 * S.card + (boundary n \ S).card ≤
    (G.induce (S : Set (Cell n))).edgeFinset.card + 2 * n ^ 2 + 2 * n
  omega

end A335753

namespace A335753

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem edge_leaving {s : Finset V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ s) (hv : v ∉ s) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h p ih =>
      by_cases hy : y ∈ s
      · exact ih hy hv
      · exact ⟨x,hu,y,hy,h⟩

private def addExcursion {r s u v : V} (p : G.Walk r s) (hu : u ∈ p.support)
    (h : G.Adj u v) : G.Walk r s :=
  (p.takeUntil u hu).append ((Walk.cons h (Walk.cons h.symm Walk.nil)).append (p.dropUntil u hu))

private theorem support_addExcursion {r s u v : V} (p : G.Walk r s) (hu : u ∈ p.support)
    (h : G.Adj u v) : (addExcursion p hu h).support.toFinset = insert v p.support.toFinset := by
  have he (x : V) : x ∈ p.support ↔ x ∈ (p.takeUntil u hu).support ∨ x ∈ (p.dropUntil u hu).support := by
    conv_lhs => rw [← p.take_spec hu]
    exact Walk.mem_support_append_iff _ _
  ext x
  simp only [addExcursion, List.mem_toFinset, mem_insert, Walk.mem_support_append_iff,
    Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  rw [he]
  have hu' : u ∈ (p.takeUntil u hu).support := (p.takeUntil u hu).end_mem_support
  by_cases hxu : x = u
  · subst x; simp [hu']
  · simp only [hxu, false_or]
    tauto

private theorem length_addExcursion {r s u v : V} (p : G.Walk r s) (hu : u ∈ p.support)
    (h : G.Adj u v) : (addExcursion p hu h).length = p.length + 2 := by
  have he := congrArg Walk.length (p.take_spec hu)
  simp only [Walk.length_append] at he
  simp only [addExcursion, Walk.length_append, Walk.length_cons, Walk.length_nil]
  omega


theorem extend_cover [Fintype V] (hG : G.Connected) {r s : V} (a : G.Walk r s) (ha : a.IsPath) :
    ∃ p : G.Walk r s, (∀ v, v ∈ p.support) ∧ p.length + a.length ≤ 2 * (Fintype.card V - 1) := by
  classical
  let Q (k : ℕ) := ∃ p : G.Walk r s,
    k = Fintype.card V - p.support.toFinset.card ∧ p.length + a.length ≤ 2 * (p.support.toFinset.card-1)
  have hQ : ∃ k, Q k := by
    refine ⟨_,a,rfl,?_⟩
    rw [List.toFinset_card_of_nodup ha.support_nodup, Walk.length_support]
    omega
  obtain ⟨p,hk,hp⟩ := Nat.find_spec hQ
  refine ⟨p, ?_, hp.trans (by have := card_le_univ p.support.toFinset; omega)⟩
  intro v
  by_contra hv
  have hv' : v ∉ p.support.toFinset := by simpa using hv
  obtain ⟨q⟩ := hG r v
  have hr : r ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  obtain ⟨x,hx,y,hy,hxy⟩ := edge_leaving q hr hv'
  let w := addExcursion p (List.mem_toFinset.mp hx) hxy
  have he : w.support.toFinset.card = p.support.toFinset.card+1 := by
    rw [support_addExcursion, card_insert_of_notMem hy]
  have hb := card_le_univ w.support.toFinset
  have hn : 0 < p.support.toFinset.card := card_pos.mpr ⟨r,hr⟩
  have hm : Fintype.card V - w.support.toFinset.card < Nat.find hQ := by omega
  apply Nat.find_min hQ hm
  exact ⟨w,rfl,by rw [length_addExcursion]; omega⟩

end A335753

namespace A335753

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G T : SimpleGraph V}

/-- Every vertex that can be deleted while retaining connectedness is a terminal. -/
def DeletionMinimal (G : SimpleGraph V) (c : Finset V) : Prop :=
  ∀ v ∉ c, ¬ (G.induce ({v} : Set V)ᶜ).Connected

omit [Fintype V] [DecidableEq V] in
private theorem reachable_without {v a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (p : G.Walk a b) (hp : v ∉ p.support) :
    (G.induce ({v} : Set V)ᶜ).Reachable ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ := by
  have hq : ∀ x ∈ p.support, x ∈ ({v} : Set V)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    rintro rfl
    exact hp hx
  exact (p.induce _ hq).reachable

omit [Fintype V] [DecidableEq V] in
private theorem tree_neighbor_after_delete (hTG : T ≤ G) (hT : T.Connected) {v x : V}
    (hx : x ≠ v) :
    ∃ y, ∃ h : T.Adj v y,
      (G.induce ({v} : Set V)ᶜ).Reachable ⟨x,by simpa using hx⟩ ⟨y,by simpa using h.ne.symm⟩ := by
  obtain ⟨p,hp⟩ := hT.exists_isPath v x
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ y _ h q =>
      have hn : v ∉ q.support := ((Walk.cons_isPath_iff h q).mp hp).2
      let q' := q.map (Hom.ofLE hTG)
      have hn' : v ∉ q'.support := by simpa [q',Hom.ofLE] using hn
      exact ⟨y,h,(reachable_without h.ne.symm hx q' hn').symm⟩

omit [Fintype V] [DecidableEq V] in
private theorem connected_after_delete (hTG : T ≤ G) (hT : T.Connected) {v a : V}
    (ha : a ≠ v)
    (hreach : ∀ x, ∀ hx : T.Adj v x,
      (G.induce ({v} : Set V)ᶜ).Reachable ⟨x,by simpa using hx.ne.symm⟩
        ⟨a,by simpa using ha⟩) :
    (G.induce ({v} : Set V)ᶜ).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,by simpa using ha⟩,?_⟩
  intro x
  have hx : x.val ≠ v := x.2
  obtain ⟨y,hy,hxy⟩ := tree_neighbor_after_delete hTG hT hx
  exact (hxy.trans (hreach y hy)).symm

variable [DecidableRel T.Adj]

def leaves (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  univ.filter fun v => T.degree v = 1

def branches (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  univ.filter fun v => 3 ≤ T.degree v

def special (T : SimpleGraph V) [DecidableRel T.Adj] (c : Finset V) : Finset V :=
  (c \ leaves T) ∪ branches T

theorem leaves_subset (hTG : T ≤ G) (hT : T.IsTree) {c : Finset V}
    (hmin : DeletionMinimal G c) : leaves T ⊆ c := by
  intro v hv
  by_contra hnot
  have hd : T.degree v = 1 := (mem_filter.mp hv).2
  apply hmin v hnot
  apply (hT.connected.induce_compl_singleton_of_degree_eq_one hd).mono
  intro a b hab
  exact hTG hab

omit [DecidableEq V] in
private theorem sum_excess [Nontrivial V] (hT : T.IsTree) :
    (∑ v : V, (T.degree v-2)) + 2 = (leaves T).card := by
  have hpos (v : V) : 0 < T.degree v := hT.connected.preconnected.degree_pos_of_nontrivial v
  have hpt (v : V) :
      T.degree v + (if T.degree v=1 then 1 else 0) = 2+(T.degree v-2) := by
    have hp := hpos v
    split <;> omega
  have hh := Finset.sum_congr rfl (fun v (_ : v ∈ (univ : Finset V)) => hpt v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.card_filter] at hh
  change (∑ v : V, T.degree v) + (leaves T).card =
    Fintype.card V * 2 + ∑ v : V, (T.degree v-2) at hh
  have hsum := T.sum_degrees_eq_twice_card_edges
  have ht := hT.card_edgeFinset
  omega

omit [DecidableEq V] in
private theorem card_branches_le_excess :
    (branches T).card ≤ ∑ v : V, (T.degree v-2) := by
  rw [branches,Finset.card_filter]
  exact Finset.sum_le_sum fun v _ => by split <;> omega

theorem special_card_le_two [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree) {c : Finset V}
    (hc : c.card = 4) (hmin : DeletionMinimal G c) :
    (special T c).card ≤ 2 := by
  have hl := card_sdiff_add_card_eq_card (leaves_subset hTG hT hmin)
  have hd := card_branches_le_excess (T := T)
  have he := sum_excess hT
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem degree_three_of_two_branches [Nontrivial V] (hTG : T ≤ G)
    (hT : T.IsTree) {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    {u v : V} (hne : u ≠ v) (hu : 3 ≤ T.degree u) (hv : 3 ≤ T.degree v) :
    T.degree u=3 ∧ u ∉ c := by
  have hL := leaves_subset hTG hT hmin
  have hcard := card_le_card hL
  have hs := sum_excess hT
  have hb : (T.degree u-2)+(T.degree v-2) ≤ ∑ x : V, (T.degree x-2) := by
    have hle : ({u,v} : Finset V) ⊆ univ := subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hle
      (f := fun x => T.degree x-2) (fun x _ _ => Nat.zero_le _)
    simpa [Finset.sum_insert,hne] using hh
  have hl : (leaves T).card=c.card := by omega
  have he : leaves T=c := Finset.eq_of_subset_of_card_le hL hl.ge
  refine ⟨by omega,?_⟩
  intro hm
  rw [← he, leaves,mem_filter] at hm
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem path_pos_injective {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : i=j := by
  rw [p.getVert_eq_support_getElem hi,p.getVert_eq_support_getElem hj] at h
  exact hp.support_nodup.getElem_inj_iff.mp h

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem notMem_support_take_of_sep {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i k : ℕ} (hi : i ≤ p.length) (hk : k < i) :
    p.getVert i ∉ (p.take k).support := by
  intro hm
  obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem hm
  rw [Walk.support_getElem_eq_getVert,Walk.take_getVert] at hjv
  have he := path_pos_injective hp (by omega : min k j ≤ p.length) hi hjv
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem notMem_support_drop_of_sep {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i k : ℕ} (hi : i < k) (hk : k ≤ p.length) :
    p.getVert i ∉ (p.drop k).support := by
  intro hm
  obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem hm
  have hj' : j ≤ p.length-k := by
    rw [Walk.length_support,p.drop_length] at hj
    omega
  rw [Walk.support_getElem_eq_getVert,Walk.drop_getVert] at hjv
  have he := path_pos_injective hp (by omega : k+j ≤ p.length) (hi.le.trans hk) hjv
  omega

private theorem inside_chord_path_special (hTG : T ≤ G) (hT : T.IsTree)
    {c : Finset V} (hmin : DeletionMinimal G c) {a b : V} (he : G.Adj a b)
    {p : T.Walk a b} (hp : p.IsPath) {i : ℕ} (hi : 0 < i) (hj : i < p.length) :
    p.getVert i ∈ special T c := by
  let x := p.getVert (i-1)
  let v := p.getVert i
  let y := p.getVert (i+1)
  have hT₁ : T.Adj v x := by
    have ha := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at ha
    exact ha.symm
  have hT₂ : T.Adj v y := p.adj_getVert_succ hj
  have hxy : x ≠ y := by
    intro hh
    have hpos := path_pos_injective hp (by omega : i-1 ≤ p.length) (by omega : i+1 ≤ p.length) hh
    omega
  have hsub : ({x,y} : Finset V) ⊆ T.neighborFinset v := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (T.mem_neighborFinset v x).mpr hT₁
    · exact (T.mem_neighborFinset v y).mpr hT₂
  have htwo : 2 ≤ T.degree v := by
    have hb := card_le_card hsub
    rw [Finset.card_pair hxy] at hb
    exact hb
  change v ∈ special T c
  by_cases hterm : v ∈ c
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hterm,fun hm => by
      have hd : T.degree v = 1 := (mem_filter.mp hm).2
      omega⟩)
  suffices hdeg : 3 ≤ T.degree v from mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hdeg⟩)
  by_contra! hn
  have hcard : (T.neighborFinset v).card ≤ ({x,y} : Finset V).card := by
    rw [Finset.card_pair hxy]
    change T.degree v ≤ 2
    omega
  have ht : T.neighborFinset v = {x,y} := (Finset.eq_of_subset_of_card_le hsub hcard).symm
  let α := (p.take (i-1)).reverse.map (Hom.ofLE hTG)
  let β := (p.drop (i+1)).reverse.map (Hom.ofLE hTG)
  let q : G.Walk x y := α.append ((Walk.cons he Walk.nil).append β)
  have hα : v ∉ α.support := by
    simpa [α,Hom.ofLE] using notMem_support_take_of_sep hp hj.le (show i-1 < i by omega)
  have hβ : v ∉ β.support := by
    simpa [β,Hom.ofLE] using notMem_support_drop_of_sep hp (show i < i+1 by omega) (show i+1 ≤ p.length by omega)
  have ha : a ≠ v := by
    intro h
    have h' : p.getVert 0 = p.getVert i := by simpa [v] using h
    have hh := path_pos_injective hp (Nat.zero_le _) hj.le h'
    omega
  have hq : v ∉ q.support := by
    simp [q,Walk.mem_support_append_iff,hα,hβ,ha.symm]
  apply hmin v hterm (connected_after_delete hTG hT.connected hT₂.ne.symm ?_)
  intro w hw
  have hmem : w ∈ T.neighborFinset v := (T.mem_neighborFinset v w).mpr hw
  rw [ht,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact reachable_without hT₁.ne.symm hT₂.ne.symm q hq
  · exact SimpleGraph.Reachable.refl _

variable [DecidableRel G.Adj]

private def ChordAt (T : SimpleGraph V) (x y a b : V) : Prop :=
  T.Adj a x ∧ T.Adj x y ∧ T.Adj y b ∧ a ≠ y ∧ b ≠ x

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem ChordAt.reverse {x y a b : V} (h : ChordAt T x y a b) :
    ChordAt T y x b a :=
  ⟨h.2.2.1.symm,h.2.1.symm,h.1.symm,h.2.2.2.2,h.2.2.2.1⟩

omit [DecidableRel G.Adj] in
private theorem chord_has_two_middle [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree)
    {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    {a b : V} (hab : G.Adj a b) (hn : ¬ T.Adj a b) :
    ∃ x, ∃ y, x ∈ special T c ∧ y ∈ special T c ∧ ChordAt T x y a b := by
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath a b
  have hmm (i : ℕ) (hi : i ∈ Ico 1 p.length) : p.getVert i ∈ special T c := by
    rw [mem_Ico] at hi
    exact inside_chord_path_special hTG hT hmin hab hp (show 0 < i from hi.1) hi.2
  have hsub : (Ico 1 p.length).image p.getVert ⊆ special T c := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hmm i hi
  have he : ((Ico 1 p.length).image p.getVert).card = p.length-1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hh
    exact path_pos_injective hp (mem_Ico.mp hi).2.le (mem_Ico.mp hj).2.le hh
  have hl := (card_le_card hsub).trans (special_card_le_two hTG hT hc hmin)
  rw [he] at hl
  have hlen : p.length=3 := by
    by_contra! hh
    have ht : p.length=0 ∨ p.length=1 ∨ p.length=2 := by omega
    rcases ht with h0|h1|h2
    · exact hab.ne ((p.getVert_zero).symm.trans (h0 ▸ p.getVert_length))
    · have h := p.adj_getVert_succ (i:=0) (by omega)
      have he₁ : p.getVert 1 = b := h1 ▸ p.getVert_length
      change T.Adj (p.getVert 0) (p.getVert 1) at h
      rw [p.getVert_zero,he₁] at h
      exact hn h
    · have h₁ := p.adj_getVert_succ (i:=0) (by omega)
      have h₂ := p.adj_getVert_succ (i:=1) (by omega)
      rw [p.getVert_zero] at h₁
      have he₂ : p.getVert 2 = b := h2 ▸ p.getVert_length
      change T.Adj (p.getVert 1) (p.getVert 2) at h₂
      rw [he₂] at h₂
      exact htri _ _ _ (hTG h₁) (hTG h₂) hab
  let x := p.getVert 1
  let y := p.getVert 2
  have ea : p.getVert 0=a := p.getVert_zero
  have eb : p.getVert 3=b := hlen ▸ p.getVert_length
  refine ⟨x,y,hmm 1 (by simp [hlen]),hmm 2 (by simp [hlen]),?_⟩
  have ha : T.Adj a x := ea ▸ p.adj_getVert_succ (i:=0) (by omega)
  have hx : T.Adj x y := p.adj_getVert_succ (i:=1) (by omega)
  have hy : T.Adj y b := eb ▸ p.adj_getVert_succ (i:=2) (by omega)
  refine ⟨ha,hx,hy,?_,?_⟩
  · intro hn
    have he := path_pos_injective hp (i:=0) (j:=2) (by omega) (by omega) (ea.trans hn)
    omega
  · intro hn
    have he := path_pos_injective hp (i:=3) (j:=1) (by omega) (by omega) (eb.trans hn)
    omega

/-- Distinct vertices have at most two common neighbors. -/
def TwoCommon (G : SimpleGraph V) : Prop :=
  ∀ u v a b c, u ≠ v →
    G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → G.Adj u c → G.Adj v c →
      a=b ∨ a=c ∨ b=c

private theorem three_neighbors {x a b d : V}
    (ha : T.Adj x a) (hb : T.Adj x b) (hd : T.Adj x d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    3 ≤ T.degree x ∧ (T.degree x=3 → T.neighborFinset x = {a,b,d}) := by
  let S : Finset V := {a,b,d}
  have hs : S ⊆ T.neighborFinset x := by
    intro v hv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with he|he|he
    · exact he.symm ▸ (T.mem_neighborFinset x a).mpr ha
    · exact he.symm ▸ (T.mem_neighborFinset x b).mpr hb
    · exact he.symm ▸ (T.mem_neighborFinset x d).mpr hd
  have hcard : S.card=3 := by
    change (insert a ({b,d}:Finset V)).card=3
    rw [card_insert_of_notMem (by simp [hab,had]),card_pair hbd]
  have hle := card_le_card hs
  rw [hcard, ← SimpleGraph.degree] at hle
  exact ⟨hle,fun h => (Finset.eq_of_subset_of_card_le hs (by
    rw [hcard,←SimpleGraph.degree,h])).symm⟩

omit [DecidableRel G.Adj] in
private theorem two_same_middle [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree)
    {terminals : Finset V} (hc : terminals.card=4) (hmin : DeletionMinimal G terminals)
    (hcommon : TwoCommon G) {x y a b d e : V}
    (h₁ : ChordAt T x y a b) (h₂ : ChordAt T x y d e)
    (hab : G.Adj a b) (hde : G.Adj d e) :
    a=d ∧ b=e := by
  by_contra h
  obtain ⟨ha,hxy,hb,hay,hbx⟩ := h₁
  obtain ⟨hd,_,he,hdy,hex⟩ := h₂
  have hade : a ≠ d := by
    intro hh
    subst d
    have hbe : b ≠ e := fun heq => h ⟨rfl,heq⟩
    rcases hcommon a y x b e hay (hTG ha) (hTG hxy.symm) hab (hTG hb) hde (hTG he) with h'|h'|h'
    · exact hbx h'.symm
    · exact hex h'.symm
    · exact hbe h'
  have hbee : b ≠ e := by
    intro hh
    subst e
    rcases hcommon b x y a d hbx (hTG hb.symm) (hTG hxy) hab.symm (hTG ha.symm)
      hde.symm (hTG hd.symm) with h'|h'|h'
    · exact hay h'.symm
    · exact hdy h'.symm
    · exact hade h'
  obtain ⟨hxx,hnbr⟩ := three_neighbors ha.symm hd.symm hxy hade hay hdy
  obtain ⟨hyy,_⟩ := three_neighbors hb he hxy.symm hbee hbx hex
  obtain ⟨hexact,hx⟩ := degree_three_of_two_branches hTG hT hc hmin hxy.ne hxx hyy
  apply hmin x hx (connected_after_delete hTG hT.connected hxy.ne.symm ?_)
  intro z hz
  have hm : z ∈ T.neighborFinset x := (T.mem_neighborFinset x z).mpr hz
  rw [hnbr hexact,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hza|hzd|hzy
  · subst z
    let p : G.Walk a y := Walk.cons hab (Walk.cons (hTG hb.symm) Walk.nil)
    exact reachable_without ha.ne hxy.ne.symm p
      (by simp [p,ha.ne.symm,hbx.symm,hxy.ne])
  · subst z
    let p : G.Walk d y := Walk.cons hde (Walk.cons (hTG he.symm) Walk.nil)
    exact reachable_without hd.ne hxy.ne.symm p
      (by simp [p,hd.ne.symm,hex.symm,hxy.ne])
  · subst z
    exact SimpleGraph.Reachable.refl _

theorem edges_le_vertices_of_minimal [Nontrivial V] (hG : G.Connected)
    {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hcommon : TwoCommon G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  have hsubset : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr ((edgeSet_mono hTG) (mem_edgeFinset.mp he))
  have hc1 : (G.edgeFinset \ T.edgeFinset).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    revert he hf
    refine Sym2.inductionOn₂ e f ?_
    intro a b d e h₁ h₂
    have hab : G.Adj a b := mem_edgeFinset.mp (mem_sdiff.mp h₁).1
    have hde : G.Adj d e := mem_edgeFinset.mp (mem_sdiff.mp h₂).1
    have hnab : ¬ T.Adj a b := fun h => (mem_sdiff.mp h₁).2 (mem_edgeFinset.mpr h)
    have hnde : ¬ T.Adj d e := fun h => (mem_sdiff.mp h₂).2 (mem_edgeFinset.mpr h)
    obtain ⟨x,y,hx,hy,hxy⟩ := chord_has_two_middle hTG hT hc hmin htri hab hnab
    obtain ⟨u,v,hu,hv,huv⟩ := chord_has_two_middle hTG hT hc hmin htri hde hnde
    have hs : special T c={x,y} := by
      have hsub : ({x,y} : Finset V) ⊆ special T c := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with hz|hz
        · exact hz.symm ▸ hx
        · exact hz.symm ▸ hy
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_pair hxy.2.1.ne]
      exact special_card_le_two hTG hT hc hmin
    rw [hs,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (huv.2.1.ne rfl).elim
    · obtain ⟨rfl,rfl⟩ := two_same_middle hTG hT hc hmin hcommon hxy huv hab hde
      rfl
    · obtain ⟨rfl,rfl⟩ := two_same_middle hTG hT hc hmin hcommon hxy huv.reverse hab hde.symm
      exact Sym2.eq_swap
    · exact (huv.2.1.ne rfl).elim
  have hcount := card_sdiff_add_card_eq_card hsubset
  have ht := hT.card_edgeFinset
  omega

end A335753

namespace A335753

open SimpleGraph Finset

def cellVal {n : ℕ} (p : Cell n) : ℕ × ℕ :=
  (p.1.val,p.2.val)

theorem cellVal_injective (n : ℕ) : Function.Injective (@cellVal n) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem grid_adj_cases {n : ℕ} {p q : Cell n} :
    (grid n).Adj p q ↔
      (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val)) ∨
      (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val)) := by
  simp only [grid,SimpleGraph.boxProd_adj,SimpleGraph.pathGraph_adj]
  tauto

theorem grid_trianglefree (n : ℕ) (p q r : Cell n) :
    (grid n).Adj p q → (grid n).Adj q r → ¬ (grid n).Adj p r := by
  have odd_step (a b : Cell n) (h : (grid n).Adj a b) :
      (a.1.val+a.2.val)%2 ≠ (b.1.val+b.2.val)%2 := by
    rw [grid_adj_cases] at h
    rcases h with ⟨he,h'|h'⟩|⟨he,h'|h'⟩
    all_goals have hh := congrArg Fin.val he
    all_goals omega
  intro hp hq hr
  have hp' := odd_step _ _ hp
  have hq' := odd_step _ _ hq
  have hr' := odd_step _ _ hr
  omega

private theorem common_same_first {n : ℕ} {u v w : Cell n}
    (huv : u.1=v.1) (hne : u.2 ≠ v.2)
    (hu : (grid n).Adj u w) (hv : (grid n).Adj v w) :
    w.1=u.1 ∧ 2*w.2.val = u.2.val+v.2.val := by
  rw [grid_adj_cases] at hu hv
  have hn : u.2.val ≠ v.2.val := fun h => hne (Fin.ext h)
  rcases hu with ⟨hex,hu|hu⟩|⟨hey,hu|hu⟩ <;>
    rcases hv with ⟨hfx,hv|hv⟩|⟨hfy,hv|hv⟩
  all_goals first
    | exact ⟨hex.symm,by omega⟩
    | have hh := congrArg Fin.val (huv.trans hfx)
      omega
    | exact (hne (hey.trans hfy.symm)).elim

private theorem grid_swap {n : ℕ} {u v : Cell n} :
    (grid n).Adj (u.2,u.1) (v.2,v.1) ↔ (grid n).Adj u v := by
  simp only [grid_adj_cases]
  exact or_comm

private theorem common_diff_coords {n : ℕ} {u v w : Cell n}
    (hx : u.1 ≠ v.1) (hy : u.2 ≠ v.2)
    (hu : (grid n).Adj u w) (hv : (grid n).Adj v w) :
    w=(u.1,v.2) ∨ w=(v.1,u.2) := by
  rw [grid_adj_cases] at hu hv
  rcases hu with ⟨hu,_⟩|⟨hu,_⟩ <;> rcases hv with ⟨hv,_⟩|⟨hv,_⟩
  · exact (hx (hu.trans hv.symm)).elim
  · exact Or.inl (Prod.ext hu.symm hv.symm)
  · exact Or.inr (Prod.ext hv.symm hu.symm)
  · exact (hy (hu.trans hv.symm)).elim

theorem grid_twoCommon (n : ℕ) : ∀ u v a b c : Cell n, u ≠ v →
    (grid n).Adj u a → (grid n).Adj v a → (grid n).Adj u b → (grid n).Adj v b →
    (grid n).Adj u c → (grid n).Adj v c → a = b ∨ a = c ∨ b = c := by
  intro u v a b c hne hua hva hub hvb huc hvc
  by_cases hx : u.1=v.1
  · have hy : u.2 ≠ v.2 := fun h => hne (Prod.ext hx h)
    have ⟨ha,ha'⟩ := common_same_first hx hy hua hva
    have ⟨hb,hb'⟩ := common_same_first hx hy hub hvb
    exact Or.inl (Prod.ext (ha.trans hb.symm) (Fin.ext (by omega)))
  by_cases hy : u.2=v.2
  · have ⟨ha,ha'⟩ := common_same_first
      (u:=(u.2,u.1)) (v:=(v.2,v.1)) (w:=(a.2,a.1)) hy hx
      (grid_swap.mpr hua) (grid_swap.mpr hva)
    have ⟨hb,hb'⟩ := common_same_first
      (u:=(u.2,u.1)) (v:=(v.2,v.1)) (w:=(b.2,b.1)) hy hx
      (grid_swap.mpr hub) (grid_swap.mpr hvb)
    change 2*a.1.val = u.1.val+v.1.val at ha'
    change 2*b.1.val = u.1.val+v.1.val at hb'
    exact Or.inl (Prod.ext (Fin.ext (by omega)) (ha.trans hb.symm))
  rcases common_diff_coords hx hy hua hva with ha|ha <;>
    rcases common_diff_coords hx hy hub hvb with hb|hb <;>
    rcases common_diff_coords hx hy huc hvc with hc|hc <;>
    first
    | exact Or.inl (ha.trans hb.symm)
    | exact Or.inr (Or.inl (ha.trans hc.symm))
    | exact Or.inr (Or.inr (hb.trans hc.symm))

def cornerCells (n : ℕ) (hn : 0 < n) : List (Cell n) :=
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  [(a,a),(a,b),(b,a),(b,b)]

def terminalSet (n : ℕ) (hn : 0 < n) : Finset (Cell n) :=
  (cornerCells n hn).toFinset

theorem terminalSet_card (n : ℕ) (hn : 2 ≤ n) :
    (terminalSet n (by omega)).card=4 := by
  have h : (⟨0,by omega⟩ : Fin n) ≠ ⟨n-1,by omega⟩ := by
    intro e
    have he := congrArg Fin.val e
    change 0=n-1 at he
    omega
  have hn : (cornerCells n (by omega)).Nodup := by
    simp [cornerCells,h,Ne.symm h]
  rw [terminalSet,List.toFinset_card_of_nodup hn]
  rfl

end A335753


namespace A335753

open SimpleGraph Finset
open OMA.S_oeis_a335753_c2

private theorem grid_adj_raw {n : ℕ} {a b : Cell n} :
    (grid n).Adj a b ↔ Adj (cellVal a) (cellVal b) := by
  rw [grid_adj_cases]
  simp [OMA.S_oeis_a335753_c2.Adj,cellVal,Fin.ext_iff]

private theorem map_cornerCells (n : ℕ) (hn : 0 < n) :
    (cornerCells n hn).map cellVal = corners n := rfl

private theorem cellVal_mem_corners {n : ℕ} {hn : 0 < n} {p : Cell n} :
    cellVal p ∈ corners n ↔ p ∈ terminalSet n hn := by
  rw [← map_cornerCells n hn,List.mem_map,terminalSet,List.mem_toFinset]
  exact ⟨fun ⟨q,hq,h⟩ => (cellVal_injective n h) ▸ hq,fun h => ⟨p,h,rfl⟩⟩

private def ofRaw {n : ℕ} (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) : Cell n :=
  (⟨p.1,hp.1⟩, ⟨p.2,hp.2⟩)

private theorem ofRaw_val {n : ℕ} (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) :
    cellVal (ofRaw p hp) = p := by cases p; rfl

noncomputable def openCells (n : ℕ) (E : Set (ℕ × ℕ)) : Finset (Cell n) := by
  classical
  exact univ.filter fun p => cellVal p ∈ E

@[simp] private theorem mem_openCells {n : ℕ} {E : Set (ℕ × ℕ)} {p : Cell n} :
    p ∈ openCells n E ↔ cellVal p ∈ E := by
  classical
  simp [openCells]

private theorem induced_connected_of_walk {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    (G.induce (p.support.toFinset : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨u,List.mem_toFinset.mpr p.start_mem_support⟩,?_⟩
  rintro ⟨w,hw⟩
  have hw' : w ∈ p.support := List.mem_toFinset.mp hw
  let q := p.takeUntil w hw'
  have hq : ∀ x ∈ q.support, x ∈ (p.support.toFinset : Set V) :=
    fun x hx => List.mem_toFinset.mpr (p.support_takeUntil_subset_support hw' hx)
  exact (q.induce _ hq).reachable

private theorem exists_connected_terminals (n : ℕ) (hn : 0 < n) (E : Set (ℕ × ℕ))
    (hm : IsMaze n E) {l : List (ℕ × ℕ)} (hl : IsTour n E l) :
    ∃ S : Finset (Cell n), S ⊆ openCells n E ∧ terminalSet n hn ⊆ S ∧
      ((grid n).induce (S : Set (Cell n))).Connected := by
  let h (x) (hx : x ∈ l) : x.1 < n ∧ x.2 < n := hm.1 _ (hl.2.2.1 _ hx)
  let s : List (Cell n) := l.pmap ofRaw h
  have hs : s ≠ [] := by
    have ha := hl.1
    have hnil : l ≠ [] := by rintro rfl; simp at ha
    intro he
    apply hnil
    apply List.length_eq_zero_iff.mp
    simpa [s] using congrArg List.length he
  have hc : s.IsChain (grid n).Adj :=
    List.isChain_pmap_of_isChain (fun a b ha hb hab => grid_adj_raw.mpr (by
      rw [ofRaw_val,ofRaw_val]; exact hab)) hl.2.1 h
  let p := Walk.ofSupport s hs hc
  have he : p.support=s := Walk.support_ofSupport hs hc
  refine ⟨s.toFinset, ?_, ?_, he ▸ induced_connected_of_walk p⟩
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp ha)
    apply mem_openCells.mpr
    rw [ofRaw_val]
    exact hl.2.2.1 q hq
  · intro a ha
    have hh : cellVal a ∈ l := hl.2.2.2 _ (cellVal_mem_corners.mpr ha)
    apply List.mem_toFinset.mpr
    exact List.mem_pmap.mpr ⟨cellVal a,hh,cellVal_injective n (ofRaw_val _ _)⟩

private theorem minimum_connecting {n : ℕ} {S₀ c : Finset (Cell n)}
    (hex : ∃ S : Finset (Cell n), S ⊆ S₀ ∧ c ⊆ S ∧
      ((grid n).induce (S : Set (Cell n))).Connected) :
    ∃ S : Finset (Cell n), S ⊆ S₀ ∧ c ⊆ S ∧ ((grid n).induce (S : Set (Cell n))).Connected ∧
      ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
        S.card ≤ U.card := by
  classical
  let P (k : ℕ) := ∃ S : Finset (Cell n), S.card=k ∧ S ⊆ S₀ ∧ c ⊆ S ∧
    ((grid n).induce (S : Set (Cell n))).Connected
  obtain ⟨S,hS,hc,hconn⟩ := hex
  have hP : ∃ k, P k := ⟨S.card,S,rfl,hS,hc,hconn⟩
  obtain ⟨U,hU,hu,hcu,hconn'⟩ := Nat.find_spec hP
  refine ⟨U,hu,hcu,hconn',?_⟩
  intro W hw hcw hconnW
  rw [hU]
  exact Nat.find_min' hP ⟨W,rfl,hw,hcw,hconnW⟩

private def liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) : Finset ↥S :=
  c.attach.map ⟨fun x : ↥c => (⟨x.val,h x.2⟩ : ↥S),
    fun _ _ he => Subtype.ext (congrArg (fun y : ↥S => y.val) he)⟩

@[simp] private theorem card_liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) :
    (liftTerminals h).card=c.card := by simp [liftTerminals]

private theorem mem_liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) (v : ↥S) :
    v ∈ liftTerminals h ↔ v.val ∈ c := by
  simp only [liftTerminals,mem_map,mem_attach,true_and]
  exact ⟨fun ⟨x,hx⟩ => (congrArg (fun y : ↥S => y.val) hx) ▸ x.2,
    fun hx => ⟨⟨v.val,hx⟩,Subtype.ext rfl⟩⟩

private def eraseIso {n : ℕ} (S : Finset (Cell n)) (v : ↥S) :
    (((grid n).induce (S : Set (Cell n))).induce ({v} : Set ↥S)ᶜ) ≃g
      ((grid n).induce ((S.erase v.val : Finset (Cell n)) : Set (Cell n))) where
  toEquiv := {
    toFun := fun p => ⟨p.val.val,mem_erase.mpr ⟨fun he => (show p.val ≠ v from p.2)
      (Subtype.ext he), p.val.2⟩⟩
    invFun := fun p => ⟨⟨p.val,(mem_erase.mp p.2).2⟩,by
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      intro he
      exact (mem_erase.mp p.2).1 (congrArg Subtype.val he)⟩
    left_inv := fun p => Subtype.ext (Subtype.ext rfl)
    right_inv := fun p => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

private theorem deletionMinimal_of_min {n : ℕ} {S S₀ c : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : c ⊆ S)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
      S.card ≤ U.card) :
    DeletionMinimal ((grid n).induce (S : Set (Cell n))) (liftTerminals hc) := by
  intro v hv hdel
  have hvc : v.val ∉ c := fun h => hv ((mem_liftTerminals hc v).mpr h)
  have hsub : c ⊆ S.erase v.val := by
    intro q hq
    exact mem_erase.mpr ⟨fun h => hvc (h ▸ hq), hc hq⟩
  have hconn := (eraseIso S v).connected_iff.mp hdel
  exact (not_le_of_gt (card_erase_lt_of_mem v.2)) (hmin _ ((erase_subset _ _).trans hS) hsub hconn)

private theorem induced_edge_upper {n : ℕ} {S S₀ c : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : c ⊆ S) (hcard : c.card=4)
    (hconn : ((grid n).induce (S : Set (Cell n))).Connected)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
      S.card ≤ U.card) :
    ((grid n).induce (S : Set (Cell n))).edgeSet.ncard ≤ S.card := by
  classical
  let : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    have := card_le_card hc
    omega)
  have hm := deletionMinimal_of_min hS hc hmin
  have htri (a b d : ↥S) :
      ((grid n).induce (S : Set (Cell n))).Adj a b →
      ((grid n).induce (S : Set (Cell n))).Adj b d →
      ¬ ((grid n).induce (S : Set (Cell n))).Adj a d :=
    grid_trianglefree n a.val b.val d.val
  have hcom : TwoCommon ((grid n).induce (S : Set (Cell n))) := by
    intro a b x y z hab h₁ h₂ h₃ h₄ h₅ h₆
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    rcases grid_twoCommon n a.val b.val x.val y.val z.val hne h₁ h₂ h₃ h₄ h₅ h₆ with h|h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  simpa only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_coe,Set.ncard_coe_finset] using
    edges_le_vertices_of_minimal hconn
    ((card_liftTerminals hc).trans hcard) hm htri hcom


/- 每列由外向内取三格。权重以四分之一为单位，在两条边的平分线上各占一半。
   两个势函数分别对应从端点走过一列和至少两列。 -/
abbrev Col := Bool × Bool × Bool
def bit (b : Bool) : ℕ := b.toNat
def entry (x y : Col) : ℤ :=
  if x.1 && (x.2.1 || y.1) then 4 * (bit x.2.1 + bit y.1 : ℕ) - (4:ℤ) else 80

def toll (a : Bool) (d m t : ℕ) : ℕ :=
  if a then (if d + t < 2 then 80 else 2 * (d - 2)) else m - d

def fee (x y z : Col) (b c : ℕ) : ℤ :=
  4 * toll y.1 (bit x.1 + bit z.1 + bit y.2.1) 5 0 +
  b * toll y.2.1 (bit x.2.1 + bit z.2.1 + bit y.1 + bit y.2.2) 4 0 +
  c * toll y.2.2 (bit x.2.2 + bit z.2.2 + bit y.2.1) 3 1

def firstPot (x y : Col) : ℤ :=
  (if y.2.2 then (if y.2.1 then (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 8 else 8) else (if x.1 then -2 else 10)) else (if x.2.1 then (if x.1 then 4 else 4) else (if x.1 then 0 else 12))) else (if x.2.2 then (if x.2.1 then (if x.1 then 0 else 12) else (if x.1 then 80 else 14)) else (if x.2.1 then (if x.1 then -4 else 8) else (if x.1 then 80 else 16))))
   else (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 4 else 4) else (if x.1 then 0 else 12)) else (if x.2.1 then (if x.1 then 8 else 80) else (if x.1 then 2 else 14))) else (if x.2.2 then (if x.2.1 then (if x.1 then -4 else 8) else (if x.1 then 80 else 16)) else (if x.2.1 then (if x.1 then 0 else 80) else (if x.1 then 80 else 18)))))
   else (if y.2.1 then (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 8 else 8) else (if x.1 then -2 else 10)) else (if x.2.1 then (if x.1 then 4 else 4) else (if x.1 then 0 else 12))) else (if x.2.2 then (if x.2.1 then (if x.1 then 0 else 12) else (if x.1 then 80 else 14)) else (if x.2.1 then (if x.1 then -4 else 8) else (if x.1 then 80 else 16))))
   else (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 4 else 4) else (if x.1 then 0 else 12)) else (if x.2.1 then (if x.1 then 8 else 80) else (if x.1 then 2 else 14))) else (if x.2.2 then (if x.2.1 then (if x.1 then -4 else 8) else (if x.1 then 80 else 16)) else (if x.2.1 then (if x.1 then 0 else 80) else (if x.1 then 80 else 18))))))
def innerPot (x y : Col) : ℤ :=
  (if y.2.2 then (if y.2.1 then (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 12 else 6) else (if x.1 then -2 else 8)) else (if x.2.1 then (if x.1 then 2 else 2) else (if x.1 then 6 else 14))) else (if x.2.2 then (if x.2.1 then (if x.1 then 4 else 10) else (if x.1 then 80 else 12)) else (if x.2.1 then (if x.1 then -6 else 6) else (if x.1 then 80 else 18))))
   else (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 4 else -2) else (if x.1 then 2 else 12)) else (if x.2.1 then (if x.1 then 2 else 80) else (if x.1 then 10 else 18))) else (if x.2.2 then (if x.2.1 then (if x.1 then -4 else 2) else (if x.1 then 80 else 16)) else (if x.2.1 then (if x.1 then 2 else 80) else (if x.1 then 80 else 22)))))
   else (if y.2.1 then (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 10 else 6) else (if x.1 then 0 else 8)) else (if x.2.1 then (if x.1 then 4 else 4) else (if x.1 then 8 else 16))) else (if x.2.2 then (if x.2.1 then (if x.1 then 2 else 10) else (if x.1 then 80 else 12)) else (if x.2.1 then (if x.1 then -4 else 8) else (if x.1 then 80 else 20))))
   else (if y.1 then (if x.2.2 then (if x.2.1 then (if x.1 then 2 else -2) else (if x.1 then 4 else 12)) else (if x.2.1 then (if x.1 then 4 else 80) else (if x.1 then 12 else 20))) else (if x.2.2 then (if x.2.1 then (if x.1 then -6 else 2) else (if x.1 then 80 else 16)) else (if x.2.1 then (if x.1 then 4 else 80) else (if x.1 then 80 else 24))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkFirst : ∀ x y z : Col,
    4 + firstPot y z ≤ entry x y + fee x y z 2 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkNext : ∀ x y z : Col,
    4 + innerPot y z ≤ firstPot x y + fee x y z 4 2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkStep : ∀ x y z : Col,
    4 + innerPot y z ≤ innerPot x y + fee x y z 4 4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkFive : ∀ x y z : Col,
    2 ≤ firstPot x y + fee x y z 4 1 + firstPot z y := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkPair : ∀ x y : Col,
    0 ≤ firstPot x y + firstPot y x ∧ 0 ≤ innerPot x y + innerPot y x := by decide +kernel

def w1 (n i : ℕ) : ℕ := if i = 0 ∨ i+1 = n then 0 else if i = 1 ∨ i+2 = n then 2 else 4
def w2 (n i : ℕ) : ℕ := if i < 2 ∨ n ≤ i+2 then 0 else if n = 5 then 1
  else if i = 2 ∨ i+3 = n then 2 else 4

set_option maxHeartbeats 4000000 in
private theorem strip_bound (n : ℕ) (hn : 4 ≤ n) (a : ℕ → Col) (f : ℕ → ℤ)
    (hl : entry (a 0) (a 1) ≤ f 0)
    (hr : entry (a (n-1)) (a (n-2)) ≤ f (n-1))
    (hf : ∀ i, 0 < i → i+1 < n →
      fee (a (i-1)) (a i) (a (i+1)) (w1 n i) (w2 n i) ≤ f i) :
    4*(n:ℤ) - (if n=5 then 10 else 8) ≤ ∑ i ∈ range n, f i := by
  have fs (x y z : Col) b c : fee x y z b c = fee z y x b c := by
    simp only [fee, add_comm (bit x.1) (bit z.1), add_comm (bit x.2.1) (bit z.2.1),
      add_comm (bit x.2.2) (bit z.2.2)]
  have left : 4 + firstPot (a 1) (a 2) ≤ ∑ i ∈ range 2, f i := by
    have h := hf 1 (by decide) (by omega)
    rw [show w1 n 1 = 2 by unfold w1; rw [if_neg (by omega),if_pos (by omega)],
      show w2 n 1 = 0 by simp [w2]] at h
    simp only [sum_range_succ,sum_range_zero,zero_add]
    exact (checkFirst _ _ _).trans (add_le_add hl h)
  have right : 4 + firstPot (a (n-2)) (a (n-3)) ≤ f (n-2) + f (n-1) := by
    have h := hf (n-2) (by omega) (by omega)
    rw [show w1 n (n-2) = 2 by unfold w1; split_ifs <;> omega,
      show w2 n (n-2) = 0 by unfold w2; split_ifs <;> omega,
      show n-2+1 = n-1 by omega, show n-2-1 = n-3 by omega, fs] at h
    rw [add_comm (f _)]
    exact (checkFirst _ _ _).trans (add_le_add hr h)
  have splitN : ∑ i ∈ range n, f i = (∑ i ∈ range (n-2), f i) + f (n-2) + f (n-1) := by
    conv_lhs => rw [show n = n-2+1+1 by omega, sum_range_succ,sum_range_succ]
    rw [show n-2+1 = n-1 by omega]
  rw [splitN]
  by_cases h4 : n=4
  · subst n
    have h := (checkPair (a 1) (a 2)).1
    norm_num at right ⊢
    omega
  by_cases h5 : n=5
  · subst n
    have h := hf 2 (by decide) (by decide)
    change fee (a 1) (a 2) (a 3) 4 1 ≤ f 2 at h
    have h' := checkFive (a 1) (a 2) (a 3)
    norm_num at right ⊢
    rw [sum_range_succ]
    omega
  have pre (j : ℕ) (hj : j+5 < n) :
      4*((j:ℤ)+2) + innerPot (a (j+2)) (a (j+3)) ≤ ∑ i ∈ range (j+3), f i := by
    induction j with
    | zero =>
      have h := hf 2 (by decide) (by omega)
      rw [show w1 n 2 = 4 by unfold w1; rw [if_neg (by omega),if_neg (by omega)],
          show w2 n 2 = 2 by unfold w2; split_ifs <;> omega] at h
      have hh := checkNext (a 1) (a 2) (a 3)
      norm_num at h ⊢
      rw [sum_range_succ]
      omega
    | succ j ih =>
      have hi := ih (by omega)
      have h := hf (j+3) (by omega) (by omega)
      rw [show w1 n (j+3) = 4 by unfold w1; rw [if_neg (by omega),if_neg (by omega)],
          show w2 n (j+3) = 4 by unfold w2; split_ifs <;> omega] at h
      have hh := checkStep (a (j+2)) (a (j+3)) (a (j+4))
      rw [show j+3-1 = j+2 by omega] at h
      rw [show j.succ+3 = j+3+1 by omega, sum_range_succ,
        show j.succ+2=j+3 by omega, show j+3+1=j+4 by omega]
      rw [show j+3+1=j+4 by omega] at h
      omega
  have p := pre (n-6) (by omega)
  rw [show n-6+2 = n-4 by omega,show n-6+3 = n-3 by omega] at p
  have h := hf (n-3) (by omega) (by omega)
  rw [show w1 n (n-3) = 4 by unfold w1; rw [if_neg (by omega),if_neg (by omega)],
      show w2 n (n-3) = 2 by unfold w2; split_ifs <;> omega,
      show n-3+1 = n-2 by omega, show n-3-1 = n-4 by omega, fs] at h
  have hh := checkNext (a (n-2)) (a (n-3)) (a (n-4))
  have hhh := (checkPair (a (n-4)) (a (n-3))).2
  have hd := sum_range_succ f (n-3)
  rw [show n-3+1 = n-2 by omega] at hd
  rw [if_neg h5]
  omega

section Energy
variable {n : ℕ}
abbrev subG (S : Finset (Cell n)) := (grid n).induce (S : Set (Cell n))

def near (S : Finset (Cell n)) (p : Cell n) : ℕ :=
  ∑ q ∈ S, if (grid n).Adj p q then 1 else 0

private theorem near_all (p : Cell n) : near univ p = (grid n).degree p := by
  rw [near, ← Finset.card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext q
  simp

private theorem near_in (S : Finset (Cell n)) (p : ↥S) :
    near S p.val = (subG S).degree p := by
  rw [near, ← Finset.sum_finset_coe, ← card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext q
  simp [subG]

/- 对连通集中的格子，计入超过最低度数的部分的两倍。对其余格子，
   每个相邻的集外格子计一次，每条朝向棋盘外的边计两次。 -/
def energy (S C : Finset (Cell n)) (p : Cell n) : ℕ :=
  if p ∈ S then 2 * (near S p + (if p ∈ C then 1 else 0) - 2)
  else 8 - (grid n).degree p - near S p

def Good (S C : Finset (Cell n)) : Prop :=
  C ⊆ S ∧ ∀ p ∈ S, 2 ≤ near S p + (if p ∈ C then 1 else 0)

private theorem good_of_min {S C : Finset (Cell n)} (hc : C ⊆ S) (hc4 : C.card = 4)
    (hG : (subG S).Connected) (hm : DeletionMinimal (subG S) (liftTerminals hc)) :
    Good S C := by
  let : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]; have := card_le_card hc; omega)
  refine ⟨hc,?_⟩
  intro p hp
  let v : ↥S := ⟨p,hp⟩
  have hd := hG.preconnected.degree_pos_of_nontrivial v
  rw [show near S p = _ from near_in S v]
  split_ifs with h
  · omega
  · have hn : v ∉ liftTerminals hc := fun hv => h ((mem_liftTerminals hc v).mp hv)
    by_contra! hh
    exact hm v hn (hG.induce_compl_singleton_of_degree_eq_one (show (subG S).degree v = 1 by omega))

private theorem energy_sum (hn : 2 ≤ n) (S C : Finset (Cell n)) (hc4 : C.card = 4)
    (hg : Good S C) :
    (∑ p, energy S C p) + 12*S.card =
      4*n^2 + 4*n + 6*(subG S).edgeFinset.card + 8 := by
  let d := (grid n).degree
  have hu : ∑ p, near S p = ∑ p ∈ S, d p := by
    unfold near
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    change _ = (grid n).degree p
    rw [← near_all,near]
    exact sum_congr rfl fun q _ => if_congr (adj_comm _ _ _) rfl rfl
  have hi : ∑ p ∈ S, near S p = 2*(subG S).edgeFinset.card := by
    rw [← sum_finset_coe, ← (subG S).sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun p _ => near_in S p
  have hc : ∑ p ∈ S, (if p ∈ C then 1 else 0 : ℕ) = 4 := by
    rw [← card_filter, show S.filter (· ∈ C) = C by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hg.1 h),hc4]
  have hpt (p : Cell n) :
      energy S C p + near S p + d p + (if p ∈ S then 12 else 0) =
      8 + (if p ∈ S then 3*near S p + d p + 2*(if p ∈ C then 1 else 0) else 0) := by
    unfold energy
    by_cases hp : p ∈ S
    · rw [if_pos hp,if_pos hp,if_pos hp]; have := hg.2 p hp; omega
    · rw [if_neg hp,if_neg hp,if_neg hp]
      have hdn : near S p ≤ d p := by
        change _ ≤ (grid n).degree p
        rw [← near_all]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; omega)
      have hd : d p ≤ 4 := by have := grid_degree_boundary n p; unfold d; omega
      unfold d at *
      omega
  have h := Finset.sum_congr (s₁ := univ) rfl (fun p _ => hpt p)
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul, card_univ, ← Finset.mul_sum] at h
  have hdeg : ∑ p, d p = 2*(grid n).edgeFinset.card := by
    refine Eq.trans ?_ (grid n).sum_degrees_eq_twice_card_edges
    exact sum_congr rfl fun p _ => congrArg (fun ft => @SimpleGraph.degree (Cell n) (grid n) p ft)
      (Subsingleton.elim _ _)
  rw [inter_eq_right.mpr hg.1] at h
  have he := grid_edge_count n hn
  have hv : Fintype.card (Cell n) = n^2 := by simp [pow_two]
  omega
end Energy

section Sides
variable {n : ℕ}

def loc (hn : 0 < n) (i : ℕ) : Fin n := ⟨min i (n-1), by omega⟩
def site (hn : 0 < n) (e : Equiv.Perm (Cell n)) (i j : ℕ) :=
  e (loc hn i, loc hn j)
def lit (S : Finset (Cell n)) (p : Cell n) : Bool := decide (p ∈ S)

private theorem isCorner (hn : 2 ≤ n) (p : Cell n) :
    p ∈ terminalSet n (by omega) ↔ (grid n).degree p = 2 := by
  rw [grid_degree,path_degree,path_degree]
  obtain ⟨x,y⟩ := p
  have := x.isLt
  have := y.isLt
  simp [terminalSet,cornerCells,Fin.ext_iff]
  split_ifs <;> omega

variable (hn : 4 ≤ n) (e : Equiv.Perm (Cell n))
    (he : ∀ x y, (grid n).Adj (e x) (e y) ↔ (grid n).Adj x y)

private theorem bit_lit (S : Finset (Cell n)) (v : Cell n) :
    bit (lit S v) = if v ∈ S then 1 else 0 := by
  by_cases h : v ∈ S <;> simp [h,bit,lit]

include he hn in
private theorem end_count (S : Finset (Cell n)) (i k : ℕ)
    (hi : (i=0 ∧ k=1) ∨ (i=n-1 ∧ k=n-2)) :
    let p := site (n:=n) (by omega) e
    near S (p i 0) = bit (lit S (p i 1)) + bit (lit S (p k 0)) := by
  intro p
  have h (q : Cell n) :
      (if (grid n).Adj (p i 0) q then 1 else 0 : ℕ) =
      (if p i 1 = q then 1 else 0) + (if p k 0 = q then 1 else 0) := by
    obtain ⟨r,rfl⟩ := e.surjective q
    unfold p site
    obtain ⟨a,b⟩ := r
    simp only [he,grid_adj_cases,e.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff,loc]
    split_ifs <;> omega
  rw [near, sum_congr rfl (fun q _ => h q), sum_add_distrib]
  simp [bit_lit]

include he hn in
private theorem rim_count (S : Finset (Cell n)) (i : ℕ) (hi : 0 < i) (hj : i+1 < n) :
    let p := site (n:=n) (by omega) e
    near S (p i 0) = bit (lit S (p (i-1) 0)) + bit (lit S (p (i+1) 0)) +
      bit (lit S (p i 1)) := by
  intro p
  have h (q : Cell n) :
      (if (grid n).Adj (p i 0) q then 1 else 0 : ℕ) =
      (if p (i-1) 0 = q then 1 else 0) + (if p (i+1) 0 = q then 1 else 0) +
      (if p i 1 = q then 1 else 0) := by
    obtain ⟨r,rfl⟩ := e.surjective q
    unfold p site
    obtain ⟨a,b⟩ := r
    simp only [he,grid_adj_cases,e.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff,loc]
    split_ifs <;> omega
  rw [near, sum_congr rfl (fun q _ => h q), sum_add_distrib, sum_add_distrib]
  simp [bit_lit]

set_option maxHeartbeats 4000000 in
include he hn in
private theorem inner_count (S : Finset (Cell n)) (i : ℕ) (hi : 0 < i) (hj : i+1 < n)
    (j : ℕ) (hk : j ≤ 1) :
    let p := site (n:=n) (by omega) e
    near S (p i (j+1)) = bit (lit S (p (i-1) (j+1))) + bit (lit S (p (i+1) (j+1))) +
      bit (lit S (p i j)) + bit (lit S (p i (j+2))) := by
  intro p
  have h (q : Cell n) :
      (if (grid n).Adj (p i (j+1)) q then 1 else 0 : ℕ) =
      (if p (i-1) (j+1) = q then 1 else 0) + (if p (i+1) (j+1) = q then 1 else 0) +
      (if p i j = q then 1 else 0) + (if p i (j+2) = q then 1 else 0) := by
    obtain ⟨r,rfl⟩ := e.surjective q
    unfold p site
    obtain ⟨a,b⟩ := r
    simp only [he,grid_adj_cases,e.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff,loc]
    split_ifs <;> omega
  rw [near, sum_congr rfl (fun q _ => h q), sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp [bit_lit]

private theorem toll_le {S C : Finset (Cell n)} (hg : Good S C)
    {p : Cell n} (hp : p ∉ C)
    {d m t : ℕ} (ht : d ≤ near S p) (ht' : near S p ≤ d + t)
    (hm : m + (grid n).degree p + t = 8) :
    toll (lit S p) d m t ≤ energy S C p := by
  by_cases h : p ∈ S
  · have hh := hg.2 p h
    simp only [if_neg hp] at hh
    simp [energy,toll,lit,h,hp]
    split_ifs <;> omega
  · simp [energy,toll,lit,h]; omega

def w0 (n i : ℕ) := if i = 0 ∨ i+1 = n then 2 else 4

def weight (n i j : ℕ) : ℕ :=
  (if j=0 then w0 n i else 0) + (if j=1 then w1 n i else 0) +
  (if j=2 then w2 n i else 0)

set_option maxHeartbeats 4000000 in
include hn he in
private theorem side_bound (S : Finset (Cell n))
    (hg : Good S (terminalSet n (by omega))) :
    let F := energy S (terminalSet n (by omega))
    4*(n:ℤ) - (if n=5 then 10 else 8) ≤
      ↑(∑ p : Cell n, weight n p.1 p.2 * F (e p) : ℕ) := by
  intro F
  let p := site (n:=n) (by omega) e
  let a : ℕ → Col := fun i => (lit S (p i 0),lit S (p i 1),lit S (p i 2))
  let f : ℕ → ℤ := fun i => ↑(w0 n i * F (p i 0) + w1 n i * F (p i 1) +
    w2 n i * F (p i 2) : ℕ)
  have hsum : (∑ i ∈ range n, f i) =
      ↑(∑ x : Cell n, weight n x.1 x.2 * F (e x) : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    have hj (k : ℕ) (hk : k < n) (b : ℕ) :
        (∑ j : Fin n, (if j.val=k then b else 0) * F (e (i,j))) = b * F (p i.val k) := by
      have heq (j : Fin n) : j.val=k ↔ j=loc (by omega : 0 < n) k := by
        simp only [loc,Fin.ext_iff]; omega
      have hi : loc (by omega : 0 < n) i.val = i := by simp only [loc,Fin.ext_iff]; omega
      simp [heq,ite_mul,p,site,hi]
    simp only [weight,add_mul,sum_add_distrib,hj 0 (by omega),hj 1 (by omega),hj 2 (by omega)]
    rfl
  rw [← hsum]
  have finish (i k : ℕ) (hi : (i=0 ∧ k=1) ∨ (i=n-1 ∧ k=n-2)) :
      entry (a i) (a k) ≤ f i := by
    have hd : (grid n).degree (p i 0) = 2 := by
      rw [← near_all,end_count hn e he _ i k hi]
      simp [lit,bit]
    have hc := (isCorner (by omega) _).mpr hd
    have hs := hg.1 hc
    have h := hg.2 _ hs
    have dn : near S (p i 0) = bit (lit S (p i 1)) + bit (lit S (p k 0)) :=
      end_count hn e he S i k hi
    rw [if_pos hc,dn] at h
    have hE : F (p i 0) = 2*(bit (lit S (p i 1)) + bit (lit S (p k 0)) + 1 - 2) := by
      unfold F energy; rw [if_pos hs, if_pos hc,dn]
    have h0 : w0 n i = 2 := if_pos (by omega)
    have h1 : w1 n i = 0 := if_pos (by omega)
    have h2 : w2 n i = 0 := if_pos (by omega)
    simp only [f,h0,h1,h2,hE,zero_mul,add_zero,entry,a,show lit S (p i 0) = true by simp [lit,hs]]
    cases hx : lit S (p i 1) <;> cases hy : lit S (p k 0) <;>
      simp [hx,hy,bit] at h ⊢
  apply strip_bound n hn a f (finish 0 1 (by simp)) (finish _ _ (by simp))
  intro i hi hj
  have d0 : (grid n).degree (p i 0) = 3 := by
    rw [← near_all,rim_count hn e he _ i hi hj]; simp [bit,lit]
  have di (k : ℕ) (hk : k ≤ 1) : (grid n).degree (p i (k+1)) = 4 := by
    rw [← near_all,inner_count hn e he _ i hi hj k hk]; simp [bit,lit]
  have dn0 : near S (p i 0) = _ := rim_count hn e he S i hi hj
  have dn1 : near S (p i 1) = _ := inner_count hn e he S i hi hj 0 (by decide)
  have dn2 : near S (p i 2) = _ := inner_count hn e he S i hi hj 1 (by decide)
  have d1 : (grid n).degree (p i 1) = 4 := di 0 (by decide)
  have d2 : (grid n).degree (p i 2) = 4 := di 1 (by decide)
  have hb : bit (lit S (p i 3)) ≤ 1 := by cases lit S (p i 3) <;> decide
  have ht0 := toll_le hg (p := p i 0) (by rw [isCorner (by omega),d0]; decide)
    (m:=5) (t:=0) dn0.ge (by rw [dn0]; omega) (by omega)
  have ht1 := toll_le hg (p := p i 1) (by rw [isCorner (by omega),d1]; decide)
    (m:=4) (t:=0) dn1.ge (by rw [dn1]; omega) (by omega)
  have ht2 := toll_le hg (p := p i 2) (by rw [isCorner (by omega),d2]; decide)
    (m:=3) (t:=1) (d:=bit (lit S (p (i-1) 2)) + bit (lit S (p (i+1) 2)) + bit (lit S (p i 1)))
    (by rw [dn2]; exact Nat.le_add_right _ _) (by rw [dn2]; exact Nat.add_le_add_left hb _) (by omega)
  unfold f
  rw [show w0 n i = 4 by unfold w0; rw [if_neg (by omega)]]
  unfold fee
  push_cast
  exact_mod_cast add_le_add (add_le_add (Nat.mul_le_mul_left 4 ht0) (Nat.mul_le_mul_left (w1 n i) ht1))
    (Nat.mul_le_mul_left (w2 n i) ht2)

set_option maxHeartbeats 4000000 in
private theorem share (n i j : ℕ) (hn : 4 ≤ n) (hi : i < n) (hj : j < n) :
    weight n i j + weight n i (n-(j+1)) ≤
      if min j (n-(j+1)) < min i (n-(i+1)) then 4
      else if min j (n-(j+1)) = min i (n-(i+1)) then 2 else 0 := by
  have hw (k : ℕ) (hk : k < n) :
      weight n i k ≤
        if n-(k+1) < k then 0 else
        if k < min i (n-(i+1)) then (if n-(k+1) = k then 2 else 4)
        else if k = min i (n-(i+1)) then (if n-(k+1) = k then 1 else 2) else 0 := by
    by_cases h : k=0
    · subst k; simp [weight,w0]; split_ifs <;> omega
    by_cases h' : k=1
    · subst k; simp [weight,w1]; split_ifs <;> omega
    by_cases h'' : k=2
    · subst k; simp [weight,w2]; split_ifs <;> omega
    simp [weight,h,h',h'']
  have ha := hw j hj
  have hb := hw (n-(j+1)) (by omega)
  rw [show n-(n-(j+1)+1)=j by omega] at hb
  clear hw
  rcases lt_trichotomy j (n-(j+1)) with h|h|h
  · rw [if_pos h] at hb
    all_goals split_ifs at * <;> omega
  · rw [← h] at hb
    rw [← h]
    split_ifs at * <;> omega
  · rw [if_pos h] at ha
    split_ifs at * <;> omega

set_option maxHeartbeats 4000000 in
include hn in
private theorem all_sides (S : Finset (Cell n)) (hg : Good S (terminalSet n (by omega))) :
    4*(n:ℤ) - (if n=5 then 10 else 8) ≤
      ↑(∑ p, energy S (terminalSet n (by omega)) p : ℕ) := by
  let Id := Equiv.refl (Cell n)
  let X := Equiv.prodComm (Fin n) (Fin n)
  let R : Equiv.Perm (Cell n) := Equiv.prodCongr (Equiv.refl _) Fin.revPerm
  have hX (x y : Cell n) : (grid n).Adj (X x) (X y) ↔ (grid n).Adj x y := by
    simp only [X,Equiv.prodComm_apply,grid_adj_cases,Prod.fst_swap,Prod.snd_swap]; tauto
  have hR (x y : Cell n) : (grid n).Adj (R x) (R y) ↔ (grid n).Adj x y := by
    change (grid n).Adj (x.1,x.2.rev) (y.1,y.2.rev) ↔ _
    simp only [grid_adj_cases,Fin.ext_iff,Fin.val_rev]; omega
  let F := energy S (terminalSet n (by omega))
  let W (p : Cell n) := weight n p.1 p.2
  let A (e : Equiv.Perm (Cell n)) := ∑ p, W p * F (e p)
  have eq (e : Equiv.Perm (Cell n)) : A e = ∑ p, W (e.symm p) * F p := by
    rw [← Equiv.sum_comp e]
    simp [A]
  have h : A Id + A R + A X + A (R.trans X) ≤ 4 * ∑ p, F p := by
    simp only [eq,← sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    simp only [← add_mul]
    apply Nat.mul_le_mul_right
    change weight n p.1 p.2 + weight n p.1 p.2.rev + weight n p.2 p.1 + weight n p.2 p.1.rev ≤ 4
    simp only [Fin.val_rev]
    have h1 := share n _ _ hn p.1.isLt p.2.isLt
    have h2 := share n _ _ hn p.2.isLt p.1.isLt
    split_ifs at h1 h2 <;> omega
  let L := 4*(n:ℤ) - (if n=5 then 10 else 8)
  have a : L ≤ (A Id : ℤ) := side_bound hn Id (fun _ _ => Iff.rfl) S hg
  have b : L ≤ (A R : ℤ) := side_bound hn R hR S hg
  have c : L ≤ (A X : ℤ) := side_bound hn X hX S hg
  have d : L ≤ (A (R.trans X) : ℤ) :=
    side_bound hn (R.trans X) (fun x y => (hX _ _).trans (hR x y)) S hg
  change L ≤ (↑(∑ p, F p : ℕ) : ℤ)
  omega
end Sides

section Rooted
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {C : Finset V}

def Forces (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x v : V, ∃ t ∈ C, ∀ p : G.Walk x t, v ∈ p.support

private theorem forced_of_min {n : ℕ} {S S₀ c : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : c ⊆ S) (hc0 : c.Nonempty)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → (subG U).Connected →
      S.card ≤ U.card) : Forces (subG S) (liftTerminals hc) := by
  classical
  intro x v
  by_contra! h
  let U := S.filter fun z => ∃ y : ↥S, y.val = z ∧ ∃ p : (subG S).Walk x y, v ∉ p.support
  have hu : U ⊆ S := filter_subset _ _
  have hv : v.val ∉ U := by
    intro hm
    obtain ⟨_,y,hy,p,hp⟩ := mem_filter.mp hm
    have he : y = v := Subtype.ext hy
    exact hp (he ▸ p.end_mem_support)
  have hcu : c ⊆ U := by
    intro z hz
    let y : ↥S := ⟨z,hc hz⟩
    obtain ⟨p,hp⟩ := h y ((mem_liftTerminals hc _).mpr hz)
    exact mem_filter.mpr ⟨hc hz,y,rfl,p,hp⟩
  by_cases hx : x = v
  · have : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨_,y,_,p,hp⟩ := mem_filter.mp hz
      exact hp (hx ▸ p.start_mem_support)
    exact (hc0.mono hcu).ne_empty this
  have hxu : x.val ∈ U := mem_filter.mpr ⟨x.2,x,rfl,Walk.nil,by simp [Ne.symm hx]⟩
  have hconn : (subG U).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨x.val,hxu⟩,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨_,y,rfl,p,hp⟩ := mem_filter.mp hz
    let f : subG S →g grid n := (SimpleGraph.Embedding.induce (S : Set (Cell n))).toHom
    have hh : ∀ z ∈ (p.map f).support, z ∈ (U : Set (Cell n)) := by
      rw [Walk.support_map]
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact mem_filter.mpr ⟨a.2,a,rfl,p.takeUntil a ha,
        fun h' => hp (p.support_takeUntil_subset_support ha h')⟩
    exact ((p.map f).induce _ hh).reachable
  exact (not_le_of_gt (card_lt_card (show U ⊂ S from ⟨hu,fun hh => hv (hh v.2)⟩)))
    (hmin U (hu.trans hS) hcu hconn)

def Arm (G : SimpleGraph V) (D : Finset V) (a t : V) (p : G.Walk a t) : Prop :=
  p.IsPath ∧ ∀ z ∈ p.support.tail, z ∉ D

private theorem arm_exists (hG : G.Connected) (D : Finset V) (hd : D.Nonempty) (t : V) :
    ∃ a ∈ D, ∃ p : G.Walk a t, Arm G D a t p := by
  classical
  let B (k : ℕ) := ∃ a ∈ D, ∃ p : G.Walk a t, p.IsPath ∧ p.length = k
  have hb : ∃ k, B k := by
    obtain ⟨a,ha⟩ := hd
    obtain ⟨p,hp⟩ := hG.exists_isPath a t
    exact ⟨_,a,ha,p,hp,rfl⟩
  obtain ⟨a,ha,p,hp,he⟩ := Nat.find_spec hb
  refine ⟨a,ha,p,hp,?_⟩
  intro z hz hd'
  have hm : z ∈ p.support := List.mem_of_mem_tail hz
  have hn : z ≠ a := by
    rintro rfl
    have hh := hp.support_nodup
    rw [← p.cons_tail_support] at hh
    exact hh.notMem hz
  have hl := Walk.length_takeUntil_lt_length
    (p:=p.reverse) (u:=z) (by simpa using hm) hn
  rw [Walk.length_reverse] at hl
  have hk : B (p.reverse.takeUntil z (by simpa using hm)).length :=
    ⟨z,hd',_,(hp.reverse.takeUntil (by simpa using hm)).reverse,Walk.length_reverse _⟩
  exact Nat.find_min hb (by omega) hk

omit [DecidableEq V] in
private theorem arm_unique {D : Finset V} {a t : V} {p : G.Walk a t} (hp : Arm G D a t p)
    {z : V} (hz : z ∈ D) (hm : z ∈ p.support) : z = a := by
  rw [← p.cons_tail_support,List.mem_cons] at hm
  exact hm.elim id fun hh => (hp.2 z hh hz).elim

private theorem arm_join {D : Finset V} {a b r t : V} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
    {p : G.Walk a r} {q : G.Walk b t} (hp : Arm G D a r p) (hq : Arm G D b t q)
    (force : ∀ w : G.Walk a t, b ∈ w.support)
    (u : G.Walk a b) (hu : u.IsPath) (hs : ∀ z ∈ u.support, z ∈ D) :
    (p.reverse.append (u.append q)).IsPath := by
  have hdis (z : V) (hz : z ∈ p.support) (hz' : z ∈ q.support.tail) : False := by
    cases q with
    | nil => simp at hz'
    | @cons _ y _ h v =>
      have hzv : z ∈ v.support := by simpa using hz'
      have hh := force ((p.takeUntil z hz).append (v.dropUntil z hzv))
      rw [Walk.mem_support_append_iff] at hh
      rcases hh with hh|hh
      · exact hne (arm_unique hp hb (p.support_takeUntil_subset_support hz hh)).symm
      · exact ((Walk.cons_isPath_iff h v).mp hq.1).2 (v.support_dropUntil_subset_support hzv hh)
  have hq' := hq.1.support_nodup.tail
  have huq : (u.append q).IsPath := by
    rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
    refine ⟨hu.support_nodup,hq',?_⟩
    rintro z hz _ hz' rfl
    exact hq.2 z hz' (hs z hz)
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
  refine ⟨hp.1.reverse.support_nodup,huq.support_nodup.tail,?_⟩
  rintro z hz _ hz' rfl
  have hm : z ∈ p.support := by simpa using hz
  have hx : z ∈ (u.append q).support := List.mem_of_mem_tail hz'
  rw [Walk.support_append,List.mem_append] at hx
  rcases hx with hx|hx
  · have he := arm_unique hp (hs z hx) hm
    have hn := huq.support_nodup
    rw [← (u.append q).cons_tail_support] at hn
    exact hn.notMem (he ▸ hz')
  · exact hdis z hm hx

private theorem gate (hG : G.Connected) (hf : Forces G C) {D : Finset V} {a b : V}
    (ha : a ∈ D) (hb : b ∈ D)
    (h : ∀ w ∈ D, w ≠ b → ∃ p : G.Walk a w, b ∉ p.support) :
    ∃ t ∈ C, ∃ q : G.Walk b t, Arm G D b t q ∧ (∀ p : G.Walk a t, b ∈ p.support) ∧
      ∀ w ∈ D, ∀ u : G.Walk w t, Arm G D w t u → w = b := by
  obtain ⟨t,ht,ht'⟩ := hf a b
  have hu (w) (hw : w ∈ D) (u : G.Walk w t) (hu : Arm G D w t u) : w=b := by
    by_contra hn
    obtain ⟨p,hp⟩ := h w hw hn
    have hh := ht' (p.append u)
    rw [Walk.mem_support_append_iff] at hh
    exact hn (arm_unique hu hb (hh.resolve_left hp)).symm
  obtain ⟨w,hw,u,hq⟩ := arm_exists hG D ⟨_,ha⟩ t
  obtain rfl := hu w hw u hq
  exact ⟨t,ht,u,hq,ht',hu⟩

set_option maxHeartbeats 4000000 in
private theorem cycle_root [Fintype V] (hG : G.Connected) (hf : Forces G C)
    (hC : C.card = 4) {r a b c d : V} (hr : r ∈ C)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (p : G.Walk a r) (hp : Arm G {a,b,c,d} a r p) (hra : r ≠ a) :
    ∃ t, ∃ w : G.Walk r t, w.IsPath ∧ Fintype.card V + 6 ≤ 3*w.length := by
  let D : Finset V := {a,b,c,d}
  have ha : a ∈ D := by simp [D]
  have hb : b ∈ D := by simp [D]
  have hc : c ∈ D := by simp [D]
  have hd : d ∈ D := by simp [D]
  let ab : G.Walk a b := .cons hab .nil
  let ad : G.Walk a d := .cons hda.symm .nil
  let abc : G.Walk a c := .cons hab (.cons hbc .nil)
  let adc : G.Walk a c := .cons hda.symm (.cons hcd.symm .nil)
  obtain ⟨x,hx,q,hq,fx,gx⟩ := gate hG hf ha hb (by
    simp only [D,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) h
    · exact ⟨.nil,by simp [hab.ne.symm]⟩
    · contradiction
    · exact ⟨adc,by simp [adc,hab.ne.symm,hbd,hbc.ne]⟩
    · exact ⟨ad,by simp [ad,hab.ne.symm,hbd]⟩)
  obtain ⟨y,hy,s,hs,fy,gy⟩ := gate hG hf ha hc (by
    simp only [D,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) h
    · exact ⟨.nil,by simp [hac.symm]⟩
    · exact ⟨ab,by simp [ab,hac.symm,hbc.ne.symm]⟩
    · contradiction
    · exact ⟨ad,by simp [ad,hac.symm,hcd.ne]⟩)
  obtain ⟨z,hz,t,ht,fz,gz⟩ := gate hG hf ha hd (by
    simp only [D,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) h
    · exact ⟨.nil,by simp [hda.ne]⟩
    · exact ⟨ab,by simp [ab,hda.ne,hbd.symm]⟩
    · exact ⟨abc,by simp [abc,hda.ne,hbd.symm,hcd.ne.symm]⟩
    · contradiction)
  have hrx : r ≠ x := by rintro rfl; exact hab.ne (gx _ ha p hp)
  have hry : r ≠ y := by rintro rfl; exact hac (gy _ ha p hp)
  have hrz : r ≠ z := by rintro rfl; exact hda.ne.symm (gz _ ha p hp)
  have hxy : x ≠ y := by rintro rfl; exact hbc.ne (gy _ hb q hq)
  have hxz : x ≠ z := by rintro rfl; exact hbd (gz _ hb q hq)
  have hyz : y ≠ z := by rintro rfl; exact hcd.ne (gz _ hc s hs)
  have hset : C = {r,x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> assumption
    · simp [hC,hrx,hry,hrz,hxy,hxz,hyz]
  have hsub : univ ⊆ p.support.toFinset ∪ q.support.toFinset ∪
      s.support.toFinset ∪ t.support.toFinset := by
    intro v _
    obtain ⟨u,hu,hv⟩ := hf a v
    rw [hset] at hu
    simp only [mem_insert,mem_singleton] at hu
    simp only [mem_union,List.mem_toFinset]
    rcases hu with rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (hv p)))
    · have hh := hv (ab.append q)
      simp [ab] at hh
      grind [Walk.start_mem_support]
    · have hh := hv (abc.append s)
      simp [abc] at hh
      grind [Walk.start_mem_support]
    · have hh := hv (ad.append t)
      simp [ad] at hh
      grind [Walk.start_mem_support]
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hcard' := card_union_le (p.support.toFinset ∪ q.support.toFinset) s.support.toFinset
  have hcard'' := card_union_le p.support.toFinset q.support.toFinset
  simp only [card_univ,List.toFinset_card_of_nodup hp.1.support_nodup,
    List.toFinset_card_of_nodup hq.1.support_nodup,List.toFinset_card_of_nodup hs.1.support_nodup,
    List.toFinset_card_of_nodup ht.1.support_nodup,Walk.length_support] at hcard hcard' hcard''
  have hpos : 0 < p.length := by
    by_contra! he
    have h0 : p.length = 0 := by omega
    exact hra (p.getVert_length.symm.trans (by rw [h0,p.getVert_zero]))
  let adb : G.Walk a b := .cons hda.symm (.cons hcd.symm (.cons hbc.symm .nil))
  let abd : G.Walk a d := .cons hab (.cons hbc (.cons hcd .nil))
  by_cases h1 : Fintype.card V + 6 ≤ 3*(p.length+3+q.length)
  · refine ⟨x,_,arm_join ha hb hab.ne hp hq fx adb ?_ ?_,?_⟩
    · simp [Walk.isPath_def,adb,hda.ne.symm,hac,hab.ne,hcd.ne.symm,hbd.symm,hbc.ne.symm]
    · simp [adb,D]
    · simp [adb]; omega
  by_cases h2 : Fintype.card V + 6 ≤ 3*(p.length+2+s.length)
  · refine ⟨y,_,arm_join ha hc hac hp hs fy abc ?_ ?_,?_⟩
    · simp [Walk.isPath_def,abc,hab.ne,hac,hbc.ne]
    · simp [abc,D]
    · simp [abc]; omega
  refine ⟨z,_,arm_join ha hd hda.ne.symm hp ht fz abd ?_ ?_,?_⟩
  · simp [Walk.isPath_def,abd,hab.ne,hac,hda.ne.symm,hbc.ne,hbd,hcd.ne]
  · simp [abd,D]
  · simp [abd]; omega

def NoSquare (G : SimpleGraph V) (r : V) : Prop :=
  ∀ x y z, G.Adj r x → G.Adj r y → G.Adj x z → G.Adj y z → x ≠ y → z ≠ r → False

private theorem cycle_path [Fintype V] (hG : G.Connected) (hf : Forces G C)
    (hC : C.card = 4) {r a b c d : V} (hr : r ∈ C) (hn : NoSquare G r)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ t, ∃ w : G.Walk r t, w.IsPath ∧ Fintype.card V + 6 ≤ 3*w.length := by
  obtain ⟨v,hv,p,hp⟩ := arm_exists hG {a,b,c,d} ⟨a,by simp⟩ r
  have swapD (x y z u : V) : ({x,y,z,u} : Finset V) = {y,z,u,x} := by ext; simp; tauto
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · apply cycle_root hG hf hC hr hab hbc hcd hda hac hbd p hp
    rintro rfl
    exact hn _ _ _ hab hda.symm hbc hcd.symm hbd hac.symm
  · rw [swapD] at hp
    apply cycle_root hG hf hC hr hbc hcd hda hab hbd hac.symm p hp
    rintro rfl
    exact hn _ _ _ hbc hab.symm hcd hda.symm hac.symm hbd.symm
  · rw [swapD,swapD b] at hp
    apply cycle_root hG hf hC hr hcd hda hab hbc hac.symm hbd.symm p hp
    rintro rfl
    exact hn _ _ _ hcd hbc.symm hda hab.symm hbd.symm hac
  · rw [swapD,swapD b,swapD c] at hp
    apply cycle_root hG hf hC hr hda hab hbc hcd hbd.symm hac p hp
    rintro rfl
    exact hn _ _ _ hda hcd.symm hab hbc.symm hac hbd

omit [DecidableEq V] in
private theorem escape (hG : G.Connected) (hm : DeletionMinimal G C) {r v : V}
    (hv : v ∉ C) (hr : r ≠ v) :
    ∃ x, G.Adj v x ∧ ∀ p : G.Walk x r, v ∈ p.support := by
  by_contra! hh
  apply hm v hv
  apply connected_after_delete (le_refl G) hG hr
  intro x hx
  obtain ⟨p,hp⟩ := hh x hx
  exact reachable_without hx.ne.symm hr p hp

end Rooted

section Geometry
variable {n : ℕ} {S : Finset (Cell n)}
def row (x : ↥S) := x.val.1.val
def col (x : ↥S) := x.val.2.val

private theorem axy {x y : ↥S} :
    (subG S).Adj x y ↔
    (row x = row y ∧ (col x+1 = col y ∨ col y+1 = col x)) ∨
    (col x = col y ∧ (row x+1 = row y ∨ row y+1 = row x)) := by
  change (grid n).Adj x.val y.val ↔ _
  simp only [grid_adj_cases,Fin.ext_iff,row,col]

private theorem exy {x y : ↥S} : x = y ↔ row x = row y ∧ col x = col y := by
  simp only [Subtype.ext_iff,Prod.ext_iff,Fin.ext_iff,row,col]

set_option maxHeartbeats 4000000 in
private theorem no_square (hn : 3 ≤ n) (hc : terminalSet n (by omega) ⊆ S)
    (hG : (subG S).Connected) (hm : DeletionMinimal (subG S) (liftTerminals hc))
    {r : ↥S} (hr : row r = 0) (hr' : col r = 0) : NoSquare (subG S) r := by
  intro x y z rx ry xz yz xy zr
  have a := axy.mp rx
  have b := axy.mp ry
  have c := axy.mp xz
  have d := axy.mp yz
  have e := mt exy.mpr xy
  have f := mt exy.mpr zr
  have zz : row z = 1 ∧ col z = 1 := by omega
  have nt (w : ↥S) (hw : row w = 1 ∨ col w = 1) : w ∉ liftTerminals hc := by
    rw [mem_liftTerminals]
    intro h
    simp only [terminalSet,cornerCells,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    unfold row col at hw
    rcases h with h|h|h|h <;> rw [h] at hw <;> simp at hw <;> omega
  have extn (u v : ↥S) (ru : (subG S).Adj r u) (rv : (subG S).Adj r v)
      (uz : (subG S).Adj u z) (vz : (subG S).Adj v z) (uv : u ≠ v) :
      ∃ t, (subG S).Adj u t ∧ row t = 2*row u ∧ col t = 2*col u := by
    have hu := axy.mp ru
    obtain ⟨t,ut,ht⟩ := escape hG hm (nt u (by omega)) ru.ne
    have tr : t ≠ r := by
      rintro rfl
      exact ru.ne.symm (by simpa using ht .nil)
    have tz : t ≠ z := by
      rintro rfl
      have hh := ht (.cons vz.symm (.cons rv.symm .nil))
      simp [uz.ne,uv,ru.ne.symm] at hh
    have h1 := mt exy.mpr tr
    have h2 := mt exy.mpr tz
    have h3 := axy.mp ut
    exact ⟨t,ut,by omega⟩
  obtain ⟨u,xu,ux,uy⟩ := extn x y rx ry xz yz xy
  obtain ⟨v,yv,vx,vy⟩ := extn y x ry rx yz xz xy.symm
  obtain ⟨w,zw,hw⟩ := escape hG hm (nt z (.inl zz.1)) zr.symm
  have hw' := axy.mp zw
  have hcases : w=x ∨ w=y ∨ (subG S).Adj w u ∨ (subG S).Adj w v := by
    simp only [axy]; omega
  rcases hcases with rfl|rfl|h|h
  · simpa [xz.ne.symm,zr] using hw (.cons rx.symm .nil)
  · simpa [yz.ne.symm,zr] using hw (.cons ry.symm .nil)
  · have hzu : z ≠ u := mt exy.mp (by omega)
    simpa [zw.ne,hzu,xz.ne.symm,zr] using hw (.cons h (.cons xu.symm (.cons rx.symm .nil)))
  · have hzv : z ≠ v := mt exy.mp (by omega)
    simpa [zw.ne,hzv,yz.ne.symm,zr] using hw (.cons h (.cons yv.symm (.cons ry.symm .nil)))

set_option maxHeartbeats 650000 in
private theorem same_exit {r x y z : ↥S}
    (hr : row r = 0) (hr' : col r = 0)
    (a : (subG S).Adj r x) (es : (subG S).Adj r y) (h : x ≠ y)
    (b : (subG S).Adj x z) (nr : z ≠ r) (u : ¬ (subG S).Adj y z) :
    row z = 2 * row x ∧ col z = 2 * col x := by
  have hn := mt exy.mpr nr
  have hne := mt exy.mpr h
  simp only [axy] at a b es u
  omega

set_option maxHeartbeats 650000 in
private theorem three_exits {r x y z : ↥S}
    (hr : row r = 0) (hr' : col r = 0)
    (a : (subG S).Adj r x) (b : (subG S).Adj r y) (c : (subG S).Adj r z) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! hh
  obtain ⟨h1,h2,h3⟩ := hh
  have h1' := mt exy.mpr h1
  have h2' := mt exy.mpr h2
  have h3' := mt exy.mpr h3
  simp only [axy] at a b c
  omega

/- 从左上角出发的三条简单路径至少多计两个非起点顶点。
   若只走同一出口，首步已经足够。否则，同出口的两条路径第二步仍相同。 -/
set_option maxHeartbeats 4000000 in
private theorem count_paths {r x y z : ↥S}
    (hr : row r = 0) (hr' : col r = 0) (hsq : NoSquare (subG S) r)
    {p : (subG S).Walk r x} {q : (subG S).Walk r y} {s : (subG S).Walk r z}
    (hp : p.IsPath) (hq : q.IsPath) (hs : s.IsPath)
    (lp : 2 ≤ p.length) (lq : 2 ≤ q.length)
    (cover : ∀ v, v ∈ p.support ∨ v ∈ q.support ∨ v ∈ s.support)
    (e : p.getVert 1 = q.getVert 1) (es : (subG S).Adj r (s.getVert 1)) :
    Fintype.card ↥S + 1 ≤ p.length + q.length + s.length := by
  let P := p.support.toFinset
  let Q := q.support.toFinset
  let T := s.support.toFinset
  have cv : P ∪ Q ∪ T = univ := by
    ext v
    simp only [P,Q,T,mem_union,List.mem_toFinset,mem_univ,iff_true]
    have := cover v
    tauto
  have a : (subG S).Adj r (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i:=0) (by omega)
  have b : (subG S).Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i:=1) (by omega)
  have c : (subG S).Adj (p.getVert 1) (q.getVert 2) := by
    rw [e]; exact q.adj_getVert_succ (i:=1) (by omega)
  have nr : p.getVert 2 ≠ r := by
    intro hh
    have := path_pos_injective hp (i:=2) (j:=0) lp (by omega) (hh.trans p.getVert_zero.symm)
    omega
  have nr' : q.getVert 2 ≠ r := by
    intro hh
    have := path_pos_injective hq (i:=2) (j:=0) lq (by omega) (hh.trans q.getVert_zero.symm)
    omega
  have rP : r ∈ P := List.mem_toFinset.mpr p.start_mem_support
  have rQ : r ∈ Q := List.mem_toFinset.mpr q.start_mem_support
  have rT : r ∈ T := List.mem_toFinset.mpr s.start_mem_support
  have vP : p.getVert 1 ∈ P := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have vQ : p.getVert 1 ∈ Q := e.symm ▸ (show q.getVert 1 ∈ Q from
    List.mem_toFinset.mpr (q.getVert_mem_support _))
  have hdup : 4 ≤ (P ∩ Q).card + ((P ∪ Q) ∩ T).card := by
    by_cases h : p.getVert 1 = s.getVert 1
    · have vT : p.getVert 1 ∈ T := h.symm ▸ (show s.getVert 1 ∈ T from
        List.mem_toFinset.mpr (s.getVert_mem_support _))
      have h1 := card_le_card (show ({r,p.getVert 1} : Finset ↥S) ⊆ P ∩ Q by
        simp [insert_subset_iff,rP,rQ,vP,vQ])
      have h2 := card_le_card (show ({r,p.getVert 1} : Finset ↥S) ⊆ (P ∪ Q) ∩ T by
        simp [insert_subset_iff,rP,rT,vP,vT])
      rw [card_pair a.ne] at h1 h2
      omega
    · have u : ¬ (subG S).Adj (s.getVert 1) (p.getVert 2) :=
        fun d => hsq _ _ _ a es b d h nr
      have v : ¬ (subG S).Adj (s.getVert 1) (q.getVert 2) :=
        fun d => hsq _ _ _ a es c d h nr'
      have h2 : p.getVert 2 = q.getVert 2 := by
        have e1 := same_exit hr hr' a es h b nr u
        have e2 := same_exit hr hr' a es h c nr' v
        exact exy.mpr ⟨e1.1.trans e2.1.symm,e1.2.trans e2.2.symm⟩
      have wP : p.getVert 2 ∈ P := List.mem_toFinset.mpr (p.getVert_mem_support _)
      have wQ : p.getVert 2 ∈ Q := h2.symm ▸ (show q.getVert 2 ∈ Q from
        List.mem_toFinset.mpr (q.getVert_mem_support _))
      have h1 := card_le_card (show ({r,p.getVert 1,p.getVert 2} : Finset ↥S) ⊆ P ∩ Q by
        simp [insert_subset_iff,rP,rQ,vP,vQ,wP,wQ])
      have h3 : 0 < ((P ∪ Q) ∩ T).card :=
        card_pos.mpr ⟨r,mem_inter.mpr ⟨mem_union_left _ rP,rT⟩⟩
      simp [a.ne,nr.symm,b.ne] at h1
      omega
  have h1 := card_union_add_card_inter P Q
  have h2 := card_union_add_card_inter (P ∪ Q) T
  rw [cv,card_univ] at h2
  simp only [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset] at h2
  rw [Fintype.card_coe]
  have hlp : P.card = p.length+1 := by
    unfold P; rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  have hlq : Q.card = q.length+1 := by
    unfold Q; rw [List.toFinset_card_of_nodup hq.support_nodup,Walk.length_support]
  have hls : T.card = s.length+1 := by
    unfold T; rw [List.toFinset_card_of_nodup hs.support_nodup,Walk.length_support]
  omega

set_option maxHeartbeats 4000000 in
private theorem basic_path (hn : 3 ≤ n) (hc : terminalSet n (by omega) ⊆ S)
    (hG : (subG S).Connected) (hf : Forces (subG S) (liftTerminals hc))
    {r : ↥S} (hr : row r = 0) (hr' : col r = 0) (hsq : NoSquare (subG S) r) :
    ∃ u, ∃ p : (subG S).Walk r u, p.IsPath ∧ Fintype.card ↥S + 1 ≤ 3*p.length := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨n-1,by omega⟩
  let x : ↥S := ⟨(i,j),hc (by simp [terminalSet,cornerCells,i,j])⟩
  let y : ↥S := ⟨(j,i),hc (by simp [terminalSet,cornerCells,i,j])⟩
  let z : ↥S := ⟨(j,j),hc (by simp [terminalSet,cornerCells,j])⟩
  obtain ⟨p,hp⟩ := hG.exists_isPath r x
  obtain ⟨q,hq⟩ := hG.exists_isPath r y
  obtain ⟨s,hs⟩ := hG.exists_isPath r z
  have cover (v : ↥S) : v ∈ p.support ∨ v ∈ q.support ∨ v ∈ s.support := by
    obtain ⟨t,ht,hv⟩ := hf r v
    rw [mem_liftTerminals] at ht
    have hr0 : r.val = (i,i) := Prod.ext (Fin.ext hr) (Fin.ext hr')
    change t.val ∈ ([(i,i),(i,j),(j,i),(j,j)] : List (Cell n)).toFinset at ht
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
    have ht' : t = r ∨ t = x ∨ t = y ∨ t = z := by
      simp only [Subtype.ext_iff,hr0,x,y,z]
      exact ht
    rcases ht' with h|h|h|h <;> subst t
    · have hh : v = r := by simpa using hv .nil
      exact .inl (hh.symm ▸ p.start_mem_support)
    · exact .inl (hv p)
    · exact .inr (.inl (hv q))
    · exact .inr (.inr (hv s))
  have hl {u : ↥S} (a : (subG S).Walk r u) (hu : row u = n-1 ∨ col u = n-1) :
      2 ≤ a.length := by
    by_contra! h
    rcases show a.length=0 ∨ a.length=1 by omega with h|h
    · have he := exy.mp (a.getVert_zero.symm.trans (h ▸ a.getVert_length))
      omega
    · have he := a.adj_getVert_succ (i:=0) (by omega)
      have e : a.getVert 1 = u := h ▸ a.getVert_length
      change (subG S).Adj (a.getVert 0) (a.getVert 1) at he
      rw [a.getVert_zero,e,axy] at he
      omega
  have lp := hl p (.inr rfl)
  have lq := hl q (.inl rfl)
  have ls := hl s (.inl rfl)
  have ap : (subG S).Adj r (p.getVert 1) := by simpa using p.adj_getVert_succ (i:=0) (by omega)
  have aq : (subG S).Adj r (q.getVert 1) := by simpa using q.adj_getVert_succ (i:=0) (by omega)
  have as' : (subG S).Adj r (s.getVert 1) := by simpa using s.adj_getVert_succ (i:=0) (by omega)
  have dup := three_exits hr hr' ap aq as'
  have bound : Fintype.card ↥S + 1 ≤ p.length + q.length + s.length := by
    rcases dup with h|h|h
    · exact count_paths hr hr' hsq hp hq hs lp lq cover h as'
    · have hh := count_paths hr hr' hsq hp hs hq lp ls (fun v => by have := cover v; tauto) h aq
      omega
    · have hh := count_paths hr hr' hsq hq hs hp lq ls (fun v => by have := cover v; tauto) h ap
      omega
  by_cases h : Fintype.card ↥S + 1 ≤ 3*p.length
  · exact ⟨_,p,hp,h⟩
  by_cases h' : Fintype.card ↥S + 1 ≤ 3*q.length
  · exact ⟨_,q,hq,h'⟩
  exact ⟨_,s,hs,by omega⟩
end Geometry

private theorem extra_path {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {r : V}
    (hG : G.Connected) (hm : DeletionMinimal G C) (hf : Forces G C)
    (hC : C.card = 4) (hr : r ∈ C) (hn : NoSquare G r)
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (he : Fintype.card V ≤ G.edgeFinset.card) :
    ∃ t, ∃ w : G.Walk r t, w.IsPath ∧ Fintype.card V + 6 ≤ 3*w.length := by
  classical
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  have hnt : ¬ G ≤ T := by
    intro h
    have hs : G.edgeFinset ⊆ T.edgeFinset := by
      intro e he'
      exact mem_edgeFinset.mpr (edgeSet_mono h (mem_edgeFinset.mp he'))
    have hc := card_le_card hs
    have ht := hT.card_edgeFinset
    omega
  have ha : ∃ a b, G.Adj a b ∧ ¬ T.Adj a b := by
    by_contra! hh
    exact hnt (fun {x y} => hh x y)
  obtain ⟨a,b,hab,ht⟩ := ha
  obtain ⟨x,y,_,_,ax,xy,yb,ay,bx⟩ := chord_has_two_middle hTG hT hC hm htri hab ht
  exact cycle_path hG hf hC hr hn (hTG ax) (hTG xy) (hTG yb) hab.symm ay bx.symm

private theorem maze_size {n : ℕ} (hn : 3 ≤ n) {S : Finset (Cell n)}
    (hg : Good S (terminalSet n (by omega))) (k : ℕ)
    (he : (subG S).edgeFinset.card + 1 ≤ S.card + k) :
    6*S.card ≤ 4*n^2 + 8 + 6*k := by
  by_cases h3 : n=3
  · have hh := grid_induced_edge_bound n (by omega) S
    change 4*S.card + _ ≤ (subG S).edgeFinset.card + 2*n^2 + 2*n at hh
    have hpow : n^2 = 9 := by rw [h3]; decide
    omega
  have hh := all_sides (by omega) S hg
  have hu := energy_sum (by omega) S _ (terminalSet_card n (by omega)) hg
  by_cases h5 : n=5
  · have hpow : n^2 = 25 := by rw [h5]; decide
    rw [if_pos h5] at hh
    omega
  rw [if_neg h5] at hh
  have hm : n^2 % 3 = 0 ∨ n^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h <;> rw [h] <;> decide
  omega

set_option maxHeartbeats 650000 in
private theorem cover_bound {n : ℕ} (hn : 3 ≤ n) {S S₀ : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : terminalSet n (by omega) ⊆ S) (hG : (subG S).Connected)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → terminalSet n (by omega) ⊆ U →
      (subG U).Connected → S.card ≤ U.card) {r : ↥S} (hr : row r = 0) (hr' : col r = 0) :
    ∃ u, ∃ w : (subG S).Walk r u, (∀ v, v ∈ w.support) ∧ 9*w.length ≤ 10*n^2 := by
  have hC := terminalSet_card n (by omega)
  let : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]; have := card_le_card hc; omega)
  have hm := deletionMinimal_of_min hS hc hmin
  have hf := forced_of_min hS hc (card_pos.mp (by omega)) hmin
  have hg := good_of_min hc hC hG hm
  have ns := no_square hn hc hG hm hr hr'
  have he : (subG S).edgeFinset.card ≤ S.card := by
    simpa only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] using
      induced_edge_upper hS hc hC hG hmin
  have finish (k : ℕ) (he' : (subG S).edgeFinset.card + 1 ≤ S.card + k)
      (u : ↥S) (p : (subG S).Walk r u) (hp : p.IsPath)
      (hl : Fintype.card ↥S + 1 + 5*k ≤ 3*p.length) :
      ∃ v, ∃ w : (subG S).Walk r v, (∀ x, x ∈ w.support) ∧ 9*w.length ≤ 10*n^2 := by
    obtain ⟨w,hw,hlw⟩ := extend_cover hG p hp
    refine ⟨_,w,hw,?_⟩
    simp only [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset] at hlw
    have hsize := maze_size hn hg k he'
    have hsc := card_le_card hc
    have eq : Fintype.card ↥S = S.card := Fintype.card_coe S
    omega
  by_cases hlt : (subG S).edgeFinset.card < S.card
  · obtain ⟨u,p,hp,hl⟩ := basic_path hn hc hG hf hr hr' ns
    exact finish 0 (by omega) u p hp (by omega)
  have hrc : r ∈ liftTerminals hc := by
    rw [mem_liftTerminals]
    have hr0 : r.val = ((⟨0,by omega⟩ : Fin n),(⟨0,by omega⟩ : Fin n)) :=
      Prod.ext (Fin.ext hr) (Fin.ext hr')
    simp [terminalSet,cornerCells,hr0]
  have ht (a b c : ↥S) : (subG S).Adj a b → (subG S).Adj b c → ¬ (subG S).Adj a c :=
    grid_trianglefree n a.val b.val c.val
  obtain ⟨u,p,hp,hl⟩ := extra_path hG hm hf ((card_liftTerminals hc).trans hC) hrc ns ht
    (by simp only [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset]; omega)
  simp only [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset] at hl
  exact finish 1 (by omega) u p hp (by rw [Fintype.card_coe]; omega)

theorem fixed_corner_bound (n : ℕ) (hn : 2 ≤ n) (E : Set (ℕ × ℕ)) (hm : IsMaze n E)
    (hex : ∃ l, IsTour n E l) :
    ∃ l, IsTour n E l ∧ 9*(l.length-1) ≤ 10*n^2 := by
  by_cases h2 : n=2
  · subst n
    let l : List (ℕ × ℕ) := [(0,0),(0,1),(1,1),(1,0)]
    refine ⟨l,⟨rfl,?_,?_,?_⟩,by decide⟩
    · simp [l,OMA.S_oeis_a335753_c2.Adj,List.isChain_cons_cons]
    · intro p hp
      apply hm.2
      simp [l,corners] at hp ⊢
      tauto
    · intro p hp
      simp [l,corners] at hp ⊢
      tauto
  have hn' : 0 < n := by omega
  obtain ⟨l,hl⟩ := hex
  obtain ⟨S,hS,hc,hG,hmin⟩ := minimum_connecting (exists_connected_terminals n hn' E hm hl)
  let i : Fin n := ⟨0,hn'⟩
  let r : ↥S := ⟨(i,i),hc (by simp [terminalSet,cornerCells,i])⟩
  obtain ⟨u,w,hw,hlen⟩ := cover_bound (by omega : 3 ≤ n) hS hc hG hmin (r:=r) rfl rfl
  let f : subG S →g grid n := (SimpleGraph.Embedding.induce (S : Set (Cell n))).toHom
  let q := w.map f
  have hs : q.support = w.support.map (fun x : ↥S => x.val) := Walk.support_map f w
  refine ⟨q.support.map cellVal,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [List.head?_map,List.head?_eq_some_head q.support_ne_nil,q.head_support]
    rfl
  · exact List.isChain_map_of_isChain cellVal (fun _ _ h => grid_adj_raw.mp h) q.isChain_adj_support
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    rw [hs] at hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact mem_openCells.mp (hS a.2)
  · intro v hv
    rw [← map_cornerCells n hn'] at hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    apply List.mem_map.mpr
    refine ⟨b,?_,rfl⟩
    rw [hs]
    exact List.mem_map.mpr ⟨⟨b,hc (List.mem_toFinset.mpr hb)⟩,hw _,rfl⟩
  · rw [List.length_map,Walk.length_support,Nat.add_sub_cancel,show q.length = w.length from Walk.length_map f w]
    exact hlen

end A335753

theorem OMA.solution : type_of% @OMA.S_oeis_a335753_c2.main := by
  exact A335753.fixed_corner_bound
