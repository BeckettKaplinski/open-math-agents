import OMAStatements.S_mo_194567_c2

open SimpleGraph Finset
namespace ForcedGraphs
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma common (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (G.neighborFinset a ∩ G.neighborFinset b).card =
      Fintype.card (G.commonNeighbors a b) := by
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  exact Equiv.setCongr (by ext; simp [commonNeighbors])

private lemma count (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :
    ∑ x ∈ s, (t ∩ G.neighborFinset x).card =
    ∑ y ∈ t, (s ∩ G.neighborFinset y).card := by
  have aux (a : V) (b : Finset V) :
      (b ∩ G.neighborFinset a).card = ∑ x ∈ b, if G.Adj a x then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [aux]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (G.adj_comm b a) rfl rfl

private lemma conway (h : G.IsSRGWith 99 14 1 2) (v : V) :
    ∃ (s : Finset V) (x : V), s.card = 14 ∧ s ⊆ G.neighborFinset v ∧
      (∀ a ∈ s, (s ∩ G.neighborFinset a).card = 1) ∧
      x ≠ v ∧ ¬ G.Adj v x ∧ (s ∩ G.neighborFinset x).card = 2 ∧
      (∀ a ∈ s ∩ G.neighborFinset x, ∀ b ∈ s ∩ G.neighborFinset x, ¬ G.Adj a b) := by
  have hv : (G.neighborFinset v).card = 14 := by exact h.regular v
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert v (G.neighborFinset v)).card < (univ : Finset V).card by
      rw [card_insert_of_notMem (by simp), hv, card_univ, h.card]; decide)
  have hx' := hx.2
  simp at hx'
  refine ⟨_, x, hv, Subset.rfl, fun a ha => ?_, hx'.1, hx'.2, ?_, ?_⟩
  · rw [common, h.of_adj v a (by simpa using ha)]
  · rw [common, h.of_not_adj (Ne.symm hx'.1) hx'.2]
  · intro a ha b hb hab
    have hab' : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
      rw [common, h.of_adj a b hab]
    simp only [mem_inter, mem_neighborFinset] at ha hb
    exact hx'.1 (card_le_one.mp hab' x (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ha.2.symm, (G.mem_neighborFinset _ _).mpr hb.2.symm⟩) v
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.1.symm, (G.mem_neighborFinset _ _).mpr hb.1.symm⟩))

omit [Fintype V] in
private lemma pick {s : Finset V} {n : ℕ} (h : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih (by omega)
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
    exact ⟨insert x t, insert_subset hx ht, by rw [card_insert_of_notMem hx', he]⟩

-- Count the union of the external neighbourhoods of a putative five-clique.
private lemma small (h : G.IsSRGWith 76 30 8 14) (s : Finset V)
    (cl : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) : s.card ≤ 4 := by
  by_contra! big
  obtain ⟨c,cs,hc⟩ := pick (show 5 ≤ s.card by omega)
  let f := fun a => G.neighborFinset a \ c
  have one (a) (ha : a ∈ c) : 26 ≤ (f a).card := by
    have sub : G.neighborFinset a ∩ c ⊆ c.erase a := by
      intro x hx
      simp at hx
      exact mem_erase.mpr ⟨hx.1.ne.symm,hx.2⟩
    have u := card_le_card sub
    rw [card_erase_of_mem ha, hc] at u
    have d : (G.neighborFinset a).card = 30 := h.regular a
    have e := card_sdiff_add_card_inter (G.neighborFinset a) c
    unfold f
    omega
  have two (a) (ha : a ∈ c) (b) (hb : b ∈ c) (ab : a ≠ b) :
      (f a ∩ f b).card ≤ 5 := by
    let t := G.neighborFinset a ∩ G.neighborFinset b
    have ht : t.card = 8 := (common G a b).trans (h.of_adj a b (cl a (cs ha) b (cs hb) ab))
    have sub : (c.erase a).erase b ⊆ t ∩ c := by
      intro x hx
      simp only [mem_erase] at hx
      simp only [t, mem_inter, mem_neighborFinset]
      exact ⟨⟨cl a (cs ha) x (cs hx.2.2) hx.2.1.symm,
        cl b (cs hb) x (cs hx.2.2) hx.1.symm⟩,hx.2.2⟩
    have u := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩), card_erase_of_mem ha, hc] at u
    have l : f a ∩ f b ⊆ t \ c := by
      intro x hx
      simp only [f, mem_inter, mem_sdiff] at hx
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx.1.1,hx.2.1⟩,hx.1.2⟩
    have := card_le_card l
    have := card_sdiff_add_card_inter t c
    omega
  have lower (u : Finset V) (hu : u ⊆ c) :
      57 * u.card ≤ 2 * (u.biUnion f).card + 5 * u.card ^ 2 := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      obtain ⟨ac,uc⟩ := insert_subset_iff.mp hu
      have sub : f a ∩ u.biUnion f ⊆ u.biUnion (fun b => f a ∩ f b) := by
        intro x hx
        obtain ⟨hx,hy⟩ := mem_inter.mp hx
        obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hx,hx'⟩⟩
      have bound : (f a ∩ u.biUnion f).card ≤ u.card * 5 := by
        refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
        simpa using (sum_le_sum (s := u) (f := fun b => (f a ∩ f b).card)
          (g := fun _ => 5) fun b hb => two a ac b (uc hb) (by rintro rfl; contradiction))
      rw [card_insert_of_notMem ha, biUnion_insert]
      nlinarith [ih uc, one a ac, card_union_add_card_inter (f a) (u.biUnion f)]
  have l := lower c Subset.rfl
  rw [hc] at l
  have u := card_le_univ (c.biUnion f)
  rw [h.card] at u
  omega

private def Free (G : SimpleGraph V) (s : Finset V) :=
  ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b

omit [Fintype V] [DecidableRel G.Adj] in
private lemma extend {s : Finset V} (hs : Free G s) {x : V}
    (hx : ∀ a ∈ s, ¬ G.Adj x a) : Free G (insert x s) := by
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · simp
  · exact hx _ hb'
  · exact fun e => hx _ ha' e.symm
  · exact hs _ ha' _ hb'

-- Two nonadjacent private neighbours could replace their sole neighbour.
private lemma privateBound (h : G.IsSRGWith 76 30 8 14) {s n : Finset V}
    (sn : s ⊆ n) (hs : Free G s)
    (mx : ∀ t ⊆ n, Free G t → t.card ≤ s.card) (a : V) (ha : a ∈ s) :
    ((n \ s).filter fun x => s ∩ G.neighborFinset x = {a}).card ≤ 4 := by
  apply small h
  intro x hx y hy ne
  obtain ⟨hx,hxa⟩ := mem_filter.mp hx
  obtain ⟨hy,hya⟩ := mem_filter.mp hy
  obtain ⟨xn,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yn,ys⟩ := mem_sdiff.mp hy
  have aux (z : V) (hz : s ∩ G.neighborFinset z = {a}) :
      ∀ b ∈ s.erase a, ¬ G.Adj z b := by
    intro b hb e
    obtain ⟨ba,bs⟩ := mem_erase.mp hb
    have be : b ∈ s ∩ G.neighborFinset z := mem_inter.mpr ⟨bs, by simpa using e⟩
    rw [hz] at be
    exact ba (mem_singleton.mp be)
  by_contra e
  have f : Free G (s.erase a) :=
    fun b hb c hc => hs b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have m := mx (insert x (insert y (s.erase a)))
    (insert_subset xn (insert_subset yn ((erase_subset _ _).trans sn)))
    (extend (extend f (aux y hya)) (by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact e
      · exact aux x hxa _ hb))
  rw [card_insert_of_notMem (by simp [ne,xs]), card_insert_of_notMem (by simp [ys]),
    card_erase_of_mem ha] at m
  have := card_pos.mpr ⟨a,ha⟩
  omega

private lemma star (h : G.IsSRGWith 76 30 8 14) (v : V) :
    ∃ (s : Finset V) (x : V), s.card = 5 ∧ s ⊆ G.neighborFinset v ∧
      (∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b) ∧ G.Adj v x ∧ x ∉ s ∧
      (s ∩ G.neighborFinset x).card = 1 := by
  classical
  let n := G.neighborFinset v
  have hn : n.card = 30 := h.regular v
  have localDeg (x) (hx : x ∈ n) : (n ∩ G.neighborFinset x).card = 8 :=
    (common G v x).trans (h.of_adj v x (by simpa [n] using hx))
  obtain ⟨s,hs,m⟩ := exists_max_image (n.powerset.filter (Free G)) Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Free]⟩⟩
  obtain ⟨sn,f⟩ := mem_filter.mp hs
  replace sn := mem_powerset.mp sn
  have mx : ∀ t ⊆ n, Free G t → t.card ≤ s.card :=
    fun t ht ft => m t (mem_filter.mpr ⟨mem_powerset.mpr ht,ft⟩)
  let r := n \ s
  let d := fun x => (s ∩ G.neighborFinset x).card
  have hr : r.card + s.card = 30 := by
    have := card_le_card sn
    unfold r
    rw [card_sdiff_of_subset sn]
    omega
  have pos (x) (hx : x ∈ r) : 1 ≤ d x := by
    obtain ⟨xn,xs⟩ := mem_sdiff.mp hx
    by_contra! bad
    have e : s ∩ G.neighborFinset x = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ bad))
    have b := mx _ (insert_subset xn sn) (extend f (by
      intro a ha adj
      have ha' : a ∈ s ∩ G.neighborFinset x := mem_inter.mpr ⟨ha,by simpa using adj⟩
      simp [e] at ha'))
    rw [card_insert_of_notMem xs] at b
    omega
  have total : ∑ x ∈ r, d x = s.card * 8 := by
    unfold d
    rw [count]
    have eq (a) (ha : a ∈ s) : r ∩ G.neighborFinset a = n ∩ G.neighborFinset a := by
      ext x
      simp only [r, mem_inter, mem_sdiff, mem_neighborFinset]
      exact ⟨fun p => ⟨p.1.1,p.2⟩, fun p => ⟨⟨p.1,fun hx => f a ha x hx p.2⟩,p.2⟩⟩
    calc
      _ = ∑ _a ∈ s, 8 := sum_congr rfl fun a ha => by rw [eq a ha, localDeg a (sn ha)]
      _ = _ := by simp
  have upper : s.card ≤ 15 := by
    have b : ∑ x ∈ r, d x ≤ ∑ _x ∈ r, 8 := by
      apply sum_le_sum
      intro x hx
      rw [← localDeg x (mem_sdiff.mp hx).1]
      exact card_le_card (inter_subset_inter sn Subset.rfl)
    rw [total] at b
    simp only [sum_const, smul_eq_mul] at b
    omega
  have lower : 5 ≤ s.card := by
    let p := fun a => r.filter fun x => s ∩ G.neighborFinset x = {a}
    have sub : r.filter (fun x => d x = 1) ⊆ s.biUnion p := by
      intro x hx
      obtain ⟨xr,dx⟩ := mem_filter.mp hx
      obtain ⟨a,ha⟩ := card_eq_one.mp dx
      have as : a ∈ s := (mem_inter.mp (show a ∈ s ∩ G.neighborFinset x by simp [ha])).1
      exact mem_biUnion.mpr ⟨a,as,mem_filter.mpr ⟨xr,ha⟩⟩
    have b : (r.filter fun x => d x = 1).card ≤ s.card * 4 := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      simpa using (sum_le_sum (s := s) (f := fun a => (p a).card)
        (g := fun _ => 4) fun a ha => privateBound h sn f mx a ha)
    rw [card_filter] at b
    have z : ∑ _x ∈ r, 2 ≤ ∑ x ∈ r, (d x + if d x = 1 then 1 else 0) := by
      apply sum_le_sum
      intro x hx
      have := pos x hx
      split <;> omega
    rw [sum_add_distrib, total, sum_const, smul_eq_mul] at z
    omega
  -- Some outside vertex misses at least four members of the independent set.
  have witness : ∃ x ∈ r, d x + 4 ≤ s.card := by
    by_contra! no
    have z : ∑ _x ∈ r, s.card ≤ ∑ x ∈ r, (d x + 3) := by
      apply sum_le_sum
      intro x hx
      have := no x hx
      omega
    rw [sum_add_distrib, total, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at z
    have q : 15 ≤ r.card := by omega
    have extra := Nat.mul_le_mul_left (s.card - 5) q
    have eq := congrArg (fun k => k * r.card) (Nat.sub_add_cancel lower)
    simp only [add_mul] at eq
    rw [mul_comm r.card s.card] at z
    omega
  obtain ⟨x,xr,dx⟩ := witness
  have b := card_sdiff_add_card_inter s (G.neighborFinset x)
  unfold d at dx
  obtain ⟨t,ts,ct⟩ := pick (show 4 ≤ (s \ G.neighborFinset x).card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (s ∩ G.neighborFinset x).card from pos x xr)
  obtain ⟨as',ax⟩ := mem_inter.mp ha
  have sub : insert a t ⊆ s := insert_subset as' (ts.trans sdiff_subset)
  obtain ⟨xn,xs⟩ := mem_sdiff.mp xr
  refine ⟨insert a t,x,?_,sub.trans sn,fun b hb c hc => f b (sub hb) c (sub hc),
    by simpa [n] using xn,fun hx => xs (sub hx),?_⟩
  · rw [card_insert_of_notMem (fun at' => (mem_sdiff.mp (ts at')).2 ax), ct]
  · apply card_eq_one.mpr
    refine ⟨a,?_⟩
    ext y
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hy,hy'⟩
      exact hy.resolve_right fun yt => (mem_sdiff.mp (ts yt)).2 hy'
    · rintro rfl
      exact ⟨Or.inl rfl,ax⟩

end ForcedGraphs

theorem OMA.solution : type_of% @OMA.S_mo_194567_c2.main := by
  constructor
  · intro V _ _ G _ h v
    exact ForcedGraphs.star h v
  · intro V _ _ G _ h v
    exact ForcedGraphs.conway h v
