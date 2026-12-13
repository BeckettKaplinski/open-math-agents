import OMAReductions.R_opg_double_critical_graph_conjecture_R2

/-!
For each edge we can isolate its ends as singleton classes of an optimal
coloring. Given a nonedge x,y, this forces a neighbor z of x missing y.
Compare a coloring isolating x,z with one isolating y. Match their classes
by intersection and direct each vertex from its first color to its second.
A switch on reachable classes forces both singleton sinks to be reachable
from the second color of y. A fork and the matched representative then
give a monochromatic independent triple avoiding x. This settles the case
of independence number at most two.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R2_H2_R1

open SimpleGraph OMA.S_opg_double_critical_graph_conjecture

variable {V C : Type} {G : SimpleGraph V} [Fintype C]

/-- Match the classes of two optimal colorings along their intersections.
If a set of classes meets too few classes on the other side, replacing just
that set by its intersections with the second partition saves a color. -/
private theorem align (a b : G.Coloring C)
    (opt : G.chromaticNumber = ↑(Fintype.card C)) :
    ∃ d : G.Coloring C, (∀ u v, d u = d v ↔ b u = b v) ∧
      ∀ i : C, ∃ v, a v = i ∧ d v = i := by
  classical
  let N (i : C) := Finset.univ.filter fun j => ∃ v, a v = i ∧ b v = j
  have hall (s : Finset C) : s.card ≤ (s.biUnion N).card := by
    let t := s.biUnion N
    have hit (v : V) (hv : a v ∈ s) : b v ∈ t :=
      Finset.mem_biUnion.mpr ⟨a v, hv, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, v, rfl, rfl⟩⟩
    let f : V → ↥t ⊕ ↥(sᶜ : Finset C) := fun v =>
      if h : a v ∈ s then Sum.inl ⟨b v, hit v h⟩
      else Sum.inr ⟨a v, Finset.mem_compl.mpr h⟩
    have proper {u v : V} (e : G.Adj u v) : f u ≠ f v := by
      by_cases hu : a u ∈ s <;> by_cases hv : a v ∈ s <;>
        simp [f, hu, hv, a.valid e, b.valid e, Subtype.ext_iff]
    have h := (Coloring.mk f proper).colorable.chromaticNumber_le
    rw [opt, ENat.natCast_le_natCast, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_coe, Finset.card_compl] at h
    have hs := Finset.card_le_univ s
    change s.card ≤ t.card
    omega
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨Coloring.mk (fun v => e.symm (b v))
    (fun h => e.symm.injective.ne (b.valid h)), fun u v => e.symm.injective.eq_iff, ?_⟩
  intro i
  obtain ⟨v, ha, hb⟩ := (Finset.mem_filter.mp (hmem i)).2
  refine ⟨v, ha, ?_⟩
  change e.symm (b v) = i
  rw [hb]
  exact e.symm_apply_apply i

/-- A singleton in an optimal coloring sees every other class. -/
private theorem sees (a : G.Coloring C)
    (opt : G.chromaticNumber = ↑(Fintype.card C)) {x y : V}
    (hne : x ≠ y) (hx : ∀ v, a v = a x → v = x) :
    ∃ v, G.Adj x v ∧ a v = a y := by
  classical
  by_contra hn
  let f (v : V) := if v = x then a y else a v
  have miss (v : V) : f v ≠ a x := by
    by_cases h : v = x
    · simpa only [f, if_pos h] using (fun he => hne (hx y he).symm : a y ≠ a x)
    · simpa only [f, if_neg h] using (fun he => h (hx v he) : a v ≠ a x)
  have valid {u v : V} (h : G.Adj u v) : f u ≠ f v := by
    by_cases hu : u = x
    · subst u
      rw [show f x = a y by simp [f], show f v = a v by simp [f, h.ne']]
      exact fun he => hn ⟨v, h, he.symm⟩
    by_cases hv : v = x
    · subst v
      rw [show f x = a y by simp [f], show f u = a u by simp [f, hu]]
      exact fun he => hn ⟨u, h.symm, he⟩
    simpa only [f, if_neg hu, if_neg hv] using a.valid h
  let c : G.Coloring {i : C // i ≠ a x} :=
    Coloring.mk (fun v => ⟨f v, miss v⟩)
      (fun h he => valid h (congrArg Subtype.val he))
  have h := c.colorable.chromaticNumber_le
  rw [opt, ENat.natCast_le_natCast] at h
  exact (not_lt_of_ge h) (Fintype.card_subtype_lt (x := a x) (by simp))

/-- Switch to the second coloring on all classes reachable from its singleton y.
If x stays outside, both x and y are singletons in the resulting coloring. -/
private theorem reach_singleton (a d : G.Coloring C)
    (opt : G.chromaticNumber = ↑(Fintype.card C))
    (meet : ∀ i : C, ∃ v, a v = i ∧ d v = i)
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hx : ∀ v, a v = a x → v = x) (hy : ∀ v, d v = d y → v = y) :
    Relation.ReflTransGen (fun i j => i ≠ j ∧ ∃ v, a v = i ∧ d v = j) (d y) (a x) := by
  classical
  let R : C → C → Prop := fun i j => i ≠ j ∧ ∃ v, a v = i ∧ d v = j
  let S := Relation.ReflTransGen R (d y)
  have closed (v : V) (h : S (a v)) : S (d v) := by
    by_cases eq : a v = d v
    · rwa [← eq]
    exact h.tail ⟨eq, v, rfl, rfl⟩
  have yes : S (a y) := by
    obtain ⟨v, hv, hv'⟩ := meet (d y)
    rw [← hy v hv', hv]
  by_contra no
  change ¬ S (a x) at no
  let f (v : V) := if S (a v) then d v else a v
  have side (v : V) : S (f v) ↔ S (a v) := by
    by_cases h : S (a v)
    · simp only [f, if_pos h, h, closed v h]
    · simp only [f, if_neg h]
  have valid {u v : V} (h : G.Adj u v) : f u ≠ f v := by
    intro e
    have iff : S (a u) ↔ S (a v) := by rw [← side, ← side v, e]
    by_cases hu : S (a u)
    · exact d.valid h (by simpa only [f, if_pos hu, if_pos (iff.mp hu)] using e)
    · exact a.valid h (by simpa only [f, if_neg hu, if_neg (mt iff.mpr hu)] using e)
  let c := Coloring.mk f valid
  have single (v : V) (e : c v = c x) : v = x := by
    change f v = f x at e
    have hv : ¬ S (a v) := by rw [← side, e, side]; exact no
    apply hx
    simpa only [f, if_neg hv, if_neg no] using e
  obtain ⟨v, hv, e⟩ := sees c opt hne single
  change f v = f y at e
  have hv' : S (a v) := by rw [← side, e, side]; exact yes
  have eq := hy v (by simpa only [f, if_pos hv', if_pos yes] using e)
  exact hn (eq ▸ hv)

/-- Each of two different singleton classes is a sink. Reaching both from
the same root requires branching, hence three different second colors
in one first class, counting its matched representative. -/
theorem branching (a b : G.Coloring C)
    (opt : G.chromaticNumber = ↑(Fintype.card C))
    {x z y : V} (hxz : G.Adj x z) (hxy : x ≠ y) (hzy : z ≠ y)
    (nx : ¬ G.Adj x y) (nz : ¬ G.Adj z y)
    (sx : ∀ v, a v = a x → v = x) (sz : ∀ v, a v = a z → v = z)
    (sy : ∀ v, b v = b y → v = y) :
    ∃ p q r, a p = a q ∧ a p = a r ∧
      b p ≠ b q ∧ b p ≠ b r ∧ b q ≠ b r := by
  obtain ⟨d, same, meet⟩ := align a b opt
  have dy (v : V) (h : d v = d y) := sy v ((same _ _).mp h)
  let R : C → C → Prop := fun i j => i ≠ j ∧ ∃ v, a v = i ∧ d v = j
  have rx : Relation.ReflTransGen R (d y) (a x) :=
    reach_singleton a d opt meet hxy nx sx dy
  have rz : Relation.ReflTransGen R (d y) (a z) :=
    reach_singleton a d opt meet hzy nz sz dy
  have stop (u : V) (su : ∀ v, a v = a u → v = u) {j : C}
      (h : Relation.ReflTransGen R (a u) j) : a u = j := by
    rcases h.cases_head with e | ⟨i, ⟨ne, v, hv, hd⟩, _⟩
    · exact e
    obtain ⟨w, hw, hw'⟩ := meet (a u)
    have ev : v = w := (su v hv).trans (su w hw).symm
    exact (ne (hw'.symm.trans (ev ▸ hd : d w = i))).elim
  by_contra bad
  have unique : Relator.RightUnique R := by
    rintro i j k ⟨nij, q, hq, hq'⟩ ⟨nik, r, hr, hr'⟩
    by_contra njk
    obtain ⟨p, hp, hp'⟩ := meet i
    refine bad ⟨p, q, r, hp.trans hq.symm, hp.trans hr.symm, ?_, ?_, ?_⟩
    · exact fun e => nij (hp'.symm.trans (((same p q).mpr e).trans hq'))
    · exact fun e => nik (hp'.symm.trans (((same p r).mpr e).trans hr'))
    · exact fun e => njk (hq'.symm.trans (((same q r).mpr e).trans hr'))
  rcases Relation.ReflTransGen.total_of_right_unique unique rx rz with h | h
  · exact a.valid hxz (stop x sx h)
  · exact a.valid hxz (stop z sz h).symm

/-- Give the ends of an edge their own two colors. -/
private theorem expose {k : ℕ} (crit : IsDoubleCritical G)
    (chi : G.chromaticNumber = ((k + 2 : ℕ) : ℕ∞))
    {x z : V} (e : G.Adj x z) :
    ∃ a : G.Coloring (Option (Option (Fin k))),
      (∀ v, a v = a x → v = x) ∧ (∀ v, a v = a z → v = z) := by
  classical
  let T := ({x, z} : Set V)ᶜ
  have hs : (G.induce T).chromaticNumber ≤ (k : ℕ∞) := by
    apply (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp
    rw [crit.2 x z e, chi]
    simp
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hs
  let f (v : V) : Option (Option (Fin k)) :=
    if h : v ∈ T then some (some (c ⟨v,h⟩))
    else if v = x then none else some none
  have fx (v : V) : f v = none ↔ v = x := by
    by_cases h : v ∈ T
    · have ne : v ≠ x := by intro eq; subst v; simp [T] at h
      simp [f, h, ne]
    simp [f, h]
  have fz (v : V) : f v = some none ↔ v = z := by
    by_cases h : v ∈ T
    · have ne : v ≠ z := by intro eq; subst v; simp [T] at h
      simp [f, h, ne]
    have hv : v = x ∨ v = z := by simp [T] at h; tauto
    rcases hv with rfl | rfl <;> simp [f, h, e.ne, e.ne']
  have valid {u v : V} (h : G.Adj u v) : f u ≠ f v := by
    intro eq
    have ux : u = x ↔ v = x := by rw [← fx, ← fx v, eq]
    have uz : u = z ↔ v = z := by rw [← fz, ← fz v, eq]
    have unx : u ≠ x := fun he => h.ne (he.trans (ux.mp he).symm)
    have unz : u ≠ z := fun he => h.ne (he.trans (uz.mp he).symm)
    have hu : u ∈ T := by simp [T, unx, unz]
    have hv : v ∈ T := by simp [T, mt ux.mpr unx, mt uz.mpr unz]
    apply c.valid (show (G.induce T).Adj ⟨u,hu⟩ ⟨v,hv⟩ from h)
    simpa only [f, dif_pos hu, dif_pos hv, Option.some.injEq] using eq
  exact ⟨Coloring.mk f valid, fun v h => (fx v).mp (h.trans ((fx x).mpr rfl)),
    fun v h => (fz v).mp (h.trans ((fz z).mpr rfl))⟩

/-- In a noncomplete graph with the edge exposure property, some optimal
coloring has a class of size at least three. In fact each nonedge x,y
gives such a class while keeping x a singleton. -/
theorem triple (conn : G.Connected) (opt : G.chromaticNumber = ↑(Fintype.card C))
    (all : ∀ u v, G.Adj u v → ∃ a : G.Coloring C,
      (∀ w, a w = a u → w = u) ∧ (∀ w, a w = a v → w = v))
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ a : G.Coloring C, (∀ v, a v = a x → v = x) ∧
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ a p = a q ∧ a p = a r := by
  obtain ⟨w⟩ := conn.preconnected x y
  obtain ⟨c, sc, _⟩ := all x w.snd (w.adj_snd (Walk.not_nil_of_ne hne))
  obtain ⟨b, sb, _⟩ := all y w.reverse.snd (w.reverse.adj_snd (Walk.not_nil_of_ne hne.symm))
  obtain ⟨z, xz, eq⟩ := sees c opt hne sc
  have nz : ¬ G.Adj z y := fun h => c.valid h eq
  have zy : z ≠ y := fun h => hn (h ▸ xz)
  obtain ⟨a, sx, sz⟩ := all x z xz
  obtain ⟨p, q, r, pq, pr, bpq, bpr, bqr⟩ :=
    branching a b opt xz hne zy hn nz sx sz sb
  exact ⟨a, sx, p, q, r, fun h => bpq (congrArg b h), fun h => bpr (congrArg b h),
    fun h => bqr (congrArg b h), pq, pr⟩

/-- An independent triple can be chosen outside any prescribed vertex
that has a nonneighbor. -/
theorem independent_away (conn : G.Connected)
    (opt : G.chromaticNumber = ↑(Fintype.card C))
    (all : ∀ u v, G.Adj u v → ∃ a : G.Coloring C,
      (∀ w, a w = a u → w = u) ∧ (∀ w, a w = a v → w = v))
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ s : Finset V, G.IsNIndepSet 3 s ∧ x ∉ s ∧
      ∃ a : G.Coloring C, (∀ v, a v = a x → v = x) ∧
        ∀ u ∈ s, ∀ v ∈ s, a u = a v := by
  classical
  obtain ⟨a, sx, p, q, r, pq, pr, qr, epq, epr⟩ := triple conn opt all hne hn
  let s : Finset V := {p,q,r}
  have mono (u : V) (hu : u ∈ s) : a u = a p := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact epq.symm
    · exact epr.symm
  refine ⟨s, ⟨?_, by simp [s, pq, pr, qr]⟩, ?_, a, sx,
    fun u hu v hv => (mono u hu).trans (mono v hv).symm⟩
  · exact G.isIndepSet_iff.mpr fun u hu v hv _ e =>
      a.valid e ((mono u hu).trans (mono v hv).symm)
  · intro hx
    have eq := (mono x hx).symm
    exact pq ((sx p eq).trans (sx q (epq.symm.trans eq)).symm)

/-- For independence number three, the triples are maximum independent
sets. Find an edge whose ends cannot both be singleton classes. -/
def H1 : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V),
    G.Connected → G.chromaticNumber = ↑(Fintype.card C) → 4 ≤ Fintype.card C →
    G.indepNum = 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y →
      ∃ s : Finset V, G.IsNIndepSet 3 s ∧ x ∉ s ∧
        ∃ a : G.Coloring C, (∀ v, a v = a x → v = x) ∧
          ∀ u ∈ s, ∀ v ∈ s, a u = a v) →
    ∃ u v, G.Adj u v ∧ ¬ ∃ a : G.Coloring C,
      (∀ w, a w = a u → w = u) ∧ (∀ w, a w = a v → w = v)

/-- The edge obstruction when larger independent sets are available. -/
def H2 : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V),
    G.Connected → G.chromaticNumber = ↑(Fintype.card C) → 4 ≤ Fintype.card C →
    4 ≤ G.indepNum →
    (∀ x y, x ≠ y → ¬ G.Adj x y →
      ∃ s : Finset V, G.IsNIndepSet 3 s ∧ x ∉ s ∧
        ∃ a : G.Coloring C, (∀ v, a v = a x → v = x) ∧
          ∀ u ∈ s, ∀ v ∈ s, a u = a v) →
    ∃ u v, G.Adj u v ∧ ¬ ∃ a : G.Coloring C,
      (∀ w, a w = a u → w = u) ∧ (∀ w, a w = a v → w = v)

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R2.H2 := by
  intro h3 h4 W _ F crit lower
  have finiteChi : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) F.colorable_of_fintype.chromaticNumber_le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp finiteChi
  have four : 4 ≤ n := by rw [← hn] at lower; exact_mod_cast lower
  let k := n - 2
  have hk : k + 2 = n := by dsimp [k]; omega
  let P := Option (Option (Fin k))
  have card : Fintype.card P = n := by simp [P]; omega
  have opt : F.chromaticNumber = ↑(Fintype.card P) := by rw [card, hn]
  have all (u v : W) (e : F.Adj u v) : ∃ a : F.Coloring P,
      (∀ w, a w = a u → w = u) ∧ (∀ w, a w = a v → w = v) :=
    expose (k := k) crit (by rw [hk, hn]) e
  have away := fun (x y : W) (ne : x ≠ y) (no : ¬ F.Adj x y) =>
    independent_away crit.1 opt all ne no
  apply top_unique
  intro x y h
  have ne : x ≠ y := h
  by_contra no
  obtain ⟨s, hs, _⟩ := away x y ne no
  have large := hs.isIndepSet.card_le_indepNum
  rw [hs.card_eq] at large
  have fourP : 4 ≤ Fintype.card P := by omega
  rcases (by omega : F.indepNum = 3 ∨ 4 ≤ F.indepNum) with eq | ge
  · obtain ⟨u, v, e, bad⟩ := h3 W P F crit.1 opt fourP eq away
    exact bad (all u v e)
  · obtain ⟨u, v, e, bad⟩ := h4 W P F crit.1 opt fourP ge away
    exact bad (all u v e)

end OMA.R_opg_double_critical_graph_conjecture_R2_H2_R1
