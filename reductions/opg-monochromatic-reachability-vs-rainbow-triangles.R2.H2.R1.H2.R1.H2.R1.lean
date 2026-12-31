import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1.H2.R1 of step opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1_H2_R1

open Relation
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-!
A cut constraint on the missed-predecessor cycle.

For any vertex x and colour d, look at the complement of the d-reach
of x. Take the terminal block just before x, or any part B containing
the predecessor whose entries from outside come from the d-reach.
Some w in B must beat x in a different colour. In particular, for d
the colour of x → f x there is a common in-neighbour w of x and f x
which f x can reach only in the third colour. At a pair of equal
successive colours this witness cannot be the predecessor of x.

The two remaining cases distinguish a properly coloured cycle from
one with a repeated consecutive colour. The cut restriction applies
to every vertex and every colour in both cases.

For the minimum-counterexample cycle and interval method see
Georgakopoulos and Sprüssel, arXiv:0904.1967, Lemmas 2.1 and 2.5.
-/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (c : V → V → Fin 3) (f : Equiv.Perm V),
    let R := fun k a b => TransGen (fun v w => G.Adj v w ∧ c v w = k) a b
    5 ≤ Fintype.card V → IsTournament G →
    (∀ a b t, G.Adj a b → G.Adj b t → G.Adj t a →
      c a b = c b t ∨ c b t = c t a ∨ c a b = c t a) →
    (∀ v, G.Adj v (f v)) →
    (∀ u v, u ≠ f v → ((∃ k, R k (f v) u) ↔ u ≠ v)) →
    (∀ S : Finset V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Finset.univ) →
    (∀ x d (B : Finset V), f.symm x ∈ B → x ∉ B →
      (∀ v ∈ B, ¬ R d x v) →
      (∀ v, f v ∈ B → v ∉ B → v = x ∨ R d x v) →
      ∃ w ∈ B, G.Adj w x ∧ c w x ≠ d) →
    (∀ x, ∃ w, G.Adj w x ∧ G.Adj w (f x) ∧ c w x ≠ c x (f x) ∧
      ¬ R (c x (f x)) x w ∧ (∃ k, R k (f x) w) ∧
      ∀ k, R k (f x) w → k ≠ c w x ∧ k ≠ c x (f x)) →
    (∀ x, c x (f x) ≠ c (f x) (f (f x))) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (c : V → V → Fin 3) (f : Equiv.Perm V),
    let R := fun k a b => TransGen (fun v w => G.Adj v w ∧ c v w = k) a b
    5 ≤ Fintype.card V → IsTournament G →
    (∀ a b t, G.Adj a b → G.Adj b t → G.Adj t a →
      c a b = c b t ∨ c b t = c t a ∨ c a b = c t a) →
    (∀ v, G.Adj v (f v)) →
    (∀ u v, u ≠ f v → ((∃ k, R k (f v) u) ↔ u ≠ v)) →
    (∀ S : Finset V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Finset.univ) →
    (∀ x d (B : Finset V), f.symm x ∈ B → x ∉ B →
      (∀ v ∈ B, ¬ R d x v) →
      (∀ v, f v ∈ B → v ∉ B → v = x ∨ R d x v) →
      ∃ w ∈ B, G.Adj w x ∧ c w x ≠ d) →
    (∀ x, ∃ w, G.Adj w x ∧ G.Adj w (f x) ∧ c w x ≠ c x (f x) ∧
      ¬ R (c x (f x)) x w ∧ (∃ k, R k (f x) w) ∧
      ∀ k, R k (f x) w → k ≠ c w x ∧ k ≠ c x (f x)) →
    (∃ x, c x (f x) = c (f x) (f (f x))) → False

/-- A local obstruction on any set B outside the d-reach of x.
Suppose B contains a vertex u missed by x. If every vertex of B
beating x does so in d, every internal monochromatic source of B
must reach x in d. -/
theorem crossing {V : Type} (G : Digraph V) (c : V → V → Fin 3)
    (T : IsTournament G)
    (tri : ∀ a b t, G.Adj a b → G.Adj b t → G.Adj t a →
      c a b = c b t ∨ c b t = c t a ∨ c a b = c t a)
    (x u : V) (d : Fin 3) (B : Finset V)
    (unseen : ∀ k, ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) x u)
    (hu : u ∈ B) (hx : x ∉ B)
    (outside : ∀ v ∈ B, ¬ TransGen (fun a b => G.Adj a b ∧ c a b = d) x v)
    (uniform : ∀ v ∈ B, G.Adj v x → c v x = d)
    (y : V) (hy : y ∈ B)
    (source : ∀ v ∈ B, v ≠ y → ∃ k, TransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ G.Adj a b ∧ c a b = k) y v) :
    TransGen (fun a b => G.Adj a b ∧ c a b = d) y x := by
  by_contra deny
  have xu : ¬ G.Adj x u := fun e => unseen _ (.single ⟨e, rfl⟩)
  have ux := (T.2 u x (fun e => hx (e ▸ hu))).mpr xu
  have xy : G.Adj x y := by
    apply (T.2 x y (fun e => hx (e.symm ▸ hy))).mpr
    intro yx
    exact deny (.single ⟨yx, uniform y hy yx⟩)
  obtain ⟨k, path⟩ := source u hu (fun e => xu (e.symm ▸ xy))
  have kd : k ≠ d := by
    intro e
    subst k
    apply deny
    exact .tail (TransGen.lift id (fun _ _ h => h.2.2) _ _ path) ⟨ux, uniform u hu ux⟩
  -- If the walk has not stayed in the out-neighbourhood of x, it
  -- has already given x a path of colour k to its current endpoint.
  have advance (a b : V) (ha : a ∈ B) (hb : b ∈ B) (ab : G.Adj a b)
      (ck : c a b = k) (xa : G.Adj x a) :
      G.Adj x b ∨ TransGen (fun v w => G.Adj v w ∧ c v w = k) x b := by
    by_cases xb : G.Adj x b
    · exact .inl xb
    have bx := (T.2 b x (fun e => hx (e ▸ hb))).mpr xb
    have bd := uniform b hb bx
    rcases tri _ _ _ xa ab bx with e | e | e
    · exact .inr (.tail (.single ⟨xa,e.trans ck⟩) ⟨ab,ck⟩)
    · exact (kd (ck.symm.trans (e.trans bd))).elim
    · exact (outside a ha (.single ⟨xa,e.trans bd⟩)).elim
  have propagate : ∀ t, TransGen (fun a b => a ∈ B ∧ b ∈ B ∧ G.Adj a b ∧ c a b = k) y t →
      G.Adj x t ∨ TransGen (fun v w => G.Adj v w ∧ c v w = k) x t := by
    intro t ht
    induction ht with
    | single h => exact advance _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 xy
    | tail _ h ih =>
      rcases ih with he | hp
      · exact advance _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 he
      · exact .inr (.tail hp h.2.2)
  exact (propagate _ path).elim xu (unseen k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1.H1.lean
-- Credit: @PythonProgrammer77
private theorem four : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V inst G col
  dsimp only
  intro card T rainbow f arc reach
  have ne (a : V) : a ≠ f a := fun e => T.1 a (by have h := arc a; rw [← e] at h; exact h)
  have two (a : V) : a ≠ f (f a) := by
    intro e
    have h := arc (f a)
    rw [← e] at h
    exact (T.2 a (f a) (ne a)).mp (arc a) h
  have miss (a : V) (k : Fin 3) :
      ¬ TransGen (fun x y => G.Adj x y ∧ col x y = k) (f a) a :=
    fun p => ((reach a a (ne a)).mp ⟨k, p⟩) rfl
  -- In a cyclic triangle on two successive arcs, any repeated colour
  -- involving the closing arc would reach a missed predecessor.
  have turn (a : V) (h : G.Adj (f (f a)) a) :
      col a (f a) = col (f a) (f (f a)) := by
    rcases rainbow _ _ _ (arc a) (arc (f a)) h with e | e | e
    · exact e
    · exact (miss a _ (.tail (.single ⟨arc (f a), rfl⟩) ⟨h, e.symm⟩)).elim
    · exact (miss (f a) _ (.tail (.single ⟨h, rfl⟩) ⟨arc a, e⟩)).elim
  have three (a : V) : a ≠ f (f (f a)) := by
    intro e
    have h := arc (f (f a))
    rw [← e] at h
    have bad := miss (f (f a)) (col a (f a))
    rw [← e] at bad
    exact bad (.tail (.single ⟨arc a, rfl⟩) ⟨arc (f a), (turn a h).symm⟩)
  have four (a : V) : f (f (f (f a))) = a := by
    have h : ({a, f a, f (f a), f (f (f a))} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [card, ne, two, three]
    have m := h.symm ▸ (Finset.mem_univ (f (f (f (f a)))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with e | e | e | e
    · exact e
    · exact (three (f a) e.symm).elim
    · exact (two (f (f a)) e.symm).elim
    · exact (ne (f (f (f a))) e.symm).elim
  let c := fun a => col a (f a)
  -- Each diagonal forces one of the two opposite colour equalities.
  have diag (a : V) : c a = c (f a) ∨ c (f (f a)) = c (f (f (f a))) := by
    by_cases h : G.Adj (f (f a)) a
    · exact Or.inl (turn a h)
    · right
      apply turn (f (f a))
      rw [four]
      exact (T.2 _ _ (two a)).mpr h
  have noRun (a : V) (h : c a = c (f a)) (j : c (f a) = c (f (f a))) : False := by
    have bad := miss (f (f (f a))) (c a)
    rw [four] at bad
    exact bad (.tail (.tail (.single ⟨arc a, rfl⟩)
      ⟨arc (f a), h.symm⟩) ⟨arc (f (f a)), (h.trans j).symm⟩)
  have diff (a : V) (h : c a = c (f a)) : False := by
    rcases diag (f a) with j | j
    · exact noRun a h j
    · apply noRun (f (f (f a))) j
      rw [four]
      exact h
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact (diag a).elim (diff a) (diff (f (f a)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1.lean
-- Credit: @para1lel
-- Adapt the minimum tournament construction, retaining walks inside each proper subset.
private theorem card_ge_four {V : Type} [Fintype V] [Nonempty V] (f : V → V)
    (hinj : Function.Injective f) (h₁ : ∀ v, f v ≠ v) (h₂ : ∀ v, f (f v) ≠ v)
    (h₃ : ∀ v, f (f (f v)) ≠ v) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  classical
  have h21 : f (f v) ≠ f v := fun h => h₁ v (hinj h)
  have h31 : f (f (f v)) ≠ f v := fun h => h₂ v (hinj h)
  have h32 : f (f (f v)) ≠ f (f v) := fun h => h21 (hinj h)
  have h0 : v ∉ ({f v, f (f v), f (f (f v))} : Finset V) := by
    simp [Ne.symm (h₁ v), Ne.symm (h₂ v), Ne.symm (h₃ v)]
  have h1 : f v ∉ ({f (f v), f (f (f v))} : Finset V) := by
    simp [h21.symm, h31.symm]
  have h2 : f (f v) ∉ ({f (f (f v))} : Finset V) := by simpa using h32.symm
  calc
    4 = ({v, f v, f (f v), f (f (f v))} : Finset V).card := by
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_singleton]
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1.H2 := by
  classical
  intro proper repeatCase V inst G col
  dsimp only
  intro size hT tri perm edges misses _
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hno : ¬ ((∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a ∧
        col a b ≠ col b d ∧ col b d ≠ col d a ∧ col a b ≠ col d a) ∨
      ∃ u : V, ∀ w : V, w ≠ u → ∃ k : Fin 3,
        TransGen (fun x y => G.Adj x y ∧ col x y = k) u w) := by
    rintro (⟨a,b,t,ab,bt,ta,h,j,l⟩ | ⟨u,h⟩)
    · exact (tri a b t ab bt ta).elim h (fun e => e.elim j l)
    · obtain ⟨v,rfl⟩ := perm.surjective u
      have ne : v ≠ perm v := by
        intro e
        have hh := edges v
        rw [← e] at hh
        exact hT.1 v hh
      exact (misses v v ne).mp (h _ ne) rfl
  let Bad (n : ℕ) : Prop := ∃ (W : Type) (inst : Fintype W) (_ : Nonempty W)
      (D : Digraph W) (c : W → W → Fin 3),
    @Fintype.card W inst = n ∧ IsTournament D ∧
    ¬ ((∃ a b d : W, D.Adj a b ∧ D.Adj b d ∧ D.Adj d a ∧
        c a b ≠ c b d ∧ c b d ≠ c d a ∧ c a b ≠ c d a) ∨
      ∃ u : W, ∀ w : W, w ≠ u → ∃ k : Fin 3,
        TransGen (fun x y => D.Adj x y ∧ c x y = k) u w)
  have hex : ∃ n, Bad n := ⟨Fintype.card V, V, ‹Fintype V›, ‹Nonempty V›, G, col, rfl, hT, hno⟩
  obtain ⟨W, instW, nonemptyW, D, c, hcard, hD, hbad⟩ := Nat.find_spec hex
  let _ : Fintype W := instW
  let _ : Nonempty W := nonemptyW
  let reaches (a b : W) := ∃ k : Fin 3, TransGen (fun x y => D.Adj x y ∧ c x y = k) a b
  have htriangle (a b d : W) (hab : D.Adj a b) (hbd : D.Adj b d) (hda : D.Adj d a) :
      c a b = c b d ∨ c b d = c d a ∨ c a b = c d a := by
    by_contra! hcolors
    exact hbad (Or.inl ⟨a, b, d, hab, hbd, hda, hcolors⟩)
  have inside (S : Finset W) (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
      ∃ u ∈ S, ∀ w ∈ S, w ≠ u → ∃ k, TransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b ∧ c a b = k) u w := by
    let U := {u : W // u ∈ S}
    let _ : Fintype U := Finset.Subtype.fintype S
    let E : Digraph U := ⟨fun x y => D.Adj x.val y.val⟩
    let colors : U → U → Fin 3 := fun x y => c x.val y.val
    obtain ⟨u, hu⟩ := hne
    let _ : Nonempty U := ⟨⟨u, hu⟩⟩
    have hlt : Fintype.card U < Nat.find hex := by
      obtain ⟨w, hw⟩ : ∃ w : W, w ∉ S := by
        by_contra! hall
        exact hS (Finset.eq_univ_of_forall hall)
      rw [← hcard]
      exact Fintype.card_subtype_lt hw
    have hE : IsTournament E :=
      ⟨fun x => hD.1 x.val, fun x y hxy => hD.2 x.val y.val (fun h => hxy (Subtype.ext h))⟩
    have hgood : (∃ a b d : U, E.Adj a b ∧ E.Adj b d ∧ E.Adj d a ∧
          colors a b ≠ colors b d ∧ colors b d ≠ colors d a ∧ colors a b ≠ colors d a) ∨
        (∃ u : U, ∀ w : U, w ≠ u → ∃ k : Fin 3,
          TransGen (fun x y => E.Adj x y ∧ colors x y = k) u w) := by
      by_contra hnot
      exact Nat.find_min hex hlt ⟨U, ‹Fintype U›, ‹Nonempty U›, E, colors, rfl, hE, hnot⟩
    rcases hgood with ⟨a, b, d, hab, hbd, hda, hcol⟩ | ⟨a, ha⟩
    · exact (hbad (Or.inl ⟨a.val, b.val, d.val, hab, hbd, hda, hcol⟩)).elim
    · refine ⟨a.val, a.property, fun w hw hwa => ?_⟩
      obtain ⟨k, hk⟩ := ha ⟨w, hw⟩ (fun e => hwa (congrArg Subtype.val e))
      exact ⟨k, TransGen.lift Subtype.val
        (fun i j h => ⟨i.property, j.property, h⟩) a ⟨w, hw⟩ hk⟩
  have hproper (S : Finset W) (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
      ∃ u ∈ S, ∀ w ∈ S, w ≠ u → reaches u w := by
    obtain ⟨a,ha,h⟩ := inside S hne hS
    refine ⟨a,ha,fun w hw wa => ?_⟩
    obtain ⟨k,hk⟩ := h w hw wa
    exact ⟨k, TransGen.lift id (fun _ _ t => t.2.2) _ _ hk⟩
  have herase (v : W) : ∃ u : W, u ≠ v ∧ ∀ w : W, w ≠ v → w ≠ u → reaches u w := by
    let S := (Finset.univ : Finset W).erase v
    have hne : S.Nonempty := by
      by_contra hnil
      apply hbad
      refine Or.inr ⟨v, fun w hw => ?_⟩
      exact (hnil ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩).elim
    have hS : S ≠ Finset.univ := fun e =>
      Finset.notMem_erase v _ (e ▸ Finset.mem_univ v)
    obtain ⟨u, hu, hall⟩ := hproper S hne hS
    exact ⟨u, Finset.ne_of_mem_erase hu, fun w hw =>
      hall w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)⟩
  choose f hfixed hreach using herase
  have hmiss (v : W) : ¬ reaches (f v) v := by
    intro hv
    apply hbad
    refine Or.inr ⟨f v, fun w hwu => ?_⟩
    by_cases hwv : w = v
    · exact hwv.symm ▸ hv
    · exact hreach v w hwv hwu
  have hinj : Function.Injective f := by
    intro v w hvw
    by_contra hne
    have hwf : w ≠ f v := fun h => hfixed w (hvw.symm.trans h.symm)
    apply hmiss w
    rw [← hvw]
    exact hreach v w (Ne.symm hne) hwf
  let next : Equiv.Perm W := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have harc (v : W) : D.Adj v (f v) := by
    apply (hD.2 v (f v) (hfixed v).symm).mpr
    intro h
    exact hmiss v ⟨c (f v) v, TransGen.single ⟨h, rfl⟩⟩
  have htwo (v : W) : f (f v) ≠ v := by
    intro h
    have hback : D.Adj (f v) v := by simpa only [h] using harc (f v)
    exact (hD.2 v (f v) (hfixed v).symm).mp (harc v) hback
  have hthree (v : W) : f (f (f v)) ≠ v := by
    intro h
    have hclose : D.Adj (f (f v)) v := by simpa only [h] using harc (f (f v))
    rcases htriangle v (f v) (f (f v)) (harc v) (harc (f v)) hclose with h₁ | h₂ | h₃
    · apply hmiss (f (f v))
      rw [h]
      exact ⟨c v (f v), TransGen.tail (TransGen.single ⟨harc v, rfl⟩) ⟨harc (f v), h₁.symm⟩⟩
    · exact hmiss v ⟨c (f v) (f (f v)),
        TransGen.tail (TransGen.single ⟨harc (f v), rfl⟩) ⟨hclose, h₂.symm⟩⟩
    · exact hmiss (f v) ⟨c (f (f v)) v,
        TransGen.tail (TransGen.single ⟨hclose, rfl⟩) ⟨harc v, h₃⟩⟩
  have hcharacter (u v : W) (h : u ≠ next v) : reaches (next v) u ↔ u ≠ v := by
    constructor
    · intro hr he
      subst u
      exact hmiss v hr
    · exact fun hu => hreach v u hu h
  have hge := card_ge_four f hinj hfixed htwo hthree
  by_cases heq : Fintype.card W = 4
  · exact four W D c heq hD htriangle next harc hcharacter
  have big : 5 ≤ Fintype.card W := by omega
  have cyclic : ∀ S : Finset W, S.Nonempty → (∀ v ∈ S, next v ∈ S) → S = Finset.univ := by
    intro S hne hclosed
    by_contra hS
    obtain ⟨u, hu, hking⟩ := hproper S hne hS
    let U := {v : W // v ∈ S}
    let g : U → U := fun v => ⟨next v.val, hclosed v.val v.property⟩
    have hg : Function.Injective g := fun a b e => Subtype.ext (hinj (congrArg Subtype.val e))
    obtain ⟨v, hv⟩ := Finite.injective_iff_surjective.mp hg ⟨u, hu⟩
    have hvu : f v.val = u := congrArg Subtype.val hv
    exact hmiss v.val (hvu.symm ▸ hking v.val v.property (hvu ▸ (hfixed v.val).symm))

  let R := fun k a b => TransGen (fun v w => D.Adj v w ∧ c v w = k) a b
  have back (x : W) : ¬ reaches x (next.symm x) := by
    have h : ¬ reaches (next (next.symm x)) (next.symm x) := hmiss _
    rwa [Equiv.apply_symm_apply] at h
  have cut (x : W) (d : Fin 3) (B : Finset W) (hu : next.symm x ∈ B) (hx : x ∉ B)
      (out : ∀ v ∈ B, ¬ R d x v)
      (entry : ∀ v, next v ∈ B → v ∉ B → v = x ∨ R d x v) :
      ∃ w ∈ B, D.Adj w x ∧ c w x ≠ d := by
    by_contra! unif
    have hp : B ≠ Finset.univ := fun e => hx (e.symm ▸ Finset.mem_univ _)
    obtain ⟨y,hy,src⟩ := inside B ⟨_,hu⟩ hp
    have yx : R d y x := crossing D c hD htriangle x (next.symm x) d B
      (fun k h => back x ⟨k,h⟩) hu hx out unif y hy src
    obtain ⟨z,rfl⟩ := next.surjective y
    have hz : z ∉ B := by
      intro h
      obtain ⟨k,p⟩ := src z h (hfixed z).symm
      exact hmiss z ⟨k,TransGen.lift id (fun _ _ t => t.2.2) _ _ p⟩
    rcases entry z hy hz with e | h
    · subst z
      exact hmiss x ⟨d,yx⟩
    · exact hmiss z ⟨d,yx.trans h⟩
  have pair (x : W) : ∃ w, D.Adj w x ∧ D.Adj w (next x) ∧ c w x ≠ c x (next x) ∧
      ¬ R (c x (next x)) x w ∧ (∃ k, R k (next x) w) ∧
      ∀ k, R k (next x) w → k ≠ c w x ∧ k ≠ c x (next x) := by
    let d := c x (next x)
    let B := Finset.univ.filter (fun v => v ≠ x ∧ ¬ R d x v)
    have mem (v : W) : v ∈ B ↔ v ≠ x ∧ ¬ R d x v := by simp [B]
    have pred : next.symm x ≠ x := by
      intro e
      have h := next.apply_symm_apply x
      rw [e] at h
      exact hfixed x h
    have hu := (mem _).mpr ⟨pred,fun h => back x ⟨d,h⟩⟩
    have hx : x ∉ B := fun h => ((mem _).mp h).1 rfl
    have entry (v : W) (_ : next v ∈ B) (hv : v ∉ B) : v = x ∨ R d x v := by
      by_cases e : v = x
      · exact .inl e
      · exact .inr (Classical.byContradiction fun h => hv ((mem v).mpr ⟨e,h⟩))
    obtain ⟨w,hw,wx,ne⟩ := cut x d B hu hx (fun v h => ((mem v).mp h).2) entry
    obtain ⟨diff,no⟩ := (mem w).mp hw
    have wn : w ≠ next x := by
      intro e
      subst w
      exact no (.single ⟨harc x,rfl⟩)
    have distinct (k) (p : R k (next x) w) : k ≠ c w x ∧ k ≠ c x (next x) := by
      constructor
      · exact fun e => hmiss x ⟨k,p.tail ⟨wx,e.symm⟩⟩
      · intro e
        subst k
        exact no (.head ⟨harc x,rfl⟩ p)
    refine ⟨w,wx,?_,ne,no,(hcharacter w x wn).mpr diff,distinct⟩
    apply (hD.2 w (next x) wn).mpr
    intro edge
    have h := distinct _ (.single ⟨edge,rfl⟩)
    rcases htriangle x (next x) w (harc x) edge wx with e | e | e
    · exact h.2 e.symm
    · exact h.1 e
    · exact ne e.symm
  by_cases h : ∃ x, c x (next x) = c (next x) (next (next x))
  · exact repeatCase W D c next big hD htriangle harc hcharacter cyclic cut pair h
  · exact proper W D c next big hD htriangle harc hcharacter cyclic cut pair
      (fun x e => h ⟨x,e⟩)

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1_H2_R1
