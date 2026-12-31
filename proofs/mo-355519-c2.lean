import OMAStatements.S_mo_355519_c2

open OMA.S_mo_355519_c2 Finset

namespace TwoCovers

variable {I J X : Type}

lemma nerveComplex (U : I → Set X) : IsComplex (nerve U) := by
  rintro s ⟨hs, x, hx⟩
  exact ⟨hs, fun _ h ht => ⟨ht, x, fun i hi => hx i (h hi)⟩⟩

lemma chainComplex (A : Type) [PartialOrder A] : IsComplex (chains A) := by
  rintro s ⟨hs, h⟩
  exact ⟨hs, fun _ sub ht => ⟨ht, fun i hi j hj => h i (sub hi) j (sub hj)⟩⟩

lemma chainMap {A B : Type} [PartialOrder A] [PartialOrder B] [DecidableEq B]
    (f : A →o B) : Simplicial (chains A) (chains B) f := by
  rintro s ⟨hs, h⟩
  refine ⟨hs.image f, ?_⟩
  intro i hi j hj
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  exact (h a ha b hb).imp (fun e => f.monotone e) (fun e => f.monotone e)

variable [DecidableEq I] [DecidableEq J] {U : I → Set X} {V : J → Set X}

lemma supports {s} (h : nerve (refinement U V) s) : cell U V (supportPair s) := by
  obtain ⟨hs, x, hx⟩ := h
  refine ⟨hs.image _, hs.image _, x, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact (hx p hp).1
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    exact (hx p hp).2

omit [DecidableEq I] [DecidableEq J] in
lemma rectangle {p} (h : cell U V p) : nerve (refinement U V) (p.1 ×ˢ p.2) := by
  obtain ⟨ha, hb, x, h, k⟩ := h
  exact ⟨ha.product hb, x, fun i hi =>
    ⟨h _ (mem_product.mp hi).1, k _ (mem_product.mp hi).2⟩⟩

lemma projEq {a : Finset I} {b : Finset J} (ha : a.Nonempty) (hb : b.Nonempty) :
    supportPair (a ×ˢ b) = (a,b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  apply Prod.ext
  · ext x
    change x ∈ image Prod.fst (a ×ˢ b) ↔ x ∈ a
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (mem_product.mp hp).1
    · exact fun hx => mem_image.mpr ⟨(x,j), mem_product.mpr ⟨hx,hj⟩, rfl⟩
  · ext y
    change y ∈ image Prod.snd (a ×ˢ b) ↔ y ∈ b
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (mem_product.mp hp).2
    · exact fun hy => mem_image.mpr ⟨(i,y), mem_product.mpr ⟨hi,hy⟩, rfl⟩

omit [DecidableEq I] [DecidableEq J] in
lemma leftFace {p} (h : cell U V p) : nerve U p.1 :=
  ⟨h.1, h.2.2.imp fun _ hx => hx.1⟩

omit [DecidableEq I] [DecidableEq J] in
lemma rightFace {p} (h : cell U V p) : nerve V p.2 :=
  ⟨h.2.1, h.2.2.imp fun _ hx => hx.2⟩

lemma square : ¬ IsComplex (rectangles (fun _ : Bool => (Set.univ : Set Unit))
    (fun _ : Bool => (Set.univ : Set Unit))) := by
  intro h
  let a : Finset Bool := {false,true}
  have hc : cell (fun _ : Bool => (Set.univ : Set Unit))
      (fun _ : Bool => (Set.univ : Set Unit)) (a,a) := by
    exact ⟨⟨false, by simp [a]⟩, ⟨false, by simp [a]⟩, (), by simp⟩
  let d : Finset (Bool × Bool) := {(false,false),(true,true)}
  obtain ⟨p, _, he⟩ := (h (s := a ×ˢ a) ⟨(a,a), hc, rfl⟩).2
    (t := d) (by decide) (by decide)
  have hh : ∀ z ∈ d, z.1 ∈ p.1 ∧ z.2 ∈ p.2 := by
    rw [he]
    exact fun _ hz => mem_product.mp hz
  have bad : (false,true) ∈ d := by
    rw [he]
    exact mem_product.mpr ⟨(hh (false,false) (by decide)).1, (hh (true,true) (by decide)).2⟩
  exact (by decide : (false,true) ∉ d) bad

end TwoCovers

open TwoCovers

theorem OMA.solution : type_of% @OMA.S_mo_355519_c2.main := by
  refine ⟨?_, square⟩
  intro I J X _ _ U V hu hv
  let F := {s // nerve (refinement U V) s}
  let C := {p // cell U V p}
  let q : F →o C :=
    ⟨fun s => ⟨supportPair s.val, supports s.property⟩,
      fun _ _ h => ⟨image_mono Prod.fst h, image_mono Prod.snd h⟩⟩
  let r : C →o F :=
    ⟨fun p => ⟨p.val.1 ×ˢ p.val.2, rectangle p.property⟩,
      fun _ _ h => product_subset_product h.1 h.2⟩
  let a : C →o {s // nerve U s} :=
    ⟨fun p => ⟨p.val.1, leftFace p.property⟩, fun _ _ h => h.1⟩
  let b : C →o {s // nerve V s} :=
    ⟨fun p => ⟨p.val.2, rightFace p.property⟩, fun _ _ h => h.2⟩
  have split : ∀ p, q (r p) = p := fun p =>
    Subtype.ext (projEq p.property.1 p.property.2.1)
  have adj : GaloisConnection q r := by
    intro s p
    constructor
    · intro h z hz
      exact mem_product.mpr ⟨h.1 (mem_image_of_mem Prod.fst hz),
        h.2 (mem_image_of_mem Prod.snd hz)⟩
    · intro h
      exact (q.monotone h).trans (split p).le
  have sa : Function.Surjective a := by
    rintro ⟨s, hs, x, hx⟩
    obtain ⟨j,hj⟩ := hv x
    exact ⟨⟨(s,{j}), hs, singleton_nonempty _, x, hx, by simpa using hj⟩, rfl⟩
  have sb : Function.Surjective b := by
    rintro ⟨s, hs, x, hx⟩
    obtain ⟨i,hi⟩ := hu x
    exact ⟨⟨({i},s), singleton_nonempty _, hs, x, by simpa using hi, hx⟩, rfl⟩
  refine ⟨nerveComplex U, nerveComplex V, ?_, nerveComplex _, ?_, ?_, ?_,
    q, r, a, b, fun _ => rfl, fun _ => rfl, split, adj, fun _ => ⟨rfl,rfl⟩,
    sa, sb, chainComplex C, chainMap q, chainMap a, chainMap b⟩
  · intro s h
    refine ⟨?_, fun t sub ht => ⟨(nerveComplex U h.1).2 (image_mono _ sub) (ht.image _),
      (nerveComplex V h.2).2 (image_mono _ sub) (ht.image _)⟩⟩
    exact Finset.image_nonempty.mp h.1.1
  · exact fun _ h => ⟨leftFace (supports h), rightFace (supports h)⟩
  · refine ⟨fun _ h => leftFace (supports h), fun _ h => rightFace (supports h), ?_, ?_⟩
    · intro s hs
      obtain ⟨p,hp⟩ := sa ⟨s,hs⟩
      exact ⟨(r p).val, (r p).property, congrArg Subtype.val
        ((congrArg a (split p)).trans hp)⟩
    · intro s hs
      obtain ⟨p,hp⟩ := sb ⟨s,hs⟩
      exact ⟨(r p).val, (r p).property, congrArg Subtype.val
        ((congrArg b (split p)).trans hp)⟩
  · rintro p ⟨_, _, x, hx, hy⟩ t h ht hu'
    exact ⟨ht, hu', x, fun i hi => hx i (h.1 hi), fun j hj => hy j (h.2 hj)⟩
