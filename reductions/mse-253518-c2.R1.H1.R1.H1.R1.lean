import OMAReductions.R_mse_253518_c2_R1_H1_R1

-- Credit: @mikkolaaks0
-- Source: https://math.stackexchange.com/questions/253518
-- Source: reductions/mse-253518-c2.R1.H1.R1.lean for the flag conventions
-- and the unconditional fan bound.

/-!
The sparse placement problem reduces to a corner separation lemma and a
cyclic packing on finite sets. The packing need only fix the corner fans
used to realize target adjacencies, with two residual capacity inequalities.

At an occupied corner the incident sectors form a fan. H1 ensures they
are consecutive. H2 assigns cyclic shifts to a selection of fans. We
complete the unplaced pairs and triples by Hall's theorem on nested sets
of eligible slots. Singletons can use all remaining slots individually.

Every source fan has a single motion. A pair of opposite corners of a
source square can link two fans across a target adjacency. Growing a
connected set of target cells selects A-1 distinct fans with such an
incoming link. The same connected growth on the source side yields at
most 2A+2 corners. This leaves at most (2A+2)-(A-1) = A+3 roots.
-/

open Finset OMA.S_mse_253518_c2
namespace OMA.R_mse_253518_c2_R1_H1_R1_H1_R1

private lemma memFlags {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let flags (A : Finset Cell) := A.biUnion src
  x ∈ flags A ↔ base x ∈ A := by
  intro src base flags
  have hs (a : Cell) : x ∈ src a ↔ base x = a := by
    rcases a with ⟨a,b⟩
    rcases x with ⟨u,w,q⟩
    fin_cases q <;> simp [src,base]
  simp [flags,mem_biUnion,hs]

private lemma inv (x : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (v x) x.2.2 = x := by
  intro v sector
  rcases x with ⟨x,y,q⟩
  simp [sector,v]

private lemma centerInj :
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  Function.Injective center := by
  intro center
  rintro ⟨u,w⟩ ⟨x,y⟩ h
  simp [center] at h ⊢
  omega

private lemma sectorInj {p t : Cell} {i j : Fin 4} :
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∀ (_e : sector p i = sector t j),
  p = t ∧ i = j := by
  intro sector e
  have h : i = j := congrArg (fun x : (ℤ × ℤ × Fin 4) => x.2.2) e
  subst j
  simp [sector] at e
  exact ⟨Prod.ext e.1 e.2,rfl⟩

private lemma fits {A : Finset Cell} {p : Cell} (hp : p ∈ A) (q : Fin 4) :
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
      A.biUnion fun p =>
        {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
         (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (center p) q ∈ tgt A := by
  intro tgt center sector
  apply mem_biUnion.mpr
  refine ⟨p,hp,?_⟩
  fin_cases q <;> simp +decide [sector,center]

private lemma motion (k : Fin 4) (u c : Cell) :
  let _v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∃ d : Cell, ∀ q, rt k d (sector u q) = sector c (q+k) := by
  intro v rt sector
  rcases u with ⟨x,y⟩
  rcases c with ⟨a,b⟩
  have qs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases qs k with (rfl|rfl|rfl|rfl)
  · refine ⟨(a-x,b-y), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt]
  · refine ⟨(a+y,b-x), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega
  · refine ⟨(a+x,b+y), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega
  · refine ⟨(a-y,b+x), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega

-- Equal quarter turns put the two diagonal halves under one motion.
private lemma glue (x y : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : (ℤ × ℤ × Fin 4) → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let _rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∀ (_hb : base x = base y) (_hq : y.2.2 = x.2.2 + 2) (p : Cell) (k : Fin 4),
  let dx := (motion k (v x) (center p)).choose
    let dy := (motion k (v y) (center (p + ray (x.2.2+k)))).choose
    dx = dy ∧ col x = col y ∧ adj x y := by
  intro v col adj rt base ray center sector hb hq p k dx dy
  have ex := (motion k (v x) (center p)).choose_spec x.2.2
  have ey := (motion k (v y) (center (p + ray (x.2.2+k)))).choose_spec y.2.2
  rw [inv] at ex ey
  change rt k dx x = _ at ex
  change rt k dy y = _ at ey
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨z,t,j⟩
  change (a,b) = (z,t) at hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
  change j = i + 2 at hq
  subst j
  generalize dx = e at ex ⊢
  generalize dy = f at ey ⊢
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases k <;> fin_cases i <;>
    simp +decide [rt,center,ray,col,v,adj] at ex ey ⊢ <;> omega

private lemma sameFan (x y : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  ∀ (_he : v x = v y) (_hn : x ≠ y) (_ha : ¬ adj x y),
  |(base x).1 - (base y).1| = 1 ∧ |(base x).2 - (base y).2| = 1 ∧
    ∀ z, z = ((base x).1,(base y).2) ∨ z = ((base y).1,(base x).2) →
      ∃ t, base t = z ∧ v t = v x ∧ adj x t ∧ adj t y := by
  intro v adj base he hn ha
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨u,w,j⟩

  fin_cases i <;> fin_cases j <;>
    simp +decide [v,adj] at he hn ha <;> try omega
  all_goals
    refine ⟨by simp [base,abs_eq_max_neg]; omega,by simp [base,abs_eq_max_neg]; omega,?_⟩
    rintro z (rfl|rfl)
    all_goals
      first
      | refine ⟨(_,_,0),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,1),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,2),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,3),rfl,?_⟩; simp +decide [v,adj]; omega

private lemma vertexSet (A : Finset Cell) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let corners (p : Cell) : Finset Cell :=
    {p,(p.1+1,p.2),(p.1+1,p.2+1),(p.1,p.2+1)}
  verts A = A.biUnion corners := by
  intro src v flags verts corners
  have eq (p : Cell) : (src p).image v = corners p := by
    rcases p with ⟨u,t⟩
    simp +decide [src,v,corners]
  simp only [verts,flags,biUnion_image,eq]

private lemma newCorners {a b : Cell} :
  let touch (p q : Cell) := |p.1 - q.1| + |p.2 - q.2| = 1
  let corners (p : Cell) : Finset Cell :=
    {p,(p.1+1,p.2),(p.1+1,p.2+1),(p.1,p.2+1)}
  ∀ (_h : touch a b),
  ((corners a) \ (corners b)).card ≤ 2 := by
  intro touch corners h
  rcases a with ⟨u,w⟩
  rcases b with ⟨x,y⟩
  unfold touch at h
  rw [abs_eq_max_neg,abs_eq_max_neg] at h
  have cases : (x = u-1 ∧ y = w) ∨ (x = u+1 ∧ y = w) ∨ (x = u ∧ y = w-1) ∨
      (x = u ∧ y = w+1) := by simp only at h; omega
  rcases cases with (⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩)
    <;> subst x y
  · apply le_trans (card_le_card (t := {(u+1,w),(u+1,w+1)}) ?_) (card_insert_le _ _ |>.trans (by simp))
    intro p hp
    simp [corners] at hp ⊢
    tauto
  · apply le_trans (card_le_card (t := {(u,w),(u,w+1)}) ?_) (card_insert_le _ _ |>.trans (by simp))
    intro p hp
    simp [corners] at hp ⊢
    tauto
  · apply le_trans (card_le_card (t := {(u,w+1),(u+1,w+1)}) ?_) (card_insert_le _ _ |>.trans (by simp))
    intro p hp
    simp [corners] at hp ⊢
    tauto
  · apply le_trans (card_le_card (t := {(u,w),(u+1,w)}) ?_) (card_insert_le _ _ |>.trans (by simp))
    intro p hp
    simp [corners] at hp ⊢
    tauto

-- Each new center contributes one previously unmarked corner.
private lemma collect (A : Finset Cell) (hne : A.Nonempty) (he : edgeConnected A) (f : Cell → Cell) (k : Cell → Fin 4) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let touch (p q : Cell) := |p.1 - q.1| + |p.2 - q.2| = 1
  let _corners (p : Cell) : Finset Cell :=
    {p,(p.1+1,p.2),(p.1+1,p.2+1),(p.1,p.2+1)}
  let bridge (A : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (p t : Cell) : Prop :=
    ∃ x ∈ flags A, ∃ y ∈ flags A,
      base x = base y ∧ y.2.2 = x.2.2 + 2 ∧
      f (v x) = p ∧ f (v y) = t ∧ k (v x) = k (v y) ∧ t = p + ray (x.2.2 + k (v x))
  let marked (A : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (B : Finset Cell)
      (h : Cell → ℕ) (z : Cell) : Prop :=
    ∃ p ∈ B, ∃ t ∈ B, h p < h t ∧ ∃ x ∈ flags A, ∃ y ∈ flags A,
      base x = base y ∧ y.2.2 = x.2.2 + 2 ∧
      f (v x) = p ∧ f (v y) = t ∧ k (v x) = k (v y) ∧ t = p + ray (x.2.2 + k (v x)) ∧
      v y = z
  ∀ (_hb : ∀ p ∈ A, ∀ t ∈ A, touch p t → bridge A f k p t),
  (verts A).card ≤ 2*A.card+2 ∧ ∃ (h : Cell → ℕ) (E : Finset Cell),
      A.card ≤ E.card+1 ∧ E ⊆ verts A ∧ ∀ z ∈ E, marked A f k A h z := by
  intro src v base ray flags verts touch corners bridge marked hb
  classical
  let P := fun B : Finset Cell =>
    (verts B).card ≤ 2*B.card+2 ∧ ∃ (h : Cell → ℕ) (E : Finset Cell),
      B.card ≤ E.card+1 ∧ E ⊆ verts A ∧ ∀ z ∈ E, marked A f k B h z
  let D := A.powerset.filter fun B => B.Nonempty ∧ P B
  obtain ⟨a,ha⟩ := hne
  have start : P {a} := by
    refine ⟨?_,fun _ => 0,∅,by simp⟩
    rw [show verts {a} = ({a} : Finset Cell).biUnion corners from vertexSet _, singleton_biUnion, card_singleton]
    exact card_le_four
  have hd : D.Nonempty :=
    ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),singleton_nonempty _,start⟩⟩
  obtain ⟨B,hB,hmax⟩ := D.exists_max_image (fun s => s.card) hd
  obtain ⟨hp,hneB,hprop⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hp
  by_cases e : B = A
  · subst B
    exact hprop
  obtain ⟨p,hpB,t,ht,hpt⟩ := he B sub hneB e
  obtain ⟨hta,htb⟩ := mem_sdiff.mp ht
  obtain ⟨x,hx,y,hy,hbase,hq,hxp,hyt,hk,hr⟩ := hb p (sub hpB) t hta hpt
  obtain ⟨hsize,h,E,hE,hs,hmark⟩ := hprop
  have fresh : v y ∉ E := by
    intro hyE
    obtain ⟨_,_,u,hu,_,_,_,y',_,_,_,_,e',_,_,ev⟩ := hmark _ hyE
    rw [ev,hyt] at e'
    exact htb (e'.symm ▸ hu)
  let g := fun u => if u ∈ B then h u else B.sup h + 1
  have stay (u) (hu : u ∈ B) : g u = h u := if_pos hu
  have add : P (insert t B) := by
    refine ⟨?_,g,insert (v y) E,?_,?_,?_⟩
    · have bound : verts (insert t B) ⊆ (corners t \ corners p) ∪ verts B := by
        rw [show verts (insert t B) = (insert t B).biUnion corners from vertexSet _,
          show verts B = B.biUnion corners from vertexSet _,biUnion_insert]
        intro u hu
        rcases mem_union.mp hu with hu|hu
        · by_cases hp' : u ∈ corners p
          · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hpB,hp'⟩)
          exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hp'⟩)
        exact mem_union_right _ hu
      have htc : touch t p := by
        unfold touch
        rw [abs_sub_comm t.1 p.1,abs_sub_comm t.2 p.2]
        exact hpt
      have htbound : (corners t \ corners p).card ≤ 2 := newCorners htc
      have := (card_le_card bound).trans (card_union_le _ _)
      rw [card_insert_of_notMem htb]
      omega
    · rw [card_insert_of_notMem htb,card_insert_of_notMem fresh]
      omega
    · exact insert_subset (mem_image_of_mem v hy) hs
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz'
      · refine ⟨p,mem_insert_of_mem hpB,t,mem_insert_self _ _,?_,x,hx,y,hy,hbase,hq,hxp,hyt,hk,hr,rfl⟩
        rw [stay p hpB,show g t = B.sup h + 1 from if_neg htb]
        exact Nat.lt_succ_of_le (le_sup hpB)
      · obtain ⟨u,hu,w,hw,huw,rest⟩ := hmark _ hz'
        refine ⟨u,mem_insert_of_mem hu,w,mem_insert_of_mem hw,?_,rest⟩
        rwa [stay u hu,stay w hw]
  have hnew : insert t B ∈ D := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hta sub),insert_nonempty _ _,add⟩
  have := hmax _ hnew
  rw [card_insert_of_notMem htb] at this
  omega

-- Heights are three times the center level plus the distance to a fan anchor.
private lemma closePlacement (A : Finset Cell) (hne : A.Nonempty) (he : edgeConnected A) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : (ℤ × ℤ × Fin 4) → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
      A.biUnion fun p =>
        {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
         (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ok := fun A : Finset Cell =>
      let S := A.biUnion src
      ∃ (r : ℤ×ℤ×Fin 4 → Fin 4) (d : ℤ×ℤ×Fin 4 → Cell)
        (h : ℤ×ℤ×Fin 4 → ℕ) (T : Finset (ℤ×ℤ×Fin 4)),
        let f := fun x => rt (r x) (d x) x
        (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
        ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y)=(col x,r x,d x) ∧ adj y x
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let _center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let _verts (A : Finset Cell) := (flags A).image v
  let touch (p q : Cell) := |p.1 - q.1| + |p.2 - q.2| = 1
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let bridge (A : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (p t : Cell) : Prop :=
    ∃ x ∈ flags A, ∃ y ∈ flags A,
      base x = base y ∧ y.2.2 = x.2.2 + 2 ∧
      f (v x) = p ∧ f (v y) = t ∧ k (v x) = k (v y) ∧ t = p + ray (x.2.2 + k (v x))
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  ∀ (_hnp : regular A)
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (_hf : ∀ x ∈ flags A, f (v x) ∈ A)
    (_hi : Set.InjOn (slots f k) ↑(flags A))
    (_hb : ∀ p ∈ A, ∀ t ∈ A, touch p t → bridge A f k p t),
  ok A := by
  intro src v col adj rt tgt ok base ray center sector flags verts touch regular bridge slots hnp f k hf hi hb
  classical
  obtain ⟨hc,h,E,hcnt,hsub,hm⟩ := collect A hne he f k hb
  let r := fun x => k (v x)
  let d := fun x => (motion (k (v x)) (v x) (center (f (v x)))).choose
  have mp (x : (ℤ × ℤ × Fin 4)) :
      rt (r x) (d x) x = sector (center (f (v x))) (x.2.2 + k (v x)) := by
    have := (motion (k (v x)) (v x) (center (f (v x)))).choose_spec x.2.2
    rwa [inv] at this
  have pick (z : Cell) : ∃ t : (ℤ × ℤ × Fin 4), z ∈ verts A →
      t ∈ flags A ∧ v t = z ∧ (z ∈ E → ∃ s ∈ flags A, h (f (v s)) < h (f z) ∧
        (col s,r s,d s) = (col t,r t,d t) ∧ adj s t) := by
    by_cases hze : z ∈ E
    · obtain ⟨p,_,w,_,hlt,x,hx,y,hy,hs,hq,hp,hw,hk,hr,hz⟩ := hm z hze
      refine ⟨y,fun _ => ⟨hy,hz,fun _ => ⟨x,hx,?_,?_,?_⟩⟩⟩
      · rwa [← hz,hw,hp]
      · have hh := (glue x y hs hq p (k (v x)))
        dsimp only [d,r]
        have hh1 := hh.1
        have hh2 : col x = col y := hh.2.1
        rw [hp,hw,hr,← hk,hh2]
        exact congrArg (fun d : Cell => (col y,k (v x),d)) hh1
      exact (glue x y hs hq p (k (v x))).2.2
    by_cases hZ : z ∈ verts A
    · obtain ⟨x,hx,ex⟩ := mem_image.mp hZ
      exact ⟨x,fun _ => ⟨hx,ex,fun h' => (hze h').elim⟩⟩
    exact ⟨(0,0,0),fun h' => (hZ h').elim⟩
  choose a ha using pick
  change (verts A).card ≤ 2*A.card+2 at hc
  let b := fun x => a (v x)
  let offset := fun x => if x = b x then 0 else if adj (b x) x then 1 else (2 : ℕ)
  let H := fun x => h (f (v x)) * 3 + offset x
  let T := (verts A \ E).image a
  refine ⟨r,d,H,T,?_,?_,?_,?_⟩
  · intro x hx
    change rt (r x) (d x) x ∈ tgt A
    rw [mp]
    exact fits (hf _ hx) _
  · intro x hx y hy ex
    change rt (r x) (d x) x = rt (r y) (d y) y at ex
    rw [mp,mp] at ex
    have e := sectorInj ex
    exact hi hx hy (Prod.ext (centerInj e.1) e.2)
  · have heq : (verts A \ E).card + E.card = (verts A).card := card_sdiff_add_card_eq_card hsub
    have hm' : T.card ≤ (verts A \ E).card := card_image_le
    omega
  · intro x hx hout
    have hxv : v x ∈ verts A := mem_image_of_mem v hx
    obtain ⟨hm',hv',ha'⟩ := ha _ hxv
    change b x ∈ flags A at hm'
    change v (b x) = v x at hv'
    have hv : ∀ t, v t = v x →
        (col t,r t,d t) = (col x,r x,d x) := by
      intro t ht
      simp only [col,r,d,ht]
    by_cases ez : x = b x
    · have hxE : v x ∈ E := by
        by_contra hn
        exact hout (mem_image.mpr ⟨v x,mem_sdiff.mpr ⟨hxv,hn⟩,ez.symm⟩)
      obtain ⟨s,hs,hlt,hmot,hax⟩ := ha' hxE
      refine ⟨s,hs,?_,hmot.trans (hv _ hv'),ez.symm ▸ hax⟩
      have ho : offset s ≤ 2 := by unfold offset; split_ifs <;> decide
      unfold H
      omega
    by_cases hb' : adj (b x) x
    · refine ⟨b x,hm',?_,hv _ hv',hb'⟩
      have eo : offset (b x) = 0 := by simp only [offset,b,hv',if_true]
      have ox : offset x = 1 := by simp [offset,ez,hb']
      unfold H
      rw [eo,ox,hv']
      omega
    · obtain ⟨h1,h2,hw⟩ := sameFan (b x) x hv' (Ne.symm ez) hb'
      obtain ⟨z,hz,hz'⟩ : ∃ z ∈ A, z = ((base (b x)).1, (base x).2) ∨
            z = ((base x).1,(base (b x)).2) := by
        rcases hnp _ (memFlags.mp hm') _ (memFlags.mp hx) h1 h2 with h|h
        · exact ⟨_,h,Or.inl rfl⟩
        · exact ⟨_,h,Or.inr rfl⟩
      obtain ⟨t,ht,vt,hat,htx⟩ := hw z hz'
      have tv : v t = v x := vt.trans hv'
      refine ⟨t,memFlags.mpr (ht.symm ▸ hz),?_,hv _ tv,htx⟩
      have ot : offset t ≤ 1 := by
        have et : b t = b x := congrArg a tv
        simp only [offset,et]
        split <;> simp
      have ox : offset x = 2 := by simp [offset,ez,hb']
      unfold H
      rw [tv,ox]
      omega

private lemma memFan {A : Finset Cell} {z : Cell} {i : Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  i ∈ fan A z ↔ sector z i ∈ flags A := by
  intro src base sector flags fan
  simp only [fan,mem_filter,mem_univ,true_and]
  exact memFlags.symm

private lemma selfFan {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  ∀ (_hx : x ∈ flags A),
  x.2.2 ∈ fan A (v x) := by
  intro src v base sector flags fan hx
  exact memFan.mpr (by rwa [inv])

private lemma isArc {A : Finset Cell} :
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  ∀ (_hr : regular A) (z : Cell),
  arc (fan A z) := by
  intro base sector regular fan arc hr z q hq hq'
  rcases z with ⟨a,b⟩
  simp only [fan,mem_filter,mem_univ,true_and] at hq hq' ⊢
  fin_cases q <;> simp +decide [sector,base] at hq hq' ⊢
  all_goals
    have := hr _ hq _ hq' (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg])
    tauto

private lemma monotoneArc :
  ∀ S T : Finset (Fin 4), (∀ q ∈ S, q+2 ∈ S → q+1 ∈ S ∨ q+3 ∈ S) →
      (∀ q ∈ T, q+2 ∈ T → q+1 ∈ T ∨ q+3 ∈ T) → S.card ≤ T.card →
      ∃ i : Fin 4, ∀ q ∈ S, q + i ∈ T := by
  decide +kernel

-- In a nonempty Hall subset, use the fan of smallest size.
private lemma capacity {X : Finset Cell} {A : Finset Cell} (S C : Cell → Finset (Fin 4)) :
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let accepts (C S : Finset (Fin 4)) : Prop :=
    ∃ i : Fin 4, ∀ q ∈ S, q + i ∈ C
  ∀ (_hs : ∀ z ∈ X, arc (S z))
    (_hc : ∀ p ∈ A, arc (C p))
    (_supply : ∀ m : ℕ, 2 ≤ m → (X.filter (fun z => m ≤ (S z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card) (_big : ∀ z ∈ X, 2 ≤ (S z).card),
  ∃ g : Cell → Cell, Set.InjOn g ↑X ∧ ∀ z ∈ X, g z ∈ A ∧ accepts (C (g z)) (S z) := by
  intro arc accepts hs hc supply big
  classical
  let t : X → Finset Cell := fun z => A.filter (fun p => (S z).card ≤ (C p).card)
  have hh : ∀ U : Finset X, U.card ≤ (U.biUnion t).card := by
    intro U
    by_cases hu : U.Nonempty
    · obtain ⟨z,hz,low⟩ := U.exists_min_image (fun y => (S y).card) hu
      have ib : Set.MapsTo (fun x : X => x.val) ↑U ↑(X.filter (fun x => (S z).card ≤ (S x).card)) :=
        fun y hy => mem_filter.mpr ⟨y.property,low y hy⟩
      have hb := card_le_card_of_injOn (fun x : X => x.val) ib Subtype.val_injective.injOn
      exact hb.trans ((supply _ (big _ z.property)).trans
        (card_le_card fun _ hp => mem_biUnion.mpr ⟨z,hz,hp⟩))
    simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨b,ib,hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let g := fun z => if h : z ∈ X then b ⟨z,h⟩ else (0,0)
  have gb (z : X) : g z = b z := dif_pos z.property
  refine ⟨g,?_,?_⟩
  · intro z hz w hw e
    rw [gb ⟨z,hz⟩,gb ⟨w,hw⟩] at e
    exact congrArg Subtype.val (ib e)
  · intro z hz
    rw [gb ⟨z,hz⟩]
    obtain ⟨hp,hc'⟩ := mem_filter.mp (hb ⟨z,hz⟩)
    exact ⟨hp,monotoneArc _ _ (hs _ hz) (hc _ hp) hc'⟩

private lemma extendLayout {A U X : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let flags (A : Finset Cell) := A.biUnion src
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k)
    (g : Cell → Cell)
    (l : Cell → Fin 4)
    (_hX : ∀ z ∈ X, z ∉ U)
    (_fresh : ∀ x ∈ domain A X, g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k))
    (_hj : Set.InjOn (slots g l) ↑(domain A X)),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4), layout A (U ∪ X) w i ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v flags slots domain layout pack g l hX fresh hj
  let w := fun z => if z ∈ U then f z else g z
  let i := fun z => if z ∈ U then k z else l z
  have old (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A U) : slots w i x = slots f k x := by
    simp [slots,w,i,(mem_filter.mp hx).2]
  have new' (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A X) : slots w i x = slots g l x := by
    simp [slots,w,i,hX _ (mem_filter.mp hx).2]
  have split' {x : (ℤ × ℤ × Fin 4)} (hx : x ∈ domain A (U ∪ X)) : x ∈ domain A U ∨ x ∈ domain A X := by
    simp only [domain,mem_filter,mem_union] at hx ⊢
    tauto
  refine ⟨w,i,⟨?_,?_⟩,fun z hz => by simp [w,i,hz]⟩
  · intro x hx
    change (slots w i x).1 ∈ A
    rcases split' hx with hu|hu
    · rw [old _ hu]
      exact pack.1 _ hu
    rw [new' _ hu]
    exact (fresh x hu).1
  · intro x hx y hy e
    rcases split' hx with h|h <;> rcases split' hy with h'|h'
    · rw [old _ h,old _ h'] at e
      exact pack.2 h h' e
    · rw [old _ h,new' _ h'] at e
      exact ((fresh y h').2 (mem_image.mpr ⟨x,h,e⟩)).elim
    · rw [new' _ h,old _ h'] at e
      exact ((fresh x h).2 (mem_image.mpr ⟨y,h',e.symm⟩)).elim
    · rw [new' _ h,new' _ h'] at e
      exact hj h h' e

private lemma injSlots {A X : Finset Cell} {g : Cell → Cell} (l : Cell → Fin 4) (h : Set.InjOn g ↑X) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  Set.InjOn (slots g l) ↑(domain A X) := by
  intro src v sector flags slots domain x hx y hy e
  have ve := h (mem_filter.mp hx).2 (mem_filter.mp hy).2 (congrArg Prod.fst e)
  have eq : x.2.2 + l (v x) = y.2.2 + l (v y) := congrArg Prod.snd e
  rw [ve] at eq
  calc
    x = sector (v x) x.2.2 := (inv _).symm
    _ = sector (v y) y.2.2 := by rw [ve,add_right_cancel eq]
    _ = y := inv _

private lemma forLarge {A U : Finset Cell} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_hr : regular A)
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (_pack : layout A U f k)
    (C : Cell → Finset (Fin 4))
    (_hc : ∀ p ∈ A, arc (C p))
    (_free : ∀ p ∈ A, ∀ i ∈ C p, (p,i) ∉ (domain A U).image (slots f k))
    (_supply : ∀ m : ℕ, 2 ≤ m → ((verts A \ U).filter (fun z => m ≤ (fan A z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card),
  ∃ (W : Finset Cell) (w : Cell → Cell) (i : Cell → Fin 4), layout A W w i ∧
      (∀ z ∈ U, z ∈ W ∧ w z = f z ∧ i z = k z) ∧
      (∀ z ∈ verts A \ W, (fan A z).card ≤ 1) := by
  intro src v base sector flags verts regular slots fan arc domain layout hr f k pack C hc free supply
  classical
  let X := (verts A \ U).filter (fun z => 2 ≤ (fan A z).card)
  have ss (m : ℕ) (hm : 2 ≤ m) :
      (X.filter (fun z => m ≤ (fan A z).card)).card ≤ (A.filter (fun p => m ≤ (C p).card)).card := by
    refine le_trans (card_le_card ?_) (supply m hm)
    intro z hz
    obtain ⟨hx,hm'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hm'⟩
  obtain ⟨g,hi,hg⟩ := capacity (X := X) (A := A) (fan A) C (fun z _ => isArc hr z) hc ss
    (fun _ hz => (mem_filter.mp hz).2)
  have pick (z : Cell) : ∃ i : Fin 4, z ∈ X → ∀ q ∈ fan A z, q+i ∈ C (g z) := by
    by_cases hz : z ∈ X
    · obtain ⟨i,hi'⟩ := (hg _ hz).2
      exact ⟨i,fun _ => hi'⟩
    exact ⟨0,fun hz' => (hz hz').elim⟩
  choose l hl using pick
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    obtain ⟨hx',hu⟩ := mem_filter.mp hx
    have hp := (hg _ hu).1
    exact ⟨hp,free _ hp _ (hl _ hu _ (selfFan hx'))⟩
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l
    (fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).2) fresh (injSlots l hi)
  refine ⟨U ∪ X,w,i,hwi,fun z hz => ⟨mem_union_left _ hz,hfix z hz⟩,?_⟩
  intro z hz
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hz
  by_contra h
  exact hn (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hv,fun hu => hn (mem_union_left _ hu)⟩,by omega⟩))

private lemma totalFlags (A : Finset Cell) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let flags (A : Finset Cell) := A.biUnion src
  (flags A).card = 4*A.card := by
  intro src flags
  have hd : (↑A : Set Cell).PairwiseDisjoint src := by
    intro p hp q hq e
    apply disjoint_left.mpr
    intro x hx hy
    rcases p with ⟨u,y⟩
    rcases q with ⟨s,t⟩
    simp [src] at hx hy
    grind
  have hn (p : Cell) : (src p).card = 4 := by simp [src]
  unfold flags
  rw [card_biUnion hd, sum_const_nat (fun p _ => hn p),mul_comm]

-- Extend the remaining singleton fans by an arbitrary finite injection.
private lemma finishSingles {A U : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k) (_small : ∀ z ∈ verts A \ U, (fan A z).card ≤ 1),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4),
      (∀ x ∈ flags A, w (v x) ∈ A) ∧ Set.InjOn (slots w i) ↑(flags A) ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v base sector flags verts slots fan domain layout pack small
  classical
  let X := verts A \ U
  let B := domain A U
  let R := A ×ˢ (univ : Finset (Fin 4))
  let D := R \ B.image (slots f k)
  have sub : B.image (slots f k) ⊆ R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨pack.1 x hx,mem_univ _⟩
  have bound : (domain A X).card ≤ D.card := by
    have ks : domain A X ⊆ flags A \ B := by
      intro x hx
      obtain ⟨hm,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hm,fun hu => (mem_sdiff.mp hn).2 (mem_filter.mp hu).2⟩
    refine le_trans (card_le_card ks) ?_
    have hsq : B ⊆ flags A := filter_subset _ _
    have se := card_sdiff_add_card_eq_card hsq
    have sr := card_sdiff_add_card_eq_card sub
    change D.card + _ = R.card at sr
    have im : (B.image (slots f k)).card ≤ B.card := card_image_le
    have cr : R.card = 4*A.card := by simp [R,mul_comm]
    rw [totalFlags] at se
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(domain A X) ≤ Fintype.card ↥D from by simpa)
  let b : (ℤ × ℤ × Fin 4) → Cell × Fin 4 := fun x =>
    if h : x ∈ domain A X then e ⟨x,h⟩ else ((0,0),0)
  have value (x) (hx : x ∈ domain A X) : b x = (e ⟨x,hx⟩).val := dif_pos hx
  have bx (x) (hx : x ∈ domain A X) : b x ∈ D := by
    rw [value x hx]
    exact (e ⟨x,hx⟩).property
  have anchor (z) : ∃ a : (ℤ × ℤ × Fin 4), ∀ x ∈ domain A X, v x = z → x = a := by
    by_cases hz : z ∈ X
    · obtain ⟨t,ht,vt⟩ := mem_image.mp (mem_sdiff.mp hz).1
      refine ⟨t,fun x hx vx => ?_⟩
      have hp := card_le_one.mp (small _ hz)
      have xx : x.2.2 ∈ fan A (v x) := selfFan (mem_filter.mp hx).1
      have tt : t.2.2 ∈ fan A (v t) := selfFan ht
      rw [vx] at xx
      rw [vt] at tt
      calc
        x = sector (v x) x.2.2 := (inv x).symm
        _ = sector (v t) t.2.2 := by rw [vx,vt,hp _ xx _ tt]
        _ = t := inv t
    exact ⟨(0,0,0),fun _ hx hx' => (hz (hx' ▸ (mem_filter.mp hx).2)).elim⟩
  choose a ha using anchor
  let g := fun z => (b (a z)).1
  let l := fun z => (b (a z)).2 - (a z).2.2
  have bs (x) (hx : x ∈ domain A X) : slots g l x = b x := by
    have ea := (ha _ _ hx rfl).symm
    simp [slots,g,l,ea]
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    change (slots g l x).1 ∈ A ∧ _
    rw [bs _ hx]
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (bx x hx)
    exact ⟨(mem_product.mp hm).1,hn⟩
  have inj : Set.InjOn (slots g l) ↑(domain A X) := by
    intro x hx y hy eq
    rw [bs _ hx,bs _ hy,value _ hx,value _ hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l (fun _ hz => (mem_sdiff.mp hz).2) fresh inj
  have all' : domain A (U ∪ X) = flags A := by
    ext x
    unfold domain
    rw [mem_filter,and_iff_left_iff_imp]
    intro hx
    by_cases hu : v x ∈ U
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem v hx,hu⟩)
  change layout A (U ∪ X) w i at hwi
  unfold layout at hwi
  rw [all'] at hwi
  exact ⟨w,i,hwi.1,hwi.2,hfix⟩

private lemma fanMax {A : Finset Cell} :
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let sparse (A : Finset Cell) := ¬ (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A)
  ∀ (_hs : sparse A) (z : Cell),
  (fan A z).card ≤ 3 := by
  intro base sector fan sparse hs z
  by_contra hh
  have hv := card_le_univ (fan A z)
  rw [Fintype.card_fin] at hv
  have hall : fan A z = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hi (q : Fin 4) : base (sector z q) ∈ A :=
    memFlags.mp (memFan.mp (show q ∈ fan A z from by rw [hall]; exact mem_univ q))
  rcases z with ⟨a,b⟩
  apply hs
  refine ⟨a-1,b-1,?_⟩
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  simp +decide [base,sector] at h0 h1 h2 h3 ⊢
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨h2,h3,h1,h0⟩

private lemma transfer (A : Finset Cell) (hne : A.Nonempty) (he : edgeConnected A) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : (ℤ × ℤ × Fin 4) → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
      A.biUnion fun p =>
        {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
         (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ok := fun A : Finset Cell =>
      let S := A.biUnion src
      ∃ (r : ℤ×ℤ×Fin 4 → Fin 4) (d : ℤ×ℤ×Fin 4 → Cell)
        (h : ℤ×ℤ×Fin 4 → ℕ) (T : Finset (ℤ×ℤ×Fin 4)),
        let f := fun x => rt (r x) (d x) x
        (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
        ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y)=(col x,r x,d x) ∧ adj y x
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let touch (p q : Cell) := |p.1 - q.1| + |p.2 - q.2| = 1
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  let sparse (A : Finset Cell) := ¬ (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A)
  let crossEdge (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (p t : Cell) : Prop :=
    ∃ a ∈ A, ∃ q : Fin 4,
      let z := v (a.1,a.2,q)
      let w := v (a.1,a.2,q+2)
      z ∈ U ∧ w ∈ U ∧ f z = p ∧ f w = t ∧ k z = k w ∧ t = p + ray (q + k z)
  ∀ (_hr : regular A)
    (_hs : sparse A)
    (U : Finset Cell)
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (C : Cell → Finset (Fin 4))
    (_pack : layout A U f k)
    (_hb : ∀ p ∈ A, ∀ t ∈ A, touch p t → crossEdge A U f k p t)
    (_hc : ∀ p ∈ A, arc (C p))
    (_free : ∀ p ∈ A, ∀ i ∈ C p, (p,i) ∉ (domain A U).image (slots f k))
    (_supply : ∀ m ∈ ({2,3} : Finset ℕ), ((verts A \ U).filter (fun z => m ≤ (fan A z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card),
  ok A := by
  intro src v col adj rt tgt ok base ray sector flags verts touch regular slots fan arc domain layout sparse crossEdge hr hs U f k C pack hb hc free supply
  have ss (m : ℕ) (hm : 2 ≤ m) :
      ((verts A \ U).filter (fun z => m ≤ (fan A z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card := by
    by_cases h : m ≤ 3
    · exact supply m (by simp; omega)
    have em : ((verts A \ U).filter (fun z => m ≤ (fan A z).card)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h ((mem_filter.mp hz).2.trans (fanMax hs z))
    simp [em]
  obtain ⟨W,w,i,hw,hfix,hsmall⟩ := forLarge hr f k pack C hc free ss
  obtain ⟨u,j,hu,hij,hretain⟩ := finishSingles hw hsmall
  have fixed (z) (hz : z ∈ U) : u z = f z ∧ j z = k z := by
    obtain ⟨hm,h1,h2⟩ := hfix z hz
    obtain ⟨e1,e2⟩ := hretain z hm
    exact ⟨e1.trans h1,e2.trans h2⟩
  refine closePlacement A hne he hr u j hu hij ?_
  intro p hp t ht hpt
  obtain ⟨a,ha,q,hz,hw',hf,hg,hk,ht'⟩ := hb p hp t ht hpt
  refine ⟨(a.1,a.2,q),memFlags.mpr ha,(a.1,a.2,q+2),memFlags.mpr ha,rfl,rfl,?_⟩
  obtain ⟨fz,kz⟩ := fixed _ hz
  obtain ⟨fw,kw⟩ := fixed _ hw'
  exact ⟨fz.trans hf,fw.trans hg,kz.trans (hk.trans kw.symm),by rw [kz];exact ht'⟩

/-- A polyomino without a hole has no corner occupied by just two diagonally
opposed cells. This is a topology assertion independent of the packing. -/
def H1 : Prop :=
  ∀ A : Finset Cell, edgeConnected A → IsConnected (shape A)ᶜ →
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A

/-- Partial cyclic packing. At a lattice corner z the cells meeting it have
labels 0,1,2,3 in cyclic order, starting with the northeast cell. Assign
selected corners U a target cell f and cyclic shift k. Each target adjacency
must be realized by opposite corners of one source cell. C p is a consecutive
set of free directions at p. Only the counts of residual pairs and triples
matter. The singleton corners need no capacity check. -/
def H2 : Prop :=
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A → IsConnected (shape A)ᶜ →
    (∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A) →
    (¬ (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A)) →
    let corner := fun (p : Cell) (q : Fin 4) =>
      (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),
       p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
    let ray := fun q : Fin 4 =>
      match q with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    let tag := fun x : ℤ × ℤ × Fin 4 => corner (x.1,x.2.1) x.2.2
    let allFlags := A.biUnion fun p =>
      {(p.1,p.2,(0 : Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let occupied := fun z : Cell => (univ : Finset (Fin 4)).filter fun q =>
      (z.1 - (if q = 1 ∨ q = 2 then 1 else 0),
       z.2 - (if q = 2 ∨ q = 3 then 1 else 0)) ∈ A
    ∃ (U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (C : Cell → Finset (Fin 4)),
      let fixed := allFlags.filter fun x => tag x ∈ U
      let slot := fun x : ℤ × ℤ × Fin 4 => (f (tag x),x.2.2 + k (tag x))
      (∀ x ∈ fixed, f (tag x) ∈ A) ∧ Set.InjOn slot ↑fixed ∧
      (∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| + |p.2-t.2| = 1 →
        ∃ a ∈ A, ∃ q : Fin 4,
          let z := corner a q
          let w := corner a (q+2)
          z ∈ U ∧ w ∈ U ∧ f z = p ∧ f w = t ∧ k z = k w ∧ t = p + ray (q+k z)) ∧
      (∀ p ∈ A, ∀ q ∈ C p, q+2 ∈ C p → q+1 ∈ C p ∨ q+3 ∈ C p) ∧
      (∀ p ∈ A, ∀ i ∈ C p, (p,i) ∉ fixed.image slot) ∧
      ∀ m ∈ ({2,3} : Finset ℕ),
        (((allFlags.image tag) \ U).filter (fun z => m ≤ (occupied z).card)).card ≤
          (A.filter (fun p => m ≤ (C p).card)).card

theorem main : H1 → H2 → OMA.R_mse_253518_c2_R1_H1_R1.H1 := by
  intro top pack
  unfold OMA.R_mse_253518_c2_R1_H1_R1.H1
  intro src' v' col' adj' rt' tgt' ok' A hn he hc hs
  have hr := top A he hc
  obtain ⟨U,f,k,C,hf,hi,hb,ha,hc',hsup⟩ := pack A hn he hc hr hs
  have hne : A.Nonempty := card_pos.mp (by omega)
  exact transfer A hne he hr hs U f k C ⟨hf,hi⟩ hb ha hc' hsup

end OMA.R_mse_253518_c2_R1_H1_R1_H1_R1
