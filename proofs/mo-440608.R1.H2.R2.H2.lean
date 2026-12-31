import OMAReductions.R_mo_440608_R1_H2_R2
import Mathlib

/-!
# Spanning double rays in vertex-transitive graphs with more than one end

Let G be an infinite, connected, locally finite, vertex-transitive graph. MathOverflow question 440608 asks whether G has
a spanning tree without leaves, a spanning family of disjoint rays, and a spanning family of disjoint double rays (two-way
infinite paths). This file proves the last statement, and so this step, when G has at least three ends. The theorem
`Dre.twoEnds` needs only two different ends. The hypothesis of the step on quotients is not used. The case of graphs with
one end is not treated.

The double rays are given by a permutation p of the vertices that moves every vertex to a neighbour and has no finite
cycle.

Outline
1. Bonds, Nest. Since G has two ends, there are edge cuts of finite size with two infinite sides. Among those of least
   size, the cuts that are crossed by the fewest others form an invariant family in which no two cuts cross. Such
   families go back to M. J. Dunwoody (Cutting up graphs, Combinatorica 2 (1982), 15-23).
2. Metric. Twice the number of oriented cuts of the family that separate two vertices is an invariant, unbounded
   distance d on the vertices that satisfies the four-point condition of a tree. No tree is constructed.
3. Move. The distance can be changed so that some vertex x has two neighbours y, z with d(y,z) = d(y,x) + d(x,z) and both
   terms positive: the neighbours lie in different directions.
4. Balance. If some orbit of directed edges has different in- and outdegrees, a height function and Hall's theorem give
   the permutation at once. Otherwise all these degrees agree.
5. Classify, Tight, Fill, Mix, Flow. The edges in each of the two directions form a regular graph. By the way the
   neighbours of a vertex are spread over the directions of the tree-like distance, these graphs have a perfect matching,
   or give the permutation, or allow prescribed degrees one and two. Joining the choices for both directions, from level to
   level, gives a graph of degree two. It has no finite closed set, because the choices always lead to another level.

CREDIT
Question by the MathOverflow user Agelos. The reduction to this step is by the authors named in the parent files. Proof and
Lean text of the parts by GPT-6.3 Astra; assembly by Claude Opus 5.6.
-/

section
namespace Dre

open Function SimpleGraph

structure Base (G : SimpleGraph ℕ) : Prop where
  conn : G.Connected
  loc : ∀ x, (G.neighborSet x).Finite
  tr : ∀ x y, ∃ f : G ≃g G, f x = y

def Factor (G : SimpleGraph ℕ) : Prop :=
  ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x

def TwoEnds (G : SimpleGraph ℕ) : Prop := ∃ e f : G.end, e ≠ f

-- Both orientations of each boundary edge are counted.
def rim (G : SimpleGraph ℕ) (A : Set ℕ) : Set (ℕ × ℕ) :=
  {e | G.Adj e.1 e.2 ∧ ¬(e.1 ∈ A ↔ e.2 ∈ A)}

def LargeCut (G : SimpleGraph ℕ) (A : Set ℕ) : Prop :=
  A.Infinite ∧ Aᶜ.Infinite ∧ (rim G A).Finite

def LeastCut (G : SimpleGraph ℕ) (A : Set ℕ) : Prop :=
  LargeCut G A ∧ ∀ B, LargeCut G B → (rim G A).ncard ≤ (rim G B).ncard

def Splits (A B : Set ℕ) : Prop := (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty

def Cross (A B : Set ℕ) : Prop := Splits A B ∧ Splits Aᶜ B

def Solid (G : SimpleGraph ℕ) (A : Set ℕ) : Prop :=
  ∀ B, Splits A B → ∃ x ∈ A, ∃ y ∈ A, (x,y) ∈ rim G B

def Separators (L : Set (Set ℕ)) (x y : ℕ) : Set (Set ℕ) :=
  {A | A ∈ L ∧ ¬(x ∈ A ↔ y ∈ A)}

structure Minima (G : SimpleGraph ℕ) : Prop where
  exists_cut : ∃ A, LeastCut G A
  solid : ∀ A, LeastCut G A → Solid G A
  few : ∀ x y, (Separators {A | LeastCut G A} x y).Finite

def BondsLaw : Prop :=
  ∀ G : SimpleGraph ℕ, Base G → TwoEnds G → Minima G

structure Walls (G : SimpleGraph ℕ) (L : Set (Set ℕ)) : Prop where
  some : L.Nonempty
  least : ∀ A ∈ L, LeastCut G A
  flip : ∀ A ∈ L, Aᶜ ∈ L
  inv : ∀ (f : G ≃g G) A, f '' A ∈ L ↔ A ∈ L
  nested : ∀ A ∈ L, ∀ B ∈ L, ¬Cross A B

def NestLaw : Prop :=
  ∀ G : SimpleGraph ℕ, Minima G → ∃ L, Walls G L

structure TreeDist (G : SimpleGraph ℕ) (d : ℕ → ℕ → ℕ) : Prop where
  self : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)
  inv : ∀ (f : G ≃g G) x y, d (f x) (f y) = d x y
  even : ∀ x y, d x y % 2 = 0
  far : ∀ n, ∃ x y, n < d x y

def MetricLaw : Prop :=
  ∀ G : SimpleGraph ℕ, Base G → Minima G → ∀ L, Walls G L → ∃ d, TreeDist G d

def MoveLaw : Prop :=
  ∀ G : SimpleGraph ℕ, Base G → (∃ d, TreeDist G d) →
    ∃ d, TreeDist G d ∧ ∃ x y z, G.Adj x y ∧ G.Adj x z ∧
      0 < d x y ∧ 0 < d x z ∧ d y z = d x y + d x z

abbrev Rel := ℕ → ℕ → Prop

def row {α β : Type} (R : α → β → Prop) (x : α) : Set β := {y | R x y}

def arc (G : SimpleGraph ℕ) (a b x y : ℕ) : Prop :=
  ∃ f : G ≃g G, f a = x ∧ f b = y

def edgeOrbit (G : SimpleGraph ℕ) (a b x y : ℕ) : Prop :=
  arc G a b x y ∨ arc G a b y x

def Balanced (G : SimpleGraph ℕ) : Prop :=
  ∀ a b, G.Adj a b → ∀ x, (row (arc G a b) x).ncard = (row (arc G b a) x).ncard

structure Regular (G : SimpleGraph ℕ) (R : Rel) (r : ℕ) : Prop where
  sym : ∀ ⦃x y⦄, R x y → R y x
  adj : ∀ ⦃x y⦄, R x y → G.Adj x y
  pos : 0 < r
  deg : ∀ x, (row R x).ncard = r

-- A degree-two subrelation with no nonempty finite closed set gives a factor.
def Seal (G : SimpleGraph ℕ) : Prop :=
  ∀ S : Rel, Regular G S 2 →
    (∀ U : Finset ℕ, U.Nonempty → ∃ x ∈ U, ∃ y, S x y ∧ y ∉ U) → Factor G

-- The two relations can have different expansion bounds but must have disjoint targets.
def Rise (G : SimpleGraph ℕ) : Prop :=
  ∀ (A B : Rel) (h : ℕ → ℕ) (i j : ℕ), 0 < i → 0 < j →
    (∀ x y, A x y ∨ B x y → G.Adj x y ∧ h x < h y) →
    (∀ x, i ≤ (row A x).ncard ∨ j ≤ (row B x).ncard) →
    (∀ y, 2 * {x | A x y}.ncard ≤ i) → (∀ y, 2 * {x | B x y}.ncard ≤ j) →
    (∀ x y z, A x z → B y z → False) → Factor G

def FlowLaw : Prop := ∀ G : SimpleGraph ℕ, Base G → Seal G ∧ Rise G

def BalanceLaw : Prop :=
  ∀ G : SimpleGraph ℕ, Base G → Seal G → Factor G ∨ Balanced G

-- At fixed positive edge length, these neighbors have the same edge midpoint.
def midClass (R : Rel) (d : ℕ → ℕ → ℕ) (l x y : ℕ) : Set ℕ :=
  {z | R x z ∧ d y z ≤ l}

def Thin (R : Rel) (d : ℕ → ℕ → ℕ) (l t : ℕ) : Prop :=
  ∀ x y, R x y → 2 * {z | R x z ∧ d y z < l}.ncard ≤ t

def Tight (R : Rel) (d : ℕ → ℕ → ℕ) (l : ℕ) : Prop :=
  ∀ x y z, R x y → R x z → d y z ≤ l → d y z < l

-- r is the full degree and w is the size of each midpoint class.
structure Layer (G : SimpleGraph ℕ) (R : Rel) (d : ℕ → ℕ → ℕ) (l r w : ℕ) : Prop
    extends Regular G R r where
  len : ∀ ⦃x y⦄, R x y → d x y = l
  width : ∀ x y, R x y → (midClass R d l x y).ncard = w
  nonzero : 0 < w

def ClassifyLaw : Prop :=
  ∀ (G : SimpleGraph ℕ) (d), Base G → TreeDist G d → Balanced G →
    ∀ a b, G.Adj a b → 0 < d a b →
    let R := edgeOrbit G a b
    let l := d a b
    Factor G ∨ ∃ r w, Layer G R d l r w ∧
      ((w < r ∧ Thin R d l (r - w)) ∨
       ((r = w ∨ r = 2 * w) ∧ Tight R d l) ∨
       (r = w ∧ Thin R d l r))

def Paired (R : Rel) : Prop := ∃ m : ℕ → ℕ, Involutive m ∧ ∀ x, R x (m x)

def TightLaw : Prop :=
  ∀ (G : SimpleGraph ℕ) (d R l r w), Base G → TreeDist G d → Seal G →
    0 < l → Layer G R d l r w → Tight R d l →
    (r = w → Paired R) ∧ (r = 2 * w → Factor G)

structure PrescribedSide (G : SimpleGraph ℕ) (R : Rel) (r : ℕ) (P : Set ℕ) : Prop
    extends Regular G R r where
  independent : ∀ x y, R x y → x ∈ P → y ∉ P
  sparse : ∀ x, 2 * (row R x ∩ P).ncard ≤ r

structure Filling (R : Rel) (P : Set ℕ) (q : ℕ → ℕ) (S : Rel) : Prop where
  sym : ∀ ⦃x y⦄, S x y → S y x
  sub : ∀ ⦃x y⦄, S x y → R x y
  prescribed : ∀ x ∈ P, (row S x).ncard = q x
  rest : ∀ x ∉ P, (row S x).ncard = 1 ∨ (row S x).ncard = 2
  escape : ∀ x ∉ P, (row S x).ncard = 2 →
    ∃ y, S x y ∧ y ∉ P ∧ (x < y ∨ (row S y).ncard = 1)

def FillLaw : Prop :=
  ∀ (G : SimpleGraph ℕ) (R r P), Base G → PrescribedSide G R r P →
    ∀ q : ℕ → ℕ, (∀ x ∈ P, q x = 1 ∨ q x = 2) → ∃ S, Filling R P q S

def MixLaw : Prop :=
  ∀ (G : SimpleGraph ℕ) (R r P), Base G → Seal G → PrescribedSide G R r P →
    ∀ m : ℕ → ℕ, Involutive m → (∀ x, G.Adj x (m x)) → (∀ x, ¬R x (m x)) →
    ∀ h : ℕ → ℕ, (∀ x y, R x y → h x = h y) →
    (∀ x ∉ P, m x ∈ P ∧ h x < h (m x)) → Factor G

-- Shared elementary facts for the writers.
section Common
variable {G : SimpleGraph ℕ} {R : Rel} {r : ℕ} {d : ℕ → ℕ → ℕ}

theorem Regular.fin (reg : Regular G R r) (b : Base G) (x : ℕ) : (row R x).Finite :=
  (b.loc x).subset fun _ h => reg.adj h

theorem Regular.hit (reg : Regular G R r) (x : ℕ) : ∃ y, R x y := by
  by_contra h
  have eq : row R x = ∅ := Set.eq_empty_of_forall_notMem fun y hy => h ⟨y,hy⟩
  have := reg.deg x
  rw [eq, Set.ncard_empty] at this
  exact reg.pos.ne this

theorem arc_rev (G : SimpleGraph ℕ) (a b x y : ℕ) : arc G b a y x ↔ arc G a b x y := by
  unfold arc
  simp only [and_comm]

theorem arc_map (f : G ≃g G) (a b x y : ℕ) :
    arc G a b (f x) (f y) ↔ arc G a b x y := by
  constructor
  · rintro ⟨g,ha,hb⟩
    exact ⟨g.trans f.symm, by change f.symm (g a) = x; simp [ha],
      by change f.symm (g b) = y; simp [hb]⟩
  · rintro ⟨g,rfl,rfl⟩
    exact ⟨g.trans f,rfl,rfl⟩

theorem edgeOrbit_map (f : G ≃g G) (a b x y : ℕ) :
    edgeOrbit G a b (f x) (f y) ↔ edgeOrbit G a b x y :=
  or_congr (arc_map f a b x y) (arc_map f a b y x)

theorem card_map {s t : Set ℕ} (f : G ≃g G) (h : ∀ i, f i ∈ t ↔ i ∈ s) :
    t.ncard = s.ncard := by
  have e : t = f '' s := by
    ext j
    obtain ⟨i,rfl⟩ := f.surjective j
    rw [h]
    exact ⟨fun hi => ⟨i,hi,rfl⟩,by rintro ⟨j,hj,e⟩; exact f.injective e ▸ hj⟩
  rw [e, Set.ncard_image_of_injective _ f.injective]

theorem arc_size (b : Base G) {u v : ℕ} (e : G.Adj u v) :
    ∃ k : ℕ, 0 < k ∧ ∀ x, (row (arc G u v) x).Finite ∧ (row (arc G u v) x).ncard = k := by
  have fin (x) : (row (arc G u v) x).Finite := by
    apply (b.loc x).subset
    rintro y ⟨f,rfl,rfl⟩
    exact f.map_adj_iff.mpr e
  refine ⟨_, (Set.ncard_pos (fin u)).mpr ⟨v,Iso.refl,rfl,rfl⟩,fun x => ⟨fin x,?_⟩⟩
  obtain ⟨f,rfl⟩ := b.tr u x
  exact card_map f (arc_map f u v u)

theorem TreeDist.ultra (t : TreeDist G d) {x y z u l : ℕ}
    (hy : d x y = l) (hz : d x z = l) (hu : d x u = l) :
    d y z ≤ max (d y u) (d u z) := by
  have h := t.four y z x u
  rw [t.sym y x,t.sym z x,t.sym z u] at h
  omega

end Common

open Finset
section Hall
variable {α β : Type}

theorem hallInj (R : α → β → Prop) {k : ℕ} (hk : 0 < k)
    (out : ∀ x, (row R x).Finite ∧ k ≤ (row R x).ncard)
    (inc : ∀ y, {x | R x y}.Finite ∧ {x | R x y}.ncard ≤ k) :
    ∃ f : α → β, Injective f ∧ ∀ x, R x (f x) := by
  classical
  let N x := (out x).1.toFinset
  have hall (s : Finset α) : s.card ≤ (s.biUnion N).card := by
    apply le_of_mul_le_mul_right _ hk
    apply card_mul_le_card_mul R
    · intro x hx
      apply (out x).2.trans
      rw [Set.ncard_eq_toFinset_card _ (out x).1]
      apply card_le_card
      intro y hy
      exact (mem_bipartiteAbove _).mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,
        (out x).1.mem_toFinset.mp hy⟩
    · intro y _
      apply le_trans _ (inc y).2
      rw [Set.ncard_eq_toFinset_card _ (inc y).1]
      exact card_le_card fun x hx => (inc y).1.mem_toFinset.mpr
        ((mem_bipartiteBelow _).mp hx).2
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f,hf,fun x => (out x).1.mem_toFinset.mp (he x)⟩

theorem hallPerm (R : α → α → Prop) {k : ℕ} (hk : 0 < k)
    (out : ∀ x, (row R x).Finite ∧ (row R x).ncard = k)
    (inc : ∀ y, {x | R x y}.Finite ∧ {x | R x y}.ncard = k) :
    ∃ p : Equiv.Perm α, ∀ x, R x (p x) := by
  obtain ⟨f,hf,he⟩ := hallInj R hk (fun x => ⟨(out x).1,(out x).2.ge⟩)
    (fun y => ⟨(inc y).1,(inc y).2.le⟩)
  obtain ⟨g,hg,ge⟩ := hallInj (fun x y => R y x) hk (fun x => ⟨(inc x).1,(inc x).2.ge⟩)
    (fun y => ⟨(out y).1,(out y).2.le⟩)
  obtain ⟨h,b,e⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg R he ge
  exact ⟨Equiv.ofBijective h b,e⟩

theorem pairColor (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (c : α → Prop) (opp : ∀ x y, R x y → (c x ↔ ¬c y))
    (p : Equiv.Perm α) (edge : ∀ x, R x (p x)) :
    ∃ m : α → α, Involutive m ∧ ∀ x, R x (m x) := by
  classical
  have back (x) : R x (p.symm x) := sym _ _ (by simpa using edge (p.symm x))
  refine ⟨fun x => if c x then p x else p.symm x, ?_, ?_⟩
  · intro x
    by_cases h : c x
    · simp [h, (opp _ _ (edge x)).mp h]
    · have h' : c (p.symm x) := by simpa using (opp _ _ (sym _ _ (back x))).mpr h
      simp [h,h']
  · intro x
    dsimp only
    split
    · exact edge x
    · exact back x

end Hall

theorem twoSlots (R : Rel) (P : Set ℕ) {k : ℕ} (hk : 0 < k)
    (out : ∀ x ∈ P, (row R x).Finite ∧ k ≤ (row R x).ncard)
    (inc : ∀ y, {x | x ∈ P ∧ R x y}.Finite ∧ 2 * {x | x ∈ P ∧ R x y}.ncard ≤ k) :
    ∃ f : P × Bool → ℕ, Injective f ∧ ∀ x, R x.1.val (f x) := by
  apply hallInj (fun (x : P × Bool) y => R x.1.val y) hk (fun x => out x.1 x.1.prop)
  intro y
  let g := fun x : P × Bool => (x.2,x.1.val)
  have inj : Injective g := by
    intro x z e
    exact Prod.ext (Subtype.ext (congrArg Prod.snd e)) (congrArg Prod.fst e)
  have map : Set.MapsTo g {x | R x.1.val y}
      ((Set.univ : Set Bool) ×ˢ {x | x ∈ P ∧ R x y}) :=
    fun x h => ⟨Set.mem_univ _, x.1.prop,h⟩
  have fin := (Set.finite_univ (α := Bool)).prod (inc y).1
  refine ⟨Set.Finite.of_injOn map inj.injOn fin,
    (Set.ncard_le_ncard_of_injOn g map inj.injOn fin).trans ?_⟩
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool]
  exact (inc y).2

-- A support cover can contain zero-weight entries.
theorem hallMass {α : Type} (w : α → α → ℕ) (sym : ∀ x y, w x y = w y x)
    {k : ℕ} (hk : 0 < k)
    (mass : ∀ x, ∃ s : Finset α, (∀ y, w x y ≠ 0 → y ∈ s) ∧ ∑ y ∈ s, w x y = k) :
    ∃ p : Equiv.Perm α, ∀ x, w x (p x) ≠ 0 := by
  classical
  choose s cover total using mass
  let N (x) := (s x).filter (fun y => w x y ≠ 0)
  have bound (x) (u : Finset α) : ∑ y ∈ u, w x y ≤ k := by
    rw [← total x, sum_subset (subset_union_right (s₁ := u) (s₂ := s x))
      (f := w x) (fun y _ h => not_ne_iff.mp fun hn => h (cover x y hn))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have hall (u : Finset α) : u.card ≤ (u.biUnion N).card := by
    let v := u.biUnion N
    apply le_of_mul_le_mul_right _ hk
    calc
      u.card * k = ∑ x ∈ u, ∑ y ∈ v, w x y := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro x hx
        have a : (∑ y ∈ N x, w x y) = k := by
          rw [← total x]
          exact sum_subset (filter_subset _ _) fun y hy h =>
            not_ne_iff.mp fun hn => h (mem_filter.mpr ⟨hy,hn⟩)
        rw [← a]
        exact sum_subset (fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)
          (fun y _ h => not_ne_iff.mp fun hn => h (mem_filter.mpr ⟨cover x y hn,hn⟩))
      _ ≤ v.card * k := by
        rw [sum_comm,← smul_eq_mul,← sum_const]
        exact sum_le_sum fun y _ => (sum_congr rfl (fun x _ => sym x y)).le.trans (bound y u)
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have step (x) := (mem_filter.mp (he x)).2
  obtain ⟨g,b,e⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hf
    (fun x y => w x y ≠ 0) step (fun x => (sym _ _).trans_ne (step x))
  exact ⟨Equiv.ofBijective g b,e⟩

theorem noReturn (p : Equiv.Perm ℕ)
    (escape : ∀ U : Finset ℕ, U.Nonempty →
      ∃ x ∈ U, p x ∉ U ∨ p.symm x ∉ U) :
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
  intro x n hn ret
  let f (i : ℕ) := (p ^ i) x
  let U := (range n).image f
  have step (i) : p (f i) = f (i+1) := by simp [f,pow_succ']
  have ends : f n = f 0 := by simpa [f] using ret
  have mem (i) (hi : i < n) : f i ∈ U := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  obtain ⟨z,hz,h⟩ := escape U ⟨_,mem 0 hn⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have lt := mem_range.mp hi
  rcases h with h | h
  · apply h
    rw [step]
    rcases lt_or_eq_of_le (show i+1 ≤ n by omega) with l | e
    · exact mem _ l
    · rw [e,ends]; exact mem _ hn
  · apply h
    have prev (j) : p.symm (f (j+1)) = f j := by rw [← step, p.symm_apply_apply]
    cases i with
    | succ j => rw [prev]; exact mem _ (by omega)
    | zero =>
      rw [← ends, show n = (n-1)+1 by omega,prev]
      exact mem _ (by omega)

-- Keep both spellings available to files begun during the interface build.
abbrev Panel := PrescribedSide
abbrev cloud := midClass

end Dre
end

section
namespace Dre.Bonds

open SimpleGraph

variable {G : SimpleGraph ℕ} {A B : Set ℕ}

-- Adapted from color_ends in PARENT.lean, keeping both orientations.
private theorem large_of_ends (b : Base G) (ends : TwoEnds G) :
    ∃ A, LargeCut G A := by
  obtain ⟨e, f, ne⟩ := ends
  obtain ⟨K, diff⟩ := Function.ne_iff.mp
    (show e.val ≠ f.val from fun h => ne (Subtype.ext h))
  let C : G.ComponentCompl K.unop := e.val K
  let T : G.ComponentCompl K.unop := f.val K
  have dis : Disjoint (C : Set ℕ) (T : Set ℕ) := ComponentCompl.pairwise_disjoint diff
  refine ⟨C, G.end_componentCompl_infinite e K,
    (G.end_componentCompl_infinite f K).mono (Set.subset_compl_iff_disjoint_left.mpr dis), ?_⟩
  have fin := K.unop.finite_toSet
  have nbr := fin.biUnion (fun x _ => b.loc x)
  apply ((fin.prod nbr).union (nbr.prod fin)).subset
  rintro ⟨x, y⟩ ⟨adj, cross⟩
  by_cases hx : x ∈ K.unop
  · exact Or.inl ⟨hx, Set.mem_iUnion₂.mpr ⟨x, hx, adj⟩⟩
  by_cases hy : y ∈ K.unop
  · exact Or.inr ⟨Set.mem_iUnion₂.mpr ⟨y, hy, adj.symm⟩, hy⟩
  exact (cross ⟨fun h => ComponentCompl.mem_of_adj _ _ h hy adj,
    fun h => ComponentCompl.mem_of_adj _ _ h hx adj.symm⟩).elim

private theorem least_of_ends (b : Base G) (ends : TwoEnds G) :
    ∃ A, LeastCut G A := by
  classical
  obtain ⟨C, hC⟩ := large_of_ends b ends
  have ex : ∃ n, ∃ A, LargeCut G A ∧ (rim G A).ncard = n := ⟨_, C, hC, rfl⟩
  obtain ⟨A, hA, eq⟩ := Nat.find_spec ex
  exact ⟨A, hA, fun B hB => eq.le.trans (Nat.find_min' ex ⟨B, hB, rfl⟩)⟩

private theorem rim_compl (G : SimpleGraph ℕ) (A : Set ℕ) : rim G Aᶜ = rim G A := by
  ext e
  simp only [rim, Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]

private theorem least_compl (h : LeastCut G A) : LeastCut G Aᶜ := by
  unfold LeastCut LargeCut
  rw [compl_compl, rim_compl]
  exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2⟩

-- If no edge joins the parts, retaining the infinite part strictly shrinks the rim.
private theorem edge_of_infinite_part (b : Base G) (h : LeastCut G A)
    (inf : (A ∩ B).Infinite) (other : (A ∩ Bᶜ).Nonempty) :
    ∃ x ∈ A, ∃ y ∈ A, (x,y) ∈ rim G B := by
  by_contra none
  have same {x y} (hx : x ∈ A) (hy : y ∈ A) (adj : G.Adj x y) : x ∈ B ↔ y ∈ B :=
    Classical.byContradiction fun ne => none ⟨x, hx, y, hy, adj, ne⟩
  have sub : rim G (A ∩ B) ⊆ rim G A := by
    rintro ⟨x, y⟩ ⟨adj, cross⟩
    refine ⟨adj, fun eq => cross ⟨?_, ?_⟩⟩
    · exact fun hx => ⟨eq.mp hx.1, (same hx.1 (eq.mp hx.1) adj).mp hx.2⟩
    · exact fun hy => ⟨eq.mpr hy.1, (same (eq.mpr hy.1) hy.1 adj).mpr hy.2⟩
  have large : LargeCut G (A ∩ B) :=
    ⟨inf, h.1.2.1.mono (Set.compl_subset_compl.mpr Set.inter_subset_left),
      h.1.2.2.subset sub⟩
  obtain ⟨u, hu⟩ := other
  obtain ⟨v, hv⟩ := inf.nonempty
  obtain ⟨p⟩ := b.conn u v
  obtain ⟨⟨⟨x, y⟩, adj⟩, _, hx, hy⟩ :=
    p.exists_boundary_dart (A ∩ Bᶜ) hu (fun h => h.2 hv.2)
  have out : y ∉ A := fun ha => hy ⟨ha, fun hb => hx.2 ((same hx.1 ha adj).mpr hb)⟩
  apply (h.2 _ large).not_gt
  apply Set.ncard_lt_ncard _ h.1.2.2
  refine Set.ssubset_iff_of_subset sub |>.mpr ⟨(x,y), ⟨adj, fun e => out (e.mp hx.1)⟩, ?_⟩
  exact fun e => e.2 ⟨fun h => (hx.2 h.2).elim, fun h => (out h.1).elim⟩

private theorem solid_of_least (b : Base G) (h : LeastCut G A) : Solid G A := by
  intro B split
  have inf := h.1.1
  rw [← Set.inter_union_compl A B, Set.infinite_union] at inf
  rcases inf with left | right
  · exact edge_of_infinite_part b h left split.2
  · have step := edge_of_infinite_part b h right (by rw [compl_compl]; exact split.1)
    rwa [rim_compl] at step

private theorem constant_on (sol : Solid G A) (sub : rim G B ⊆ rim G A) :
    A ⊆ B ∨ A ⊆ Bᶜ := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  right
  intro x hx xb
  obtain ⟨u, hu, v, hv, edge⟩ := sol B ⟨⟨x, hx, xb⟩, Set.inter_compl_nonempty_iff.mpr h⟩
  exact (sub edge).2 ⟨fun _ => hv, fun _ => hu⟩

private theorem determined (b : Base G) (h : LeastCut G A) {x y : ℕ}
    (sep : ¬(x ∈ B ↔ y ∈ B)) (sub : rim G B ⊆ rim G A) : A = B ∨ A = Bᶜ := by
  have left := constant_on (solid_of_least b h) sub
  have right := constant_on (solid_of_least b (least_compl h))
    (show rim G B ⊆ rim G Aᶜ by rwa [rim_compl])
  have all_of {S : Set ℕ} (l : A ⊆ S) (r : Aᶜ ⊆ S) (z : ℕ) : z ∈ S :=
    (em (z ∈ A)).elim (fun hz => l hz) (fun hz => r hz)
  rcases left with l | l <;> rcases right with r | r
  · exact (sep ⟨fun _ => all_of l r y, fun _ => all_of l r x⟩).elim
  · exact Or.inl (Set.Subset.antisymm l (Set.compl_subset_compl.mp r))
  · exact Or.inr (Set.Subset.antisymm l (Set.compl_subset_comm.mp r))
  · exact (sep (not_iff_not.mp ⟨fun _ => all_of l r y, fun _ => all_of l r x⟩)).elim

private def step (G : SimpleGraph ℕ) (D : Set (ℕ × ℕ)) (u v : ℕ) : Prop :=
  G.Adj u v ∧ (u,v) ∉ D

variable {D : Set (ℕ × ℕ)} {x y : ℕ}

-- A path outside D supplies finitely many possible next boundary pairs.
private theorem path_hits (path : Relation.ReflTransGen (step G D) x y) :
    ∃ F : Set (ℕ × ℕ), F.Finite ∧
      ∀ A : Set ℕ, ¬(x ∈ A ↔ y ∈ A) → ∃ e ∈ F, e ∈ rim G A \ D := by
  induction path with
  | refl => exact ⟨∅, Set.finite_empty, fun _ h => (h Iff.rfl).elim⟩
  | @tail u v _ edge ih =>
    obtain ⟨F, fin, hits⟩ := ih
    refine ⟨insert (u,v) F, fin.insert _, ?_⟩
    intro A sep
    by_cases h : x ∈ A ↔ u ∈ A
    · exact ⟨(u,v), Set.mem_insert _ _, ⟨edge.1, fun e => sep (h.trans e)⟩, edge.2⟩
    obtain ⟨e, he, he'⟩ := hits A h
    exact ⟨e, Set.mem_insert_of_mem _ he, he'⟩

private theorem reachable (sym : ∀ e ∈ D, Prod.swap e ∈ D)
    (no : ¬∃ B : Set ℕ, ¬(x ∈ B ↔ y ∈ B) ∧ rim G B ⊆ D) :
    Relation.ReflTransGen (step G D) x y := by
  by_contra miss
  let B := {z | Relation.ReflTransGen (step G D) x z}
  refine no ⟨B, fun h => miss (h.mp Relation.ReflTransGen.refl), ?_⟩
  rintro ⟨u, v⟩ ⟨adj, cross⟩
  by_contra out
  apply cross
  change Relation.ReflTransGen (step G D) x u ↔ Relation.ReflTransGen (step G D) x v
  exact ⟨fun p => p.tail ⟨adj, out⟩, fun p => p.tail ⟨adj.symm, fun h => out (sym _ h)⟩⟩

private def candidates (G : SimpleGraph ℕ) (x y : ℕ) (D : Set (ℕ × ℕ)) (n : ℕ) :=
  {A : Set ℕ | LeastCut G A ∧ ¬(x ∈ A ↔ y ∈ A) ∧ D ⊆ rim G A ∧ (rim G A \ D).ncard ≤ n}

-- Insert both orientations so the reachable set has its whole rim in D.
private def grow (D : Set (ℕ × ℕ)) (e : ℕ × ℕ) := insert e (insert e.swap D)

private theorem grow_sym (sym : ∀ e ∈ D, Prod.swap e ∈ D) (e : ℕ × ℕ) :
    ∀ p ∈ grow D e, Prod.swap p ∈ grow D e := by
  rintro p (rfl | rfl | hp)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (sym _ hp))

private theorem finite_candidates (b : Base G) (x y : ℕ) (D : Set (ℕ × ℕ))
    (sym : ∀ e ∈ D, Prod.swap e ∈ D) (n : ℕ) : (candidates G x y D n).Finite := by
  induction n using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases stop : ∃ B : Set ℕ, ¬(x ∈ B ↔ y ∈ B) ∧ rim G B ⊆ D
    · obtain ⟨B, sep, sub⟩ := stop
      apply ((Set.finite_singleton Bᶜ).insert B).subset
      rintro A ⟨h, _, inc, _⟩
      exact determined b h sep (sub.trans inc)
    obtain ⟨F, fin, hits⟩ := path_hits (reachable sym stop)
    cases n with
    | zero =>
      apply (Set.finite_empty (α := Set ℕ)).subset
      rintro A ⟨h, sep, _, bound⟩
      obtain ⟨e, _, he⟩ := hits A sep
      exact ((Set.ncard_pos h.1.2.2.sdiff).mpr ⟨e, he⟩ |>.not_ge bound).elim
    | succ n =>
      apply (fin.biUnion (fun e _ => ih n (Nat.lt_succ_self n) (grow D e) (grow_sym sym e))).subset
      rintro A ⟨h, sep, inc, bound⟩
      obtain ⟨e, he, edge, out⟩ := hits A sep
      have rev : e.swap ∈ rim G A := ⟨edge.1.symm, fun eq => edge.2 eq.symm⟩
      refine Set.mem_iUnion₂.mpr ⟨e, he, h, sep, Set.insert_subset edge
        (Set.insert_subset rev inc), ?_⟩
      have strict : rim G A \ grow D e ⊂ rim G A \ D := by
        refine ⟨fun p hp => ⟨hp.1, fun hd => hp.2 (Or.inr (Or.inr hd))⟩, ?_⟩
        exact fun sub => (sub ⟨edge, out⟩).2 (Or.inl rfl)
      exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard strict h.1.2.2.sdiff).trans_le bound)

theorem bonds : BondsLaw := by
  intro G b ends
  obtain ⟨C, hC⟩ := least_of_ends b ends
  refine ⟨⟨C, hC⟩, fun _ h => solid_of_least b h, ?_⟩
  intro x y
  apply (finite_candidates b x y ∅ (fun _ h => h.elim) (rim G C).ncard).subset
  rintro A ⟨h, sep⟩
  refine ⟨h, sep, Set.empty_subset _, ?_⟩
  rw [Set.sdiff_empty]
  exact h.2 C hC.1

end Dre.Bonds
end

section
namespace Dre.Nest
open Function SimpleGraph

variable {G : SimpleGraph ℕ} {A B C : Set ℕ}

private def crossers (G : SimpleGraph ℕ) (A : Set ℕ) : Set (Set ℕ) :=
  {B | LeastCut G B ∧ Cross A B}

private theorem cross_symm (h : Cross A B) : Cross B A := by
  simpa only [Cross, Splits, Set.inter_comm, and_assoc, and_left_comm, and_comm] using h

private theorem cross_flip : Cross Aᶜ B ↔ Cross A B := by
  rw [Cross, compl_compl, and_comm, Cross]

private theorem least_flip (h : LeastCut G A) : LeastCut G Aᶜ := by
  have e : rim G Aᶜ = rim G A := by
    ext p
    simp only [rim, Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]
  unfold LeastCut LargeCut
  rw [compl_compl, e]
  exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2⟩

private theorem finite_crossers (m : Minima G) (ha : LeastCut G A) :
    (crossers G A).Finite := by
  let S := fun x y => Separators {B | LeastCut G B} x y
  have fin := ha.1.2.2
  have cover : (⋃ p ∈ rim G A, ⋃ q ∈ rim G A, S p.1 q.1).Finite :=
    fin.biUnion fun p _ => fin.biUnion fun q _ => m.few p.1 q.1
  apply cover.subset
  rintro B ⟨hb,h⟩
  obtain ⟨s,t⟩ := cross_symm h
  obtain ⟨x,hx,y,_,e⟩ := m.solid _ hb _ s
  obtain ⟨z,hz,w,_,d⟩ := m.solid _ (least_flip hb) _ t
  exact Set.mem_iUnion₂.mpr ⟨(x,y),e,Set.mem_iUnion₂.mpr
    ⟨(z,w),d,hb,fun hxy => hz (hxy.mp hx)⟩⟩

section Transport
variable (f : G ≃g G)

private theorem rim_image (A : Set ℕ) :
    rim G (f '' A) = Prod.map f f '' rim G A := by
  have bij : Bijective f := ⟨f.injective,f.surjective⟩
  apply (Set.preimage_eq_iff_eq_image (bij.prodMap bij)).mp
  have mem (x : ℕ) : f x ∈ f '' A ↔ x ∈ A := by
    change x ∈ f ⁻¹' (f '' A) ↔ _
    rw [Set.preimage_image_eq A f.injective]
  ext ⟨x,y⟩
  change (G.Adj (f x) (f y) ∧ ¬(f x ∈ f '' A ↔ f y ∈ f '' A)) ↔
    (G.Adj x y ∧ ¬(x ∈ A ↔ y ∈ A))
  rw [f.map_adj_iff, mem, mem]

private theorem least_image (A : Set ℕ) : LeastCut G (f '' A) ↔ LeastCut G A := by
  have bij : Bijective f := ⟨f.injective,f.surjective⟩
  have large (B : Set ℕ) : LargeCut G (f '' B) ↔ LargeCut G B := by
    rw [LargeCut, ← Set.image_compl_eq bij, rim_image,
      Set.infinite_image_iff f.injective.injOn, Set.infinite_image_iff f.injective.injOn,
      Set.finite_image_iff (bij.prodMap bij).1.injOn, LargeCut]
  have size (B : Set ℕ) : (rim G (f '' B)).ncard = (rim G B).ncard := by
    rw [rim_image, Set.ncard_image_of_injective _ (bij.prodMap bij).1]
  unfold LeastCut
  rw [large, size]

private theorem count_image (A : Set ℕ) :
    (crossers G (f '' A)).ncard = (crossers G A).ncard := by
  have bij : Bijective f := ⟨f.injective,f.surjective⟩
  have e : crossers G (f '' A) = Set.image f '' crossers G A := by
    apply (Set.preimage_eq_iff_eq_image
      (show Bijective (Set.image f) from ⟨bij.1.image_injective,bij.2.image_surjective⟩)).mp
    ext B
    change (LeastCut G (f '' B) ∧ Cross (f '' A) (f '' B)) ↔ (LeastCut G B ∧ Cross A B)
    simp only [least_image, Cross, Splits, ← Set.image_compl_eq bij,
      ← Set.image_inter bij.1, Set.image_nonempty]
  rw [e, Set.ncard_image_of_injective _ bij.1.image_injective]

end Transport

private theorem diagonal (ha : LargeCut G A) (hb : LargeCut G B) :
    ((A ∩ B).Infinite ∧ (Aᶜ ∩ Bᶜ).Infinite) ∨
    ((A ∩ Bᶜ).Infinite ∧ (Aᶜ ∩ B).Infinite) := by
  have parts {S : Set ℕ} (h : S.Infinite) (T : Set ℕ) :
      (S ∩ T).Infinite ∨ (S ∩ Tᶜ).Infinite := by
    rw [← Set.infinite_union, ← Set.inter_union_distrib_left, Set.union_compl_self,
      Set.inter_univ]
    exact h
  have r := parts ha.1 B
  have s := parts ha.2.1 B
  have t := parts hb.1 A
  have u := parts hb.2.1 A
  rw [Set.inter_comm B, Set.inter_comm B] at t
  rw [Set.inter_comm Bᶜ, Set.inter_comm Bᶜ] at u
  grind only

-- An ordered edge counted by both new rims is also counted by both old ones.
private theorem least_corners (ha : LeastCut G A) (hb : LeastCut G B)
    (hu : (A ∩ B).Infinite) (hv : (Aᶜ ∩ Bᶜ).Infinite) :
    LeastCut G (A ∩ B) ∧ LeastCut G (Aᶜ ∩ Bᶜ) := by
  have un : rim G (A ∩ B) ∪ rim G (Aᶜ ∩ Bᶜ) ⊆ rim G A ∪ rim G B := by
    intro p
    simp only [Set.mem_union, rim, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    grind only
  have both : rim G (A ∩ B) ∩ rim G (Aᶜ ∩ Bᶜ) ⊆ rim G A ∩ rim G B := by
    intro p
    simp only [rim, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    grind only
  have fa := ha.1.2.2
  have fb := hb.1.2.2
  have fin := (fa.union fb).subset un
  have lu : LargeCut G (A ∩ B) :=
    ⟨hu,hv.mono (fun _ h k => h.1 k.1),fin.subset Set.subset_union_left⟩
  have lv : LargeCut G (Aᶜ ∩ Bᶜ) :=
    ⟨hv,hu.mono (fun _ h k => k.1 h.1),fin.subset Set.subset_union_right⟩
  have sum := Nat.add_le_add (Set.ncard_le_ncard un (fa.union fb))
    (Set.ncard_le_ncard both (fa.inter_of_left _))
  rw [Set.ncard_union_add_ncard_inter _ _ lu.2.2 lv.2.2,
    Set.ncard_union_add_ncard_inter _ _ fa fb] at sum
  have au := ha.2 _ lu
  have bv := hb.2 _ lv
  refine ⟨⟨lu,fun D hd => le_trans ?_ (ha.2 D hd)⟩,
    ⟨lv,fun D hd => le_trans ?_ (hb.2 D hd)⟩⟩ <;> omega

private theorem splits_up (sub : A ⊆ B) (h : Splits A C) : Splits B C := by
  obtain ⟨⟨x,hx,hxc⟩,⟨y,hy,hyc⟩⟩ := h
  exact ⟨⟨x,sub hx,hxc⟩,⟨y,sub hy,hyc⟩⟩

private theorem splits_union (meet : (A ∩ B).Nonempty) (h : Splits (A ∪ B) C) :
    Splits A C ∨ Splits B C := by
  obtain ⟨z,za,zb⟩ := meet
  obtain ⟨⟨x,hx,xc⟩,⟨y,hy,yc⟩⟩ := h
  by_cases hz : z ∈ C
  · rcases hy with ha | hb
    · exact .inl ⟨⟨z,za,hz⟩,⟨y,ha,yc⟩⟩
    · exact .inr ⟨⟨z,zb,hz⟩,⟨y,hb,yc⟩⟩
  · rcases hx with ha | hb
    · exact .inl ⟨⟨x,ha,xc⟩,⟨z,za,hz⟩⟩
    · exact .inr ⟨⟨x,hb,xc⟩,⟨z,zb,hz⟩⟩

private theorem cross_corner (meet : (Aᶜ ∩ Bᶜ).Nonempty) (h : Cross (A ∩ B) C) :
    Cross A C ∨ Cross B C := by
  obtain ⟨s,t⟩ := h
  rw [Set.compl_inter] at t
  exact (splits_union meet t).imp
    (fun a => ⟨splits_up Set.inter_subset_left s,a⟩)
    (fun b => ⟨splits_up Set.inter_subset_right s,b⟩)

private theorem fewer (m : Minima G) (ha : LeastCut G A) (hb : LeastCut G B)
    (h : Cross A B) (hu : LeastCut G (A ∩ B)) (hv : LeastCut G (Aᶜ ∩ Bᶜ)) :
    (crossers G (A ∩ B)).ncard + (crossers G (Aᶜ ∩ Bᶜ)).ncard <
      (crossers G A).ncard + (crossers G B).ncard := by
  have un : crossers G (A ∩ B) ∪ crossers G (Aᶜ ∩ Bᶜ) ⊂ crossers G A ∪ crossers G B := by
    constructor
    · rintro C (⟨hc,c⟩ | ⟨hc,c⟩)
      · exact (cross_corner hv.1.1.nonempty c).imp (fun a => ⟨hc,a⟩) (fun b => ⟨hc,b⟩)
      · have meet : (Aᶜᶜ ∩ Bᶜᶜ).Nonempty := by simpa using hu.1.1.nonempty
        exact (cross_corner meet c).imp
          (fun a => ⟨hc,cross_flip.mp a⟩) (fun b => ⟨hc,cross_flip.mp b⟩)
    -- A crosses B but cannot even split either corner.
    · intro sub
      rcases sub (show A ∈ crossers G A ∪ crossers G B from .inr ⟨ha,cross_symm h⟩) with
        ⟨_,c⟩ | ⟨_,c⟩
      · obtain ⟨_,p,q⟩ := c.1.2
        exact q p.1
      · obtain ⟨_,p,q⟩ := c.1.1
        exact p.1 q
  have both : crossers G (A ∩ B) ∩ crossers G (Aᶜ ∩ Bᶜ) ⊆ crossers G A ∩ crossers G B := by
    rintro C ⟨⟨hc,s,_⟩,⟨_,t,_⟩⟩
    exact ⟨⟨hc,splits_up Set.inter_subset_left s,splits_up Set.inter_subset_left t⟩,
      ⟨hc,splits_up Set.inter_subset_right s,splits_up Set.inter_subset_right t⟩⟩
  have fa := finite_crossers m ha
  have fb := finite_crossers m hb
  rw [← Set.ncard_union_add_ncard_inter _ _ (finite_crossers m hu) (finite_crossers m hv),
    ← Set.ncard_union_add_ncard_inter _ _ fa fb]
  exact Nat.add_lt_add_of_lt_of_le (Set.ncard_lt_ncard un (fa.union fb))
    (Set.ncard_le_ncard both (fa.inter_of_left _))

theorem nest : NestLaw := by
  intro G m
  let S := {A | LeastCut G A}
  let count := fun A => (crossers G A).ncard
  let D := argminOn count S m.exists_cut
  let L := {A | LeastCut G A ∧ count A = count D}
  have flip (A) (ha : A ∈ L) : Aᶜ ∈ L := by
    have eq : crossers G Aᶜ = crossers G A :=
      Set.ext fun _ => and_congr Iff.rfl cross_flip
    exact ⟨least_flip ha.1, (congrArg Set.ncard eq).trans ha.2⟩
  refine ⟨L,⟨⟨D,argminOn_mem count S m.exists_cut,rfl⟩,fun _ h => h.1,flip,?_,?_⟩⟩
  · intro f A
    simp only [L, Set.mem_ofPred_eq, count, least_image, count_image]
  intro A ha B hb h
  have impossible (C) (hc : C ∈ L) (ac : Cross A C)
      (u : (A ∩ C).Infinite) (v : (Aᶜ ∩ Cᶜ).Infinite) : False := by
    obtain ⟨hu,hv⟩ := least_corners ha.1 hc.1 u v
    have lt := fewer m ha.1 hc.1 ac hu hv
    change count _ + count _ < count A + count C at lt
    rw [ha.2,hc.2] at lt
    exact (Nat.not_le_of_lt lt) (Nat.add_le_add
      (argminOn_le count S hu) (argminOn_le count S hv))
  rcases diagonal ha.1.1 hb.1.1 with ⟨u,v⟩ | ⟨u,v⟩
  · exact impossible B hb h u v
  · exact impossible Bᶜ (flip B hb) (cross_symm (cross_flip.mpr (cross_symm h))) u
      (by simpa using v)

end Dre.Nest
end

section
namespace Dre.Metric

open SimpleGraph
open scoped Classical

variable {G : SimpleGraph ℕ} {L : Set (Set ℕ)}

private lemma sepFin (m : Minima G) (w : Walls G L) (x y : ℕ) :
    (Separators L x y).Finite :=
  (m.few x y).subset fun A h => ⟨w.least A h.1, h.2⟩

private lemma sepInv (w : Walls G L) (f : G ≃g G) (x y : ℕ) :
    (Separators L (f x) (f y)).ncard = (Separators L x y).ncard := by
  have eq : Separators L (f x) (f y) = Set.image f '' Separators L x y := by
    ext B
    obtain ⟨A,rfl⟩ : ∃ A, f '' A = B := ⟨_, f.surjective.image_preimage B⟩
    rw [f.injective.image_injective.mem_set_image]
    simp only [Separators, Set.mem_ofPred_eq, w.inv, f.injective.mem_set_image]
  rw [eq, Set.ncard_image_of_injective _ f.injective.image_injective]

private noncomputable def bit (A : Set ℕ) (x y : ℕ) : ℕ :=
  if ¬(x ∈ A ↔ y ∈ A) then 1 else 0

private def splitPair (L : Set (Set ℕ)) (a b c e : ℕ) : Prop :=
  ∃ A ∈ L, a ∈ A ∧ b ∉ A ∧ c ∈ A ∧ e ∉ A

-- Only the split ac | be could make the right side smaller.
private lemma compareWall (w : Walls G L) {a b c e : ℕ} (h : ¬splitPair L a b c e)
    (A : Set ℕ) (hA : A ∈ L) :
    bit A a b + bit A c e ≤ bit A a c + bit A b e := by
  have pos : ¬(a ∈ A ∧ b ∉ A ∧ c ∈ A ∧ e ∉ A) := fun p => h ⟨A,hA,p⟩
  have neg : ¬(a ∉ A ∧ b ∈ A ∧ c ∉ A ∧ e ∈ A) :=
    fun p => h ⟨Aᶜ,w.flip A hA,p.1,not_not.mpr p.2.1,p.2.2.1,not_not.mpr p.2.2.2⟩
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases hc : c ∈ A <;> by_cases he : e ∈ A <;>
    simp [bit, ha, hb, hc, he] at pos neg ⊢

private lemma fourCounts (m : Minima G) (w : Walls G L) (a b c e : ℕ) :
    (Separators L a b).ncard + (Separators L c e).ncard ≤
      max ((Separators L a c).ncard + (Separators L b e).ncard)
          ((Separators L a e).ncard + (Separators L b c).ncard) := by
  let P x y u v := Separators L x y ∪ Separators L u v
  have fin (x y u v) : (P x y u v).Finite := (sepFin m w x y).union (sepFin m w u v)
  have sub (x y u v) : P x y u v ⊆ L := Set.union_subset (fun _ h => h.1) (fun _ h => h.1)
  let S := P a b c e ∪ (P a c b e ∪ P a e b c)
  have fs : S.Finite := (fin a b c e).union ((fin a c b e).union (fin a e b c))
  have hs : S ⊆ L := Set.union_subset (sub _ _ _ _) (Set.union_subset (sub _ _ _ _) (sub _ _ _ _))
  have count (x y) (h : Separators L x y ⊆ S) :
      (Separators L x y).ncard = ∑ A ∈ fs.toFinset, bit A x y := by
    unfold bit
    rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
    congr 1
    ext A
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun p => ⟨h p,p.2⟩, fun p => ⟨hs p.1,p.2⟩⟩
  have pair (x y u v) (h : P x y u v ⊆ S) :
      (Separators L x y).ncard + (Separators L u v).ncard =
        ∑ A ∈ fs.toFinset, (bit A x y + bit A u v) := by
    rw [count x y (fun _ p => h (Or.inl p)), count u v (fun _ p => h (Or.inr p)),
      Finset.sum_add_distrib]
  rw [pair a b c e Set.subset_union_left, pair a c b e (fun _ p => Or.inr (Or.inl p)),
    pair a e b c (fun _ p => Or.inr (Or.inr p))]
  -- Choose one comparison for the entire sum, since two different splits cross.
  by_cases h : splitPair L a b c e
  · obtain ⟨A,hA,ha,hb,hc,he⟩ := h
    have alt : ¬splitPair L a b e c := by
      rintro ⟨B,hB,ia,ib,ie,ic⟩
      exact w.nested A hA B hB ⟨⟨⟨a,ha,ia⟩,⟨c,hc,ic⟩⟩,⟨⟨e,he,ie⟩,⟨b,hb,ib⟩⟩⟩
    apply le_max_of_le_right
    apply Finset.sum_le_sum
    intro B hB
    have eq : bit B c e = bit B e c := by simp only [bit, iff_comm (a := c ∈ B)]
    rw [eq]
    exact compareWall w alt B (hs (fs.mem_toFinset.mp hB))
  · exact le_max_of_le_left (Finset.sum_le_sum fun A hA =>
      compareWall w h A (hs (fs.mem_toFinset.mp hA)))

-- Walk inductions adapted from PARENT.lean, near_finite and few_vary.
private lemma nearFin (b : Base G) (x y : ℕ) {T : Set ℕ} (fin : T.Finite) :
    {v | ∃ f : G ≃g G, f x ∈ T ∧ f y = v}.Finite := by
  obtain ⟨p⟩ := b.conn y x
  induction p with
  | nil => exact fin.subset (by rintro _ ⟨f,h,rfl⟩; exact h)
  | @cons u v w e _ ih =>
    apply (ih.biUnion (fun a _ => b.loc a)).subset
    rintro _ ⟨f,h,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨f v,⟨f,h,rfl⟩,f.map_adj_iff.mpr e.symm⟩

private lemma moveRim (b : Base G) {A : Set ℕ} (ha : LargeCut G A) :
    ∃ f : G ≃g G, ∀ x y, (x,y) ∈ rim G A → f x ∈ A := by
  let E := Prod.fst '' rim G A
  have fin : E.Finite := ha.2.2.image _
  let bad o x := {v | ∃ f : G ≃g G, f o ∈ A ∧ f x ∉ A ∧ f o = v}
  have few (o x) : (bad o x).Finite := by
    obtain ⟨p⟩ := b.conn x o
    induction p with
    | nil =>
      apply Set.finite_empty.subset
      rintro _ ⟨_,h,k,_⟩
      exact (k h).elim
    | @cons u v z e _ ih =>
      apply ((nearFin b u z fin).union ih).subset
      rintro _ ⟨f,h,k,rfl⟩
      by_cases hv : f v ∈ A
      · exact Or.inl ⟨f,⟨(f u,f v),⟨f.map_adj_iff.mpr e,fun t => k (t.mpr hv)⟩,rfl⟩,rfl⟩
      · exact Or.inr ⟨f,h,hv,rfl⟩
  obtain ⟨v,hv,avoid⟩ := (ha.1.sdiff (fin.biUnion fun x _ => few 0 x)).nonempty
  obtain ⟨f,rfl⟩ := b.tr 0 v
  refine ⟨f,fun x y edge => ?_⟩
  by_contra hx
  exact avoid (Set.mem_iUnion₂.mpr ⟨x,⟨(x,y),edge,rfl⟩,f,hv,hx,rfl⟩)

private lemma smaller (b : Base G) (m : Minima G) (w : Walls G L)
    {A : Set ℕ} (hA : A ∈ L) : ∃ B ∈ L, B ⊂ A := by
  have large := (w.least A hA).1
  obtain ⟨f,inside⟩ := moveRim b large
  let B := f '' A
  have hB : B ∈ L := (w.inv f A).mpr hA
  have no : ¬Splits Aᶜ B := by
    intro hs
    obtain ⟨x,hx,y,_,edge⟩ := m.solid _ (w.least _ (w.flip A hA)) B hs
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨v,rfl⟩ := f.surjective y
    apply hx
    apply inside u v
    simpa only [rim, Set.mem_ofPred_eq, B, f.map_adj_iff, f.injective.mem_set_image] using edge
  -- A contains both endpoints of a moved edge, so either inclusion is strict.
  obtain ⟨x,hx⟩ := large.1.nonempty
  obtain ⟨y,hy⟩ := large.2.1.nonempty
  obtain ⟨p⟩ := b.conn x y
  obtain ⟨⟨⟨u,v⟩,e⟩,_,hu,hv⟩ := p.exists_boundary_dart A hx hy
  by_cases sub : B ⊆ A
  · exact ⟨B,hB,(Set.ssubset_iff_of_subset sub).mpr
      ⟨f v,inside v u ⟨e.symm,fun t => hv (t.mpr hu)⟩,fun h => hv (f.injective.mem_set_image.mp h)⟩⟩
  · obtain ⟨z,hz,out⟩ := Set.not_subset.mp sub
    have sub' : Bᶜ ⊆ A := by
      intro t ht
      by_contra h
      exact no ⟨⟨z,out,hz⟩,⟨t,h,ht⟩⟩
    exact ⟨Bᶜ,w.flip _ hB,(Set.ssubset_iff_of_subset sub').mpr
      ⟨f u,inside u v ⟨e,fun t => hv (t.mp hu)⟩,fun h => h ⟨u,hu,rfl⟩⟩⟩

private lemma farCounts (b : Base G) (m : Minima G) (w : Walls G L) (n : ℕ) :
    ∃ x y, n < 2 * (Separators L x y).ncard := by
  obtain ⟨A,hA⟩ := w.some
  obtain ⟨x,hx⟩ := (w.least A hA).1.2.1.nonempty
  let D (B : Set ℕ) (y : ℕ) := {C | C ∈ L ∧ C ⊆ B ∧ y ∈ C}
  have sub {B : Set ℕ} (out : x ∉ B) (y) : D B y ⊆ Separators L x y :=
    fun _ p => ⟨p.1,fun t => out (p.2.1 (t.mpr p.2.2))⟩
  have deep (k : ℕ) (B : Set ℕ) (hB : B ∈ L) (out : x ∉ B) :
      ∃ y ∈ B, k ≤ (D B y).ncard := by
    induction k generalizing B with
    | zero =>
      obtain ⟨y,hy⟩ := (w.least B hB).1.1.nonempty
      exact ⟨y,hy,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨C,hC,lt⟩ := smaller b m w hB
      obtain ⟨y,hy,hk⟩ := ih C hC (fun h => out (lt.1 h))
      have inc : D C y ⊂ D B y := by
        refine ⟨fun _ p => ⟨p.1,p.2.1.trans lt.1,p.2.2⟩,fun h => lt.2 ?_⟩
        exact (h (show B ∈ D B y from ⟨hB,Set.Subset.rfl,lt.1 hy⟩)).2.1
      exact ⟨y,lt.1 hy,lt_of_le_of_lt hk
        (Set.ncard_lt_ncard inc ((sepFin m w x y).subset (sub out y)))⟩
  obtain ⟨y,_,hy⟩ := deep (n+1) A hA hx
  have h := hy.trans (Set.ncard_le_ncard (sub hx y) (sepFin m w x y))
  exact ⟨x,y,by omega⟩

theorem metric : MetricLaw := by
  intro G b m L w
  refine ⟨fun x y => 2 * (Separators L x y).ncard, ?_, ?_, ?_, ?_, ?_, ?_, farCounts b m w⟩
  · intro x
    simp [Separators]
  · intro x y
    have eq : Separators L x y = Separators L y x := by
      ext A
      simp only [Separators, Set.mem_ofPred_eq, iff_comm (a := x ∈ A)]
    rw [eq]
  · intro x y z
    have sub : Separators L x z ⊆ Separators L x y ∪ Separators L y z := by
      rintro A ⟨hA,h⟩
      by_cases t : x ∈ A ↔ y ∈ A
      · exact Or.inr ⟨hA,fun u => h (t.trans u)⟩
      · exact Or.inl ⟨hA,t⟩
    have h := (Set.ncard_le_ncard sub ((sepFin m w x y).union (sepFin m w y z))).trans
      (Set.ncard_union_le _ _)
    omega
  · intro a b c e
    have h := fourCounts m w a b c e
    omega
  · intro f x y
    rw [sepInv w f]
  · intro x y
    omega

end Dre.Metric
end

section
namespace Dre.Move

open SimpleGraph

variable {G : SimpleGraph ℕ} {d E : ℕ → ℕ → ℕ} {x y a b i j : ℕ}

private def Turn (G : SimpleGraph ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj x z ∧
    0 < d x y ∧ 0 < d x z ∧ d y z = d x y + d x z

private theorem positiveEdge (g : Base G) (t : TreeDist G d) (x : ℕ) :
    ∃ y, G.Adj x y ∧ 0 < d x y := by
  obtain ⟨u,v,huv⟩ := t.far 0
  obtain ⟨p⟩ := g.conn u v
  -- Cross the zero class, as in PARENT.lean, boundary_constant.
  obtain ⟨⟨⟨a,b⟩,e⟩,_,ha,hb⟩ :=
    p.exists_boundary_dart {w | d u w = 0} (t.self u) huv.ne'
  change d u a = 0 at ha
  change d u b ≠ 0 at hb
  have h := t.tri u a b
  obtain ⟨f,rfl⟩ := g.tr a x
  refine ⟨f b, f.map_adj_iff.mpr e, ?_⟩
  rw [t.inv]
  omega

private theorem edgeBound (g : Base G) (t : TreeDist G d) :
    ∃ n, ∀ x y, G.Adj x y → d x y ≤ n := by
  obtain ⟨n,hn⟩ := ((g.loc 0).image (d 0)).bddAbove
  refine ⟨n, fun x y e => ?_⟩
  obtain ⟨f,hf⟩ := g.tr x 0
  rw [← t.inv f x y, hf]
  exact hn ⟨f y, hf ▸ f.map_adj_iff.mpr e, rfl⟩

-- An anchor records both a vertex and its cost.
private def Anchor (G : SimpleGraph ℕ) (d : ℕ → ℕ → ℕ) (x a i : ℕ) : Prop :=
  (a = x ∧ i = 1) ∨ (G.Adj x a ∧ d x a = i + 1)

private theorem center (G : SimpleGraph ℕ) (d : ℕ → ℕ → ℕ) (x : ℕ) :
    Anchor G d x x 1 := Or.inl ⟨rfl,rfl⟩

private theorem Anchor.rad (h : Anchor G d x a i) (t : TreeDist G d) :
    d x a ≤ i + 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,e⟩
  · rw [t.self]; exact Nat.zero_le _
  · exact e.le

private theorem Anchor.odd (h : Anchor G d x a i) (t : TreeDist G d) :
    i % 2 = 1 := by
  rcases h with ⟨_,rfl⟩ | ⟨_,e⟩
  · rfl
  · have := t.even x a
    omega

private theorem Anchor.map (h : Anchor G d x a i) (t : TreeDist G d) (f : G ≃g G) :
    Anchor G d (f x) (f a) i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨e,l⟩
  · exact center _ _ _
  · exact Or.inr ⟨f.map_adj_iff.mpr e, (t.inv f x a).trans l⟩

private theorem viaCenters (t : TreeDist G d) (a x y b : ℕ) :
    d a b ≤ d x a + d x y + d y b := by
  have h := t.tri a x b
  rw [t.sym a x] at h
  have := t.tri x y b
  omega

private theorem sameCenter (t : TreeDist G d) (nt : ¬Turn G d)
    (ha : Anchor G d x a i) (hb : Anchor G d x b j) : d a b ≤ i + j := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨ea,la⟩
  · rw [add_comm]; exact hb.rad t
  rcases hb with ⟨rfl,rfl⟩ | ⟨eb,lb⟩
  · rw [t.sym]; exact la.le
  have h := t.tri a x b
  rw [t.sym a x] at h
  have ne : d a b ≠ d x a + d x b :=
    fun eq => nt ⟨x,a,b,ea,eb,by omega,by omega,eq⟩
  have := t.even a b
  have := t.even x a
  have := t.even x b
  omega

private structure Shift (G : SimpleGraph ℕ) (d E : ℕ → ℕ → ℕ) : Prop where
  bound : ∀ {x y a b i j}, Anchor G d x a i → Anchor G d y b j → d a b ≤ E x y + i + j
  hit : ∀ {x y}, 0 < E x y →
    ∃ a b i j, Anchor G d x a i ∧ Anchor G d y b j ∧ d a b = E x y + i + j

-- The residuals themselves form a finite set, bounded using the two radii.
private theorem shiftExists (t : TreeDist G d) : ∃ E, Shift G d E := by
  have aux (x y : ℕ) : ∃ n : ℕ,
      (∀ a b i j, Anchor G d x a i → Anchor G d y b j → d a b ≤ n + i + j) ∧
      (0 < n → ∃ a b i j, Anchor G d x a i ∧ Anchor G d y b j ∧ d a b = n + i + j) := by
    let S : Set ℕ := {v | ∃ a b i j, Anchor G d x a i ∧ Anchor G d y b j ∧
      d a b - (i + j) = v}
    have fin : S.Finite := by
      apply (Set.finite_Iic (d x y + 2)).subset
      rintro _ ⟨a,b,i,j,ha,hb,rfl⟩
      have l := ha.rad t
      have r := hb.rad t
      have := viaCenters t a x y b
      exact Set.mem_Iic.mpr (by omega)
    obtain ⟨n,⟨a,b,i,j,ha,hb,e⟩,hm⟩ := Set.exists_max_image S id fin
      ⟨_,x,y,1,1,center G d x,center G d y,rfl⟩
    refine ⟨n, ?_, fun hn => ⟨a,b,i,j,ha,hb,by omega⟩⟩
    intro u v k l hu hv
    have : d u v - (k+l) ≤ n := hm _ ⟨u,v,k,l,hu,hv,rfl⟩
    omega
  choose E bound hit using aux
  exact ⟨E, fun {_ _ _ _ _ _} => bound _ _ _ _ _ _, fun {_ _} => hit _ _⟩

private theorem Shift.near (s : Shift G d E) (t : TreeDist G d) (x y : ℕ) :
    d x y ≤ E x y + 2 ∧ E x y ≤ d x y + 2 := by
  refine ⟨s.bound (center G d x) (center G d y), ?_⟩
  by_contra! h
  obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (show 0 < E x y by omega)
  have l := ha.rad t
  have r := hb.rad t
  have := viaCenters t a x y b
  omega

private theorem Shift.sym (s : Shift G d E) (t : TreeDist G d) (x y : ℕ) :
    E x y = E y x := by
  have le (u v : ℕ) : E u v ≤ E v u := by
    by_contra! h
    obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (show 0 < E u v by omega)
    have l := s.bound hb ha
    rw [t.sym b a] at l
    omega
  exact le_antisymm (le x y) (le y x)

private theorem Shift.inv (s : Shift G d E) (t : TreeDist G d) (f : G ≃g G) (x y : ℕ) :
    E (f x) (f y) = E x y := by
  have le (g : G ≃g G) (u v : ℕ) : E u v ≤ E (g u) (g v) := by
    by_contra! h
    obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (show 0 < E u v by omega)
    have l := s.bound (ha.map t g) (hb.map t g)
    rw [t.inv] at l
    omega
  exact le_antisymm (by simpa using le f.symm (f x) (f y)) (le f x y)

private theorem Shift.tri (s : Shift G d E) (g : Base G) (t : TreeDist G d)
    (x y z : ℕ) : E x z ≤ E x y + E y z := by
  by_contra! h
  obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (show 0 < E x z by omega)
  -- At y the center and a positive neighbor realize the sum of their costs.
  obtain ⟨c,ec,hc⟩ := positiveEdge g t y
  have ac : Anchor G d y c (d y c - 1) := Or.inr ⟨ec,by omega⟩
  have h₁ := s.bound ha (center G d y)
  have h₂ := s.bound ac hb
  have h₃ := s.bound ha ac
  have h₄ := s.bound (center G d y) hb
  have q := t.four a b y c
  rw [t.sym b c, t.sym b y] at q
  omega

private theorem shiftedTree (g : Base G) (t : TreeDist G d) (nt : ¬Turn G d)
    (s : Shift G d E) : TreeDist G E := by
  refine ⟨?_, s.sym t, s.tri g t, ?_, s.inv t, ?_, ?_⟩
  · intro x
    by_contra h
    obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (Nat.pos_of_ne_zero h)
    have := sameCenter t nt ha hb
    omega
  · intro x y z w
    by_cases p : 0 < E x y
    · by_cases r : 0 < E z w
      · obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit p
        obtain ⟨c,u,k,l,hc,hu,f⟩ := s.hit r
        have h₁ := s.bound ha hc
        have h₂ := s.bound hb hu
        have h₃ := s.bound ha hu
        have h₄ := s.bound hb hc
        have := t.four a b c u
        omega
      · apply le_trans _ (le_max_left _ _)
        have h := s.tri g t x z y
        have k := s.tri g t z w y
        rw [s.sym t w y] at k
        omega
    · apply le_trans _ (le_max_left _ _)
      have h := s.tri g t z x w
      rw [s.sym t z x] at h
      have := s.tri g t x y w
      omega
  · intro x y
    by_cases p : 0 < E x y
    · obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit p
      have := ha.odd t
      have := hb.odd t
      have := t.even a b
      omega
    · omega
  · intro n
    obtain ⟨x,y,h⟩ := t.far (n+2)
    have := (s.near t x y).1
    exact ⟨x,y,by omega⟩

private theorem shrink (t : TreeDist G d) (nt : ¬Turn G d) (s : Shift G d E)
    (edge : G.Adj x y) (pos : 0 < d x y) : E x y + 2 = d x y := by
  have lo := (s.near t x y).1
  have := t.even x y
  have len : 2 ≤ d x y := by omega
  by_contra h
  obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit (show 0 < E x y by omega)
  have ax : Anchor G d x y (d x y - 1) := Or.inr ⟨edge,by omega⟩
  have ay : Anchor G d y x (d x y - 1) := Or.inr ⟨edge.symm,by rw [t.sym y x]; omega⟩
  have h₁ := ha.rad t
  have h₂ := hb.rad t
  have h₃ := sameCenter t nt ha ax
  have h₄ := sameCenter t nt ay hb
  have q := t.four a b x y
  rw [t.sym a x, t.sym b y, t.sym b x] at q
  omega

-- When a zero edge grows, both witnesses must use their full radii.
private theorem diverge (t : TreeDist G d) (u : TreeDist G E) (s : Shift G d E)
    (z : d x y = 0) (p : 0 < E x y) :
    ∃ a b, G.Adj x a ∧ G.Adj y b ∧ 0 < d x a ∧ 0 < d y b ∧
      d a b = d x a + d y b := by
  obtain ⟨a,b,i,j,ha,hb,e⟩ := s.hit p
  have h₁ := ha.rad t
  have h₂ := hb.rad t
  have := viaCenters t a x y b
  have := u.even x y
  have pa : 0 < d x a := by omega
  have pb : 0 < d y b := by omega
  refine ⟨a,b,?_,?_,pa,pb,by omega⟩
  · rcases ha with ⟨rfl,_⟩ | ⟨ea,_⟩
    · exact absurd (t.self a) pa.ne'
    · exact ea
  · rcases hb with ⟨rfl,_⟩ | ⟨eb,_⟩
    · exact absurd (t.self b) pb.ne'
    · exact eb

private theorem twiceTree (t : TreeDist G d) : TreeDist G (fun x y => 2 * d x y) := by
  constructor
  · intro x; rw [t.self, mul_zero]
  · intro x y; rw [t.sym x y]
  · intro x y z; have := t.tri x y z; omega
  · intro x y z w; have := t.four x y z w; omega
  · intro f x y; rw [t.inv]
  · intro x y; omega
  · intro n
    obtain ⟨x,y,h⟩ := t.far n
    exact ⟨x,y,by omega⟩

private theorem halfStep (g : Base G) (t : TreeDist G d) (edge : G.Adj x y)
    (z : d x y = 0) (ea : G.Adj x a) (eb : G.Adj y b)
    (pa : 0 < d x a) (pb : 0 < d y b) (eq : d a b = d x a + d y b) :
    ∃ F, TreeDist G F ∧ Turn G F := by
  let D := fun u v => 2 * d u v
  have td : TreeDist G D := twiceTree t
  by_cases nt : Turn G D
  · exact ⟨D,td,nt⟩
  obtain ⟨F,s⟩ := shiftExists td
  have tf := shiftedTree g td nt s
  have la : 2 < D x a := by have := t.even x a; unfold D; omega
  have lb : 0 < D y b := by unfold D; omega
  have zero : D x y = 0 := by unfold D; omega
  have sum : D a b = D x a + D y b := by unfold D; omega
  have ha : Anchor G D x a (D x a - 1) := Or.inr ⟨ea,by omega⟩
  have hb : Anchor G D y b (D y b - 1) := Or.inr ⟨eb,by omega⟩
  have h₁ := s.bound ha hb
  have h₂ := (s.near td x y).2
  have h₃ := shrink td nt s ea (by omega)
  have h₄ := s.bound (center G D a) hb
  rw [tf.sym a y] at h₄
  have h := tf.tri y x a
  rw [tf.sym y x] at h
  exact ⟨F,tf,x,y,a,edge,ea,by omega,by omega,by omega⟩

theorem move : MoveLaw := by
  classical
  rintro G g ⟨d₀,t₀⟩
  have bounds : ∃ n : ℕ, ∃ d, TreeDist G d ∧ ∀ x y, G.Adj x y → d x y ≤ n := by
    obtain ⟨n,h⟩ := edgeBound g t₀
    exact ⟨n,d₀,t₀,h⟩
  obtain ⟨d,t,bd⟩ := Nat.find_spec bounds
  by_cases nt : Turn G d
  · exact ⟨d,t,nt⟩
  obtain ⟨E,s⟩ := shiftExists t
  have u := shiftedTree g t nt s
  -- If all zero edges stay zero, the uniform bound strictly decreases.
  have grows : ∃ x y, G.Adj x y ∧ d x y = 0 ∧ 0 < E x y := by
    by_contra! h
    obtain ⟨v,ev,pv⟩ := positiveEdge g t 0
    have hv := bd 0 v ev
    apply Nat.find_min bounds (m := Nat.find bounds - 1) (by omega)
    refine ⟨E,u,fun x y e => ?_⟩
    rcases Nat.eq_zero_or_pos (d x y) with z | p
    · exact (h x y e z).trans (Nat.zero_le _)
    · have := shrink t nt s e p
      have := bd x y e
      omega
  obtain ⟨x,y,edge,z,p⟩ := grows
  obtain ⟨a,b,ea,eb,pa,pb,eq⟩ := diverge t u s z p
  exact halfStep g t edge z ea eb pa pb eq

end Dre.Move
end

section
namespace Dre.Flow

open Function Finset

variable {G : SimpleGraph ℕ} {S : Rel}

private theorem otherNeighbor (reg : Regular G S 2) (x a : ℕ) (ha : S x a) :
    ∃ b, S x b ∧ b ≠ a ∧ ∀ c, S x c → c ≠ a → c = b := by
  have one : (row S x \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show a ∈ row S x from ha), reg.deg]
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp one
  have mem : b ∈ row S x \ {a} := by rw [hb]; exact Set.mem_singleton _
  refine ⟨b, mem.1, mem.2, fun c hc ne => ?_⟩
  have h : c ∈ row S x \ {a} := ⟨hc, ne⟩
  rw [hb] at h
  exact h

-- Removing x leaves at most one internal edge whose orientation we must respect.
private theorem orientFinite (reg : Regular G S 2)
    (escape : ∀ U : Finset ℕ, U.Nonempty → ∃ x ∈ U, ∃ y, S x y ∧ y ∉ U)
    (U : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ x, S x (f x)) ∧
      ∀ x ∈ U, ∀ y ∈ U, S x y → (f x = y ↔ f y ≠ x) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx, a, ha, out⟩ := escape U hU
      obtain ⟨b, hb, ne, uniq⟩ := otherNeighbor reg x a ha
      obtain ⟨f, edge, ok⟩ := ih _ (erase_ssubset hx)
      let g (y : ℕ) := if y = x then (if f b = x then a else b) else f y
      have atX (y) (hy : y ∈ U) (h : S x y) : g x = y ↔ g y ≠ x := by
        have e := uniq y h (fun eq => out (eq ▸ hy))
        subst y
        have bx : b ≠ x := (reg.adj hb).ne.symm
        by_cases eq : f b = x <;> simp [g, bx, eq, ne.symm]
      refine ⟨g, ?_, ?_⟩
      · intro y
        by_cases e : y = x
        · subst y
          simp only [g, if_true]
          split <;> assumption
        · simpa only [g, if_neg e] using edge y
      · intro u hu v hv huv
        by_cases eu : u = x
        · subst u; exact atX v hv huv
        by_cases ev : v = x
        · subst v; exact iff_not_comm.mp (atX u hu (reg.sym huv))
        simpa only [g, if_neg eu, if_neg ev] using
          ok u (mem_erase.mpr ⟨eu, hu⟩) v (mem_erase.mpr ⟨ev, hv⟩) huv
    · choose f hf using reg.hit
      exact ⟨f, hf, fun x hx => (hU ⟨x, hx⟩).elim⟩

private theorem sealOfBase (base : Base G) : Seal G := by
  intro S reg escape
  choose m edge ok using orientFinite reg escape
  -- Rado selection on finite rows, as in PARENT.lean, fiber_injections.
  let : ∀ x, Finite ↥(row S x) := fun x => (reg.fin base x).to_subtype
  obtain ⟨f, agree⟩ := Finset.rado_selection (β := fun x => ↥(row S x))
    (fun U x => ⟨m U x, edge U x⟩)
  let p (x) := (f x).val
  have dir (x y) (h : S x y) : p x = y ↔ p y ≠ x := by
    obtain ⟨U, sub, eq⟩ := agree {x, y}
    have hx : x ∈ ({x, y} : Finset ℕ) := by simp
    have hy : y ∈ ({x, y} : Finset ℕ) := by simp
    unfold p
    rw [eq x hx, eq y hy]
    exact ok U x (sub hx) y (sub hy) h
  have step (x) : S x (p x) := (f x).property
  -- The unchosen neighbor is precisely the predecessor.
  choose q back ne uniq using fun x => otherNeighbor reg x (p x) (step x)
  have left : LeftInverse q p := fun x =>
    (uniq (p x) x (reg.sym (step x)) ((dir x _ (step x)).mp rfl).symm).symm
  have right : RightInverse q p := fun x => (dir _ _ (reg.sym (back x))).mpr (ne x).symm
  let e : Equiv.Perm ℕ := ⟨p, q, left, right⟩
  refine ⟨e, fun x => reg.adj (step x), noReturn e ?_⟩
  intro U hU
  obtain ⟨x, hx, y, h, out⟩ := escape U hU
  refine ⟨x, hx, ?_⟩
  change p x ∉ U ∨ q x ∉ U
  by_cases eq : y = p x
  · exact Or.inl (eq ▸ out)
  · exact Or.inr (uniq x y h eq ▸ out)

private theorem slotsOn (base : Base G) (R : Rel) (P : Set ℕ) {k : ℕ} (hk : 0 < k)
    (adj : ∀ x y, R x y → G.Adj x y) (out : ∀ x ∈ P, k ≤ (row R x).ncard)
    (inc : ∀ y, 2 * {x | R x y}.ncard ≤ k) :
    ∃ f : P × Bool → ℕ, Injective f ∧ ∀ x, R x.1.val (f x) := by
  apply twoSlots R P hk
  · exact fun x hx => ⟨(base.loc x).subset (fun y e => adj x y e), out x hx⟩
  intro y
  have fin : {x | R x y}.Finite := (base.loc y).subset fun x e => (adj x y e).symm
  have sub : {x | x ∈ P ∧ R x y} ⊆ {x | R x y} := fun _ e => e.2
  exact ⟨fin.subset sub, (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard sub fin)).trans (inc y)⟩

-- The two injections have disjoint ranges even when some rows qualify for both.
private theorem higherSlots (base : Base G) (A B : Rel) (h : ℕ → ℕ) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j)
    (up : ∀ x y, A x y ∨ B x y → G.Adj x y ∧ h x < h y)
    (out : ∀ x, i ≤ (row A x).ncard ∨ j ≤ (row B x).ncard)
    (ia : ∀ y, 2 * {x | A x y}.ncard ≤ i) (ib : ∀ y, 2 * {x | B x y}.ncard ≤ j)
    (dis : ∀ x y z, A x z → B y z → False) :
    ∃ f : ℕ × Bool → ℕ, Injective f ∧ ∀ x t, G.Adj x (f (x,t)) ∧ h x < h (f (x,t)) := by
  classical
  let P := {x | i ≤ (row A x).ncard}
  obtain ⟨a, injA, ea⟩ := slotsOn base A P hi (fun x y e => (up x y (.inl e)).1)
    (fun _ hx => hx) ia
  obtain ⟨b, injB, eb⟩ := slotsOn base B Pᶜ hj (fun x y e => (up x y (.inr e)).1)
    (fun x hx => (out x).resolve_left hx) ib
  have diff (u : P × Bool) (v : ↥(Pᶜ) × Bool) : a u ≠ b v :=
    fun e => dis _ _ _ (ea u) (e.symm ▸ eb v)
  let f (u : ℕ × Bool) :=
    if hu : u.1 ∈ P then a (⟨u.1, hu⟩, u.2) else b (⟨u.1, hu⟩, u.2)
  refine ⟨f, ?_, ?_⟩
  · intro u v e
    unfold f at e
    split at e <;> split at e
    · exact congrArg (fun z : P × Bool => (z.1.val, z.2)) (injA e)
    · exact (diff _ _ e).elim
    · exact (diff _ _ e.symm).elim
    · exact congrArg (fun z : ↥(Pᶜ) × Bool => (z.1.val, z.2)) (injB e)
  · intro x t
    apply up
    unfold f
    split
    · rename_i hx; exact Or.inl (ea (⟨x, hx⟩, t))
    · rename_i hx; exact Or.inr (eb (⟨x, hx⟩, t))

-- A vertex sends its second edge exactly when it receives no edge from below.
private theorem prune (hseal : Seal G) (h : ℕ → ℕ) (f : ℕ × Bool → ℕ) (inj : Injective f)
    (up : ∀ x t, G.Adj x (f (x,t)) ∧ h x < h (f (x,t))) : Factor G := by
  let send (x y : ℕ) (incoming : Prop) :=
    f (x,false) = y ∨ (f (x,true) = y ∧ ¬incoming)
  let step (x : ℕ) (prev : ∀ y, h y < h x → Prop) :=
    ∃ y, ∃ lt : h y < h x, send y x (prev y lt)
  let hit := (measure h).wf.fix (C := fun _ => Prop) step
  let R : Rel := fun x y => send x y (hit x)
  have slot {x y} (e : R x y) : ∃ t, f (x,t) = y := by
    rcases e with e | ⟨e, _⟩
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  have rise {x y} (e : R x y) : G.Adj x y ∧ h x < h y := by
    obtain ⟨t, rfl⟩ := slot e
    exact up x t
  have law (x) : hit x ↔ ∃ y, R y x := by
    have eq : hit x = (∃ y, ∃ _ : h y < h x, R y x) :=
      WellFounded.fix_eq (C := fun _ => Prop) (measure h).wf step x
    rw [eq]
    exact ⟨fun ⟨y, _, e⟩ => ⟨y, e⟩, fun ⟨y, e⟩ => ⟨y, (rise e).2, e⟩⟩
  have first (x) : R x (f (x,false)) := Or.inl rfl
  let T : Rel := fun x y => R x y ∨ R y x
  apply hseal T
  · refine ⟨fun _ _ e => Or.symm e, fun _ _ e =>
      Or.elim e (fun a => (rise a).1) (fun a => (rise a).1.symm), by decide, ?_⟩
    intro x
    apply Set.ncard_eq_two.mpr
    by_cases hx : hit x
    · obtain ⟨y, ey⟩ := (law x).mp hx
      have ne := ((rise ey).2.trans (up x false).2).ne
      refine ⟨f (x,false), y, fun e => ne (congrArg h e.symm), ?_⟩
      ext z
      change (R x z ∨ R z x) ↔ z = f (x,false) ∨ z = y
      constructor
      · rintro (e | e)
        · exact Or.inl (Or.resolve_right e (fun a => a.2 hx)).symm
        · obtain ⟨s, hs⟩ := slot e
          obtain ⟨t, ht⟩ := slot ey
          exact Or.inr (congrArg Prod.fst (inj (hs.trans ht.symm)))
      · rintro (rfl | rfl)
        · exact Or.inl (first x)
        · exact Or.inr ey
    · refine ⟨f (x,false), f (x,true), fun e => Bool.false_ne_true
        (congrArg Prod.snd (inj e)), ?_⟩
      ext z
      change (R x z ∨ R z x) ↔ z = f (x,false) ∨ z = f (x,true)
      constructor
      · rintro ((e | ⟨e, _⟩) | e)
        · exact Or.inl e.symm
        · exact Or.inr e.symm
        · exact (hx ((law x).mpr ⟨z, e⟩)).elim
      · rintro (rfl | rfl)
        · exact Or.inl (first x)
        · exact Or.inl (Or.inr ⟨rfl, hx⟩)
  · intro U hU
    obtain ⟨x, hx, top⟩ := U.exists_max_image h hU
    exact ⟨x, hx, _, Or.inl (first x), fun mem => (up x false).2.not_ge (top _ mem)⟩

theorem flow : FlowLaw := by
  intro G base
  have hseal := sealOfBase base
  refine ⟨hseal, ?_⟩
  intro A B h i j hi hj up out ia ib dis
  obtain ⟨f, inj, step⟩ := higherSlots base A B h hi hj up out ia ib dis
  exact prune hseal h f inj step

end Dre.Flow
end

section
namespace Dre.Balance

open Function SimpleGraph MulAction Finset

variable {G : SimpleGraph ℕ}

private abbrev fixers (G : SimpleGraph ℕ) (x : ℕ) := stabilizer (G ≃g G) x

private theorem index_row {u v x y : ℕ} (e : arc G u v x y) :
    (fixers G y).relIndex (fixers G x) = (row (arc G u v) x).ncard := by
  have sub : (fixers G y).subgroupOf (fixers G x) = stabilizer (fixers G x) y := by
    ext
    rfl
  rw [Subgroup.relIndex, sub, index_stabilizer]
  congr 1
  obtain ⟨f,rfl,rfl⟩ := e
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨f.trans g.val, g.prop, rfl⟩
  · rintro ⟨g,hu,hv⟩
    refine ⟨⟨f.symm.trans g, ?_⟩, ?_⟩
    · change g (f.symm (f u)) = f u
      simpa using hu
    · change g (f.symm (f v)) = z
      simpa using hv

-- Walk induction from PARENT.lean, near_finite, with a singleton target.
private theorem index_ne (B : Base G) (x y : ℕ) :
    (fixers G y).relIndex (fixers G x) ≠ 0 := by
  have fin : (row (arc G x y) x).Finite := by
    obtain ⟨p⟩ := B.conn y x
    induction p with
    | nil => exact (Set.finite_singleton _).subset (by rintro _ ⟨f,h,rfl⟩; exact h)
    | @cons u v w e _ ih =>
      apply (ih.biUnion (fun a _ => B.loc a)).subset
      rintro _ ⟨f,h,rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨f v,⟨f,h,rfl⟩,f.map_adj_iff.mpr e.symm⟩
  have self : arc G x y x y := ⟨Iso.refl,rfl,rfl⟩
  rw [index_row self]
  exact ((Set.ncard_pos fin).mpr ⟨y,self⟩).ne'

-- Refining the intersection multiplies both indices by the same nonzero factor.
private theorem refine_ratio {Γ : Type} [Group Γ] (X Y J : Subgroup Γ)
    (hx : J ≤ X) (hy : J ≤ Y) (hj : J.relIndex X ≠ 0) :
    (Y.relIndex X : ℝ) / X.relIndex Y = (J.relIndex X : ℝ) / J.relIndex Y := by
  have h : J.relIndex (X ⊓ Y) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) hj
  rw [← Subgroup.relIndex_mul_relIndex J (X ⊓ Y) X (le_inf hx hy) inf_le_left,
      ← Subgroup.relIndex_mul_relIndex J (X ⊓ Y) Y (le_inf hx hy) inf_le_right,
      Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr h)]

private noncomputable def ratio (G : SimpleGraph ℕ) (x y : ℕ) : ℝ :=
  ((fixers G y).relIndex (fixers G x) : ℝ) / (fixers G x).relIndex (fixers G y)

private theorem ratio_mul (B : Base G) (x y z : ℕ) :
    ratio G x z = ratio G x y * ratio G y z := by
  let J := fixers G x ⊓ fixers G y ⊓ fixers G z
  have fin (u) : J.relIndex (fixers G u) ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero
      (Subgroup.relIndex_inf_ne_zero (index_ne B u x) (index_ne B u y)) (index_ne B u z)
  have hx : J ≤ fixers G x := inf_le_left.trans inf_le_left
  have hy : J ≤ fixers G y := inf_le_left.trans inf_le_right
  have hz : J ≤ fixers G z := inf_le_right
  unfold ratio
  rw [refine_ratio _ _ J hx hz (fin x), refine_ratio _ _ J hx hy (fin x),
      refine_ratio _ _ J hy hz (fin y), div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (fin y))]

private theorem arc_height (B : Base G) {u v a b : ℕ} (hb : 0 < b) (lt : b < a)
    (out : ∀ x, (row (arc G u v) x).ncard = a)
    (inc : ∀ x, (row (arc G v u) x).ncard = b) :
    ∃ h : ℕ → ℤ, ∀ x y, arc G u v x y → h y = h x + 1 := by
  have base : 1 < (a : ℝ) / b :=
    (one_lt_div (by exact_mod_cast hb)).mpr (by exact_mod_cast lt)
  refine ⟨fun x => ⌊Real.logb ((a : ℝ) / b) (ratio G 0 x)⌋, ?_⟩
  intro x y e
  have step : ratio G x y = (a : ℝ) / b := by
    unfold ratio
    rw [index_row e, index_row ((arc_rev G u v x y).mpr e), out, inc]
  have nz : ratio G 0 x ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (index_ne B 0 x)) (Nat.cast_ne_zero.mpr (index_ne B x 0))
  dsimp only
  rw [ratio_mul B 0 x y, step, Real.logb_mul nz (zero_lt_one.trans base).ne',
      Real.logb_self_eq_one base, Int.floor_add_one]

variable {R : Rel} {a b : ℕ}

-- False is mandatory, true is free. Only a free slot can receive an arc.
private def linked (R : Rel) (s t : ℕ × Bool) : Prop :=
  (R s.1 t.1 ∧ t.2 = true) ∨ (R t.1 s.1 ∧ s.2 = true)

private noncomputable def weight (R : Rel) (a b : ℕ) (s t : ℕ × Bool) : ℕ := by
  classical
  exact (if R s.1 t.1 ∧ t.2 = true then (if s.2 then a-b else a+b) else 0) +
        (if R t.1 s.1 ∧ s.2 = true then (if t.2 then a-b else a+b) else 0)

private theorem supported {s t : ℕ × Bool} (e : weight R a b s t ≠ 0) : linked R s t := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  simp [weight, h₁, h₂] at e

private theorem count_on (C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (sub : ∀ y, P y → y ∈ C) (k : ℕ) :
    (∑ y ∈ C, if P y then k else 0) = {y | P y}.ncard * k := by
  have eq : {y | P y} = ↑(C.filter P) := by
    ext y
    exact (mem_filter.trans (and_iff_right_of_imp (sub y))).symm
  rw [← sum_filter, sum_const, smul_eq_mul, eq, Set.ncard_coe_finset]

private theorem slot_perm (B : Base G) (hb : 0 < b) (lt : b < a)
    (adj : ∀ x y, R x y → G.Adj x y)
    (out : ∀ x, (row R x).ncard = a) (inc : ∀ x, {y | R y x}.ncard = b) :
    ∃ p : Equiv.Perm (ℕ × Bool), ∀ s, linked R s (p s) := by
  classical
  have mass (s : ℕ × Bool) : ∃ U : Finset (ℕ × Bool),
      (∀ t, weight R a b s t ≠ 0 → t ∈ U) ∧ ∑ t ∈ U, weight R a b s t = a * (a+b) := by
    obtain ⟨x,i⟩ := s
    let C := (B.loc x).toFinset
    have fwd (y) (e : R x y) : y ∈ C := (B.loc x).mem_toFinset.mpr (adj x y e)
    have rev (y) (e : R y x) : y ∈ C := (B.loc x).mem_toFinset.mpr (adj y x e).symm
    refine ⟨C ×ˢ univ, ?_, ?_⟩
    · intro t e
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      rcases supported e with h | h
      · exact fwd _ h.1
      · exact rev _ h.1
    · have fw (k : ℕ) : (∑ y ∈ C, if R x y then k else 0) = a * k :=
        (count_on C (R x) fwd k).trans (congrArg (· * k) (out x))
      have rv (k : ℕ) : (∑ y ∈ C, if R y x then k else 0) = b * k :=
        (count_on C (fun y => R y x) rev k).trans (congrArg (· * k) (inc x))
      cases i
      · simp [sum_product, weight, fw]
      · simp [sum_product, weight, sum_add_distrib, fw, rv]
        rw [mul_add b, ← add_assoc, ← add_mul, mul_comm (a+b), ← add_mul,
            Nat.sub_add_cancel lt.le]
  have ha := hb.trans lt
  obtain ⟨p,hp⟩ := hallMass (weight R a b) (fun _ _ => add_comm _ _)
    (Nat.mul_pos ha (Nat.add_pos_left ha b)) mass
  exact ⟨p,fun s => supported (hp s)⟩

private theorem slot_pair (h : ℕ → ℤ) (step : ∀ x y, R x y → h y = h x + 1)
    (p : Equiv.Perm (ℕ × Bool)) (hp : ∀ s, linked R s (p s)) :
    ∃ m : ℕ × Bool → ℕ × Bool, Involutive m ∧ ∀ s, linked R s (m s) := by
  refine pairColor (linked R) (fun _ _ e => Or.symm e) (fun s => h s.1 % 2 = 0) ?_ p hp
  intro s t e
  rcases e with ⟨e,_⟩ | ⟨e,_⟩
  · have := step _ _ e
    omega
  · have := step _ _ e
    omega

private theorem project_pair (hs : Seal G) (adj : ∀ x y, R x y → G.Adj x y)
    (h : ℕ → ℤ) (step : ∀ x y, R x y → h y = h x + 1)
    (m : ℕ × Bool → ℕ × Bool) (inv : Involutive m) (edge : ∀ s, linked R s (m s)) :
    Factor G := by
  let n (x : ℕ) (i : Bool) := (m (x,i)).1
  have up (x) : R x (n x false) ∧ (m (x,false)).2 = true := by
    simpa [linked,n] using edge (x,false)
  -- A second mate at the same vertex would reuse the free slot or point back down.
  have diff (x) : n x false ≠ n x true := by
    intro eq
    rcases edge (x,true) with e | e
    · have same := inv.injective (show m (x,false) = m (x,true) from
        Prod.ext eq ((up x).2.trans e.2.symm))
      cases same
    · have f : h (n x false) = h x + 1 := step _ _ (up x).1
      have g : h x = h (n x true) + 1 := step _ _ e.1
      rw [eq] at f
      omega
  let S : Rel := fun x y => ∃ i, n x i = y
  refine hs S ⟨?_,?_,by decide,?_⟩ ?_
  · rintro x y ⟨i,rfl⟩
    refine ⟨(m (x,i)).2, ?_⟩
    exact congrArg Prod.fst (inv (x,i))
  · rintro x y ⟨i,rfl⟩
    rcases edge (x,i) with e | e
    · exact adj _ _ e.1
    · exact (adj _ _ e.1).symm
  · intro x
    have eq : row S x = {n x false, n x true} := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        cases i <;> simp
      · rintro (rfl | h)
        · exact ⟨false,rfl⟩
        · exact ⟨true,(Set.mem_singleton_iff.mp h).symm⟩
    rw [eq, Set.ncard_pair (diff x)]
  · intro U hu
    obtain ⟨x,hx,maximal⟩ := U.exists_max_image h hu
    refine ⟨x,hx,n x false,⟨false,rfl⟩,?_⟩
    intro mem
    have le := maximal _ mem
    rw [step _ _ (up x).1] at le
    omega

private theorem unequal (B : Base G) (hs : Seal G) {u v : ℕ} (e : G.Adj u v)
    (hb : 0 < b) (lt : b < a) (out : ∀ x, (row (arc G u v) x).ncard = a)
    (inc : ∀ x, (row (arc G v u) x).ncard = b) : Factor G := by
  have adj : ∀ x y, arc G u v x y → G.Adj x y := by
    rintro _ _ ⟨f,rfl,rfl⟩
    exact f.map_adj_iff.mpr e
  have incoming (x) : {y | arc G u v y x}.ncard = b := by
    have eq : {y | arc G u v y x} = row (arc G v u) x :=
      Set.ext fun y => (arc_rev G u v y x).symm
    rw [eq,inc]
  obtain ⟨h,step⟩ := arc_height B hb lt out inc
  obtain ⟨p,hp⟩ := slot_perm B hb lt adj out incoming
  obtain ⟨m,inv,edge⟩ := slot_pair h step p hp
  exact project_pair hs adj h step m inv edge

theorem balance : BalanceLaw := by
  intro G B hs
  refine or_iff_not_imp_left.mpr fun noFactor u v e x => ?_
  obtain ⟨a,ha,out⟩ := arc_size B e
  obtain ⟨b,hb,inc⟩ := arc_size B e.symm
  rw [(out x).2,(inc x).2]
  rcases lt_trichotomy a b with lt | eq | lt
  · exact (noFactor (unequal B hs e.symm ha lt (fun y => (inc y).2) (fun y => (out y).2))).elim
  · exact eq
  · exact (noFactor (unequal B hs e hb lt (fun y => (out y).2) (fun y => (inc y).2))).elim

end Dre.Balance
end

section
namespace Dre.Classify
open SimpleGraph

variable {G : SimpleGraph ℕ} {d : ℕ → ℕ → ℕ} {R : Rel}
  {a b l r w x y z u v k : ℕ}

private theorem orbit_regular (base : Base G) (e : G.Adj a b) :
    ∃ r, Regular G (edgeOrbit G a b) r := by
  have adj : ∀ ⦃x y⦄, edgeOrbit G a b x y → G.Adj x y := by
    rintro x y (⟨f,rfl,rfl⟩ | ⟨f,rfl,rfl⟩)
    · exact f.map_adj_iff.mpr e
    · exact f.map_adj_iff.mpr e.symm
  have fin : (row (edgeOrbit G a b) a).Finite := (base.loc a).subset fun _ h => adj h
  refine ⟨_, fun _ _ h => Or.symm h, adj,
    (Set.ncard_pos fin).mpr ⟨b,.inl ⟨Iso.refl,rfl,rfl⟩⟩, ?_⟩
  intro x
  obtain ⟨f,rfl⟩ := base.tr a x
  exact card_map f (edgeOrbit_map f a b a)

private theorem orbit_len (t : TreeDist G d) (h : edgeOrbit G a b x y) :
    d x y = d a b := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨f,rfl,rfl⟩
  · exact t.inv f a b
  · exact (t.sym _ _).trans (t.inv f a b)

private theorem unmixed (base : Base G) (t : TreeDist G d) (bal : Balanced G)
    (e : G.Adj a b)
    (sep : ¬∃ x y z, arc G a b x y ∧ arc G a b z x ∧ d y z ≤ d a b) :
    Factor G := by
  obtain ⟨k,hk,out⟩ := arc_size base e
  have inc (x) : {y | arc G a b y x}.Finite ∧ {y | arc G a b y x}.ncard = k := by
    have eq : {y | arc G a b y x} = row (arc G b a) x :=
      Set.ext fun y => (arc_rev G a b y x).symm
    rw [eq, ← bal a b e x]
    exact ⟨((arc_size base e.symm).choose_spec.2 x).1, (out x).2⟩
  obtain ⟨p,hp⟩ := hallPerm _ hk out inc
  refine ⟨p, ?_, noReturn p ?_⟩
  · intro x
    obtain ⟨f,h₁,h₂⟩ := hp x
    rw [← h₂, ← h₁]
    exact f.map_adj_iff.mpr e
  · intro U hU
    obtain ⟨x,hx,mx⟩ := U.exists_max_image (d 0) hU
    refine ⟨x,hx,or_iff_not_imp_left.mpr ?_⟩
    intro hn hi
    have back : arc G a b (p.symm x) x := by simpa using hp (p.symm x)
    apply sep
    refine ⟨x,p x,p.symm x,hp x,back,?_⟩
    have h := t.four 0 x (p x) (p.symm x)
    rw [orbit_len t (.inl (hp x) : edgeOrbit G a b x (p x)),
        orbit_len t (.inr back : edgeOrbit G a b x (p.symm x))] at h
    have := mx _ (not_not.mp hn)
    have := mx _ hi
    omega

private theorem align (h : arc G a b x y) (h' : arc G a b u v) :
    ∃ f : G ≃g G, f x = u ∧ f y = v := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := h'
  exact ⟨f.symm.trans g, by change g (f.symm (f a)) = _; simp,
    by change g (f.symm (f b)) = _; simp⟩

-- A single mixed class supplies both orientations at every midpoint.
private theorem transport (t : TreeDist G d)
    (mix : ∃ i j k, arc G a b i j ∧ arc G a b k i ∧ d j k ≤ d a b)
    (h : edgeOrbit G a b x y) (h' : edgeOrbit G a b u v) :
    ∃ f : G ≃g G, f x = u ∧ d (f y) v ≤ d a b := by
  obtain ⟨i,j,k,hj,hk,near⟩ := mix
  have both : (∃ z, arc G a b u z ∧ d z v ≤ d a b) ∧
      (∃ z, arc G a b z u ∧ d z v ≤ d a b) := by
    rcases h' with hv | hv
    · obtain ⟨f,rfl,rfl⟩ := align hj hv
      exact ⟨⟨_,hv,by rw [t.self]; exact Nat.zero_le _⟩,
        ⟨f k,(arc_map f a b k i).mpr hk,by rw [t.inv,t.sym k j]; exact near⟩⟩
    · obtain ⟨f,rfl,rfl⟩ := align hk hv
      exact ⟨⟨f j,(arc_map f a b i j).mpr hj,by rw [t.inv]; exact near⟩,
        ⟨_,hv,by rw [t.self]; exact Nat.zero_le _⟩⟩
  rcases h with hy | hy
  · obtain ⟨z,hz,hzv⟩ := both.1
    obtain ⟨f,hf,rfl⟩ := align hy hz
    exact ⟨f,hf,hzv⟩
  · obtain ⟨z,hz,hzv⟩ := both.2
    obtain ⟨f,rfl,hf⟩ := align hy hz
    exact ⟨f,hf,hzv⟩

private theorem class_map (t : TreeDist G d) (f : G ≃g G) (a b k x y : ℕ) :
    (midClass (edgeOrbit G a b) d k (f x) (f y)).ncard =
      (midClass (edgeOrbit G a b) d k x y).ncard := by
  apply card_map f
  intro z
  exact and_congr (edgeOrbit_map f a b x z) (by rw [t.inv])

private theorem class_sub : midClass R d k x y ⊆ row R x := fun _ h => h.1

private theorem refine_sub (h : k ≤ l) : midClass R d k x y ⊆ midClass R d l x y :=
  fun _ hz => ⟨hz.1,hz.2.trans h⟩

private theorem class_eq (t : TreeDist G d) (len : ∀ ⦃i j⦄, R i j → d i j = l)
    (hy : R x y) (hz : R x z) (near : d y z ≤ k) :
    midClass R d k x y = midClass R d k x z := by
  have sub {i j} (hi : R x i) (hj : R x j) (h : d j i ≤ k) :
      midClass R d k x i ⊆ midClass R d k x j := by
    intro u hu
    exact ⟨hu.1,(t.ultra (len hj) (len hu.1) (len hi)).trans (max_le h hu.2)⟩
  exact Set.Subset.antisymm (sub hy hz (by rw [t.sym]; exact near)) (sub hz hy near)

private theorem class_disj (t : TreeDist G d) (len : ∀ ⦃i j⦄, R i j → d i j = l)
    (hy : R x y) (hz : R x z) (far : ¬d y z ≤ k) :
    Disjoint (midClass R d k x y) (midClass R d k x z) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact far ((t.ultra (len hy) (len hz) (len hu.1)).trans
    (max_le hu.2 (by rw [t.sym]; exact hv.2)))

private theorem add_bound {S T U : Set ℕ} (fin : U.Finite)
    (hs : S ⊆ U) (ht : T ⊆ U) (dis : Disjoint S T) :
    S.ncard + T.ncard ≤ U.ncard := by
  rw [← Set.ncard_union_eq dis (fin.subset hs) (fin.subset ht)]
  exact Set.ncard_le_ncard (Set.union_subset hs ht) fin

private theorem few_classes (base : Base G) (t : TreeDist G d)
    (g : Layer G R d l r w) (small : r < 3 * w) : r = w ∨ r = 2 * w := by
  obtain ⟨y,hy⟩ := g.hit 0
  have fin := g.fin base 0
  have deg := g.deg 0
  have fy : (midClass R d l 0 y).Finite := fin.subset class_sub
  have wy := g.width 0 y hy
  have := Set.ncard_le_ncard (class_sub (d := d) (k := l) (y := y)) fin
  by_cases one : r = w
  · exact .inl one
  right
  obtain ⟨z,hz,out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (by omega) fy
    (t := row R 0)
  have dis := class_disj t g.len hy hz (k := l) (fun h => out ⟨hz,h⟩)
  have sub : midClass R d l 0 y ∪ midClass R d l 0 z ⊆ row R 0 :=
    Set.union_subset class_sub class_sub
  have size := Set.ncard_union_eq dis fy (fin.subset class_sub)
  rw [wy,g.width _ _ hz] at size
  have := Set.ncard_le_ncard sub fin
  by_contra ne
  obtain ⟨u,hu,out'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := row R 0)
    (by omega) (fin.subset sub)
  have du := Set.disjoint_union_left.mpr
    ⟨class_disj t g.len hy hu (k := l) (fun h => out' (.inl ⟨hu,h⟩)),
     class_disj t g.len hz hu (k := l) (fun h => out' (.inr ⟨hu,h⟩))⟩
  have bound := add_bound fin sub class_sub du
  rw [size,g.width _ _ hu] at bound
  omega

-- For one or two midpoint classes, a strict majority in one gives a
-- majority of the whole row after taking all classes of that size.
private theorem majority_row (base : Base G) (t : TreeDist G d)
    (g : Layer G (edgeOrbit G a b) d l r w) (few : r = w ∨ r = 2 * w)
    (move : ∀ i j u v, edgeOrbit G a b i j → edgeOrbit G a b u v →
      ∃ f : G ≃g G, f i = u ∧ d (f j) v ≤ l)
    (kl : k ≤ l) (hy : edgeOrbit G a b x y)
    (large : w < 2 * (midClass (edgeOrbit G a b) d k x y).ncard) :
    r < 2 * {z | edgeOrbit G a b x z ∧
      w < 2 * (midClass (edgeOrbit G a b) d k x z).ncard}.ncard := by
  let E := edgeOrbit G a b
  let M := {z | E x z ∧ w < 2 * (midClass E d k x z).ncard}
  change r < 2 * M.ncard
  have fin : M.Finite := (g.fin base x).subset fun _ h => h.1
  have sub (z) (hz : E x z) (big : w < 2 * (midClass E d k x z).ncard) :
      midClass E d k x z ⊆ M := by
    intro u hu
    refine ⟨hu.1,?_⟩
    rwa [← class_eq t g.len hz hu.1 hu.2]
  have sy := sub y hy large
  rcases few with one | two
  · exact one.trans_lt (large.trans_le (Nat.mul_le_mul_left _ (Set.ncard_le_ncard sy fin)))
  have lt : (midClass E d l x y).ncard < (row E x).ncard := by
    rw [g.width _ _ hy,g.deg]
    have := g.nonzero
    omega
  obtain ⟨z,hz,out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard lt
    ((g.fin base x).subset class_sub)
  obtain ⟨f,hf,near⟩ := move x y x z hy hz
  have hfy : E x (f y) := hf ▸ (edgeOrbit_map f a b x y).mpr hy
  have eq : (midClass E d k x (f y)).ncard = (midClass E d k x y).ncard := by
    have h := class_map t f a b k x y
    rw [hf] at h
    exact h
  have far : ¬d y (f y) ≤ k := fun h =>
    out ⟨hz,(t.ultra (g.len hy) (g.len hz) (g.len hfy)).trans (max_le (h.trans kl) near)⟩
  have bound := add_bound fin sy (sub _ hfy (by rwa [eq])) (class_disj t g.len hy hfy far)
  rw [eq] at bound
  change w < 2 * (midClass E d k x y).ncard at large
  omega

-- Each directed row covers at least half the orbit row, even if the two coincide.
private theorem majority_all (base : Base G) (t : TreeDist G d) (bal : Balanced G)
    (e : G.Adj a b) (reg : Regular G (edgeOrbit G a b) r)
    (many : r < 2 * {z | edgeOrbit G a b x z ∧
      w < 2 * (midClass (edgeOrbit G a b) d k x z).ncard}.ncard)
    (h : edgeOrbit G a b u v) :
    w < 2 * (midClass (edgeOrbit G a b) d k u v).ncard := by
  let E := edgeOrbit G a b
  let M := {z | E x z ∧ w < 2 * (midClass E d k x z).ncard}
  let A := row (arc G a b) x
  let B := row (arc G b a) x
  have eq : row E x = A ∪ B := Set.ext fun z =>
    or_congr Iff.rfl (arc_rev G a b z x).symm
  have le := Set.ncard_union_le A B
  rw [← eq,reg.deg] at le
  have same : A.ncard = B.ncard := bal a b e x
  have hit (S : Set ℕ) (sub : S ⊆ row E x) (size : r ≤ 2 * S.ncard) :
      ∃ z ∈ S, z ∈ M := by
    by_contra hn
    have dis : Disjoint S M := Set.disjoint_left.mpr fun z hz hm => hn ⟨z,hz,hm⟩
    have bound := add_bound (reg.fin base x) sub (fun _ hm => hm.1) dis
    rw [reg.deg] at bound
    change r < 2 * M.ncard at many
    omega
  obtain ⟨z,hz,f,hf,hzv⟩ : ∃ z ∈ M, ∃ f : G ≃g G, f x = u ∧ f z = v := by
    rcases h with h | h
    · obtain ⟨z,ha,hm⟩ := hit A (by rw [eq]; exact Set.subset_union_left) (by omega)
      exact ⟨z,hm,align ha h⟩
    · obtain ⟨z,hb,hm⟩ := hit B (by rw [eq]; exact Set.subset_union_right) (by omega)
      exact ⟨z,hm,align hb ((arc_rev G a b v u).mpr h)⟩
  rw [← hf,← hzv,class_map t]
  exact hz.2

private theorem majority_tight (base : Base G) (t : TreeDist G d)
    (g : Layer G R d l r w) (kl : k < l)
    (all : ∀ x y, R x y → w < 2 * (midClass R d k x y).ncard) :
    Tight R d l := by
  intro x y z hy hz near
  by_contra hn
  have dis := class_disj t g.len hy hz (k := k) fun h => hn (h.trans_lt kl)
  have fin : (midClass R d l x y).Finite := (g.fin base x).subset class_sub
  have sub : midClass R d k x z ⊆ midClass R d l x y := by
    rw [class_eq t g.len hy hz near]
    exact refine_sub kl.le
  have bound := add_bound fin (refine_sub kl.le) sub dis
  rw [g.width _ _ hy] at bound
  have := all x y hy
  have := all x z hz
  omega

theorem classify : ClassifyLaw := by
  intro G d base t bal a b e pos
  by_cases mix : ∃ x y z, arc G a b x y ∧ arc G a b z x ∧ d y z ≤ d a b
  · right
    let R := edgeOrbit G a b
    let l := d a b
    obtain ⟨r,reg⟩ := orbit_regular base e
    have len : ∀ ⦃x y⦄, R x y → d x y = l := fun _ _ h => orbit_len t h
    have move (i j u v) (h : R i j) (h' : R u v) := transport t mix h h'
    let w := (midClass R d l a b).ncard
    have hab : R a b := .inl ⟨Iso.refl,rfl,rfl⟩
    have width (x y) (hy : R x y) : (midClass R d l x y).ncard = w := by
      obtain ⟨f,rfl,near⟩ := move a b x y hab hy
      rw [← class_eq t len ((edgeOrbit_map f a b a b).mpr hab) hy near,class_map t]
    have pw : 0 < w := (Set.ncard_pos ((reg.fin base a).subset class_sub)).mpr
      ⟨b,hab,by rw [t.self]; exact Nat.zero_le _⟩
    have g : Layer G R d l r w := ⟨reg,len,width,pw⟩
    refine ⟨r,w,g,?_⟩
    by_cases large : 3 * w ≤ r
    · refine .inl ⟨by omega,?_⟩
      intro x y hy
      have sub : {z | R x z ∧ d y z < l} ⊆ midClass R d l x y :=
        fun _ h => ⟨h.1,h.2.le⟩
      have h := Set.ncard_le_ncard sub ((reg.fin base x).subset class_sub)
      rw [width _ _ hy] at h
      exact (Nat.mul_le_mul_left 2 h).trans (by omega)
    have few := few_classes base t g (by omega)
    by_cases thin : Thin R d l w
    · rcases few with one | two
      · exact .inr (.inr ⟨one,one.symm ▸ thin⟩)
      · have eq : r - w = w := by omega
        exact .inl ⟨by omega,by rw [eq]; exact thin⟩
    refine .inr (.inl ⟨few,?_⟩)
    unfold Thin at thin
    push Not at thin
    obtain ⟨x,y,hy,big⟩ := thin
    have eq : {z | R x z ∧ d y z < l} = midClass R d (l-1) x y := by
      change 0 < l at pos
      exact Set.ext fun z => and_congr Iff.rfl (show d y z < l ↔ d y z ≤ l-1 by omega)
    rw [eq] at big
    have many := majority_row base t g few move (Nat.sub_le l 1) hy big
    exact majority_tight base t g (Nat.sub_lt pos Nat.one_pos)
      (fun _ _ h => majority_all base t bal e reg many h)
  · exact .inl (unmixed base t bal e mix)

end Dre.Classify
end

section
namespace Dre.Tight

open Function SimpleGraph

variable {G : SimpleGraph ℕ} {d : ℕ → ℕ → ℕ} {R : Rel} {l r w : ℕ}

private abbrev Port (R : Rel) (d : ℕ → ℕ → ℕ) (l : ℕ) :=
  {p : ℕ × Set ℕ // ∃ y, R p.1 y ∧ p.2 = cloud R d l p.1 y}

private def linked (p q : Port R d l) : Prop :=
  q.val.1 ∈ p.val.2 ∧ p.val.1 ∈ q.val.2

private theorem portInfo (t : TreeDist G d) (L : Layer G R d l r w)
    (p : Port R d l) {y : ℕ} (hy : y ∈ p.val.2) :
    R p.val.1 y ∧ p.val.2 = cloud R d l p.val.1 y := by
  obtain ⟨z,hz,e⟩ := p.property
  rw [e] at hy ⊢
  refine ⟨hy.1, ?_⟩
  ext u
  constructor
  · intro hu
    exact ⟨hu.1, (t.ultra (L.len hy.1) (L.len hu.1) (L.len hz)).trans
      (max_le (by rw [t.sym]; exact hy.2) hu.2)⟩
  · intro hu
    exact ⟨hu.1, (t.ultra (L.len hz) (L.len hu.1) (L.len hy.1)).trans
      (max_le hy.2 hu.2)⟩

-- Project the neighbors to their first coordinates, retaining the reverse cloud.
private theorem portDegree (t : TreeDist G d) (L : Layer G R d l r w)
    (p : Port R d l) : (row linked p).Finite ∧ (row linked p).ncard = w := by
  let f (y : ℕ) := (y, cloud R d l y p.val.1)
  have inj : Injective f := fun _ _ h => congrArg Prod.fst h
  have e : Subtype.val '' row linked p = f '' p.val.2 := by
    ext a
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.val.1, hq.1, Prod.ext rfl (portInfo t L q hq.2).2.symm⟩
    · rintro ⟨y,hy,rfl⟩
      have h := L.sym (portInfo t L p hy).1
      exact ⟨⟨f y,p.val.1,h,rfl⟩, ⟨hy,h,by simp [t.self]⟩, rfl⟩
  have card : (row linked p).ncard = w := by
    obtain ⟨y,hy,ey⟩ := p.property
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, e,
      Set.ncard_image_of_injective _ inj, ey, L.width _ _ hy]
  exact ⟨Set.finite_of_ncard_pos (card.symm ▸ L.nonzero), card⟩

private def earlier (d : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ i, d i x < d i y ∧ ∀ j < i, d j x = d j y

private theorem earlier_flip {x y : ℕ} (h : ∃ i, d i x ≠ d i y) :
    earlier d x y ↔ ¬earlier d y x := by
  constructor
  · rintro ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
    rcases lt_trichotomy i j with a | rfl | a
    · exact hi.ne (ej i a).symm
    · exact hi.not_ge hj.le
    · exact hj.ne (ei j a).symm
  · intro hn
    have eq (j) (hj : j < Nat.find h) : d j x = d j y :=
      not_ne_iff.mp (Nat.find_min h hj)
    rcases lt_or_gt_of_ne (Nat.find_spec h) with a | a
    · exact ⟨_,a,eq⟩
    · exact (hn ⟨_,a,fun j hj => (eq j hj).symm⟩).elim

-- Changing the representative preserves ties as well as strict comparisons.
private theorem portColor (t : TreeDist G d) (L : Layer G R d l r w)
    (tightR : Tight R d l) (p : Port R d l) {y : ℕ} (hy : y ∈ p.val.2) :
    (∃ z ∈ p.val.2, earlier d p.val.1 z) ↔ earlier d p.val.1 y := by
  refine ⟨?_,fun h => ⟨y,hy,h⟩⟩
  rintro ⟨z,hz,i,hi,ei⟩
  obtain ⟨ry,e⟩ := portInfo t L p hy
  rw [e] at hz
  have near := tightR _ _ _ ry hz.1 hz.2
  have cmp (j) : (d j p.val.1 < d j z → d j p.val.1 < d j y) ∧
      (d j p.val.1 = d j z → d j p.val.1 = d j y) := by
    have a := t.four j y p.val.1 z
    have b := t.four j z p.val.1 y
    rw [t.sym y p.val.1, L.len ry, L.len hz.1] at a
    rw [t.sym z p.val.1, t.sym z y, L.len ry, L.len hz.1] at b
    omega
  exact ⟨i,(cmp i).1 hi,fun j hj => (cmp j).2 (ei j hj)⟩

private theorem matchPorts (t : TreeDist G d) (hl : 0 < l)
    (L : Layer G R d l r w) (tightR : Tight R d l) :
    ∃ m : Port R d l → Port R d l, Involutive m ∧ ∀ p, linked p (m p) := by
  have sym (p q : Port R d l) (h : linked p q) : linked q p := h.symm
  obtain ⟨f,hf⟩ := hallPerm linked L.nonzero (portDegree t L) (by
    intro q
    have e : {p | linked p q} = row linked q :=
      Set.ext fun p => ⟨sym p q,sym q p⟩
    rw [e]
    exact portDegree t L q)
  apply pairColor linked sym (fun p => ∃ y ∈ p.val.2, earlier d p.val.1 y) _ f hf
  intro p q h
  rw [portColor t L tightR p h.1, portColor t L tightR q h.2]
  apply earlier_flip
  exact ⟨p.val.1, by rw [t.self, L.len (portInfo t L p h.1).1]; exact hl.ne⟩

-- Matched edges select a disjoint cover of each row by clouds of size w.
private theorem selectEdges (b : Base G) (t : TreeDist G d) (hl : 0 < l)
    (L : Layer G R d l r w) (tightR : Tight R d l) :
    ∃ S : Rel, (∀ ⦃x y⦄, S x y → S y x) ∧ (∀ ⦃x y⦄, S x y → R x y) ∧
      (∀ x, (row S x).PairwiseDisjoint (cloud R d l x)) ∧
      ∀ x, r = (row S x).ncard * w := by
  obtain ⟨m,inv,hm⟩ := matchPorts t hl L tightR
  let S : Rel := fun x y => ∃ p, p.val.1 = x ∧ (m p).val.1 = y
  have sub : ∀ ⦃x y⦄, S x y → R x y := by
    rintro _ _ ⟨p,rfl,rfl⟩
    exact (portInfo t L p (hm p).1).1
  have sep (x) : (row S x).PairwiseDisjoint (cloud R d l x) := by
    rintro _ ⟨p,rfl,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro u hu hv
    rw [← (portInfo t L p (hm p).1).2] at hu
    rw [← hq, ← (portInfo t L q (hm q).1).2] at hv
    have e : p = q := by
      apply Subtype.ext
      exact Prod.ext hq.symm (by
        rw [(portInfo t L p hu).2, (portInfo t L q hv).2, hq])
    exact ne (by rw [e])
  refine ⟨S, ?_, sub, sep, ?_⟩
  · rintro _ _ ⟨p,rfl,rfl⟩
    exact ⟨m p,rfl,by rw [inv p]⟩
  intro x
  have fin := L.toRegular.fin b x
  have fs : (row S x).Finite := fin.subset fun _ h => sub h
  have cover : (⋃ y ∈ row S x, cloud R d l x y) = row R x := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ _ h => h.1) ?_
    intro y hy
    let p : Port R d l := ⟨(x,cloud R d l x y),y,hy,rfl⟩
    have h : (m p).val.1 ∈ cloud R d l x y := (hm p).1
    exact Set.mem_iUnion₂.mpr ⟨_,⟨p,rfl,rfl⟩,hy,by rw [t.sym]; exact h.2⟩
  calc
    r = (⋃ y ∈ row S x, cloud R d l x y).ncard := by rw [cover,L.deg]
    _ = ∑ᶠ y ∈ row S x, (cloud R d l x y).ncard :=
      fs.ncard_biUnion (fun _ _ => fin.subset fun _ h => h.1) (sep x)
    _ = ∑ᶠ _ ∈ row S x, w := finsum_mem_congr rfl fun y hy => L.width x y (sub hy)
    _ = (row S x).ncard * w := by
      simp [finsum_mem_eq_finite_toFinset_sum _ fs, Set.ncard_eq_toFinset_card _ fs]

theorem tight : TightLaw := by
  intro G d R l r w b t hseal hl L tightR
  obtain ⟨S,sym,sub,sep,count⟩ := selectEdges b t hl L tightR
  have deg {k : ℕ} (h : r = k * w) (x) : (row S x).ncard = k :=
    mul_right_cancel₀ L.nonzero.ne' ((count x).symm.trans h)
  constructor
  · intro h
    choose m hm using fun x => Set.ncard_eq_one.mp (deg (k := 1) (by simpa using h) x)
    have edge (x) : S x (m x) := show m x ∈ row S x by rw [hm]; exact Set.mem_singleton _
    refine ⟨m, ?_, fun x => sub (edge x)⟩
    intro x
    have hx : x ∈ row S (m x) := sym (edge x)
    rw [hm] at hx
    exact (Set.mem_singleton_iff.mp hx).symm
  · intro h
    apply hseal S ⟨sym,fun _ _ e => L.adj (sub e),by decide,deg h⟩
    intro U hU
    obtain ⟨x,hx,top⟩ := U.exists_max_image (d 0) hU
    obtain ⟨y,z,ne,e⟩ := Set.ncard_eq_two.mp (deg h x)
    have hy : y ∈ row S x := by simp [e]
    have hz : z ∈ row S x := by simp [e]
    refine ⟨x,hx,?_⟩
    by_cases inside : y ∈ U
    · refine ⟨z,hz,fun hzU => ?_⟩
      have a := t.four 0 x y z
      rw [L.len (sub hy), L.len (sub hz)] at a
      have dy := top y inside
      have dz := top z hzU
      exact Set.disjoint_left.mp (sep x hy hz ne)
        (show z ∈ cloud R d l x y from ⟨sub hz,by omega⟩) ⟨sub hz,by simp [t.self]⟩
    · exact ⟨y,hy,inside⟩

end Dre.Tight
end

section
namespace Dre.Fill

open Function SimpleGraph

-- Cover all targets and all mandatory sources, leaving other sources optional.
private theorem coverBoth {α β : Type} (D : Set α) (f : D → β) (g : β → α)
    (hf : Injective f) (hg : Injective g) :
    ∃ h : β → α, Injective h ∧ D ⊆ Set.range h ∧
      ∀ c, h c = g c ∨ ∃ u : D, f u = c ∧ h c = u.val := by
  classical
  let F : Set D →o Set D :=
    { toFun := fun s => {u | ¬∃ c, c ∉ f '' s ∧ g c = u.val}
      monotone' := by
        intro s t hst u hu
        rintro ⟨c,hc,e⟩
        exact hu ⟨c,fun h => hc (Set.image_mono hst h),e⟩ }
  let E := F.lfp
  have fixed (u : D) : u ∈ E ↔ ¬∃ c, c ∉ f '' E ∧ g c = u.val :=
    Set.ext_iff.mp F.map_lfp.symm u
  have pick (c : β) : ∃ a : α, (c ∉ f '' E ∧ a = g c) ∨
      ∃ u ∈ E, f u = c ∧ a = u.val := by
    by_cases hc : c ∈ f '' E
    · obtain ⟨u,hu,rfl⟩ := hc
      exact ⟨_,Or.inr ⟨u,hu,rfl,rfl⟩⟩
    · exact ⟨_,Or.inl ⟨hc,rfl⟩⟩
  choose h useH using pick
  refine ⟨h,?_,?_,?_⟩
  · intro c d e
    rcases useH c with ⟨hc,ec⟩ | ⟨u,hu,fu,ec⟩ <;>
      rcases useH d with ⟨hd,ed⟩ | ⟨v,hv,fv,ed⟩ <;> rw [ec,ed] at e
    · exact hg e
    · exact ((fixed v).mp hv ⟨c,hc,e⟩).elim
    · exact ((fixed u).mp hu ⟨d,hd,e.symm⟩).elim
    · exact fu.symm.trans ((congrArg f (Subtype.ext e)).trans fv)
  · intro a ha
    let u : D := ⟨a,ha⟩
    by_cases hu : u ∈ E
    · refine ⟨f u,?_⟩
      rcases useH (f u) with ⟨hn,_⟩ | ⟨v,_,ev,eh⟩
      · exact (hn ⟨u,hu,rfl⟩).elim
      · exact eh.trans (congrArg Subtype.val (hf ev))
    · obtain ⟨c,hc,e⟩ := not_not.mp (mt (fixed u).mpr hu)
      refine ⟨c,?_⟩
      rcases useH c with ⟨_,eh⟩ | ⟨v,hv,ev,_⟩
      · exact eh.trans e
      · exact (hc ⟨v,hv,ev⟩).elim
  · intro c
    rcases useH c with ⟨_,e⟩ | ⟨u,_,e,hc⟩
    · exact Or.inl e
    · exact Or.inr ⟨u,e,hc⟩

variable {G : SimpleGraph ℕ} {R : Rel} {P : Set ℕ} {r : ℕ} {q : ℕ → ℕ}

-- False is the first slot of any vertex. True is reserved for a second demand.
private theorem assignSlots (b : Base G) (p : Panel G R r P) (q : ℕ → ℕ) :
    ∃ h : ↥(Pᶜ) → ℕ × Bool, Injective h ∧ (∀ c, R (h c).1 c.val) ∧
      (∀ x ∈ P, (x,false) ∈ Set.range h) ∧
      ∀ x, (x,true) ∈ Set.range h ↔ x ∈ P ∧ q x = 2 := by
  have fin := p.toRegular.fin b
  obtain ⟨s,hs,es⟩ := twoSlots R P p.pos
    (fun x _ => ⟨fin x,(p.deg x).ge⟩) (by
      intro y
      have eq : {x | x ∈ P ∧ R x y} = row R y ∩ P := by
        ext x
        exact ⟨fun h => ⟨p.sym h.2,h.1⟩,fun h => ⟨h.2,p.sym h.1⟩⟩
      rw [eq]
      exact ⟨(fin y).inter_of_left _,p.sparse y⟩)
  obtain ⟨π,step⟩ := hallPerm R p.pos (fun x => ⟨fin x,p.deg x⟩) (by
    intro y
    have eq : {x | R x y} = row R y :=
      Set.ext fun _ => ⟨fun h => p.sym h,fun h => p.sym h⟩
    rw [eq]
    exact ⟨fin y,p.deg y⟩)
  let D : Set (ℕ × Bool) := {u | u.1 ∈ P ∧ (u.2 = false ∨ q u.1 = 2)}
  let slot (u : D) : P × Bool := (⟨u.val.1,u.prop.1⟩,u.val.2)
  let f (u : D) : ↥(Pᶜ) :=
    ⟨s (slot u),p.independent _ _ (es (slot u)) u.prop.1⟩
  let g (c : ↥(Pᶜ)) := (π c.val,false)
  have hf : Injective f := by
    intro u v e
    have eq : slot u = slot v := hs (congrArg Subtype.val e)
    exact Subtype.ext (congrArg (fun t : P × Bool => (t.1.val,t.2)) eq)
  have hg : Injective g := fun _ _ e => Subtype.ext (π.injective (congrArg Prod.fst e))
  obtain ⟨h,hi,cover,how⟩ := coverBoth D f g hf hg
  refine ⟨h,hi,?_,fun x hx => cover ⟨hx,Or.inl rfl⟩,?_⟩
  · intro c
    rcases how c with e | ⟨u,rfl,e⟩
    · rw [e]
      exact p.sym (step c.val)
    · rw [e]
      exact es (slot u)
  · intro x
    refine ⟨?_,fun hx => cover ⟨hx.1,Or.inr hx.2⟩⟩
    rintro ⟨c,hc⟩
    have hd : (x,true) ∈ D := by
      rw [← hc]
      rcases how c with e | ⟨u,_,e⟩
      · have bad : false = true := congrArg Prod.snd (e.symm.trans hc)
        contradiction
      · rw [e]
        exact u.prop
    exact ⟨hd.1,hd.2.resolve_left (by simp)⟩

private structure Arrows (R : Rel) (P : Set ℕ) (q : ℕ → ℕ) (A : Rel) : Prop where
  sub : ∀ ⦃x y⦄, A x y → R x y
  target : ∀ ⦃x y⦄, A x y → y ∉ P
  pred : ∀ y ∉ P, ∃ x, A x y
  uniquePred : ∀ ⦃x y z⦄, A x z → A y z → x = y
  uniqueSucc : ∀ ⦃x y z⦄, x ∉ P → A x y → A x z → y = z
  demand : ∀ x ∈ P, (row A x).ncard = q x

private theorem drawArrows (b : Base G) (p : Panel G R r P)
    (hq : ∀ x ∈ P, q x = 1 ∨ q x = 2) : ∃ A, Arrows R P q A := by
  obtain ⟨h,hi,edge,first,second⟩ := assignSlots b p q
  let A : Rel := fun x y => ∃ c : ↥(Pᶜ), c.val = y ∧ (h c).1 = x
  have onlyFirst {x : ℕ} (no : ¬(x ∈ P ∧ q x = 2)) (c : ↥(Pᶜ)) (e : (h c).1 = x) :
      h c = (x,false) := by
    apply Prod.ext e
    cases hb : (h c).2 with
    | false => rfl
    | true => exact (no ((second x).mp ⟨c,Prod.ext e hb⟩)).elim
  refine ⟨A,?_,?_,fun y hy => ⟨_,⟨y,hy⟩,rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨c,rfl,rfl⟩
    exact edge c
  · rintro _ _ ⟨c,rfl,_⟩
    exact c.prop
  · rintro _ _ _ ⟨c,rfl,rfl⟩ ⟨d,ed,rfl⟩
    rw [show d = c from Subtype.ext ed]
  · rintro x _ _ hx ⟨c,rfl,ec⟩ ⟨d,rfl,ed⟩
    have eq := onlyFirst (x := x) (fun h => hx h.1)
    exact congrArg Subtype.val (hi ((eq c ec).trans (eq d ed).symm))
  · intro x hx
    obtain ⟨c,hc⟩ := first x hx
    have ac : A x c.val := ⟨c,rfl,congrArg Prod.fst hc⟩
    rcases hq x hx with one | two
    · rw [one]
      refine Set.ncard_eq_one.mpr ⟨c.val,Set.eq_singleton_iff_unique_mem.mpr ⟨ac,?_⟩⟩
      rintro _ ⟨d,rfl,ed⟩
      exact congrArg Subtype.val (hi ((onlyFirst (fun h => by omega) d ed).trans hc.symm))
    · obtain ⟨d,hd⟩ := (second x).mpr ⟨hx,two⟩
      have ne : c.val ≠ d.val := by
        intro e
        rw [show c = d from Subtype.ext e,hd] at hc
        have bad : true = false := congrArg Prod.snd hc
        contradiction
      rw [two]
      refine Set.ncard_eq_two.mpr ⟨c.val,d.val,ne,?_⟩
      ext y
      constructor
      · rintro ⟨z,rfl,ez⟩
        cases hb : (h z).2 with
        | false =>
          have e : h z = (x,false) := Prod.ext ez hb
          exact Or.inl (congrArg Subtype.val (hi (e.trans hc.symm)))
        | true =>
          have e : h z = (x,true) := Prod.ext ez hb
          exact Or.inr (congrArg Subtype.val (hi (e.trans hd.symm)))
      · rintro (rfl | hmem)
        · exact ac
        · rw [Set.mem_singleton_iff] at hmem
          subst y
          exact ⟨d,rfl,congrArg Prod.fst hd⟩

private theorem prune {A : Rel} (p : Panel G R r P) (a : Arrows R P q A) :
    ∃ S, Filling R P q S := by
  -- Test all four reasons to keep an arrow on the original relation.
  let K : Rel := fun x y => A x y ∧ (x ∈ P ∨ (∃ z, A z x ∧ z ∉ P ∧ x < z) ∨
    x < y ∨ ¬∃ z, A y z)
  let S : Rel := fun x y => K x y ∨ K y x
  have live (x) (hx : x ∉ P) : (row S x).Nonempty := by
    obtain ⟨y,hy⟩ := a.pred x hx
    by_cases keep : K y x
    · exact ⟨y,Or.inr keep⟩
    have ny : y ∉ P := fun h => keep ⟨hy,Or.inl h⟩
    have lt : x < y := lt_of_le_of_ne
      (le_of_not_gt fun h => keep ⟨hy,Or.inr (Or.inr (Or.inl h))⟩)
      (p.adj (a.sub hy)).ne.symm
    have out : ∃ z, A x z := by
      by_contra hn
      exact keep ⟨hy,Or.inr (Or.inr (Or.inr hn))⟩
    obtain ⟨z,hz⟩ := out
    exact ⟨z,Or.inl ⟨hz,Or.inr (Or.inl ⟨y,hy,ny,lt⟩)⟩⟩
  -- Degree two forces both arrows to survive, even after forgetting orientation.
  have degree (x) (hx : x ∉ P) : (row S x).ncard = 1 ∨
      (row S x).ncard = 2 ∧ (row K x).Nonempty ∧ {y | K y x}.Nonempty := by
    have hi : {y | K y x}.Subsingleton := fun _ hy _ hz => a.uniquePred hy.1 hz.1
    have ho : (row K x).Subsingleton := fun _ hy _ hz => a.uniqueSucc hx hy.1 hz.1
    have i := (Set.ncard_le_one_iff hi.finite).mpr (fun h k => hi h k)
    have o := (Set.ncard_le_one_iff ho.finite).mpr (fun h k => ho h k)
    have pos : 0 < (row S x).ncard :=
      (Set.ncard_pos (ho.finite.union hi.finite)).mpr (live x hx)
    have le : (row S x).ncard ≤ (row K x).ncard + {y | K y x}.ncard :=
      Set.ncard_union_le (row K x) {y | K y x}
    rw [← Set.ncard_pos ho.finite,← Set.ncard_pos hi.finite]
    omega
  refine ⟨S,fun _ _ h => Or.symm h,?_,?_,?_,?_⟩
  · intro x y h
    exact h.elim (fun k => a.sub k.1) (fun k => p.sym (a.sub k.1))
  · intro x hx
    have eq : row S x = row A x := by
      ext y
      exact ⟨fun h => h.elim (fun k => k.1) (fun k => (a.target k.1 hx).elim),
        fun h => Or.inl ⟨h,Or.inl hx⟩⟩
    rw [eq,a.demand x hx]
  · intro x hx
    exact (degree x hx).elim Or.inl (fun h => Or.inr h.1)
  · intro x hx two
    rcases degree x hx with one | ⟨_,⟨y,hy⟩,⟨w,hw⟩⟩
    · omega
    rcases hy.2 with hp | ⟨z,hz,nz,lt⟩ | lt | stop
    · exact (hx hp).elim
    · have e : z = w := a.uniquePred hz hw.1
      subst z
      exact ⟨w,Or.inr hw,nz,Or.inl lt⟩
    · exact ⟨y,Or.inl hy,a.target hy.1,Or.inl lt⟩
    · have ny := a.target hy.1
      refine ⟨y,Or.inl hy,ny,Or.inr ?_⟩
      rcases degree y ny with one | ⟨_,⟨z,hz⟩,_⟩
      · exact one
      · exact (stop ⟨z,hz.1⟩).elim

theorem fill : FillLaw := by
  intro G R r P b p q hq
  obtain ⟨A,a⟩ := drawArrows b p hq
  exact prune p a

end Dre.Fill
end

section
namespace Dre.Mix

open Function SimpleGraph Finset

-- Before stage n the table remembers degree-one rows at all heights below n.
private theorem levels (h : ℕ → ℕ) (F : (ℕ → Prop) → Rel) :
    ∃ a : ℕ → ℕ → Prop, ∀ x n, h x < n →
      (a n x ↔ (row (F (a (h x))) x).ncard = 1) := by
  let a : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun _ => False)
    (fun n b x => if h x = n then (row (F b) x).ncard = 1 else b x)
  have step (n x) : a (n+1) x = if h x = n then (row (F (a n)) x).ncard = 1
      else a n x := rfl
  refine ⟨a, ?_⟩
  intro x n hn
  change h x + 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base => rw [step, if_pos rfl]
  | succ n hn ih => rw [step, if_neg (Nat.ne_of_lt hn), ih]

variable {G : SimpleGraph ℕ} {R : Rel} {r : ℕ} {P : Set ℕ} {m h : ℕ → ℕ}

private theorem coordinated (fill : FillLaw) (b : Base G) (p : PrescribedSide G R r P)
    (inv : Involutive m) (flat : ∀ x y, R x y → h x = h y)
    (up : ∀ x ∉ P, m x ∈ P ∧ h x < h (m x)) :
    ∃ q S, Filling R P q S ∧
      (∀ x, (row S x).ncard = 1 ∨ (row S x).ncard = 2) ∧
      (∀ x, (row S x).ncard = 1 → (row S (m x)).ncard = 1) := by
  classical
  let q (a : ℕ → Prop) (x : ℕ) : ℕ := if m x ∈ P ∨ a (m x) then 1 else 2
  have valid (a x) : q a x = 1 ∨ q a x = 2 := by
    unfold q
    split <;> simp
  choose F spec using fun a => fill G R r P b p (q a) (fun x _ => valid a x)
  obtain ⟨a, fixed⟩ := levels h F
  let S : Rel := fun x => F (a (h x)) x
  have sub {x y} (e : S x y) : R x y := (spec (a (h x))).sub e
  -- Both ends of an S edge use the same full filling.
  have fs : Filling R P (fun x => q (a (h x)) x) S := by
    refine ⟨?_, fun _ _ e => sub e, fun x => (spec (a (h x))).prescribed x,
      fun x => (spec (a (h x))).rest x, ?_⟩
    · intro x y e
      change F (a (h y)) y x
      rw [← flat x y (sub e)]
      exact (spec (a (h x))).sym e
    · intro x hx hx2
      obtain ⟨y, e, hy, step⟩ := (spec (a (h x))).escape x hx hx2
      refine ⟨y, e, hy, ?_⟩
      change x < y ∨ (row (F (a (h y))) y).ncard = 1
      rw [← flat x y (sub e)]
      exact step
  have port (x) (hx : x ∈ P) :
      (row S x).ncard = 1 ↔ m x ∈ P ∨ (row S (m x)).ncard = 1 := by
    rw [fs.prescribed x hx]
    by_cases hy : m x ∈ P
    · simp [q, hy]
    · have lt := (up _ hy).2
      rw [inv x] at lt
      simp [q, hy, fixed _ _ lt, S, row]
  refine ⟨_, S, fs, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ P
    · rw [fs.prescribed x hx]
      exact valid _ _
    · exact fs.rest x hx
  · intro x one
    by_cases hy : m x ∈ P
    · apply (port _ hy).mpr
      rw [inv x]
      exact Or.inr one
    · have hx := (up _ hy).1
      rw [inv x] at hx
      exact ((port _ hx).mp one).resolve_left hy

theorem mix (fill : FillLaw) : MixLaw := by
  classical
  intro G R r P b hs p m inv adj outside h flat up
  obtain ⟨q, S, fs, deg, agree⟩ := coordinated fill b p inv flat up
  let T : Rel := fun x y => S x y ∨ (row S x).ncard = 1 ∧ y = m x
  apply hs T
  · refine ⟨?_, ?_, by decide, ?_⟩
    · rintro x y (e | ⟨one, rfl⟩)
      · exact Or.inl (fs.sym e)
      · exact Or.inr ⟨agree x one, (inv x).symm⟩
    · rintro x y (e | ⟨_, rfl⟩)
      · exact p.adj (fs.sub e)
      · exact adj x
    · intro x
      rcases deg x with one | two
      · have fresh : m x ∉ row S x := fun e => outside x (fs.sub e)
        have eq : row T x = insert (m x) (row S x) := by
          ext y
          change (S x y ∨ (row S x).ncard = 1 ∧ y = m x) ↔ y = m x ∨ S x y
          rw [one, and_iff_right rfl, or_comm]
        rw [eq, Set.ncard_insert_of_notMem fresh (Set.finite_of_ncard_pos (by omega)), one]
      · have eq : row T x = row S x := by
          ext y
          change (S x y ∨ (row S x).ncard = 1 ∧ y = m x) ↔ S x y
          simp [two]
        rw [eq, two]
  · intro U ne
    by_contra no
    have closed (x) (hx : x ∈ U) (y) (e : T x y) : y ∈ U := by
      by_contra hy
      exact no ⟨x, hx, y, e, hy⟩
    obtain ⟨z, hz, top⟩ := U.exists_max_image h ne
    -- A closed set must have a vertex outside P at its greatest height.
    let V := U.filter fun x => x ∉ P ∧ h x = h z
    have nonempty : V.Nonempty := by
      by_cases hp : z ∈ P
      · obtain ⟨y, e⟩ := Set.nonempty_of_ncard_ne_zero
          (show (row S z).ncard ≠ 0 by have := deg z; omega)
        exact ⟨y, mem_filter.mpr ⟨closed z hz y (Or.inl e), p.independent z y (fs.sub e) hp,
          (flat z y (fs.sub e)).symm⟩⟩
      · exact ⟨z, mem_filter.mpr ⟨hz, hp, rfl⟩⟩
    have two (x) (hx : x ∈ V) : (row S x).ncard = 2 := by
      obtain ⟨hu, hp, he⟩ := mem_filter.mp hx
      refine (deg x).resolve_left fun one => ?_
      have le := top _ (closed x hu (m x) (Or.inr ⟨one, rfl⟩))
      rw [← he] at le
      exact (up x hp).2.not_ge le
    obtain ⟨x, hx, largest⟩ := V.exists_max_image id nonempty
    obtain ⟨hu, hp, he⟩ := mem_filter.mp hx
    obtain ⟨y, e, hy, step⟩ := fs.escape x hp (two x hx)
    have hv : y ∈ V := mem_filter.mpr ⟨closed x hu y (Or.inl e), hy,
      (flat x y (fs.sub e)).symm.trans he⟩
    rcases step with lt | one
    · exact lt.not_ge (largest y hv)
    · rw [two y hv] at one
      contradiction

end Dre.Mix
end

section
namespace Dre
open Function SimpleGraph

-- H2 from PARENT.lean, with only the declaration name changed.
def Target : Prop := ∀ G : SimpleGraph ℕ, G.Connected →
  (∀ x, (G.neighborSet x).Finite) → (∀ x y, ∃ f : G ≃g G, f x = y) →
  (∃ e f g : G.end, e ≠ f ∧ e ≠ g ∧ f ≠ g) →
  (∀ π : ℕ → ℕ, Surjective π →
    (∀ a b, ∃ f : G.map π ≃g G.map π, f a = b) →
    (∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u)) → Injective π) →
  ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x

private def up (d : ℕ → ℕ → ℕ) (R : Rel) (x y : ℕ) := R x y ∧ d 0 x < d 0 y

private structure Side (G : SimpleGraph ℕ) (R : Rel) (d : ℕ → ℕ → ℕ) (l r : ℕ) : Prop
    extends Regular G R r where
  poslen : 0 < l
  len : ∀ ⦃x y⦄, R x y → d x y = l
  close : ∀ x y z, R x y → R x z → d y z ≤ l

variable {G : SimpleGraph ℕ} {d : ℕ → ℕ → ℕ} {R T : Rel} {l r j s : ℕ}

private theorem incoming (b : Base G) (t : TreeDist G d) (g : Regular G R r)
    (len : ∀ ⦃x y⦄, R x y → d x y = l) {k : ℕ} (thin : Thin R d l k) (y : ℕ) :
    2 * {x | up d R x y}.ncard ≤ k := by
  by_cases he : ∃ a, up d R a y
  · obtain ⟨a,ha,ha'⟩ := he
    apply le_trans _ (thin y a (g.sym ha))
    apply Nat.mul_le_mul_left
    refine Set.ncard_le_ncard ?_ ((g.fin b y).subset fun _ h => h.1)
    rintro x ⟨hx,hx'⟩
    refine ⟨g.sym hx,?_⟩
    have f := t.four 0 y a x
    rw [len (g.sym ha), len (g.sym hx)] at f
    omega
  · have e : {x | up d R x y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x,hx⟩
    simp [e]

private theorem reduceOrbit (b : Base G) (t : TreeDist G d) (bal : Balanced G)
    (finish : Seal G) (rise : Rise G) (cl : ClassifyLaw) (ti : TightLaw)
    {a v : ℕ} (e : G.Adj a v) (p : 0 < d a v) :
    Factor G ∨ ∃ r, Side G (edgeOrbit G a v) d (d a v) r ∧
      (Paired (edgeOrbit G a v) ∨ Thin (edgeOrbit G a v) d (d a v) r) := by
  let A := edgeOrbit G a v
  rcases cl G d b t bal a v e p with done | ⟨r,w,g,cases⟩
  · exact .inl done
  have one (hw : r = w) : Side G A d (d a v) r := by
    refine ⟨g.toRegular,p,g.len,?_⟩
    intro x y z hy hz
    have sub : midClass A d (d a v) x y ⊆ row A x := fun _ h => h.1
    have eq := Set.eq_of_subset_of_ncard_le sub
      ((g.deg x).trans (hw.trans (g.width x y hy).symm)).le (g.fin b x)
    exact (show z ∈ midClass A d (d a v) x y from eq.symm ▸ hz).2
  rcases cases with ⟨hw,thin⟩ | ⟨hw,tight⟩ | ⟨hw,thin⟩
  · left
    refine rise (up d A) (fun _ _ => False) (d 0) (r-w) 1 (by omega) (by decide)
      (fun x y h => ?_) (fun x => Or.inl ?_) (incoming b t g.toRegular g.len thin)
      (by simp) (by simp)
    · obtain ⟨h,h'⟩ := h.resolve_right id
      exact ⟨g.adj h,h'⟩
    · by_cases hn : ∃ y, A x y ∧ d 0 y ≤ d 0 x
      · obtain ⟨y,hy,ly⟩ := hn
        have sub : row A x ⊆ row (up d A) x ∪ midClass A d (d a v) x y := by
          intro z hz
          by_cases lt : d 0 x < d 0 z
          · exact Or.inl ⟨hz,lt⟩
          · have f := t.four 0 x y z
            rw [g.len hz,g.len hy] at f
            exact Or.inr ⟨hz,by omega⟩
        have fin := g.fin b x
        have le := (Set.ncard_le_ncard sub
          ((fin.subset fun _ h => h.1).union (fin.subset fun _ h => h.1))).trans
            (Set.ncard_union_le _ _)
        have nr : (row A x).ncard = r := g.deg x
        have nw : (midClass A d (d a v) x y).ncard = w := g.width x y hy
        omega
      · have sub : row A x ⊆ row (up d A) x :=
          fun y hy => ⟨hy,lt_of_not_ge fun le => hn ⟨y,hy,le⟩⟩
        have h := Set.ncard_le_ncard sub ((g.fin b x).subset fun _ h => h.1)
        exact (Nat.sub_le r w).trans ((g.deg x).ge.trans h)
  · obtain ⟨h₁,h₂⟩ := ti G d A _ _ _ b t finish p g tight
    rcases hw with h | h
    · exact .inr ⟨r,one h,.inl (h₁ h)⟩
    · exact .inl (h₂ h)
  · exact .inr ⟨r,one hw,.inr thin⟩

private def Apart (d : ℕ → ℕ → ℕ) (R T : Rel) :=
  ∀ x y z, R x y → T x z → d 0 y ≤ d 0 x → d 0 x < d 0 z

private theorem spread (b : Base G) (t : TreeDist G d) {a y z : ℕ}
    (A : Side G (edgeOrbit G a y) d (d a y) r) (B : Side G (edgeOrbit G a z) d (d a z) s)
    (eq : d y z = d a y + d a z) :
    Apart d (edgeOrbit G a y) (edgeOrbit G a z) := by
  intro x u v hu hv small
  obtain ⟨f,rfl⟩ := b.tr a x
  have h₁ := A.close _ _ _ hu (.inl ⟨f,rfl,rfl⟩)
  have h₂ := B.close _ _ _ hv (.inl ⟨f,rfl,rfl⟩)
  have h₃ := (t.inv f y z).trans eq
  have f₁ := t.four (f y) (f z) (f a) u
  rw [t.sym (f y) (f a),t.sym (f z) (f a),t.inv f a y,t.inv f a z,A.len hu,
      t.sym (f y) u] at f₁
  have f₂ := t.four (f z) u (f a) v
  rw [t.sym (f z) (f a),t.inv f a z,B.len hv,t.sym (f z) v,t.sym u (f a), A.len hu] at f₂
  have f₃ := t.four 0 (f a) u v
  rw [A.len hu,B.len hv] at f₃
  have := A.poslen
  have := B.poslen
  omega

private theorem combineMixed (b : Base G) (t : TreeDist G d) (finish : Seal G) (mix : MixLaw)
    (A : Side G R d l r) (B : Side G T d j s) (apart : Apart d R T)
    (thin : Thin R d l r) (paired : Paired T) : Factor G := by
  let P := {x | ∀ y, R x y → d 0 x < d 0 y}
  obtain ⟨m,im,em⟩ := paired
  have sideP : PrescribedSide G R r P := by
    refine ⟨A.toRegular,fun x y e hx hy => (hx y e).not_ge (hy x (A.sym e)).le,?_⟩
    intro x
    have sub : row R x ∩ P ⊆ {y | up d R y x} :=
      fun y h => ⟨A.sym h.1,h.2 x (A.sym h.1)⟩
    exact (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard sub
      ((b.loc x).subset fun _ h => (A.adj h.1).symm))).trans
        (incoming b t A.toRegular A.len thin x)
  have dis (x) : ¬R x (m x) := by
    intro e
    have e' : T (m x) x := B.sym (em x)
    rcases le_total (d 0 (m x)) (d 0 x) with h | h
    · exact h.not_gt (apart x _ _ e (em x) h)
    · exact h.not_gt (apart _ _ _ (A.sym e) e' h)
  choose f hf using A.hit
  let h x := max (d 0 x) (d 0 (f x))
  have val (x y) (e : R x y) : h x = max (d 0 x) (d 0 y) := by
    have c := A.close _ _ _ (hf x) e
    have u := t.four 0 y x (f x)
    have v := t.four 0 (f x) x y
    rw [A.len (hf x),t.sym y (f x), t.sym y x,A.len e] at u
    rw [A.len e,t.sym (f x) x,A.len (hf x)] at v
    unfold h
    omega
  refine mix G R r P b finish sideP m im (fun x => B.adj (em x)) dis h
    (fun x y e => by rw [val x y e,val y x (A.sym e),max_comm]) ?_
  intro x hx
  have bad : ∃ y, R x y ∧ d 0 y ≤ d 0 x := by
    by_contra hn
    exact hx fun y e => lt_of_not_ge fun le => hn ⟨y,e,le⟩
  obtain ⟨y,e,le⟩ := bad
  have lt := apart x y _ e (em x) le
  constructor
  · intro z hz
    exact lt_of_not_ge fun h' => lt.asymm (apart _ _ _ hz (B.sym (em x)) h')
  · rw [val x y e,max_eq_left le]
    exact lt_of_lt_of_le lt (le_max_left _ _)

private theorem combine (b : Base G) (t : TreeDist G d) (finish : Seal G) (rise : Rise G)
    (mix : MixLaw) (A : Side G R d l r) (B : Side G T d j s)
    (ab : Apart d R T) (ba : Apart d T R)
    (a : Paired R ∨ Thin R d l r) (c : Paired T ∨ Thin T d j s) : Factor G := by
  rcases a with ⟨m,im,em⟩ | ha <;> rcases c with ⟨n,in',en⟩ | hc
  · let S x y := y = m x ∨ y = n x
    have esc (x) : d 0 x < d 0 (m x) ∨ d 0 x < d 0 (n x) :=
      or_iff_not_imp_left.mpr fun h => ab x _ _ (em x) (en x) (le_of_not_gt h)
    have ne (x) : m x ≠ n x := by
      intro e
      have e' : T (m x) x := e.symm ▸ B.sym (en x)
      have h : d 0 x < d 0 (m x) := by simpa [← e] using esc x
      exact h.asymm (ab _ _ _ (A.sym (em x)) e' h.le)
    refine finish S ⟨?_,?_,by decide,fun x => ?_⟩ ?_
    · rintro x y (rfl | rfl)
      · exact .inl (im x).symm
      · exact .inr (in' x).symm
    · rintro x y (rfl | rfl)
      · exact A.adj (em x)
      · exact B.adj (en x)
    · exact Set.ncard_pair (ne x)
    · intro U hU
      obtain ⟨x,hx,hmax⟩ := U.exists_max_image (d 0) hU
      rcases esc x with h | h
      · exact ⟨x,hx,_,.inl rfl,fun hy => h.not_ge (hmax _ hy)⟩
      · exact ⟨x,hx,_,.inr rfl,fun hy => h.not_ge (hmax _ hy)⟩
  · exact combineMixed b t finish mix B A ba hc ⟨m,im,em⟩
  · exact combineMixed b t finish mix A B ab ha ⟨n,in',en⟩
  · refine rise (up d R) (up d T) (d 0) r s A.pos B.pos ?_ ?_
      (incoming b t A.toRegular A.len ha) (incoming b t B.toRegular B.len hc) ?_
    · rintro x y (⟨e,h⟩ | ⟨e,h⟩)
      · exact ⟨A.adj e,h⟩
      · exact ⟨B.adj e,h⟩
    · intro x
      by_cases h : ∃ y, R x y ∧ d 0 y ≤ d 0 x
      · obtain ⟨y,hy,le⟩ := h
        right
        have eq : row (up d T) x = row T x :=
          Set.Subset.antisymm (fun _ hz => hz.1) fun z hz => ⟨hz,ab x y z hy hz le⟩
        rw [eq,B.deg]
      · left
        have eq : row (up d R) x = row R x :=
          Set.Subset.antisymm (fun _ hz => hz.1) fun y hy =>
            ⟨hy,lt_of_not_ge fun le => h ⟨y,hy,le⟩⟩
        rw [eq,A.deg]
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      exact k.asymm (ab z x y (A.sym e) (B.sym f) h.le)

/-- Two distinct ends suffice without the projection hypothesis, conditional on the laws. -/
theorem twoEnds (bonds : BondsLaw) (nest : NestLaw) (metric : MetricLaw) (move : MoveLaw)
    (flow : FlowLaw) (balance : BalanceLaw) (cl : ClassifyLaw) (ti : TightLaw)
    (mix : MixLaw) (G : SimpleGraph ℕ) (b : Base G) (ends : TwoEnds G) : Factor G := by
  obtain ⟨finish,rise⟩ := flow G b
  rcases balance G b finish with done | bal
  · exact done
  have mn := bonds G b ends
  obtain ⟨L,w⟩ := nest G mn
  obtain ⟨d,t,a,y,z,ey,ez,py,pz,e⟩ := move G b (metric G b mn L w)
  rcases reduceOrbit b t bal finish rise cl ti ey py with done | ⟨_,A,hA⟩
  · exact done
  rcases reduceOrbit b t bal finish rise cl ti ez pz with done | ⟨_,B,hB⟩
  · exact done
  exact combine b t finish rise mix A B (spread b t A B e)
    (spread b t B A (by rw [t.sym z y,e,add_comm])) hA hB

theorem target (bonds : BondsLaw) (nest : NestLaw) (metric : MetricLaw) (move : MoveLaw)
    (flow : FlowLaw) (balance : BalanceLaw) (cl : ClassifyLaw) (ti : TightLaw)
    (fill : FillLaw) (mix : FillLaw → MixLaw) : Target := by
  intro G conn loc tr ends _
  obtain ⟨e,f,_,ne,_,_⟩ := ends
  exact twoEnds bonds nest metric move flow balance cl ti (mix fill) G ⟨conn,loc,tr⟩ ⟨e,f,ne⟩

end Dre
end

/-- A connected, locally finite, vertex-transitive graph with at least three ends has a spanning family of disjoint
double rays, given as an adjacent permutation without finite cycles. -/
theorem OMA.solution : OMA.R_mo_440608_R1_H2_R2.H2 :=
  Dre.target Dre.Bonds.bonds Dre.Nest.nest Dre.Metric.metric Dre.Move.move Dre.Flow.flow Dre.Balance.balance
    Dre.Classify.classify Dre.Tight.tight Dre.Fill.fill Dre.Mix.mix
