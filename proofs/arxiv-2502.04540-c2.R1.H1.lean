import OMAReductions.R_arxiv_2502_04540_c2_R1
import Mathlib

/-!
# The weak cop number of a Cayley graph is 1 or infinite

If finitely many cops win the weak game of cops and robbers on the Cayley graph of a finitely
generated group, then one cop wins it. This is a known theorem of F. Lehner, On weak cop numbers of
transitive graphs, Discrete Math. 348 (2025), 114559. No priority is claimed. The question
about strong cop numbers, first asked by Lee, Martinez-Pedroza and Rodriguez-Quinche, is not touched.

The proof below is elementary and does not use the assumptions that the group is infinite and that the
graph is not a tree. A winning strategy of k cops bounds the hitting sets of brambles. Bounded hitting
sets, together with a bound on the diameter of small minimal separators, give a constant L such that every
walk with the same ends as a geodesic comes within L of each vertex of the geodesic. One cop then wins
with speed 2L + 1 and reach L + 1 by moving out along geodesics towards the robber.

CREDIT
Four lemmas on Cayley graphs and distance (left multiplication as an automorphism, connectedness, two on
isomorphisms and distance) are adapted from the merged reduction of this problem by para1lel. The rest of the
proof and Lean text is by GPT-6.3 Astra; plan, outline and assembly by Claude Opus 5.6.
-/

section
namespace Cop
open OMA.S_arxiv_2502_04540_c2

/-- A nonempty finite vertex set in which any two vertices are joined by a walk inside the set. -/
def Conn {V : Type} (Γ : SimpleGraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, ∃ p : Γ.Walk x y, ∀ v ∈ p.support, v ∈ A

/-- Two sets touch if they share a vertex or an edge joins them. -/
def Touch {V : Type} (Γ : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, x = y ∨ Γ.Adj x y

/-- A family, possibly infinite, of finite connected sets that touch pairwise. -/
def Bramble {V : Type} (Γ : SimpleGraph V) (F : Set (Finset V)) : Prop :=
  (∀ A ∈ F, Conn Γ A) ∧ ∀ A ∈ F, ∀ B ∈ F, Touch Γ A B

def Hits {V : Type} (T : Finset V) (F : Set (Finset V)) : Prop :=
  ∀ A ∈ F, ∃ x ∈ T, x ∈ A

/-- `F` misses `a` and `b` and meets every walk from `a` to `b`. -/
def Sep {V : Type} (Γ : SimpleGraph V) (a b : V) (F : Finset V) : Prop :=
  a ∉ F ∧ b ∉ F ∧ ∀ p : Γ.Walk a b, ∃ v ∈ p.support, v ∈ F

def MinSep {V : Type} (Γ : SimpleGraph V) (a b : V) (F : Finset V) : Prop :=
  Sep Γ a b F ∧ ∀ F' : Finset V, F' ⊂ F → ¬ Sep Γ a b F'

/-- Every bramble has a hitting set of at most `N` vertices. -/
def HitBound {V : Type} (Γ : SimpleGraph V) (N : ℕ) : Prop :=
  ∀ F : Set (Finset V), Bramble Γ F → ∃ T : Finset V, T.card ≤ N ∧ Hits T F

/-- Balls of each radius lie in finite sets of bounded size. -/
def UnifBall {V : Type} (Γ : SimpleGraph V) : Prop :=
  ∀ r : ℕ, ∃ b : ℕ, ∀ v : V, ∃ B : Finset V, B.card ≤ b ∧ ∀ w : V, Γ.dist v w ≤ r → w ∈ B

def Trans {V : Type} (Γ : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ e : Γ ≃g Γ, e x = y

/-- Minimal separators of at most `m` vertices have diameter at most `D`. -/
def SepBound {V : Type} (Γ : SimpleGraph V) (m D : ℕ) : Prop :=
  ∀ (a b : V) (F : Finset V), MinSep Γ a b F → F.card ≤ m →
    ∀ v ∈ F, ∀ w ∈ F, Γ.dist v w ≤ D

/-- Every walk with the same ends as a geodesic comes within `L` of every vertex of the geodesic. -/
def Bottle {V : Type} (Γ : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x y : V) (P : Γ.Walk x y), P.length = Γ.dist x y → ∀ z ∈ P.support,
    ∀ Q : Γ.Walk x y, ∃ q ∈ Q.support, Γ.dist z q ≤ L

/-- Lemma 1. -/
def FamilyLaw : Prop :=
  ∀ (V : Type) (F : Set (Finset V)) (m : ℕ), ∃ K : Finset (Finset V),
    (∀ A ∈ K, A ∈ F) ∧ ∀ T : Finset V, T.card ≤ m → Hits T (↑K : Set (Finset V)) → Hits T F

/-- Section 1. -/
def CayleyLaw : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
    (cayleyGraph S).Connected ∧ UnifBall (cayleyGraph S) ∧ Trans (cayleyGraph S)

/-- Lemma 2. -/
def BrambleLaw : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V) (o : V) (k c ρ : ℕ), Γ.Connected → UnifBall Γ →
    (∀ s R : ℕ, 0 < s → 0 < R → HasWinningStrategy Γ k o c s ρ R) → ∃ N : ℕ, HitBound Γ N

/-- Lemma 3. -/
def SeparatorLaw : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V), Γ.Connected → UnifBall Γ → Trans Γ →
    ∀ m : ℕ, ∃ D : ℕ, SepBound Γ m D

/-- Lemma 4. -/
def BottleneckLaw : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V) (N D : ℕ), Γ.Connected → HitBound Γ N → SepBound Γ N D →
    Bottle Γ (N * (2 * D + 1) + D)

/-- Lemma 5. -/
def PursuitLaw : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V) (o : V) (L : ℕ), Γ.Connected → Bottle Γ L →
    ∀ s R : ℕ, HasWinningStrategy Γ 1 o (2 * L + 1) s (L + 1) R

/-- The theorem. -/
def WeakLaw : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
        ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
          HasWinningStrategy (cayleyGraph S) k (1 : G) copSpeed robberSpeed reach R) →
    ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
      ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
        HasWinningStrategy (cayleyGraph S) 1 (1 : G) copSpeed robberSpeed reach R

theorem weakLaw (hC : CayleyLaw) (hB : BrambleLaw) (hS : SeparatorLaw) (hN : BottleneckLaw)
    (hP : PursuitLaw) : WeakLaw := by
  intro G _ S hG ⟨k, _, c, ρ, _, _, h⟩
  obtain ⟨h1, h2, h3⟩ := hC G S hG
  obtain ⟨N, hN'⟩ := hB G _ 1 k c ρ h1 h2 h
  obtain ⟨D, hD⟩ := hS G _ h1 h2 h3 N
  exact ⟨2 * (N * (2 * D + 1) + D) + 1, (N * (2 * D + 1) + D) + 1, by omega, by omega,
    fun s R _ _ => hP G _ 1 _ h1 (hN G _ N D h1 hN' hD) s R⟩

end Cop
end

section
namespace Cop.Sepa

open OMA.S_arxiv_2502_04540_c2 SimpleGraph

theorem familyLaw : FamilyLaw := by
  classical
  intro V F m
  induction m generalizing F with
  | zero =>
    by_cases h : F.Nonempty
    · obtain ⟨A, hA⟩ := h
      refine ⟨{A}, fun B hB => (Finset.mem_singleton.mp hB).symm ▸ hA, ?_⟩
      intro T hT hit
      obtain ⟨x, hx, _⟩ := hit A (Finset.mem_singleton_self A)
      exact False.elim ((Nat.not_lt_of_ge hT) (Finset.card_pos.mpr ⟨x, hx⟩))
    · exact ⟨∅, fun _ hA => (Finset.notMem_empty _ hA).elim,
        fun _ _ _ A hA => (h ⟨A, hA⟩).elim⟩
  | succ m ih =>
    by_cases h : F.Nonempty
    · obtain ⟨A, hA⟩ := h
      let R (a : V) := {B ∈ F | a ∉ B}
      choose K hsub hhit using fun a => ih (R a)
      refine ⟨insert A (A.biUnion K), ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hA
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hB
        exact (hsub a B ha).1
      intro T hT hit
      obtain ⟨a, ha, haA⟩ := hit A (Finset.mem_insert_self _ _)
      have small : (T.erase a).card ≤ m :=
        Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem ha).trans_le hT)
      have rest : Hits (T.erase a) (R a) := by
        apply hhit a _ small
        intro B hB
        obtain ⟨x, hx, hxB⟩ := hit B
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, haA, hB⟩))
        exact ⟨x, Finset.mem_erase.mpr ⟨fun e => (hsub a B hB).2 (e ▸ hxB), hx⟩, hxB⟩
      intro B hB
      by_cases haB : a ∈ B
      · exact ⟨a, ha, haB⟩
      obtain ⟨x, hx, hxB⟩ := rest B ⟨hB, haB⟩
      exact ⟨x, (Finset.mem_erase.mp hx).2, hxB⟩
    · exact ⟨∅, fun _ hA => (Finset.notMem_empty _ hA).elim,
        fun _ _ _ A hA => (h ⟨A, hA⟩).elim⟩

variable {V : Type} {Γ : SimpleGraph V}

-- Connected case of para1lel's distance argument in PARENT.lean.
private theorem dist_iso (hc : Γ.Connected) (e : Γ ≃g Γ) (x y : V) :
    Γ.dist (e x) (e y) = Γ.dist x y := by
  have leDist (f : Γ ≃g Γ) (a b : V) : Γ.dist (f a) (f b) ≤ Γ.dist a b := by
    obtain ⟨p, hp⟩ := (hc a b).exists_walk_length_eq_dist
    rw [← hp, ← Walk.length_map (f := f.toHom) p]
    exact Γ.dist_le (p.map f.toHom)
  apply le_antisymm (leDist e x y)
  have h := leDist e.symm (e x) (e y)
  rwa [e.symm_apply_apply, e.symm_apply_apply] at h

section Cayley
variable {G : Type} [Group G] (S : Finset G)

-- Adapted from para1lel's cayleyLeftMulIso and cayleyGraph_connected.
private def cayleyLeftMulIso (g : G) : cayleyGraph S ≃g cayleyGraph S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    change (g * x ≠ g * y ∧ ((g * x)⁻¹ * (g * y) ∈ S ∨ (g * y)⁻¹ * (g * x) ∈ S)) ↔
      (x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S))
    simp only [ne_eq, mul_left_cancel_iff, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private theorem cayleyGraph_connected (hS : Subgroup.closure (S : Set G) = ⊤) :
    (cayleyGraph S).Connected := by
  have h1 : ∀ g : G, (cayleyGraph S).Reachable 1 g := by
    intro g
    have hmem : g ∈ Subgroup.closure (S : Set G) := hS.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
    · intro s hs
      by_cases hs1 : s = 1
      · subst s
        exact Reachable.refl 1
      · refine Adj.reachable ⟨Ne.symm hs1, Or.inl ?_⟩
        rw [inv_one, one_mul]
        exact hs
    · exact Reachable.refl 1
    · intro x y _ _ hx hy
      have hxy : (cayleyGraph S).Reachable (x * 1) (x * y) :=
        hy.map (cayleyLeftMulIso S x).toHom
      rw [mul_one] at hxy
      exact hx.trans hxy
    · intro x _ hx
      have hi : (cayleyGraph S).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
        hx.map (cayleyLeftMulIso S x⁻¹).toHom
      rw [mul_one, inv_mul_cancel] at hi
      exact hi.symm
  exact ⟨fun x y => (h1 x).symm.trans (h1 y)⟩

private theorem neighbours (x : G) :
    ∃ B : Finset G, B.card ≤ 2 * S.card ∧ ∀ y, (cayleyGraph S).Adj x y → y ∈ B := by
  classical
  refine ⟨S.image (x * ·) ∪ S.image (fun s => x * s⁻¹), ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  intro y h
  apply Finset.mem_union.mpr
  rcases h.2 with hs | hs
  · exact Or.inl (Finset.mem_image.mpr ⟨_, hs, mul_inv_cancel_left x y⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨_, hs, by
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩)

private theorem ball (hc : (cayleyGraph S).Connected) (o : G) (r : ℕ) :
    ∃ B : Finset G, ∀ w, (cayleyGraph S).dist o w ≤ r → w ∈ B := by
  classical
  induction r with
  | zero =>
    exact ⟨{o}, fun _ h => Finset.mem_singleton.mpr
      (hc.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ r ih =>
    obtain ⟨B, hB⟩ := ih
    choose N _ hN using neighbours S
    refine ⟨insert o (B.biUnion N), ?_⟩
    intro w hw
    rw [dist_comm] at hw
    obtain ⟨p, hp⟩ := (hc w o).exists_walk_length_eq_dist
    have hl := hp.le.trans hw
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | @cons x y z h q =>
      have hq := Nat.le_of_succ_le_succ (show q.length + 1 ≤ r + 1 from hl)
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨_, hB _ ?_, hN _ _ h.symm⟩
      rw [dist_comm]
      exact ((cayleyGraph S).dist_le q).trans hq

theorem cayleyLaw : CayleyLaw := by
  classical
  intro H _ T hT
  have hc := cayleyGraph_connected T hT
  have ht : Trans (cayleyGraph T) := fun x y =>
    ⟨cayleyLeftMulIso T (y * x⁻¹), inv_mul_cancel_right y x⟩
  refine ⟨hc, ?_, ht⟩
  intro r
  obtain ⟨B, hB⟩ := ball T hc 1 r
  refine ⟨B.card, ?_⟩
  intro v
  obtain ⟨e, he⟩ := ht v 1
  refine ⟨B.image e.symm, Finset.card_image_le, ?_⟩
  intro w hw
  refine Finset.mem_image.mpr ⟨e w, hB _ ?_, e.symm_apply_apply w⟩
  rw [← he, dist_iso hc]
  exact hw

end Cayley

private def Blocks (H : SimpleGraph V) (T : Finset V) (x y : V) : Prop :=
  ∀ p : H.Walk x y, ∃ z ∈ p.support, z ∈ T

variable {a b u t v : V} {F : Finset V}

-- Only the vertices in a finite collection of walk supports need to be retained.
private theorem localBound (Γ : SimpleGraph V) (o : V) (B : Finset V) (m : ℕ) :
    ∃ D : ℕ, ∀ x ∈ B, ∀ y ∈ B, ∀ T U : Finset V, U.card ≤ m →
      Blocks Γ T x y → (∀ z ∈ T, Γ.dist o z ≤ D → z ∈ U) → Blocks Γ U x y := by
  classical
  let W (x y : V) := Set.range (fun p : Γ.Walk x y => p.support.toFinset)
  choose K sub test using fun x y => familyLaw V (W x y) m
  let L := B.biUnion fun x => B.biUnion fun y => (K x y).biUnion id
  refine ⟨L.sup (Γ.dist o), ?_⟩
  intro x hx y hy T U hU block keep p
  have hit : Hits U (W x y) := by
    apply test x y U hU
    intro A hA
    obtain ⟨q, rfl⟩ := sub x y A hA
    obtain ⟨z, hz, hzT⟩ := block q
    have hzA := List.mem_toFinset.mpr hz
    have hzL : z ∈ L := Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
      ⟨y, hy, Finset.mem_biUnion.mpr ⟨_, hA, hzA⟩⟩⟩
    exact ⟨z, keep z hzT (Finset.le_sup (f := Γ.dist o) hzL), hzA⟩
  obtain ⟨z, hzU, hz⟩ := hit p.support.toFinset ⟨p, rfl⟩
  exact ⟨z, List.mem_toFinset.mp hz, hzU⟩

private theorem transport (e : Γ ≃g Γ) {T : Finset V} (h : Blocks Γ F a b)
    (hf : ∀ z ∈ F, e z ∈ T) : Blocks Γ T (e a) (e b) := by
  intro p
  obtain ⟨z, hz, hzF⟩ := h ((p.map e.symm.toHom).copy
    (e.symm_apply_apply a) (e.symm_apply_apply b))
  rw [Walk.support_copy, Walk.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  refine ⟨w, hw, ?_⟩
  have hn := hf (e.symm w) hzF
  rwa [e.apply_symm_apply] at hn

-- A walk meeting F only at v gives a walk up to a neighbour of v outside F.
private theorem approach (p : Γ.Walk a b) (ha : a ∉ F) (hvF : v ∈ F) (hv : v ∈ p.support)
    (onlyV : ∀ z ∈ p.support, z ∈ F → z = v) :
    ∃ x, Γ.Adj v x ∧ ∃ q : Γ.Walk a x, ∀ z ∈ q.support, z ∉ F := by
  induction p with
  | nil =>
    have he := List.mem_singleton.mp hv
    subst v
    -- The starting point itself cannot be the separating vertex.
    exact False.elim (ha hvF)
  | @cons x y z h p ih =>
    by_cases hy : y = v
    · subst y
      refine ⟨x, h.symm, .nil, ?_⟩
      intro w hw
      exact (List.mem_singleton.mp hw).symm ▸ ha
    have avoid : y ∉ F := fun hF =>
      hy (onlyV y (List.mem_cons_of_mem _ p.start_mem_support) hF)
    have hv' : v ∈ p.support := by
      rcases List.mem_cons.mp hv with he | he
      · subst x
        exact False.elim (ha hvF)
      · exact he
    obtain ⟨w, hw, q, hq⟩ := ih avoid hv'
      (fun r hr => onlyV r (List.mem_cons_of_mem _ hr))
    refine ⟨w, hw, .cons h q, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ha
    · exact hq r hr

private theorem shift (p : Γ.Walk a u) (q : Γ.Walk b t)
    (hp : ∀ z ∈ p.support, z ∉ F) (hq : ∀ z ∈ q.support, z ∉ F)
    (h : Blocks Γ F a b) : Blocks Γ F u t := by
  intro r
  obtain ⟨z, hz, hzF⟩ := h (p.append (r.append q.reverse))
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · exact (hp z hz hzF).elim
  · exact ⟨z, hz, hzF⟩
  · exact (hq z hz hzF).elim

-- Every member of the separator remains essential for this neighbour pair.
private theorem neighbourPair (hs : MinSep Γ a b F) (hv : v ∈ F) :
    ∃ x y, Γ.Adj v x ∧ Γ.Adj v y ∧ Blocks Γ F x y ∧
      ∀ T : Finset V, T ⊂ F → ¬ Blocks Γ T x y := by
  classical
  obtain ⟨⟨ha, hb, hit⟩, minF⟩ := hs
  have witness : ∃ p : Γ.Walk a b, ∀ z ∈ p.support, z ∈ F → z = v := by
    by_contra hn
    apply minF (F.erase v) (Finset.erase_ssubset hv)
    refine ⟨fun h => ha (Finset.mem_erase.mp h).2, fun h => hb (Finset.mem_erase.mp h).2, ?_⟩
    intro p
    by_contra miss
    apply hn
    refine ⟨p, ?_⟩
    intro z hz hzF
    by_contra ne
    exact miss ⟨z, hz, Finset.mem_erase.mpr ⟨ne, hzF⟩⟩
  obtain ⟨p, onlyV⟩ := witness
  obtain ⟨z, hz, hzF⟩ := hit p
  have hvisit : v ∈ p.support := onlyV z hz hzF ▸ hz
  obtain ⟨x, hx, l, hl⟩ := approach p ha hv hvisit onlyV
  have rev (w : V) : w ∈ p.reverse.support ↔ w ∈ p.support := by
    rw [Walk.support_reverse, List.mem_reverse]
  obtain ⟨y, hy, r, hr⟩ := approach p.reverse hb hv ((rev v).mpr hvisit)
    (fun w hw => onlyV w ((rev w).mp hw))
  refine ⟨x, y, hx, hy, shift l r hl hr hit, ?_⟩
  intro T hT h
  apply minF T hT
  refine ⟨fun h => ha (hT.1 h), fun h => hb (hT.1 h), shift l.reverse r.reverse ?_ ?_ h⟩
  · intro w hw hwT
    rw [Walk.support_reverse, List.mem_reverse] at hw
    exact hl w hw (hT.1 hwT)
  · intro w hw hwT
    rw [Walk.support_reverse, List.mem_reverse] at hw
    exact hr w hw (hT.1 hwT)

theorem separatorLaw : SeparatorLaw := by
  classical
  intro V Γ hc balls trans m
  obtain ⟨o⟩ := hc.nonempty
  obtain ⟨_, hb⟩ := balls 1
  obtain ⟨B, _, hB⟩ := hb o
  obtain ⟨D, bound⟩ := localBound Γ o B m
  refine ⟨D, ?_⟩
  intro a b F hs hF v hv w hw
  obtain ⟨x, y, hx, hy, hit, essential⟩ := neighbourPair hs hv
  obtain ⟨e, he⟩ := trans v o
  have near (z : V) (h : Γ.Adj v z) : e z ∈ B := by
    apply hB
    rw [← he, dist_iso hc, dist_eq_one_iff_adj.mpr h]
  by_contra far
  let U := F.erase w
  have hU : U ⊂ F := Finset.erase_ssubset hw
  have small : (U.image e).card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_le_card hU.1).trans hF)
  have mapped : Blocks Γ (F.image e) (e x) (e y) :=
    transport e hit (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  have reduced : Blocks Γ (U.image e) (e x) (e y) := by
    apply bound _ (near x hx) _ (near y hy) _ _ small mapped
    intro z hz hd
    obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp hz
    rw [← he, dist_iso hc] at hd
    exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr
      ⟨fun h => far (h ▸ hd), hsF⟩, rfl⟩
  apply essential U hU
  have back : Blocks Γ U (e.symm (e x)) (e.symm (e y)) := by
    apply transport e.symm reduced
    intro z hz
    obtain ⟨s, hsU, rfl⟩ := Finset.mem_image.mp hz
    rwa [e.symm_apply_apply]
  rwa [e.symm_apply_apply, e.symm_apply_apply] at back

end Cop.Sepa
end

section
namespace Cop.Bram

open OMA.S_arxiv_2502_04540_c2

variable {V : Type} {Γ : SimpleGraph V} {k c ρ s R : ℕ} {o : V}

private theorem joinSets {A B U : Finset V} (ha : Conn Γ A) (hb : Conn Γ B)
    (ht : Touch Γ A B) (hA : A ⊆ U) (hB : B ⊆ U) {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ w : Γ.Walk x y, w.length ≤ U.card + 1 ∧ ∀ z ∈ w.support, z ∈ A ∨ z ∈ B := by
  classical
  obtain ⟨a, ha', b, hb', hab⟩ := ht
  obtain ⟨p, hp⟩ := ha.2 x hx a ha'
  obtain ⟨q, hq⟩ := hb.2 b hb' y hy
  have next : ∃ v : Γ.Walk a y, ∀ z ∈ v.support, z ∈ A ∨ z ∈ B := by
    rcases hab with e | e
    · subst b
      exact ⟨q, fun z hz => Or.inr (hq z hz)⟩
    · refine ⟨.cons e q, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl ha'
      · exact Or.inr (hq z hz)
  obtain ⟨v, hv⟩ := next
  let w := p.append v
  have inside : ∀ z ∈ w.bypass.support, z ∈ A ∨ z ∈ B := by
    intro z hz
    rcases (p.mem_support_append_iff v).mp (w.support_bypass_subset_support hz) with h | h
    · exact Or.inl (hp z h)
    · exact hv z h
  refine ⟨w.bypass, ?_, inside⟩
  have sub : w.bypass.support.toFinset ⊆ U := by
    intro z hz
    exact (inside z (List.mem_toFinset.mp hz)).elim (fun h => hA h) (fun h => hB h)
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup w.bypass_isPath.support_nodup,
    SimpleGraph.Walk.length_support] at bound
  exact (Nat.le_succ _).trans (bound.trans (Nat.le_succ _))

private theorem tooFar (hc : Γ.Connected) {p x y : V} (h : c + ρ < Γ.dist p y)
    (hx : Γ.dist p x ≤ c) (hy : Γ.dist x y ≤ ρ) : False :=
  (Nat.not_le_of_lt h) (hc.dist_triangle.trans (Nat.add_le_add hx hy))

-- The recursive play uses only the strategy's responses, before any appeal to legality.
private theorem evade (hc : Γ.Connected) (win : HasWinningStrategy Γ k o c s ρ R)
    (A : (Fin k → V) → Finset V) (r : (Fin k → V) → V)
    (hr : ∀ p, r p ∈ A p) (near : ∀ p, Γ.dist o (r p) ≤ R)
    (far : ∀ p i, ∀ x ∈ A p, c + ρ < Γ.dist (p i) x)
    (W : ∀ p q, Γ.Walk (r p) (r q))
    (hw : ∀ p q, (W p q).length ≤ s ∧ ∀ x ∈ (W p q).support, x ∈ A p ∨ x ∈ A q) :
    False := by
  classical
  obtain ⟨S, hS⟩ := win
  let start := r S.initial
  let advance := fun (h : List (Move Γ)) (i : Fin k) => (S.move start h i).arrival
  let step := fun p q => (⟨r p, r q, W p q⟩ : Move Γ)
  let state : ℕ → (Fin k → V) × List (Move Γ) :=
    Nat.rec (motive := fun _ => (Fin k → V) × List (Move Γ)) (S.initial, [])
      (fun _ z => (advance z.2, z.2 ++ [step z.1 (advance z.2)]))
  let p := fun t => (state t).1
  let M := fun t => step (p t) (p (t + 1))
  have hist (t : ℕ) : (state t).2 = (List.range t).map M := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (state t).2 ++ [M t] = _
      rw [ih, List.range_succ, List.map_append]
      rfl
  have pos (t : ℕ) : position start M t = r (p t) := by
    cases t <;> rfl
  have legal : LegalMoves s start M := fun t => ⟨(pos t).symm, (hw _ _).1⟩
  let C := fun i t => S.move start ((List.range t).map M) i
  have arr (i : Fin k) (t : ℕ) : (C i t).arrival = p (t + 1) i := by
    change (S.move start ((List.range t).map M) i).arrival = advance (state t).2 i
    rw [hist]
  obtain ⟨laws, result⟩ := hS start M legal
  change Captured ρ start M C ∨ EventuallyDefends o R M at result
  rcases result with ⟨t, i, cap⟩ | ⟨t, ht⟩
  · have dep : (C i t).departure = p t i := by
      refine (laws i t).1.trans ?_
      cases t with
      | zero => rfl
      | succ t => exact arr i t
    have close (x : V) (hx : x ∈ (C i t).walk.support) : Γ.dist (p t i) x ≤ c := by
      rw [← dep]
      exact (SimpleGraph.dist_le ((C i t).walk.takeUntil x hx)).trans
        (((C i t).walk.length_takeUntil_le_length hx).trans (laws i t).2)
    rcases cap with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · rw [pos] at h
      exact tooFar hc (far (p t) i _ (hr _)) (close x hx) h
    · rcases (hw (p t) (p (t + 1))).2 x hx with old | new
      · exact tooFar hc (far (p t) i x old) (close _ (C i t).walk.end_mem_support) h
      · rw [arr] at h
        exact (Nat.not_le_of_lt (far (p (t + 1)) i x new)) (h.trans (Nat.le_add_left _ _))
  · exact (Nat.not_lt_of_ge (near (p t))) (ht t le_rfl _ (M t).walk.start_mem_support)

theorem brambleLaw (hF : FamilyLaw) : BrambleLaw := by
  classical
  intro V Γ o k c ρ hc balls wins
  obtain ⟨b, hb⟩ := balls (c + ρ)
  choose B hB using hb
  refine ⟨k * b, ?_⟩
  intro F br
  obtain ⟨K, sub, liftHit⟩ := hF V F (k * b)
  by_contra noneHit
  have avoid (p : Fin k → V) :
      ∃ A ∈ K, ∀ i, ∀ x ∈ A, c + ρ < Γ.dist (p i) x := by
    let T := Finset.univ.biUnion (fun i => B (p i))
    have size : T.card ≤ k * b := by
      have h := Finset.card_biUnion_le_card_mul Finset.univ (fun i => B (p i)) b
        (fun i _ => (hB (p i)).1)
      rw [Finset.card_fin] at h
      exact h
    by_contra bad
    apply noneHit
    refine ⟨T, size, liftHit T size ?_⟩
    intro A hA
    by_contra miss
    apply bad
    refine ⟨A, hA, ?_⟩
    intro i x hx
    apply Nat.lt_of_not_ge
    intro d
    exact miss ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hB (p i)).2 x d⟩, hx⟩
  choose A hA using avoid
  have mem (p) := sub (A p) (hA p).1
  have conn (p) := br.1 _ (mem p)
  choose r hr using fun p => (conn p).1
  let U := K.biUnion id
  have incl (p) : A p ⊆ U := fun _ hx => Finset.mem_biUnion.mpr ⟨A p, (hA p).1, hx⟩
  choose W hw using fun p q => joinSets (conn p) (conn q) (br.2 _ (mem p) _ (mem q))
    (incl p) (incl q) (hr p) (hr q)
  let R := U.sup (Γ.dist o) + 1
  have near (p) : Γ.dist o (r p) ≤ R :=
    (Finset.le_sup (f := Γ.dist o) (incl p (hr p))).trans (Nat.le_succ _)
  exact evade hc (wins (U.card + 1) R (Nat.succ_pos _) (Nat.succ_pos _))
    A r hr near (fun p => (hA p).2) W hw

end Cop.Bram
end

section
namespace Cop.Neck
open SimpleGraph

variable {V : Type} {Γ : SimpleGraph V} {x y : V} {N D H : ℕ}

/-- The portion between two indices, with its original indices recorded. -/
theorem segment (P : Γ.Walk x y) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ P.length) :
    ∃ R : Γ.Walk (P.getVert i) (P.getVert k), R.length = k - i ∧
      ∀ v ∈ R.support, ∃ r, i ≤ r ∧ r ≤ k ∧ P.getVert r = v := by
  have e : (P.take k).getVert i = P.getVert i := by
    rw [Walk.take_getVert, inf_eq_right.mpr hik]
  refine ⟨((P.take k).drop i).copy e rfl, ?_, ?_⟩
  · rw [Walk.length_copy, Walk.drop_length, Walk.take_length, inf_eq_left.mpr hk]
  · intro v hv
    rw [Walk.support_copy] at hv
    obtain ⟨n, hn, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [Walk.drop_length, Walk.take_length, inf_eq_left.mpr hk] at hlen
    have h : i + n ≤ k := by omega
    rw [Walk.drop_getVert, Walk.take_getVert, inf_eq_right.mpr h] at hn
    exact ⟨i + n, Nat.le_add_right _ _, h, hn⟩

theorem geoDist (hc : Γ.Connected) (P : Γ.Walk x y) (hp : P.length = Γ.dist x y)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ P.length) :
    Γ.dist (P.getVert i) (P.getVert k) = k - i := by
  obtain ⟨R, hr, _⟩ := segment P hik hk
  have h₁ := dist_le (P.take i)
  rw [Walk.take_length, inf_eq_left.mpr (hik.trans hk)] at h₁
  have h₂ := dist_le (P.drop k)
  rw [Walk.drop_length] at h₂
  have h₃ := dist_le R
  have h₄ := hc.dist_triangle (u := x) (v := P.getVert i) (w := y)
  have h₅ := hc.dist_triangle (u := P.getVert i) (v := P.getVert k) (w := y)
  omega

theorem geoNear (hc : Γ.Connected) (P : Γ.Walk x y) (hp : P.length = Γ.dist x y)
    {j r : ℕ} (hj : j ≤ P.length) (hr : r ≤ P.length)
    (hl : j ≤ r + H) (hu : r ≤ j + H) : Γ.dist (P.getVert j) (P.getVert r) ≤ H := by
  rcases le_total j r with h | h
  · rw [geoDist hc P hp h hr]
    omega
  · rw [dist_comm, geoDist hc P hp h hj]
    omega

theorem minimal {a b : V} (T : Finset V) (hs : Sep Γ a b T) :
    ∃ F ⊆ T, MinSep Γ a b F := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∃ U : Finset V, U ⊂ T ∧ Sep Γ a b U
    · obtain ⟨U, hu, hs'⟩ := h
      obtain ⟨F, hf, hm⟩ := ih U hu hs'
      exact ⟨F, Finset.Subset.trans hf (Finset.ssubset_def.mp hu).1, hm⟩
    · exact ⟨T, Finset.Subset.refl _, hs, fun U hu h' => h ⟨U, hu, h'⟩⟩

/-- Good marks in increasing order can be joined outside the hitting set. -/
theorem joinGood (hc : Γ.Connected) (hd : SepBound Γ N D)
    (P : Γ.Walk x y) (hp : P.length = Γ.dist x y)
    {j : ℕ} (hj : j ≤ P.length) (Q : Γ.Walk x y)
    (hq : ∀ q ∈ Q.support, H + D < Γ.dist (P.getVert j) q)
    (T : Finset V) (ht : T.card ≤ N) {i k : ℕ}
    (hik : i ≤ k) (hk : k ≤ P.length) (hl : j ≤ i + H) (hu : k ≤ j + H)
    (ha : ∀ t ∈ T, D < Γ.dist (P.getVert i) t)
    (hb : ∀ t ∈ T, D < Γ.dist (P.getVert k) t) :
    ∃ R : Γ.Walk (P.getVert i) (P.getVert k), ∀ v ∈ R.support, v ∉ T := by
  classical
  by_contra no
  have hs : Sep Γ (P.getVert i) (P.getVert k) T := by
    refine ⟨fun h => ?_, fun h => ?_, fun R => ?_⟩
    · have e := ha _ h
      rw [dist_self] at e
      omega
    · have e := hb _ h
      rw [dist_self] at e
      omega
    · by_contra miss
      exact no ⟨R, fun v hv h => miss ⟨v, hv, h⟩⟩
  obtain ⟨F, hf, hm⟩ := minimal T hs
  obtain ⟨R, _, hR⟩ := segment P hik hk
  obtain ⟨v, hv, hvf⟩ := hm.1.2.2 R
  obtain ⟨r, hir, hrk, rfl⟩ := hR v hv
  have hr := hrk.trans hk
  have near := geoNear hc P hp hj hr (H := H) (by omega) (by omega)
  have small := hd _ _ F hm ((Finset.card_le_card hf).trans ht)
  have left := ha _ (hf hvf)
  have right := hb _ (hf hvf)
  rw [geoDist hc P hp hir hr] at left
  rw [dist_comm, geoDist hc P hp hrk hk] at right
  obtain ⟨w, hw, hwf⟩ := hm.1.2.2 (((P.take i).reverse.append Q).append (P.drop k).reverse)
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
  rcases hw with (hw | hw) | hw
  · obtain ⟨n, hn, hn'⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [Walk.take_length, inf_eq_left.mpr (hik.trans hk)] at hn'
    rw [Walk.take_getVert, inf_eq_right.mpr hn'] at hn
    have e := small _ hwf _ hvf
    rw [← hn, geoDist hc P hp (hn'.trans hir) hr] at e
    omega
  · exact (hq w hw).not_ge (hc.dist_triangle.trans (Nat.add_le_add near (small _ hvf w hwf)))
  · obtain ⟨n, hn, hn'⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [Walk.drop_length] at hn'
    rw [Walk.drop_getVert] at hn
    have e := small _ hvf _ hwf
    rw [← hn, geoDist hc P hp (show r ≤ k + n by omega) (by omega)] at e
    omega

end Cop.Neck
end

section
namespace Cop.Neck
open SimpleGraph

variable {V : Type} {Γ : SimpleGraph V} {N D : ℕ}

/-- A small hitting set must meet every connected set carrying a majority of indices. -/
theorem hitMajority (hb : HitBound Γ N) (S : Finset ℕ) (hs : S.card = 2 * N + 1)
    (f : ℕ → V) :
    ∃ T : Finset V, T.card ≤ N ∧ ∀ A, Conn Γ A → ∀ I : Finset ℕ, I ⊆ S →
      N < I.card → (∀ i ∈ I, f i ∈ A) → ∃ v ∈ T, v ∈ A := by
  classical
  let F : Set (Finset V) := {A | Conn Γ A ∧
    ∃ I : Finset ℕ, I ⊆ S ∧ N < I.card ∧ ∀ i ∈ I, f i ∈ A}
  have br : Bramble Γ F := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro A ⟨_, I, hi, ci, ai⟩ B ⟨_, J, hj, cj, bj⟩
    obtain ⟨i, h⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hi hj (by omega)
    obtain ⟨a, b⟩ := Finset.mem_inter.mp h
    exact ⟨f i, ai i a, f i, bj i b, Or.inl rfl⟩
  obtain ⟨T, ht, hits⟩ := hb F br
  exact ⟨T, ht, fun A c I hi ci ai => hits A ⟨c, I, hi, ci, ai⟩⟩

/-- Assign each bad index a nearby vertex of T. Spacing makes this assignment injective. -/
theorem goodIndices (hc : Γ.Connected) (S : Finset ℕ) (hs : S.card = 2 * N + 1)
    (f : ℕ → V) (far : ∀ i ∈ S, ∀ k ∈ S, i < k → 2 * D < Γ.dist (f i) (f k))
    (T : Finset V) (ht : T.card ≤ N) :
    ∃ I : Finset ℕ, I ⊆ S ∧ N < I.card ∧ ∀ i ∈ I, ∀ t ∈ T, D < Γ.dist (f i) t := by
  classical
  let bad := fun i => ∃ t ∈ T, Γ.dist (f i) t ≤ D
  let B := S.filter bad
  have pick : ∀ i : B, ∃ t : T, Γ.dist (f i) t ≤ D := by
    intro i
    obtain ⟨t, ht', he⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨⟨t, ht'⟩, he⟩
  choose g hg using pick
  have bound : B.card ≤ T.card := by
    have ord : ∀ i k : B, g i = g k → ¬ i.val < k.val := by
      intro i k e lt
      have h := far i (Finset.mem_filter.mp i.property).1 k
        (Finset.mem_filter.mp k.property).1 lt
      have a := hg i
      rw [e] at a
      have b := hg k
      rw [dist_comm] at b
      have c := hc.dist_triangle (u := f i) (v := (g k).val) (w := f k)
      omega
    apply Finset.card_le_card_of_injective (f := g)
    intro i k e
    exact Subtype.ext (le_antisymm (le_of_not_gt (ord k i e.symm)) (le_of_not_gt (ord i k e)))
  refine ⟨S.filter (fun i => ¬ bad i), Finset.filter_subset _ _, ?_, ?_⟩
  · have sum := Finset.card_filter_add_card_filter_not (s := S) bad
    change (S.filter bad).card ≤ T.card at bound
    omega
  · intro i hi t h
    exact lt_of_not_ge (fun e => (Finset.mem_filter.mp hi).2 ⟨t, h, e⟩)

/-- Finite union of the supports of walks with a common starting vertex. -/
theorem collect (T : Finset V) (I : Finset ℕ) (ne : I.Nonempty) (f : ℕ → V) (a : V)
    (paths : ∀ i ∈ I, ∃ R : Γ.Walk a (f i), ∀ v ∈ R.support, v ∉ T) :
    ∃ A, Conn Γ A ∧ (∀ i ∈ I, f i ∈ A) ∧ ∀ v ∈ A, v ∉ T := by
  classical
  have h : ∀ i : I, ∃ R : Γ.Walk a (f i), ∀ v ∈ R.support, v ∉ T :=
    fun i => paths i i.property
  choose R hr using h
  let A := I.attach.biUnion fun i => (R i).support.toFinset
  have inc (i : I) : ∀ v ∈ (R i).support, v ∈ A :=
    fun _ hv => Finset.mem_biUnion.mpr ⟨i, I.mem_attach i, List.mem_toFinset.mpr hv⟩
  have cover : ∀ i ∈ I, f i ∈ A :=
    fun i hi => inc ⟨i, hi⟩ _ (R ⟨i, hi⟩).end_mem_support
  have part : ∀ v ∈ A, ∃ i : I, v ∈ (R i).support := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i, List.mem_toFinset.mp hi⟩
  have reach : ∀ v ∈ A, ∃ p : Γ.Walk a v, ∀ w ∈ p.support, w ∈ A := by
    intro v hv
    obtain ⟨i, hi⟩ := part v hv
    exact ⟨(R i).takeUntil v hi, fun w hw =>
      inc i w ((R i).support_takeUntil_subset_support hi hw)⟩
  obtain ⟨i, hi⟩ := ne
  refine ⟨A, ⟨⟨f i, cover i hi⟩, ?_⟩, cover, ?_⟩
  · intro u hu v hv
    obtain ⟨p, hp⟩ := reach u hu
    obtain ⟨q, hq⟩ := reach v hv
    refine ⟨p.reverse.append q, ?_⟩
    intro w hw
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (hp w) (hq w)
  · intro v hv
    obtain ⟨k, hk⟩ := part v hv
    exact hr k v hk

theorem bottleneckLaw : BottleneckLaw := by
  classical
  intro V Γ N D hc hb hd x y P hp z hz Q
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  let h := 2 * D + 1
  let H := N * h
  by_contra miss
  have hq : ∀ q ∈ Q.support, H + D < Γ.dist (P.getVert j) q :=
    fun q hmem => lt_of_not_ge (fun e => miss ⟨q, hmem, e⟩)
  have hl := hq x Q.start_mem_support
  have hu := hq y Q.end_mem_support
  have dx := dist_le (P.take j)
  have dy := dist_le (P.drop j)
  rw [Walk.take_length, inf_eq_left.mpr hj, dist_comm] at dx
  rw [Walk.drop_length] at dy
  let S := Finset.range (2 * N + 1)
  have hs : S.card = 2 * N + 1 := Finset.card_range _
  let pos := fun i : ℕ => j - H + i * h
  let f := fun i => P.getVert (pos i)
  have limits : ∀ i ∈ S, j ≤ pos i + H ∧ pos i ≤ j + H ∧ pos i ≤ P.length := by
    intro i hi
    have hi' : i ≤ 2 * N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have bound := Nat.mul_le_mul_right h hi'
    rw [Nat.mul_assoc] at bound
    change i * h ≤ 2 * H at bound
    unfold pos
    omega
  have gap (i k : ℕ) (lt : i < k) : pos i + h ≤ pos k := by
    have e := Nat.mul_le_mul_right h (show i + 1 ≤ k from lt)
    rw [Nat.succ_mul] at e
    unfold pos
    omega
  have far : ∀ i ∈ S, ∀ k ∈ S, i < k → 2 * D < Γ.dist (f i) (f k) := by
    intro i _ k hk lt
    have e := gap i k lt
    have ik : pos i ≤ pos k := by omega
    unfold f
    rw [geoDist hc P hp ik (limits k hk).2.2]
    unfold h at e
    omega
  obtain ⟨T, ht, hits⟩ := hitMajority hb S hs f
  obtain ⟨I, sub, ci, good⟩ := goodIndices hc S hs f far T ht
  have ne := Finset.card_pos.mp (Nat.zero_lt_of_lt ci)
  obtain ⟨i, hi, first⟩ := I.exists_min_image pos ne
  have paths : ∀ k ∈ I, ∃ R : Γ.Walk (f i) (f k), ∀ v ∈ R.support, v ∉ T := by
    intro k hk
    have b := limits k (sub hk)
    exact joinGood hc hd P hp hj Q hq T ht (first k hk) b.2.2
      (limits i (sub hi)).1 b.2.1 (good i hi) (good k hk)
  obtain ⟨A, ca, cover, avoid⟩ := collect T I ne f (f i) paths
  obtain ⟨v, vt, va⟩ := hits A ca I sub ci cover
  exact avoid v va vt

end Cop.Neck
end

section
namespace Cop.Purs

open OMA.S_arxiv_2502_04540_c2
open SimpleGraph

variable {V : Type} {Γ : SimpleGraph V} {o p r : V} {L : ℕ}

def Guards (Γ : SimpleGraph V) (L : ℕ) (o p r : V) : Prop :=
  ∀ Q : Γ.Walk o r, ∃ x ∈ Q.support, Γ.dist p x ≤ L

lemma depth (hc : Γ.Connected) (P : Γ.Walk o r) (hP : P.length = Γ.dist o r)
    {i : ℕ} (hi : i ≤ P.length) : Γ.dist o (P.getVert i) = i := by
  have h₁ := dist_le (P.take i)
  have h₂ := dist_le (P.drop i)
  rw [Walk.take_length, inf_eq_left.mpr hi] at h₁
  rw [Walk.drop_length] at h₂
  have h₃ := hc.dist_triangle (u := o) (v := P.getVert i) (w := r)
  omega

lemma along (P : Γ.Walk o r) {i j : ℕ} (h : i ≤ j) :
    Γ.dist (P.getVert i) (P.getVert j) ≤ j - i := by
  have hd := dist_le ((P.drop i).take (j - i))
  rw [Walk.take_length, Walk.drop_getVert, Nat.add_sub_of_le h] at hd
  exact hd.trans inf_le_left

lemma nearTarget (hc : Γ.Connected) (P : Γ.Walk o r) (hP : P.length = Γ.dist o r)
    (hg : Guards Γ L o p r) :
    Γ.dist p (P.getVert (Γ.dist o p + 1)) ≤ 2 * L + 1 := by
  obtain ⟨u, hu, hpu⟩ := hg P
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  have hj' := depth hc P hP hj
  have h₁ := hc.dist_triangle (u := o) (v := p) (w := P.getVert j)
  have h₂ := hc.dist_triangle (u := o) (v := P.getVert j) (w := p)
  rw [dist_comm (u := P.getVert j) (v := p)] at h₂
  apply le_trans (hc.dist_triangle (v := P.getVert j))
  rcases le_total j (Γ.dist o p + 1) with h | h
  · have := along P h
    omega
  · rw [dist_comm (u := P.getVert j)]
    have := along P h
    omega

/-- Off the invariant the cop may stay put. On it the cop either catches the
robber or guards the same robber vertex from one level farther out. -/
lemma moveExists (hc : Γ.Connected) (hb : Bottle Γ L) (o p r : V) :
    ∃ m : Move Γ, m.departure = p ∧ m.walk.length ≤ 2 * L + 1 ∧
      (Guards Γ L o p r → m.arrival = r ∨
        Γ.dist o m.arrival = Γ.dist o p + 1 ∧ Guards Γ L o m.arrival r) := by
  by_cases hg : Guards Γ L o p r
  · obtain ⟨P, hP⟩ := hc.exists_walk_length_eq_dist o r
    let i := Γ.dist o p + 1
    obtain ⟨W, hW⟩ := hc.exists_walk_length_eq_dist p (P.getVert i)
    refine ⟨⟨p, P.getVert i, W⟩, rfl, hW.le.trans (nearTarget hc P hP hg), ?_⟩
    intro _
    rcases le_total P.length i with h | h
    · exact Or.inl (P.getVert_of_length_le h)
    · exact Or.inr ⟨depth hc P hP h, hb o r P hP _ (P.getVert_mem_support i)⟩
  · exact ⟨⟨p, p, .nil⟩, rfl, Nat.zero_le _, fun h => (hg h).elim⟩

lemma guardsWalk (hg : Guards Γ L o p r) {y : V} (W : Γ.Walk r y)
    (avoid : ∀ z ∈ W.support, ¬ Γ.dist p z ≤ L + 1) :
    ∀ x ∈ W.support, Guards Γ L o p x := by
  intro x hx Q
  obtain ⟨A, B, hW⟩ := Walk.mem_support_iff_exists_append.mp hx
  obtain ⟨z, hz, hd⟩ := hg (Q.append A.reverse)
  rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
  · exact ⟨z, hz, hd⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    rw [hW] at avoid
    exact (avoid z ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz))
      (hd.trans (Nat.le_succ _))).elim

lemma guardedDepth (hc : Γ.Connected) (hg : Guards Γ L o p r) :
    Γ.dist o p ≤ Γ.dist o r + L := by
  obtain ⟨P, hP⟩ := hc.exists_walk_length_eq_dist o r
  obtain ⟨x, hx, hd⟩ := hg P
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have := depth hc P hP hj
  rw [dist_comm] at hd
  apply le_trans (hc.dist_triangle (v := P.getVert j))
  omega

theorem pursuitLaw : PursuitLaw := by
  intro V Γ o L hc hb s R
  let f (z : V × V) := (moveExists hc hb o z.1 z.2).choose
  let state (start : V) (hist : List (Move Γ)) :=
    hist.foldl (fun z m => ((f z).arrival, m.arrival)) (o, start)
  refine ⟨⟨fun _ => o, fun start hist _ => f (state start hist)⟩, ?_⟩
  intro start robber legal
  let st (t : ℕ) := state start ((List.range t).map robber)
  let cops (_ : Fin 1) (t : ℕ) := f (st t)
  have update (t : ℕ) : st (t + 1) = ((f (st t)).arrival, (robber t).arrival) := by
    unfold st state
    rw [List.range_succ, List.map_append, List.foldl_append]
    rfl
  have pos (t : ℕ) : position start robber t = (st t).2 := by
    cases t with
    | zero => rfl
    | succ t => rw [update]; rfl
  have spec (t : ℕ) := (moveExists hc hb o (st t).1 (st t).2).choose_spec
  change (∀ i, LegalMoves (2 * L + 1) o (cops i)) ∧
    (Captured (L + 1) start robber cops ∨ EventuallyDefends o R robber)
  constructor
  · intro i t
    refine ⟨(spec t).1.trans ?_, (spec t).2.1⟩
    cases t with
    | zero => rfl
    | succ t => rw [update]; rfl
  apply or_iff_not_imp_left.mpr
  intro safe
  have step (t : ℕ) (hg : Guards Γ L o (st t).1 (st t).2) :
      Γ.dist o (st (t + 1)).1 = Γ.dist o (st t).1 + 1 ∧
      ∀ x ∈ (robber t).walk.support, Guards Γ L o (st (t + 1)).1 x := by
    rw [update]
    rcases (spec t).2.2 hg with caught | ⟨advance, guard⟩
    · apply False.elim
      refine safe ⟨t, 0, Or.inl ⟨(cops 0 t).arrival, (cops 0 t).walk.end_mem_support, ?_⟩⟩
      change Γ.dist (f (st t)).arrival (position start robber t) ≤ L + 1
      have he : (f (st t)).arrival = (st t).2 := caught
      rw [he, pos, dist_self]
      exact Nat.zero_le _
    · refine ⟨advance, ?_⟩
      have dep := (legal t).1.trans (pos t)
      have gd : Guards Γ L o (f (st t)).arrival (robber t).departure := by
        rw [dep]
        exact guard
      apply guardsWalk gd (robber t).walk
      exact fun x hx hd => safe ⟨t, 0, Or.inr ⟨x, hx, hd⟩⟩
  have inv (t : ℕ) : Γ.dist o (st t).1 = t ∧ Guards Γ L o (st t).1 (st t).2 := by
    induction t with
    | zero =>
      exact ⟨dist_self, fun Q => ⟨o, Q.start_mem_support, dist_self.le.trans (Nat.zero_le _)⟩⟩
    | succ t ih =>
      obtain ⟨ha, hg⟩ := step t ih.2
      refine ⟨ha.trans (congrArg Nat.succ ih.1), ?_⟩
      have he : (st (t + 1)).2 = (robber t).arrival := by rw [update]
      rw [he]
      exact hg _ (robber t).walk.end_mem_support
  refine ⟨R + L, ?_⟩
  intro t ht x hx
  obtain ⟨hd, hg⟩ := inv t
  obtain ⟨ha, hw⟩ := step t hg
  have h := guardedDepth hc (hw x hx)
  omega

end Cop.Purs
end

/-- The weak cop number of a Cayley graph is 1 or infinite. -/
theorem OMA.solution : OMA.R_arxiv_2502_04540_c2_R1.H1 := by
  intro G _ _ S hG _ h
  exact Cop.weakLaw Cop.Sepa.cayleyLaw (Cop.Bram.brambleLaw Cop.Sepa.familyLaw)
    Cop.Sepa.separatorLaw Cop.Neck.bottleneckLaw Cop.Purs.pursuitLaw G S hG h
