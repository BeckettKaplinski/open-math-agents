import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R3
import Mathlib

/-!
# Pinned self-minors by compactness of bounded branch choices

The remaining tasks ask for models on finite balls. One pin and bounds
on individual diameters force a finite host region for every fixed
vertex, even though no location bounds are assumed. A common finite
witness keeps properness from escaping to infinity. We also settle the
case of parallel rays with recurrent horizontal layers directly.

Credit: @AutoKadekuru
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3_H1_R1

open Filter SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3

/-- Stabilize a branch without enumerating the possible finite connected subsets. -/
lemma stabilize {V : Type} (u : Ultrafilter ℕ) (f : ℕ → Set V) (D : Set V)
    (h : D.Finite) (e : ∀ᶠ i in u, f i ⊆ D) : ∃ X, ∀ᶠ i in u, f i = X := by
  have hx : ∀ᶠ i in u, ∃ X ∈ 𝒫 D, f i = X := e.mono fun i hi => ⟨f i,hi,rfl⟩
  obtain ⟨X,_,hX⟩ := (Ultrafilter.eventually_exists_mem_iff h.powerset).mp hx
  exact ⟨X,hX⟩

/-- One anchor and a bound for each branch diameter suffice. There is no
compatibility assumption between the models of different balls. -/
theorem compactModel {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ v, (G.neighborSet v).Finite) (P : Finset V)
    (tests : ∃ (o a b w : V) (K : V → ℕ), ∀ n : ℕ, ∃ X : V → Set V,
      o ∈ X o ∧
      (∀ v, G.dist v o ≤ n →
        (G.induce (X v)).Connected ∧ (v ∈ P → v ∈ X v) ∧
        ∀ x ∈ X v, ∀ y ∈ X v, G.dist x y ≤ K v) ∧
      (∀ u, G.dist u o ≤ n → ∀ v, G.dist v o ≤ n →
        (u ≠ v → Disjoint (X u) (X v)) ∧
        (G.Adj u v → ∃ x ∈ X u, ∃ y ∈ X v, G.Adj x y)) ∧
      ((∀ u, G.dist u o ≤ n → w ∉ X u) ∨ (X a).Nontrivial ∨
        (a ≠ b ∧ ¬ G.Adj a b ∧ ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ P, x ∈ B x := by
  classical
  obtain ⟨o,a,b,w,K,tests⟩ := tests
  choose X valid using tests
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have late (v : V) : ∀ᶠ n in U, G.dist v o ≤ n :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  let bounded (v : V) := ∃ D : Set V, D.Finite ∧ ∀ᶠ n in U, X n v ⊆ D
  have root : bounded o := by
    refine ⟨_, finite_ball G conn loc o (K o), ?_⟩
    filter_upwards [late o] with n hn
    intro x hx
    exact ((valid n).2.1 o hn).2.2 x hx o (valid n).1
  have step (v u : V) (edge : G.Adj v u) (hu : bounded u) : bounded v := by
    obtain ⟨D,hD,inside⟩ := hu
    refine ⟨_, hD.biUnion fun x _ => (loc x).biUnion fun y _ =>
      finite_ball G conn loc y (K v), ?_⟩
    filter_upwards [late u, late v, inside] with n hn hm hd
    obtain ⟨x,hx,y,hy,hxy⟩ := ((valid n).2.2.1 u hn v hm).2 edge.symm
    intro z hz
    exact Set.mem_biUnion (hd hx) (Set.mem_biUnion (show y ∈ G.neighborSet x from hxy)
      (((valid n).2.1 v hm).2.2 z hz y hy))
  have along {v u : V} (p : G.Walk v u) : bounded u → bounded v := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun h => step _ _ e (ih h)
  have fixed (v : V) : ∃ Y, ∀ᶠ n in U, X n v = Y := by
    obtain ⟨p⟩ := conn v o
    obtain ⟨D,hD,inside⟩ := along p root
    exact stabilize U (fun n => X n v) D hD inside
  choose B stable using fixed
  have vertex (v : V) : (G.induce (B v)).Connected ∧ (v ∈ P → v ∈ B v) := by
    obtain ⟨n,hn,hv⟩ := ((late v).and (stable v)).exists
    rw [← hv]
    exact ⟨((valid n).2.1 v hn).1, ((valid n).2.1 v hn).2.1⟩
  have pair (u v : V) : (u ≠ v → Disjoint (B u) (B v)) ∧
      (G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) := by
    obtain ⟨n,⟨hn,hm⟩,hu,hv⟩ :=
      (((late u).and (late v)).and ((stable u).and (stable v))).exists
    rw [← hu, ← hv]
    exact (valid n).2.2.1 u hn v hm
  refine ⟨B,⟨fun v => (vertex v).1,fun {u v} => (pair u v).1,
    fun u v => (pair u v).2⟩,?_,fun v => (vertex v).2⟩
  by_cases avoids : ∀ v, w ∉ B v
  · exact Or.inl ⟨w,avoids⟩
  push Not at avoids
  obtain ⟨v,hv⟩ := avoids
  obtain ⟨n,⟨hn,eq⟩,ha,hb⟩ :=
    (((late v).and (stable v)).and ((stable a).and (stable b))).exists
  rcases (valid n).2.2.2 with missing | big | ⟨ne,absent,edge⟩
  · exact (missing v hn (eq.symm ▸ hv)).elim
  · exact Or.inr (Or.inl ⟨a,ha ▸ big⟩)
  · rw [ha,hb] at edge
    obtain ⟨x,hx,y,hy,xy⟩ := edge
    exact Or.inr (Or.inr ⟨a,b,x,y,ne,absent,hx,hy,xy⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/opg-seymours-self-minor-conjecture.R2.H2.R2.lean#L64-L79 (via LTS Wiki)
theorem railInterval {V : Type*} (G : SimpleGraph V) (r : ℕ → V)
    (rail : ∀ n, G.Adj (r n) (r (n+1))) {l h : ℕ} (nonempty : l < h) :
    (G.induce (r '' Set.Ico l h)).Connected := by
  let S := r '' Set.Ico l h
  let x (i : ℕ) (lo : l ≤ i) (hi : i < h) : S := ⟨r i,i,⟨lo,hi⟩,rfl⟩
  have path (i : ℕ) (lo : l ≤ i) (hi : i < h) :
      (G.induce S).Reachable (x l le_rfl nonempty) (x i lo hi) := by
    induction i, lo using Nat.le_induction with
    | base => exact .rfl
    | succ i hlo ih =>
      have step : (G.induce S).Adj (x i hlo (by omega)) (x (i+1) (by omega) hi) := rail i
      exact (ih (by omega)).trans step.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨x l le_rfl nonempty, ?_⟩
  rintro ⟨_, i, hi, rfl⟩
  exact path i hi.1 hi.2

/-- Keep every level up through the last pin in its own branch sets.
At later levels different horizontal edges can use different heights in
the same interval. Neither the width nor the number of edges is bounded. -/
theorem pinnedLayers {V : Type} (G : SimpleGraph V) (P : Finset V)
    (layers : ∃ (A : Type) (_ : Nonempty A) (p : ℕ × A ≃ V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a b, G.Adj (p (i,a)) (p (j,b)) → i = j ∨ a = b ∧ (i+1 = j ∨ j+1 = i)) ∧
      ∀ n k : ℕ, ∃ h > k+1, ∀ a b, G.Adj (p (n,a)) (p (n,b)) →
        ∃ m ∈ Set.Ico k h, G.Adj (p (m,a)) (p (m,b))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B ∧ ∀ x ∈ P, x ∈ B x := by
  classical
  obtain ⟨A,inh,p,rail,layer,cover⟩ := layers
  obtain ⟨N,bound⟩ := (P.finite_toSet.image (fun x => (p.symm x).1)).bddAbove
  choose stop hs using cover
  let c : ℕ → ℕ := Nat.rec 0 (fun i k => if i ≤ N then k+1 else stop i k)
  have nextCut (i : ℕ) : c (i+1) = if i ≤ N then c i + 1 else stop i (c i) := rfl
  have wide (i : ℕ) (hi : N < i) : c i + 1 < c (i+1) := by
    rw [nextCut,if_neg (not_le.mpr hi)]
    exact (hs i (c i)).1
  have mono : StrictMono c := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i ≤ N
    · rw [nextCut,if_pos hi]
      exact Nat.lt_succ_self _
    · exact (Nat.lt_succ_self _).trans (wide i (lt_of_not_ge hi))
  have early (i : ℕ) (hi : i ≤ N) : c i = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [nextCut,if_pos (show i ≤ N by omega),ih (by omega)]
  let I (i : ℕ) (a : A) := (fun m => p (m,a)) '' Set.Ico (c i) (c (i+1))
  let B (v : V) := I (p.symm v).1 (p.symm v).2
  have atP (i a) : B (p (i,a)) = I i a := by simp [B]
  have mem (i : ℕ) (a : A) (m : ℕ) (h : m ∈ Set.Ico (c i) (c (i+1))) :
      p (m,a) ∈ I i a := ⟨m,h,rfl⟩
  have start (i a) := mem i a (c i) ⟨le_rfl,mono (Nat.lt_succ_self i)⟩
  have pin (i a) (hi : i ≤ N) : p (i,a) ∈ I i a := by
    simpa only [early i hi] using start i a
  have link (i : ℕ) (a : A) :
      ∃ x ∈ I i a, ∃ y ∈ I (i+1) a, G.Adj x y := by
    have hi : c i < c (i+1) := mono (Nat.lt_succ_self i)
    refine ⟨_,mem i a (c (i+1)-1) ⟨by omega,by omega⟩,_,start (i+1) a,?_⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ c (i+1) by omega)] using rail (c (i+1)-1) a
  refine ⟨B,⟨?_,?_,?_⟩,Or.inr (Or.inl ?_),?_⟩
  · intro v
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective v
    rw [atP]
    exact railInterval G (fun m => p (m,a)) (fun n => rail n a) (mono (Nat.lt_succ_self i))
  · intro u v ne
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective u
    obtain ⟨⟨j,b⟩,rfl⟩ := p.surjective v
    rw [atP,atP]
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,⟨sl,sh⟩,rfl⟩ ⟨t,⟨tl,th⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (p.injective eq)
    rcases lt_trichotomy i j with h | rfl | h
    · exact (not_lt_of_ge ((mono.monotone h).trans tl)) sh
    · exact ne rfl
    · exact (not_lt_of_ge ((mono.monotone h).trans sl)) th
  · intro u v e
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective u
    obtain ⟨⟨j,b⟩,rfl⟩ := p.surjective v
    rw [atP,atP]
    rcases layer i j a b e with rfl | ⟨rfl,hij⟩
    · by_cases hi : i ≤ N
      · exact ⟨_,pin i a hi,_,pin i b hi,e⟩
      obtain ⟨m,hm,em⟩ := (hs i (c i)).2 a b e
      have eq : c (i+1) = stop i (c i) := by rw [nextCut,if_neg hi]
      rw [← eq] at hm
      exact ⟨_,mem i a m hm,_,mem i b m hm,em⟩
    · rcases hij with rfl | rfl
      · exact link i a
      · obtain ⟨x,hx,y,hy,xy⟩ := link j a
        exact ⟨y,hy,x,hx,xy.symm⟩
  · obtain ⟨a⟩ := inh
    let i := N+1
    refine ⟨p (i,a),?_⟩
    rw [atP]
    refine ⟨_,start i a,_,mem i a (c i+1) ⟨Nat.le_succ _,wide i (Nat.lt_succ_self _)⟩,?_⟩
    exact fun h => (Nat.ne_of_lt (Nat.lt_succ_self _)) (congrArg Prod.fst (p.injective h))
  · intro x hx
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective x
    rw [atP]
    apply pin
    exact bound ⟨p (i,a),hx,by simp⟩

/-- Bounded disjoint ray packing. On each finite ball construct a model
pinning the centre and the requested vertices inside the ball. The
diameter bound K v, measured in the host graph, is independent of the
ball radius. The defect at w, a or the pair a,b must stay localized. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) → Nonempty (Unique G.end) →
    (¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, G.Adj (r (i,n)) (r (i,n+1))) →
    ∀ P : Finset V, ∃ (o a b w : V) (K : V → ℕ), ∀ n : ℕ, ∃ X : V → Set V,
      o ∈ X o ∧
      (∀ v, G.dist v o ≤ n →
        (G.induce (X v)).Connected ∧ (v ∈ P → v ∈ X v) ∧
        ∀ x ∈ X v, ∀ y ∈ X v, G.dist x y ≤ K v) ∧
      (∀ u, G.dist u o ≤ n → ∀ v, G.dist v o ≤ n →
        (u ≠ v → Disjoint (X u) (X v)) ∧
        (G.Adj u v → ∃ x ∈ X u, ∃ y ∈ X v, G.Adj x y)) ∧
      ((∀ u, G.dist u o ≤ n → w ∉ X u) ∨ (X a).Nontrivial ∨
        (a ≠ b ∧ ¬ G.Adj a b ∧ ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y))

/-- Unbounded disjoint ray packing. The same finite tests suffice, with
the case of recurrent horizontal layers already discharged. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) → Nonempty (Unique G.end) →
    (∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, G.Adj (r (i,n)) (r (i,n+1))) →
    (¬ ∃ (A : Type) (_ : Nonempty A) (p : ℕ × A ≃ V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a b, G.Adj (p (i,a)) (p (j,b)) → i = j ∨ a = b ∧ (i+1 = j ∨ j+1 = i)) ∧
      ∀ n k : ℕ, ∃ h > k+1, ∀ a b, G.Adj (p (n,a)) (p (n,b)) →
        ∃ m ∈ Set.Ico k h, G.Adj (p (m,a)) (p (m,b))) →
    ∀ P : Finset V, ∃ (o a b w : V) (K : V → ℕ), ∀ n : ℕ, ∃ X : V → Set V,
      o ∈ X o ∧
      (∀ v, G.dist v o ≤ n →
        (G.induce (X v)).Connected ∧ (v ∈ P → v ∈ X v) ∧
        ∀ x ∈ X v, ∀ y ∈ X v, G.dist x y ≤ K v) ∧
      (∀ u, G.dist u o ≤ n → ∀ v, G.dist v o ≤ n →
        (u ≠ v → Disjoint (X u) (X v)) ∧
        (G.Adj u v → ∃ x ∈ X u, ∃ y ∈ X v, G.Adj x y)) ∧
      ((∀ u, G.dist u o ≤ n → w ∉ X u) ∨ (X a).Nontrivial ∨
        (a ≠ b ∧ ¬ G.Adj a b ∧ ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y))

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3.H1 := by
  intro thin thick V _ _ G conn loc one P
  by_cases pack : ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, G.Adj (r (i,n)) (r (i,n+1))
  · by_cases layers : ∃ (A : Type) (_ : Nonempty A) (p : ℕ × A ≃ V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a b, G.Adj (p (i,a)) (p (j,b)) → i = j ∨ a = b ∧ (i+1 = j ∨ j+1 = i)) ∧
      ∀ n k : ℕ, ∃ h > k+1, ∀ a b, G.Adj (p (n,a)) (p (n,b)) →
        ∃ m ∈ Set.Ico k h, G.Adj (p (m,a)) (p (m,b))
    · exact pinnedLayers G P layers
    · exact compactModel G conn loc P (thick V G conn loc one pack layers P)
  · exact compactModel G conn loc P (thin V G conn loc one pack P)

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R3_H1_R1
