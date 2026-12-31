import OMAReductions.R_longest_path_longest_cycle_common_vertices_k_connected_R1
import Mathlib

/-!
# A longest path and a longest cycle share at least k vertices, for connectivity k from 4 to 7

Theorem 1 of X. Zhan, Intersection of a longest path and a longest cycle in a k-connected graph,
arXiv 2612.14683 (December 2026). No priority is claimed.

As in the article, the ends of the path are joined by a formal edge whose weight is the length of the
cycle minus the length of the path, so that the path and the cycle become two closed runs of the same
maximum weight. The common vertices cut both into tracks. If there were fewer than k of them, a
shortest connection between two occupied tracks would allow exchanges that give a heavier closed run.
The exchanges needed for each order in which the cycle visits the common vertices are listed in a
table of certificates, made by our own program and checked here by the kernel.

Credit: proof and Lean text written by GPT-6.3 Astra; plan and assembly by Claude Opus 5.6.
-/

section
namespace Zhan
open OMA.S_longest_path_longest_cycle_common_vertices_k_connected

/- Positive-length chains. A payment can use the formal edge in either direction. -/
structure World (n : ℕ) where
  G : SimpleGraph (Fin n)
  a : Fin n
  b : Fin n
  toll : ℤ
  cap : ℤ

variable {n : ℕ}

def setup (G : SimpleGraph (Fin n)) (a b : Fin n) (p c : ℕ) : World n :=
  ⟨G, a, b, (c : ℤ) - p, c⟩

def Pay (D : World n) (x y : Fin n) (w : ℤ) : Prop :=
  (D.G.Adj x y ∧ w = 1) ∨
  (((x = D.a ∧ y = D.b) ∨ (x = D.b ∧ y = D.a)) ∧ w = D.toll)

inductive Run (D : World n) : Fin n → List (Fin n) → Fin n → ℤ → Prop
  | edge {x y w} : Pay D x y w → Run D x [] y w
  | step {x y z L w q} : Pay D x y w → Run D y L z q → Run D x (y :: L) z (w + q)

def Ring (D : World n) (X : List (Fin n)) : Prop :=
  X.Nodup ∧ ∃ x L, X = x :: L ∧ Run D x L x D.cap

def Ceiling (D : World n) : Prop :=
  ∀ x L w, (x :: L).Nodup → Run D x L x w → w ≤ D.cap

def SplitLaw : Prop :=
  ∀ {n} (D : World n) (x y z : Fin n) (L R : List (Fin n)) (w : ℤ),
    Run D x (L ++ z :: R) y w ↔
      ∃ p q, Run D x L z p ∧ Run D z R y q ∧ w = p + q

def ReverseLaw : Prop :=
  SplitLaw → ∀ {n} (D : World n) (x y : Fin n) (L : List (Fin n)) (w : ℤ),
    Run D x L y w → Run D y L.reverse x w

def InputLaw : Prop :=
  ∀ {n} {G : SimpleGraph (Fin n)} {a b u : Fin n} (p : G.Walk a b) (c : G.Walk u u),
    IsLongestPath G p → IsLongestCycle G c → 5 ≤ c.length → c.length ≤ p.length + 1 →
    ∃ X Y, Ring (setup G a b p.length c.length) X ∧
      Ring (setup G a b p.length c.length) Y ∧
      X.toFinset = p.support.toFinset ∧ Y.toFinset = c.support.toFinset

def CeilingLaw : Prop :=
  SplitLaw → ∀ {n} {G : SimpleGraph (Fin n)} {a b u : Fin n} (p : G.Walk a b) (c : G.Walk u u),
    IsLongestPath G p → IsLongestCycle G c → 5 ≤ c.length → c.length ≤ p.length + 1 →
    Ceiling (setup G a b p.length c.length)

/- The order of the starts is also the order of the parts. -/
def links {α : Type} (xs : List α) : List (α × α) :=
  xs.zip (xs.tail ++ xs.take 1)

structure Part (n : ℕ) where
  src : Fin n
  dst : Fin n
  mid : List (Fin n)
  cost : ℤ

def ends (p : Part n) := (p.src, p.dst)

def Realizes (D : World n) (L : List (Part n)) : Prop :=
  ∀ p ∈ L, Run D p.src p.mid p.dst p.cost

structure Slice (D : World n) (S : Finset (Fin n)) (v : Fin n)
    (X : List (Fin n)) (L : List (Part n)) : Prop where
  first : (L.map Part.src).head? = some v
  unique : (L.map Part.src).Nodup
  sites : (L.map Part.src).toFinset = S
  chain : L.map ends = links (L.map Part.src)
  runs : Realizes D L
  total : (L.map Part.cost).sum = D.cap
  vertices : ((L.map Part.src) ++ L.flatMap Part.mid).Perm X

def CutLaw : Prop :=
  SplitLaw → ∀ {n} (D : World n) (S : Finset (Fin n)) (v : Fin n) (X : List (Fin n)),
    Ring D X → S ⊆ X.toFinset → v ∈ S → ∃ L, Slice D S v X L

abbrev Edges := List (ℕ × ℕ)
abbrev Ids := List ℕ

def shape (o : Ids) : Edges := links (List.range o.length) ++ links o

def Order (t : ℕ) (o : Ids) : Prop :=
  ∃ l, o = 0 :: l ∧ l.Perm (List.range' 1 (t - 1))

def Sites (S : Finset (Fin n)) (s : ℕ → Fin n) : Prop :=
  (∀ i < S.card, s i ∈ S) ∧
  ∀ i < S.card, ∀ j < S.card, s i = s j → i = j

structure Collection (D : World n) (S : Finset (Fin n)) (L : List (Part n)) : Prop where
  runs : Realizes D L
  unique : (L.flatMap Part.mid).Nodup
  outside : ∀ x ∈ L.flatMap Part.mid, x ∉ S
  total : (L.map Part.cost).sum = 2 * D.cap

def liftEnds {α : Type} (f : ℕ → α) (e : ℕ × ℕ) := (f e.1, f e.2)

def Labelled (S : Finset (Fin n)) (L : List (Part n)) (o : Ids) : Prop :=
  ∃ s, Sites S s ∧ L.map ends = (shape o).map (liftEnds s)

def PairLaw : Prop :=
  ∀ {n} (D : World n) (S : Finset (Fin n)) (v : Fin n) (X Y : List (Fin n))
    (L R : List (Part n)),
    3 ≤ S.card → X.Nodup → Y.Nodup → S = X.toFinset ∩ Y.toFinset →
    Slice D S v X L → Slice D S v Y R →
    Collection D S (L ++ R) ∧ ∃ o, Order S.card o ∧ Labelled S (L ++ R) o

/- The small table can rename vertices, permute parts and reverse parts. -/
def sortEnds {α : Type} [LinearOrder α] (e : α × α) : α × α :=
  (min e.1 e.2, max e.1 e.2)

def relabelOK (t : ℕ) (o z r : Ids) : Bool :=
  (z.length == t) && ((shape z).length == 2 * t) &&
  (shape z).all (fun e => decide (e.1 < t) && decide (e.2 < t)) &&
  r.isPerm (List.range t) &&
  ((shape z).map (fun e => sortEnds (liftEnds (fun i => r.getD i 0) e))).isPerm
    ((shape o).map sortEnds)

def atId (E : Edges) (i : ℕ) := E.getD i (0, 0)

structure MatchParts (S : Finset (Fin n)) (L : List (Part n)) (E : Edges) : Prop where
  size : E.length = 2 * S.card
  bounds : ∀ i < E.length, (atId E i).1 < S.card ∧ (atId E i).2 < S.card
  placement : ∃ s, Sites S s ∧
    (L.map (fun p => sortEnds (ends p))).Perm (E.map (fun e => sortEnds (liftEnds s e)))

def RenameLaw : Prop :=
  ∀ {n} (S : Finset (Fin n)) (L : List (Part n)) (o z r : Ids),
    Labelled S L o → relabelOK S.card o z r = true → MatchParts S L (shape z)

structure Data (n : ℕ) where
  site : ℕ → Fin n
  inside : ℕ → List (Fin n)
  cost : ℕ → ℤ

def weight (B : Data n) (p : Ids) : ℤ := (p.map B.cost).sum

structure Board (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n) : Prop where
  size : E.length = 2 * S.card
  sites : Sites S B.site
  bounds : ∀ i < E.length, (atId E i).1 < S.card ∧ (atId E i).2 < S.card
  runs : ∀ i < E.length,
    Run D (B.site (atId E i).1) (B.inside i) (B.site (atId E i).2) (B.cost i)
  unique : ∀ i < E.length, (B.inside i).Nodup
  outside : ∀ i < E.length, ∀ x ∈ B.inside i, x ∉ S
  apart : ∀ i < E.length, ∀ j < E.length, i ≠ j →
    ∀ x ∈ B.inside i, x ∉ B.inside j
  total : weight B (List.range E.length) = 2 * D.cap
  empty : ∀ i < E.length, B.inside i = [] → B.cost i ≤ 1

def IndexLaw : Prop :=
  SplitLaw → ReverseLaw → ∀ {n} (D : World n) (S : Finset (Fin n)) (L : List (Part n))
    (E : Edges), D.toll ≤ 1 → Collection D S L → MatchParts S L E →
    ∃ B, Board D S E B

/- The road checker infers orientation from the current site. -/
def road (E : Edges) (v : ℕ) : Ids → Ids → ℕ → Ids → Bool
  | seen, _, u, [] => (u == v) && !(seen.contains u)
  | seen, used, u, i :: p =>
    let e := atId E i
    decide (i < E.length) && !(seen.contains u) && !(used.contains i) &&
    ((u == e.1) || (u == e.2)) &&
    road E v (u :: seen) (i :: used) (if u == e.1 then e.2 else e.1) p

def tour (E : Edges) : Ids → Bool
  | [] => false
  | i :: p =>
    let e := atId E i
    decide (i < E.length) && !(p.contains i) && road E e.2 [] [] e.1 p

def Chord (D : World n) (S : Finset (Fin n)) (B : Data n)
    (u v : ℕ) (p : Ids) (w : ℤ) : Prop :=
  ∃ L, Run D (B.site u) L (B.site v) w ∧ L.Nodup ∧
    (∀ x ∈ L, x ∉ S) ∧ (∀ i ∈ p, ∀ x ∈ L, x ∉ B.inside i)

def RoadLaw : Prop :=
  SplitLaw → ReverseLaw → ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges)
    (B : Data n) (u v : ℕ) (p : Ids), Board D S E B → Ceiling D →
    u < S.card → v < S.card → road E v [] [] u p = true →
    p.Nodup ∧ (∀ i ∈ p, i < E.length) ∧
      ∀ w, Chord D S B u v p w → weight B p + w ≤ D.cap

def TourLaw : Prop :=
  SplitLaw → ReverseLaw → RoadLaw →
  ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n) (p : Ids),
    Board D S E B → Ceiling D → tour E p = true →
    p.Nodup ∧ (∀ i ∈ p, i < E.length) ∧ weight B p ≤ D.cap

/- Row i of A contains all j for which we will use connectors from i to j. -/
abbrev Rows := List Ids

def asks (A : Rows) (i j : ℕ) := (A.getD i []).contains j

def Request (E : Edges) (A : Rows) (i j : ℕ) : Prop :=
  i < E.length ∧ j ∈ A.getD i []

def Legal (E : Edges) (A : Rows) : Prop :=
  ∀ i j, Request E A i j → j < E.length ∧ i ≠ j

def avoid (A : Rows) (i : ℕ) (M : Ids) : Ids :=
  M.filter fun j => !(asks A i j || asks A j i)

def pool (E : Edges) (A : Rows) (i j : ℕ) : Ids :=
  avoid A j (avoid A i (List.range E.length))

def Indep (A : Rows) (F : ℕ → Prop) : Prop :=
  ∀ i j, F i → F j → j ∉ A.getD i []

def Fits (F : ℕ → Prop) (M : Ids) : Prop := ∀ i, F i → i ∈ M

inductive Tree (α : Type) where
  | leaf (value : α)
  | ask (i : ℕ) (no yes : Tree α)

def checkTree {α : Type} (A : Rows) (test : Ids → α → Bool) : Ids → Tree α → Bool
  | M, .leaf value => test M value
  | M, .ask i no yes =>
    checkTree A test (M.filter fun j => j != i) no && checkTree A test (avoid A i M) yes

def BranchLaw : Prop :=
  ∀ {α : Type} (A : Rows) (test : Ids → α → Bool) (M : Ids) (tr : Tree α) (F : ℕ → Prop),
    Indep A F → Fits F M → checkTree A test M tr = true →
    ∃ N value, Fits F N ∧ test N value = true

def coverTest (E : Edges) (M p : Ids) : Bool :=
  tour E p && (2 * p.length == E.length) && M.all (fun i => p.contains i)

def Occupied (B : Data n) (i : ℕ) : Prop := B.inside i ≠ []

def OccupancyLaw : Prop :=
  SplitLaw → ReverseLaw → RoadLaw → TourLaw → BranchLaw →
  ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n)
    (A : Rows) (tr : Tree Ids), Board D S E B → Ceiling D → (S.card : ℤ) < D.cap →
    Legal E A → checkTree A (coverTest E) (List.range E.length) tr = true →
    ∃ i j, Request E A i j ∧ Occupied B i ∧ Occupied B j

structure Bridge (n : ℕ) where
  x : Fin n
  y : Fin n
  mid : List (Fin n)
  cost : ℤ

def Hit (E : Edges) (B : Data n) (Q : Bridge n) (h : ℕ) : Prop :=
  h < E.length ∧ ∃ x ∈ Q.mid, x ∈ B.inside h

structure Clean (D : World n) (S : Finset (Fin n)) (B : Data n)
    (i j : ℕ) (Q : Bridge n) : Prop where
  left : Q.x ∈ B.inside i
  right : Q.y ∈ B.inside j
  run : Run D Q.x Q.mid Q.y Q.cost
  positive : 0 < Q.cost
  unique : (Q.x :: (Q.mid ++ [Q.y])).Nodup
  outside : ∀ x ∈ Q.mid, x ∉ S
  misses : ∀ x ∈ Q.mid, x ∉ B.inside i ∧ x ∉ B.inside j

def ShortestLaw : Prop :=
  ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n) (A : Rows),
    Board D S E B → (D.G.induce ((S : Set (Fin n))ᶜ)).Connected → Legal E A →
    (∃ i j, Request E A i j ∧ Occupied B i ∧ Occupied B j) →
    ∃ i j Q, Request E A i j ∧ Clean D S B i j Q ∧
      Indep A (Hit E B Q) ∧ Fits (Hit E B Q) (pool E A i j)

def turn (e : ℕ × ℕ) (flip : Bool) := if flip then e.swap else e

def HalvesLaw : Prop :=
  SplitLaw → ReverseLaw →
  ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n)
    (i j : ℕ) (Q : Bridge n) (flip : Bool) (p q : Ids),
    Board D S E B → i < E.length → j < E.length → i ≠ j → Clean D S B i j Q →
    (∀ h ∈ p ++ q, h < E.length ∧ h ≠ i ∧ h ≠ j ∧ ¬ Hit E B Q h) →
    ∃ w z, Chord D S B (atId E i).1 (turn (atId E j) flip).1 p w ∧
      Chord D S B (atId E i).2 (turn (atId E j) flip).2 q z ∧
      B.cost i + B.cost j < w + z

/- Each leaf supplies two roads and zero or two uncut tours. -/
structure Trade where
  flip : Bool
  p : Ids
  q : Ids
  extra : List Ids

def tradeTest (E : Edges) (i j : ℕ) (M : Ids) (T : Trade) : Bool :=
  let a := atId E i
  let b := turn (atId E j) T.flip
  let ids := List.range E.length
  road E b.1 [] [] a.1 T.p && road E b.2 [] [] a.2 T.q &&
  (T.p ++ T.q).all (fun h => h != i && h != j && !(M.contains h)) &&
  (T.extra.isEmpty || T.extra.length == 2) && T.extra.all (tour E) &&
  (i :: j :: (T.p ++ T.q ++ T.extra.flatten)).isPerm
    (if T.extra.isEmpty then ids else ids ++ ids)

def ExchangeLaw : Prop :=
  SplitLaw → ReverseLaw → RoadLaw → TourLaw → HalvesLaw →
  ∀ {n} (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n)
    (i j : ℕ) (Q : Bridge n) (M : Ids) (T : Trade),
    Board D S E B → Ceiling D → i < E.length → j < E.length → i ≠ j →
    Clean D S B i j Q → Fits (Hit E B Q) M → tradeTest E i j M T = true → False

def requests (E : Edges) (A : Rows) : Edges :=
  (List.range E.length).flatMap (fun i => (A.getD i []).map (fun j => (i, j)))

def checkPairs (E : Edges) (A : Rows) : Edges → List (Tree Trade) → Bool
  | [], [] => true
  | (i, j) :: ps, tr :: ts =>
    decide (j < E.length) && i != j &&
    checkTree A (tradeTest E i j) (pool E A i j) tr && checkPairs E A ps ts
  | _, _ => false

def Checked (E : Edges) : Prop :=
  ∃ (A : Rows) (tr : Tree Ids) (ts : List (Tree Trade)),
    checkTree A (coverTest E) (List.range E.length) tr = true ∧
    checkPairs E A (requests E A) ts = true

def ReadLaw : Prop :=
  ∀ (E : Edges) (A : Rows) (ts : List (Tree Trade)),
    checkPairs E A (requests E A) ts = true → Legal E A ∧
    ∀ i j, Request E A i j →
      ∃ tr, checkTree A (tradeTest E i j) (pool E A i j) tr = true

def TableLaw : Prop :=
  ∀ t, 3 ≤ t → t ≤ 6 → ∀ o, Order t o →
    ∃ z r, relabelOK t o z r = true ∧ Checked (shape z)

end Zhan
end

section
namespace Zhan
open OMA.R_longest_path_longest_cycle_common_vertices_k_connected_R1

theorem h1_of_laws :
    SplitLaw → ReverseLaw → InputLaw → CeilingLaw → CutLaw → PairLaw →
    RenameLaw → IndexLaw → RoadLaw → TourLaw → BranchLaw → OccupancyLaw →
    ShortestLaw → HalvesLaw → ExchangeLaw → ReadLaw → TableLaw → H1 := by
  intro splitRun revRun input ceiling cut pair rename index roadBound tourBound
    branch occupancy shortest halves exchange readPage table n k hk hk7 G conn
    _ a b u p c hp hc hlow hhigh _ hthree
  let S := p.support.toFinset ∩ c.support.toFinset
  let D := setup G a b p.length c.length
  change 3 ≤ S.card at hthree
  change k ≤ S.card
  refine le_of_not_gt ?_
  intro small
  have hsix : S.card ≤ 6 := by omega
  have hfive : 5 ≤ c.length := by omega
  have htoll : D.toll ≤ 1 := by
    change (c.length : ℤ) - p.length ≤ 1
    omega
  have hcap : (S.card : ℤ) < D.cap := by
    change (S.card : ℤ) < (c.length : ℤ)
    omega
  have hmax : Ceiling D := ceiling splitRun p c hp hc hfive hhigh
  obtain ⟨X,Y,hX,hY,hred,hblue⟩ := input p c hp hc hfive hhigh
  have heq : S = X.toFinset ∩ Y.toFinset := by rw [hred, hblue]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨L,hL⟩ := cut splitRun D S v X hX (by rw [heq]; exact Finset.inter_subset_left) hv
  obtain ⟨R,hR⟩ := cut splitRun D S v Y hY (by rw [heq]; exact Finset.inter_subset_right) hv
  obtain ⟨tracks,o,ord,labels⟩ := pair D S v X Y L R hthree hX.1 hY.1 heq hL hR
  obtain ⟨z,r,hr,A,cover,ts,hcover,hpairs⟩ := table S.card hthree hsix o ord
  let E := shape z
  have matched : MatchParts S (L ++ R) E := rename S (L ++ R) o z r labels hr
  obtain ⟨B,board⟩ := index splitRun revRun D S (L ++ R) E htoll tracks matched
  obtain ⟨legal,certs⟩ := readPage E A ts hpairs
  have occupied := occupancy splitRun revRun roadBound tourBound branch
    D S E B A cover board hmax hcap legal hcover
  obtain ⟨i,j,Q,req,clean,indep,fits⟩ :=
    shortest D S E B A board (conn.2 S small) legal occupied
  obtain ⟨hj,hij⟩ := legal i j req
  obtain ⟨tr,htr⟩ := certs i j req
  obtain ⟨M,T,hM,hT⟩ :=
    branch A (tradeTest E i j) (pool E A i j) tr (Hit E B Q) indep fits htr
  exact exchange splitRun revRun roadBound tourBound halves D S E B i j Q M T
    board hmax req.1 hj hij clean hM hT

end Zhan
end

section
-- Generated with emit.py from certificates.json.
namespace Zhan

private def rows012 : Rows := [[3,4,5],[3,4,5],[3,4,5],[],[],[]]
private def cover012 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.leaf [3,5,4]) (.leaf [0,2,1])) (.leaf [0,2,1])) (.leaf [0,2,1]))
private def trades012 : List (Tree Trade) :=
  [(.leaf ⟨true,[5,4],[1,2],[]⟩),
   (.leaf ⟨false,[5,1],[3,2],[]⟩),
   (.leaf ⟨false,[3,4],[1,2],[]⟩),
   (.leaf ⟨false,[4,5],[2,0],[]⟩),
   (.leaf ⟨true,[3,5],[2,0],[]⟩),
   (.leaf ⟨false,[3,2],[4,0],[]⟩),
   (.leaf ⟨false,[4,0],[5,1],[]⟩),
   (.leaf ⟨false,[5,3],[0,1],[]⟩),
   (.leaf ⟨true,[4,3],[0,1],[]⟩)]
private theorem page012 : Checked (shape [0,1,2]) :=
  ⟨rows012, cover012, trades012, by decide +kernel, by decide +kernel⟩

private def rows0123 : Rows := [[4,5,7],[4,5,6],[5,6,7],[4,6,7],[],[],[],[]]
private def cover0123 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.leaf [4,7,6,5]) (.leaf [0,3,2,5])) (.leaf [3,2,1,4])) (.ask 7 (.leaf [3,2,1,4]) (.leaf [0,7,2,1]))) (.ask 6 (.leaf [0,3,2,1]) (.leaf [0,3,6,1])))
private def trades0123 : List (Tree Trade) :=
  [(.ask 2 (.leaf ⟨true,[3,2,1],[1,2,3],[[0,7,6,5],[4,7,6,5]]⟩) (.leaf ⟨true,[3,6,1],[1,6,3],[[0,7,2,5],[4,7,2,5]]⟩)),
   (.leaf ⟨false,[7,2,1],[4,7,2],[[0,3,6,1],[3,6,5,4]]⟩),
   (.leaf ⟨false,[4,5,2],[5,2,3],[[0,3,6,1],[4,7,6,1]]⟩),
   (.leaf ⟨false,[5,6,3],[6,3,0],[[0,7,2,1],[4,7,2,5]]⟩),
   (.ask 3 (.leaf ⟨true,[0,3,2],[2,3,0],[[4,7,6,1],[4,7,6,5]]⟩) (.leaf ⟨true,[0,7,2],[2,7,0],[[3,6,1,4],[3,6,5,4]]⟩)),
   (.leaf ⟨false,[4,3,2],[5,4,3],[[0,7,2,1],[0,7,6,5]]⟩),
   (.leaf ⟨false,[6,7,0],[7,0,1],[[3,2,1,4],[3,6,5,4]]⟩),
   (.ask 0 (.leaf ⟨true,[1,0,3],[3,0,1],[[4,7,2,5],[4,7,6,5]]⟩) (.leaf ⟨true,[1,4,3],[3,4,1],[[0,7,2,5],[0,7,6,5]]⟩)),
   (.leaf ⟨false,[5,0,3],[6,5,0],[[3,2,1,4],[4,7,6,1]]⟩),
   (.leaf ⟨false,[6,1,0],[7,6,1],[[0,3,2,5],[4,7,2,5]]⟩),
   (.leaf ⟨false,[7,4,1],[4,1,2],[[0,3,2,5],[0,7,6,5]]⟩),
   (.ask 1 (.leaf ⟨true,[2,1,0],[0,1,2],[[3,6,5,4],[4,7,6,5]]⟩) (.leaf ⟨true,[2,5,0],[0,5,2],[[3,6,1,4],[4,7,6,1]]⟩))]
private theorem page0123 : Checked (shape [0,1,2,3]) :=
  ⟨rows0123, cover0123, trades0123, by decide +kernel, by decide +kernel⟩

private def rows0132 : Rows := [[4,5,6,7],[4,5,6,7],[4,5,6,7],[4,5,6,7],[],[],[],[]]
private def cover0132 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.leaf [4,7,6,5]) (.leaf [0,3,2,1])) (.leaf [0,3,2,1])) (.leaf [0,3,2,1])) (.leaf [0,3,2,1]))
private def trades0132 : List (Tree Trade) :=
  [(.leaf ⟨true,[7,6,5],[1,2,3],[]⟩),
   (.leaf ⟨false,[3,6,1],[4,7,2],[]⟩),
   (.leaf ⟨false,[7,1,5],[4,3,2],[]⟩),
   (.leaf ⟨false,[4,5,6],[1,2,3],[]⟩),
   (.leaf ⟨false,[5,6,7],[2,3,0],[]⟩),
   (.leaf ⟨true,[4,7,6],[2,3,0],[]⟩),
   (.leaf ⟨true,[4,3,2],[7,0,5],[]⟩),
   (.leaf ⟨false,[4,3,6],[2,5,0],[]⟩),
   (.leaf ⟨false,[6,5,0],[3,7,1],[]⟩),
   (.leaf ⟨true,[1,4,3],[6,7,0],[]⟩),
   (.leaf ⟨false,[7,4,5],[3,0,1],[]⟩),
   (.leaf ⟨true,[6,5,4],[3,0,1],[]⟩),
   (.leaf ⟨false,[6,1,0],[7,2,5],[]⟩),
   (.leaf ⟨false,[6,7,4],[0,1,2],[]⟩),
   (.leaf ⟨true,[5,4,7],[0,1,2],[]⟩),
   (.leaf ⟨true,[6,1,4],[0,5,2],[]⟩)]
private theorem page0132 : Checked (shape [0,1,3,2]) :=
  ⟨rows0132, cover0132, trades0132, by decide +kernel, by decide +kernel⟩

private def rows01234 : Rows := [[5,6,9],[5,6,7],[6,7,8],[7,8,9],[5,8,9],[],[],[],[],[]]
private def cover01234 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.leaf [5,9,8,7,6]) (.leaf [0,4,3,7,6])) (.leaf [4,3,2,6,5])) (.ask 4 (.leaf [5,9,3,2,1]) (.leaf [4,3,2,6,5]))) (.ask 8 (.ask 9 (.leaf [4,3,2,1,5]) (.leaf [5,9,3,2,1])) (.leaf [0,9,8,2,1]))) (.ask 7 (.ask 8 (.leaf [0,4,3,2,1]) (.leaf [0,9,8,2,1])) (.leaf [0,4,8,7,1])))
private def trades01234 : List (Tree Trade) :=
  [(.ask 2 (.ask 3 (.leaf ⟨true,[4,3,2,1],[1,2,3,4],[[0,9,8,7,6],[5,9,8,7,6]]⟩) (.leaf ⟨true,[4,8,7,1],[1,7,8,4],[[0,9,3,2,6],[5,9,3,2,6]]⟩)) (.leaf ⟨true,[4,8,7,1],[1,7,8,4],[[0,9,3,2,6],[5,9,3,2,6]]⟩)),
   (.ask 3 (.leaf ⟨false,[9,3,2,1],[5,9,3,2],[[0,4,8,7,1],[4,8,7,6,5]]⟩) (.leaf ⟨false,[9,8,2,1],[5,9,8,2],[[0,4,3,7,1],[4,3,7,6,5]]⟩)),
   (.ask 2 (.leaf ⟨false,[5,6,2,3],[6,2,3,4],[[0,4,8,7,1],[5,9,8,7,1]]⟩) (.leaf ⟨false,[5,6,7,3],[6,7,3,4],[[0,4,8,2,1],[5,9,8,2,1]]⟩)),
   (.ask 3 (.leaf ⟨false,[6,7,3,4],[7,3,4,0],[[0,9,8,2,1],[5,9,8,2,6]]⟩) (.leaf ⟨false,[6,7,8,4],[7,8,4,0],[[0,9,3,2,1],[5,9,3,2,6]]⟩)),
   (.ask 3 (.ask 4 (.leaf ⟨true,[0,4,3,2],[2,3,4,0],[[5,9,8,7,1],[5,9,8,7,6]]⟩) (.leaf ⟨true,[0,9,8,2],[2,8,9,0],[[4,3,7,1,5],[4,3,7,6,5]]⟩)) (.leaf ⟨true,[0,9,8,2],[2,8,9,0],[[4,3,7,1,5],[4,3,7,6,5]]⟩)),
   (.ask 4 (.leaf ⟨false,[5,4,3,2],[6,5,4,3],[[0,9,8,2,1],[0,9,8,7,6]]⟩) (.leaf ⟨false,[5,9,3,2],[6,5,9,3],[[0,4,8,2,1],[0,4,8,7,6]]⟩)),
   (.ask 4 (.leaf ⟨false,[7,8,4,0],[8,4,0,1],[[5,9,3,2,1],[5,9,3,7,6]]⟩) (.leaf ⟨false,[7,8,9,0],[8,9,0,1],[[4,3,2,1,5],[4,3,7,6,5]]⟩)),
   (.ask 0 (.ask 4 (.leaf ⟨true,[1,0,4,3],[3,4,0,1],[[5,9,8,2,6],[5,9,8,7,6]]⟩) (.leaf ⟨true,[1,5,9,3],[3,9,5,1],[[0,4,8,2,6],[0,4,8,7,6]]⟩)) (.leaf ⟨true,[1,5,9,3],[3,9,5,1],[[0,4,8,2,6],[0,4,8,7,6]]⟩)),
   (.ask 0 (.leaf ⟨false,[6,0,4,3],[7,6,0,4],[[5,9,3,2,1],[5,9,8,7,1]]⟩) (.leaf ⟨false,[6,5,4,3],[7,6,5,4],[[0,9,3,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.leaf ⟨false,[8,9,0,1],[9,0,1,2],[[4,3,2,6,5],[4,8,7,6,5]]⟩) (.leaf ⟨false,[8,9,5,1],[9,5,1,2],[[0,4,3,2,6],[0,4,8,7,6]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[2,1,0,4],[4,0,1,2],[[5,9,3,7,6],[5,9,8,7,6]]⟩) (.leaf ⟨true,[2,6,5,4],[4,5,6,2],[[0,9,3,7,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[2,6,5,4],[4,5,6,2],[[0,9,3,7,1],[0,9,8,7,1]]⟩)),
   (.ask 1 (.leaf ⟨false,[7,1,0,4],[8,7,1,0],[[4,3,2,6,5],[5,9,8,2,6]]⟩) (.leaf ⟨false,[7,6,0,4],[8,7,6,0],[[4,3,2,1,5],[5,9,8,2,1]]⟩)),
   (.ask 2 (.leaf ⟨false,[8,2,1,0],[9,8,2,1],[[0,4,3,7,6],[5,9,3,7,6]]⟩) (.leaf ⟨false,[8,7,1,0],[9,8,7,1],[[0,4,3,2,6],[5,9,3,2,6]]⟩)),
   (.ask 1 (.leaf ⟨false,[9,5,1,2],[5,1,2,3],[[0,4,3,7,6],[0,9,8,7,6]]⟩) (.leaf ⟨false,[9,5,6,2],[5,6,2,3],[[0,4,3,7,1],[0,9,8,7,1]]⟩)),
   (.ask 1 (.ask 2 (.leaf ⟨true,[3,2,1,0],[0,1,2,3],[[4,8,7,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[3,7,6,0],[0,6,7,3],[[4,8,2,1,5],[5,9,8,2,1]]⟩)) (.leaf ⟨true,[3,7,6,0],[0,6,7,3],[[4,8,2,1,5],[5,9,8,2,1]]⟩))]
private theorem page01234 : Checked (shape [0,1,2,3,4]) :=
  ⟨rows01234, cover01234, trades01234, by decide +kernel, by decide +kernel⟩

private def rows01243 : Rows := [[5,6],[5,6],[7,8,9],[7,8,9],[7,8,9],[],[],[],[],[]]
private def cover01243 : Tree Ids :=
  (.ask 2 (.ask 3 (.ask 4 (.ask 0 (.ask 1 (.leaf [5,9,8,7,6]) (.leaf [0,9,8,7,1])) (.leaf [0,9,8,7,1])) (.ask 0 (.ask 1 (.leaf [4,3,2,6,5]) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1]))) (.ask 0 (.ask 1 (.leaf [4,3,2,6,5]) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1]))) (.ask 0 (.ask 1 (.leaf [4,3,2,6,5]) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])))
private def trades01243 : List (Tree Trade) :=
  [(.ask 2 (.ask 3 (.ask 4 (.leaf ⟨true,[4,3,2,1],[1,2,3,4],[[0,9,8,7,6],[5,9,8,7,6]]⟩) (.leaf ⟨true,[9,8,7,1],[1,7,8,9],[[0,4,3,2,6],[4,3,2,6,5]]⟩)) (.leaf ⟨true,[9,8,7,1],[1,7,8,9],[[0,4,3,2,6],[4,3,2,6,5]]⟩)) (.leaf ⟨true,[9,8,7,1],[1,7,8,9],[[0,4,3,2,6],[4,3,2,6,5]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,2,1],[5,4,3,2],[[0,9,8,7,1],[5,9,8,7,6]]⟩) (.leaf ⟨false,[9,8,7,1],[5,9,8,7],[[0,4,3,2,1],[4,3,2,6,5]]⟩)) (.leaf ⟨false,[9,8,7,1],[5,9,8,7],[[0,4,3,2,1],[4,3,2,6,5]]⟩)) (.leaf ⟨false,[9,8,7,1],[5,9,8,7],[[0,4,3,2,1],[4,3,2,6,5]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[6,2,3,4],[2,3,4,0],[[0,9,8,7,1],[5,9,8,7,6]]⟩) (.leaf ⟨false,[6,7,8,9],[7,8,9,0],[[0,4,3,2,1],[4,3,2,6,5]]⟩)) (.leaf ⟨false,[6,7,8,9],[7,8,9,0],[[0,4,3,2,1],[4,3,2,6,5]]⟩)) (.leaf ⟨false,[6,7,8,9],[7,8,9,0],[[0,4,3,2,1],[4,3,2,6,5]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨true,[0,4,3,2],[2,3,4,0],[[5,9,8,7,1],[5,9,8,7,6]]⟩) (.leaf ⟨true,[0,9,8,7],[7,8,9,0],[[4,3,2,1,5],[4,3,2,6,5]]⟩)) (.leaf ⟨true,[0,9,8,7],[7,8,9,0],[[4,3,2,1,5],[4,3,2,6,5]]⟩)) (.leaf ⟨true,[0,9,8,7],[7,8,9,0],[[4,3,2,1,5],[4,3,2,6,5]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[1,0,9,3],[3,4,0,1],[[4,8,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[6,5,9,3],[3,4,5,6],[[0,4,8,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[6,5,9,3],[3,4,5,6],[[0,4,8,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[1,0,4,3],[9,0,1,7],[[4,3,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[6,5,4,3],[9,5,6,7],[[0,4,3,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[6,5,4,3],[9,5,6,7],[[0,4,3,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[1,0,4,3],[3,7,1,0],[[4,8,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨false,[6,5,4,3],[3,7,6,5],[[0,4,8,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨false,[6,5,4,3],[3,7,6,5],[[0,4,8,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[2,1,0,4],[8,9,0,1],[[4,3,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[2,6,5,4],[8,9,5,6],[[0,4,3,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[2,6,5,4],[8,9,5,6],[[0,4,3,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[2,1,0,4],[4,0,1,2],[[5,9,3,7,6],[5,9,8,7,6]]⟩) (.leaf ⟨false,[2,6,5,4],[4,5,6,2],[[0,9,3,7,1],[0,9,8,7,1]]⟩)) (.leaf ⟨false,[2,6,5,4],[4,5,6,2],[[0,9,3,7,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[8,7,1,0],[4,0,1,2],[[4,3,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[8,7,6,5],[4,5,6,2],[[0,4,3,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[8,7,6,5],[4,5,6,2],[[0,4,3,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[3,9,0,1],[0,1,2,3],[[4,8,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨false,[3,9,5,6],[5,6,2,3],[[0,4,8,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨false,[3,9,5,6],[5,6,2,3],[[0,4,8,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[7,1,0,9],[0,1,2,3],[[4,3,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[7,6,5,9],[5,6,2,3],[[0,4,3,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[7,6,5,9],[5,6,2,3],[[0,4,3,2,1],[0,9,8,7,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[3,2,1,0],[0,1,7,3],[[4,8,2,6,5],[5,9,8,7,6]]⟩) (.leaf ⟨true,[3,2,6,5],[5,6,7,3],[[0,4,8,2,1],[0,9,8,7,1]]⟩)) (.leaf ⟨true,[3,2,6,5],[5,6,7,3],[[0,4,8,2,1],[0,9,8,7,1]]⟩))]
private theorem page01243 : Checked (shape [0,1,2,4,3]) :=
  ⟨rows01243, cover01243, trades01243, by decide +kernel, by decide +kernel⟩

private def rows01342 : Rows := [[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[],[],[],[],[]]
private def cover01342 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.leaf [5,9,8,7,6]) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1]))
private def trades01342 : List (Tree Trade) :=
  [(.leaf ⟨true,[9,8,7,6],[1,2,3,4],[]⟩),
   (.leaf ⟨false,[4,7,2,1],[5,9,8,3],[]⟩),
   (.leaf ⟨false,[4,8,1,6],[5,9,2,3],[]⟩),
   (.leaf ⟨false,[9,1,6,7],[5,4,3,2],[]⟩),
   (.leaf ⟨false,[5,6,7,8],[1,2,3,4],[]⟩),
   (.leaf ⟨false,[6,7,8,9],[2,3,4,0],[]⟩),
   (.leaf ⟨true,[5,9,8,7],[2,3,4,0],[]⟩),
   (.leaf ⟨false,[5,9,8,3],[2,6,0,4],[]⟩),
   (.leaf ⟨true,[5,4,7,2],[9,0,6,3],[]⟩),
   (.leaf ⟨false,[5,4,7,2],[8,3,6,0],[]⟩),
   (.leaf ⟨false,[8,7,6,0],[3,4,9,1],[]⟩),
   (.leaf ⟨true,[1,5,4,7],[3,8,9,0],[]⟩),
   (.leaf ⟨false,[1,5,4,3],[6,0,9,8],[]⟩),
   (.leaf ⟨false,[9,5,6,7],[3,4,0,1],[]⟩),
   (.leaf ⟨true,[8,7,6,5],[3,4,0,1],[]⟩),
   (.leaf ⟨false,[7,8,1,0],[4,9,2,6],[]⟩),
   (.leaf ⟨false,[7,8,9,5],[4,0,1,2],[]⟩),
   (.leaf ⟨true,[6,5,9,8],[4,0,1,2],[]⟩),
   (.leaf ⟨false,[2,1,5,4],[7,6,0,9],[]⟩),
   (.leaf ⟨false,[6,5,4,8],[7,2,1,0],[]⟩),
   (.leaf ⟨false,[7,2,1,0],[9,8,3,6],[]⟩),
   (.leaf ⟨false,[7,2,9,5],[0,1,8,3],[]⟩),
   (.leaf ⟨false,[8,9,5,6],[0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,6,5,9],[0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,2,1,5],[0,6,3,8],[]⟩)]
private theorem page01342 : Checked (shape [0,1,3,4,2]) :=
  ⟨rows01342, cover01342, trades01342, by decide +kernel, by decide +kernel⟩

private def rows02413 : Rows := [[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[5,6,7,8,9],[],[],[],[],[]]
private def cover02413 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.leaf [5,9,8,7,6]) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1])) (.leaf [0,4,3,2,1]))
private def trades02413 : List (Tree Trade) :=
  [(.leaf ⟨true,[9,8,7,6],[1,2,3,4],[]⟩),
   (.leaf ⟨false,[4,7,8,2],[1,5,9,3],[]⟩),
   (.leaf ⟨true,[5,6,3,8],[1,2,9,4],[]⟩),
   (.leaf ⟨false,[9,2,6,7],[1,5,4,3],[]⟩),
   (.leaf ⟨false,[5,6,7,8],[1,2,3,4],[]⟩),
   (.leaf ⟨true,[8,9,4,6],[2,3,7,0],[]⟩),
   (.leaf ⟨false,[7,3,9,5],[2,8,0,4],[]⟩),
   (.leaf ⟨false,[8,9,5,6],[2,3,4,0],[]⟩),
   (.leaf ⟨true,[7,6,5,9],[2,3,4,0],[]⟩),
   (.leaf ⟨false,[0,5,6,3],[2,8,7,4],[]⟩),
   (.leaf ⟨false,[6,7,8,9],[3,4,0,1],[]⟩),
   (.leaf ⟨true,[5,9,8,7],[3,4,0,1],[]⟩),
   (.leaf ⟨false,[1,8,9,4],[3,6,5,0],[]⟩),
   (.leaf ⟨true,[6,7,0,9],[3,4,5,1],[]⟩),
   (.leaf ⟨false,[5,4,7,8],[3,6,1,0],[]⟩),
   (.leaf ⟨false,[2,6,7,0],[4,9,8,1],[]⟩),
   (.leaf ⟨true,[9,5,1,7],[4,0,8,2],[]⟩),
   (.leaf ⟨false,[9,0,1,6],[4,5,2,8],[]⟩),
   (.leaf ⟨false,[9,5,6,7],[4,0,1,2],[]⟩),
   (.leaf ⟨true,[8,7,6,5],[4,0,1,2],[]⟩),
   (.leaf ⟨false,[6,1,8,9],[0,7,3,2],[]⟩),
   (.leaf ⟨false,[7,8,9,5],[0,1,2,3],[]⟩),
   (.leaf ⟨true,[6,5,9,8],[0,1,2,3],[]⟩),
   (.leaf ⟨false,[3,9,5,1],[0,7,6,2],[]⟩),
   (.leaf ⟨true,[7,8,2,5],[0,1,6,3],[]⟩)]
private theorem page02413 : Checked (shape [0,2,4,1,3]) :=
  ⟨rows02413, cover02413, trades02413, by decide +kernel, by decide +kernel⟩

private def rows012345 : Rows := [[6,7,11],[6,7,8],[7,8,9],[8,9,10],[9,10,11],[6,10,11],[],[],[],[],[],[]]
private def cover012345 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,9,8,7])) (.leaf [5,4,3,8,7,6])) (.ask 5 (.leaf [6,11,4,3,2,7]) (.leaf [5,4,3,8,7,6]))) (.ask 5 (.ask 4 (.leaf [6,11,10,3,2,1]) (.leaf [6,11,4,3,2,7])) (.leaf [5,4,3,2,7,6]))) (.ask 4 (.ask 3 (.ask 5 (.leaf [0,11,10,9,2,1]) (.leaf [0,5,10,9,2,1])) (.ask 5 (.leaf [6,11,10,3,2,1]) (.leaf [5,4,3,2,1,6]))) (.leaf [5,4,3,2,1,6]))) (.ask 3 (.ask 2 (.ask 4 (.leaf [0,5,10,9,8,1]) (.leaf [0,5,4,9,8,1])) (.ask 10 (.leaf [0,5,4,9,2,1]) (.leaf [0,11,10,9,2,1]))) (.leaf [0,5,4,3,2,1])))
private def trades012345 : List (Tree Trade) :=
  [(.ask 3 (.ask 2 (.ask 4 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[5,10,3,2,1],[1,2,3,10,5],[[0,11,4,9,8,7],[6,11,4,9,8,7]]⟩)) (.ask 4 (.leaf ⟨true,[5,4,3,8,1],[1,8,3,4,5],[[0,11,10,9,2,7],[6,11,10,9,2,7]]⟩) (.leaf ⟨true,[5,10,9,8,1],[1,8,9,10,5],[[0,11,4,3,2,7],[6,11,4,3,2,7]]⟩))) (.leaf ⟨true,[5,10,9,8,1],[1,8,9,10,5],[[0,11,4,3,2,7],[6,11,4,3,2,7]]⟩)),
   (.ask 3 (.ask 4 (.leaf ⟨false,[11,4,3,2,1],[6,11,4,3,2],[[0,5,10,9,8,1],[5,10,9,8,7,6]]⟩) (.leaf ⟨false,[11,10,3,2,1],[6,11,10,3,2],[[0,5,4,9,8,1],[5,4,9,8,7,6]]⟩)) (.leaf ⟨false,[11,10,9,2,1],[6,11,10,9,2],[[0,5,4,3,8,1],[5,4,3,8,7,6]]⟩)),
   (.ask 3 (.ask 2 (.leaf ⟨false,[6,7,2,3,4],[7,2,3,4,5],[[0,5,10,9,8,1],[6,11,10,9,8,1]]⟩) (.leaf ⟨false,[6,7,8,3,4],[7,8,3,4,5],[[0,5,10,9,2,1],[6,11,10,9,2,1]]⟩)) (.leaf ⟨false,[6,7,8,9,4],[7,8,9,4,5],[[0,5,10,3,2,1],[6,11,10,3,2,1]]⟩)),
   (.ask 4 (.ask 3 (.leaf ⟨false,[7,8,3,4,5],[8,3,4,5,0],[[0,11,10,9,2,1],[6,11,10,9,2,7]]⟩) (.leaf ⟨false,[7,8,9,4,5],[8,9,4,5,0],[[0,11,10,3,2,1],[6,11,10,3,2,7]]⟩)) (.leaf ⟨false,[7,8,9,10,5],[8,9,10,5,0],[[0,11,4,3,2,1],[6,11,4,3,2,7]]⟩)),
   (.ask 4 (.ask 3 (.ask 5 (.leaf ⟨true,[0,5,4,3,2],[2,3,4,5,0],[[6,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[0,11,4,3,2],[2,3,4,11,0],[[5,10,9,8,1,6],[5,10,9,8,7,6]]⟩)) (.ask 5 (.leaf ⟨true,[0,5,4,9,2],[2,9,4,5,0],[[6,11,10,3,8,1],[6,11,10,3,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,2],[2,9,10,11,0],[[5,4,3,8,1,6],[5,4,3,8,7,6]]⟩))) (.leaf ⟨true,[0,11,10,9,2],[2,9,10,11,0],[[5,4,3,8,1,6],[5,4,3,8,7,6]]⟩)),
   (.ask 4 (.ask 5 (.leaf ⟨false,[6,5,4,3,2],[7,6,5,4,3],[[0,11,10,9,2,1],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[6,11,4,3,2],[7,6,11,4,3],[[0,5,10,9,2,1],[0,5,10,9,8,7]]⟩)) (.leaf ⟨false,[6,11,10,3,2],[7,6,11,10,3],[[0,5,4,9,2,1],[0,5,4,9,8,7]]⟩)),
   (.ask 5 (.ask 4 (.leaf ⟨false,[8,9,4,5,0],[9,4,5,0,1],[[6,11,10,3,2,1],[6,11,10,3,8,7]]⟩) (.leaf ⟨false,[8,9,10,5,0],[9,10,5,0,1],[[6,11,4,3,2,1],[6,11,4,3,8,7]]⟩)) (.leaf ⟨false,[8,9,10,11,0],[9,10,11,0,1],[[5,4,3,2,1,6],[5,4,3,8,7,6]]⟩)),
   (.ask 5 (.ask 0 (.ask 4 (.leaf ⟨true,[1,0,5,4,3],[3,4,5,0,1],[[6,11,10,9,2,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[1,0,5,10,3],[3,10,5,0,1],[[6,11,4,9,2,7],[6,11,4,9,8,7]]⟩)) (.ask 4 (.leaf ⟨true,[1,6,5,4,3],[3,4,5,6,1],[[0,11,10,9,2,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[1,6,11,10,3],[3,10,11,6,1],[[0,5,4,9,2,7],[0,5,4,9,8,7]]⟩))) (.leaf ⟨true,[1,6,11,10,3],[3,10,11,6,1],[[0,5,4,9,2,7],[0,5,4,9,8,7]]⟩)),
   (.ask 5 (.ask 0 (.leaf ⟨false,[7,0,5,4,3],[8,7,0,5,4],[[6,11,10,3,2,1],[6,11,10,9,8,1]]⟩) (.leaf ⟨false,[7,6,5,4,3],[8,7,6,5,4],[[0,11,10,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[7,6,11,4,3],[8,7,6,11,4],[[0,5,10,3,2,1],[0,5,10,9,8,1]]⟩)),
   (.ask 0 (.ask 5 (.leaf ⟨false,[9,10,5,0,1],[10,5,0,1,2],[[6,11,4,3,2,7],[6,11,4,9,8,7]]⟩) (.leaf ⟨false,[9,10,11,0,1],[10,11,0,1,2],[[5,4,3,2,7,6],[5,4,9,8,7,6]]⟩)) (.leaf ⟨false,[9,10,11,6,1],[10,11,6,1,2],[[0,5,4,3,2,7],[0,5,4,9,8,7]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨true,[2,1,0,5,4],[4,5,0,1,2],[[6,11,10,3,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[2,1,0,11,4],[4,11,0,1,2],[[5,10,3,8,7,6],[5,10,9,8,7,6]]⟩)) (.ask 5 (.leaf ⟨true,[2,7,0,5,4],[4,5,0,7,2],[[6,11,10,3,8,1],[6,11,10,9,8,1]]⟩) (.leaf ⟨true,[2,7,6,11,4],[4,11,6,7,2],[[0,5,10,3,8,1],[0,5,10,9,8,1]]⟩))) (.leaf ⟨true,[2,7,6,11,4],[4,11,6,7,2],[[0,5,10,3,8,1],[0,5,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[8,1,0,5,4],[9,8,1,0,5],[[6,11,4,3,2,7],[6,11,10,9,2,7]]⟩) (.leaf ⟨false,[8,7,0,5,4],[9,8,7,0,5],[[6,11,4,3,2,1],[6,11,10,9,2,1]]⟩)) (.leaf ⟨false,[8,7,6,5,4],[9,8,7,6,5],[[0,11,4,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.leaf ⟨false,[10,11,0,1,2],[11,0,1,2,3],[[5,4,3,8,7,6],[5,10,9,8,7,6]]⟩) (.leaf ⟨false,[10,11,6,1,2],[11,6,1,2,3],[[0,5,4,3,8,7],[0,5,10,9,8,7]]⟩)) (.leaf ⟨false,[10,11,6,7,2],[11,6,7,2,3],[[0,5,4,3,8,1],[0,5,10,9,8,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[3,2,1,0,5],[5,0,1,2,3],[[6,11,4,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,8,1,0,5],[5,0,1,8,3],[[6,11,4,9,2,7],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[3,2,1,6,5],[5,6,1,2,3],[[0,11,4,9,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,8,7,6,5],[5,6,7,8,3],[[0,11,4,9,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[3,8,7,6,5],[5,6,7,8,3],[[0,11,4,9,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 2 (.leaf ⟨false,[9,2,1,0,5],[10,9,2,1,0],[[5,4,3,8,7,6],[6,11,10,3,8,7]]⟩) (.leaf ⟨false,[9,8,1,0,5],[10,9,8,1,0],[[5,4,3,2,7,6],[6,11,10,3,2,7]]⟩)) (.leaf ⟨false,[9,8,7,0,5],[10,9,8,7,0],[[5,4,3,2,1,6],[6,11,10,3,2,1]]⟩)),
   (.ask 2 (.ask 3 (.leaf ⟨false,[10,3,2,1,0],[11,10,3,2,1],[[0,5,4,9,8,7],[6,11,4,9,8,7]]⟩) (.leaf ⟨false,[10,9,2,1,0],[11,10,9,2,1],[[0,5,4,3,8,7],[6,11,4,3,8,7]]⟩)) (.leaf ⟨false,[10,9,8,1,0],[11,10,9,8,1],[[0,5,4,3,2,7],[6,11,4,3,2,7]]⟩)),
   (.ask 2 (.ask 1 (.leaf ⟨false,[11,6,1,2,3],[6,1,2,3,4],[[0,5,4,9,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,6,7,2,3],[6,7,2,3,4],[[0,5,4,9,8,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[11,6,7,8,3],[6,7,8,3,4],[[0,5,4,9,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 2 (.ask 1 (.ask 3 (.leaf ⟨true,[4,3,2,1,0],[0,1,2,3,4],[[5,10,9,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[4,9,2,1,0],[0,1,2,9,4],[[5,10,3,8,7,6],[6,11,10,3,8,7]]⟩)) (.ask 3 (.leaf ⟨true,[4,3,2,7,0],[0,7,2,3,4],[[5,10,9,8,1,6],[6,11,10,9,8,1]]⟩) (.leaf ⟨true,[4,9,8,7,0],[0,7,8,9,4],[[5,10,3,2,1,6],[6,11,10,3,2,1]]⟩))) (.leaf ⟨true,[4,9,8,7,0],[0,7,8,9,4],[[5,10,3,2,1,6],[6,11,10,3,2,1]]⟩))]
private theorem page012345 : Checked (shape [0,1,2,3,4,5]) :=
  ⟨rows012345, cover012345, trades012345, by decide +kernel, by decide +kernel⟩

private def rows012354 : Rows := [[6,7],[6,7,8],[7,8],[9,10,11],[9,10,11],[9,10,11],[],[],[],[],[],[]]
private def cover012354 : Tree Ids :=
  (.ask 1 (.ask 3 (.ask 4 (.ask 5 (.ask 0 (.ask 2 (.leaf [6,11,10,9,8,7]) (.leaf [6,11,10,9,2,1])) (.ask 2 (.leaf [0,11,10,9,8,1]) (.leaf [0,11,10,9,2,1]))) (.ask 0 (.ask 2 (.leaf [5,4,3,8,7,6]) (.leaf [5,4,3,2,1,6])) (.ask 2 (.leaf [0,5,4,3,8,1]) (.leaf [0,5,4,3,2,1])))) (.ask 0 (.ask 2 (.leaf [5,4,3,8,7,6]) (.leaf [5,4,3,2,1,6])) (.ask 2 (.leaf [0,5,4,3,8,1]) (.leaf [0,5,4,3,2,1])))) (.ask 0 (.ask 2 (.leaf [5,4,3,8,7,6]) (.leaf [5,4,3,2,1,6])) (.ask 2 (.leaf [0,5,4,3,8,1]) (.leaf [0,5,4,3,2,1])))) (.ask 3 (.ask 4 (.ask 5 (.leaf [0,11,10,9,2,1]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])))
private def trades012354 : List (Tree Trade) :=
  [(.ask 3 (.ask 4 (.ask 5 (.ask 2 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[5,4,3,8,1],[1,8,3,4,5],[[0,11,10,9,2,7],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[11,10,9,2,1],[1,2,9,10,11],[[0,5,4,3,8,7],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))) (.ask 2 (.leaf ⟨true,[11,10,9,2,1],[1,2,9,10,11],[[0,5,4,3,8,7],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))) (.ask 2 (.leaf ⟨true,[11,10,9,2,1],[1,2,9,10,11],[[0,5,4,3,8,7],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))),
   (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[5,4,3,2,1],[6,5,4,3,2],[[0,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,10,9,2,1],[6,11,10,9,2],[[0,5,4,3,8,1],[5,4,3,8,7,6]]⟩)) (.leaf ⟨false,[11,10,9,2,1],[6,11,10,9,2],[[0,5,4,3,8,1],[5,4,3,8,7,6]]⟩)) (.leaf ⟨false,[11,10,9,2,1],[6,11,10,9,2],[[0,5,4,3,8,1],[5,4,3,8,7,6]]⟩)),
   (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[7,8,3,4,5],[8,3,4,5,0],[[0,11,10,9,2,1],[6,11,10,9,2,7]]⟩) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)),
   (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨true,[0,5,4,3,2],[2,3,4,5,0],[[6,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,2],[2,9,10,11,0],[[5,4,3,8,1,6],[5,4,3,8,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,2],[2,9,10,11,0],[[5,4,3,8,1,6],[5,4,3,8,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,2],[2,9,10,11,0],[[5,4,3,8,1,6],[5,4,3,8,7,6]]⟩)),
   (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[6,5,4,3,2],[7,6,5,4,3],[[0,11,10,9,2,1],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[6,11,10,9,2],[7,6,11,10,9],[[0,5,4,3,2,1],[0,5,4,3,8,7]]⟩)) (.leaf ⟨false,[6,11,10,9,2],[7,6,11,10,9],[[0,5,4,3,2,1],[0,5,4,3,8,7]]⟩)) (.leaf ⟨false,[6,11,10,9,2],[7,6,11,10,9],[[0,5,4,3,2,1],[0,5,4,3,8,7]]⟩)),
   (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[8,3,4,5,0],[3,4,5,0,1],[[6,11,10,9,2,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,9,10,11,0],[9,10,11,0,1],[[5,4,3,2,1,6],[5,4,3,8,7,6]]⟩)) (.leaf ⟨false,[8,9,10,11,0],[9,10,11,0,1],[[5,4,3,2,1,6],[5,4,3,8,7,6]]⟩)) (.leaf ⟨false,[8,9,10,11,0],[9,10,11,0,1],[[5,4,3,2,1,6],[5,4,3,8,7,6]]⟩)),
   (.ask 3 (.ask 4 (.ask 5 (.ask 0 (.leaf ⟨true,[1,0,5,4,3],[3,4,5,0,1],[[6,11,10,9,2,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[1,6,5,4,3],[3,4,5,6,1],[[0,11,10,9,2,7],[0,11,10,9,8,7]]⟩)) (.ask 0 (.leaf ⟨true,[1,0,11,10,9],[9,10,11,0,1],[[5,4,3,2,7,6],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[1,6,11,10,9],[9,10,11,6,1],[[0,5,4,3,2,7],[0,5,4,3,8,7]]⟩))) (.ask 0 (.leaf ⟨true,[1,0,11,10,9],[9,10,11,0,1],[[5,4,3,2,7,6],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[1,6,11,10,9],[9,10,11,6,1],[[0,5,4,3,2,7],[0,5,4,3,8,7]]⟩))) (.ask 0 (.leaf ⟨true,[1,0,11,10,9],[9,10,11,0,1],[[5,4,3,2,7,6],[5,4,3,8,7,6]]⟩) (.leaf ⟨true,[1,6,11,10,9],[9,10,11,6,1],[[0,5,4,3,2,7],[0,5,4,3,8,7]]⟩))),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[2,1,0,11,4],[4,5,0,1,2],[[5,10,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[8,1,0,11,4],[4,5,0,1,8],[[5,10,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[2,1,6,11,4],[4,5,6,1,2],[[0,5,10,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[8,7,6,11,4],[4,5,6,7,8],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[8,7,6,11,4],[4,5,6,7,8],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[2,1,0,5,4],[11,0,1,2,9],[[5,4,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[8,1,0,5,4],[11,0,1,8,9],[[5,4,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[2,1,6,5,4],[11,6,1,2,9],[[0,5,4,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[8,7,6,5,4],[11,6,7,8,9],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[8,7,6,5,4],[11,6,7,8,9],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨false,[2,1,0,5,4],[4,9,2,1,0],[[5,10,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,1,0,5,4],[4,9,8,1,0],[[5,10,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨false,[2,1,6,5,4],[4,9,2,1,6],[[0,5,10,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,7,6,5,4],[4,9,8,7,6],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨false,[8,7,6,5,4],[4,9,8,7,6],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[3,2,1,0,5],[10,11,0,1,2],[[5,4,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,8,1,0,5],[10,11,0,1,8],[[5,4,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[3,2,1,6,5],[10,11,6,1,2],[[0,5,4,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,8,7,6,5],[10,11,6,7,8],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[3,8,7,6,5],[10,11,6,7,8],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨false,[3,2,1,0,5],[5,0,1,2,3],[[6,11,4,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[3,8,1,0,5],[5,0,1,8,3],[[6,11,4,9,2,7],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨false,[3,2,1,6,5],[5,6,1,2,3],[[0,11,4,9,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[3,8,7,6,5],[5,6,7,8,3],[[0,11,4,9,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨false,[3,8,7,6,5],[5,6,7,8,3],[[0,11,4,9,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[10,9,2,1,0],[5,0,1,2,3],[[5,4,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[10,9,8,1,0],[5,0,1,8,3],[[5,4,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[10,9,2,1,6],[5,6,1,2,3],[[0,5,4,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[10,9,8,7,6],[5,6,7,8,3],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[10,9,8,7,6],[5,6,7,8,3],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨false,[4,11,0,1,2],[0,1,2,3,4],[[5,10,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[4,11,0,1,8],[0,1,8,3,4],[[5,10,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨false,[4,11,6,1,2],[6,1,2,3,4],[[0,5,10,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨false,[4,11,6,7,8],[6,7,8,3,4],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨false,[4,11,6,7,8],[6,7,8,3,4],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[9,2,1,0,11],[0,1,2,3,4],[[5,4,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[9,8,1,0,11],[0,1,8,3,4],[[5,4,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[9,2,1,6,11],[6,1,2,3,4],[[0,5,4,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[9,8,7,6,11],[6,7,8,3,4],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[9,8,7,6,11],[6,7,8,3,4],[[0,5,4,3,2,1],[0,11,10,9,2,1]]⟩)),
   (.ask 1 (.ask 0 (.ask 2 (.leaf ⟨true,[4,3,2,1,0],[0,1,2,9,4],[[5,10,3,8,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[4,3,8,1,0],[0,1,8,9,4],[[5,10,3,2,7,6],[6,11,10,9,2,7]]⟩)) (.ask 2 (.leaf ⟨true,[4,3,2,1,6],[6,1,2,9,4],[[0,5,10,3,8,7],[0,11,10,9,8,7]]⟩) (.leaf ⟨true,[4,3,8,7,6],[6,7,8,9,4],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩))) (.leaf ⟨true,[4,3,8,7,6],[6,7,8,9,4],[[0,5,10,3,2,1],[0,11,10,9,2,1]]⟩))]
private theorem page012354 : Checked (shape [0,1,2,3,5,4]) :=
  ⟨rows012354, cover012354, trades012354, by decide +kernel, by decide +kernel⟩

private def rows012453 : Rows := [[6,7],[6,7],[8,9,10,11],[8,9,10,11],[8,9,10,11],[8,9,10,11],[],[],[],[],[],[]]
private def cover012453 : Tree Ids :=
  (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.ask 0 (.ask 1 (.leaf [6,11,10,9,8,7]) (.leaf [0,11,10,9,8,1])) (.leaf [0,11,10,9,8,1])) (.ask 0 (.ask 1 (.leaf [5,4,3,2,7,6]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))) (.ask 0 (.ask 1 (.leaf [5,4,3,2,7,6]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))) (.ask 0 (.ask 1 (.leaf [5,4,3,2,7,6]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))) (.ask 0 (.ask 1 (.leaf [5,4,3,2,7,6]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])))
private def trades012453 : List (Tree Trade) :=
  [(.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[5,4,3,2,1],[6,5,4,3,2],[[0,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[7,2,3,4,5],[2,3,4,5,0],[[0,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨true,[0,5,4,3,2],[2,3,4,5,0],[[6,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[1,0,11,10,4],[3,4,5,0,1],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[7,6,11,10,4],[3,4,5,6,7],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[7,6,11,10,4],[3,4,5,6,7],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[1,0,11,10,4],[3,8,1,0,5],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[7,6,11,10,4],[3,8,7,6,5],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[7,6,11,10,4],[3,8,7,6,5],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[1,0,5,4,3],[11,0,1,8,4],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[7,6,5,4,3],[11,6,7,8,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[7,6,5,4,3],[11,6,7,8,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[1,0,5,4,3],[10,4,8,1,0],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[7,6,5,4,3],[10,4,8,7,6],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[7,6,5,4,3],[10,4,8,7,6],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[2,1,0,5,4],[4,10,11,0,1],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[2,7,6,5,4],[4,10,11,6,7],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[2,7,6,5,4],[4,10,11,6,7],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[2,1,0,5,4],[8,1,0,11,10],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[2,7,6,5,4],[8,7,6,11,10],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[2,7,6,5,4],[8,7,6,11,10],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[11,0,1,8,4],[4,5,0,1,2],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,6,7,8,4],[4,5,6,7,2],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[11,6,7,8,4],[4,5,6,7,2],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[10,4,8,1,0],[4,5,0,1,2],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[10,4,8,7,6],[4,5,6,7,2],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[10,4,8,7,6],[4,5,6,7,2],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[9,10,11,0,1],[5,0,1,2,3],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[9,10,11,6,7],[5,6,7,2,3],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[9,10,11,6,7],[5,6,7,2,3],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[3,2,1,0,5],[5,0,1,2,3],[[6,11,10,4,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,2,7,6,5],[5,6,7,2,3],[[0,11,10,4,8,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[3,2,7,6,5],[5,6,7,2,3],[[0,11,10,4,8,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[3,2,1,0,5],[9,8,1,0,11],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[3,2,7,6,5],[9,8,7,6,11],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[3,2,7,6,5],[9,8,7,6,11],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[8,1,0,5,10],[9,3,2,1,0],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,7,6,5,10],[9,3,2,7,6],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[8,7,6,5,10],[9,3,2,7,6],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[4,3,11,0,1],[0,1,2,10,4],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[4,3,11,6,7],[6,7,2,10,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[4,3,11,6,7],[6,7,2,10,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨false,[10,11,0,1,8],[0,1,2,3,4],[[5,4,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[10,11,6,7,8],[6,7,2,3,4],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨false,[10,11,6,7,8],[6,7,2,3,4],[[0,5,4,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[4,8,1,0,11],[0,1,2,3,4],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[4,8,7,6,11],[6,7,2,3,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[4,8,7,6,11],[6,7,2,3,4],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)),
   (.ask 0 (.ask 1 (.leaf ⟨true,[4,3,2,1,0],[0,1,8,4,10],[[5,9,3,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[4,3,2,7,6],[6,7,8,4,10],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩)) (.leaf ⟨true,[4,3,2,7,6],[6,7,8,4,10],[[0,5,9,3,2,1],[0,11,10,9,8,1]]⟩))]
private theorem page012453 : Checked (shape [0,1,2,4,5,3]) :=
  ⟨rows012453, cover012453, trades012453, by decide +kernel, by decide +kernel⟩

private def rows012543 : Rows := [[6,7],[6,7],[8,11],[9,10],[9,10],[8,11],[],[],[],[],[],[]]
private def cover012543 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [5,9,10,2,7,6])) (.ask 5 (.leaf [6,11,3,4,8,7]) (.leaf [5,4,3,2,7,6]))) (.ask 5 (.leaf [6,11,3,4,8,7]) (.leaf [5,4,3,2,7,6]))) (.ask 3 (.ask 4 (.leaf [5,9,10,2,7,6]) (.leaf [5,4,3,2,7,6])) (.leaf [5,4,3,2,7,6]))) (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [0,11,10,9,8,1]) (.leaf [0,5,9,10,2,1])) (.ask 5 (.leaf [0,11,3,4,8,1]) (.leaf [0,5,4,3,2,1]))) (.ask 5 (.leaf [0,11,3,4,8,1]) (.leaf [0,5,4,3,2,1]))) (.ask 3 (.ask 4 (.leaf [0,5,9,10,2,1]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])))) (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [0,11,10,9,8,1]) (.leaf [0,5,9,10,2,1])) (.ask 5 (.leaf [0,11,3,4,8,1]) (.leaf [0,5,4,3,2,1]))) (.ask 5 (.leaf [0,11,3,4,8,1]) (.leaf [0,5,4,3,2,1]))) (.ask 3 (.ask 4 (.leaf [0,5,9,10,2,1]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))))
private def trades012543 : List (Tree Trade) :=
  [(.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[11,3,4,8,1],[1,8,4,3,11],[[0,5,9,10,2,7],[5,9,10,2,7,6]]⟩)) (.ask 5 (.leaf ⟨true,[5,9,10,2,1],[1,2,10,9,5],[[0,11,3,4,8,7],[6,11,3,4,8,7]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))) (.ask 5 (.leaf ⟨true,[5,9,10,2,1],[1,2,10,9,5],[[0,11,3,4,8,7],[6,11,3,4,8,7]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨true,[11,3,4,8,1],[1,8,4,3,11],[[0,5,9,10,2,7],[5,9,10,2,7,6]]⟩) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[11,10,9,8,1],[1,8,9,10,11],[[0,5,4,3,2,7],[5,4,3,2,7,6]]⟩))),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[5,4,3,2,1],[6,5,4,3,2],[[0,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,3,4,8,1],[6,11,3,4,8],[[0,5,9,10,2,1],[5,9,10,2,7,6]]⟩)) (.ask 5 (.leaf ⟨false,[5,9,10,2,1],[6,5,9,10,2],[[0,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))) (.ask 5 (.leaf ⟨false,[5,9,10,2,1],[6,5,9,10,2],[[0,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨false,[11,3,4,8,1],[6,11,3,4,8],[[0,5,9,10,2,1],[5,9,10,2,7,6]]⟩) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[11,10,9,8,1],[6,11,10,9,8],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨false,[7,2,3,4,5],[2,3,4,5,0],[[0,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[7,8,4,3,11],[8,4,3,11,0],[[0,5,9,10,2,1],[5,9,10,2,7,6]]⟩)) (.ask 5 (.leaf ⟨false,[7,2,10,9,5],[2,10,9,5,0],[[0,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))) (.ask 5 (.leaf ⟨false,[7,2,10,9,5],[2,10,9,5,0],[[0,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨false,[7,8,4,3,11],[8,4,3,11,0],[[0,5,9,10,2,1],[5,9,10,2,7,6]]⟩) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[8,9,10,11,0],[[0,5,4,3,2,1],[5,4,3,2,7,6]]⟩))),
   (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf ⟨true,[0,5,4,3,2],[2,3,4,5,0],[[6,11,10,9,8,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[0,11,3,4,8],[8,4,3,11,0],[[5,9,10,2,1,6],[5,9,10,2,7,6]]⟩)) (.ask 5 (.leaf ⟨true,[0,5,9,10,2],[2,10,9,5,0],[[6,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩))) (.ask 5 (.leaf ⟨true,[0,5,9,10,2],[2,10,9,5,0],[[6,11,3,4,8,1],[6,11,3,4,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨true,[0,11,3,4,8],[8,4,3,11,0],[[5,9,10,2,1,6],[5,9,10,2,7,6]]⟩) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[8,9,10,11,0],[[5,4,3,2,1,6],[5,4,3,2,7,6]]⟩))),
   (.ask 0 (.ask 1 (.ask 3 (.ask 4 (.leaf ⟨true,[1,0,11,3,4],[3,4,5,0,1],[[5,9,10,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[1,0,11,10,9],[10,9,5,0,1],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.leaf ⟨true,[1,0,11,10,9],[10,9,5,0,1],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.ask 3 (.ask 4 (.leaf ⟨true,[7,6,11,3,4],[3,4,5,6,7],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[7,6,11,10,9],[10,9,5,6,7],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨true,[7,6,11,10,9],[10,9,5,6,7],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨true,[7,6,11,3,4],[3,4,5,6,7],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[7,6,11,10,9],[10,9,5,6,7],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨true,[7,6,11,10,9],[10,9,5,6,7],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 3 (.ask 4 (.leaf ⟨false,[1,0,5,4,3],[3,4,8,1,0],[[5,9,10,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[1,0,5,9,10],[10,9,8,1,0],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.leaf ⟨false,[1,0,5,9,10],[10,9,8,1,0],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.ask 3 (.ask 4 (.leaf ⟨false,[7,6,5,4,3],[3,4,8,7,6],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[7,6,5,9,10],[10,9,8,7,6],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨false,[7,6,5,9,10],[10,9,8,7,6],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨false,[7,6,5,4,3],[3,4,8,7,6],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[7,6,5,9,10],[10,9,8,7,6],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨false,[7,6,5,9,10],[10,9,8,7,6],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 2 (.ask 5 (.leaf ⟨true,[2,1,0,5,4],[10,2,1,0,5],[[6,11,3,4,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[11,0,1,8,4],[10,11,0,1,8],[[5,4,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.leaf ⟨true,[11,0,1,8,4],[10,11,0,1,8],[[5,4,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.ask 2 (.ask 5 (.leaf ⟨true,[2,7,6,5,4],[10,2,7,6,5],[[0,11,3,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[11,6,7,8,4],[10,11,6,7,8],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨true,[11,6,7,8,4],[10,11,6,7,8],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩))) (.ask 2 (.ask 5 (.leaf ⟨true,[2,7,6,5,4],[10,2,7,6,5],[[0,11,3,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[11,6,7,8,4],[10,11,6,7,8],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨true,[11,6,7,8,4],[10,11,6,7,8],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 2 (.ask 5 (.leaf ⟨false,[2,1,0,5,4],[4,5,0,1,2],[[6,11,3,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,0,1,8,4],[4,8,1,0,11],[[5,9,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.leaf ⟨false,[11,0,1,8,4],[4,8,1,0,11],[[5,9,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.ask 2 (.ask 5 (.leaf ⟨false,[2,7,6,5,4],[4,5,6,7,2],[[0,11,3,9,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[11,6,7,8,4],[4,8,7,6,11],[[0,5,9,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨false,[11,6,7,8,4],[4,8,7,6,11],[[0,5,9,3,2,1],[0,5,9,10,2,1]]⟩))) (.ask 2 (.ask 5 (.leaf ⟨false,[2,7,6,5,4],[4,5,6,7,2],[[0,11,3,9,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[11,6,7,8,4],[4,8,7,6,11],[[0,5,9,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨false,[11,6,7,8,4],[4,8,7,6,11],[[0,5,9,3,2,1],[0,5,9,10,2,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 2 (.ask 5 (.leaf ⟨false,[3,2,1,0,5],[5,0,1,2,3],[[6,11,10,4,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[3,11,0,1,8],[8,1,0,11,3],[[5,4,10,2,7,6],[5,9,10,2,7,6]]⟩)) (.leaf ⟨false,[3,11,0,1,8],[8,1,0,11,3],[[5,4,10,2,7,6],[5,9,10,2,7,6]]⟩)) (.ask 2 (.ask 5 (.leaf ⟨false,[3,2,7,6,5],[5,6,7,2,3],[[0,11,10,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[3,11,6,7,8],[8,7,6,11,3],[[0,5,4,10,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨false,[3,11,6,7,8],[8,7,6,11,3],[[0,5,4,10,2,1],[0,5,9,10,2,1]]⟩))) (.ask 2 (.ask 5 (.leaf ⟨false,[3,2,7,6,5],[5,6,7,2,3],[[0,11,10,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[3,11,6,7,8],[8,7,6,11,3],[[0,5,4,10,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨false,[3,11,6,7,8],[8,7,6,11,3],[[0,5,4,10,2,1],[0,5,9,10,2,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 2 (.ask 5 (.leaf ⟨true,[9,5,0,1,2],[5,0,1,2,3],[[6,11,3,4,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[9,8,1,0,11],[8,1,0,11,3],[[5,4,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.leaf ⟨true,[9,8,1,0,11],[8,1,0,11,3],[[5,4,3,2,7,6],[5,9,10,2,7,6]]⟩)) (.ask 2 (.ask 5 (.leaf ⟨true,[9,5,6,7,2],[5,6,7,2,3],[[0,11,3,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[9,8,7,6,11],[8,7,6,11,3],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨true,[9,8,7,6,11],[8,7,6,11,3],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩))) (.ask 2 (.ask 5 (.leaf ⟨true,[9,5,6,7,2],[5,6,7,2,3],[[0,11,3,4,8,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[9,8,7,6,11],[8,7,6,11,3],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩)) (.leaf ⟨true,[9,8,7,6,11],[8,7,6,11,3],[[0,5,4,3,2,1],[0,5,9,10,2,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,11,0,1],[0,1,2,3,4],[[5,9,10,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[9,10,11,0,1],[0,1,2,10,9],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.leaf ⟨false,[9,10,11,0,1],[0,1,2,10,9],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,11,6,7],[6,7,2,3,4],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[9,10,11,6,7],[6,7,2,10,9],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨false,[9,10,11,6,7],[6,7,2,10,9],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,11,6,7],[6,7,2,3,4],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨false,[9,10,11,6,7],[6,7,2,10,9],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨false,[9,10,11,6,7],[6,7,2,10,9],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))),
   (.ask 0 (.ask 1 (.ask 3 (.ask 4 (.leaf ⟨true,[4,3,2,1,0],[0,1,8,4,3],[[5,9,10,2,7,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[9,10,2,1,0],[0,1,8,9,10],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.leaf ⟨true,[9,10,2,1,0],[0,1,8,9,10],[[5,4,3,2,7,6],[6,11,3,4,8,7]]⟩)) (.ask 3 (.ask 4 (.leaf ⟨true,[4,3,2,7,6],[6,7,8,4,3],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[9,10,2,7,6],[6,7,8,9,10],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨true,[9,10,2,7,6],[6,7,8,9,10],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩))) (.ask 3 (.ask 4 (.leaf ⟨true,[4,3,2,7,6],[6,7,8,4,3],[[0,5,9,10,2,1],[0,11,10,9,8,1]]⟩) (.leaf ⟨true,[9,10,2,7,6],[6,7,8,9,10],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)) (.leaf ⟨true,[9,10,2,7,6],[6,7,8,9,10],[[0,5,4,3,2,1],[0,11,3,4,8,1]]⟩)))]
private theorem page012543 : Checked (shape [0,1,2,5,4,3]) :=
  ⟨rows012543, cover012543, trades012543, by decide +kernel, by decide +kernel⟩

private def rows013254 : Rows := [[1,2,4,5,6,7,8,10,11],[2,3,4,6,8,9,10],[3,4,5,6,7,8,9,10,11],[4,5,7,8,9,10,11],[5,6,7,8,9,10,11],[6,8,9,10],[7,8,10,11],[8,9,10],[9,10,11],[10,11],[11],[]]
private def cover013254 : Tree Ids :=
  (.ask 2 (.ask 4 (.ask 8 (.ask 10 (.ask 0 (.ask 3 (.ask 6 (.leaf [5,9,1,7,3,11]) (.leaf [6,11,10,9,8,7])) (.leaf [5,4,3,2,1,6])) (.ask 3 (.leaf [0,11,4,9,2,7]) (.leaf [0,5,4,3,2,1]))) (.leaf [6,11,10,9,8,7])) (.leaf [6,11,10,9,8,7])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades013254 : List (Tree Trade) :=
  [(.leaf ⟨false,[11,10,9,8,7],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[5,10,3,7,1],[6,11,4,9,8],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,11,5],[]⟩),
   (.leaf ⟨false,[6,1,8,3,10],[7,2,9,4,11],[]⟩),
   (.ask 3 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[11,4,9,2,7],[7,2,9,4,11],[[0,5,10,3,8,1],[5,10,3,8,1,6]]⟩)),
   (.leaf ⟨false,[5,10,3,8,1],[6,11,4,9,2],[]⟩),
   (.leaf ⟨false,[11,10,9,1,7],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[6,1,8,3,4],[7,2,9,5,11],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[6,5,10,3,8],[9,4,11,0,7],[]⟩),
   (.leaf ⟨false,[6,11,10,9,8],[2,7,0,5,4],[]⟩),
   (.leaf ⟨false,[6,5,9,8,3],[2,7,0,11,10],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,5,10,3,2],[9,4,11,0,7],[]⟩),
   (.leaf ⟨false,[6,5,10,3,8],[2,7,0,11,4],[]⟩),
   (.leaf ⟨false,[6,11,3,8,9],[2,7,0,5,4],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[8,1,0,5,4],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[3,11,0,1,9],[]⟩),
   (.leaf ⟨false,[8,7,6,11,10],[3,4,9,1,0],[]⟩),
   (.leaf ⟨false,[1,7,3,10,5],[8,9,4,11,0],[]⟩),
   (.leaf ⟨true,[1,6,5,10,3],[8,9,4,11,0],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[8,7,6,5,4],[3,11,0,1,9],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[3,4,9,1,0],[]⟩),
   (.leaf ⟨false,[8,1,6,5,10],[11,0,7,2,9],[]⟩),
   (.leaf ⟨false,[8,1,6,11,10],[4,9,2,7,0],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[4,5,0,1,2],[]⟩),
   (.ask 0 (.leaf ⟨true,[2,1,0,11,4],[4,5,0,7,2],[[5,10,3,8,1,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[2,1,6,11,4],[4,5,6,7,2],[[0,5,10,3,8,1],[0,11,10,9,8,7]]⟩)),
   (.leaf ⟨true,[8,1,6,5,4],[11,0,7,2,9],[]⟩),
   (.leaf ⟨false,[8,1,6,5,10],[4,9,2,7,0],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[10,3,2,1,0],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[5,11,3,2,1],[]⟩),
   (.leaf ⟨false,[3,8,9,5,6],[10,11,0,1,2],[]⟩),
   (.leaf ⟨true,[10,5,6,7,2],[9,1,0,11,3],[]⟩),
   (.leaf ⟨true,[3,8,1,6,5],[10,11,0,7,2],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨false,[10,3,8,1,0],[11,4,9,2,7],[]⟩),
   (.leaf ⟨false,[10,11,6,1,2],[0,7,3,4,9],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[0,1,2,3,4],[]⟩),
   (.leaf ⟨false,[5,10,3,8,1],[0,11,4,9,2],[]⟩),
   (.leaf ⟨false,[11,10,9,1,7],[0,5,4,3,2],[]⟩),
   (.leaf ⟨false,[0,1,8,3,4],[7,2,9,5,11],[]⟩),
   (.leaf ⟨false,[0,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[6,11,10,9,2],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[6,5,10,3,8],[2,1,0,11,4],[]⟩),
   (.leaf ⟨false,[6,11,3,8,9],[2,1,0,5,4],[]⟩),
   (.leaf ⟨false,[3,10,5,6,1],[2,7,0,11,4],[]⟩),
   (.leaf ⟨false,[3,11,6,1,9],[2,7,0,5,4],[]⟩),
   (.leaf ⟨false,[2,1,6,5,10],[9,4,3,7,0],[]⟩),
   (.leaf ⟨false,[8,7,6,11,4],[5,0,1,2,3],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[4,3,2,1,0],[]⟩),
   (.leaf ⟨false,[5,6,1,8,3],[4,9,2,7,0],[]⟩)]
private theorem page013254 : Checked (shape [0,1,3,2,5,4]) :=
  ⟨rows013254, cover013254, trades013254, by decide +kernel, by decide +kernel⟩

private def rows013524 : Rows := [[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[],[],[],[],[],[]]
private def cover013524 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades013524 : List (Tree Trade) :=
  [(.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[11,3,8,9,1],[6,5,4,10,2],[]⟩),
   (.leaf ⟨false,[5,4,10,1,7],[6,11,3,2,9],[]⟩),
   (.leaf ⟨false,[11,10,1,7,8],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[6,7,3,4,9],[1,2,8,5,11],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,11,10,9,8],[2,3,4,5,0],[]⟩),
   (.leaf ⟨false,[6,5,9,10,3],[2,7,0,11,4],[]⟩),
   (.leaf ⟨true,[6,5,8,3,10],[2,7,0,11,4],[]⟩),
   (.leaf ⟨false,[6,11,3,8,9],[2,7,0,5,4],[]⟩),
   (.leaf ⟨false,[6,5,8,2,10],[9,4,3,7,0],[]⟩),
   (.leaf ⟨false,[1,7,8,4,11],[3,10,9,5,0],[]⟩),
   (.leaf ⟨true,[1,6,11,4,8],[3,10,9,5,0],[]⟩),
   (.leaf ⟨false,[9,4,11,6,7],[3,10,1,0,5],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[9,5,6,7,3],[8,4,10,1,0],[]⟩),
   (.leaf ⟨false,[7,1,9,4,11],[10,2,8,5,0],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[8,4,11,6,1],[10,2,7,0,5],[]⟩),
   (.leaf ⟨true,[8,9,1,6,11],[4,5,0,7,2],[]⟩),
   (.leaf ⟨false,[7,6,5,9,10],[4,8,2,1,0],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[5,11,3,2,1],[]⟩),
   (.leaf ⟨false,[10,2,8,5,6],[9,1,0,11,3],[]⟩),
   (.leaf ⟨true,[11,6,7,2,9],[5,0,1,10,3],[]⟩),
   (.leaf ⟨false,[11,6,1,2,8],[5,0,7,3,10],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨false,[4,10,2,7,0],[11,3,8,9,1],[]⟩),
   (.leaf ⟨false,[8,2,10,11,6],[0,1,9,4,3],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[0,1,2,3,4],[]⟩),
   (.leaf ⟨false,[4,11,6,7,2],[0,1,9,8,3],[]⟩),
   (.leaf ⟨true,[9,10,3,7,6],[0,1,2,8,4],[]⟩)]
private theorem page013524 : Checked (shape [0,1,3,5,2,4]) :=
  ⟨rows013524, cover013524, trades013524, by decide +kernel, by decide +kernel⟩

private def rows013542 : Rows := [[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[],[],[],[],[],[]]
private def cover013542 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades013542 : List (Tree Trade) :=
  [(.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[5,9,3,2,1],[6,11,10,4,8],[]⟩),
   (.leaf ⟨false,[5,9,10,1,7],[6,11,2,3,4],[]⟩),
   (.leaf ⟨false,[6,7,2,10,4],[1,11,5,8,3],[]⟩),
   (.leaf ⟨false,[11,1,7,8,9],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,11,10,9,8],[2,3,4,5,0],[]⟩),
   (.leaf ⟨false,[6,5,9,10,2],[11,0,7,3,4],[]⟩),
   (.leaf ⟨false,[6,11,10,3,8],[2,7,0,5,4],[]⟩),
   (.leaf ⟨true,[6,5,9,3,2],[11,0,7,8,4],[]⟩),
   (.leaf ⟨false,[6,5,9,3,2],[10,4,8,7,0],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[3,4,5,11,1],[]⟩),
   (.leaf ⟨true,[1,6,5,9,3],[8,4,10,11,0],[]⟩),
   (.leaf ⟨false,[1,6,5,9,3],[7,0,11,10,4],[]⟩),
   (.leaf ⟨false,[11,6,7,3,4],[8,5,0,1,10],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[8,9,10,1,0],[4,5,11,2,7],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[2,1,6,5,4],[10,11,0,7,8],[]⟩),
   (.leaf ⟨false,[2,1,6,5,9],[4,8,7,0,11],[]⟩),
   (.leaf ⟨false,[7,6,5,9,10],[4,8,2,1,0],[]⟩),
   (.leaf ⟨false,[9,8,2,1,0],[5,11,10,3,7],[]⟩),
   (.leaf ⟨false,[9,8,2,11,6],[5,0,1,10,3],[]⟩),
   (.leaf ⟨true,[3,2,1,6,5],[9,10,11,0,7],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[5,0,1,2,3],[]⟩),
   (.leaf ⟨false,[9,5,6,7,2],[8,3,10,1,0],[]⟩),
   (.leaf ⟨false,[9,3,2,1,0],[11,10,4,8,7],[]⟩),
   (.leaf ⟨false,[9,3,2,11,6],[0,1,10,4,8],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,3,7,6,11],[0,1,2,8,4],[]⟩),
   (.leaf ⟨true,[9,3,2,1,6],[0,7,8,4,10],[]⟩)]
private theorem page013542 : Checked (shape [0,1,3,5,4,2]) :=
  ⟨rows013542, cover013542, trades013542, by decide +kernel, by decide +kernel⟩

private def rows014253 : Rows := [[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[],[],[],[],[],[]]
private def cover014253 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades014253 : List (Tree Trade) :=
  [(.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[11,10,4,8,1],[6,5,9,2,3],[]⟩),
   (.leaf ⟨false,[11,10,9,1,7],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[6,7,4,10,2],[1,8,3,11,5],[]⟩),
   (.leaf ⟨false,[6,7,3,2,9],[1,8,4,5,11],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,11,10,9,8],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,11,3,4,9],[2,10,5,0,7],[]⟩),
   (.leaf ⟨false,[6,11,10,4,8],[2,3,7,0,5],[]⟩),
   (.leaf ⟨false,[6,11,2,8,4],[9,5,0,7,3],[]⟩),
   (.leaf ⟨false,[6,5,9,8,3],[2,10,4,7,0],[]⟩),
   (.leaf ⟨false,[1,7,4,10,11],[3,8,9,5,0],[]⟩),
   (.leaf ⟨false,[9,4,3,11,6],[10,5,0,1,8],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[9,4,7,6,11],[3,8,1,0,5],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[3,4,9,1,0],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[4,5,11,2,1],[]⟩),
   (.leaf ⟨true,[10,5,6,1,8],[4,9,2,11,0],[]⟩),
   (.leaf ⟨false,[2,9,5,6,7],[4,10,11,0,1],[]⟩),
   (.leaf ⟨true,[2,8,7,6,5],[4,10,11,0,1],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[4,5,0,1,2],[]⟩),
   (.leaf ⟨false,[3,10,9,1,0],[5,11,2,8,7],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[8,1,6,11,10],[5,0,7,3,2],[]⟩),
   (.leaf ⟨false,[7,6,11,2,9],[5,0,1,8,3],[]⟩),
   (.leaf ⟨false,[8,1,6,5,10],[9,2,3,7,0],[]⟩),
   (.leaf ⟨false,[10,3,8,1,0],[11,2,9,4,7],[]⟩),
   (.leaf ⟨false,[9,8,3,11,6],[0,1,2,10,4],[]⟩),
   (.leaf ⟨false,[9,1,6,11,3],[0,7,4,10,2],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,2,3,7,6],[0,1,8,4,10],[]⟩)]
private theorem page014253 : Checked (shape [0,1,4,2,5,3]) :=
  ⟨rows014253, cover014253, trades014253, by decide +kernel, by decide +kernel⟩

private def rows014352 : Rows := [[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[],[],[],[],[],[]]
private def cover014352 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades014352 : List (Tree Trade) :=
  [(.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[5,4,8,2,1],[6,11,10,9,3],[]⟩),
   (.leaf ⟨false,[5,9,2,1,7],[6,11,10,4,3],[]⟩),
   (.leaf ⟨false,[5,10,1,7,8],[6,11,2,3,4],[]⟩),
   (.leaf ⟨false,[11,1,7,8,9],[6,5,4,3,2],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[6,11,10,9,8],[2,3,4,5,0],[]⟩),
   (.leaf ⟨false,[6,11,2,9,4],[10,5,0,7,3],[]⟩),
   (.leaf ⟨false,[6,11,10,4,8],[2,3,7,0,5],[]⟩),
   (.leaf ⟨true,[6,5,4,8,2],[11,0,7,3,9],[]⟩),
   (.leaf ⟨false,[6,5,4,8,2],[10,9,3,7,0],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[3,4,5,11,1],[]⟩),
   (.leaf ⟨true,[1,6,5,9,8],[3,4,10,11,0],[]⟩),
   (.leaf ⟨true,[1,6,5,4,3],[9,10,11,0,7],[]⟩),
   (.leaf ⟨false,[1,6,5,4,8],[3,7,0,11,10],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[8,7,1,10,5],[4,9,2,11,0],[]⟩),
   (.leaf ⟨true,[2,1,6,5,4],[8,9,10,11,0],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[4,5,0,1,2],[]⟩),
   (.leaf ⟨false,[2,11,6,7,4],[8,9,5,0,1],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[4,9,2,1,0],[]⟩),
   (.leaf ⟨false,[8,9,10,1,0],[5,11,2,3,7],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[8,2,1,6,5],[10,11,0,7,3],[]⟩),
   (.leaf ⟨false,[8,2,1,6,5],[9,3,7,0,11],[]⟩),
   (.leaf ⟨false,[8,9,5,6,1],[10,2,3,7,0],[]⟩),
   (.leaf ⟨false,[4,8,2,1,0],[11,10,9,3,7],[]⟩),
   (.leaf ⟨false,[4,8,2,11,6],[0,1,10,9,3],[]⟩),
   (.leaf ⟨false,[9,2,11,6,7],[0,1,10,4,3],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[4,8,2,1,6],[0,7,3,9,10],[]⟩)]
private theorem page014352 : Checked (shape [0,1,4,3,5,2]) :=
  ⟨rows014352, cover014352, trades014352, by decide +kernel, by decide +kernel⟩

private def rows014523 : Rows := [[1,2,3,4,5,6,7,8,9,10,11],[2,4,6,8,10],[3,4,5,6,7,8,9,10,11],[4,6,8,10],[5,6,7,8,9,10,11],[6,8,10],[7,8,9,10,11],[8,10],[9,10,11],[10],[11],[]]
private def cover014523 : Tree Ids :=
  (.ask 0 (.ask 2 (.ask 4 (.ask 6 (.ask 8 (.ask 10 (.leaf [5,9,1,7,3,11]) (.leaf [6,11,10,9,8,7])) (.leaf [6,11,10,9,8,7])) (.leaf [6,11,10,9,8,7])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades014523 : List (Tree Trade) :=
  [(.leaf ⟨false,[11,10,9,8,7],[6,5,4,3,2],[]⟩),
   (.leaf ⟨true,[5,8,7,1,10],[6,11,3,4,9],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,11,5,4],[]⟩),
   (.leaf ⟨true,[6,7,3,10,9],[1,2,11,5,8],[]⟩),
   (.leaf ⟨false,[6,1,10,3,8],[7,4,9,2,11],[]⟩),
   (.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[5,8,3,10,1],[6,11,2,9,4],[]⟩),
   (.leaf ⟨true,[6,7,3,10,9],[1,2,11,5,4],[]⟩),
   (.leaf ⟨false,[11,10,1,7,8],[6,5,4,3,2],[]⟩),
   (.leaf ⟨true,[5,8,7,1,2],[6,11,3,4,9],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[6,5,8,3,10],[9,4,7,0,11],[]⟩),
   (.leaf ⟨false,[6,11,10,9,8],[2,3,7,0,5],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[2,3,4,5,0],[]⟩),
   (.leaf ⟨false,[6,11,10,9,4],[2,3,7,0,5],[]⟩),
   (.leaf ⟨false,[6,5,8,3,2],[9,4,7,0,11],[]⟩),
   (.leaf ⟨false,[9,8,7,6,11],[10,1,0,5,4],[]⟩),
   (.leaf ⟨true,[1,6,11,3,8],[10,9,5,0,7],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[3,4,9,1,0],[]⟩),
   (.leaf ⟨true,[10,11,5,8,7],[3,4,9,1,0],[]⟩),
   (.leaf ⟨false,[9,8,3,11,6],[10,1,0,5,4],[]⟩),
   (.leaf ⟨true,[1,6,11,3,4],[10,9,5,0,7],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[1,6,5,8,3],[10,9,4,7,0],[]⟩),
   (.leaf ⟨false,[10,1,6,5,8],[7,0,11,2,9],[]⟩),
   (.leaf ⟨false,[10,9,8,7,0],[4,5,11,2,1],[]⟩),
   (.leaf ⟨false,[10,1,6,5,4],[7,0,11,2,9],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨false,[7,6,11,10,9],[8,3,2,1,0],[]⟩),
   (.leaf ⟨true,[3,10,9,5,0],[8,7,1,2,11],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨false,[3,10,1,6,5],[8,7,0,11,2],[]⟩),
   (.leaf ⟨true,[8,9,1,6,11],[5,0,7,3,2],[]⟩),
   (.leaf ⟨false,[7,6,5,9,10],[8,3,2,1,0],[]⟩),
   (.leaf ⟨false,[8,3,10,1,0],[11,2,9,4,7],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[0,1,2,3,4],[]⟩),
   (.leaf ⟨false,[8,7,6,11,2],[0,1,9,4,3],[]⟩),
   (.leaf ⟨false,[5,8,3,10,1],[0,11,2,9,4],[]⟩),
   (.leaf ⟨true,[11,10,1,7,4],[0,5,9,2,3],[]⟩),
   (.leaf ⟨false,[11,10,1,7,8],[0,5,4,3,2],[]⟩),
   (.leaf ⟨true,[5,8,7,1,2],[0,11,3,4,9],[]⟩),
   (.leaf ⟨false,[0,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[6,11,10,9,4],[3,2,1,0,5],[]⟩),
   (.leaf ⟨false,[6,11,3,8,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨false,[3,10,1,6,5],[4,7,0,11,2],[]⟩),
   (.leaf ⟨true,[7,6,5,9,2],[4,3,11,0,1],[]⟩),
   (.leaf ⟨false,[7,6,5,9,10],[4,3,2,1,0],[]⟩),
   (.leaf ⟨false,[8,7,6,11,2],[1,0,5,4,3],[]⟩),
   (.leaf ⟨false,[1,6,5,8,3],[2,9,4,7,0],[]⟩)]
private theorem page014523 : Checked (shape [0,1,4,5,2,3]) :=
  ⟨rows014523, cover014523, trades014523, by decide +kernel, by decide +kernel⟩

private def rows015342 : Rows := [[6,7,11],[6,7,11],[8,9,10],[8,9,10],[8,9,10],[6,7,11],[],[],[],[],[],[]]
private def cover015342 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,8,9,10,1])) (.ask 5 (.leaf [6,11,2,3,4,7]) (.leaf [0,5,4,3,2,1]))) (.ask 5 (.leaf [6,11,2,3,4,7]) (.leaf [0,5,4,3,2,1]))) (.ask 5 (.leaf [6,11,2,3,4,7]) (.leaf [0,5,4,3,2,1]))) (.ask 2 (.ask 3 (.ask 4 (.leaf [0,5,8,9,10,1]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))) (.ask 2 (.ask 3 (.ask 4 (.leaf [0,5,8,9,10,1]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])))
private def trades015342 : List (Tree Trade) :=
  [(.ask 2 (.ask 3 (.ask 4 (.leaf ⟨true,[5,4,3,2,1],[1,2,3,4,5],[[0,11,10,9,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[5,8,9,10,1],[1,10,9,8,5],[[0,11,2,3,4,7],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[5,8,9,10,1],[1,10,9,8,5],[[0,11,2,3,4,7],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[5,8,9,10,1],[1,10,9,8,5],[[0,11,2,3,4,7],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[5,4,3,2,1],[6,11,2,3,4],[[0,5,8,9,10,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[5,8,9,10,1],[6,11,10,9,8],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[5,8,9,10,1],[6,11,10,9,8],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[5,8,9,10,1],[6,11,10,9,8],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[6,7,4,3,2],[1,2,3,4,5],[[0,5,8,9,10,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[6,7,8,9,10],[1,10,9,8,5],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[6,7,8,9,10],[1,10,9,8,5],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[6,7,8,9,10],[1,10,9,8,5],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[7,4,3,2,11],[2,3,4,5,0],[[0,5,8,9,10,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[7,8,9,10,11],[10,9,8,5,0],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[10,9,8,5,0],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[7,8,9,10,11],[10,9,8,5,0],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨true,[0,11,2,3,4],[2,3,4,5,0],[[5,8,9,10,1,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[0,11,10,9,8],[10,9,8,5,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[10,9,8,5,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[0,11,10,9,8],[10,9,8,5,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[0,5,4,3,2],[2,3,4,7,0],[[5,8,9,10,1,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[0,5,8,9,10],[10,9,8,7,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[0,5,8,9,10],[10,9,8,7,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[0,5,8,9,10],[10,9,8,7,0],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨true,[1,0,5,4,3],[3,10,1,0,5],[[6,11,2,9,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[11,6,7,4,3],[3,10,11,6,7],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[11,6,7,4,3],[3,10,11,6,7],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[11,6,7,4,3],[3,10,11,6,7],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[1,0,5,4,3],[8,5,0,1,10],[[6,11,2,3,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,6,7,4,3],[8,7,6,11,10],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[11,6,7,4,3],[8,7,6,11,10],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[11,6,7,4,3],[8,7,6,11,10],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[1,0,5,8,3],[3,4,5,0,1],[[6,11,2,9,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[11,6,7,8,3],[3,4,7,6,11],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[11,6,7,8,3],[3,4,7,6,11],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[11,6,7,8,3],[3,4,7,6,11],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[9,10,1,0,5],[4,5,0,1,2],[[6,11,2,3,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[9,10,11,6,7],[4,7,6,11,2],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[9,10,11,6,7],[4,7,6,11,2],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[9,10,11,6,7],[4,7,6,11,2],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨true,[2,1,0,5,4],[4,5,0,1,2],[[6,11,10,3,8,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[2,11,6,7,4],[4,7,6,11,2],[[0,5,8,3,10,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[2,11,6,7,4],[4,7,6,11,2],[[0,5,8,3,10,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[2,11,6,7,4],[4,7,6,11,2],[[0,5,8,3,10,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[2,1,0,5,4],[9,8,5,0,1],[[6,11,2,3,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[2,11,6,7,4],[9,8,7,6,11],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[2,11,6,7,4],[9,8,7,6,11],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[2,11,6,7,4],[9,8,7,6,11],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[3,2,1,0,5],[5,0,1,10,3],[[6,11,2,9,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[3,2,11,6,7],[7,6,11,10,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[3,2,11,6,7],[7,6,11,10,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[3,2,11,6,7],[7,6,11,10,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨false,[10,1,0,5,8],[5,0,1,2,3],[[6,11,2,3,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[10,11,6,7,8],[7,6,11,2,3],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[10,11,6,7,8],[7,6,11,2,3],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨false,[10,11,6,7,8],[7,6,11,2,3],[[0,5,4,3,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 0 (.ask 1 (.ask 5 (.leaf ⟨true,[3,8,5,0,1],[5,0,1,2,3],[[6,11,2,9,4,7],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[3,8,7,6,11],[7,6,11,2,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[3,8,7,6,11],[7,6,11,2,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)) (.leaf ⟨true,[3,8,7,6,11],[7,6,11,2,3],[[0,5,4,9,2,1],[0,5,8,9,10,1]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,2,1,0],[11,2,3,4,7],[[0,5,8,9,10,1],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,9,10,1,0],[11,10,9,8,7],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[8,9,10,1,0],[11,10,9,8,7],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[8,9,10,1,0],[11,10,9,8,7],[[0,5,4,3,2,1],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨false,[4,3,2,11,0],[0,1,2,3,4],[[5,8,9,10,1,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨false,[8,9,10,11,0],[0,1,10,9,8],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[8,9,10,11,0],[0,1,10,9,8],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨false,[8,9,10,11,0],[0,1,10,9,8],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)),
   (.ask 2 (.ask 3 (.ask 4 (.leaf ⟨true,[4,3,2,1,0],[0,7,4,3,2],[[5,8,9,10,1,6],[6,11,10,9,8,7]]⟩) (.leaf ⟨true,[8,9,10,1,0],[0,7,8,9,10],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[8,9,10,1,0],[0,7,8,9,10],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩)) (.leaf ⟨true,[8,9,10,1,0],[0,7,8,9,10],[[5,4,3,2,1,6],[6,11,2,3,4,7]]⟩))]
private theorem page015342 : Checked (shape [0,1,5,3,4,2]) :=
  ⟨rows015342, cover015342, trades015342, by decide +kernel, by decide +kernel⟩

private def rows024153 : Rows := [[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[6,7,8,9,10,11],[],[],[],[],[],[]]
private def cover024153 : Tree Ids :=
  (.ask 0 (.ask 1 (.ask 2 (.ask 3 (.ask 4 (.ask 5 (.leaf [6,11,10,9,8,7]) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1])) (.leaf [0,5,4,3,2,1]))
private def trades024153 : List (Tree Trade) :=
  [(.leaf ⟨true,[11,10,9,8,7],[1,2,3,4,5],[]⟩),
   (.leaf ⟨false,[5,9,8,3,2],[1,6,11,10,4],[]⟩),
   (.leaf ⟨true,[6,7,3,10,9],[1,2,11,5,4],[]⟩),
   (.leaf ⟨false,[5,10,2,7,8],[1,6,11,3,4],[]⟩),
   (.leaf ⟨false,[11,2,7,8,9],[1,6,5,4,3],[]⟩),
   (.leaf ⟨false,[6,7,8,9,10],[1,2,3,4,5],[]⟩),
   (.leaf ⟨true,[0,11,10,4,7],[2,3,8,9,5],[]⟩),
   (.leaf ⟨false,[9,4,3,11,6],[2,10,5,0,8],[]⟩),
   (.leaf ⟨false,[9,10,11,6,7],[2,3,4,5,0],[]⟩),
   (.leaf ⟨true,[8,7,6,11,10],[2,3,4,5,0],[]⟩),
   (.leaf ⟨false,[8,7,2,11,5],[6,0,9,4,3],[]⟩),
   (.leaf ⟨false,[8,7,6,5,10],[2,3,4,9,0],[]⟩),
   (.leaf ⟨false,[7,8,9,10,11],[3,4,5,0,1],[]⟩),
   (.leaf ⟨true,[6,11,10,9,8],[3,4,5,0,1],[]⟩),
   (.leaf ⟨false,[1,0,11,10,4],[3,7,6,5,9],[]⟩),
   (.leaf ⟨false,[6,11,10,4,8],[3,7,1,0,5],[]⟩),
   (.leaf ⟨true,[1,8,4,5,11],[3,7,6,0,9],[]⟩),
   (.leaf ⟨false,[7,8,0,5,10],[3,4,9,1,6],[]⟩),
   (.leaf ⟨false,[2,7,8,9,5],[4,10,11,0,1],[]⟩),
   (.leaf ⟨true,[10,5,6,1,8],[4,9,0,11,2],[]⟩),
   (.leaf ⟨false,[10,9,0,6,7],[4,5,11,2,1],[]⟩),
   (.leaf ⟨false,[2,6,5,4,8],[7,1,0,11,10],[]⟩),
   (.leaf ⟨false,[11,6,7,8,9],[4,5,0,1,2],[]⟩),
   (.leaf ⟨true,[10,9,8,7,6],[4,5,0,1,2],[]⟩),
   (.leaf ⟨false,[7,1,9,10,11],[5,0,8,3,2],[]⟩),
   (.leaf ⟨false,[8,9,10,11,6],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,6,11,10,9],[5,0,1,2,3],[]⟩),
   (.leaf ⟨true,[7,1,0,11,10],[5,6,2,3,8],[]⟩),
   (.leaf ⟨false,[3,11,6,1,9],[5,0,8,7,2],[]⟩),
   (.leaf ⟨false,[7,1,0,5,10],[9,8,3,2,6],[]⟩),
   (.leaf ⟨false,[9,1,7,3,11],[0,8,4,10,2],[]⟩),
   (.leaf ⟨false,[9,8,3,11,6],[0,1,2,10,4],[]⟩),
   (.leaf ⟨false,[10,11,0,1,7],[6,2,3,4,9],[]⟩),
   (.leaf ⟨false,[10,11,6,7,8],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,8,7,6,11],[0,1,2,3,4],[]⟩),
   (.leaf ⟨true,[9,8,3,2,6],[0,1,7,4,10],[]⟩)]
private theorem page024153 : Checked (shape [0,2,4,1,5,3]) :=
  ⟨rows024153, cover024153, trades024153, by decide +kernel, by decide +kernel⟩

private def Covers (t : ℕ) (xs : List Ids) : Prop :=
  ∀ l ∈ xs, ∃ z r, relabelOK t (0 :: l) z r = true ∧ Checked (shape z)

private theorem done (t : ℕ) : Covers t [] := by
  intro l hl
  cases hl

private theorem addOrder {t : ℕ} (l z r : Ids) {ls : List Ids}
    (ok : relabelOK t (0 :: l) z r = true) (p : Checked (shape z))
    (h : Covers t ls) : Covers t (l :: ls) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨z, r, ok, p⟩
  · exact h x hx


private theorem group3_0 : Covers 3 [[1,2],[2,1]] :=
  addOrder [1,2] [0,1,2] [0,1,2] rfl page012 <|
  addOrder [2,1] [0,1,2] [0,2,1] rfl page012 <|
  done 3

private theorem all3 : Covers 3 (List.range' 1 (3 - 1)).permutations' := group3_0

private theorem group4_0 : Covers 4 [[1,2,3],[2,1,3],[2,3,1],[1,3,2],[3,1,2],[3,2,1]] :=
  addOrder [1,2,3] [0,1,2,3] [0,1,2,3] rfl page0123 <|
  addOrder [2,1,3] [0,1,3,2] [0,3,2,1] rfl page0132 <|
  addOrder [2,3,1] [0,1,3,2] [0,1,2,3] rfl page0132 <|
  addOrder [1,3,2] [0,1,3,2] [0,1,2,3] rfl page0132 <|
  addOrder [3,1,2] [0,1,3,2] [0,3,2,1] rfl page0132 <|
  addOrder [3,2,1] [0,1,2,3] [0,3,2,1] rfl page0123 <|
  done 4

private theorem all4 : Covers 4 (List.range' 1 (4 - 1)).permutations' := group4_0

private theorem group5_20 : Covers 5 [[1,4,3,2],[4,1,3,2],[4,3,1,2],[4,3,2,1]] :=
  addOrder [1,4,3,2] [0,1,2,4,3] [4,3,2,1,0] rfl page01243 <|
  addOrder [4,1,3,2] [0,1,3,4,2] [4,0,1,2,3] rfl page01342 <|
  addOrder [4,3,1,2] [0,1,2,4,3] [0,4,3,2,1] rfl page01243 <|
  addOrder [4,3,2,1] [0,1,2,3,4] [0,4,3,2,1] rfl page01234 <|
  done 5

private theorem group5_10 : Covers 5 [[3,4,1,2],[3,4,2,1],[1,2,4,3],[2,1,4,3],[2,4,1,3],[2,4,3,1],[1,4,2,3],[4,1,2,3],[4,2,1,3],[4,2,3,1],[1,4,3,2],[4,1,3,2],[4,3,1,2],[4,3,2,1]] :=
  addOrder [3,4,1,2] [0,1,3,4,2] [3,4,0,1,2] rfl page01342 <|
  addOrder [3,4,2,1] [0,1,2,4,3] [0,1,2,3,4] rfl page01243 <|
  addOrder [1,2,4,3] [0,1,2,4,3] [0,1,2,3,4] rfl page01243 <|
  addOrder [2,1,4,3] [0,1,3,4,2] [2,1,0,4,3] rfl page01342 <|
  addOrder [2,4,1,3] [0,2,4,1,3] [0,1,2,3,4] rfl page02413 <|
  addOrder [2,4,3,1] [0,1,3,4,2] [0,1,2,3,4] rfl page01342 <|
  addOrder [1,4,2,3] [0,1,3,4,2] [1,0,4,3,2] rfl page01342 <|
  addOrder [4,1,2,3] [0,1,2,4,3] [1,2,3,4,0] rfl page01243 <|
  addOrder [4,2,1,3] [0,1,3,4,2] [0,4,3,2,1] rfl page01342 <|
  addOrder [4,2,3,1] [0,1,2,4,3] [4,0,1,2,3] rfl page01243 <|
  group5_20

private theorem group5_0 : Covers 5 [[1,2,3,4],[2,1,3,4],[2,3,1,4],[2,3,4,1],[1,3,2,4],[3,1,2,4],[3,2,1,4],[3,2,4,1],[1,3,4,2],[3,1,4,2],[3,4,1,2],[3,4,2,1],[1,2,4,3],[2,1,4,3],[2,4,1,3],[2,4,3,1],[1,4,2,3],[4,1,2,3],[4,2,1,3],[4,2,3,1],[1,4,3,2],[4,1,3,2],[4,3,1,2],[4,3,2,1]] :=
  addOrder [1,2,3,4] [0,1,2,3,4] [0,1,2,3,4] rfl page01234 <|
  addOrder [2,1,3,4] [0,1,2,4,3] [0,4,3,2,1] rfl page01243 <|
  addOrder [2,3,1,4] [0,1,3,4,2] [3,2,1,0,4] rfl page01342 <|
  addOrder [2,3,4,1] [0,1,2,4,3] [2,3,4,0,1] rfl page01243 <|
  addOrder [1,3,2,4] [0,1,2,4,3] [1,0,4,3,2] rfl page01243 <|
  addOrder [3,1,2,4] [0,1,3,4,2] [0,4,3,2,1] rfl page01342 <|
  addOrder [3,2,1,4] [0,1,2,4,3] [3,2,1,0,4] rfl page01243 <|
  addOrder [3,2,4,1] [0,1,3,4,2] [2,3,4,0,1] rfl page01342 <|
  addOrder [1,3,4,2] [0,1,3,4,2] [0,1,2,3,4] rfl page01342 <|
  addOrder [3,1,4,2] [0,2,4,1,3] [0,4,3,2,1] rfl page02413 <|
  group5_10

private theorem all5 : Covers 5 (List.range' 1 (5 - 1)).permutations' := group5_0

private theorem group6_110 : Covers 6 [[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,5,4,2,3] [0,1,3,2,5,4] [5,4,3,2,1,0] rfl page013254 <|
  addOrder [5,1,4,2,3] [0,1,4,3,5,2] [5,0,1,2,3,4] rfl page014352 <|
  addOrder [5,4,1,2,3] [0,1,2,5,4,3] [0,5,4,3,2,1] rfl page012543 <|
  addOrder [5,4,2,1,3] [0,1,2,4,5,3] [0,5,4,3,2,1] rfl page012453 <|
  addOrder [5,4,2,3,1] [0,1,2,3,5,4] [4,5,0,1,2,3] rfl page012354 <|
  addOrder [1,5,4,3,2] [0,1,2,3,5,4] [5,4,3,2,1,0] rfl page012354 <|
  addOrder [5,1,4,3,2] [0,1,2,4,5,3] [4,3,2,1,0,5] rfl page012453 <|
  addOrder [5,4,1,3,2] [0,1,2,4,5,3] [4,5,0,1,2,3] rfl page012453 <|
  addOrder [5,4,3,1,2] [0,1,2,3,5,4] [0,5,4,3,2,1] rfl page012354 <|
  addOrder [5,4,3,2,1] [0,1,2,3,4,5] [0,5,4,3,2,1] rfl page012345 <|
  done 6

private theorem group6_100 : Covers 6 [[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,5,4,3] [0,1,2,5,4,3] [0,1,2,3,4,5] rfl page012543 <|
  addOrder [2,1,5,4,3] [0,1,2,4,5,3] [3,4,5,0,1,2] rfl page012453 <|
  addOrder [2,5,1,4,3] [0,1,4,2,5,3] [4,3,2,1,0,5] rfl page014253 <|
  addOrder [2,5,4,1,3] [0,1,4,2,5,3] [5,4,3,2,1,0] rfl page014253 <|
  addOrder [2,5,4,3,1] [0,1,2,4,5,3] [5,4,3,2,1,0] rfl page012453 <|
  addOrder [1,5,2,4,3] [0,1,4,3,5,2] [1,0,5,4,3,2] rfl page014352 <|
  addOrder [5,1,2,4,3] [0,1,3,2,5,4] [1,2,3,4,5,0] rfl page013254 <|
  addOrder [5,2,1,4,3] [0,1,4,5,2,3] [0,5,4,3,2,1] rfl page014523 <|
  addOrder [5,2,4,1,3] [0,1,4,2,5,3] [0,5,4,3,2,1] rfl page014253 <|
  addOrder [5,2,4,3,1] [0,1,2,4,5,3] [5,0,1,2,3,4] rfl page012453 <|
  group6_110

private theorem group6_90 : Covers 6 [[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,5,3,2,4] [0,1,3,5,4,2] [1,0,5,4,3,2] rfl page013542 <|
  addOrder [5,1,3,2,4] [0,1,5,3,4,2] [0,5,4,3,2,1] rfl page015342 <|
  addOrder [5,3,1,2,4] [0,1,3,5,4,2] [0,5,4,3,2,1] rfl page013542 <|
  addOrder [5,3,2,1,4] [0,1,2,4,5,3] [1,2,3,4,5,0] rfl page012453 <|
  addOrder [5,3,2,4,1] [0,1,2,4,5,3] [1,0,5,4,3,2] rfl page012453 <|
  addOrder [1,5,3,4,2] [0,1,5,3,4,2] [0,1,2,3,4,5] rfl page015342 <|
  addOrder [5,1,3,4,2] [0,1,3,5,4,2] [5,0,1,2,3,4] rfl page013542 <|
  addOrder [5,3,1,4,2] [0,1,3,5,2,4] [0,5,4,3,2,1] rfl page013524 <|
  addOrder [5,3,4,1,2] [0,1,3,2,5,4] [0,5,4,3,2,1] rfl page013254 <|
  addOrder [5,3,4,2,1] [0,1,2,3,5,4] [5,0,1,2,3,4] rfl page012354 <|
  group6_100

private theorem group6_80 : Covers 6 [[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,5,3,4] [0,1,2,4,5,3] [2,1,0,5,4,3] rfl page012453 <|
  addOrder [2,1,5,3,4] [0,1,3,5,4,2] [2,1,0,5,4,3] rfl page013542 <|
  addOrder [2,5,1,3,4] [0,1,3,5,2,4] [3,4,5,0,1,2] rfl page013524 <|
  addOrder [2,5,3,1,4] [0,2,4,1,5,3] [2,1,0,5,4,3] rfl page024153 <|
  addOrder [2,5,3,4,1] [0,1,4,3,5,2] [0,1,2,3,4,5] rfl page014352 <|
  addOrder [1,5,2,3,4] [0,1,2,4,5,3] [2,3,4,5,0,1] rfl page012453 <|
  addOrder [5,1,2,3,4] [0,1,2,3,5,4] [1,2,3,4,5,0] rfl page012354 <|
  addOrder [5,2,1,3,4] [0,1,3,2,5,4] [3,4,5,0,1,2] rfl page013254 <|
  addOrder [5,2,3,1,4] [0,1,4,3,5,2] [0,5,4,3,2,1] rfl page014352 <|
  addOrder [5,2,3,4,1] [0,1,2,5,4,3] [5,0,1,2,3,4] rfl page012543 <|
  group6_90

private theorem group6_70 : Covers 6 [[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,3,5,2,4] [0,1,3,5,2,4] [0,1,2,3,4,5] rfl page013524 <|
  addOrder [3,1,5,2,4] [0,2,4,1,5,3] [0,5,4,3,2,1] rfl page024153 <|
  addOrder [3,5,1,2,4] [0,1,3,5,2,4] [1,2,3,4,5,0] rfl page013524 <|
  addOrder [3,5,2,1,4] [0,1,4,2,5,3] [2,1,0,5,4,3] rfl page014253 <|
  addOrder [3,5,2,4,1] [0,1,4,2,5,3] [0,1,2,3,4,5] rfl page014253 <|
  addOrder [1,3,5,4,2] [0,1,3,5,4,2] [0,1,2,3,4,5] rfl page013542 <|
  addOrder [3,1,5,4,2] [0,1,3,5,2,4] [5,4,3,2,1,0] rfl page013524 <|
  addOrder [3,5,1,4,2] [0,2,4,1,5,3] [0,1,2,3,4,5] rfl page024153 <|
  addOrder [3,5,4,1,2] [0,1,4,3,5,2] [5,4,3,2,1,0] rfl page014352 <|
  addOrder [3,5,4,2,1] [0,1,2,4,5,3] [0,1,2,3,4,5] rfl page012453 <|
  group6_80

private theorem group6_60 : Covers 6 [[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,3,5,4] [0,1,2,3,5,4] [0,1,2,3,4,5] rfl page012354 <|
  addOrder [2,1,3,5,4] [0,1,5,3,4,2] [2,1,0,5,4,3] rfl page015342 <|
  addOrder [2,3,1,5,4] [0,1,3,5,4,2] [3,2,1,0,5,4] rfl page013542 <|
  addOrder [2,3,5,1,4] [0,1,3,5,2,4] [2,3,4,5,0,1] rfl page013524 <|
  addOrder [2,3,5,4,1] [0,1,3,2,5,4] [2,3,4,5,0,1] rfl page013254 <|
  addOrder [1,3,2,5,4] [0,1,3,2,5,4] [0,1,2,3,4,5] rfl page013254 <|
  addOrder [3,1,2,5,4] [0,1,4,3,5,2] [1,2,3,4,5,0] rfl page014352 <|
  addOrder [3,2,1,5,4] [0,1,2,4,5,3] [3,2,1,0,5,4] rfl page012453 <|
  addOrder [3,2,5,1,4] [0,1,4,2,5,3] [3,2,1,0,5,4] rfl page014253 <|
  addOrder [3,2,5,4,1] [0,1,4,5,2,3] [0,1,2,3,4,5] rfl page014523 <|
  group6_70

private theorem group6_50 : Covers 6 [[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,4,5,2,3] [0,1,4,5,2,3] [0,1,2,3,4,5] rfl page014523 <|
  addOrder [4,1,5,2,3] [0,1,4,2,5,3] [2,3,4,5,0,1] rfl page014253 <|
  addOrder [4,5,1,2,3] [0,1,2,4,5,3] [3,2,1,0,5,4] rfl page012453 <|
  addOrder [4,5,2,1,3] [0,1,4,3,5,2] [4,5,0,1,2,3] rfl page014352 <|
  addOrder [4,5,2,3,1] [0,1,3,2,5,4] [0,1,2,3,4,5] rfl page013254 <|
  addOrder [1,4,5,3,2] [0,1,3,2,5,4] [3,2,1,0,5,4] rfl page013254 <|
  addOrder [4,1,5,3,2] [0,1,3,5,2,4] [3,2,1,0,5,4] rfl page013524 <|
  addOrder [4,5,1,3,2] [0,1,3,5,4,2] [4,5,0,1,2,3] rfl page013542 <|
  addOrder [4,5,3,1,2] [0,1,5,3,4,2] [4,5,0,1,2,3] rfl page015342 <|
  addOrder [4,5,3,2,1] [0,1,2,3,5,4] [0,1,2,3,4,5] rfl page012354 <|
  group6_60

private theorem group6_40 : Covers 6 [[1,2,4,5,3],[2,1,4,5,3],[2,4,1,5,3],[2,4,5,1,3],[2,4,5,3,1],[1,4,2,5,3],[4,1,2,5,3],[4,2,1,5,3],[4,2,5,1,3],[4,2,5,3,1],[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,4,5,3] [0,1,2,4,5,3] [0,1,2,3,4,5] rfl page012453 <|
  addOrder [2,1,4,5,3] [0,1,4,3,5,2] [2,1,0,5,4,3] rfl page014352 <|
  addOrder [2,4,1,5,3] [0,2,4,1,5,3] [0,1,2,3,4,5] rfl page024153 <|
  addOrder [2,4,5,1,3] [0,1,3,5,2,4] [4,5,0,1,2,3] rfl page013524 <|
  addOrder [2,4,5,3,1] [0,1,3,5,4,2] [0,1,2,3,4,5] rfl page013542 <|
  addOrder [1,4,2,5,3] [0,1,4,2,5,3] [0,1,2,3,4,5] rfl page014253 <|
  addOrder [4,1,2,5,3] [0,1,4,2,5,3] [1,2,3,4,5,0] rfl page014253 <|
  addOrder [4,2,1,5,3] [0,1,3,5,2,4] [2,1,0,5,4,3] rfl page013524 <|
  addOrder [4,2,5,1,3] [0,2,4,1,5,3] [0,5,4,3,2,1] rfl page024153 <|
  addOrder [4,2,5,3,1] [0,1,3,5,2,4] [0,1,2,3,4,5] rfl page013524 <|
  group6_50

private theorem group6_30 : Covers 6 [[1,4,3,2,5],[4,1,3,2,5],[4,3,1,2,5],[4,3,2,1,5],[4,3,2,5,1],[1,4,3,5,2],[4,1,3,5,2],[4,3,1,5,2],[4,3,5,1,2],[4,3,5,2,1],[1,2,4,5,3],[2,1,4,5,3],[2,4,1,5,3],[2,4,5,1,3],[2,4,5,3,1],[1,4,2,5,3],[4,1,2,5,3],[4,2,1,5,3],[4,2,5,1,3],[4,2,5,3,1],[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,4,3,2,5] [0,1,2,5,4,3] [1,0,5,4,3,2] rfl page012543 <|
  addOrder [4,1,3,2,5] [0,1,4,3,5,2] [0,5,4,3,2,1] rfl page014352 <|
  addOrder [4,3,1,2,5] [0,1,3,2,5,4] [4,3,2,1,0,5] rfl page013254 <|
  addOrder [4,3,2,1,5] [0,1,2,3,5,4] [4,3,2,1,0,5] rfl page012354 <|
  addOrder [4,3,2,5,1] [0,1,2,4,5,3] [2,3,4,5,0,1] rfl page012453 <|
  addOrder [1,4,3,5,2] [0,1,4,3,5,2] [0,1,2,3,4,5] rfl page014352 <|
  addOrder [4,1,3,5,2] [0,2,4,1,5,3] [4,5,0,1,2,3] rfl page024153 <|
  addOrder [4,3,1,5,2] [0,1,3,5,2,4] [4,3,2,1,0,5] rfl page013524 <|
  addOrder [4,3,5,1,2] [0,1,3,5,4,2] [3,4,5,0,1,2] rfl page013542 <|
  addOrder [4,3,5,2,1] [0,1,2,4,5,3] [2,1,0,5,4,3] rfl page012453 <|
  group6_40

private theorem group6_20 : Covers 6 [[1,2,4,3,5],[2,1,4,3,5],[2,4,1,3,5],[2,4,3,1,5],[2,4,3,5,1],[1,4,2,3,5],[4,1,2,3,5],[4,2,1,3,5],[4,2,3,1,5],[4,2,3,5,1],[1,4,3,2,5],[4,1,3,2,5],[4,3,1,2,5],[4,3,2,1,5],[4,3,2,5,1],[1,4,3,5,2],[4,1,3,5,2],[4,3,1,5,2],[4,3,5,1,2],[4,3,5,2,1],[1,2,4,5,3],[2,1,4,5,3],[2,4,1,5,3],[2,4,5,1,3],[2,4,5,3,1],[1,4,2,5,3],[4,1,2,5,3],[4,2,1,5,3],[4,2,5,1,3],[4,2,5,3,1],[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,4,3,5] [0,1,2,3,5,4] [2,1,0,5,4,3] rfl page012354 <|
  addOrder [2,1,4,3,5] [0,1,3,2,5,4] [0,5,4,3,2,1] rfl page013254 <|
  addOrder [2,4,1,3,5] [0,1,3,5,2,4] [0,5,4,3,2,1] rfl page013524 <|
  addOrder [2,4,3,1,5] [0,1,3,5,4,2] [4,3,2,1,0,5] rfl page013542 <|
  addOrder [2,4,3,5,1] [0,1,5,3,4,2] [0,1,2,3,4,5] rfl page015342 <|
  addOrder [1,4,2,3,5] [0,1,2,4,5,3] [1,0,5,4,3,2] rfl page012453 <|
  addOrder [4,1,2,3,5] [0,1,2,4,5,3] [1,2,3,4,5,0] rfl page012453 <|
  addOrder [4,2,1,3,5] [0,1,3,5,4,2] [0,5,4,3,2,1] rfl page013542 <|
  addOrder [4,2,3,1,5] [0,1,5,3,4,2] [0,5,4,3,2,1] rfl page015342 <|
  addOrder [4,2,3,5,1] [0,1,3,5,4,2] [2,3,4,5,0,1] rfl page013542 <|
  group6_30

private theorem group6_10 : Covers 6 [[1,3,4,2,5],[3,1,4,2,5],[3,4,1,2,5],[3,4,2,1,5],[3,4,2,5,1],[1,3,4,5,2],[3,1,4,5,2],[3,4,1,5,2],[3,4,5,1,2],[3,4,5,2,1],[1,2,4,3,5],[2,1,4,3,5],[2,4,1,3,5],[2,4,3,1,5],[2,4,3,5,1],[1,4,2,3,5],[4,1,2,3,5],[4,2,1,3,5],[4,2,3,1,5],[4,2,3,5,1],[1,4,3,2,5],[4,1,3,2,5],[4,3,1,2,5],[4,3,2,1,5],[4,3,2,5,1],[1,4,3,5,2],[4,1,3,5,2],[4,3,1,5,2],[4,3,5,1,2],[4,3,5,2,1],[1,2,4,5,3],[2,1,4,5,3],[2,4,1,5,3],[2,4,5,1,3],[2,4,5,3,1],[1,4,2,5,3],[4,1,2,5,3],[4,2,1,5,3],[4,2,5,1,3],[4,2,5,3,1],[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,3,4,2,5] [0,1,2,4,5,3] [5,0,1,2,3,4] rfl page012453 <|
  addOrder [3,1,4,2,5] [0,1,4,2,5,3] [0,5,4,3,2,1] rfl page014253 <|
  addOrder [3,4,1,2,5] [0,1,4,5,2,3] [0,5,4,3,2,1] rfl page014523 <|
  addOrder [3,4,2,1,5] [0,1,3,2,5,4] [2,1,0,5,4,3] rfl page013254 <|
  addOrder [3,4,2,5,1] [0,1,4,3,5,2] [4,3,2,1,0,5] rfl page014352 <|
  addOrder [1,3,4,5,2] [0,1,2,4,5,3] [5,4,3,2,1,0] rfl page012453 <|
  addOrder [3,1,4,5,2] [0,1,4,2,5,3] [4,5,0,1,2,3] rfl page014253 <|
  addOrder [3,4,1,5,2] [0,1,4,2,5,3] [3,4,5,0,1,2] rfl page014253 <|
  addOrder [3,4,5,1,2] [0,1,2,4,5,3] [3,4,5,0,1,2] rfl page012453 <|
  addOrder [3,4,5,2,1] [0,1,2,5,4,3] [0,1,2,3,4,5] rfl page012543 <|
  group6_20

private theorem group6_0 : Covers 6 [[1,2,3,4,5],[2,1,3,4,5],[2,3,1,4,5],[2,3,4,1,5],[2,3,4,5,1],[1,3,2,4,5],[3,1,2,4,5],[3,2,1,4,5],[3,2,4,1,5],[3,2,4,5,1],[1,3,4,2,5],[3,1,4,2,5],[3,4,1,2,5],[3,4,2,1,5],[3,4,2,5,1],[1,3,4,5,2],[3,1,4,5,2],[3,4,1,5,2],[3,4,5,1,2],[3,4,5,2,1],[1,2,4,3,5],[2,1,4,3,5],[2,4,1,3,5],[2,4,3,1,5],[2,4,3,5,1],[1,4,2,3,5],[4,1,2,3,5],[4,2,1,3,5],[4,2,3,1,5],[4,2,3,5,1],[1,4,3,2,5],[4,1,3,2,5],[4,3,1,2,5],[4,3,2,1,5],[4,3,2,5,1],[1,4,3,5,2],[4,1,3,5,2],[4,3,1,5,2],[4,3,5,1,2],[4,3,5,2,1],[1,2,4,5,3],[2,1,4,5,3],[2,4,1,5,3],[2,4,5,1,3],[2,4,5,3,1],[1,4,2,5,3],[4,1,2,5,3],[4,2,1,5,3],[4,2,5,1,3],[4,2,5,3,1],[1,4,5,2,3],[4,1,5,2,3],[4,5,1,2,3],[4,5,2,1,3],[4,5,2,3,1],[1,4,5,3,2],[4,1,5,3,2],[4,5,1,3,2],[4,5,3,1,2],[4,5,3,2,1],[1,2,3,5,4],[2,1,3,5,4],[2,3,1,5,4],[2,3,5,1,4],[2,3,5,4,1],[1,3,2,5,4],[3,1,2,5,4],[3,2,1,5,4],[3,2,5,1,4],[3,2,5,4,1],[1,3,5,2,4],[3,1,5,2,4],[3,5,1,2,4],[3,5,2,1,4],[3,5,2,4,1],[1,3,5,4,2],[3,1,5,4,2],[3,5,1,4,2],[3,5,4,1,2],[3,5,4,2,1],[1,2,5,3,4],[2,1,5,3,4],[2,5,1,3,4],[2,5,3,1,4],[2,5,3,4,1],[1,5,2,3,4],[5,1,2,3,4],[5,2,1,3,4],[5,2,3,1,4],[5,2,3,4,1],[1,5,3,2,4],[5,1,3,2,4],[5,3,1,2,4],[5,3,2,1,4],[5,3,2,4,1],[1,5,3,4,2],[5,1,3,4,2],[5,3,1,4,2],[5,3,4,1,2],[5,3,4,2,1],[1,2,5,4,3],[2,1,5,4,3],[2,5,1,4,3],[2,5,4,1,3],[2,5,4,3,1],[1,5,2,4,3],[5,1,2,4,3],[5,2,1,4,3],[5,2,4,1,3],[5,2,4,3,1],[1,5,4,2,3],[5,1,4,2,3],[5,4,1,2,3],[5,4,2,1,3],[5,4,2,3,1],[1,5,4,3,2],[5,1,4,3,2],[5,4,1,3,2],[5,4,3,1,2],[5,4,3,2,1]] :=
  addOrder [1,2,3,4,5] [0,1,2,3,4,5] [0,1,2,3,4,5] rfl page012345 <|
  addOrder [2,1,3,4,5] [0,1,2,3,5,4] [0,5,4,3,2,1] rfl page012354 <|
  addOrder [2,3,1,4,5] [0,1,2,4,5,3] [4,5,0,1,2,3] rfl page012453 <|
  addOrder [2,3,4,1,5] [0,1,2,4,5,3] [4,3,2,1,0,5] rfl page012453 <|
  addOrder [2,3,4,5,1] [0,1,2,3,5,4] [2,3,4,5,0,1] rfl page012354 <|
  addOrder [1,3,2,4,5] [0,1,2,3,5,4] [1,0,5,4,3,2] rfl page012354 <|
  addOrder [3,1,2,4,5] [0,1,2,4,5,3] [0,5,4,3,2,1] rfl page012453 <|
  addOrder [3,2,1,4,5] [0,1,2,5,4,3] [0,5,4,3,2,1] rfl page012543 <|
  addOrder [3,2,4,1,5] [0,1,4,3,5,2] [2,3,4,5,0,1] rfl page014352 <|
  addOrder [3,2,4,5,1] [0,1,3,2,5,4] [4,5,0,1,2,3] rfl page013254 <|
  group6_10

private theorem all6 : Covers 6 (List.range' 1 (6 - 1)).permutations' := group6_0

theorem table : TableLaw := by
  intro t ht hu o ho
  obtain ⟨l,rfl,h⟩ := ho
  have hm := List.mem_permutations'.mpr h
  have hcases : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact all3 l hm
  · exact all4 l hm
  · exact all5 l hm
  · exact all6 l hm

open OMA.R_longest_path_longest_cycle_common_vertices_k_connected_R1

theorem h1_with_table :
    SplitLaw → ReverseLaw → InputLaw → CeilingLaw → CutLaw → PairLaw →
    RenameLaw → IndexLaw → RoadLaw → TourLaw → BranchLaw → OccupancyLaw →
    ShortestLaw → HalvesLaw → ExchangeLaw → ReadLaw → H1 :=
  fun s r i c k p m d a t b o q h e f =>
    h1_of_laws s r i c k p m d a t b o q h e f table

end Zhan
end

section
namespace Zhan.Basics

theorem splitLaw : SplitLaw := by
  intro n D x y z L R w
  induction L generalizing x w with
  | nil =>
    constructor
    · intro h
      cases h with
      | step e r => exact ⟨_, _, Run.edge e, r, rfl⟩
    · rintro ⟨p, q, h, r, rfl⟩
      cases h with
      | edge e => exact Run.step e r
  | cons a L ih =>
    constructor
    · intro h
      cases h with
      | step e r =>
        obtain ⟨p, q, l, t, rfl⟩ := (ih a _).mp r
        exact ⟨_, _, Run.step e l, t, (add_assoc _ _ _).symm⟩
    · rintro ⟨p, q, h, r, rfl⟩
      cases h with
      | step e l =>
        rw [add_assoc]
        exact Run.step e ((ih a _).mpr ⟨_, _, l, r, rfl⟩)

variable {n : ℕ} {D : World n} {x y : Fin n} {w : ℤ}

private theorem paySymm (h : Pay D x y w) : Pay D y x w := by
  rcases h with ⟨e, hw⟩ | ⟨h | h, hw⟩
  · exact Or.inl ⟨e.symm, hw⟩
  · exact Or.inr ⟨Or.inr h.symm, hw⟩
  · exact Or.inr ⟨Or.inl h.symm, hw⟩

theorem reverseLaw : ReverseLaw := by
  intro splitRun n D x y L w h
  induction h with
  | edge e => exact Run.edge (paySymm e)
  | @step x a y L p q e _ ih =>
    rw [List.reverse_cons]
    exact (splitRun D y x a L.reverse [] _).mpr
      ⟨q, p, ih, Run.edge (paySymm e), add_comm p q⟩

private theorem rotateRun (splitRun : SplitLaw) {X : List (Fin n)} {v : Fin n}
    (ring : Ring D X) (hv : v ∈ X) :
    ∃ R, Run D v R v D.cap ∧ (v :: R).Perm X := by
  obtain ⟨_, x, L, rfl, h⟩ := ring
  rcases List.mem_cons.mp hv with rfl | hmem
  · exact ⟨_, h, List.Perm.refl _⟩
  obtain ⟨A, B, rfl, _⟩ := List.eq_append_cons_of_mem hmem
  obtain ⟨p, q, l, r, hw⟩ := (splitRun D x x v A B _).mp h
  refine ⟨B ++ x :: A, (splitRun D v v x B A _).mpr
    ⟨q, p, r, l, hw.trans (add_comm p q)⟩, ?_⟩
  exact List.perm_append_comm (l₁ := v :: B) (l₂ := x :: A)

/-- A is the interior already assigned to the current part. Scan R for further starts. -/
private theorem scan (splitRun : SplitLaw) (S : Finset (Fin n)) (A R : List (Fin n))
    (h : Run D x (A ++ R) y w) :
    ∃ L : List (Part n),
      L.map Part.src = x :: R.filter (fun a => decide (a ∈ S)) ∧
      L.map ends = (L.map Part.src).zip ((L.map Part.src).tail ++ [y]) ∧
      Realizes D L ∧ (L.map Part.cost).sum = w ∧
      ((L.map Part.src) ++ L.flatMap Part.mid).Perm (x :: (A ++ R)) := by
  induction R generalizing A x w with
  | nil =>
    rw [List.append_nil] at h
    refine ⟨[⟨x, y, A, w⟩], rfl, rfl, ?_, ?_, ?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact h
    · exact add_zero w
    · exact List.Perm.refl _
  | cons z R ih =>
    by_cases hz : z ∈ S
    · obtain ⟨p, q, l, r, hw⟩ := (splitRun D x y z A R _).mp h
      obtain ⟨L, hs, he, hr, ht, hp⟩ := ih (x := z) (w := q) [] r
      refine ⟨⟨x, z, A, p⟩ :: L, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (p := fun a => decide (a ∈ S)) (a := z)
          (decide_eq_true hz), List.map_cons, hs]
      · rw [List.map_cons, List.map_cons, he, hs]
        rfl
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact l
        · exact hr b hb
      · rw [List.map_cons, List.sum_cons, ht]
        exact hw.symm
      · apply List.Perm.cons x
        exact (List.perm_append_comm_assoc (L.map Part.src) A (L.flatMap Part.mid)).trans
          (hp.append_left A)
    · rw [List.filter_cons_of_neg (p := fun a => decide (a ∈ S)) (a := z)
        (mt of_decide_eq_true hz)]
      have join : (A ++ [z]) ++ R = A ++ z :: R := List.append_assoc A [z] R
      rw [← join] at h ⊢
      exact ih (A ++ [z]) h

theorem cutLaw : CutLaw := by
  intro splitRun n D S v X ring sub hv
  obtain ⟨R, h, rot⟩ := rotateRun splitRun ring (List.mem_toFinset.mp (sub hv))
  obtain ⟨L, hs, he, hr, ht, hp⟩ := scan splitRun S [] R h
  have perm := hp.trans rot
  refine ⟨L, ?_, (List.nodup_append.mp (perm.symm.nodup ring.1)).1, ?_, ?_, hr, ht, perm⟩
  · rw [hs]
    rfl
  · rw [hs, ← List.filter_cons_of_pos (p := fun a => decide (a ∈ S)) (a := v)
      (decide_eq_true hv)]
    apply Finset.ext
    intro a
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun ha => ⟨rot.mem_iff.mpr (List.mem_toFinset.mp (sub ha)), ha⟩⟩
  · rw [he, hs]
    rfl

end Zhan.Basics
end

section
namespace Zhan.Input
open OMA.S_longest_path_longest_cycle_common_vertices_k_connected

variable {n : ℕ} {D : World n} {x y z : Fin n} {L : List (Fin n)} {w r : ℤ}

private theorem walkThenPay (q : D.G.Walk x y) (h : Pay D y z w) :
    Run D x q.support.tail z (q.length + w) := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, show (↑(0 : ℕ) : ℤ) + w = w by omega]
    exact Run.edge h
  | @cons a b d e q ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.length_cons,
      show (↑(q.length + 1) : ℤ) + w = 1 + (q.length + w) by omega]
    have hr := Run.step (show Pay D a b 1 from Or.inl ⟨e, rfl⟩) (ih h)
    rw [q.cons_tail_support] at hr
    exact hr

private theorem closeWalk (q : D.G.Walk x y) (hd : q.support.Nodup)
    (h : Pay D y x w) (hw : q.length + w = D.cap) : Ring D q.support := by
  refine ⟨hd, x, q.support.tail, q.cons_tail_support.symm, ?_⟩
  rw [← hw]
  exact walkThenPay q h

theorem inputLaw : InputLaw := by
  intro n G a b u p c hp hc _ _
  let D := setup G a b p.length c.length
  refine ⟨p.support, c.dropLast.support, ?_, ?_, rfl, ?_⟩
  · have h : Pay D b a D.toll := Or.inr ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
    refine closeWalk (D := D) p hp.1.support_nodup h ?_
    change (p.length : ℤ) + (c.length - (p.length : ℤ)) = c.length
    omega
  · have hd := c.tail_support_perm_dropLast_support.nodup_iff.mp hc.1.support_nodup
    rw [← c.support_dropLast hc.1.not_nil] at hd
    have h : Pay D c.penultimate u 1 := Or.inl ⟨c.adj_penultimate hc.1.not_nil, rfl⟩
    refine closeWalk (D := D) c.dropLast hd h ?_
    have hl := SimpleGraph.Walk.length_dropLast_add_one hc.1.not_nil
    change (c.dropLast.length : ℤ) + 1 = c.length
    omega
  · have hs := SimpleGraph.Walk.support_dropLast_concat hc.1.not_nil
    rw [← hs]
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun e => e.symm ▸ c.dropLast.start_mem_support)⟩

private theorem closePath {G : SimpleGraph (Fin n)} {q : G.Walk x y}
    (hq : q.IsPath) (e : G.Adj y x) (hl : 2 ≤ q.length) :
    (SimpleGraph.Walk.cons e q).IsCycle := by
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩
  · rw [SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons,
      SimpleGraph.Walk.support_cons, List.tail_cons]
    exact hq.support_nodup
  · rw [SimpleGraph.Walk.length_cons]
    omega

theorem adjacentToll {G : SimpleGraph (Fin n)} {a b u : Fin n}
    (p : G.Walk a b) (c : G.Walk u u) (hp : IsLongestPath G p) (hc : IsLongestCycle G c)
    (low : 5 ≤ c.length) (high : c.length ≤ p.length + 1) (e : G.Adj a b) :
    c.length = p.length + 1 ∧ (setup G a b p.length c.length).toll = 1 := by
  have h := hc.2 b _ (closePath hp.1 e.symm (by omega))
  rw [SimpleGraph.Walk.length_cons] at h
  change c.length = p.length + 1 ∧ (c.length : ℤ) - p.length = 1
  omega

private def Genuine (D : World n) (x : Fin n) (L : List (Fin n)) (y : Fin n) (w : ℤ) :=
  ∃ q : D.G.Walk x y, q.support = x :: (L ++ [y]) ∧ w = q.length

private theorem oneEdge (h : D.G.Adj x y ∧ w = 1) : Genuine D x [] y w := by
  refine ⟨SimpleGraph.Walk.cons h.1 .nil, rfl, ?_⟩
  exact h.2

private theorem addEdge (h : D.G.Adj x y ∧ w = 1) (g : Genuine D y L z r) :
    Genuine D x (y :: L) z (w + r) := by
  obtain ⟨q, hs, hw⟩ := g
  refine ⟨SimpleGraph.Walk.cons h.1 q, ?_, ?_⟩
  · rw [SimpleGraph.Walk.support_cons, hs, List.cons_append]
  · rw [SimpleGraph.Walk.length_cons, h.2, hw]
    omega

private theorem missingPay (h : Pay D x y w) (v : Fin n)
    (hv : v = D.a ∨ v = D.b) (hx : v ≠ x) (hy : v ≠ y) : D.G.Adj x y ∧ w = 1 := by
  rcases h with h | ⟨h, _⟩
  · exact h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hv.elim hx hy).elim
  · exact (hv.elim hy hx).elim

private theorem missingRun (h : Run D x L y w) (v : Fin n) (hv : v = D.a ∨ v = D.b)
    (hx : v ≠ x) (hl : v ∉ L) (hy : v ≠ y) : Genuine D x L y w := by
  induction h with
  | edge e => exact oneEdge (missingPay e v hv hx hy)
  | step e _ ih =>
    rw [List.mem_cons, not_or] at hl
    exact addEdge (missingPay e v hv hx hl.1) (ih hl.1 hl.2 hy)

private theorem rotateNodup (h : (x :: L).Nodup) : (L ++ [x]).Nodup :=
  List.nodup_append_comm.mpr h

private structure Bounds (D : World n) : Prop where
  toll : D.toll ≤ 1
  cap : 5 ≤ D.cap
  path : ∀ i j (q : D.G.Walk i j), q.IsPath → D.toll + q.length ≤ D.cap

private theorem payBound (b : Bounds D) (h : Pay D x y w) : w ≤ 1 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact le_rfl
  · exact b.toll

-- Cutting at a formal step leaves a path. Its first edge misses x and
-- everything after that edge misses y. A two-step return is handled separately.
private theorem overEdge (b : Bounds D) (e : Pay D x y w) (back : Run D y L x r)
    (hd : (x :: y :: L).Nodup) (hover : D.cap < w + r) : D.G.Adj x y ∧ w = 1 := by
  rcases e with h | ⟨pair, rfl⟩
  · exact h
  have hx : x = D.a ∨ x = D.b := pair.imp And.left And.left
  have hy : y = D.a ∨ y = D.b := pair.symm.imp And.right And.right
  cases back with
  | edge f =>
    have := payBound b f
    have := b.toll
    have := b.cap
    omega
  | @step _ z _ M s t f rest =>
    have hrot := rotateNodup hd
    change (y :: z :: (M ++ [x])).Nodup at hrot
    obtain ⟨hn, _⟩ := List.nodup_cons.mp hd
    rw [List.mem_cons, List.mem_cons, not_or, not_or] at hn
    obtain ⟨hm, _⟩ := List.nodup_cons.mp hrot
    rw [List.mem_cons, List.mem_append, List.mem_singleton, not_or, not_or] at hm
    have h₁ := missingPay f x hx hn.1 hn.2.1
    have h₂ := missingRun rest y hy hm.1 hm.2.1 hm.2.2
    obtain ⟨q, hs, hw⟩ := addEdge h₁ h₂
    have hp : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hs.symm ▸ hrot)
    have := b.path _ _ q hp
    omega

-- If the cap were exceeded, rotate each successive step to the front.
-- Every such step must then be ordinary.
private theorem overRun (splitRun : SplitLaw) (b : Bounds D) (h : Run D x L y w)
    {R : List (Fin n)} (back : Run D y R x r)
    (hd : (x :: (L ++ y :: R)).Nodup) (hover : D.cap < w + r) : Genuine D x L y w := by
  induction h generalizing R r with
  | edge e => exact oneEdge (overEdge b e back hd hover)
  | @step x y z M s t e rest ih =>
    have ret : Run D y (M ++ z :: R) x (t + r) :=
      (splitRun D y x z M R _).mpr ⟨t, r, rest, back, rfl⟩
    have he := overEdge b e ret hd (by omega)
    have ret' : Run D z (R ++ [x]) y (r + s) :=
      (splitRun D z y x R [] _).mpr ⟨r, s, back, Run.edge e, rfl⟩
    have hd' := rotateNodup hd
    simp only [List.cons_append, List.append_assoc] at hd'
    exact addEdge he (ih ret' hd' (by omega))

theorem ceilingLaw : CeilingLaw := by
  intro splitRun n G a b u p c hp hc low high
  let D := setup G a b p.length c.length
  have bounds : Bounds D := by
    constructor
    · change (c.length : ℤ) - p.length ≤ 1
      omega
    · change 5 ≤ (c.length : ℤ)
      omega
    · intro i j q hq
      have h : q.length ≤ p.length := hp.2 i j q hq
      change (c.length : ℤ) - p.length + q.length ≤ c.length
      omega
  change Ceiling D
  intro x L w hd h
  cases h with
  | edge e =>
    have := payBound bounds e
    have := bounds.cap
    omega
  | @step _ y _ M s t e rest =>
    apply le_of_not_gt
    intro hover
    have he := overEdge bounds e rest hd hover
    obtain ⟨q, hs, hw⟩ := overRun splitRun bounds rest (Run.edge e)
      (rotateNodup hd) (by omega)
    have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hs.symm ▸ rotateNodup hd)
    have hs' : s = 1 := he.2
    have hcap : D.cap = (c.length : ℤ) := rfl
    have hcycle := closePath hq he.1 (by omega)
    have hle : q.length + 1 ≤ c.length := hc.2 x _ hcycle
    omega

end Zhan.Input
end

section
namespace Zhan.Pair

variable {n : ℕ}

private theorem interior {D : World n} {S : Finset (Fin n)} {v : Fin n}
    {X : List (Fin n)} {L : List (Part n)} (hx : X.Nodup) (h : Slice D S v X L) :
    (L.flatMap Part.mid).Nodup ∧
    ∀ x ∈ L.flatMap Part.mid, x ∈ X.toFinset ∧ x ∉ S := by
  obtain ⟨_, hd, sep⟩ := List.nodup_append'.mp (h.vertices.symm.nodup hx)
  refine ⟨hd, fun x hm => ⟨List.mem_toFinset.mpr
    (h.vertices.mem_iff.mp (List.mem_append.mpr (.inr hm))), ?_⟩⟩
  rw [← h.sites]
  exact fun hs => sep (List.mem_toFinset.mp hs) hm

private theorem lookup_inj {α : Type} {xs : List α} (hd : xs.Nodup) (d : α)
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (he : xs.getD i d = xs.getD j d) : i = j := by
  rw [List.getD_eq_getElem xs d hi, List.getD_eq_getElem xs d hj] at he
  exact hd.getElem_inj_iff.mp he

private theorem links_map (s : ℕ → Fin n) (a : Ids) :
    links (a.map s) = (links a).map (liftEnds s) := by
  rw [links, ← List.map_tail, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

private theorem numberSites {S : Finset (Fin n)} {v : Fin n} {A B : List (Fin n)}
    (ha : A.head? = some v) (hb : B.head? = some v)
    (da : A.Nodup) (db : B.Nodup) (ea : A.toFinset = S) (eb : B.toFinset = S) :
    ∃ o, Order S.card o ∧ ∃ s, Sites S s ∧
      links A ++ links B = (shape o).map (liftEnds s) := by
  let s := fun i => A.getD i v
  have len : S.card = A.length := ea ▸ List.toFinset_card_of_nodup da
  have sites : Sites S s := by
    rw [Sites, len]
    constructor
    · intro i hi
      change A.getD i v ∈ S
      rw [List.getD_eq_getElem A v hi, ← ea]
      exact List.mem_toFinset.mpr (List.getElem_mem hi)
    · exact fun _ hi _ hj => lookup_inj da v hi hj
  have enum : (List.range S.card).map s = A := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, len]
    · intro i _ hi
      rw [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem A v hi
  obtain ⟨a, hA⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨b, hB⟩ := List.head?_eq_some_iff.mp hb
  have tails : b.Perm a := by
    have p := List.perm_of_nodup_nodup_toFinset_eq db da (eb.trans ea.symm)
    rw [hA, hB] at p
    exact p.cons_inv
  have hr : List.range S.card = 0 :: List.range' 1 (S.card - 1) := by
    rw [len, hA, List.length_cons, List.range_eq_range', List.range'_succ]
    rfl
  have split := enum
  rw [hr, List.map_cons, hA, List.cons.injEq] at split
  have lifted : ∃ l, b = List.map s l ∧ l.Perm (List.range' 1 (S.card - 1)) := by
    change Relation.Comp (fun x y => x = List.map s y) List.Perm b (List.range' 1 (S.card - 1))
    rw [List.eq_map_comp_perm]
    change b.Perm (List.map s (List.range' 1 (S.card - 1)))
    rw [split.2]
    exact tails
  obtain ⟨l, hl, hp⟩ := lifted
  have right : (0 :: l).map s = B := by rw [List.map_cons, split.1, ← hl, hB]
  have size : (0 :: l).length = S.card := by
    rw [List.length_cons, hp.length_eq, List.length_range']
    have pos : 0 < S.card := by rw [len, hA, List.length_cons]; omega
    omega
  refine ⟨0 :: l, ⟨l, rfl, hp⟩, s, sites, ?_⟩
  rw [shape, size, List.map_append, ← links_map, ← links_map, enum, right]

theorem pairLaw : PairLaw := by
  intro n D S v X Y L R _ hx hy hs hL hR
  obtain ⟨dl, ml⟩ := interior hx hL
  obtain ⟨dr, mr⟩ := interior hy hR
  constructor
  · constructor
    · intro p hp
      exact (List.mem_append.mp hp).elim (hL.runs p) (hR.runs p)
    · rw [List.flatMap_append, List.nodup_append']
      refine ⟨dl, dr, ?_⟩
      intro x hl hr
      apply (ml x hl).2
      rw [hs]
      exact Finset.mem_inter.mpr ⟨(ml x hl).1, (mr x hr).1⟩
    · rw [List.flatMap_append]
      intro x hm
      exact (List.mem_append.mp hm).elim (fun h => (ml x h).2) (fun h => (mr x h).2)
    · rw [List.map_append, List.sum_append, hL.total, hR.total]
      omega
  · obtain ⟨o, ho, s, hsites, edges⟩ :=
      numberSites hL.first hR.first hL.unique hR.unique hL.sites hR.sites
    refine ⟨o, ho, s, hsites, ?_⟩
    rw [List.map_append, hL.chain, hR.chain, edges]

private theorem resort (s : ℕ → Fin n) (e : ℕ × ℕ) :
    sortEnds (liftEnds s (sortEnds e)) = sortEnds (liftEnds s e) := by
  rcases le_total e.1 e.2 with h | h
  · rw [show sortEnds e = e from Prod.ext (min_eq_left h) (max_eq_right h)]
  · rw [show sortEnds e = (e.2, e.1) from Prod.ext (min_eq_right h) (max_eq_left h)]
    exact Prod.ext (min_comm _ _) (max_comm _ _)

private theorem reindex {S : Finset (Fin n)} {s : ℕ → Fin n} {r : Ids}
    (hs : Sites S s) (hr : r.Perm (List.range S.card)) :
    Sites S (fun i => s (r.getD i 0)) := by
  have len : r.length = S.card := hr.length_eq.trans List.length_range
  have bound (i : ℕ) (hi : i < S.card) : r.getD i 0 < S.card := by
    rw [List.getD_eq_getElem r 0 (len.symm ▸ hi)]
    exact List.mem_range.mp (hr.mem_iff.mp (List.getElem_mem _))
  refine ⟨fun i hi => hs.1 _ (bound i hi), ?_⟩
  intro i hi j hj he
  exact lookup_inj (hr.symm.nodup List.nodup_range) 0 (len.symm ▸ hi) (len.symm ▸ hj)
    (hs.2 _ (bound i hi) _ (bound j hj) he)

theorem renameLaw : RenameLaw := by
  intro n S L o z r lab check
  obtain ⟨s, hs, he⟩ := lab
  simp only [relabelOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.isPerm_iff] at check
  obtain ⟨⟨⟨⟨_, size⟩, bounds⟩, perm⟩, edges⟩ := check
  refine ⟨size, ?_, fun i => s (r.getD i 0), reindex hs perm, ?_⟩
  · intro i hi
    rw [atId, List.getD_eq_getElem _ _ hi]
    exact bounds _ (List.getElem_mem hi)
  · change (L.map (sortEnds ∘ ends)).Perm _
    rw [← List.map_map, he]
    have lifted := edges.symm.map (fun e => sortEnds (liftEnds s e))
    simp only [List.map_map, Function.comp_def, resort] at lifted ⊢
    exact lifted

end Zhan.Pair
end

section
namespace Zhan.Index

variable {n : ℕ}

private theorem orient (sp : SplitLaw) (rev : ReverseLaw) {D : World n}
    (p : Part n) (x y : Fin n) (hr : Run D p.src p.mid p.dst p.cost)
    (he : sortEnds (ends p) = sortEnds (x, y)) :
    ∃ m, Run D x m y p.cost ∧ m.Perm p.mid := by
  have h : (p.src = x ∧ p.dst = y) ∨ (p.src = y ∧ p.dst = x) := by
    rcases le_total p.src p.dst with h₁ | h₁ <;>
      rcases le_total x y with h₂ | h₂ <;>
      simp only [sortEnds, ends, min_eq_left h₁, max_eq_right h₁, min_eq_right h₁,
        max_eq_left h₁, min_eq_left h₂, max_eq_right h₂, min_eq_right h₂,
        max_eq_left h₂, Prod.mk.injEq] at he
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr he.symm
    · exact Or.inl he.symm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hr, List.Perm.refl _⟩
  · exact ⟨_, rev sp D _ _ _ _ hr, List.reverse_perm _⟩

-- Keep the two lists aligned with E, including separate entries for parallel edges.
private theorem arrange (sp : SplitLaw) (rev : ReverseLaw) (D : World n)
    (s : ℕ → Fin n) (E : Edges) (L : List (Part n)) (hr : Realizes D L)
    (hp : (L.map (fun p => sortEnds (ends p))).Perm
      (E.map (fun e => sortEnds (liftEnds s e)))) :
    ∃ (M : List (List (Fin n))) (C : List ℤ),
      M.length = E.length ∧ C.length = E.length ∧
      M.flatten.Perm (L.flatMap Part.mid) ∧ C.sum = (L.map Part.cost).sum ∧
      ∀ i < E.length, Run D (s (atId E i).1) (M.getD i [])
        (s (atId E i).2) (C.getD i 0) := by
  induction E generalizing L with
  | nil =>
    have hl : L = [] := List.map_eq_nil_iff.mp hp.eq_nil
    subst L
    exact ⟨[], [], rfl, rfl, List.Perm.nil, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons e E ih =>
    let f := fun p : Part n => sortEnds (ends p)
    let g := fun a => sortEnds (liftEnds s a)
    change (L.map f).Perm (g e :: E.map g) at hp
    obtain ⟨p, hm, he⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
    obtain ⟨A, B, hL⟩ := List.mem_iff_append.mp hm
    have move : L.Perm (p :: (A ++ B)) := by
      rw [hL]
      exact List.perm_middle
    have rest : ((A ++ B).map f).Perm (E.map g) := by
      have h := (move.map f).symm.trans hp
      rw [List.map_cons, he] at h
      exact h.cons_inv
    have runs : Realizes D (A ++ B) :=
      fun q hq => hr q (move.mem_iff.mpr (List.mem_cons_of_mem _ hq))
    obtain ⟨m, run, pm⟩ := orient sp rev p (s e.1) (s e.2) (hr p hm) he
    obtain ⟨M, C, hM, hC, hflat, hsum, hrun⟩ := ih (A ++ B) runs rest
    refine ⟨m :: M, p.cost :: C, congrArg Nat.succ hM, congrArg Nat.succ hC,
      ?_, ?_, ?_⟩
    · rw [List.flatten_cons]
      exact (pm.append hflat).trans (move.flatMap_right Part.mid).symm
    · rw [(move.map Part.cost).sum_eq, List.map_cons, List.sum_cons, List.sum_cons, hsum]
    · intro i hi
      cases i with
      | zero => exact run
      | succ i => exact hrun i (Nat.lt_of_succ_lt_succ hi)

private theorem readBack {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

private theorem oneStep {D : World n} (ht : D.toll ≤ 1)
    {x y : Fin n} {w : ℤ} (hr : Run D x [] y w) : w ≤ 1 := by
  cases hr with
  | edge h =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact le_rfl
    · exact ht

theorem indexLaw : IndexLaw := by
  intro sp rev n D S L E ht coll matched
  obtain ⟨s, hs, hp⟩ := matched.placement
  obtain ⟨M, C, hM, hC, hflat, hsum, hrun⟩ := arrange sp rev D s E L coll.runs hp
  obtain ⟨unique, apart⟩ := List.nodup_flatten.mp (hflat.symm.nodup coll.unique)
  have bound : ∀ i < E.length, i < M.length := fun i hi => hM.symm ▸ hi
  have member : ∀ i < E.length, M.getD i [] ∈ M := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (bound i hi)]
    exact List.mem_of_getElem (i := i) (h := bound i hi) rfl
  refine ⟨⟨s, fun i => M.getD i [], fun i => C.getD i 0⟩,
    matched.size, hs, matched.bounds, hrun, fun i hi => unique _ (member i hi),
    ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    exact coll.outside x (hflat.mem_iff.mp (List.mem_flatten_of_mem (member i hi) hx))
  · intro i hi j hj hij x hx hy
    change x ∈ M.getD i [] at hx
    change x ∈ M.getD j [] at hy
    rw [List.getD_eq_getElem _ _ (bound i hi)] at hx
    rw [List.getD_eq_getElem _ _ (bound j hj)] at hy
    have disj := List.pairwise_iff_getElem.mp apart
    rcases lt_or_gt_of_ne hij with h | h
    · exact disj i j (bound i hi) (bound j hj) h hx hy
    · exact disj j i (bound j hj) (bound i hi) h hy hx
  · change ((List.range E.length).map (fun i => C.getD i 0)).sum = 2 * D.cap
    rw [← hC, readBack, hsum, coll.total]
  · intro i hi hempty
    change M.getD i [] = [] at hempty
    have h := hrun i hi
    rw [hempty] at h
    exact oneStep ht h

end Zhan.Index
end

section
namespace Zhan.Road

private theorem missing (l : Ids) (i : ℕ) : (!l.contains i) = true ↔ i ∉ l := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr List.contains_iff_mem

variable {n : ℕ} {D : World n} {S : Finset (Fin n)} {E : Edges} {B : Data n}

/-- Traverse the selected part back to the current site. -/
private theorem backStep (splitRun : SplitLaw) (revRun : ReverseLaw)
    (board : Board D S E B) (i u : ℕ) (hi : i < E.length)
    (incident : u = (atId E i).1 ∨ u = (atId E i).2) :
    let t := if u = (atId E i).1 then (atId E i).2 else (atId E i).1
    t < S.card ∧ ∃ M, Run D (B.site t) M (B.site u) (B.cost i) ∧
      M.Nodup ∧ ∀ x ∈ M, x ∈ B.inside i := by
  dsimp only
  split
  · next h =>
    subst u
    exact ⟨(board.bounds i hi).2, (B.inside i).reverse,
      revRun splitRun D _ _ _ _ (board.runs i hi),
      List.nodup_reverse.mpr (board.unique i hi), fun _ hx => List.mem_reverse.mp hx⟩
  · next h =>
    have eq := incident.resolve_left h
    subst u
    exact ⟨(board.bounds i hi).1, B.inside i, board.runs i hi,
      board.unique i hi, fun _ hx => hx⟩

/-- The accumulated run goes from the current site to the destination.
Its interior may contain seen sites but avoids all parts still to be used. -/
private theorem followRoad (splitRun : SplitLaw) (revRun : ReverseLaw)
    (board : Board D S E B) (ceiling : Ceiling D) (v : ℕ)
    (p seen used : Ids) (u : ℕ) (hu : u < S.card)
    (check : road E v seen used u p = true) :
    p.Nodup ∧ (∀ i ∈ p, i < E.length ∧ i ∉ used) ∧
    ∀ L w, Run D (B.site u) L (B.site v) w → L.Nodup →
      (∀ j < S.card, B.site j ∈ L → j ∈ seen) →
      (∀ i ∈ p, ∀ x ∈ L, x ∉ B.inside i) →
      weight B p + w ≤ D.cap := by
  induction p generalizing seen used u with
  | nil =>
    rw [road] at check
    simp only [Bool.and_eq_true, beq_iff_eq, missing] at check
    obtain ⟨rfl, fresh⟩ := check
    refine ⟨List.nodup_nil, fun i hi => (List.not_mem_nil hi).elim, ?_⟩
    intro L w run nd sites _
    rw [weight, List.map_nil, List.sum_nil, zero_add]
    exact ceiling _ _ _ (List.nodup_cons.mpr ⟨fun h => fresh (sites u hu h), nd⟩) run
  | cons i p ih =>
    rw [road] at check
    simp only [Bool.and_eq_true, decide_eq_true_eq, missing, Bool.or_eq_true_iff, beq_iff_eq] at check
    obtain ⟨⟨⟨⟨hi, fresh⟩, unused⟩, incident⟩, rest⟩ := check
    obtain ⟨ht, M, back, ndM, mid⟩ := backStep splitRun revRun board i u hi incident
    obtain ⟨ndp, bounds, finish⟩ := ih (u :: seen) (i :: used) _ ht rest
    have newId : i ∉ p := fun h => (bounds i h).2 List.mem_cons_self
    refine ⟨List.nodup_cons.mpr ⟨newId, ndp⟩, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hp
      · exact ⟨hi, unused⟩
      · exact ⟨(bounds j hp).1, fun h => (bounds j hp).2 (List.mem_cons_of_mem i h)⟩
    intro L w run ndL sites misses
    have nd : (M ++ B.site u :: L).Nodup := by
      refine List.nodup_append.mpr ⟨ndM,
        List.nodup_cons.mpr ⟨fun h => fresh (sites u hu h), ndL⟩, ?_⟩
      intro x hx y hy eq
      subst y
      rcases List.mem_cons.mp hy with rfl | h
      · exact board.outside i hi _ (mid _ hx) (board.sites.1 u hu)
      · exact misses i List.mem_cons_self x h (mid x hx)
    have bound := finish (M ++ B.site u :: L) (B.cost i + w)
      ((splitRun D _ _ _ _ _ _).mpr ⟨_, _, back, run, rfl⟩) nd
    rw [weight, List.map_cons, List.sum_cons, add_comm (B.cost i), add_assoc]
    apply bound
    · intro j hj h
      rcases List.mem_append.mp h with hm | hl
      · exact (board.outside i hi _ (mid _ hm) (board.sites.1 j hj)).elim
      rcases List.mem_cons.mp hl with eq | hl
      · exact List.mem_cons.mpr (.inl (board.sites.2 j hj u hu eq))
      · exact List.mem_cons_of_mem u (sites j hj hl)
    · intro j hj x hx
      rcases List.mem_append.mp hx with hm | hl
      · exact board.apart i hi j (bounds j hj).1 (fun e => newId (e ▸ hj)) x (mid x hm)
      rcases List.mem_cons.mp hl with rfl | hl
      · exact fun h => board.outside j (bounds j hj).1 _ h (board.sites.1 u hu)
      · exact misses j (List.mem_cons_of_mem i hj) x hl

theorem roadLaw : RoadLaw := by
  intro splitRun revRun n D S E B u v p board ceiling hu _ check
  obtain ⟨nd, bounds, finish⟩ := followRoad splitRun revRun board ceiling v p [] [] u hu check
  refine ⟨nd, fun i hi => (bounds i hi).1, ?_⟩
  rintro w ⟨L, run, unique, outside, misses⟩
  exact finish L w run unique (fun j hj h => (outside _ h (board.sites.1 j hj)).elim) misses

theorem tourLaw : TourLaw := by
  intro splitRun revRun roadBound n D S E B p board ceiling check
  cases p with
  | nil => contradiction
  | cons i p =>
    rw [tour] at check
    simp only [Bool.and_eq_true, decide_eq_true_eq, missing] at check
    obtain ⟨⟨hi, fresh⟩, rest⟩ := check
    obtain ⟨hu, hv⟩ := board.bounds i hi
    obtain ⟨nd, bounds, finish⟩ :=
      roadBound splitRun revRun D S E B _ _ p board ceiling hu hv rest
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact hi
      · exact bounds j h
    rw [weight, List.map_cons, List.sum_cons, add_comm]
    refine finish (B.cost i) ⟨B.inside i, board.runs i hi, board.unique i hi,
      board.outside i hi, ?_⟩
    exact fun j hj => board.apart i hi j (bounds j hj) (fun e => fresh (e ▸ hj))

theorem branchLaw : BranchLaw := by
  intro α A test M tr F indep fits check
  induction tr generalizing M with
  | leaf value => exact ⟨M, value, fits, check⟩
  | ask i no yes ihNo ihYes =>
    rw [checkTree, Bool.and_eq_true] at check
    by_cases hi : F i
    · refine ihYes _ ?_ check.2
      intro j hj
      refine List.mem_filter.mpr ⟨fits j hj, ?_⟩
      rw [Bool.not_eq_true', Bool.or_eq_false_iff, asks, asks, Bool.eq_false_iff,
        Bool.eq_false_iff]
      exact ⟨fun h => indep i j hi hj (List.contains_iff_mem.mp h),
        fun h => indep j i hj hi (List.contains_iff_mem.mp h)⟩
    · refine ihNo _ ?_ check.1
      intro j hj
      exact List.mem_filter.mpr ⟨fits j hj, bne_iff_ne.mpr (fun e => hi (e ▸ hj))⟩

private theorem pairAt (E : Edges) (A : Rows) (ps : Edges) (ts : List (Tree Trade))
    (check : checkPairs E A ps ts = true) (i j : ℕ) (mem : (i, j) ∈ ps) :
    (j < E.length ∧ i ≠ j) ∧
      ∃ tr, checkTree A (tradeTest E i j) (pool E A i j) tr = true := by
  induction ps generalizing ts with
  | nil => exact (List.not_mem_nil mem).elim
  | cons e ps ih =>
    obtain ⟨a, b⟩ := e
    cases ts with
    | nil => contradiction
    | cons tr ts =>
      rw [checkPairs] at check
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at check
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        exact ⟨check.1.1, tr, check.1.2⟩
      · exact ih ts check.2 tail

theorem readLaw : ReadLaw := by
  intro E A ts check
  have entry (i j : ℕ) (req : Request E A i j) : (i, j) ∈ requests E A :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr req.1, List.mem_map.mpr ⟨j, req.2, rfl⟩⟩
  exact ⟨fun i j req => (pairAt E A _ ts check i j (entry i j req)).1,
    fun i j req => (pairAt E A _ ts check i j (entry i j req)).2⟩

end Zhan.Road
end

section
namespace Zhan.Trade

variable {n : ℕ} {B : Data n}

private theorem weightAppend (B : Data n) (p q : Ids) :
    weight B (p ++ q) = weight B p + weight B q := by
  unfold weight
  rw [List.map_append, List.sum_append]

private theorem weightPerm {p q : Ids} (h : p.Perm q) :
    weight B p = weight B q :=
  (h.map B.cost).sum_eq

private theorem weightBound (p : Ids) (h : ∀ i ∈ p, B.cost i ≤ 1) :
    weight B p ≤ (p.length : ℤ) := by
  induction p with
  | nil => exact le_refl (0 : ℤ)
  | cons i p ih =>
    have hi := h i List.mem_cons_self
    have hp := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    change B.cost i + weight B p ≤ ((i :: p).length : ℤ)
    rw [List.length_cons]
    omega

private theorem complement (m : ℕ) (p : Ids) (hd : p.Nodup)
    (hv : ∀ i ∈ p, i < m) :
    ∃ q : Ids, (p ++ q).Perm (List.range m) ∧ ∀ i ∈ q, i < m ∧ i ∉ p := by
  have he : p.Perm ((List.range m).filter p.contains) := by
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_range.filter _)).mpr
    intro i
    rw [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun hi => ⟨hv i hi, hi⟩, And.right⟩
  refine ⟨_, (he.append_right _).trans (List.filter_append_perm p.contains (List.range m)), ?_⟩
  intro i hi
  obtain ⟨hr, hn⟩ := List.mem_filter.mp hi
  refine ⟨List.mem_range.mp hr, fun hm => ?_⟩
  rw [List.contains_iff_mem.mpr hm] at hn
  contradiction

theorem occupancyLaw : OccupancyLaw := by
  intro splitRun revRun roads tours branch n D S E B A tr board ceiling hcap _ checked
  by_contra none
  let F := fun i => i < E.length ∧ Occupied B i
  have independent : Indep A F := by
    intro i j hi hj hij
    exact none ⟨i, j, ⟨hi.1, hij⟩, hi.2, hj.2⟩
  have fits : Fits F (List.range E.length) := fun _ hi => List.mem_range.mpr hi.1
  obtain ⟨M, p, hm, test⟩ :=
    branch A (coverTest E) _ tr F independent fits checked
  simp only [coverTest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at test
  obtain ⟨⟨ht, hlen⟩, contains⟩ := test
  obtain ⟨hd, hv, bound⟩ := tours splitRun revRun roads D S E B p board ceiling ht
  obtain ⟨q, perm, rest⟩ := complement E.length p hd hv
  have cheap : weight B q ≤ (q.length : ℤ) := by
    apply weightBound
    intro i hi
    obtain ⟨valid, absent⟩ := rest i hi
    apply board.empty i valid
    by_contra occ
    exact absent (contains i (hm i ⟨valid, occ⟩))
  have len := perm.length_eq
  rw [List.length_append, List.length_range] at len
  have size := board.size
  have total := weightPerm (B := B) perm
  rw [weightAppend, board.total] at total
  omega

private theorem turnedBounds {e : ℕ × ℕ} {t : ℕ} (flip : Bool)
    (h : e.1 < t ∧ e.2 < t) :
    (turn e flip).1 < t ∧ (turn e flip).2 < t := by
  cases flip
  · exact h
  · exact ⟨h.2, h.1⟩

private theorem extraBound {cap : ℤ} {ids : Ids} (total : weight B ids = 2 * cap)
    (extra : List Ids) (count : extra.isEmpty = true ∨ extra.length = 2)
    (bound : ∀ p ∈ extra, weight B p ≤ cap) :
    2 * cap + weight B extra.flatten ≤
      weight B (if extra.isEmpty then ids else ids ++ ids) := by
  rcases count with empty | two
  · rw [List.isEmpty_iff.mp empty]
    change 2 * cap + 0 ≤ weight B ids
    rw [total, add_zero]
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp two
    have hp := bound p List.mem_cons_self
    have hq := bound q (List.mem_cons_of_mem p List.mem_cons_self)
    change 2 * cap + weight B (p ++ (q ++ [])) ≤ weight B (ids ++ ids)
    rw [List.append_nil, weightAppend, weightAppend, total]
    omega

theorem exchangeLaw : ExchangeLaw := by
  intro splitRun revRun roads tours halves n D S E B i j Q M T board ceiling
    hi hj hij clean fits test
  simp only [tradeTest, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    bne_iff_ne, beq_iff_eq, List.isPerm_iff] at test
  obtain ⟨⟨⟨⟨⟨rp, rq⟩, avoid⟩, count⟩, extra⟩, perm⟩ := test
  obtain ⟨ia, ib⟩ := board.bounds i hi
  obtain ⟨ja, jb⟩ := turnedBounds T.flip (board.bounds j hj)
  obtain ⟨_, vp, closeP⟩ := roads splitRun revRun D S E B _ _ T.p board ceiling ia ja rp
  obtain ⟨_, vq, closeQ⟩ := roads splitRun revRun D S E B _ _ T.q board ceiling ib jb rq
  have safe : ∀ h ∈ T.p ++ T.q, h < E.length ∧ h ≠ i ∧ h ≠ j ∧ ¬ Hit E B Q h := by
    intro h hh
    obtain ⟨⟨hne, hnj⟩, miss⟩ := avoid h hh
    refine ⟨(List.mem_append.mp hh).elim (vp h) (vq h), hne, hnj, ?_⟩
    intro hit
    rw [List.contains_iff_mem.mpr (fits h hit)] at miss
    contradiction
  obtain ⟨w, z, cw, cz, gain⟩ :=
    halves splitRun revRun D S E B i j Q T.flip T.p T.q board hi hj hij clean safe
  have hp := closeP w cw
  have hq := closeQ z cz
  have he := extraBound board.total T.extra count fun p h =>
    (tours splitRun revRun roads D S E B p board ceiling (extra p h)).2.2
  rw [← weightPerm (B := B) perm] at he
  change 2 * D.cap + weight B T.extra.flatten ≤
    B.cost i + (B.cost j + weight B (T.p ++ T.q ++ T.extra.flatten)) at he
  rw [weightAppend, weightAppend] at he
  omega

end Zhan.Trade
end

section
namespace Zhan.Short

variable {n : ℕ} {D : World n} {S : Finset (Fin n)} {E : Edges} {B : Data n}
  {A : Rows} {L : List (Fin n)} {x y : Fin n} {i j : ℕ}

private structure Route (D : World n) (S : Finset (Fin n)) (L : List (Fin n)) : Prop where
  chain : L.IsChain D.G.Adj
  unique : L.Nodup
  outside : ∀ z ∈ L, z ∉ S

private def meets (E : Edges) (B : Data n) (L : List (Fin n)) (i : ℕ) : Prop :=
  i < E.length ∧ ∃ z ∈ L, z ∈ B.inside i

private def Minimal (D : World n) (S : Finset (Fin n)) (E : Edges) (B : Data n)
    (A : Rows) (L : List (Fin n)) : Prop :=
  Route D S L ∧ ∀ M : List (Fin n), M.length < L.length → Route D S M →
    Indep A (meets E B M)

private theorem initialRoute (conn : (D.G.induce ((S : Set (Fin n))ᶜ)).Connected)
    (hx : x ∉ S) (hy : y ∉ S) : ∃ L, Route D S L ∧ x ∈ L ∧ y ∈ L := by
  obtain ⟨p, hp⟩ := conn.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨p.support.map Subtype.val, ⟨?_, hp.support_nodup.map Subtype.val_injective, ?_⟩,
    List.mem_map.mpr ⟨_, p.start_mem_support, rfl⟩,
    List.mem_map.mpr ⟨_, p.end_mem_support, rfl⟩⟩
  · exact (List.isChain_map _).mpr p.isChain_adj_support
  · intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact u.property

private theorem minimumRoute (board : Board D S E B)
    (conn : (D.G.induce ((S : Set (Fin n))ᶜ)).Connected) (legal : Legal E A)
    (occ : ∃ i j, Request E A i j ∧ Occupied B i ∧ Occupied B j) :
    ∃ L, Minimal D S E B A L ∧ ∃ i j, Request E A i j ∧ meets E B L i ∧ meets E B L j := by
  classical
  let P := fun d : ℕ => ∃ L : List (Fin n), L.length = d ∧ Route D S L ∧
    ∃ i j, Request E A i j ∧ meets E B L i ∧ meets E B L j
  have ex : ∃ d, P d := by
    obtain ⟨i, j, req, hi, hj⟩ := occ
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (B.inside i) hi
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (B.inside j) hj
    have bj := (legal i j req).1
    obtain ⟨L, hL, hxl, hyl⟩ :=
      initialRoute conn (board.outside i req.1 x hx) (board.outside j bj y hy)
    exact ⟨_, L, rfl, hL, i, j, req, ⟨req.1, x, hxl, hx⟩, ⟨bj, y, hyl, hy⟩⟩
  obtain ⟨L, e, hL, pair⟩ := Nat.find_spec ex
  refine ⟨L, ⟨hL, ?_⟩, pair⟩
  intro M ltM hM i j hi hj ask
  exact Nat.find_min ex (ltM.trans_eq e) ⟨M, rfl, hM, i, j, ⟨hi.1, ask⟩, hi, hj⟩

private theorem reverseMin (h : Minimal D S E B A (x :: (L ++ [y]))) :
    Minimal D S E B A (y :: (L.reverse ++ [x])) := by
  have e : (x :: (L ++ [y])).reverse = y :: (L.reverse ++ [x]) := by
    rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.cons_append,
      List.nil_append, List.cons_append]
  rw [← e]
  refine ⟨⟨List.isChain_reverse.mpr (h.1.chain.imp fun _ _ adj => adj.symm),
    List.nodup_reverse.mpr h.1.unique, fun z hz => h.1.outside z (List.mem_reverse.mp hz)⟩, ?_⟩
  rw [List.length_reverse]
  exact h.2

-- Deleting either endpoint leaves a route meeting no requested pair.
private theorem deletions (h : Minimal D S E B A (x :: (L ++ [y]))) :
    Indep A (meets E B (x :: L)) ∧ Indep A (meets E B (L ++ [y])) := by
  have r : Route D S ((x :: L) ++ [y]) := h.1
  constructor
  · apply h.2
    · simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    exact ⟨r.chain.left_of_append, r.unique.of_append_left,
      fun z hz => r.outside z (List.mem_append.mpr (.inl hz))⟩
  · apply h.2
    · exact Nat.lt_succ_self _
    exact ⟨h.1.chain.of_cons, (List.nodup_cons.mp h.1.unique).2,
      fun z hz => h.1.outside z (List.mem_cons_of_mem _ hz)⟩

private theorem orient (h : Minimal D S E B A L) (req : Request E A i j)
    (bj : j < E.length) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (hi : x ∈ B.inside i) (hj : y ∈ B.inside j) :
    ∃ M, Minimal D S E B A (x :: (M ++ [y])) := by
  cases L with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a t =>
    rcases List.eq_nil_or_concat' t with rfl | ⟨M, b, rfl⟩
    · exact False.elim (ne ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))
    obtain ⟨left, right⟩ := deletions h
    have ab : a ≠ b := by
      intro eq
      exact (List.nodup_cons.mp h.1.unique).1
        (List.mem_append.mpr (.inr (List.mem_singleton.mpr eq)))
    have first : x = a ∨ y = a := by
      by_cases e : x = a
      · exact .inl e
      have xt := (List.mem_cons.mp hx).resolve_left e
      exact .inr ((List.mem_cons.mp hy).resolve_right fun yt =>
        right i j ⟨req.1, x, xt, hi⟩ ⟨bj, y, yt, hj⟩ req.2)
    have last : x = b ∨ y = b := by
      have mem (z : Fin n) (hz : z ∈ (a :: M) ++ [b]) : z ∈ a :: M ∨ z = b :=
        (List.mem_append.mp hz).imp_right List.mem_singleton.mp
      by_cases e : x = b
      · exact .inl e
      have xt := (mem x hx).resolve_right e
      exact .inr ((mem y hy).resolve_left fun yt =>
        left i j ⟨req.1, x, xt, hi⟩ ⟨bj, y, yt, hj⟩ req.2)
    rcases first with rfl | rfl
    · obtain rfl := last.resolve_left ab
      exact ⟨M, h⟩
    · obtain rfl := last.resolve_right ab
      exact ⟨M.reverse, reverseMin h⟩

private theorem realRun (h : (x :: (L ++ [y])).IsChain D.G.Adj) :
    ∃ w, Run D x L y w ∧ 0 < w := by
  induction L generalizing x with
  | nil =>
    exact ⟨1, Run.edge (.inl ⟨List.isChain_pair.mp h, rfl⟩), Int.zero_lt_one⟩
  | cons z L ih =>
    obtain ⟨adj, rest⟩ := List.isChain_cons_cons.mp h
    obtain ⟨w, r, pos⟩ := ih rest
    exact ⟨1 + w, Run.step (.inl ⟨adj, rfl⟩) r, add_pos Int.zero_lt_one pos⟩

private theorem keep {F : ℕ → Prop} {M : Ids} (ind : Indep A F)
    (hi : F i) (hj : F j) (mem : j ∈ M) : j ∈ avoid A i M := by
  have no (u v : ℕ) (hu : F u) (hv : F v) : asks A u v = false :=
    Bool.eq_false_iff.mpr fun h => ind u v hu hv (List.contains_iff_mem.mp h)
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  rw [no i j hi hj, no j i hj hi]
  rfl

private theorem bridge (h : Minimal D S E B A (x :: (L ++ [y])))
    (req : Request E A i j) (bj : j < E.length) (hi : x ∈ B.inside i) (hj : y ∈ B.inside j) :
    ∃ Q, Clean D S B i j Q ∧ Indep A (Hit E B Q) ∧ Fits (Hit E B Q) (pool E A i j) := by
  obtain ⟨w, run, pos⟩ := realRun h.1.chain
  let Q : Bridge n := ⟨x, y, L, w⟩
  obtain ⟨left, right⟩ := deletions h
  have li : meets E B (x :: L) i := ⟨req.1, x, List.mem_cons_self, hi⟩
  have rj : meets E B (L ++ [y]) j :=
    ⟨bj, y, List.mem_append.mpr (.inr List.mem_cons_self), hj⟩
  have onLeft {k} (hit : Hit E B Q k) : meets E B (x :: L) k := by
    obtain ⟨bk, z, hz, hk⟩ := hit
    exact ⟨bk, z, List.mem_cons_of_mem x hz, hk⟩
  have onRight {k} (hit : Hit E B Q k) : meets E B (L ++ [y]) k := by
    obtain ⟨bk, z, hz, hk⟩ := hit
    exact ⟨bk, z, List.mem_append.mpr (.inl hz), hk⟩
  refine ⟨Q, ⟨hi, hj, run, pos, h.1.unique, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact h.1.outside z (List.mem_cons_of_mem x (List.mem_append.mpr (.inl hz)))
  · intro z hz
    exact ⟨fun hz' => right i j (onRight ⟨req.1, z, hz, hz'⟩) rj req.2,
      fun hz' => left i j li (onLeft ⟨bj, z, hz, hz'⟩) req.2⟩
  · exact fun u v hu hv => left u v (onLeft hu) (onLeft hv)
  · intro k hk
    exact keep right rj (onRight hk) (keep left li (onLeft hk) (List.mem_range.mpr hk.1))

theorem shortestLaw : ShortestLaw := by
  intro n D S E B A board conn legal occ
  obtain ⟨L, h, i, j, req, ⟨bi, x, hx, hi⟩, ⟨bj, y, hy, hj⟩⟩ :=
    minimumRoute board conn legal occ
  have ne : x ≠ y := by
    intro eq
    exact board.apart i bi j bj (legal i j req).2 x hi (eq.symm ▸ hj)
  obtain ⟨M, hm⟩ := orient h req bj hx hy ne hi hj
  obtain ⟨Q, clean, ind, fits⟩ := bridge hm req bj hi hj
  exact ⟨i, j, Q, req, clean, ind, fits⟩

end Zhan.Short
end

section
namespace Zhan.Halves

variable {n : ℕ} {D : World n} {S : Finset (Fin n)} {E : Edges} {B : Data n}

/-- A half runs from the cut vertex out to a site. Include the cut vertex
in the list checked for repetitions and containment. -/
private def Arm (D : World n) (B : Data n) (i : ℕ) (x : Fin n) (u : ℕ) (a : ℤ) : Prop :=
  ∃ L, Run D x L (B.site u) a ∧ (x :: L).Nodup ∧
    ∀ t ∈ x :: L, t ∈ B.inside i

private theorem cutArms (splitRun : SplitLaw) (revRun : ReverseLaw)
    (board : Board D S E B) {i : ℕ} (hi : i < E.length)
    {x : Fin n} (hx : x ∈ B.inside i) (flip : Bool) :
    ∃ a b, Arm D B i x (turn (atId E i) flip).1 a ∧
      Arm D B i x (turn (atId E i) flip).2 b ∧ B.cost i = a + b := by
  obtain ⟨L, R, hs⟩ := List.mem_iff_append.mp hx
  have run := board.runs i hi
  have nd := board.unique i hi
  rw [hs] at run nd
  obtain ⟨a, b, ha, hb, hab⟩ := (splitRun D _ _ x L R _).mp run
  have first : Arm D B i x (atId E i).1 a := by
    refine ⟨L.reverse, revRun splitRun D _ _ _ _ ha, ?_, ?_⟩
    · apply List.nodup_reverse.mp
      rw [List.reverse_cons, List.reverse_reverse]
      have h : ((L ++ [x]) ++ R).Nodup := by
        rw [List.append_assoc, List.singleton_append]
        exact nd
      exact h.of_append_left
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hx
      · rw [hs]
        exact List.mem_append.mpr (.inl (List.mem_reverse.mp h))
  have second : Arm D B i x (atId E i).2 b := by
    refine ⟨R, hb, nd.of_append_right, ?_⟩
    intro t ht
    rw [hs]
    exact List.mem_append.mpr (.inr ht)
  cases flip
  · exact ⟨a, b, first, second, hab⟩
  · exact ⟨b, a, second, first, hab.trans (add_comm a b)⟩

private theorem joinArms (splitRun : SplitLaw) (revRun : ReverseLaw)
    (board : Board D S E B) {i j : ℕ} (hi : i < E.length) (hj : j < E.length)
    (hij : i ≠ j) {Q : Bridge n} (clean : Clean D S B i j Q)
    {u v : ℕ} {a b : ℤ} (left : Arm D B i Q.x u a) (right : Arm D B j Q.y v b)
    {p : Ids} (safe : ∀ h ∈ p, h < E.length ∧ h ≠ i ∧ h ≠ j ∧ ¬ Hit E B Q h) :
    Chord D S B u v p (a + (Q.cost + b)) := by
  obtain ⟨L, hl, nl, sl⟩ := left
  obtain ⟨R, hr, nr, sr⟩ := right
  let U := (Q.x :: L).reverse
  let V := Q.y :: R
  have su : ∀ t ∈ U, t ∈ B.inside i := fun t ht => sl t (List.mem_reverse.mp ht)
  have allMem : ∀ t ∈ U ++ (Q.mid ++ V),
      t ∈ B.inside i ∨ t ∈ Q.mid ∨ t ∈ B.inside j := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact .inl (su t h)
    · exact .inr ((List.mem_append.mp h).imp_right (sr t))
  refine ⟨U ++ (Q.mid ++ V), ?_, ?_, ?_, ?_⟩
  · unfold U V
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (splitRun D _ _ Q.x L.reverse _ _).mpr
    refine ⟨a, Q.cost + b, revRun splitRun D _ _ _ _ hl, ?_, rfl⟩
    exact (splitRun D _ _ Q.y Q.mid R _).mpr ⟨Q.cost, b, clean.run, hr, rfl⟩
  · have nm : Q.mid.Nodup := clean.unique.of_cons.of_append_left
    refine (List.nodup_reverse.mpr nl).append (nm.append nr ?_) ?_
    · apply List.disjoint_left.mpr
      intro t ht ht'
      exact (clean.misses t ht).2 (sr t ht')
    · apply List.disjoint_left.mpr
      intro t ht ht'
      rcases List.mem_append.mp ht' with h | h
      · exact (clean.misses t h).1 (su t ht)
      · exact board.apart i hi j hj hij t (su t ht) (sr t h)
  · intro t ht
    rcases allMem t ht with h | h | h
    · exact board.outside i hi t h
    · exact clean.outside t h
    · exact board.outside j hj t h
  · intro k hk t ht
    obtain ⟨lt, ki, kj, miss⟩ := safe k hk
    rcases allMem t ht with h | h | h
    · exact board.apart i hi k lt ki.symm t h
    · exact fun htk => miss ⟨lt, t, h, htk⟩
    · exact board.apart j hj k lt kj.symm t h

theorem halvesLaw : HalvesLaw := by
  intro splitRun revRun n D S E B i j Q flip p q board hi hj hij clean safe
  obtain ⟨a, b, ha, hb, hab⟩ := cutArms splitRun revRun board hi clean.left false
  obtain ⟨c, d, hc, hd, hcd⟩ := cutArms splitRun revRun board hj clean.right flip
  refine ⟨a + (Q.cost + c), b + (Q.cost + d), ?_, ?_, ?_⟩
  · exact joinArms splitRun revRun board hi hj hij clean ha hc
      (fun k hk => safe k (List.mem_append.mpr (.inl hk)))
  · exact joinArms splitRun revRun board hi hj hij clean hb hd
      (fun k hk => safe k (List.mem_append.mpr (.inr hk)))
  · have sum : a + (Q.cost + c) + (b + (Q.cost + d)) =
        B.cost i + B.cost j + 2 * Q.cost := by omega
    have pos := clean.positive
    omega

end Zhan.Halves
end

theorem OMA.solution : OMA.R_longest_path_longest_cycle_common_vertices_k_connected_R1.H1 :=
  Zhan.h1_of_laws Zhan.Basics.splitLaw Zhan.Basics.reverseLaw Zhan.Input.inputLaw
    Zhan.Input.ceilingLaw Zhan.Basics.cutLaw Zhan.Pair.pairLaw Zhan.Pair.renameLaw
    Zhan.Index.indexLaw Zhan.Road.roadLaw Zhan.Road.tourLaw Zhan.Road.branchLaw
    Zhan.Trade.occupancyLaw Zhan.Short.shortestLaw Zhan.Halves.halvesLaw
    Zhan.Trade.exchangeLaw Zhan.Road.readLaw Zhan.table
