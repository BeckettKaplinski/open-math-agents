import OMAReductions.R_hadwiger_s_conjecture_for_t_7_p_0114_R1
import Mathlib

/-!
# A rooted K4 in a 4-connected graph from a K5 minor through one more vertex

Let the graph on `S` without `v` be 4-connected, let `v` have at least four neighbours in `S`, and
let the graph on `S` have a K5 minor. Then the graph on `S` without `v` has a K4 minor in which each
of the four branch sets contains a neighbour of `v`.

The proof uses no planar embedding and no colouring. If there is no such model, the neighbours of
`v` have a cyclic order in which no two disjoint connected sets cross. An induction then chooses
triangles, after adding edges if necessary. When the rim is capped at `v`, every edge of the enlarged
graph occurs twice in the chosen triangles, and the labellings of the edges by bits with zero sum on
every triangle are exactly the gradients of vertex labellings. After deleting
edges, one can still test for gradients by zero sums on sets of remaining edges, with each edge in
zero or two sets. A count of 1024 labellings shows that a graph with such a test has no K5 minor.

The step from a cycle with a crossing pair of paths to a rooted K4 follows R. Fabila-Monroy and
D. R. Wood, Rooted K4-Minors, Electron. J. Combin. 20(2) (2013), P64, arXiv 1102.3760, Lemma 7. The
recursion along a cyclic list is related to S. Humeau and D. Pous, arXiv 2505.16431. The step itself
was suggested as a consequence of the first of these articles by the author of the parent split. No
priority is claimed.

Credit: proof and Lean text written by GPT-6.3 Astra; assembled by Claude Opus 5.6.
-/

section
namespace HadRoot

open SimpleGraph
open OMA.S_hadwiger_s_conjecture_for_t_7_p_0114 (HasCliqueMinor)

variable {V : Type}

/- Keep vertex sets in V throughout. No repeated subtype changes in the induction. -/
def Robust (G : SimpleGraph V) (W : Set V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce (W \ T)).Preconnected

def Relative (G : SimpleGraph V) (W A : Set V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → ∀ x : ↥(W \ T),
    ∃ y : ↥(W \ T), y.val ∈ A ∧ (G.induce (W \ T)).Reachable x y

def Touch (G : SimpleGraph V) (U D : Set V) : Prop :=
  ∃ u ∈ U, ∃ d ∈ D, G.Adj u d

def Link (G : SimpleGraph V) (W : Set V) (a b c d : V) : Prop :=
  ∃ P Q : Set V, P ⊆ W ∧ Q ⊆ W ∧ (G.induce P).Connected ∧
    (G.induce Q).Connected ∧ Disjoint P Q ∧ a ∈ P ∧ b ∈ P ∧ c ∈ Q ∧ d ∈ Q

def Rooted (G : SimpleGraph V) (W : Set V) (f : Fin 4 → V) : Prop :=
  ∃ B : Fin 4 → Set V, (∀ i, B i ⊆ W) ∧ (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i, f i ∈ B i) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ Touch G (B i) (B j)

def FourIn (W : Set V) (a b c d : V) : Prop :=
  [a,b,c,d].Nodup ∧ a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ d ∈ W

def Entries (C : List V) : Set V := {x | x ∈ C}

def Crossless (G : SimpleGraph V) (W : Set V) (C : List V) : Prop :=
  C.Nodup ∧ Entries C ⊆ W ∧
  ∀ a b c d : V, [a,b,c,d].Sublist C → ¬Link G W a c b d

def Rim (C : List V) (e : Sym2 V) : Prop :=
  ∃ a b : V, e = s(a,b) ∧
    ((∃ l r : List V, C = l ++ a :: b :: r) ∨ (∃ l : List V, C = b :: (l ++ [a])))

def Circuit (G : SimpleGraph V) (W : Set V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ Entries C ⊆ W ∧ ∀ e, Rim C e → e ∈ G.edgeSet

def EdgesOn (G : SimpleGraph V) (W : Set V) : Set (Sym2 V) :=
  {e | ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ e = s(x,y)}

def Gradient (E : Set (Sym2 V)) (w : Sym2 V → ZMod 2) : Prop :=
  ∃ f : V → ZMod 2, ∀ x y, s(x,y) ∈ E → w s(x,y) = f x + f y

def Pass {n : ℕ} (R : Fin n → Finset (Sym2 V)) (w : Sym2 V → ZMod 2) : Prop :=
  ∀ i, ∑ e ∈ R i, w e = 0

noncomputable def Count {n : ℕ} (R : Fin n → Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  {i | e ∈ R i}.ncard

def Triangle (W : Set V) (t : Finset (Sym2 V)) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, [a,b,c].Nodup ∧
    ∀ e, e ∈ t ↔ e = s(a,b) ∨ e = s(b,c) ∨ e = s(c,a)

def Certificate (G : SimpleGraph V) (W : Set V) (C : List V) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Finset (Sym2 V)) (E : Set (Sym2 V)),
    (∀ i, Triangle W (R i)) ∧ (∀ e, e ∈ E ↔ ∃ i, e ∈ R i) ∧
    EdgesOn G W ⊆ E ∧ (∀ e, Rim C e → Count R e = 1) ∧
    (∀ e ∈ E, ¬Rim C e → Count R e = 2) ∧
    ∀ w, Pass R w → Gradient E w

def Rows (E : Set (Sym2 V)) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Finset (Sym2 V)),
    (∀ i e, e ∈ R i → e ∈ E) ∧ (∀ e, Count R e = 0 ∨ Count R e = 2) ∧
    ∀ w, Pass R w ↔ Gradient E w

end HadRoot

namespace HadRoot

open SimpleGraph

variable {V : Type}

/- Interfaces for the independent arguments. The graph and vertex set vary in
   recursive calls, but the ambient type need not change. -/
def PackingLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W A B : Set V) (k : ℕ), k ≤ 4 → A ⊆ W → B ⊆ W →
    (∀ T : Set V, T.ncard < k →
      ∃ x y : ↥(W \ T), x.val ∈ A ∧ y.val ∈ B ∧ (G.induce (W \ T)).Reachable x y) →
    ∃ P : Fin k → Set V,
      (∀ i, P i ⊆ W ∧ (G.induce (P i)).Connected ∧
        (P i ∩ A).Nonempty ∧ (P i ∩ B).Nonempty) ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j)

def TwoLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V), Robust G W 2 →
    ∀ x z u v, FourIn W x z u v → Link G W x u z v ∨ Link G W x v z u

def Diamond (G : SimpleGraph V) (W : Set V) (x z u v : V) : Prop :=
  ∃ B : Fin 4 → Set V, (∀ i, B i ⊆ W) ∧ (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    x ∈ B 0 ∧ z ∈ B 1 ∧ u ∈ B 2 ∧ v ∈ B 3 ∧
    Touch G (B 0) (B 2) ∧ Touch G (B 0) (B 3) ∧
    Touch G (B 1) (B 2) ∧ Touch G (B 1) (B 3)

def ForceLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W A : Set V), A ⊆ W → Relative G W A 3 →
    ∀ x z u v, FourIn W x z u v → u ∉ A → v ∉ A →
    (∀ r ∈ A, r ≠ x → r ≠ z → ¬Link G W x z u r ∧ ¬Link G W x z v r) →
    Link G W x u z v → ¬Link G W x v z u

def SplitLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V), (G.induce W).Preconnected →
    ∀ a b c d, FourIn W a b c d → Link G W a b c d →
    ∃ P Q : Set V, P ∪ Q = W ∧ Disjoint P Q ∧
      (G.induce P).Connected ∧ (G.induce Q).Connected ∧ a ∈ P ∧ b ∈ P ∧ c ∈ Q ∧ d ∈ Q

def InsertLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W U : Set V) (x z : V) (D : List V),
    D ≠ [] → Robust G W 2 → Relative G W (Entries (x :: z :: D)) 3 →
    Crossless G W (x :: z :: D) → U ⊆ W → Disjoint U (Entries (x :: z :: D)) →
    (∀ u ∈ U, Crossless G W (x :: u :: z :: D)) →
    ∃ L : List V, Entries L = U ∧ Crossless G W (x :: (L ++ z :: D))

def Ordered (G : SimpleGraph V) (W N : Set V) : Prop :=
  ∃ C : List V, Entries C = N ∧ Crossless G W C

def Model (G : SimpleGraph V) (W N : Set V) : Prop :=
  ∃ f : Fin 4 → V, (∀ i, f i ∈ N) ∧ Rooted G W f

end HadRoot

namespace HadRoot

open SimpleGraph
open OMA.S_hadwiger_s_conjecture_for_t_7_p_0114 (HasCliqueMinor)

variable {V : Type}

/- Lemmas 2 and 3. Paths here have distinct endpoints. -/
def Route (G : SimpleGraph V) (W : Set V) (a b : V) (P : List V) : Prop :=
  (∃ I : List V, P = a :: (I ++ [b])) ∧ P.Nodup ∧ Entries P ⊆ W ∧ P.IsChain G.Adj

def RouteLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (a b : V), a ≠ b →
    ((∃ P : List V, Route G W a b P) ↔
      ∃ A : Set V, A ⊆ W ∧ (G.induce A).Connected ∧ a ∈ A ∧ b ∈ A)

def FanLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W A : Set V) (r : V),
    Robust G W 4 → 5 ≤ W.ncard → A ⊆ W → r ∈ W → r ∉ A →
    ∃ (t : Fin (min 4 A.ncard) → V) (P : Fin (min 4 A.ncard) → List V),
      Function.Injective t ∧
      (∀ i, t i ∈ A ∧ Route G W r (t i) (P i) ∧ Entries (P i) ∩ A = {t i}) ∧
      ∀ i j, i ≠ j → Entries (P i) ∩ Entries (P j) = {r}

def CycleLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W T : Set V), Robust G W 4 → 5 ≤ W.ncard →
    T ⊆ W → T.ncard = 4 → ∃ C, Circuit G W C ∧ T ⊆ Entries C

def CrossAt (G : SimpleGraph V) (W : Set V) : Prop :=
  ∀ C, Circuit G W C → ∀ a b c d, [a,b,c,d].Sublist C →
    Link G W a c b d → Rooted G W ![a,b,c,d]

def CrossingLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V), CrossAt G W

def Critical (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d : V) : Prop :=
  Circuit G W C ∧ [a,b,c,d].Sublist C ∧ Link G W a c b d ∧
  ¬Rooted G W ![a,b,c,d] ∧
  ∀ (J : SimpleGraph V) (U : Set V), U.ncard < W.ncard → CrossAt J U

def Merge (x y : V) (f : V → V) : Prop :=
  f y = x ∧ ∀ t, t ≠ y → f t = t

def ContractLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (x y : V) (f : V → V),
    x ∈ W → y ∈ W → G.Adj x y → Merge x y f →
    (f '' W).ncard < W.ncard ∧
    (∀ P : Set V, P ⊆ W → (G.induce P).Connected →
      ((G.map f).induce (f '' P)).Connected) ∧
    (∀ g : Fin 4 → V, (∀ i, g i ∈ W) →
      Rooted (G.map f) (f '' W) (f ∘ g) → Rooted G W g)

def Alternates (C P Q : List V) : Prop :=
  Entries C = Entries P ∪ Entries Q ∧
  ∀ x y, Rim C s(x,y) → (x ∈ P ↔ y ∈ Q)

def CoverLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d : V),
    Critical G W C a b c d →
    ∃ P Q, Route G W a c P ∧ Route G W b d Q ∧
      Disjoint (Entries P) (Entries Q) ∧ Alternates C P Q

def EndsLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d : V) (P Q : List V),
    Critical G W C a b c d → Route G W a c P → Route G W b d Q →
    Disjoint (Entries P) (Entries Q) → Alternates C P Q →
    P = [a,c] ∨ ∃ p q I, P = a :: p :: (I ++ [q,c]) ∧
      [b,p,d].Sublist C ∧ ¬[b,q,d].Sublist C

def FinishLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d : V) (P Q : List V),
    Circuit G W C → [a,b,c,d].Sublist C → Route G W a c P → Route G W b d Q →
    Disjoint (Entries P) (Entries Q) → Alternates C P Q →
    (P = [a,c] ∨ ∃ p q I, P = a :: p :: (I ++ [q,c]) ∧
      [b,p,d].Sublist C ∧ ¬[b,q,d].Sublist C) → Rooted G W ![a,b,c,d]

/- Lemmas 4 through 8. -/
def DiamondLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (x z u v : V), FourIn W x z u v →
    Link G W x u z v → Link G W x v z u → Diamond G W x z u v

def SortLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W A U : Set V) (x z : V),
    Robust G W 2 → Relative G W A 3 → A ⊆ W → x ∈ A → z ∈ A → x ≠ z →
    U ⊆ W → Disjoint U A →
    (∀ u ∈ U, ∀ r ∈ A, r ≠ x → r ≠ z → ¬Link G W x z u r) →
    ∃ L : List V, Entries L = U ∧ L.Nodup ∧
      ∀ a b c d, [a,b,c,d].Sublist (x :: (L ++ [z])) → Link G W a b c d

def IntervalLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W A : Set V) (x z : V) (L : List V),
    (G.induce W).Preconnected → Relative G W A 3 → A ⊆ W →
    Entries L ⊆ W → Disjoint (Entries L) A → x ∈ W → z ∈ W →
    (x :: (L ++ [z])).Nodup →
    (∀ u ∈ L, ∀ r ∈ A, r ≠ x → r ≠ z → ¬Link G W x z u r) →
    (∀ a b c d, [a,b,c,d].Sublist (x :: (L ++ [z])) → Link G W a b c d) →
    Crossless G W (x :: (L ++ [z])) ∧
      ∀ a b c, [a,b,c].Sublist (x :: (L ++ [z])) →
        ∀ r ∈ A, r ≠ a → r ≠ c → ¬Link G W a c b r

def LocalOrder (G : SimpleGraph V) (W N : Set V) (k : ℕ) : Prop :=
  ∀ T : Set V, T ⊆ N → T.ncard = k → Ordered G W T

def FiveLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W N : Set V), Robust G W 4 → 5 ≤ W.ncard →
    N ⊆ W → LocalOrder G W N 4 → LocalOrder G W N 5

def AgreesAt (G : SimpleGraph V) (W : Set V) (C : List V) (x z : V) : Prop :=
  ∀ a b c d, [a,b,c,d].Sublist C → x ∈ [a,b,c,d] → z ∈ [a,b,c,d] →
    ¬Link G W a c b d

def AnchorLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W N : Set V), Robust G W 2 → N ⊆ W →
    LocalOrder G W N 4 → LocalOrder G W N 5 →
    ∀ x ∈ N, ∀ z ∈ N, x ≠ z →
    ∃ C : List V, Entries C = N ∧ C.Nodup ∧ AgreesAt G W C x z

def ExtendLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W N : Set V), Robust G W 2 → N ⊆ W →
    LocalOrder G W N 5 → ∀ (C : List V), Entries C = N → C.Nodup →
    ∀ x ∈ N, ∀ z ∈ N, x ≠ z → AgreesAt G W C x z → Crossless G W C

/- Lemma 9. A frame already includes the rim edges. -/
def Frame (G : SimpleGraph V) (W : Set V) (C : List V) : Prop :=
  Circuit G W C ∧ Crossless G W C ∧ Relative G W (Entries C) 4

def FillLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
    3 ≤ C.length → Crossless G W C → Relative G W (Entries C) 4 →
    ∃ J : SimpleGraph V, EdgesOn G W ⊆ EdgesOn J W ∧ Frame J W C

def BaseLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
    Frame G W C → C.length = 3 → Certificate G W C

def Division (G : SimpleGraph V) (W : Set V) (C : List V)
    (A B : Set V) (a b : V) (L R : List V) : Prop :=
  (∃ k, C.rotate k = a :: (L ++ b :: R)) ∧ a ≠ b ∧ L ≠ [] ∧ R ≠ [] ∧
    A ∪ B = W ∧ A ∩ B = {a,b} ∧
    EdgesOn G W ⊆ EdgesOn G A ∪ EdgesOn G B ∧
    Entries (a :: (L ++ [b])) ⊆ A ∧ Entries (b :: (R ++ [a])) ⊆ B

def Subproblem (G : SimpleGraph V) (W A : Set V) (D : List V) : Prop :=
  A.ncard < W.ncard ∧ 3 ≤ D.length ∧ Crossless G A D ∧ Relative G A (Entries D) 4

def SeparateLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
    Frame G W C → 4 ≤ C.length → ¬Robust G W 3 →
    ∃ A B a b L R, Division G W C A B a b L R ∧
      Subproblem G W A (a :: (L ++ [b])) ∧ Subproblem G W B (b :: (R ++ [a]))

def GlueLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (A B : Set V)
    (a b : V) (L R : List V), C.Nodup → Division G W C A B a b L R →
    Certificate G A (a :: (L ++ [b])) → Certificate G B (b :: (R ++ [a])) →
    Certificate G W C

def Exposed (G : SimpleGraph V) (W : Set V) (x y z : V) : Set V :=
  (G.neighborSet y ∩ W) \ {x,z}

def PeelLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (x y z : V) (D : List V),
    Frame G W (x :: y :: z :: D) → D ≠ [] → Robust G W 3 →
    ∃ L : List V, Entries L = Exposed G W x y z ∧
      Subproblem G W (W \ {y}) (x :: (L ++ z :: D))

def RestoreLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (x y z : V) (D L : List V),
    Frame G W (x :: y :: z :: D) → D ≠ [] → Entries L = Exposed G W x y z →
    Subproblem G W (W \ {y}) (x :: (L ++ z :: D)) →
    Certificate G (W \ {y}) (x :: (L ++ z :: D)) →
    Certificate G W (x :: y :: z :: D)

def CertificateLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
    3 ≤ C.length → Crossless G W C → Relative G W (Entries C) 4 → Certificate G W C

/- Lemmas 10 and 11. The raw cone may have extra edges. -/
def ConeLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (v : V),
    3 ≤ C.length → C.Nodup → v ∉ W → Entries C = G.neighborSet v ∩ W →
    Certificate G W C →
    ∃ E : Set (Sym2 V), EdgesOn G (insert v W) ⊆ E ∧ Rows E

def DeleteLaw (V : Type) : Prop :=
  ∀ E F : Set (Sym2 V), F ⊆ E → Rows E → Rows F

def FiveEdges : Set (Sym2 (Fin 5)) := (⊤ : SimpleGraph (Fin 5)).edgeSet

/- The map picks one actual edge per K5 edge. Extra edges of F receive zero. -/
def Trace (F : Set (Sym2 V)) (pick : Sym2 (Fin 5) → Sym2 V)
    (w : Sym2 V → ZMod 2) (u : Sym2 (Fin 5) → ZMod 2) : Prop :=
  (∀ e ∈ FiveEdges, w (pick e) = u e) ∧ ∀ e ∈ F, e ∉ pick '' FiveEdges → w e = 0

def SelectionLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V), HasCliqueMinor (G.induce W) 5 →
    ∃ (F : Set (Sym2 V)) (pick : Sym2 (Fin 5) → Sym2 V),
      F ⊆ EdgesOn G W ∧ Set.InjOn pick FiveEdges ∧ pick '' FiveEdges ⊆ F ∧
      ∀ w u, Trace F pick w u → (Gradient F w ↔ Gradient FiveEdges u)

def ProjectLaw (V : Type) : Prop :=
  ∀ (F : Set (Sym2 V)) (pick : Sym2 (Fin 5) → Sym2 V),
    Rows F → Set.InjOn pick FiveEdges → pick '' FiveEdges ⊆ F →
    (∀ w u, Trace F pick w u → (Gradient F w ↔ Gradient FiveEdges u)) →
    Rows FiveEdges

def FiveChecks : Prop :=
  ∃ R : Fin 5 → Finset (Sym2 (Fin 5)), (∀ i e, e ∈ R i → e ∈ FiveEdges) ∧
    ∀ w, Pass R w ↔ Gradient FiveEdges w

def ShortLaw : Prop := Rows FiveEdges → FiveChecks

def CountLaw : Prop := ¬FiveChecks

end HadRoot

namespace HadRoot

open SimpleGraph

variable {V : Type}

/- Smaller interfaces for the list manipulations, cut and incidence count. -/
def SpliceLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W T : Set V) (C : List V) (r : V),
    Circuit G W C → T ⊆ Entries C → T.ncard ≤ 3 → r ∈ W → r ∉ Entries C →
    ∀ (t : Fin (min 4 (Entries C).ncard) → V)
      (P : Fin (min 4 (Entries C).ncard) → List V),
      Function.Injective t →
      (∀ i, t i ∈ Entries C ∧ Route G W r (t i) (P i) ∧
        Entries (P i) ∩ Entries C = {t i}) →
      (∀ i j, i ≠ j → Entries (P i) ∩ Entries (P j) = {r}) →
      ∃ D, Circuit G W D ∧ insert r T ⊆ Entries D

def ClearArc (C : List V) (S : Set V) (x y : V) : Prop :=
  ∃ (k : ℕ) (L R : List V), C.rotate k = x :: (L ++ y :: R) ∧ Disjoint (Entries L) S

def CompressLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d x y : V) (f : V → V),
    Circuit G W C → [a,b,c,d].Sublist C → x ∈ W → y ∈ W → G.Adj x y → Merge x y f →
    (x ∉ [a,b,c,d] ∨ y ∉ [a,b,c,d]) →
    (x ∉ C ∨ y ∉ C ∨ ClearArc C {a,b,c,d} x y ∨ ClearArc C {a,b,c,d} y x) →
    ∃ D, Circuit (G.map f) (f '' W) D ∧ [f a,f b,f c,f d].Sublist D

def WitnessLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V) (a b c d : V) (P Q : List V),
    Circuit G W C → [a,b,c,d].Sublist C → Route G W a c P → Route G W b d Q →
    Disjoint (Entries P) (Entries Q) → Alternates C P Q →
    (P = [a,c] ∨ ∃ p q I, P = a :: p :: (I ++ [q,c]) ∧
      [b,p,d].Sublist C ∧ ¬[b,q,d].Sublist C) →
    ∃ A B : Set V, A ⊆ Entries P ∧ B ⊆ Entries P ∧ Disjoint A B ∧
      a ∈ A ∧ c ∈ B ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧ Touch G A B ∧
      ∃ s ∈ Q, ∃ t ∈ Q, s ≠ t ∧
        Touch G {s} A ∧ Touch G {s} B ∧ Touch G {t} A ∧ Touch G {t} B

def CutLaw (V : Type) : Prop :=
  ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
    Frame G W C → 4 ≤ C.length → ¬Robust G W 3 →
    ∃ (k : ℕ) (a b : V) (L R : List V),
      C.rotate k = a :: (L ++ b :: R) ∧ a ≠ b ∧ L ≠ [] ∧ R ≠ [] ∧
      ∀ X : Set V, X ⊆ W \ {a,b} → (G.induce X).Connected →
        Disjoint X (Entries L) ∨ Disjoint X (Entries R)

def SixLaw : Prop :=
  ∀ (n : ℕ) (R : Fin n → Finset (Sym2 (Fin 5))),
    (∀ i e, e ∈ R i → e ∈ FiveEdges) → (∀ e, Count R e = 0 ∨ Count R e = 2) →
    (∀ w, Gradient FiveEdges w → Pass R w) → {i | (R i).Nonempty}.ncard ≤ 6

end HadRoot
end

section
namespace HadRoot.Sort

variable {V : Type} {G : SimpleGraph V} {W A : Set V}
variable {x z a b c d : V} {L : List V}

private theorem middle (h : [a,b,c].Sublist (x :: (L ++ [z]))) : b ∈ L := by
  have h' : [c,b].Sublist (z :: L.reverse) := by
    simpa using h.tail.reverse
  have hb : [b].Sublist L.reverse := h'.tail
  simpa using hb.subset (List.mem_singleton_self b)

private theorem inner (h : [a,b,c,d].Sublist (x :: (L ++ [z]))) :
    [b,c].Sublist L := by
  have h' : [d,c,b].Sublist (z :: L.reverse) := by
    simpa using h.tail.reverse
  simpa using h'.tail.reverse

private theorem sides (h : Link G W a b c d) :
    Link G W c d a b ∧ Link G W b a c d ∧ Link G W a b d c := by
  obtain ⟨P,Q,hP,hQ,p,q,dis,ha,hb,hc,hd⟩ := h
  exact ⟨⟨Q,P,hQ,hP,q,p,dis.symm,hc,hd,ha,hb⟩,
    ⟨P,Q,hP,hQ,p,q,dis,hb,ha,hc,hd⟩,
    ⟨P,Q,hP,hQ,p,q,dis,ha,hb,hd,hc⟩⟩

private theorem widen (split : SplitLaw V) (con : (G.induce W).Preconnected)
    (h : Link G W a b c d) (ab : a ≠ b) (cd : c ≠ d) {t : V} (ht : t ∈ W) :
    Link G W a t c d ∨ Link G W a b c t := by
  have four : FourIn W a b c d := by
    obtain ⟨P,Q,hP,hQ,_,_,dis,ha,hb,hc,hd⟩ := h
    refine ⟨?_, hP ha, hP hb, hQ hc, hQ hd⟩
    have ne := Set.disjoint_left.mp dis
    simp [ab, cd, show a ≠ c from fun e => ne ha (e.symm ▸ hc),
      show a ≠ d from fun e => ne ha (e.symm ▸ hd),
      show b ≠ c from fun e => ne hb (e.symm ▸ hc),
      show b ≠ d from fun e => ne hb (e.symm ▸ hd)]
  obtain ⟨P,Q,eq,dis,p,q,ha,hb,hc,hd⟩ := split G W con a b c d four h
  have hp : P ⊆ W := eq ▸ Set.subset_union_left
  have hq : Q ⊆ W := eq ▸ Set.subset_union_right
  rw [← eq] at ht
  rcases ht with ht | ht
  · exact .inl ⟨P,Q,hp,hq,p,q,dis,ha,ht,hc,hd⟩
  · exact .inr ⟨P,Q,hp,hq,p,q,dis,ha,hb,hc,ht⟩

private def Safe (G : SimpleGraph V) (W A : Set V) (a b c : V) : Prop :=
  ∀ r ∈ A, r ≠ a → r ≠ c → ¬Link G W a c b r

private theorem trim (split : SplitLaw V) (con : (G.induce W).Preconnected)
    (nd : [a,b,c,d].Nodup) (ha : a ∈ W) (hd : d ∈ W)
    (hb : b ∉ A) (hc : c ∉ A) (sab : Safe G W A a b d) (sac : Safe G W A a c d)
    (no : ¬Link G W a c b d) : Safe G W A a b c ∧ Safe G W A b c d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  constructor
  · intro r hr ra _ h
    rcases widen split con h nd.1.2.1 (fun e => hb (e.symm ▸ hr)) hd with h' | h'
    · exact sab r hr ra (fun e => no (e ▸ h)) h'
    · exact no h'
  · intro r hr _ rd h
    rcases widen split con (sides h).2.1 (Ne.symm nd.2.1.2) (fun e => hc (e.symm ▸ hr)) ha with h' | h'
    · have h'' := (sides h').2.1
      have ra : r ≠ a := by
        intro e
        subst r
        exact no (sides (sides h).1).2.1
      exact sac r hr ra rd h''
    · exact no (sides (sides (sides h').1).2.1).2.2

private theorem exclude (force : ForceLaw V) (rel : Relative G W A 3) (aw : A ⊆ W)
    (nd : [a,b,c,d].Nodup) (hb : b ∉ A) (hc : c ∉ A)
    (sb : Safe G W A a b d) (sc : Safe G W A a c d)
    (link : Link G W a b c d) : ¬Link G W a c b d := by
  have four : FourIn W a d b c := by
    obtain ⟨P,Q,hP,hQ,_,_,_,ha,hb',hc',hd⟩ := link
    refine ⟨?_, hP ha, hQ hd, hP hb', hQ hc'⟩
    simp at nd ⊢
    exact ⟨⟨nd.1.2.2, nd.1.1, nd.1.2.1⟩, ⟨(Ne.symm nd.2.1.2), (Ne.symm nd.2.2)⟩, nd.2.1.1⟩
  intro bad
  exact force G W A aw rel a d b c four hb hc
    (fun r hr ra rd => ⟨sb r hr ra rd, sc r hr ra rd⟩)
    (sides link).2.2 (sides bad).2.2

theorem interval (V : Type) [Finite V] (split : SplitLaw V) (force : ForceLaw V) :
    IntervalLaw V := by
  intro G W A x z L con rel aw lw dis hx hz nd full pos
  have out : ∀ u ∈ L, u ∉ A := fun _ hu => Set.disjoint_left.mp dis hu
  have sub : Entries (x :: (L ++ [z])) ⊆ W := by
    intro u hu
    simp [Entries] at hu
    rcases hu with rfl | h | rfl
    · exact hx
    · exact lw h
    · exact hz
  have step : ∀ a b c d, [a,b,c,d].Sublist (x :: (L ++ [z])) →
      Safe G W A a b d → Safe G W A a c d →
      ¬Link G W a c b d ∧ Safe G W A a b c ∧ Safe G W A b c d := by
    intro a b c d h sb sc
    have hb := out b ((inner h).subset (by simp))
    have hc := out c ((inner h).subset (by simp))
    have no := exclude force rel aw (h.nodup nd) hb hc sb sc (pos a b c d h)
    exact ⟨no, trim split con (h.nodup nd) (sub (h.subset (by simp)))
      (sub (h.subset (by simp))) hb hc sb sc no⟩
  have left : ∀ b c, [x,b,c].Sublist (x :: (L ++ [z])) → Safe G W A x b c := by
    intro b c h
    by_cases e : c = z
    · subst c
      exact full b (middle h)
    have rev : [c,b,x].Sublist (z :: (x :: L).reverse) := by
      simpa using h.reverse
    have h' : [c,b,x].Sublist (x :: L).reverse := by
      rcases List.sublist_cons_iff.mp rev with h' | ⟨r,he,_⟩
      · exact h'
      · exact (e (List.cons.inj he).1).elim
    have quad : [x,b,c,z].Sublist (x :: (L ++ [z])) := by
      simpa using (h'.cons_cons z).reverse
    exact (step x b c z quad (full b (middle h))
      (full c ((inner quad).subset (by simp)))).2.1
  have all : ∀ a b c, [a,b,c].Sublist (x :: (L ++ [z])) → Safe G W A a b c := by
    intro a b c h
    rcases List.sublist_cons_iff.mp h with h' | ⟨r,he,_⟩
    · have quad := h'.cons_cons x
      exact (step x a b c quad (left a c (((List.sublist_cons_self b [c]).cons_cons a).cons_cons x |>.trans quad))
        (left b c (((List.sublist_cons_self a [b,c]).trans h').cons_cons x))).2.2
    · rw [(List.cons.inj he).1] at h ⊢
      exact left b c h
  refine ⟨⟨nd,sub,?_⟩,all⟩
  intro a b c d h
  exact (step a b c d h
    (all a b d ((((List.sublist_cons_self c [d]).cons_cons b).cons_cons a).trans h))
    (all a c d (((List.sublist_cons_self b [c,d]).cons_cons a).trans h))).1

/- Every connected bipartition separating x and z puts an initial segment
   on the x side. This implication is transitive by composition. -/
private def Before (G : SimpleGraph V) (W : Set V) (x z u v : V) : Prop :=
  ∀ P Q : Set V, P ∪ Q = W → Disjoint P Q → (G.induce P).Connected →
    (G.induce Q).Connected → x ∈ P → z ∈ Q → v ∈ P → u ∈ P

private theorem before_of_no {u v : V} (hu : u ∈ W)
    (no : ¬Link G W x v z u) : Before G W x z u v := by
  intro P Q eq dis p q hx hz hv
  have hp : P ⊆ W := eq ▸ Set.subset_union_left
  have hq : Q ⊆ W := eq ▸ Set.subset_union_right
  rw [← eq] at hu
  exact Or.resolve_right hu fun h => no ⟨P,Q,hp,hq,p,q,dis,hx,hv,hz,h⟩

private theorem ordered [Finite V] (G : SimpleGraph V) (W U : Set V) (x z : V)
    (total : ∀ u ∈ U, ∀ v ∈ U, Before G W x z u v ∨ Before G W x z v u) :
    ∃ L, Entries L = U ∧ L.Nodup ∧ L.Pairwise (Before G W x z) := by
  classical
  let _ := Fintype.ofFinite ↥U
  let cmp : ↥U → ↥U → Bool := fun u v => decide (Before G W x z u.val v.val)
  have tr : ∀ u v w, cmp u v → cmp v w → cmp u w := by
    simp only [cmp, decide_eq_true_eq]
    intro u v w uv vw P Q eq dis p q hx hz hw
    exact uv P Q eq dis p q hx hz (vw P Q eq dis p q hx hz hw)
  have tot : ∀ u v, cmp u v || cmp v u := by
    intro u v
    simpa [cmp] using total u.val u.property v.val v.property
  let orig := (Finset.univ : Finset ↥U).toList
  let S := orig.mergeSort cmp
  refine ⟨S.map Subtype.val, ?_, ?_, ?_⟩
  · ext t
    change t ∈ S.map Subtype.val ↔ t ∈ U
    rw [List.mem_map]
    exact ⟨fun ⟨u, _, e⟩ => e ▸ u.property,
      fun h => ⟨⟨t,h⟩, by simp [S, orig], rfl⟩⟩
  · have nd : S.Nodup := (List.mergeSort_perm orig cmp).nodup_iff.mpr (Finset.nodup_toList _)
    exact nd.map Subtype.val_injective
  · apply List.pairwise_map.mpr
    exact (List.pairwise_mergeSort tr tot orig).imp (fun h => of_decide_eq_true h)

private theorem realize (two : TwoLaw V) (split : SplitLaw V) (rob : Robust G W 2)
    (four : FourIn W x z b c) (hd : d ∈ W)
    (pw : [a,b,c,d].Pairwise (Before G W x z)) : Link G W a b c d := by
  have ab := (List.pairwise_cons.mp pw).1 b (by simp)
  have bc := (List.pairwise_cons.mp pw.of_cons).1 c (by simp)
  have cd := (List.pairwise_cons.mp pw.of_cons.of_cons).1 d (by simp)
  have con : (G.induce W).Preconnected := by
    have h := rob ∅ (by simp)
    have eq : W \ ∅ = W := by ext t; simp
    rw [eq] at h
    exact h
  obtain ⟨nd,hx,hz,hb,hc⟩ := four
  have hnd := nd
  simp at hnd
  obtain ⟨⟨xz,xb,xc⟩,⟨zb,zc⟩,bne⟩ := hnd
  rcases two G W rob x z b c ⟨nd,hx,hz,hb,hc⟩ with link | link
  · have f : FourIn W x b z c := ⟨by simp [xz,xb,xc,Ne.symm zb,zc,bne],hx,hb,hz,hc⟩
    obtain ⟨P,Q,eq,dis,p,q,xp,bp,zq,cq⟩ := split G W con x b z c f link
    have ap := ab P Q eq dis p q xp zq bp
    have dq : d ∈ Q := by
      rw [← eq] at hd
      exact Or.resolve_left hd fun dp =>
        Set.disjoint_left.mp dis (cd P Q eq dis p q xp zq dp) cq
    exact ⟨P,Q,eq ▸ Set.subset_union_left,eq ▸ Set.subset_union_right,p,q,dis,ap,bp,cq,dq⟩
  · have f : FourIn W x c z b := ⟨by simp [xz,xb,xc,Ne.symm zc,zb,Ne.symm bne],hx,hc,hz,hb⟩
    obtain ⟨P,Q,eq,dis,p,q,xp,cp,zq,bq⟩ := split G W con x c z b f link
    exact (Set.disjoint_left.mp dis (bc P Q eq dis p q xp zq cp) bq).elim

theorem sort (V : Type) [Finite V] (two : TwoLaw V) (split : SplitLaw V)
    (force : ForceLaw V) : SortLaw V := by
  intro G W A U x z rob rel aw hx hz xz uw dis no
  have out : ∀ u ∈ U, u ∉ A := fun _ hu => Set.disjoint_left.mp dis hu
  have four : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → FourIn W x z u v := by
    intro u hu v hv uv
    refine ⟨?_,aw hx,aw hz,uw hu,uw hv⟩
    simp [xz,uv,show x ≠ u from fun e => out u hu (e ▸ hx),
      show x ≠ v from fun e => out v hv (e ▸ hx),
      show z ≠ u from fun e => out u hu (e ▸ hz),
      show z ≠ v from fun e => out v hv (e ▸ hz)]
  have total : ∀ u ∈ U, ∀ v ∈ U, Before G W x z u v ∨ Before G W x z v u := by
    intro u hu v hv
    by_cases e : u = v
    · subst v
      exact .inl fun _ _ _ _ _ _ _ _ h => h
    by_cases h : Link G W x u z v
    · have bad := force G W A aw rel x z u v (four u hu v hv e) (out u hu) (out v hv)
        (fun r hr rx rz => ⟨no u hu r hr rx rz, no v hv r hr rx rz⟩) h
      exact .inl (before_of_no (uw hu) bad)
    · exact .inr (before_of_no (uw hv) h)
  obtain ⟨L,eq,nd,pw⟩ := ordered G W U x z total
  have mem : ∀ u ∈ L, u ∈ U := by
    intro u hu
    rw [← eq]
    exact hu
  have chain : (x :: (L ++ [z])).Pairwise (Before G W x z) := by
    refine List.pairwise_cons.mpr ⟨fun _ _ _ _ _ _ _ _ h _ _ => h,
      List.pairwise_append.mpr ⟨pw, by simp, ?_⟩⟩
    intro u _ v hv P Q _ pq _ _ _ zq vp
    rw [List.mem_singleton.mp hv] at vp
    exact (Set.disjoint_left.mp pq vp zq).elim
  refine ⟨L,eq,nd,?_⟩
  intro a b c d h
  have mid := inner h
  have hb := mem b (mid.subset (by simp))
  have hc := mem c (mid.subset (by simp))
  have bc : b ≠ c := by simpa using mid.nodup nd
  have hd : d ∈ W := by
    have hd' : d ∈ x :: (L ++ [z]) := h.subset (by simp)
    simp at hd'
    rcases hd' with rfl | hm | rfl
    · exact aw hx
    · exact uw (mem _ hm)
    · exact aw hz
  exact realize two split rob (four b hb c hc bc) hd (chain.sublist h)

end HadRoot.Sort
end

section
namespace HadRoot

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {W N : Set V}

lemma relative_of_robust {k : ℕ} (hG : Robust G W k) (hN : N ⊆ W)
    (hn : k ≤ N.ncard) : Relative G W N k := by
  intro T ht x
  have h : ¬ N ⊆ T := fun hs => (hn.trans (Set.ncard_le_ncard hs)).not_gt ht
  obtain ⟨y, hy, hyt⟩ := Set.not_subset.mp h
  exact ⟨⟨y, hN hy, hyt⟩, hy, hG T ht x _⟩

lemma adjacent_small (hG : Robust G W 4) (hW : W.ncard ≤ 4)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) : G.Adj x y := by
  have hs : ({x,y} : Set V) ⊆ W := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · rw [Set.mem_singleton_iff] at hz
      exact hz.symm ▸ hy
  have ht : (W \ {x,y}).ncard < 4 := by
    rw [Set.ncard_sdiff hs, Set.ncard_pair hne]
    omega
  have hp := hG (W \ {x,y}) ht
  rw [Set.sdiff_sdiff_cancel_left hs] at hp
  let a : ↥({x,y} : Set V) := ⟨x, by simp⟩
  let b : ↥({x,y} : Set V) := ⟨y, by simp⟩
  obtain ⟨z, hz⟩ := (hp a b).nonempty_neighborSet_left
    (fun h => hne (congrArg Subtype.val h))
  have he : G.Adj x z.val := hz
  rcases Set.mem_insert_iff.mp z.property with h | h
  · exact (he.ne h.symm).elim
  · rw [Set.mem_singleton_iff] at h
    exact h ▸ he

lemma model_small (hG : Robust G W 4) (hW : W.ncard ≤ 4)
    (hN : N ⊆ W) (hn : 4 ≤ N.ncard) : Model G W N := by
  classical
  have h : Fintype.card (Fin 4) ≤ Fintype.card N := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun i => {(f i).val},
    fun i => Set.singleton_subset_iff.mpr (hN (f i).property), ?_, fun i => rfl, ?_⟩
  · intro i
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro ⟨x, hx⟩
    change x = (f i).val at hx
    subst x
    exact Reachable.refl _
  · intro i j hij
    have hne : (f i).val ≠ (f j).val := fun e => hij (f.injective (Subtype.ext e))
    exact ⟨Set.disjoint_singleton.mpr hne, _, rfl, _, rfl,
      adjacent_small hG hW (hN (f i).property) (hN (f j).property) hne⟩

lemma entries_length {C : List V} (hc : C.Nodup) : (Entries C).ncard = C.length := by
  classical
  have he : Entries C = (C.toFinset : Set V) := by ext; simp [Entries]
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc]

lemma order_on_circuit {C : List V} (cycle : Circuit G W C)
    (inside : N ⊆ Entries C)
    (cross : ∀ a b c d, [a,b,c,d].Sublist C → Link G W a c b d →
      Rooted G W ![a,b,c,d])
    (bad : ¬ Model G W N) : Ordered G W N := by
  classical
  let D := C.filter (fun x => decide (x ∈ N))
  have sub : D.Sublist C := List.filter_sublist
  have eq : Entries D = N := by
    ext x
    change x ∈ C.filter _ ↔ x ∈ N
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨inside h, h⟩⟩
  refine ⟨D, eq, cycle.2.1.sublist sub, eq ▸ inside.trans cycle.2.2.1, ?_⟩
  intro a b c d h l
  have st : ∀ x ∈ [a,b,c,d], x ∈ N := by
    intro x hx
    rw [← eq]
    exact h.subset hx
  apply bad
  refine ⟨![a,b,c,d], ?_, cross a b c d (h.trans sub) l⟩
  intro i
  refine st _ ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · have hk : k = 0 := Subsingleton.elim _ _
        subst k
        simp

end HadRoot
end

section
namespace HadRoot

open SimpleGraph
open OMA.S_hadwiger_s_conjecture_for_t_7_p_0114 (HasCliqueMinor)
open OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1 (H3)

/- Lemma 3. The induction hypothesis is the last field of Critical. -/
theorem crossing_of_laws {V : Type} (cover : CoverLaw V) (ends : EndsLaw V)
    (finish : FinishLaw V) : CrossingLaw V := by
  have step (n : ℕ) : ∀ (G : SimpleGraph V) (W : Set V), W.ncard = n → CrossAt G W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G W hw C hc a b c d habcd link
      by_contra hn
      have crit : Critical G W C a b c d :=
        ⟨hc, habcd, link, hn, fun J U h => ih U.ncard (h.trans_eq hw) J U rfl⟩
      obtain ⟨P,Q,hp,hq,hd,alt⟩ := cover G W C a b c d crit
      exact hn (finish G W C a b c d P Q hc habcd hp hq hd alt
        (ends G W C a b c d P Q crit hp hq hd alt))
  exact fun G W => step W.ncard G W rfl

/- Lemma 9. The induction is over all graphs on the same ambient type.
   Adding consecutive edges does not require a recursive call. -/
theorem certificate_of_laws {V : Type} (fill : FillLaw V) (base : BaseLaw V)
    (separate : SeparateLaw V) (glue : GlueLaw V) (peel : PeelLaw V)
    (restore : RestoreLaw V) : CertificateLaw V := by
  have step (n : ℕ) : ∀ (G : SimpleGraph V) (W : Set V) (C : List V),
      W.ncard = n → 3 ≤ C.length → Crossless G W C → Relative G W (Entries C) 4 →
      Certificate G W C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G W C hw len hc hr
      obtain ⟨J, sub, fr⟩ := fill G W C len hc hr
      have recert (A : Set V) (D : List V) (hs : Subproblem J W A D) :
          Certificate J A D :=
        ih A.ncard (hs.1.trans_eq hw) J A D rfl hs.2.1 hs.2.2.1 hs.2.2.2
      suffices Certificate J W C by
        obtain ⟨k,R,E,ht,he,inc,hrim,hm,hp⟩ := this
        exact ⟨k,R,E,ht,he,sub.trans inc,hrim,hm,hp⟩
      by_cases eq : C.length = 3
      · exact base J W C fr eq
      have big : 4 ≤ C.length := by omega
      by_cases hrob : Robust J W 3
      · rcases C with _ | ⟨x, _ | ⟨y, _ | ⟨z, D⟩⟩⟩
        · simp at big
        · simp at big
        · simp at big
        have hD : D ≠ [] := by rintro rfl; simp at big
        obtain ⟨L,hl,hs⟩ := peel J W x y z D fr hD hrob
        exact restore J W x y z D L fr hD hl hs (recert _ _ hs)
      · obtain ⟨A,B,a,b,L,R,div,hs,ht⟩ := separate J W C fr big hrob
        exact glue J W C A B a b L R hc.1 div (recert _ _ hs) (recert _ _ ht)
  exact fun G W C => step W.ncard G W C rfl

/- Lemma 8, including the restriction from a cycle to four specified roots. -/
theorem order_of_laws {V : Type} [Fintype V] (cyc : CycleLaw V) (cross : CrossingLaw V)
    (five : FiveLaw V) (anchor : AnchorLaw V) (extend : ExtendLaw V)
    (G : SimpleGraph V) (W N : Set V) (rob : Robust G W 4) (big : 5 ≤ W.ncard)
    (sub : N ⊆ W) (hn : 4 ≤ N.ncard) (bad : ¬Model G W N) : Ordered G W N := by
  have four : LocalOrder G W N 4 := by
    intro T ht h4
    obtain ⟨C,hC,inside⟩ := cyc G W T rob big (ht.trans sub) h4
    apply order_on_circuit hC inside (cross G W C hC)
    rintro ⟨f,hf,hr⟩
    exact bad ⟨f,fun i => ht (hf i),hr⟩
  have five' := five G W N rob big sub four
  have two : Robust G W 2 := fun T ht => rob T (by omega)
  obtain ⟨x,hx,z,hz,hne⟩ := (Set.one_lt_ncard (s := N)).mp (by omega)
  obtain ⟨C,eq,nd,ag⟩ := anchor G W N two sub four five' x hx z hz hne
  exact ⟨C,eq,extend G W N two sub five' C eq nd x hx z hz hne ag⟩

/- Lemmas 10 and 11. Delete all unwanted edges in one application. -/
theorem exclude_of_laws {V : Type} (cone : ConeLaw V) (del : DeleteLaw V)
    (sel : SelectionLaw V) (proj : ProjectLaw V) (short : ShortLaw) (count : CountLaw)
    (G : SimpleGraph V) (W : Set V) (C : List V) (v : V) (len : 3 ≤ C.length)
    (nd : C.Nodup) (out : v ∉ W) (eq : Entries C = G.neighborSet v ∩ W)
    (cert : Certificate G W C) : ¬HasCliqueMinor (G.induce (insert v W)) 5 := by
  intro minor
  obtain ⟨E,hE,rows⟩ := cone G W C v len nd out eq cert
  obtain ⟨F,pick,hF,inj,inc,tr⟩ := sel G (insert v W) minor
  exact count (short (proj F pick (del E F (hF.trans hE) rows) inj inc tr))

/- Package order and argument order agree with PACKAGES.md. -/
theorem h3_of_laws
    (packing : ∀ (V : Type) [Finite V], PackingLaw V)
    (two : ∀ (V : Type) [Finite V], TwoLaw V)
    (route : ∀ (V : Type) [Finite V], RouteLaw V)
    (fan : ∀ (V : Type) [Finite V], PackingLaw V → RouteLaw V → FanLaw V)
    (splice : ∀ (V : Type) [Finite V], SpliceLaw V)
    (cycle : ∀ (V : Type) [Finite V], RouteLaw V → FanLaw V → SpliceLaw V → CycleLaw V)
    (contract : ∀ (V : Type) [Finite V], ContractLaw V)
    (compress : ∀ (V : Type) [Finite V], CompressLaw V)
    (cover : ∀ (V : Type) [Finite V], RouteLaw V → ContractLaw V → CompressLaw V → CoverLaw V)
    (ends : ∀ (V : Type) [Finite V], ContractLaw V → CompressLaw V → EndsLaw V)
    (witness : ∀ (V : Type) [Finite V], WitnessLaw V)
    (finish : ∀ (V : Type) [Finite V], WitnessLaw V → FinishLaw V)
    (split : ∀ (V : Type) [Finite V], SplitLaw V)
    (force : ∀ (V : Type) [Finite V], ForceLaw V)
    (sort : ∀ (V : Type) [Finite V], TwoLaw V → SplitLaw V → ForceLaw V → SortLaw V)
    (interval : ∀ (V : Type) [Finite V], SplitLaw V → ForceLaw V → IntervalLaw V)
    (ins : ∀ (V : Type) [Finite V], SplitLaw V → SortLaw V → IntervalLaw V → InsertLaw V)
    (five : ∀ (V : Type) [Finite V], TwoLaw V → SplitLaw V → InsertLaw V → FiveLaw V)
    (anchor : ∀ (V : Type) [Finite V], TwoLaw V → AnchorLaw V)
    (extend : ∀ (V : Type) [Finite V], TwoLaw V → ExtendLaw V)
    (fill : ∀ (V : Type) [Finite V], RouteLaw V → FillLaw V)
    (base : ∀ (V : Type) [Finite V], BaseLaw V)
    (cut : ∀ (V : Type) [Finite V], CutLaw V)
    (separate : ∀ (V : Type) [Finite V], CutLaw V → SeparateLaw V)
    (glue : ∀ (V : Type) [Finite V], GlueLaw V)
    (peel : ∀ (V : Type) [Finite V], InsertLaw V → PeelLaw V)
    (restore : ∀ (V : Type) [Finite V], RestoreLaw V)
    (cone : ∀ (V : Type) [Finite V], ConeLaw V)
    (del : ∀ (V : Type) [Finite V], DeleteLaw V)
    (sel : ∀ (V : Type) [Finite V], SelectionLaw V)
    (proj : ∀ (V : Type) [Finite V], ProjectLaw V)
    (six : SixLaw) (short : SixLaw → ShortLaw) (count : CountLaw) : H3 := by
  intro V inst G S v hv hconn hn minor
  let W := S \ {v}
  let N := G.neighborSet v ∩ S
  have sub : N ⊆ W := by
    intro x hx
    exact ⟨hx.2,fun e => (show G.Adj v x from hx.1).ne (Eq.symm e)⟩
  have rob : Robust G W 4 := by
    intro T ht
    have eq : W \ T = S \ insert v T := by
      ext x
      simp [W, and_assoc]
    rw [eq]
    exact hconn T ht
  suffices Model G W N by
    obtain ⟨f,hf,B,hB,hc,hr,hp⟩ := this
    exact ⟨B,hB,hc,fun i => ⟨f i,hr i,(hf i).1⟩,hp⟩
  by_cases small : W.ncard ≤ 4
  · exact model_small rob small sub hn
  by_contra bad
  have cyc := cycle V (route V) (fan V (packing V) (route V)) (splice V)
  have cr := crossing_of_laws (cover V (route V) (contract V) (compress V))
    (ends V (contract V) (compress V)) (finish V (witness V))
  have add := ins V (split V) (sort V (two V) (split V) (force V))
    (interval V (split V) (force V))
  obtain ⟨C,eq,hc⟩ := order_of_laws cyc cr (five V (two V) (split V) add)
    (anchor V (two V)) (extend V (two V)) G W N rob (by omega) sub hn bad
  have rel : Relative G W (Entries C) 4 := eq.symm ▸ relative_of_robust rob sub hn
  have len : 3 ≤ C.length := by
    rw [← entries_length hc.1, eq]
    exact le_trans (by decide : 3 ≤ 4) hn
  have cert := certificate_of_laws (fill V (route V)) (base V) (separate V (cut V))
    (glue V) (peel V add) (restore V) G W C len hc rel
  have out : v ∉ W := fun h => h.2 rfl
  have nb : Entries C = G.neighborSet v ∩ W := by
    rw [eq]
    exact Set.Subset.antisymm (fun _ h => ⟨h.1, sub h⟩) (fun _ h => ⟨h.1,h.2.1⟩)
  apply exclude_of_laws (cone V) (del V) (sel V) (proj V) (short six) count
    G W C v len hc.1 out nb cert
  have eqS : insert v W = S := by rw [show W = S \ {v} from rfl, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
  rwa [eqS]

end HadRoot
end

section
namespace HadRoot.Packing

open SimpleGraph

variable {V : Type} {G H : SimpleGraph V} {W A B X Y : Set V} {k : ℕ}

/-- Every small overlap of two covering sets leaves an edge across the cut. -/
def Cuts (G : SimpleGraph V) (W A B : Set V) (k : ℕ) : Prop :=
  ∀ X Y : Set V, X ∪ Y = W → A ⊆ X → B ⊆ Y → (X ∩ Y).ncard < k →
    ∃ p ∈ X \ Y, ∃ q ∈ Y \ X, G.Adj p q

def Packed (G : SimpleGraph V) (W A B : Set V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V,
    (∀ i, P i ⊆ W ∧ (G.induce (P i)).Connected ∧
      (P i ∩ A).Nonempty ∧ (P i ∩ B).Nonempty) ∧
    ∀ i j, i ≠ j → Disjoint (P i) (P j)

lemma Cuts.flip (h : Cuts G W A B k) : Cuts G W B A k := by
  intro X Y hc hb ha hn
  rw [Set.union_comm] at hc
  rw [Set.inter_comm] at hn
  obtain ⟨p, hp, q, hq, e⟩ := h Y X hc ha hb hn
  exact ⟨q, hq, p, hp, e.symm⟩

lemma Packed.mono (h : Packed H W A B k) (le : H ≤ G) : Packed G W A B k := by
  obtain ⟨P, hp, hd⟩ := h
  refine ⟨P, fun i => ?_, hd⟩
  obtain ⟨hs, hc, he⟩ := hp i
  exact ⟨hs, hc.mono (fun _ _ e => le e), he⟩

lemma walk_side {U : Type} {F : SimpleGraph U} (D : U → Prop)
    (step : ∀ a b, F.Adj a b → D a → D b) {x y : U}
    (w : F.Walk x y) (hx : D x) : D y := by
  induction w with
  | nil => exact hx
  | cons e _ ih => exact ih (step _ _ e hx)

lemma cuts_of_reach
    (h : ∀ T : Set V, T.ncard < k →
      ∃ x y : ↥(W \ T), x.val ∈ A ∧ y.val ∈ B ∧ (G.induce (W \ T)).Reachable x y) :
    Cuts G W A B k := by
  intro X Y hw ha hb hn
  obtain ⟨x, y, hx, hy, ⟨w⟩⟩ := h (X ∩ Y) hn
  by_contra hnone
  have step : ∀ a b : ↥(W \ (X ∩ Y)), (G.induce (W \ (X ∩ Y))).Adj a b →
      a.val ∈ X → b.val ∈ X := by
    intro a b e ax
    by_contra bn
    have by' : b.val ∈ Y := ((hw.symm ▸ b.property.1 : b.val ∈ X ∪ Y)).resolve_left bn
    exact hnone ⟨a.val, ⟨ax, fun ay => a.property.2 ⟨ax, ay⟩⟩, b.val, ⟨by', bn⟩, e⟩
  exact y.property.2 ⟨walk_side (fun a => a.val ∈ X) step w (ha hx), hb hy⟩

variable [Finite V]

/-- Extend a proposed cut on X by putting the entire other side on the target side. -/
lemma Cuts.side (h : Cuts G W A B k) (hw : X ∪ Y = W) (hb : B ⊆ Y)
    {p q : V} (hq : q ∈ Y)
    (drop : ∀ {u v}, G.Adj u v → H.Adj u v ∨ s(u,v) = s(p,q))
    (sep : ¬ ∃ u ∈ X \ Y, ∃ v ∈ Y \ X, H.Adj u v) :
    Cuts H X A (insert p (X ∩ Y)) k := by
  intro L R hl ha ht hn
  have lsub : L ⊆ X := hl ▸ Set.subset_union_left
  have hc : L ∪ (R ∪ Y) = W := by rw [← Set.union_assoc, hl, hw]
  have hs : L ∩ (R ∪ Y) ⊆ L ∩ R := by
    rintro z ⟨zl, zr | zy⟩
    · exact ⟨zl, zr⟩
    · exact ⟨zl, ht (Or.inr ⟨lsub zl, zy⟩)⟩
  obtain ⟨u, ⟨ul, un⟩, v, ⟨vr, vn⟩, e⟩ :=
    h L (R ∪ Y) hc ha (hb.trans Set.subset_union_right)
      (lt_of_le_of_lt (Set.ncard_le_ncard hs) hn)
  have eh : H.Adj u v := by
    rcases drop e with he | he
    · exact he
    rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (un (Or.inl (ht (Set.mem_insert _ _)))).elim
    · exact (un (Or.inr hq)).elim
  refine ⟨u, ⟨ul, fun h' => un (Or.inl h')⟩, v, ⟨?_, vn⟩, eh⟩
  rcases vr with vr | vy
  · exact vr
  have vx : v ∈ X := by
    by_contra vnx
    exact sep ⟨u, ⟨lsub ul, fun uy => un (Or.inr uy)⟩, v, ⟨vy, vnx⟩, eh⟩
  exact ht (Or.inr ⟨vx, vy⟩)

lemma common (G : SimpleGraph V) (ha : A ⊆ W) (hn : k ≤ (A ∩ B).ncard) :
    Packed G W A B k := by
  classical
  let _ := Fintype.ofFinite V
  have hk : Fintype.card (Fin k) ≤ Fintype.card ↥(A ∩ B) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hk
  refine ⟨fun i => {(f i).val}, fun i => ?_, fun i j hij => ?_⟩
  · exact ⟨Set.singleton_subset_iff.mpr (ha (f i).property.1),
      Connected.of_subsingleton,
      ⟨_, rfl, (f i).property.1⟩, ⟨_, rfl, (f i).property.2⟩⟩
  · exact Set.disjoint_singleton.mpr (fun e => hij (f.injective (Subtype.ext e)))

/-- Disjoint sets hitting at most k targets use every target, exactly once. -/
lemma saturate {P : Fin k → Set V} {T : Set V}
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hit : ∀ i, (P i ∩ T).Nonempty) (ht : T.ncard ≤ k) :
    ∃ a : Fin k → V, Function.Injective a ∧ (∀ i, a i ∈ P i ∩ T) ∧
      (∀ x ∈ T, ∃ i, a i = x) ∧ (∀ i x, x ∈ P i → x ∈ T → a i = x) := by
  choose a ha using hit
  have inj : Function.Injective a := by
    intro i j e
    by_contra hij
    exact Set.disjoint_left.mp (hd i j hij) (ha i).1 (e.symm ▸ (ha j).1)
  have hr : Set.range a = T := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (ha i).2
    · rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact ht
  have sur : ∀ x ∈ T, ∃ i, a i = x := fun x hx => show x ∈ Set.range a from hr.symm ▸ hx
  refine ⟨a, inj, ha, sur, ?_⟩
  intro i x hx xt
  obtain ⟨j, rfl⟩ := sur x xt
  by_cases e : i = j
  · exact congrArg a e
  · exact (Set.disjoint_left.mp (hd i j e) hx (ha j).1).elim

/-- Match the two families by fixing the overlap and swapping the two ends
of the deleted edge. -/
lemma join (hw : X ∪ Y = W) {p q : V} (hp : p ∈ X \ Y) (hq : q ∈ Y \ X)
    (e : G.Adj p q) (hn : (X ∩ Y).ncard < k)
    (left : Packed G X A (insert p (X ∩ Y)) k)
    (right : Packed G Y B (insert q (X ∩ Y)) k) :
    Packed G W A B k := by
  classical
  obtain ⟨P, hP, dP⟩ := left
  obtain ⟨Q, hQ, dQ⟩ := right
  obtain ⟨a, ia, ha, -, ua⟩ := saturate dP (fun i => (hP i).2.2.2)
    ((Set.ncard_insert_le _ _).trans hn)
  obtain ⟨b, -, hb, sb, ub⟩ := saturate dQ (fun i => (hQ i).2.2.2)
    ((Set.ncard_insert_le _ _).trans hn)
  let f := Equiv.swap p q
  have fixT : ∀ x ∈ X ∩ Y, f x = x := by
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun eq => hp.2 (eq ▸ hx.2))
      (fun eq => hq.2 (eq ▸ hx.1))
  have pick : ∀ i, ∃ j, b j = f (a i) := by
    intro i
    apply sb
    rcases (ha i).2 with eq | ht
    · rw [eq, show f p = q from Equiv.swap_apply_left _ _]
      exact Set.mem_insert _ _
    · rw [fixT _ ht]
      exact Or.inr ht
  choose r hr using pick
  have ir : Function.Injective r := by
    intro i j eq
    apply ia
    apply f.injective
    rw [← hr, ← hr, eq]
  have cross : ∀ i j, i ≠ j → Disjoint (P i) (Q (r j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht : x ∈ X ∩ Y := ⟨(hP i).1 hx, (hQ (r j)).1 hy⟩
    apply hij
    apply ia
    apply f.injective
    rw [ua i x hx (Or.inr ht), fixT _ ht, ← hr, ub _ x hy (Or.inr ht)]
  refine ⟨fun i => P i ∪ Q (r i), fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨ps, pc, ⟨x, xp, xa⟩, -⟩ := hP i
    obtain ⟨qs, qc, ⟨y, yq, yb⟩, -⟩ := hQ (r i)
    refine ⟨(Set.union_subset_union ps qs).trans hw.subset, ?_,
      ⟨x, Or.inl xp, xa⟩, ⟨y, Or.inr yq, yb⟩⟩
    have ap := (ha i).1
    have bq := (hb (r i)).1
    rw [hr] at bq
    rcases (ha i).2 with eq | ht
    · rw [eq] at ap bq
      rw [show f p = q from Equiv.swap_apply_left _ _] at bq
      exact connected_induce_union pc.preconnected qc.preconnected ap bq e
    · rw [fixT _ ht] at bq
      exact induce_union_connected pc.preconnected qc.preconnected ⟨_, ap, bq⟩
  · exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨dP i j hij, cross i j hij⟩,
       Set.disjoint_union_right.mpr ⟨(cross j i hij.symm).symm, dQ _ _ (ir.ne hij)⟩⟩

lemma pack_cuts (G : SimpleGraph V) (W A B : Set V) (k : ℕ)
    (ha : A ⊆ W) (hb : B ⊆ W) (h : Cuts G W A B k) : Packed G W A B k := by
  by_cases hcommon : k ≤ (A ∩ B).ncard
  · exact common G ha hcommon
  have cov : A ∪ (B ∪ (W \ A)) = W := by
    apply Set.Subset.antisymm (Set.union_subset ha (Set.union_subset hb Set.sdiff_subset))
    intro x hx
    by_cases ax : x ∈ A
    · exact Or.inl ax
    · exact Or.inr (Or.inr ⟨hx, ax⟩)
  have sub : A ∩ (B ∪ (W \ A)) ⊆ A ∩ B := by
    rintro x ⟨ax, bx | wx⟩
    · exact ⟨ax, bx⟩
    · exact (wx.2 ax).elim
  obtain ⟨u, -, v, -, uv⟩ := h A _ cov Set.Subset.rfl Set.subset_union_left
    (lt_of_le_of_lt (Set.ncard_le_ncard sub) (lt_of_not_ge hcommon))
  let H := G.deleteEdges {s(u,v)}
  have le : H ≤ G := G.deleteEdges_le _
  have dec : H.edgeSet.ncard < G.edgeSet.ncard := by
    refine Set.ncard_lt_ncard ⟨?_, ?_⟩
    · change (G.deleteEdges _).edgeSet ⊆ _
      rw [edgeSet_deleteEdges]
      exact Set.sdiff_subset
    · intro rev
      have bad : H.Adj u v := rev (show s(u,v) ∈ G.edgeSet from uv)
      exact (deleteEdges_adj.mp bad).2 rfl
  by_cases hh : Cuts H W A B k
  · exact (pack_cuts H W A B k ha hb hh).mono le
  unfold Cuts at hh
  push Not at hh
  obtain ⟨X, Y, hw, ax, by', hn, sep⟩ := hh
  obtain ⟨p, hp, q, hq, pq⟩ := h X Y hw ax by' hn
  have eq : s(p,q) = s(u,v) := by
    by_contra ne
    exact sep p hp q hq (deleteEdges_adj.mpr ⟨pq, ne⟩)
  have drop : ∀ {x y}, G.Adj x y → H.Adj x y ∨ s(x,y) = s(p,q) := by
    intro x y xy
    rw [eq]
    exact or_iff_not_imp_right.mpr fun ne => deleteEdges_adj.mpr ⟨xy, ne⟩
  have lc := h.side hw by' hq.1 drop (by
    rintro ⟨x, hx, y, hy, xy⟩
    exact sep x hx y hy xy)
  have rc := h.flip.side ((Set.union_comm Y X).trans hw) ax hp.1
    (H := H) (p := q) (by
      intro x y xy
      rw [Sym2.eq_swap (a := q) (b := p)]
      exact drop xy) (by
        rintro ⟨x, hx, y, hy, xy⟩
        exact sep y hy x hx xy.symm)
  rw [Set.inter_comm Y X] at rc
  have sx : insert p (X ∩ Y) ⊆ X := Set.insert_subset hp.1 Set.inter_subset_left
  have sy : insert q (X ∩ Y) ⊆ Y := Set.insert_subset hq.1 Set.inter_subset_right
  exact join hw hp hq pq hn (Packed.mono (pack_cuts H X A _ k ax sx lc) le)
    (Packed.mono (pack_cuts H Y B _ k by' sy rc) le)
termination_by G.edgeSet.ncard
decreasing_by all_goals exact dec

theorem packing (V : Type) [Finite V] : PackingLaw V := by
  intro G W A B k _ ha hb h
  exact pack_cuts G W A B k ha hb (cuts_of_reach h)

lemma survives {x z : V} (hx : x ∈ W) (hz : z ∈ W) (hne : x ≠ z)
    {T : Set V} (ht : T.ncard < 2) : ∃ y : ↥(W \ T), y.val ∈ ({x,z} : Set V) := by
  by_cases xt : x ∈ T
  · have zn : z ∉ T := by
      intro zt
      have sub : ({x,z} : Set V) ⊆ T := Set.insert_subset xt (Set.singleton_subset_iff.mpr zt)
      exact (Set.ncard_le_ncard sub).not_gt ((Set.ncard_pair hne).symm ▸ ht)
    exact ⟨⟨z, hz, zn⟩, Or.inr rfl⟩
  · exact ⟨⟨x, hx, xt⟩, Or.inl rfl⟩

omit [Finite V] in
lemma pair_order {P Q : Set V} {x z : V} (hd : Disjoint P Q)
    (hp : (P ∩ {x,z}).Nonempty) (hq : (Q ∩ {x,z}).Nonempty) :
    (x ∈ P ∧ z ∈ Q) ∨ (z ∈ P ∧ x ∈ Q) := by
  obtain ⟨a, ap, ha⟩ := hp
  obtain ⟨b, bq, hb⟩ := hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (Set.disjoint_left.mp hd ap bq).elim
  · exact Or.inl ⟨ap, bq⟩
  · exact Or.inr ⟨ap, bq⟩
  · exact (Set.disjoint_left.mp hd ap bq).elim

theorem two (V : Type) [Finite V] : TwoLaw V := by
  intro G W robust x z u v four
  obtain ⟨nd, hx, hz, hu, hv⟩ := four
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  have hA : ({x,z} : Set V) ⊆ W := Set.insert_subset hx (Set.singleton_subset_iff.mpr hz)
  have hB : ({u,v} : Set V) ⊆ W := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  obtain ⟨P, hp, hd⟩ := packing V G W _ _ 2 (by decide) hA hB (by
    intro T ht
    obtain ⟨a, ha⟩ := survives hx hz nd.1.1 ht
    obtain ⟨b, hb⟩ := survives hu hv nd.2.2.1 ht
    exact ⟨a, b, ha, hb, robust T ht a b⟩)
  have d := hd 0 1 (by decide)
  obtain ⟨s, c, a, b⟩ := hp 0
  obtain ⟨t, f, a', b'⟩ := hp 1
  rcases pair_order d a a' with ⟨x0, z1⟩ | ⟨z0, x1⟩ <;>
    rcases pair_order d b b' with ⟨u0, v1⟩ | ⟨v0, u1⟩
  · exact Or.inl ⟨_, _, s, t, c, f, d, x0, u0, z1, v1⟩
  · exact Or.inr ⟨_, _, s, t, c, f, d, x0, v0, z1, u1⟩
  · exact Or.inr ⟨_, _, t, s, f, c, d.symm, x1, v1, z0, u0⟩
  · exact Or.inl ⟨_, _, t, s, f, c, d.symm, x1, u1, z0, v0⟩

end HadRoot.Packing
end

section
namespace HadRoot.Route

open SimpleGraph

variable {V : Type} {G J : SimpleGraph V} {P : Set V} {C : List V}

private theorem liftPath {a b : V} (ha : a ∈ P) (hb : b ∈ P)
    (h : (G.induce P).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
    ∃ p : G.Walk a b, p.support.Nodup ∧ Entries p.support ⊆ P := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  let f : G.induce P →g G := ⟨Subtype.val, fun {_ _} e => e⟩
  refine ⟨p.map f, ?_, ?_⟩
  · rw [Walk.support_map]
    exact hp.support_nodup.map (show Function.Injective f from Subtype.val_injective)
  · intro x hx
    change x ∈ (p.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property

private theorem ends {a b : V} (hne : a ≠ b) (p : G.Walk a b) :
    ∃ I, p.support = a :: (I ++ [b]) := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ q => exact ⟨q.support.dropLast, congrArg (List.cons _) q.dropLast_support_concat.symm⟩

theorem route (V : Type) [Finite V] : RouteLaw V := by
  intro G W a b hne
  constructor
  · rintro ⟨L,⟨I,rfl⟩,_,sub,hc⟩
    refine ⟨Entries (a :: (I ++ [b])), sub, ?_, by simp [Entries], by simp [Entries]⟩
    have h := (Walk.ofSupport _ (List.cons_ne_nil _ _) hc).connected_induce_support
    rw [Walk.support_ofSupport] at h
    exact h
  · rintro ⟨A,sub,con,ha,hb⟩
    obtain ⟨p,nd,inc⟩ := liftPath ha hb (con.preconnected ⟨a,ha⟩ ⟨b,hb⟩)
    exact ⟨p.support, ends hne p, nd, inc.trans sub, p.isChain_adj_support⟩

section Positions

variable [DecidableEq V] {a b c d : V}

private theorem indices (nd : C.Nodup) (s : [a,b,c,d].Sublist C) :
    C.idxOf a < C.idxOf b ∧ C.idxOf b < C.idxOf c ∧ C.idxOf c < C.idxOf d ∧
    C.idxOf d < C.length := by
  have h : C.Pairwise (fun x y => C.idxOf x < C.idxOf y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rwa [nd.idxOf_getElem, nd.idxOf_getElem]
  have p := h.sublist s
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at p
  exact ⟨p.1.1, p.2.1.1, p.2.2.1, List.idxOf_lt_length_of_mem (s.subset (by simp))⟩

private theorem ordered (ab : C.idxOf a < C.idxOf b) (bc : C.idxOf b < C.idxOf c)
    (cd : C.idxOf c < C.idxOf d) (dl : C.idxOf d < C.length) :
    [a,b,c,d].Sublist C := by
  have cl := cd.trans dl
  have bl := bc.trans cl
  have al := ab.trans bl
  have p : [⟨C.idxOf a,al⟩, ⟨C.idxOf b,bl⟩, ⟨C.idxOf c,cl⟩, ⟨C.idxOf d,dl⟩].Pairwise
      (fun i j : Fin C.length => i < j) := by
    simp [List.pairwise_cons, ab, bc, cd, ab.trans bc, bc.trans cd, ab.trans (bc.trans cd)]
  simpa [List.getElem_idxOf] using List.map_getElem_sublist (l := C) p

private theorem rimPositions (nd : C.Nodup) (h : Rim C s(a,b)) :
    C.idxOf a < C.length ∧ C.idxOf b < C.length ∧
    (C.idxOf a + 1 = C.idxOf b ∨ C.idxOf b + 1 = C.idxOf a ∨
     (C.idxOf a = 0 ∧ C.idxOf b + 1 = C.length) ∨
     (C.idxOf b = 0 ∧ C.idxOf a + 1 = C.length)) := by
  obtain ⟨x,y,eq,hr⟩ := h
  have hxy : C.idxOf x < C.length ∧ C.idxOf y < C.length ∧
      (C.idxOf x + 1 = C.idxOf y ∨ (C.idxOf y = 0 ∧ C.idxOf x + 1 = C.length)) := by
    rcases hr with ⟨L,R,rfl⟩ | ⟨L,rfl⟩
    · have hx : x ∉ L := fun h => nd.disjoint h (by simp)
      have hy : y ∉ L := fun h => nd.disjoint h (by simp)
      have ne : x ≠ y := by
        have h := (List.nodup_append'.mp nd).2.1
        exact fun e => (List.nodup_cons.mp h).1 (by simp [e])
      refine ⟨List.idxOf_lt_length_of_mem (by simp), List.idxOf_lt_length_of_mem (by simp),
        Or.inl ?_⟩
      rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy,
        List.idxOf_cons_self, List.idxOf_cons_ne _ ne, List.idxOf_cons_self]
    · have hx : x ∉ L := fun h => (List.nodup_cons.mp nd).2.disjoint h (by simp)
      have ne : y ≠ x := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      refine ⟨List.idxOf_lt_length_of_mem (by simp), List.idxOf_lt_length_of_mem (by simp),
        Or.inr ⟨List.idxOf_cons_self, ?_⟩⟩
      rw [List.idxOf_cons_ne _ ne, List.idxOf_append_of_notMem hx,
        List.idxOf_cons_self]
      simp [List.length_append]
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem rimInside (nd : C.Nodup) (h : Rim C s(a,c))
    (hd : C.idxOf d < C.length) (cb : c ≠ b) (cd : c ≠ d)
    (ha : C.idxOf b < C.idxOf a ∧ C.idxOf a < C.idxOf d) :
    C.idxOf b < C.idxOf c ∧ C.idxOf c < C.idxOf d := by
  obtain ⟨_,hc,step⟩ := rimPositions nd h
  have inj {y : V} : C.idxOf c = C.idxOf y ↔ c = y := List.idxOf_inj (List.idxOf_lt_length_iff.mp hc)
  have h₁ := mt (inj (y := b)).mp cb
  have h₂ := mt (inj (y := d)).mp cd
  omega

/-- An augmented connected set avoiding two marked vertices can meet both
open arcs only if an original connected subset already meets both. -/
private theorem recover (nd : C.Nodup)
    (add : ∀ x y, J.Adj x y → G.Adj x y ∨ Rim C s(x,y))
    (con : (J.induce P).Connected) (nb : b ∉ P) (nd' : d ∉ P)
    (dl : C.idxOf d < C.length)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (xin : C.idxOf b < C.idxOf x ∧ C.idxOf x < C.idxOf d)
    (yl : C.idxOf y < C.length) (yout : C.idxOf y < C.idxOf b ∨ C.idxOf d < C.idxOf y) :
    ∃ S ⊆ P, (G.induce S).Connected ∧ ∃ u ∈ S, ∃ v ∈ S,
      (C.idxOf b < C.idxOf u ∧ C.idxOf u < C.idxOf d) ∧
      C.idxOf v < C.length ∧ (C.idxOf v < C.idxOf b ∨ C.idxOf d < C.idxOf v) := by
  by_contra bad
  let inside (v : V) := C.idxOf b < C.idxOf v ∧ C.idxOf v < C.idxOf d
  let good (v : ↥P) := ∃ u : ↥P, inside u.val ∧ (G.induce P).Reachable u v
  have listed (v : ↥P) (gv : good v) (vl : C.idxOf v.val < C.length) : inside v.val := by
    obtain ⟨u,hu,hr⟩ := gv
    by_contra hv
    have vb : v.val ≠ b := fun e => nb (e ▸ v.property)
    have vd : v.val ≠ d := fun e => nd' (e ▸ v.property)
    have ib : C.idxOf v.val ≠ C.idxOf b :=
      mt (List.idxOf_inj (List.idxOf_lt_length_iff.mp vl)).mp vb
    have id' : C.idxOf v.val ≠ C.idxOf d :=
      mt (List.idxOf_inj (List.idxOf_lt_length_iff.mp vl)).mp vd
    obtain ⟨p,_,sub⟩ := liftPath u.property v.property hr
    apply bad
    refine ⟨Entries p.support, sub, p.connected_induce_support, u.val, p.start_mem_support,
      v.val, p.end_mem_support, hu, vl, ?_⟩
    unfold inside at hv
    omega
  have spread (v : ↥P) (h : (J.induce P).Reachable ⟨x,hx⟩ v) : good v := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨⟨x,hx⟩, xin, .rfl⟩
    | @tail u v _ e ih =>
      rcases add u.val v.val e with edge | rim
      · obtain ⟨t,ht,hr⟩ := ih
        exact ⟨t, ht, hr.trans (Adj.reachable (G := G.induce P) edge)⟩
      · have hu := listed u ih (rimPositions nd rim).1
        exact ⟨v, rimInside nd rim dl (fun e => nb (e ▸ v.property))
          (fun e => nd' (e ▸ v.property)) hu, .rfl⟩
  have h : inside y := listed ⟨y,hy⟩ (spread _ (con.preconnected _ _)) yl
  unfold inside at h
  omega

private theorem preserve {W : Set V} (hc : Crossless G W C)
    (add : ∀ x y, J.Adj x y → G.Adj x y ∨ Rim C s(x,y)) : Crossless J W C := by
  refine ⟨hc.1, hc.2.1, ?_⟩
  rintro a b c d s ⟨P,Q,pp,qq,pc,qc,dis,ha,hc',hb,hd⟩
  obtain ⟨ab,bc,cd,dl⟩ := indices hc.1 s
  have bl := bc.trans (cd.trans dl)
  have avoid : ∀ ⦃z⦄, z ∈ Q → z ∉ P := Set.disjoint_left.mp dis.symm
  obtain ⟨S,sp,sc,u,hu,v,hv,⟨bu,ud⟩,vl,out⟩ :=
    recover hc.1 add pc (avoid hb) (avoid hd) dl hc' ha ⟨bc,cd⟩ (ab.trans bl) (.inl ab)
  have sq : Disjoint S Q := dis.mono_left sp
  have sw := sp.trans pp
  -- With the first set now connected in G, recover the second one.
  have finish {i j x y : V} (hi : i ∈ S) (hj : j ∈ S) (hx : x ∈ Q) (hy : y ∈ Q)
      (jl : C.idxOf j < C.length) (xi : C.idxOf i < C.idxOf x ∧ C.idxOf x < C.idxOf j)
      (yl : C.idxOf y < C.length) (yo : C.idxOf y < C.idxOf i ∨ C.idxOf j < C.idxOf y) :
      False := by
    obtain ⟨T,tq,tc,r,hr,t,ht,⟨ir,rj⟩,tl,to'⟩ :=
      recover hc.1 add qc (Set.disjoint_left.mp sq hi) (Set.disjoint_left.mp sq hj)
        jl hx hy xi yl yo
    have st := sq.mono_right tq
    rcases to' with ti | jt
    · exact hc.2.2 t i r j (ordered ti ir rj jl)
        ⟨T,S,tq.trans qq,sw,tc,sc,st.symm,ht,hr,hi,hj⟩
    · exact hc.2.2 i r j t (ordered ir rj jt tl)
        ⟨S,T,sw,tq.trans qq,sc,tc,st,hi,hj,hr,ht⟩
  rcases out with vb | dv
  · exact finish hv hu hb hd (ud.trans dl) ⟨vb,bu⟩ dl (.inr ud)
  · exact finish hu hv hd hb vl ⟨ud,dv⟩ bl (.inl bu)

end Positions

theorem fill (V : Type) [Finite V] (_route : RouteLaw V) : FillLaw V := by
  classical
  intro G W C len hc rel
  let J := G ⊔ fromEdgeSet {e | Rim C e}
  have le : G ≤ J := le_sup_left
  have add (x y : V) (h : J.Adj x y) : G.Adj x y ∨ Rim C s(x,y) := by
    rcases (sup_adj _ _ _ _).mp h with h | h
    · exact .inl h
    · change Rim C s(x,y) ∧ x ≠ y at h
      exact .inr h.1
  refine ⟨J, ?_, ⟨len,hc.1,hc.2.1,?_⟩, preserve hc add, ?_⟩
  · rintro _ ⟨x,hx,y,hy,e,rfl⟩
    exact ⟨x,hx,y,hy,le e,rfl⟩
  · rintro e h
    obtain ⟨x,y,rfl,adj⟩ := h
    change G.Adj x y ∨ (Rim C s(x,y) ∧ x ≠ y)
    have hr : Rim C s(x,y) := ⟨x,y,rfl,adj⟩
    refine .inr ⟨hr, ?_⟩
    intro eq
    subst y
    have := rimPositions hc.1 hr
    omega
  · intro T ht x
    obtain ⟨y,hy,reach⟩ := rel T ht x
    have inc : G.induce (W \ T) ≤ J.induce (W \ T) := fun _ _ e => le e
    exact ⟨y,hy,reach.mono inc⟩

end HadRoot.Route
end

section
namespace HadRoot.Fan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W A : Set V} {r : V}

theorem chainReach {Z : Set V} (x y : Z) {L : List V}
    (hc : (x.val :: L).IsChain G.Adj) (hs : Entries (x.val :: L) ⊆ Z)
    (hy : y.val ∈ x.val :: L) : (G.induce Z).Reachable x y := by
  induction L generalizing x with
  | nil =>
    have he : y = x := Subtype.ext (List.mem_singleton.mp hy)
    subst y; exact Reachable.refl x
  | cons z L ih =>
    rcases List.mem_cons.mp hy with he | hy
    · have he' : y = x := Subtype.ext he
      subst y; exact Reachable.refl x
    obtain ⟨hxz, hc'⟩ := List.isChain_cons_cons.mp hc
    have hs' : Entries (z :: L) ⊆ Z := fun _ h => hs (List.mem_cons_of_mem _ h)
    let u : Z := ⟨z, hs' List.mem_cons_self⟩
    have ha : (G.induce Z).Adj x u := hxz
    exact ha.reachable.trans (ih u hc' hs' hy)

/-- Follow a simple route after its first step, in a set which may omit the start. -/
theorem firstStep (route : RouteLaw V) {U Z : Set V} {y : V}
    (hc : (G.induce U).Preconnected) (hr : r ∈ U) (hy : y ∈ U)
    (hne : r ≠ y) (hZ : ∀ v ∈ U, v ≠ r → v ∈ Z) :
    ∃ x : Z, G.Adj r x.val ∧
      (G.induce Z).Reachable x ⟨y, hZ y hy hne.symm⟩ := by
  letI : Nonempty U := ⟨⟨r, hr⟩⟩
  obtain ⟨P, ⟨I, rfl⟩, hn, hs, hp⟩ := (route G U r y hne).mpr
    ⟨U, Set.Subset.rfl, ⟨hc⟩, hr, hy⟩
  have hz : Entries (I ++ [y]) ⊆ Z := by
    intro v hv
    refine hZ v (hs (List.mem_cons_of_mem _ hv)) ?_
    rintro rfl
    exact (List.nodup_cons.mp hn).1 hv
  have hm : y ∈ I ++ [y] := by simp
  generalize I ++ [y] = L at hz hp hm
  cases L with
  | nil => simp at hm
  | cons x L =>
    obtain ⟨ha, hc'⟩ := List.isChain_cons_cons.mp hp
    exact ⟨⟨x, hz List.mem_cons_self⟩, ha, chainReach _ _ hc' hz hm⟩

theorem firstHit (L : List V) (h : ∃ y ∈ L, y ∈ A) :
    ∃ t I, t ∈ A ∧ (I ++ [t] : List V).IsPrefix L ∧ ∀ v ∈ I, v ∉ A := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : x ∈ A
    · exact ⟨x, [], hx, ⟨L, rfl⟩, by simp⟩
    obtain ⟨y, hy, ha⟩ := h
    have hy' := (List.mem_cons.mp hy).resolve_left (fun e => hx (e ▸ ha))
    obtain ⟨t, I, ht, hp, hi⟩ := ih ⟨y, hy', ha⟩
    refine ⟨t, x :: I, ht, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    exact hi v hv

theorem branch (route : RouteLaw V) (hr : r ∈ W) (hra : r ∉ A)
    {B : Set V} (hB : B ⊆ W \ {r}) (hc : (G.induce B).Connected)
    (hx : (B ∩ G.neighborSet r).Nonempty) (hy : (B ∩ A).Nonempty) :
    ∃ t P, (t ∈ A ∧ Route G W r t P ∧ Entries P ∩ A = {t}) ∧
      t ∈ B ∧ r ∈ Entries P ∧ Entries P ⊆ insert r B := by
  obtain ⟨x, hxb, hadj⟩ := hx
  obtain ⟨y, hyb, hya⟩ := hy
  have path : ∃ L : List V, y ∈ x :: L ∧ (x :: L).Nodup ∧
      Entries (x :: L) ⊆ B ∧ (x :: L).IsChain G.Adj := by
    by_cases he : x = y
    · subst y
      exact ⟨[], by simp, by simp, by simpa [Entries] using hxb, by simp⟩
    obtain ⟨P, ⟨I, rfl⟩, hn, hs, hp⟩ := (route G B x y he).mpr
      ⟨B, Set.Subset.rfl, hc, hxb, hyb⟩
    exact ⟨I ++ [y], by simp, hn, hs, hp⟩
  obtain ⟨L, hym, hn, hs, hp⟩ := path
  obtain ⟨t, I, ht, hpre, hi⟩ := firstHit (A := A) (x :: L) ⟨y, hym, hya⟩
  have hsub : Entries (I ++ [t]) ⊆ B := fun _ hv => hs (hpre.subset hv)
  have htB : t ∈ B := hsub (by simp [Entries])
  have hfull : (r :: x :: L).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hadj, hp⟩
  refine ⟨t, r :: (I ++ [t]), ⟨ht, ⟨⟨I, rfl⟩, ?_, ?_, ?_⟩, ?_⟩,
    htB, List.mem_cons_self, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => (hB (hsub h)).2 rfl, hn.sublist hpre.sublist⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hr
    exact (hB (hsub hv)).1
  · obtain ⟨rest, heq⟩ := hpre
    have hcut : ((r :: (I ++ [t])) ++ rest).IsChain G.Adj := by
      rw [List.cons_append, heq]
      exact hfull
    exact (List.isChain_append.mp hcut).1
  · ext v
    constructor
    · rintro ⟨hv, ha⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hra ha).elim
      exact List.mem_singleton.mp <| (List.mem_append.mp hv).resolve_left (fun h => hi v h ha)
    · rintro (rfl : v = t)
      exact ⟨by simp [Entries], ht⟩
  · intro v hv
    exact (List.mem_cons.mp hv).imp_right (fun h => hsub h)

theorem fan (V : Type) [Finite V] (packing : PackingLaw V) (route : RouteLaw V) :
    FanLaw V := by
  intro G W A r robust _ hA hr hra
  let N := G.neighborSet r ∩ (W \ {r})
  have hA' : A ⊆ W \ {r} := by
    intro x hx
    exact ⟨hA hx, fun e => hra ((show x = r from e) ▸ hx)⟩
  have paths : ∀ T : Set V, T.ncard < min 4 A.ncard →
      ∃ x y : ↥((W \ {r}) \ T), x.val ∈ N ∧ y.val ∈ A ∧
        (G.induce ((W \ {r}) \ T)).Reachable x y := by
    intro T hT
    obtain ⟨y, hy, hyt⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
      (show T.ncard < A.ncard by omega)
    have hc := robust (T \ {r}) ((Set.ncard_le_ncard Set.sdiff_subset).trans_lt
      (show T.ncard < 4 by omega))
    have hy' : y ∈ W \ (T \ {r}) := ⟨hA hy, fun h => hyt h.1⟩
    have hr' : r ∈ W \ (T \ {r}) := ⟨hr, fun h => h.2 rfl⟩
    have hZ : ∀ v ∈ W \ (T \ {r}), v ≠ r → v ∈ (W \ {r}) \ T :=
      fun _ h ne => ⟨⟨h.1, ne⟩, fun ht => h.2 ⟨ht, ne⟩⟩
    have ne : r ≠ y := fun e => hra (e.symm ▸ hy)
    obtain ⟨x, hx, hp⟩ := firstStep route hc hr' hy' ne hZ
    exact ⟨x, ⟨y, hZ y hy' ne.symm⟩, ⟨hx, x.property.1⟩, hy, hp⟩
  obtain ⟨B, hb, hd⟩ := packing G (W \ {r}) N A _ (min_le_left _ _)
    Set.inter_subset_right hA' paths
  have build := fun i => branch route hr hra (hb i).1 (hb i).2.1
    ((hb i).2.2.1.mono (Set.inter_subset_inter_right _ Set.inter_subset_left)) (hb i).2.2.2
  choose t P h using build
  refine ⟨t, P, ?_, fun i => (h i).1, ?_⟩
  · intro i j he
    by_contra ne
    exact Set.disjoint_left.mp (hd i j ne) (h i).2.1 (he.symm ▸ (h j).2.1)
  · intro i j ne
    ext v
    constructor
    · rintro ⟨hi, hj⟩
      by_contra hv
      exact Set.disjoint_left.mp (hd i j ne)
        ((Set.mem_insert_iff.mp ((h i).2.2.2 hi)).resolve_left hv)
        ((Set.mem_insert_iff.mp ((h j).2.2.2 hj)).resolve_left hv)
    · rintro (rfl : v = r)
      exact ⟨(h i).2.2.1, (h j).2.2.1⟩

theorem neighbor [Finite V] (route : RouteLaw V) (robust : Robust G W 4)
    (hw : 5 ≤ W.ncard) (hr : r ∈ W) (T : Set V) (ht : T.ncard < 4) (hrt : r ∉ T) :
    ∃ x ∈ W, x ∉ T ∧ G.Adj r x := by
  have hlt : (insert r T).ncard < W.ncard :=
    (Set.ncard_insert_le r T).trans_lt (by omega)
  obtain ⟨y, hy, hyt⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard hlt
  have hy' : y ∈ W \ T := ⟨hy, fun h => hyt (Set.mem_insert_of_mem _ h)⟩
  have hne : r ≠ y := fun e => hyt (Set.mem_insert_iff.mpr (.inl e.symm))
  obtain ⟨x, hx, _⟩ := firstStep route (robust T ht) ⟨hr, hrt⟩ hy' hne
    (Z := W \ T) (fun _ h _ => h)
  exact ⟨x.val, x.property.1, x.property.2, hx⟩

theorem closeRoute {x y : V} {P : List V} (hr : r ∈ W)
    (hx : G.Adj r x) (hy : G.Adj r y) (hp : Route G (W \ {r}) x y P) :
    Circuit G W (r :: P) := by
  obtain ⟨⟨I, rfl⟩, hn, hs, hc⟩ := hp
  refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => (hs h).2 rfl, hn⟩, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hr
    exact (hs hv).1
  · rintro _ ⟨a, b, rfl, hab⟩
    change G.Adj a b
    rcases hab with ⟨l, u, he⟩ | ⟨l, he⟩
    · have hfull := List.isChain_cons_cons.mpr ⟨hx, hc⟩
      exact List.isChain_iff_forall_rel_of_append_cons_cons.mp hfull he
    · obtain ⟨rfl, he'⟩ := List.cons.inj he
      have hya : y = a := (List.append_singleton_inj.mp
        (show (x :: I) ++ [y] = l ++ [a] from he')).2
      subst a
      exact hy.symm

theorem initialCircuit [Finite V] (route : RouteLaw V) (robust : Robust G W 4)
    (hw : 5 ≤ W.ncard) : ∃ C, Circuit G W C := by
  obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite W)).mp (show 0 < W.ncard by omega)
  obtain ⟨x, hx, _, hxr⟩ := neighbor route robust hw hr ∅ (by simp) (by simp)
  obtain ⟨y, hy, hyx, hyr⟩ := neighbor route robust hw hr {x} (by simp) hxr.ne
  have hx' : x ∈ W \ {r} := ⟨hx, hxr.ne.symm⟩
  letI : Nonempty ↥(W \ {r}) := ⟨⟨x, hx'⟩⟩
  have hy' : y ∈ W \ {r} := ⟨hy, hyr.ne.symm⟩
  obtain ⟨P, hp⟩ := (route G (W \ {r}) x y (Ne.symm hyx)).mpr
    ⟨W \ {r}, Set.Subset.rfl, ⟨robust {r} (by simp)⟩, hx', hy'⟩
  exact ⟨_, closeRoute hr hxr hyr hp⟩

theorem cycle (V : Type) [Finite V] (route : RouteLaw V) (fans : FanLaw V)
    (splice : SpliceLaw V) : CycleLaw V := by
  intro G W T robust hw hT ht
  suffices ∀ S : Set V, S ⊆ W → S.ncard ≤ 4 →
      ∃ C, Circuit G W C ∧ S ⊆ Entries C from this T hT ht.le
  intro S
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    intro _ _
    obtain ⟨C, hc⟩ := initialCircuit route robust hw
    exact ⟨C, hc, Set.empty_subset _⟩
  | @insert r S hrs _ ih =>
    intro hsw hs
    rw [Set.ncard_insert_of_notMem hrs] at hs
    obtain ⟨C, hc, hsc⟩ := ih ((Set.subset_insert r S).trans hsw) (by omega)
    by_cases hrc : r ∈ Entries C
    · exact ⟨C, hc, Set.insert_subset hrc hsc⟩
    have hr := hsw (Set.mem_insert r S)
    obtain ⟨t, P, hi, hp, hd⟩ := fans G W (Entries C) r robust hw hc.2.2.1 hr hrc
    exact splice G W S C r hc hsc (by omega) hr hrc t P hi hp hd

end HadRoot.Fan
end

section
namespace HadRoot.Splice

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W T A : Set V} {C : List V}

private theorem firstEnd (L : List V) (A : Set V) :
    Disjoint (Entries L) A ∨
      ∃ P y R, L = P ++ y :: R ∧ y ∈ A ∧ Disjoint (Entries P) A := by
  induction L with
  | nil => left; simp [Entries]
  | cons z L ih =>
    by_cases hz : z ∈ A
    · exact Or.inr ⟨[], z, L, rfl, hz, by simp [Entries]⟩
    have step (B : List V) (h : Disjoint (Entries B) A) :
        Disjoint (Entries (z :: B)) A := by
      apply Set.disjoint_left.mpr
      intro v hv ha
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz ha
      · exact Set.disjoint_left.mp h hv ha
    rcases ih with h | ⟨P, y, R, he, hy, hp⟩
    · exact Or.inl (step L h)
    · exact Or.inr ⟨z :: P, y, R, by rw [he]; rfl, hy, step P hp⟩

private theorem entriesCard [Finite V] (h : C.Nodup) :
    (Entries C).ncard = C.length := by
  induction C with
  | nil => simp [Entries]
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    have he : Entries (a :: L) = insert a (Entries L) := by ext; simp [Entries]
    rw [he, Set.ncard_insert_of_notMem (show a ∉ Entries L from ha), ih hl, List.length_cons]

-- L is the unexamined arc, U the part already passed. A blocked gap
-- consumes at least one target and removes just one endpoint from L.
private theorem scan [Finite V] (hc : C.Nodup) (ha : A ⊆ Entries C)
    (hs : 2 ≤ A.ncard) (n : ℕ) :
    ∀ (a : V) (L U : List V), L.length = n → C.IsRotated (a :: (L ++ U)) →
    a ∈ A → (U = [] ∨ ∃ b R, U = b :: R ∧ b ∈ A) →
    (Entries L ∩ T).ncard ≤ (Entries L ∩ A).ncard →
    ∃ x ∈ A, ∃ y ∈ A, ∃ M R, C.IsRotated (x :: (M ++ y :: R)) ∧ Disjoint (Entries M) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a L U hn rot ax hu count
    rcases firstEnd L A with none | ⟨P, y, R, rfl, hy, hp⟩
    · rw [Set.disjoint_iff_inter_eq_empty.mp none, Set.ncard_empty] at count
      have free : Disjoint (Entries L) T :=
        Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero).mp (Nat.eq_zero_of_le_zero count))
      rcases hu with rfl | ⟨b, R, rfl, hb⟩
      · have small : A ⊆ {a} := by
          intro z hz
          have hmem : z ∈ a :: (L ++ []) := rot.mem_iff.mp (ha hz)
          simp only [List.append_nil, List.mem_cons] at hmem
          exact hmem.resolve_right (fun h => Set.disjoint_left.mp none h hz)
        have hle := Set.ncard_le_ncard small
        rw [Set.ncard_singleton] at hle
        omega
      · exact ⟨a, ax, b, hb, L, R, rot, free⟩
    · by_cases free : Disjoint (Entries P) T
      · refine ⟨a, ax, y, hy, P, R ++ U, ?_, free⟩
        simpa only [List.append_assoc, List.cons_append] using rot
      obtain ⟨z, hz, zt⟩ := Set.not_disjoint_iff.mp free
      have nd : (P ++ y :: R).Nodup :=
        (List.nodup_cons.mp (rot.nodup_iff.mp hc)).2.of_append_left
      have zr : z ∉ Entries R ∩ T :=
        fun h => nd.disjoint hz (List.mem_cons_of_mem y h.1)
      have subT : insert z (Entries R ∩ T) ⊆ Entries (P ++ y :: R) ∩ T := by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact ⟨List.mem_append_left _ hz, zt⟩
        · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hv.1), hv.2⟩
      have subA : Entries (P ++ y :: R) ∩ A ⊆ insert y (Entries R ∩ A) := by
        rintro v ⟨hv, va⟩
        rcases List.mem_append.mp hv with vp | vr
        · exact (Set.disjoint_left.mp hp vp va).elim
        rcases List.mem_cons.mp vr with rfl | vr
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨vr, va⟩
      have ct := Set.ncard_le_ncard subT
      rw [Set.ncard_insert_of_notMem zr] at ct
      have ca := (Set.ncard_le_ncard subA).trans (Set.ncard_insert_le _ _)
      have next : C.IsRotated (y :: (R ++ (U ++ a :: P))) := by
        have rot' : C.IsRotated ((a :: P) ++ (y :: (R ++ U))) := by
          simpa only [List.cons_append, List.append_assoc] using rot
        simpa only [List.cons_append, List.append_assoc] using rot'.trans List.isRotated_append
      refine ih R.length (by simp only [List.length_append, List.length_cons] at hn; omega)
        y R (U ++ a :: P) rfl next hy ?_ (by omega)
      rcases hu with rfl | ⟨b, B, rfl, hb⟩
      · exact Or.inr ⟨a, P, rfl, ax⟩
      · exact Or.inr ⟨b, B ++ a :: P, rfl, hb⟩

private theorem gap [Finite V] (hc : C.Nodup) (len : 3 ≤ C.length)
    (ha : A ⊆ Entries C) (size : A.ncard = min 4 (Entries C).ncard)
    (ht : T.ncard ≤ 3) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ M R, C.IsRotated (x :: (M ++ y :: R)) ∧ Disjoint (Entries M) T := by
  have ec := entriesCard hc
  have hs : 2 ≤ A.ncard := by omega
  obtain ⟨a, ax⟩ := (Set.ncard_pos (s := A)).mp (by omega)
  obtain ⟨P, Q, he⟩ := List.mem_iff_append.mp (ha ax)
  let L := Q ++ P
  have rot : C.IsRotated (a :: L) := by
    rw [he]
    exact List.isRotated_append
  apply scan hc ha hs L.length a L [] rfl (by simpa using rot) ax (Or.inl rfl)
  by_cases h : (Entries C).ncard ≤ 4
  · have eq := Set.eq_of_subset_of_ncard_le ha (by omega)
    refine Set.ncard_le_ncard ?_
    exact fun v hv => ⟨hv.1, eq.symm ▸ (show v ∈ Entries C from
      rot.mem_iff.mpr (List.mem_cons_of_mem a hv.1))⟩
  · have sub : A ⊆ insert a (Entries L ∩ A) := by
      intro v hv
      rcases List.mem_cons.mp (rot.mem_iff.mp (ha hv)) with rfl | hl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hl, hv⟩
    have ca := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
    have ct := Set.ncard_le_ncard (show Entries L ∩ T ⊆ T from Set.inter_subset_right)
    omega

private def Closed (G : SimpleGraph V) (C : List V) : Prop :=
  ∀ a L, C = a :: L → (a :: (L ++ [a])).IsChain G.Adj

private theorem closedOfCircuit (hc : Circuit G W C) : Closed G C := by
  rintro a L rfl
  have inner : (a :: L).IsChain G.Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y P Q h
    exact hc.2.2.2 s(x,y) ⟨x, y, rfl, Or.inl ⟨P, Q, h⟩⟩
  rcases L.eq_nil_or_concat' with rfl | ⟨P, b, rfl⟩
  · have := hc.1
    simp at this
  have last : G.Adj b a := hc.2.2.2 s(b,a) ⟨b, a, rfl, Or.inr ⟨P, rfl⟩⟩
  rw [List.append_assoc, List.singleton_append, List.isChain_cons_split]
  exact ⟨inner, List.isChain_pair.mpr last⟩

private theorem rotateClosed {D : List V} (h : Closed G C) (rot : C.IsRotated D) :
    Closed G D := by
  obtain ⟨n, rfl⟩ := rot
  induction n generalizing C with
  | zero => simpa using h
  | succ n ih =>
    cases C with
    | nil => simp [Closed]
    | cons a L =>
      rw [List.rotate_cons_succ]
      apply ih
      cases L with
      | nil => exact h
      | cons b L =>
        have adj := List.isChain_cons_cons.mp (h a (b :: L) rfl)
        intro c M he
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        change (b :: ((L ++ [a]) ++ [b])).IsChain G.Adj
        rw [List.append_assoc, List.singleton_append, List.isChain_cons_split]
        exact ⟨adj.2, List.isChain_pair.mpr adj.1⟩

private theorem rimOfClosed (h : Closed G C) : ∀ e, Rim C e → e ∈ G.edgeSet := by
  rintro e ⟨x, y, rfl, ⟨P, Q, rfl⟩ | ⟨P, rfl⟩⟩
  · have inner : (P ++ x :: y :: Q).IsChain G.Adj := by
      generalize he : P ++ x :: y :: Q = L
      cases L with
      | nil => exact .nil
      | cons a L =>
        exact List.IsChain.left_of_append (l₂ := [a]) (h a L he)
    exact (List.isChain_append_cons_cons.mp inner).2.1
  · have adj := h y (P ++ [x]) rfl
    rw [List.append_assoc, List.singleton_append, List.isChain_cons_split] at adj
    exact List.isChain_pair.mp adj.2

private theorem arm {r a : V} {I : List V}
    (h : Route G W r a (r :: (I ++ [a])))
    (e : Entries (r :: (I ++ [a])) ∩ Entries C = {a}) :
    (r :: I).Nodup ∧ Entries (r :: I) ⊆ W ∧ List.Disjoint (r :: I) C := by
  have nd : ((r :: I) ++ [a]).Nodup := h.2.1
  refine ⟨nd.of_append_left, fun _ hz => h.2.2.1 (List.mem_append_left [a] hz), ?_⟩
  intro z hz hc
  have ze : z ∈ Entries (r :: (I ++ [a])) ∩ Entries C :=
    ⟨List.mem_append_left [a] hz, hc⟩
  rw [e] at ze
  exact nd.disjoint hz (List.mem_singleton.mpr ze)

private theorem joinClosed {r x y : V} {I R J : List V}
    (hi : (r :: (I ++ [y])).IsChain G.Adj)
    (hr : (y :: (R ++ [x])).IsChain G.Adj)
    (hj : (r :: (J ++ [x])).IsChain G.Adj) :
    Closed G (((r :: I) ++ (y :: (R ++ [x]))) ++ J.reverse) := by
  have back : (x :: (J.reverse ++ [r])).IsChain G.Adj := by
    have rev := List.isChain_reverse.mpr
      (hj.imp (S := fun a b => G.Adj b a) (fun _ _ h => h.symm))
    rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append] at rev
    exact rev
  simp only [List.cons_append, List.append_assoc]
  intro a L he
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  simp only [List.append_assoc, List.cons_append]
  exact List.isChain_cons_split.mpr ⟨hi, List.isChain_cons_split.mpr ⟨hr, back⟩⟩

private theorem joinArms {r x y : V} {M R I J : List V}
    (hc : Circuit G W C) (ht : T ⊆ Entries C)
    (rot : C.IsRotated (x :: (M ++ y :: R))) (free : Disjoint (Entries M) T)
    (hi : Route G W r y (r :: (I ++ [y])))
    (ei : Entries (r :: (I ++ [y])) ∩ Entries C = {y})
    (hj : Route G W r x (r :: (J ++ [x])))
    (ej : Entries (r :: (J ++ [x])) ∩ Entries C = {x})
    (meet : Entries (r :: (I ++ [y])) ∩ Entries (r :: (J ++ [x])) = {r}) :
    ∃ D, Circuit G W D ∧ insert r T ⊆ Entries D := by
  let K := y :: (R ++ [x])
  have kn : K.Nodup := by
    have nd := rot.nodup_iff.mp hc.2.1
    have all := (List.isRotated_concat x (M ++ y :: R)).nodup_iff.mpr nd
    rw [List.append_assoc, List.cons_append] at all
    exact all.of_append_right
  have kc : Entries K ⊆ Entries C := by
    intro z hz
    apply rot.mem_iff.mpr
    simp only [Entries, K, Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hz ⊢
    tauto
  have tk : T ⊆ Entries K := by
    intro z hz
    have hm := rot.mem_iff.mp (ht hz)
    have hn : z ∉ M := fun h => Set.disjoint_left.mp free h hz
    simp only [Entries, K, Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hm ⊢
    tauto
  have path := rotateClosed (closedOfCircuit hc) rot x _ rfl
  rw [List.append_assoc, List.cons_append] at path
  have hclosed := joinClosed hi.2.2.2 (List.isChain_cons_split.mp path).2 hj.2.2.2
  obtain ⟨ni, wi, di⟩ := arm hi ei
  obtain ⟨nj, wj, dj⟩ := arm hj ej
  have ik : ((r :: I) ++ K).Nodup :=
    ni.append kn (fun _ h k => di h (kc k))
  refine ⟨((r :: I) ++ K) ++ J.reverse,
    ⟨?_, ik.append (List.nodup_reverse.mpr (List.nodup_cons.mp nj).2) ?_, ?_,
      rimOfClosed hclosed⟩, ?_⟩
  · simp only [K, List.length_append, List.length_cons]
    omega
  · intro z h k
    have zj : z ∈ r :: J := List.mem_cons_of_mem _ (List.mem_reverse.mp k)
    rcases List.mem_append.mp h with zi | zk
    · have ze : z ∈ Entries (r :: (I ++ [y])) ∩ Entries (r :: (J ++ [x])) :=
        ⟨List.mem_append_left [y] zi, List.mem_append_left [x] zj⟩
      rw [meet, Set.mem_singleton_iff] at ze
      subst z
      exact (List.nodup_cons.mp nj).1 (List.mem_reverse.mp k)
    · exact dj zj (kc zk)
  · intro z h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with zi | zk
      · exact wi zi
      · exact hc.2.2.1 (kc zk)
    · exact wj (List.mem_cons_of_mem _ (List.mem_reverse.mp h))
  · intro z hz
    apply List.mem_append_left
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (tk hz)

theorem splice (V : Type) [Finite V] : SpliceLaw V := by
  intro G W T C r hc ht small _ _ t P inj routes meet
  have sub : Set.range t ⊆ Entries C := by
    rintro _ ⟨i, rfl⟩
    exact (routes i).1
  have size : (Set.range t).ncard = min 4 (Entries C).ncard := by
    rw [Set.ncard_range_of_injective inj, Nat.card_fin]
  obtain ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, M, R, rot, free⟩ :=
    gap hc.2.1 hc.1 sub size small
  have ne : j ≠ i := by
    rintro rfl
    exact (List.nodup_cons.mp (rot.nodup_iff.mp hc.2.1)).1
      (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, hi, ei⟩ := routes i
  obtain ⟨_, hj, ej⟩ := routes j
  obtain ⟨I, hI⟩ := hj.1
  obtain ⟨J, hJ⟩ := hi.1
  have both := meet j i ne
  rw [hI] at hj ej both
  rw [hJ] at hi ei both
  exact joinArms hc ht rot free hj ej hi ei both

end HadRoot.Splice
end

section
namespace HadRoot.Contract

open SimpleGraph

variable {V : Type}

/-- Transfer connectivity through a relation with connected fibres. -/
private theorem transfer {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    (h : G.Connected) (r : A → B → Prop)
    (left : ∀ a, ∃ b, r a b) (right : ∀ b, ∃ a, r a b)
    (same : ∀ a b c, r a b → r a c → H.Reachable b c)
    (step : ∀ a a' b c, G.Adj a a' → r a b → r a' c → H.Reachable b c) :
    H.Connected := by
  have lift : ∀ {a a'}, G.Walk a a' → ∀ b c, r a b → r a' c → H.Reachable b c := by
    intro a a' w
    induction w with
    | nil => exact same _
    | @cons u v w e _ ih =>
      intro b c hb hc
      obtain ⟨d, hd⟩ := left v
      exact (step u v b d e hb hd).trans (ih d c hd hc)
  obtain ⟨u⟩ := h.nonempty
  obtain ⟨v, hv⟩ := left u
  rw [connected_iff]
  refine ⟨?_, ⟨v⟩⟩
  intro b c
  obtain ⟨a, ha⟩ := right b
  obtain ⟨a', ha'⟩ := right c
  exact (h a a').elim fun w => lift w b c ha ha'

private theorem image_connected {G : SimpleGraph V} {P : Set V}
    (f : V → V) (h : (G.induce P).Connected) :
    ((G.map f).induce (f '' P)).Connected := by
  apply transfer h (fun a b => f a.val = b.val)
  · exact fun a => ⟨⟨f a, a, a.property, rfl⟩, rfl⟩
  · intro b
    obtain ⟨a, ha, he⟩ := b.property
    exact ⟨⟨a, ha⟩, he⟩
  · intro a b c hb hc
    rw [show b = c from Subtype.ext (hb.symm.trans hc)]
  · intro a a' b c e hb hc
    by_cases eq : b.val = c.val
    · rw [Subtype.ext eq]
    exact Adj.reachable (G := (G.map f).induce (f '' P))
      ⟨eq, a.val, a'.val, e, hb, hc⟩

private theorem fibre {G : SimpleGraph V} {x y : V} {f : V → V}
    (e : G.Adj x y) (m : Merge x y f) (P : Set V) (b c : P)
    (eq : f b = f c) : (G.induce P).Reachable b c := by
  by_cases hb : b.val = y
  · by_cases hc : c.val = y
    · rw [show b = c from Subtype.ext (hb.trans hc.symm)]
    rw [hb, m.1, m.2 _ hc] at eq
    apply Adj.reachable
    change G.Adj b.val c.val
    rw [hb, ← eq]
    exact e.symm
  rw [m.2 _ hb] at eq
  by_cases hc : c.val = y
  · rw [hc, m.1] at eq
    apply Adj.reachable
    change G.Adj b.val c.val
    rw [hc, eq]
    exact e
  rw [m.2 _ hc] at eq
  rw [show b = c from Subtype.ext eq]

private theorem preimage_connected {G : SimpleGraph V} {x y : V} {f : V → V}
    (e : G.Adj x y) (m : Merge x y f) {P : Set V}
    (h : ((G.map f).induce P).Connected) (hp : P ⊆ Set.range f) :
    (G.induce (f ⁻¹' P)).Connected := by
  apply transfer h (fun a b => f b.val = a.val)
  · intro a
    obtain ⟨b, hb⟩ := hp a.property
    exact ⟨⟨b, show f b ∈ P from hb.symm ▸ a.property⟩, hb⟩
  · exact fun b => ⟨⟨f b, b.property⟩, rfl⟩
  · intro a b c hb hc
    exact fibre e m _ b c (hb.trans hc.symm)
  · intro a a' b c edge hb hc
    obtain ⟨_, u, v, huv, hu, hv⟩ := (map_adj' f G a a').mp edge
    let s : ↥(f ⁻¹' P) := ⟨u, show f u ∈ P from hu.symm ▸ a.property⟩
    let t : ↥(f ⁻¹' P) := ⟨v, show f v ∈ P from hv.symm ▸ a'.property⟩
    exact (fibre e m _ b s (hb.trans hu.symm)).trans
      ((Adj.reachable (G := G.induce (f ⁻¹' P)) (u := s) (v := t) huv).trans
        (fibre e m _ t c (hv.trans hc.symm)))

theorem contract (V : Type) [Finite V] : ContractLaw V := by
  intro G W x y f hx hy e m
  refine ⟨lt_of_le_of_ne (Set.ncard_image_le (Set.toFinite W)) ?_,
    fun _ _ h => image_connected f h, ?_⟩
  · intro eq
    exact e.ne (Set.injOn_of_ncard_image_eq eq (Set.toFinite W) hx hy
      ((m.2 x e.ne).trans m.1.symm))
  intro g hg h
  obtain ⟨B, hB, conn, root, pair⟩ := h
  refine ⟨fun i => f ⁻¹' B i, ?_, ?_, root, ?_⟩
  · intro i z hz
    obtain ⟨w, hw, he⟩ := hB i hz
    by_cases hzy : z = y
    · exact hzy.symm ▸ hy
    rw [m.2 z hzy] at he
    by_cases hwy : w = y
    · rw [hwy, m.1] at he
      exact he ▸ hx
    rw [m.2 w hwy] at he
    exact he ▸ hw
  · intro i
    exact preimage_connected e m (conn i) ((hB i).trans (Set.image_subset_range _ _))
  · intro i j hij
    obtain ⟨hd, a, ha, b, hb, edge⟩ := pair i j hij
    obtain ⟨_, u, v, huv, hu, hv⟩ := (map_adj' f G a b).mp edge
    exact ⟨Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp hd hi hj,
      u, show f u ∈ B i from hu.symm ▸ ha, v, show f v ∈ B j from hv.symm ▸ hb, huv⟩

/-- Linear edges together with the last-to-first edge. -/
private def Closed (G : SimpleGraph V) (C : List V) : Prop :=
  C.IsChain G.Adj ∧ ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, G.Adj a b

variable {G : SimpleGraph V} {C D : List V} {W : Set V} {x y : V} {f : V → V}

private theorem closed_of_circuit (h : Circuit G W C) : Closed G C := by
  refine ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_, ?_⟩
  · intro a b l r he
    exact h.2.2.2 s(a,b) ⟨a, b, rfl, Or.inl ⟨l, r, he⟩⟩
  intro a ha b hb
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hb
  have ht : t ≠ [] := by
    intro he
    have hl := h.1
    simp [he] at hl
  change (b :: t).getLast? = some a at ha
  rw [List.getLast?_cons_of_ne_nil ht] at ha
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  exact h.2.2.2 s(a,b) ⟨a, b, rfl, Or.inr ⟨l, rfl⟩⟩

private theorem Closed.edges (h : Closed G C) : ∀ e, Rim C e → e ∈ G.edgeSet := by
  rintro _ ⟨a, b, rfl, (⟨l, r, he⟩ | ⟨l, he⟩)⟩
  · exact List.isChain_iff_forall_rel_of_append_cons_cons.mp h.1 he
  · subst C
    apply h.2 a _ b rfl
    change (b :: (l ++ [a])).getLast? = some a
    rw [List.getLast?_cons_of_ne_nil (by simp)]
    exact List.getLast?_eq_some_iff.mpr ⟨l, rfl⟩

private theorem rotate_split (rot : List.IsRotated C D) :
    ∃ l r, C = l ++ r ∧ D = r ++ l := by
  obtain ⟨k, hk, he⟩ := List.isRotated_iff_mod.mp rot
  exact ⟨C.take k, C.drop k, (List.take_append_drop _ _).symm,
    he.symm.trans (List.rotate_eq_drop_append_take hk)⟩

private theorem Closed.rotate (h : Closed G C) (rot : List.IsRotated C D) : Closed G D := by
  obtain ⟨l, r, rfl, rfl⟩ := rotate_split rot
  by_cases hl : l = []
  · simpa [hl] using h
  by_cases hr : r = []
  · simpa [hr] using h
  unfold Closed at *
  rw [List.isChain_append, List.getLast?_append_of_ne_nil _ hr,
    List.head?_append_of_ne_nil _ hl] at h
  rw [List.isChain_append, List.getLast?_append_of_ne_nil _ hl,
    List.head?_append_of_ne_nil _ hr]
  exact ⟨⟨h.1.2.1, h.1.1, h.2⟩, h.1.2.2⟩

private theorem filter_rotate (rot : List.IsRotated C D) (p : V → Bool) :
    List.IsRotated (C.filter p) (D.filter p) := by
  obtain ⟨l, r, rfl, rfl⟩ := rotate_split rot
  rw [List.filter_append, List.filter_append]
  exact List.isRotated_append

private theorem map_closed (f : V → V) (chain : C.IsChain G.Adj)
    (inj : Set.InjOn f (Entries C))
    (last : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, (G.map f).Adj (f a) (f b)) :
    Closed (G.map f) (C.map f) := by
  constructor
  · rw [List.isChain_map]
    exact chain.imp_of_mem_imp fun a b ha hb e =>
      map_adj_apply' e fun he => e.ne (inj ha hb he)
  · rw [List.getLast?_map, List.head?_map]
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact last a ha b hb

private theorem merge_inj (m : Merge x y f) (miss : x ∉ C ∨ y ∉ C) :
    Set.InjOn f (Entries C) := by
  intro a ha b hb eq
  change a ∈ C at ha
  change b ∈ C at hb
  by_cases h : a = y
  · subst a
    by_cases k : b = y
    · exact k.symm
    rw [m.1, m.2 _ k] at eq
    exact False.elim (miss.elim (fun hn => hn (eq.symm ▸ hb)) (fun hn => hn ha))
  rw [m.2 _ h] at eq
  by_cases k : b = y
  · subst b
    rw [m.1] at eq
    exact False.elim (miss.elim (fun hn => hn (eq ▸ ha)) (fun hn => hn hb))
  rw [m.2 _ k] at eq
  exact eq

private theorem map_entries (f : V → V) (sub : Entries C ⊆ W) :
    Entries (C.map f) ⊆ f '' W := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact ⟨a, sub ha, rfl⟩

private theorem plain_map (h : Circuit G W C) (inj : Set.InjOn f (Entries C)) :
    Circuit (G.map f) (f '' W) (C.map f) := by
  have ring := closed_of_circuit h
  refine ⟨by simpa using h.1, h.2.1.map_on (fun _ ha _ hb => inj ha hb),
    map_entries f h.2.2.1, (map_closed f ring.1 inj ?_).edges⟩
  intro a ha b hb
  have e := ring.2 a ha b hb
  exact map_adj_apply' e fun he =>
    e.ne (inj (List.mem_of_getLast? ha) (List.mem_of_head? hb) he)

/-- Filter in the original order, deleting the open arc and one unmarked end.
    After rotation and mapping, either choice gives the same list. -/
private theorem trim {u v : V} {T L R : List V}
    (rot : List.IsRotated C (u :: (L ++ v :: R))) (nd : C.Nodup)
    (sub : T.Sublist C) (clear : Disjoint (Entries L) (Entries T))
    (miss : u ∉ T ∨ v ∉ T) (eq : f u = f v) :
    ∃ D, (T.map f).Sublist D ∧ Entries D ⊆ Entries (C.map f) ∧
      List.IsRotated D ((v :: R).map f) := by
  classical
  obtain ⟨t, ht, choice⟩ : ∃ t, t ∉ T ∧ (t = u ∨ t = v) := by
    rcases miss with hu | hv
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
  let p : V → Bool := fun z => decide (z ∉ L ∧ z ≠ t)
  have keep : T.filter p = T := by
    apply List.filter_eq_self.mpr
    intro z hz
    exact decide_eq_true ⟨fun h => Set.disjoint_left.mp clear h hz, fun e => ht (e ▸ hz)⟩
  have cut : L.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp [p, hz]
  have hn := rot.nodup_iff.mp nd
  have hu := hn.notMem
  have htail := (List.nodup_cons.mp hn).2
  have hv := htail.of_append_right.notMem
  have hd := htail.disjoint
  simp only [List.mem_append, List.mem_cons, not_or] at hu
  have hvL : v ∉ L := fun h => hd h (List.mem_cons_self ..)
  have rest : R.filter p = R := by
    apply List.filter_eq_self.mpr
    intro z hz
    apply decide_eq_true
    refine ⟨fun h => hd h (List.mem_cons_of_mem _ hz), ?_⟩
    intro e
    rcases choice with h | h
    · exact hu.2.2 ((e.trans h) ▸ hz)
    · exact hv ((e.trans h) ▸ hz)
  have hs := sub.filter p
  rw [keep] at hs
  refine ⟨(C.filter p).map f, hs.map f, ?_, ?_⟩
  · exact (List.filter_sublist (p := p) (l := C) |>.map f).subset
  · have hr := (filter_rotate rot p).map f
    rw [List.filter_cons, List.filter_append, cut, List.nil_append,
      List.filter_cons, rest] at hr
    rcases choice with h | h
    · simpa [p, h, hvL, Ne.symm hu.2.1] using hr
    · simpa [p, h, hu.1, hu.2.1, eq] using hr

private theorem arc_map {u v : V} {T : List V}
    (h : Circuit G W C) (sub : T.Sublist C) (len : 3 ≤ T.length)
    (arc : ClearArc C (Entries T) u v) (miss : u ∉ T ∨ v ∉ T) (eq : f u = f v)
    (inj : ∀ A : List V, u ∉ A → Set.InjOn f (Entries A)) :
    ∃ D, Circuit (G.map f) (f '' W) D ∧ (T.map f).Sublist D := by
  obtain ⟨k, L, R, hk, clear⟩ := arc
  have rot : List.IsRotated C (u :: (L ++ v :: R)) := ⟨k, hk⟩
  obtain ⟨D, marks, incl, rotD⟩ := trim rot h.2.1 sub clear miss eq
  have size : 3 ≤ D.length := by
    exact le_trans (by simpa using len) marks.length_le
  have hr : R ≠ [] := by
    intro he
    rw [rotD.perm.length_eq, he] at size
    simp at size
  have nd := rot.nodup_iff.mp h.2.1
  have hv : (v :: R).Nodup := (List.nodup_cons.mp nd).2.of_append_right
  have hi := inj (v :: R) (fun hm => nd.notMem (List.mem_append_right L hm))
  refine ⟨D, ⟨size, rotD.nodup_iff.mpr (hv.map_on fun _ ha _ hb => hi ha hb),
    incl.trans (map_entries f h.2.2.1), ?_⟩, marks⟩
  have ring : Closed G ((u :: L) ++ v :: R) := (closed_of_circuit h).rotate rot
  have chain : (v :: R).IsChain G.Adj := ring.1.right_of_append
  refine (Closed.rotate (map_closed f chain hi ?_) rotD.symm).edges
  intro a ha b hb
  have hb' : b = v := (Option.some.inj (show some v = some b from hb)).symm
  subst b
  change (v :: R).getLast? = some a at ha
  rw [List.getLast?_cons_of_ne_nil hr] at ha
  have e : G.Adj a u := by
    apply ring.2 a _ u rfl
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_cons_of_ne_nil hr]
    exact ha
  have ne : f a ≠ f v := by
    intro he
    have hav := hi (List.mem_cons_of_mem v (List.mem_of_getLast? ha))
      (List.mem_cons_self ..) he
    exact hv.notMem (hav ▸ List.mem_of_getLast? ha)
  rw [← eq] at ne ⊢
  exact map_adj_apply' e ne

theorem compress (V : Type) [Finite V] : CompressLaw V := by
  intro G W C a b c d x y f h sub _ _ e m miss cases
  have eq := (m.2 x e.ne).trans m.1.symm
  have marks : ({a,b,c,d} : Set V) = Entries [a,b,c,d] := by
    ext z
    simp [Entries]
  rw [marks] at cases
  rcases cases with hx | hy | hu | hv
  · exact ⟨C.map f, plain_map h (merge_inj m (.inl hx)), sub.map f⟩
  · exact ⟨C.map f, plain_map h (merge_inj m (.inr hy)), sub.map f⟩
  · exact arc_map h sub (by simp) hu miss eq (fun _ hn => merge_inj m (.inl hn))
  · exact arc_map h sub (by simp) hv miss.symm eq.symm (fun _ hn => merge_inj m (.inr hn))

end HadRoot.Contract
end

section
namespace HadRoot.Cover

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W A B : Set V} {C P Q : List V}
  {a b c d x y : V}

lemma mergeDisjoint {f : V → V} (hm : Merge x y f) (hd : Disjoint A B)
    (hxy : x ∈ A → y ∉ B) (hyx : y ∈ A → x ∉ B) :
    Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  by_cases eu : u = y
  · subst u
    by_cases ev : v = y
    · exact hd hu (ev ▸ hv)
    rw [hm.2 v ev, hm.1] at eq
    exact hyx hu (eq ▸ hv)
  rw [hm.2 u eu] at eq
  by_cases ev : v = y
  · subst v
    rw [hm.1] at eq
    exact hxy (eq.symm ▸ hu) hv
  rw [hm.2 v ev] at eq
  exact hd hu (eq ▸ hv)

/-- A contraction preserving both the linkage and the cyclic order contradicts minimality. -/
lemma blocked (ct : ContractLaw V) (cp : CompressLaw V)
    (h : Critical G W C a b c d)
    (ha : A ⊆ W) (hb : B ⊆ W) (ca : (G.induce A).Connected)
    (cb : (G.induce B).Connected) (hd : Disjoint A B)
    (ma : a ∈ A) (mc : c ∈ A) (mb : b ∈ B) (md : d ∈ B)
    (hx : x ∈ W) (hy : y ∈ W) (adj : G.Adj x y)
    (hxy : x ∈ A → y ∉ B) (hyx : y ∈ A → x ∉ B)
    (nr : x ∉ [a,b,c,d] ∨ y ∉ [a,b,c,d])
    (arc : x ∉ C ∨ y ∉ C ∨ ClearArc C {a,b,c,d} x y ∨ ClearArc C {a,b,c,d} y x) :
    False := by
  classical
  let f := fun z : V => if z = y then x else z
  have hm : Merge x y f := ⟨by simp [f], fun z hz => by simp [f,hz]⟩
  obtain ⟨lt,conn,lift⟩ := ct G W x y f hx hy adj hm
  obtain ⟨D,cy,ord⟩ := cp G W C a b c d x y f h.1 h.2.1 hx hy adj hm nr arc
  have lk : Link (G.map f) (f '' W) (f a) (f c) (f b) (f d) :=
    ⟨f '' A, f '' B, Set.image_mono ha, Set.image_mono hb, conn A ha ca, conn B hb cb,
      mergeDisjoint hm hd hxy hyx, Set.mem_image_of_mem f ma, Set.mem_image_of_mem f mc,
      Set.mem_image_of_mem f mb, Set.mem_image_of_mem f md⟩
  apply h.2.2.2.1
  apply lift ![a,b,c,d]
  · intro i
    refine Fin.cases (ha ma) (fun j => ?_) i
    refine Fin.cases (hb mb) (fun k => ?_) j
    refine Fin.cases (ha mc) (fun l => ?_) k
    have : l = 0 := Subsingleton.elim _ _
    subst l
    exact hb md
  · have eq : f ∘ ![a,b,c,d] = ![f a,f b,f c,f d] := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      refine Fin.cases rfl (fun l => ?_) k
      have : l = 0 := Subsingleton.elim _ _
      subst l
      rfl
    rw [eq]
    exact h.2.2.2.2 _ _ lt D cy _ _ _ _ ord lk

lemma routeFacts (h : Route G W a c P) :
    a ∈ Entries P ∧ c ∈ Entries P ∧ (G.induce (Entries P)).Connected := by
  obtain ⟨⟨I,rfl⟩,_,_,ch⟩ := h
  let S := Entries (a :: (I ++ [c]))
  have ma : a ∈ S := List.mem_cons_self ..
  refine ⟨ma, by simp [Entries], (connected_iff_exists_forall_reachable _).mpr
    ⟨⟨a,ma⟩, ?_⟩⟩
  let reach := fun x => ∀ hx : x ∈ S, (G.induce S).Reachable ⟨a,ma⟩ ⟨x,hx⟩
  have start : reach a := fun _ => Reachable.refl _
  have go : ∀ x ∈ I ++ [c], reach x := by
    apply (List.IsChain.iff_mem.mp ch).cons_induction reach _ _ start
    intro u v e hu hv
    have edge : (G.induce S).Adj ⟨u,e.1⟩ ⟨v,hv⟩ := e.2.2
    exact (hu e.1).trans edge.reachable
  rintro ⟨x,hx⟩
  rcases List.mem_cons.mp hx with rfl | hm
  · exact Reachable.refl _
  · exact go x hm hx

lemma onCycle (ct : ContractLaw V) (cp : CompressLaw V)
    (h : Critical G W C a b c d) (hp : Route G W a c P) (hq : Route G W b d Q)
    (hd : Disjoint (Entries P) (Entries Q)) :
    Entries P ∪ Entries Q ⊆ Entries C := by
  obtain ⟨ma,mc,ca⟩ := routeFacts hp
  obtain ⟨mb,md,cb⟩ := routeFacts hq
  have aux {s t : V} {L : List V} (hl : Route G W s t L) (hs : s ∈ C)
      (side : L = P ∨ L = Q) : Entries L ⊆ Entries C := by
    obtain ⟨⟨I,rfl⟩,_,sub,ch⟩ := hl
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hs
    suffices ∀ u ∈ I ++ [t], u ∈ C from this z hm
    apply (List.IsChain.iff_mem.mp ch).cons_induction (fun u => u ∈ C) _ _ hs
    intro u v e _
    by_contra hv
    have nr : v ∉ [a,b,c,d] := fun m => hv (h.2.1.subset m)
    refine blocked ct cp h hp.2.2.1 hq.2.2.1 ca cb hd ma mc mb md
      (sub e.1) (sub e.2.1) e.2.2 ?_ ?_ (.inr nr) (.inr (.inl hv))
    · rcases side with eq | eq
      · exact fun _ => Set.disjoint_left.mp hd (eq ▸ e.2.1)
      · exact fun hu _ => Set.disjoint_left.mp hd hu (eq ▸ e.1)
    · rcases side with eq | eq
      · exact fun _ => Set.disjoint_left.mp hd (eq ▸ e.1)
      · exact fun hv' _ => Set.disjoint_left.mp hd hv' (eq ▸ e.2.1)
  exact Set.union_subset (aux hp (h.2.1.subset (by simp)) (.inl rfl))
    (aux hq (h.2.1.subset (by simp)) (.inr rfl))

/-- Consecutive in the directed cyclic order, including the last-to-first step. -/
def Step (C : List V) (x y : V) : Prop :=
  (∃ L R : List V, C = L ++ x :: y :: R) ∨ (∃ L : List V, C = y :: (L ++ [x]))

lemma Step.arc (s : Step C x y) (T : Set V) : ClearArc C T x y := by
  rcases s with ⟨L,R,rfl⟩ | ⟨L,rfl⟩
  · exact ⟨L.length, [], R ++ L, by rw [List.rotate_append_length_eq]; rfl,
      by simp [Entries]⟩
  · refine ⟨(y :: L).length, [], L, ?_, by simp [Entries]⟩
    exact List.rotate_append_length_eq (y :: L) [x]

lemma successor (h : 3 ≤ C.length) (hx : x ∈ C) : ∃ y, Step C x y := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hx
  cases R with
  | cons y R => exact ⟨y, .inl ⟨L,R,rfl⟩⟩
  | nil =>
    cases L with
    | nil => simp at h
    | cons y L => exact ⟨y, .inr ⟨L,rfl⟩⟩

lemma filtered {T : List V} (nd : C.Nodup) (sub : T.Sublist C)
    (p : V → Bool) (hp : ∀ z, p z ↔ z ∈ T) : C.filter p = T := by
  have eq : T.filter p = T := List.filter_eq_self.mpr (fun z hz => (hp z).mpr hz)
  have st := sub.filter p
  rw [eq] at st
  exact (st.eq_of_length_le ((nd.filter p).length_le_of_subset
    (fun {z} hz => (hp z).mp (List.mem_filter.mp hz).2))).symm

lemma Step.roots (s : Step C x y) (nd : C.Nodup) (sub : [a,b,c,d].Sublist C)
    (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a) := by
  classical
  let p := fun z => decide (z ∈ [a,b,c,d])
  have eq := filtered nd sub p (fun _ => decide_eq_true_iff)
  have px : p x := decide_eq_true hx
  have py : p y := decide_eq_true hy
  let R := fun u v => (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨
    (u = c ∧ v = d) ∨ (u = d ∧ v = a)
  rcases s with ⟨L,K,rfl⟩ | ⟨L,rfl⟩
  · have ch : [a,b,c,d].IsChain R := by simp [R]
    rw [← eq,List.filter_append,List.filter_cons_of_pos px,List.filter_cons_of_pos py] at ch
    exact (List.isChain_append_cons_cons.mp ch).2.1
  · rw [List.filter_cons_of_pos py,List.filter_append,List.filter_cons_of_pos px,
      List.filter_nil] at eq
    have first := (List.cons.inj eq).1
    have last := congrArg List.getLast? (List.cons.inj eq).2
    exact .inr (.inr (.inr ⟨by simpa using last,first⟩))

lemma stepCross (ct : ContractLaw V) (cp : CompressLaw V)
    (h : Critical G W C a b c d) (hp : Route G W a c P) (hq : Route G W b d Q)
    (hd : Disjoint (Entries P) (Entries Q)) (s : Step C x y) :
    (x ∈ Entries P ∧ y ∈ Entries Q) ∨ (y ∈ Entries P ∧ x ∈ Entries Q) := by
  obtain ⟨ma,mc,ca⟩ := routeFacts hp
  obtain ⟨mb,md,cb⟩ := routeFacts hq
  have adj : G.Adj x y := h.1.2.2.2 _ ⟨x,y,rfl,s⟩
  have m : x ∈ C ∧ y ∈ C := by
    rcases s with ⟨L,R,rfl⟩ | ⟨L,rfl⟩ <;> simp
  by_contra bad
  refine blocked ct cp h hp.2.2.1 hq.2.2.1 ca cb hd ma mc mb md
    (h.1.2.2.1 m.1) (h.1.2.2.1 m.2) adj
    (fun u v => bad (.inl ⟨u,v⟩)) (fun u v => bad (.inr ⟨u,v⟩)) ?_
    (.inr (.inr (.inl (s.arc _))))
  by_cases hx : x ∈ [a,b,c,d]
  · right
    intro hy
    apply bad
    rcases s.roots h.1.2.1 h.2.1 hx hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨ma,mb⟩
    · exact .inr ⟨mc,mb⟩
    · exact .inl ⟨mc,md⟩
    · exact .inr ⟨ma,md⟩
  · exact .inl hx

theorem cover (V : Type) [Finite V] (rt : RouteLaw V) (ct : ContractLaw V)
    (cp : CompressLaw V) : CoverLaw V := by
  intro G W C a b c d h
  obtain ⟨A,B,sa,sb,ca,cb,hd,ma,mc,mb,md⟩ := h.2.2.1
  have nd := h.1.2.1.sublist h.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at nd
  obtain ⟨P,hp⟩ := (rt G A a c nd.1.2.1).mpr ⟨A,Set.Subset.rfl,ca,ma,mc⟩
  obtain ⟨Q,hq⟩ := (rt G B b d nd.2.1.2.1).mpr ⟨B,Set.Subset.rfl,cb,mb,md⟩
  have dis := hd.mono hp.2.2.1 hq.2.2.1
  have p : Route G W a c P := ⟨hp.1,hp.2.1,hp.2.2.1.trans sa,hp.2.2.2⟩
  have q : Route G W b d Q := ⟨hq.1,hq.2.1,hq.2.2.1.trans sb,hq.2.2.2⟩
  have cross := fun {x y} (s : Step C x y) => stepCross ct cp h p q dis s
  refine ⟨P,Q,p,q,dis,Set.Subset.antisymm ?_ (onCycle ct cp h p q dis),?_⟩
  · intro x hx
    obtain ⟨y,s⟩ := successor h.1.1 hx
    exact (cross s).elim (fun m => .inl m.1) (fun m => .inr m.2)
  · rintro x y ⟨u,v,eq,s⟩
    have casesXY : (x ∈ Entries P ∧ y ∈ Entries Q) ∨ (y ∈ Entries P ∧ x ∈ Entries Q) := by
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact cross s
      · exact (cross s).symm
    rcases casesXY with ⟨xp,yq⟩ | ⟨yp,xq⟩
    · exact ⟨fun _ => yq, fun _ => xp⟩
    · exact ⟨fun xp => (Set.disjoint_left.mp dis xp xq).elim,
        fun yq => (Set.disjoint_left.mp dis yp yq).elim⟩

lemma between {L R : List V} (nd : (L ++ x :: R).Nodup) (bx : b ≠ x) (dx : d ≠ x) :
    [b,x,d].Sublist (L ++ x :: R) ↔ b ∈ L ∧ d ∈ R := by
  have outL : x ∉ L := fun hx => nd.disjoint hx (List.mem_cons_self ..)
  have outR : x ∉ R := (List.nodup_cons.mp nd.of_append_right).1
  constructor
  · intro h
    obtain ⟨U,T,eq,s,t⟩ := List.sublist_append_iff.mp h
    rcases U with _ | ⟨u,_ | ⟨v,U⟩⟩
    · simp only [List.nil_append] at eq
      subst T
      have sub := (List.cons_sublist_cons'.mp t).resolve_right (fun h => bx h.1)
      exact (outR (sub.subset (by simp))).elim
    · simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨s.subset (by simp), (List.mem_cons.mp (t.subset (by simp : d ∈ [x,d]))).resolve_left dx⟩
    · simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,_⟩ := eq
      exact (outL (s.subset (by simp))).elim
  · rintro ⟨m,n⟩
    exact (List.singleton_sublist.mpr m).append ((List.singleton_sublist.mpr n).cons_cons x)

lemma splitFour {L R : List V} (eq : L ++ R = [a,b,c,d]) :
    (L = [] ∧ R = [a,b,c,d]) ∨ (L = [a] ∧ R = [b,c,d]) ∨
    (L = [a,b] ∧ R = [c,d]) ∨ (L = [a,b,c] ∧ R = [d]) ∨
    (L = [a,b,c,d] ∧ R = []) := by
  rcases L with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨l,_ | ⟨m,L⟩⟩⟩⟩⟩ <;>
    simp_all

lemma clearRight {L R T : List V} {S : Set V} {p : V → Bool}
    (hp : ∀ z, p z ↔ z ∈ S) (h : R.filter p = y :: T) :
    ClearArc (L ++ x :: R) S x y := by
  obtain ⟨U,D,rfl,free,_,_⟩ := List.filter_eq_cons_iff.mp h
  refine ⟨L.length,U,D ++ L,?_,Set.disjoint_left.mpr (fun {z} hz m => free z hz ((hp z).mpr m))⟩
  rw [List.rotate_append_length_eq]
  simp

lemma clearLeft {L R T : List V} {S : Set V} {p : V → Bool}
    (hp : ∀ z, p z ↔ z ∈ S) (h : L.filter p = T ++ [y]) :
    ClearArc (L ++ x :: R) S y x := by
  have rev : L.reverse.filter p = y :: T.reverse := by simp [h]
  obtain ⟨U,D,eq,free,_,_⟩ := List.filter_eq_cons_iff.mp rev
  have el : L = D.reverse ++ y :: U.reverse := by
    simpa using congrArg List.reverse eq
  refine ⟨D.reverse.length,U.reverse,R ++ D.reverse,?_,?_⟩
  · rw [el,List.append_assoc,List.rotate_append_length_eq]
    simp
  · exact Set.disjoint_left.mpr (fun {z} hz m =>
      free z (List.mem_reverse.mp hz) ((hp z).mpr m))

lemma clearWrap {L R T : List V} {S : Set V} {p : V → Bool}
    (hp : ∀ z, p z ↔ z ∈ S) (h : L.filter p = y :: T) (r : R.filter p = []) :
    ClearArc (L ++ x :: R) S x y := by
  obtain ⟨U,D,rfl,free,_,_⟩ := List.filter_eq_cons_iff.mp h
  refine ⟨(U ++ y :: D).length,R ++ U,D,?_,?_⟩
  · rw [List.rotate_append_length_eq]
    simp
  · apply Set.disjoint_left.mpr
    intro z hz m
    rcases List.mem_append.mp hz with hr | hu
    · exact List.filter_eq_nil_iff.mp r z hr ((hp z).mpr m)
    · exact free z hu ((hp z).mpr m)

/-- Filtering at the roots leaves five possible cuts at an unmarked vertex. -/
lemma locate (nd : C.Nodup) (sub : [a,b,c,d].Sublist C)
    (mx : x ∈ C) (nr : x ∉ [a,b,c,d]) :
    ([b,x,d].Sublist C ∧ (ClearArc C {a,b,c,d} c x ∨ ClearArc C {a,b,c,d} x c)) ∨
    (¬[b,x,d].Sublist C ∧ (ClearArc C {a,b,c,d} a x ∨ ClearArc C {a,b,c,d} x a)) := by
  classical
  let S : Set V := {a,b,c,d}
  let p := fun z => decide (z ∈ S)
  have hp : ∀ z, p z ↔ z ∈ S := fun _ => decide_eq_true_iff
  have mark : ∀ z, p z ↔ z ∈ [a,b,c,d] := by simp [p,S]
  have ba : b ≠ a := fun e => (List.nodup_cons.mp (nd.sublist sub)).1 (by simp [e])
  have bx : b ≠ x := fun e => nr (by rw [← e]; simp)
  have dx : d ≠ x := fun e => nr (by rw [← e]; simp)
  obtain ⟨L,R,rfl⟩ := List.append_of_mem mx
  have eq := filtered nd sub p mark
  rw [List.filter_append,List.filter_cons_of_neg (mt (mark x).mp nr)] at eq
  have mid : [b,x,d].Sublist (L ++ x :: R) ↔ b ∈ L.filter p ∧ d ∈ R.filter p := by
    rw [between nd bx dx]
    simp [mark]
  rcases splitFour eq with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · exact .inr ⟨by simp [mid,l], .inr (clearRight hp r)⟩
  · exact .inr ⟨by simp [mid,l,ba], .inl (clearLeft (T := []) hp l)⟩
  · exact .inl ⟨by simp [mid,l,r], .inr (clearRight hp r)⟩
  · exact .inl ⟨by simp [mid,l,r], .inl (clearLeft (T := [a,b]) hp l)⟩
  · exact .inr ⟨by simp [mid,r], .inr (clearWrap hp l r)⟩

theorem ends (V : Type) [Finite V] (ct : ContractLaw V) (cp : CompressLaw V) :
    EndsLaw V := by
  intro G W C a b c d P Q h hp hq hd alt
  obtain ⟨I,rfl⟩ := hp.1
  obtain ⟨ma,mc,ca⟩ := routeFacts hp
  obtain ⟨mb,md,cb⟩ := routeFacts hq
  have position (x : V) (m : x ∈ I) :
      (G.Adj a x → [b,x,d].Sublist C) ∧ (G.Adj c x → ¬[b,x,d].Sublist C) := by
    have mx : x ∈ Entries (a :: (I ++ [c])) := by simp [Entries,m]
    have onC : x ∈ Entries C := alt.1.symm ▸ Set.mem_union_left (Entries Q) mx
    have out := Set.disjoint_left.mp hd mx
    have nr : x ∉ [a,b,c,d] := by
      have nd := List.nodup_cons.mp hp.2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl | rfl | rfl | rfl)
      · exact nd.1 (List.mem_append_left _ m)
      · exact out mb
      · exact nd.2.disjoint m (List.mem_singleton_self _)
      · exact out md
    have no (y : V) (my : y ∈ Entries (a :: (I ++ [c]))) (adj : G.Adj y x)
        (arc : ClearArc C {a,b,c,d} y x ∨ ClearArc C {a,b,c,d} x y) : False :=
      blocked ct cp h hp.2.2.1 hq.2.2.1 ca cb hd ma mc mb md (hp.2.2.1 my)
        (hp.2.2.1 mx) adj (fun _ => out) (fun _ => Set.disjoint_left.mp hd my)
        (.inr nr) (.inr (.inr arc))
    rcases locate h.1.2.1 h.2.1 onC nr with ⟨yes,arc⟩ | ⟨no',arc⟩
    · exact ⟨fun _ => yes, fun adj => (no c mc adj arc).elim⟩
    · exact ⟨fun adj => (no a ma adj arc).elim, fun _ => no'⟩
  cases I with
  | nil => exact .inl rfl
  | cons p J =>
    have first := (position p (List.mem_cons_self ..)).1
      (List.isChain_cons_cons.mp hp.2.2.2).1
    rcases List.eq_nil_or_concat J with rfl | ⟨K,q,eq⟩
    · have last : G.Adj p c :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hp.2.2.2).2).1
      exact ((position p (List.mem_cons_self ..)).2 last.symm first).elim
    · rw [List.concat_eq_append] at eq
      subst J
      have ch : ((a :: p :: K) ++ [q,c]).IsChain G.Adj := by
        simpa using hp.2.2.2
      have last : G.Adj q c := (List.isChain_append_cons_cons.mp ch).2.1
      exact .inr ⟨p,q,K,by simp,first,(position q (by simp)).2 last.symm⟩

end HadRoot.Cover
end

section
namespace HadRoot.Witness

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W : Set V}

private theorem fromHead {S : Set V} {a : V} {L : List V}
    (ch : (a :: L).IsChain G.Adj) (sub : Entries (a :: L) ⊆ S)
    (x : ↥S) (hx : x.val ∈ a :: L) :
    (G.induce S).Reachable ⟨a, sub List.mem_cons_self⟩ x := by
  induction L generalizing a with
  | nil =>
    have e : x.val = a := List.mem_singleton.mp hx
    exact (Subtype.ext e : x = ⟨a, sub List.mem_cons_self⟩) ▸ Reachable.rfl
  | cons b L ih =>
    rcases List.mem_cons.mp hx with e | h
    · exact (Subtype.ext e : x = ⟨a, sub List.mem_cons_self⟩) ▸ Reachable.rfl
    have sb : Entries (b :: L) ⊆ S := fun _ hy => sub (List.mem_cons_of_mem _ hy)
    exact (Adj.reachable (G := G.induce S)
      (u := ⟨a, sub List.mem_cons_self⟩) (v := ⟨b, sb List.mem_cons_self⟩)
      (show G.Adj a b from (List.isChain_cons_cons.mp ch).1)).trans
        (ih ch.tail sb h)

private theorem connected {L : List V} (ch : L.IsChain G.Adj) (ne : L ≠ []) :
    (G.induce (Entries L)).Connected := by
  cases L with
  | nil => contradiction
  | cons a L =>
    apply (connected_iff_exists_forall_reachable _).mpr
    exact ⟨⟨a, List.mem_cons_self⟩, fun x => fromHead ch (Set.Subset.rfl) x x.property⟩

private theorem cut {L X Y : List V} {a b : V}
    (path : Route G W a b L) (eq : L = X ++ Y) (nx : X ≠ []) (ny : Y ≠ []) :
    Entries X ⊆ W ∧ Entries Y ⊆ W ∧ Disjoint (Entries X) (Entries Y) ∧
    a ∈ Entries X ∧ b ∈ Entries Y ∧ (G.induce (Entries X)).Connected ∧
    (G.induce (Entries Y)).Connected ∧ Touch G (Entries X) (Entries Y) := by
  subst L
  obtain ⟨⟨I, e⟩, nd, sub, ch⟩ := path
  have ha : X.head nx = a := by
    rw [← List.head_append_left (l₂ := Y) nx, ← Option.some_inj, ← List.head?_eq_some_head, e]
    rfl
  have hb : Y.getLast ny = b := by
    rw [← List.getLast_append_right (l := X) ny, ← Option.some_inj,
      ← List.getLast?_eq_some_getLast, e]
    exact List.getLast?_eq_some_iff.mpr ⟨a :: I, rfl⟩
  refine ⟨fun _ hx => sub (List.mem_append.mpr (.inl hx)),
    fun _ hy => sub (List.mem_append.mpr (.inr hy)), Set.disjoint_left.mpr ?_,
    ha ▸ List.head_mem nx, hb ▸ List.getLast_mem ny,
    connected ch.left_of_append nx, connected ch.right_of_append ny,
    X.getLast nx, List.getLast_mem nx, Y.head ny, List.head_mem ny,
    ch.rel_getLast_head_of_append nx ny⟩
  exact fun x hx hy => (List.nodup_append.mp nd).2.2 x hx x hy rfl

-- Read the cycle starting at a and include the closing edge.
private theorem around {C : List V} {a : V} (ha : a ∈ C) (nd : C.Nodup)
    (len : 4 ≤ C.length) :
    ∃ D : List V, (a :: D).Nodup ∧ 3 ≤ D.length ∧
      (a :: (D ++ [a])).IsChain (fun x y => Rim C s(x,y)) := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  refine ⟨R ++ L, List.nodup_append_comm.mp nd, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at len ⊢
    omega
  let rel := fun x y => Rim (L ++ a :: R) s(x,y)
  have chain : (L ++ a :: R).IsChain rel := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y U T e
    exact ⟨x, y, rfl, Or.inl ⟨U, T, e⟩⟩
  obtain ⟨left, right⟩ := List.isChain_split.mp chain
  rw [List.append_assoc]
  apply right.append left
  intro x hx y hy
  have hy' : (L ++ a :: R).head? = some y := by cases L <;> exact hy
  obtain ⟨U, hu⟩ := List.getLast?_eq_some_iff.mp (show (a :: R).getLast? = some x from hx)
  have e : L ++ a :: R = (L ++ U) ++ [x] := by rw [List.append_assoc, ← hu]
  rw [e] at hy' len
  refine ⟨x, y, rfl, Or.inr ?_⟩
  rw [e]
  generalize L ++ U = Z at len hy' ⊢
  cases Z with
  | nil => simp at len
  | cons z T =>
    have hzy : z = y := Option.some.inj hy'
    exact ⟨T, by rw [← hzy]; rfl⟩

-- The two neighbours of a are distinct. On their far sides are vertices
-- different from a, which may coincide when the cycle has length four.
private theorem neighbours {C : List V} {a : V} (ha : a ∈ C) (nd : C.Nodup)
    (len : 4 ≤ C.length) :
    ∃ s t u v, s ≠ t ∧ u ≠ a ∧ v ≠ a ∧ Rim C s(a,s) ∧ Rim C s(s,u) ∧
      Rim C s(v,t) ∧ Rim C s(t,a) := by
  obtain ⟨D, hd, hl, ch⟩ := around ha nd len
  cases D with
  | nil => simp at hl
  | cons s T =>
    have nt : T ≠ [] := by intro e; simp [e] at hl
    obtain ⟨M, hM⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast nt)
    generalize T.getLast nt = t at hM
    subst T
    have nm : M ≠ [] := by intro e; simp [e] at hl
    obtain ⟨na, hs⟩ := List.nodup_cons.mp hd
    have off : ∀ z ∈ M, z ≠ a := by
      intro z hz he
      subst z
      exact na (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hz)))
    have st : s ≠ t := by
      intro e
      exact (List.nodup_cons.mp hs).1 (by simp [e])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ch
    obtain ⟨has, rest⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨front, hta⟩ := List.isChain_cons_split.mp rest
    have mid := front.tail
    refine ⟨s, t, M.head nm, M.getLast nm, st, off _ (List.head_mem nm),
      off _ (List.getLast_mem nm), has, ?_, ?_, (List.isChain_cons_cons.mp hta).1⟩
    · have ini : ([s] ++ M).IsChain (fun x y => Rim C s(x,y)) :=
        (show (([s] ++ M) ++ [t]).IsChain _ from front).left_of_append
      exact ini.rel_getLast_head_of_append (by simp) nm
    · exact mid.rel_getLast_head_of_append nm (by simp)

private theorem sees {C P Q : List V} {a s u : V}
    (cy : Circuit G W C) (alt : Alternates C (a :: P) Q)
    (hu : u ≠ a) (r : Rim C s(a,s)) (r' : Rim C s(s,u)) :
    s ∈ Q ∧ Touch G {s} (Entries [a]) ∧ Touch G {s} (Entries P) := by
  have hs := (alt.2 a s r).mp List.mem_cons_self
  have hup := (alt.2 u s (by rw [Sym2.eq_swap]; exact r')).mpr hs
  exact ⟨hs, ⟨s, rfl, a, List.mem_cons_self, (show G.Adj a s from cy.2.2.2 _ r).symm⟩,
    ⟨s, rfl, u, (List.mem_cons.mp hup).resolve_left hu, cy.2.2.2 _ r'⟩⟩

theorem witness (V : Type) [Finite V] : WitnessLaw V := by
  intro G W C a b c d P Q cy roots path _ _ alt _
  obtain ⟨I, e⟩ := path.1
  subst P
  obtain ⟨s, t, u, v, st, ua, va, r, r', k, k'⟩ :=
    neighbours (roots.subset List.mem_cons_self) cy.2.1 roots.length_le
  obtain ⟨hs, sa, sb⟩ := sees cy alt ua r r'
  obtain ⟨ht, ta, tb⟩ := sees (s := t) cy alt va
    (by rw [Sym2.eq_swap]; exact k') (by rw [Sym2.eq_swap]; exact k)
  have path' : Route G (Entries (a :: (I ++ [c]))) a c (a :: (I ++ [c])) :=
    ⟨path.1, path.2.1, Set.Subset.rfl, path.2.2.2⟩
  obtain ⟨xa, xb, dis, ha, hc, ca, cb, ab⟩ :=
    cut (X := [a]) (Y := I ++ [c]) path' rfl (by simp) (by simp)
  exact ⟨_, _, xa, xb, dis, ha, hc, ca, cb, ab, s, hs, t, ht, st, sa, sb, ta, tb⟩

private theorem separate {Q : List V} {s t : V} (hs : s ∈ Q) (ht : t ∈ Q) (st : s ≠ t) :
    ∃ X Y : List V, Q = X ++ Y ∧ (s ∈ X ∧ t ∈ Y ∨ t ∈ X ∧ s ∈ Y) := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hs
  rcases List.mem_append.mp ht with h | h
  · exact ⟨L, s :: R, rfl, Or.inr ⟨h, List.mem_cons_self⟩⟩
  · exact ⟨L ++ [s], R, by simp, Or.inl ⟨by simp, (List.mem_cons.mp h).resolve_left st.symm⟩⟩

private theorem enlarge {A B : Set V} {s : V} (h : Touch G {s} A) (hs : s ∈ B) :
    Touch G A B := by
  obtain ⟨x, hx, y, hy, e⟩ := h
  exact ⟨y, hy, x, (Set.mem_singleton_iff.mp hx).symm ▸ hs, e.symm⟩

private theorem reverseTouch {A B : Set V} (h : Touch G A B) : Touch G B A := by
  obtain ⟨x, hx, y, hy, e⟩ := h
  exact ⟨y, hy, x, hx, e.symm⟩

private theorem assemble {A X B Y : Set V} {a b c d : V}
    (aw : A ⊆ W) (xw : X ⊆ W) (bw : B ⊆ W) (yw : Y ⊆ W)
    (ac : (G.induce A).Connected) (xc : (G.induce X).Connected)
    (bc : (G.induce B).Connected) (yc : (G.induce Y).Connected)
    (ha : a ∈ A) (hb : b ∈ X) (hc : c ∈ B) (hd : d ∈ Y)
    (ax : Disjoint A X ∧ Touch G A X) (ab : Disjoint A B ∧ Touch G A B)
    (ay : Disjoint A Y ∧ Touch G A Y) (bx : Disjoint B X ∧ Touch G B X)
    (xy : Disjoint X Y ∧ Touch G X Y) (by' : Disjoint B Y ∧ Touch G B Y) :
    Rooted G W ![a,b,c,d] := by
  have rev : ∀ {S T}, Disjoint S T ∧ Touch G S T → Disjoint T S ∧ Touch G T S :=
    fun h => ⟨h.1.symm, reverseTouch h.2⟩
  refine ⟨![A,X,B,Y], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact aw
    · exact xw
    · exact bw
    · exact yw
  · intro i
    fin_cases i
    · exact ac
    · exact xc
    · exact bc
    · exact yc
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ax
    · exact ab
    · exact ay
    · exact rev ax
    · exact (ne rfl).elim
    · exact rev bx
    · exact xy
    · exact rev ab
    · exact bx
    · exact (ne rfl).elim
    · exact by'
    · exact rev ay
    · exact rev xy
    · exact rev by'
    · exact (ne rfl).elim

theorem finish (V : Type) [Finite V] (wit : WitnessLaw V) : FinishLaw V := by
  intro G W C a b c d P Q cy roots path route dis alt ends
  obtain ⟨A, B, ap, bp, dab, ha, hc, ac, bc, ab, s, hs, t, ht, st, sa, sb, ta, tb⟩ :=
    wit G W C a b c d P Q cy roots path route dis alt ends
  obtain ⟨X, Y, e, order⟩ := separate hs ht st
  have contacts : X ≠ [] ∧ Y ≠ [] ∧ Touch G A (Entries X) ∧ Touch G B (Entries X) ∧
      Touch G A (Entries Y) ∧ Touch G B (Entries Y) := by
    rcases order with ⟨sx, ty⟩ | ⟨tx, sy⟩
    · exact ⟨List.ne_nil_of_mem sx, List.ne_nil_of_mem ty,
        enlarge sa sx, enlarge sb sx, enlarge ta ty, enlarge tb ty⟩
    · exact ⟨List.ne_nil_of_mem tx, List.ne_nil_of_mem sy,
        enlarge ta tx, enlarge tb tx, enlarge sa sy, enlarge sb sy⟩
  obtain ⟨nx, ny, ax, bx, ay, by'⟩ := contacts
  obtain ⟨xw, yw, dxy, hb, hd, xc, yc, xy⟩ := cut route e nx ny
  subst Q
  have xq : Entries X ⊆ Entries (X ++ Y) := fun _ h => List.mem_append.mpr (.inl h)
  have yq : Entries Y ⊆ Entries (X ++ Y) := fun _ h => List.mem_append.mpr (.inr h)
  exact assemble (ap.trans path.2.2.1) xw (bp.trans path.2.2.1) yw ac xc bc yc ha hb hc hd
    ⟨dis.mono ap xq, ax⟩ ⟨dab, ab⟩ ⟨dis.mono ap yq, ay⟩
    ⟨dis.mono bp xq, bx⟩ ⟨dxy, xy⟩ ⟨dis.mono bp yq, by'⟩

end HadRoot.Witness
end

section
namespace HadRoot.Force

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {S T W : Set V} {a b : V}

lemma propagate {p : V → Prop} {x y : W} (h : (G.induce W).Reachable x y)
    (hx : p x.val) (step : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → p i → p j) : p y.val := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | @tail i j _ e ih => exact step i i.property j j.property e ih

lemma one (G : SimpleGraph V) (a : V) : (G.induce ({a} : Set V)).Connected :=
  Connected.of_subsingleton

lemma flipTouch (h : Touch G S T) : Touch G T S := by
  obtain ⟨x, hx, y, hy, e⟩ := h
  exact ⟨y, hy, x, hx, e.symm⟩

lemma join (hs : (G.induce S).Connected) (ht : (G.induce T).Connected)
    (h : Touch G S T) : (G.induce (S ∪ T)).Connected := by
  obtain ⟨x, hx, y, hy, e⟩ := h
  exact connected_induce_union hs.preconnected ht.preconnected hx hy e

lemma grow (hs : (G.induce S).Connected) (ha : a ∈ S) (e : G.Adj a b) :
    (G.induce (insert b S)).Connected := by
  rw [← Set.singleton_union]
  exact join (one G b) hs ⟨b, rfl, a, ha, e.symm⟩

theorem split (V : Type) [Finite V] : SplitLaw V := by
  intro G W h a b c d _ l
  let F : Set (Set V) := {D | D ⊆ W ∧ ∃ P Q : Set V, P ∪ Q = D ∧ Disjoint P Q ∧
    (G.induce P).Connected ∧ (G.induce Q).Connected ∧ a ∈ P ∧ b ∈ P ∧ c ∈ Q ∧ d ∈ Q}
  have hf : F.Nonempty := by
    obtain ⟨P,Q,p,q,i,j,k,m⟩ := l
    exact ⟨P ∪ Q, Set.union_subset p q, P,Q,rfl,k,i,j,m⟩
  obtain ⟨D, ⟨dw,P,Q,rfl',pq,cp,cq,ap,bp,cc,dd⟩, mx⟩ :=
    Set.exists_max_image F Set.ncard (Set.toFinite _) hf
  subst D
  have aw := dw (Set.mem_union_left Q ap)
  suffices W ⊆ P ∪ Q from ⟨P,Q,Set.Subset.antisymm dw this,pq,cp,cq,ap,bp,cc,dd⟩
  intro y hy
  refine propagate (p := fun i => i ∈ P ∪ Q) (h ⟨a,aw⟩ ⟨y,hy⟩) (Or.inl ap) ?_
  intro i _ j jw e ij
  by_contra hj
  have jp : j ∉ P := fun m => hj (Or.inl m)
  have jq : j ∉ Q := fun m => hj (Or.inr m)
  have bad : insert j (P ∪ Q) ∉ F := fun m =>
    (Set.ncard_lt_ncard (Set.ssubset_insert hj)).not_ge (mx _ m)
  apply bad
  refine ⟨Set.insert_subset jw dw, ?_⟩
  rcases ij with ip | iq
  · exact ⟨insert j P,Q,Set.insert_union ..,Set.disjoint_insert_left.mpr ⟨jq,pq⟩,
      grow cp ip e,cq,Set.mem_insert_of_mem _ ap,Set.mem_insert_of_mem _ bp,cc,dd⟩
  · exact ⟨P,insert j Q,Set.union_insert ..,Set.disjoint_insert_right.mpr ⟨jp,pq⟩,
      cp,grow cq iq e,ap,bp,Set.mem_insert_of_mem _ cc,Set.mem_insert_of_mem _ dd⟩

end HadRoot.Force
end

section
namespace HadRoot.Force

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W X Z P Q R S : Set V} {x z u v : V}

-- Follow a walk from u until the first hit on X.
lemma tailSet (h : (G.induce P).Connected) (hu : u ∈ P) (hn : u ∉ X)
    (hx : x ∈ P) (hx' : x ∈ X) :
    ∃ U ⊆ P, (G.induce U).Connected ∧ u ∈ U ∧ Disjoint X U ∧ Touch G X U := by
  let goal := ∃ U ⊆ P, (G.induce U).Connected ∧ u ∈ U ∧ Disjoint X U ∧ Touch G X U
  let good := fun i => ∃ U ⊆ P, (G.induce U).Connected ∧ u ∈ U ∧ Disjoint X U ∧ i ∈ U
  have start : good u := ⟨{u}, Set.singleton_subset_iff.mpr hu, one G u, rfl,
    Set.disjoint_singleton_right.mpr hn,rfl⟩
  have step : ∀ i ∈ P, ∀ j ∈ P, G.Adj i j → goal ∨ good i → goal ∨ good j := by
    rintro i _ j jp e (done' | ⟨U,up,c,a,d,b⟩)
    · exact Or.inl done'
    by_cases jx : j ∈ X
    · exact Or.inl ⟨U,up,c,a,d,j,jx,i,b,e.symm⟩
    · exact Or.inr ⟨insert j U, Set.insert_subset jp up, grow c b e,
        Set.mem_insert_of_mem _ a, Set.disjoint_insert_right.mpr ⟨jx,d⟩, Set.mem_insert ..⟩
  rcases propagate (p := fun i => goal ∨ good i) (h.preconnected ⟨u,hu⟩ ⟨x,hx⟩)
      (.inr start) step with g | ⟨U,_,_,_,d,m⟩
  · exact g
  · exact (Set.disjoint_left.mp d hx' m).elim

structure Sides (G : SimpleGraph V) (W X Z : Set V) (u v : V) (P Q : Set V) : Prop where
  pw : P ⊆ W
  qw : Q ⊆ W
  cp : (G.induce P).Connected
  cq : (G.induce Q).Connected
  pq : Disjoint P Q
  xp : X ⊆ P
  zq : Z ⊆ Q
  up : u ∈ P
  vq : v ∈ Q

lemma Sides.rev (h : Sides G W X Z u v P Q) : Sides G W Z X v u Q P :=
  ⟨h.qw,h.pw,h.cq,h.cp,h.pq.symm,h.zq,h.xp,h.vq,h.up⟩

def Shared (G : SimpleGraph V) (W : Set V) (x z u v : V) (X Z : Set V) : Prop :=
  x ∈ X ∧ z ∈ Z ∧ (G.induce X).Connected ∧ (G.induce Z).Connected ∧
    ∃ P Q R S, Sides G W X Z u v P Q ∧ Sides G W X Z v u R S

lemma Shared.rev (h : Shared G W x z u v X Z) : Shared G W z x v u Z X := by
  obtain ⟨a,b,c,d,P,Q,R,S,f,g⟩ := h
  exact ⟨b,a,d,c,Q,P,S,R,f.rev,g.rev⟩

-- A first step leaving X along R must hit Q, since otherwise X can grow.
lemma exitTouch [Finite V] (a : x ∈ X) (b : z ∈ Z) (c : (G.induce X).Connected)
    (d : (G.induce Z).Connected) (f : Sides G W X Z u v P Q)
    (g : Sides G W X Z v u R S)
    (mx : ∀ Y, Shared G W x z u v Y Z → Y.ncard ≤ X.ncard) :
    Touch G X (Q \ Z) := by
  by_contra no
  have sub : v ∈ X := by
    refine propagate (p := fun i => i ∈ X)
      (g.cp.preconnected ⟨x,g.xp a⟩ ⟨v,g.up⟩) a ?_
    intro i _ j jr e ix
    by_contra jx
    have jz : j ∉ Z := fun m => Set.disjoint_left.mp g.pq jr (g.zq m)
    have jq : j ∉ Q := fun m => no ⟨i,ix,j,⟨m,jz⟩,e⟩
    apply (Set.ncard_lt_ncard (Set.ssubset_insert jx)).not_ge
    refine mx _ ⟨Set.mem_insert_of_mem _ a,b,grow c ix e,d,insert j P,Q,R,S,?_,?_⟩
    · exact ⟨Set.insert_subset (g.pw jr) f.pw,f.qw,grow f.cp (f.xp ix) e,f.cq,
        Set.disjoint_insert_left.mpr ⟨jq,f.pq⟩,Set.insert_subset (Set.mem_insert ..)
          (f.xp.trans (Set.subset_insert _ _)),f.zq,Set.mem_insert_of_mem _ f.up,f.vq⟩
    · exact ⟨g.pw,g.qw,g.cp,g.cq,g.pq,Set.insert_subset jr g.xp,g.zq,g.up,g.vq⟩
  exact Set.disjoint_left.mp f.pq (f.xp sub) f.vq

lemma packDiamond {U D : Set V} (xw : X ⊆ W) (zw : Z ⊆ W) (uw : U ⊆ W) (dw : D ⊆ W)
    (cx : (G.induce X).Connected) (cz : (G.induce Z).Connected)
    (cu : (G.induce U).Connected) (cd : (G.induce D).Connected)
    (xz : Disjoint X Z) (xu : Disjoint X U) (xd : Disjoint X D)
    (zu : Disjoint Z U) (zd : Disjoint Z D) (ud : Disjoint U D)
    (a : x ∈ X) (b : z ∈ Z) (e : u ∈ U) (f : v ∈ D)
    (i : Touch G X U) (j : Touch G X D) (k : Touch G Z U) (l : Touch G Z D) :
    Diamond G W x z u v := by
  refine ⟨![X,Z,U,D],?_,?_,?_,a,b,e,f,i,j,k,l⟩
  · intro t
    fin_cases t <;> assumption
  · intro t
    fin_cases t <;> assumption
  · intro t s ne
    fin_cases t <;> fin_cases s <;>
      first | exact (ne rfl).elim | assumption | apply Disjoint.symm; assumption

theorem diamond [Finite V] (G : SimpleGraph V) (W : Set V) (x z u v : V)
    (_four : FourIn W x z u v) (h : Link G W x u z v) (k : Link G W x v z u) :
    Diamond G W x z u v := by
  let F : Set (Set V × Set V) := {t | Shared G W x z u v t.1 t.2}
  have hf : F.Nonempty := by
    obtain ⟨P,Q,p,q,i,j,d,a,b,c,e⟩ := h
    obtain ⟨R,S,r,s,l,m,w,f,g,n,o⟩ := k
    exact ⟨({x},{z}),rfl,rfl,one G x,one G z,P,Q,R,S,
      ⟨p,q,i,j,d,Set.singleton_subset_iff.mpr a,Set.singleton_subset_iff.mpr c,b,e⟩,
      ⟨r,s,l,m,w,Set.singleton_subset_iff.mpr f,Set.singleton_subset_iff.mpr n,g,o⟩⟩
  obtain ⟨⟨X,Z⟩,hF,mx⟩ :=
    Set.exists_max_image F (fun t => t.1.ncard + t.2.ncard) (Set.toFinite _) hf
  change Shared G W x z u v X Z at hF
  obtain ⟨a,b,c,d,P,Q,R,S,f,g⟩ := hF
  obtain ⟨U,up,cu,uu,xu,i⟩ := tailSet f.cp f.up
    (fun m => Set.disjoint_left.mp g.pq (g.xp m) g.vq) (f.xp a) a
  obtain ⟨D,dq,cd,vd,zd,l⟩ := tailSet f.cq f.vq
    (fun m => Set.disjoint_left.mp g.pq g.up (g.zq m)) (f.zq b) b
  have f' : Sides G W X Z u v (X ∪ U) (Z ∪ D) := by
    have p := Set.union_subset f.xp up
    have q := Set.union_subset f.zq dq
    exact ⟨p.trans f.pw,q.trans f.qw,join c cu i,join d cd l,f.pq.mono p q,
      Set.subset_union_left,Set.subset_union_left,Or.inr uu,Or.inr vd⟩
  obtain ⟨t,tx,s,⟨szd,nz⟩,e⟩ := exitTouch a b c d f' g
    (fun Y hy => Nat.le_of_add_le_add_right (mx (Y,Z) hy))
  obtain ⟨t',tz,s',⟨sxu,nx⟩,e'⟩ := exitTouch b a d c f'.rev g.rev
    (fun Y hy => Nat.le_of_add_le_add_left (mx (X,Y) hy.rev))
  exact packDiamond (f.xp.trans f.pw) (f.zq.trans f.qw) (up.trans f.pw) (dq.trans f.qw)
    c d cu cd (f.pq.mono f.xp f.zq) xu (f.pq.mono f.xp dq) (f.pq.symm.mono f.zq up)
    zd (f.pq.mono up dq) a b uu vd i ⟨t,tx,s,szd.resolve_left nz,e⟩
    ⟨t',tz,s',sxu.resolve_left nx,e'⟩ l

end HadRoot.Force
end

section
namespace HadRoot.Force

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W X Z U D : Set V} {x z u v p q : V}

structure Frame (G : SimpleGraph V) (W : Set V) (x z u v : V) (X Z U D : Set V) : Prop where
  xw : X ⊆ W
  zw : Z ⊆ W
  uw : U ⊆ W
  dw : D ⊆ W
  cx : (G.induce X).Connected
  cz : (G.induce Z).Connected
  cu : (G.induce U).Connected
  cd : (G.induce D).Connected
  xz : Disjoint X Z
  xu : Disjoint X U
  xd : Disjoint X D
  zu : Disjoint Z U
  zd : Disjoint Z D
  ud : Disjoint U D
  ax : x ∈ X
  az : z ∈ Z
  au : u ∈ U
  av : v ∈ D
  txu : Touch G X U
  txd : Touch G X D
  tzu : Touch G Z U
  tzd : Touch G Z D

lemma Frame.swap (h : Frame G W x z u v X Z U D) : Frame G W x z v u X Z D U :=
  ⟨h.xw,h.zw,h.dw,h.uw,h.cx,h.cz,h.cd,h.cu,h.xz,h.xd,h.xu,h.zd,h.zu,h.ud.symm,
    h.ax,h.az,h.av,h.au,h.txd,h.txu,h.tzd,h.tzu⟩

lemma Frame.rev (h : Frame G W x z u v X Z U D) : Frame G W z x u v Z X U D :=
  ⟨h.zw,h.xw,h.uw,h.dw,h.cz,h.cx,h.cu,h.cd,h.xz.symm,h.zu,h.zd,h.xu,h.xd,h.ud,
    h.az,h.ax,h.au,h.av,h.tzu,h.tzd,h.txu,h.txd⟩

def Full (G : SimpleGraph V) (W : Set V) (x z u v : V) (U D : Set V) : Prop :=
  ∀ {Y T B C}, Frame G W x z u v Y T B C → U ∪ D ⊂ B ∪ C → False

lemma Full.swap (m : Full G W x z u v U D) : Full G W x z v u D U := by
  intro Y T B C h s
  rw [Set.union_comm D, Set.union_comm B] at s
  exact m h.swap s

lemma Full.rev (m : Full G W x z u v U D) : Full G W z x u v U D :=
  fun h => m h.rev

lemma chooseFrame [Finite V] (h : Diamond G W x z u v) :
    ∃ X Z U D, Frame G W x z u v X Z U D ∧ Full G W x z u v U D := by
  let F : Set (Set V) := {S | ∃ X Z U D, Frame G W x z u v X Z U D ∧ U ∪ D = S}
  have hf : F.Nonempty := by
    obtain ⟨B,w,c,d,a,b,e,f,i,j,k,l⟩ := h
    refine ⟨_,B 0,B 1,B 2,B 3,?_,rfl⟩
    exact ⟨w _,w _,w _,w _,c _,c _,c _,c _,d 0 1 (by decide),d 0 2 (by decide),
      d 0 3 (by decide),d 1 2 (by decide),d 1 3 (by decide),d 2 3 (by decide),
      a,b,e,f,i,j,k,l⟩
  obtain ⟨S,⟨X,Z,U,D,f,rfl⟩,mx⟩ := Set.exists_max_image F Set.ncard (Set.toFinite _) hf
  refine ⟨X,Z,U,D,f,?_⟩
  intro Y T B C g s
  exact (Set.ncard_lt_ncard s).not_ge (mx _ ⟨Y,T,B,C,g,rfl⟩)

-- If p and q are distinct, x can reach one while avoiding the other.
def Before (G : SimpleGraph V) (X : Set V) (x p q : V) : Prop :=
  ∃ E ⊆ X, (G.induce E).Connected ∧ x ∈ E ∧ p ∈ E ∧ q ∉ E

lemma eitherFirst (c : (G.induce X).Connected) (a : x ∈ X) (b : p ∈ X)
    (ne : p ≠ q) : Before G X x p q ∨ Before G X x q p := by
  by_cases xp : x = p
  · subst p
    exact Or.inl ⟨{x},Set.singleton_subset_iff.mpr a,one G x,rfl,rfl,ne.symm⟩
  by_cases xq : x = q
  · subst q
    exact Or.inr ⟨{x},Set.singleton_subset_iff.mpr a,one G x,rfl,rfl,ne⟩
  have xn : x ∉ ({p,q} : Set V) := by simp [xp,xq]
  obtain ⟨E,ex,ce,xe,d,t,ht,i,ie,e⟩ := tailSet c a xn b (Set.mem_insert p {q})
  rcases Set.mem_insert_iff.mp ht with rfl | hq
  · have nq : q ∉ E := Set.disjoint_left.mp d (by simp)
    exact Or.inl ⟨insert t E,Set.insert_subset b ex,grow ce ie e.symm,
      Set.mem_insert_of_mem _ xe,Set.mem_insert ..,by simp [ne.symm,nq]⟩
  · have eq : t = q := hq
    subst t
    have np : p ∉ E := Set.disjoint_left.mp d (by simp)
    by_cases qx : q ∈ X
    · exact Or.inr ⟨insert q E,Set.insert_subset qx ex,grow ce ie e.symm,
        Set.mem_insert_of_mem _ xe,Set.mem_insert ..,by simp [ne,np]⟩
    · exact Or.inl ⟨X,Set.Subset.rfl,c,a,b,qx⟩

-- If x reaches the U contact first, transfer the other arm to D.
lemma noArm (h : Frame G W x z u v X Z U D) (m : Full G W x z u v U D)
    (pu : ∃ i ∈ U, G.Adj p i) (qx : q ∈ X) (qd : ∃ j ∈ D, G.Adj q j)
    (first : Before G X x p q) : False := by
  obtain ⟨E,ex,ce,xe,pe,qe⟩ := first
  obtain ⟨T,tx,ct,qt,et,t⟩ := tailSet h.cx qx qe h.ax xe
  obtain ⟨i,iu,pi⟩ := pu
  obtain ⟨j,jd,qj⟩ := qd
  obtain ⟨a,ae,b,bt,ab⟩ := t
  obtain ⟨r,rz,s,sd,rs⟩ := h.tzd
  have g : Frame G W x z u v E Z U (D ∪ T) :=
    ⟨ex.trans h.xw,h.zw,h.uw,Set.union_subset h.dw (tx.trans h.xw),ce,h.cz,h.cu,
      join h.cd ct ⟨j,jd,q,qt,qj.symm⟩,h.xz.mono_left ex,h.xu.mono_left ex,
      Set.disjoint_union_right.mpr ⟨h.xd.mono_left ex,et⟩,h.zu,
      Set.disjoint_union_right.mpr ⟨h.zd,h.xz.symm.mono_right tx⟩,
      Set.disjoint_union_right.mpr ⟨h.ud,h.xu.symm.mono_right tx⟩,
      xe,h.az,h.au,Or.inl h.av,⟨p,pe,i,iu,pi⟩,⟨a,ae,b,Or.inr bt,ab⟩,
      h.tzu,⟨r,rz,s,Or.inl sd,rs⟩⟩
  apply m g
  refine ⟨Set.union_subset_union_right _ Set.subset_union_left, fun sub => ?_⟩
  exact Set.disjoint_left.mp (Set.disjoint_union_right.mpr ⟨h.xu,h.xd⟩) qx
    (sub (Or.inr (Or.inr qt)))

lemma samePoint (h : Frame G W x z u v X Z U D) (m : Full G W x z u v U D)
    (px : p ∈ X) (pu : ∃ i ∈ U, G.Adj p i) (qx : q ∈ X) (qd : ∃ j ∈ D, G.Adj q j) :
    p = q := by
  by_contra ne
  rcases eitherFirst h.cx h.ax px ne with first | first
  · exact noArm h m pu qx qd first
  · exact noArm h.swap m.swap qd px pu first

lemma gate (h : Frame G W x z u v X Z U D) (m : Full G W x z u v U D) :
    ∃ p ∈ X, ∀ y ∈ X, ∀ i ∈ U ∪ D, G.Adj i y → y = p := by
  obtain ⟨p,px,i,iu,pi⟩ := h.txu
  obtain ⟨q,qx,j,jd,qj⟩ := h.txd
  have eq := samePoint h m px ⟨i,iu,pi⟩ qx ⟨j,jd,qj⟩
  subst q
  refine ⟨p,px,?_⟩
  rintro y yx t (tu | td) e
  · exact samePoint h m yx ⟨t,tu,e.symm⟩ px ⟨j,jd,qj⟩
  · exact samePoint h.swap m.swap yx ⟨t,td,e.symm⟩ px ⟨i,iu,pi⟩

lemma outside (h : Frame G W x z u v X Z U D) (m : Full G W x z u v U D)
    {i y : V} (iu : i ∈ U) (yw : y ∈ W) (yx : y ∉ X) (yz : y ∉ Z)
    (yd : y ∉ D) (e : G.Adj i y) : y ∈ U := by
  by_contra yu
  obtain ⟨a,ax,b,bu,ab⟩ := h.txu
  obtain ⟨r,rz,s,su,rs⟩ := h.tzu
  have g : Frame G W x z u v X Z (insert y U) D :=
    ⟨h.xw,h.zw,Set.insert_subset yw h.uw,h.dw,h.cx,h.cz,grow h.cu iu e,h.cd,h.xz,
      Set.disjoint_insert_right.mpr ⟨yx,h.xu⟩,h.xd,
      Set.disjoint_insert_right.mpr ⟨yz,h.zu⟩,h.zd,
      Set.disjoint_insert_left.mpr ⟨yd,h.ud⟩,
      h.ax,h.az,Set.mem_insert_of_mem _ h.au,h.av,
      ⟨a,ax,b,Set.mem_insert_of_mem _ bu,ab⟩,h.txd,
      ⟨r,rz,s,Set.mem_insert_of_mem _ su,rs⟩,h.tzd⟩
  apply m g
  rw [Set.insert_union]
  exact Set.ssubset_insert (fun hy => hy.elim yu yd)

lemma Frame.toLink (h : Frame G W x z u v X Z U D) {r : V} (hr : r ∈ U) :
    Link G W x z u r := by
  obtain ⟨i,iz,j,jd,ij⟩ := h.tzd
  exact ⟨(X ∪ D) ∪ Z,U,Set.union_subset (Set.union_subset h.xw h.dw) h.zw,h.uw,
    join (join h.cx h.cd h.txd) h.cz ⟨j,Or.inr jd,i,iz,ij.symm⟩,h.cu,
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h.xu,h.ud.symm⟩,h.zu⟩,
    Or.inl (Or.inl h.ax),Or.inr h.az,h.au,hr⟩

theorem force (V : Type) [Finite V] : ForceLaw V := by
  intro G W A _ rel x z u v four _ _ forbid l k
  obtain ⟨X,Z,U,D,h,m⟩ := chooseFrame (diamond G W x z u v four l k)
  obtain ⟨p,px,gx⟩ := gate h m
  obtain ⟨q,qz,gz⟩ := gate h.rev m.rev
  have pq : p ≠ q := fun eq => Set.disjoint_left.mp h.xz px (eq.symm ▸ qz)
  have small : ({p,q} : Set V).ncard < 3 := by rw [Set.ncard_pair pq]; decide
  have un : u ∉ ({p,q} : Set V) := by
    have up : u ≠ p := fun eq => Set.disjoint_left.mp h.xu px (eq ▸ h.au)
    have uq : u ≠ q := fun eq => Set.disjoint_left.mp h.zu qz (eq ▸ h.au)
    simp [up,uq]
  obtain ⟨r,ra,path⟩ := rel {p,q} small ⟨u,h.uw h.au,un⟩
  have hit : r.val ∈ U ∪ D := by
    refine propagate (p := fun t => t ∈ U ∪ D) path (Or.inl h.au) ?_
    intro i _ y hy e it
    have yx : y ∉ X := fun a => hy.2 (by simp [gx y a i it e])
    have yz : y ∉ Z := fun a => hy.2 (by simp [gz y a i it e])
    by_contra ny
    have yu : y ∉ U := fun a => ny (Or.inl a)
    have yd : y ∉ D := fun a => ny (Or.inr a)
    rcases it with iu | id'
    · exact yu (outside h m iu hy.1 yx yz yd e)
    · exact yd (outside h.swap m.swap id' hy.1 yx yz yu e)
  have rx : r.val ≠ x := fun eq =>
    Set.disjoint_left.mp (Set.disjoint_union_right.mpr ⟨h.xu,h.xd⟩) h.ax (eq ▸ hit)
  have rz : r.val ≠ z := fun eq =>
    Set.disjoint_left.mp (Set.disjoint_union_right.mpr ⟨h.zu,h.zd⟩) h.az (eq ▸ hit)
  obtain ⟨nu,nv⟩ := forbid r.val ra rx rz
  exact hit.elim (fun a => nu (h.toLink a)) (fun a => nv (h.swap.toLink a))

end HadRoot.Force
end

section
namespace HadRoot.Insert

variable {V : Type} {G : SimpleGraph V} {W : Set V}

theorem preconnected (h : Robust G W 2) : (G.induce W).Preconnected := by
  have eq : W \ ∅ = W := by ext; simp
  exact (congrArg (fun S : Set V => (G.induce S).Preconnected) eq).mp (h ∅ (by simp))

theorem restrictList {C D : List V} (hc : Crossless G W C) (hs : D.Sublist C) :
    Crossless G W D :=
  ⟨hc.1.sublist hs, fun _ hx => hc.2.1 (hs.subset hx),
    fun a b c d h => hc.2.2 a b c d (h.trans hs)⟩

theorem fourCases {a b c d : V} {F R : List V}
    (h : [a,b,c,d].Sublist (F ++ R)) :
    [a,b,c,d].Sublist R ∨
    a ∈ F ∧ [b,c,d].Sublist R ∨
    [a,b].Sublist F ∧ [c,d].Sublist R ∨
    [a,b,c].Sublist F ∧ d ∈ R ∨
    [a,b,c,d].Sublist F := by
  obtain ⟨l,r,e,hl,hr⟩ := List.sublist_append_iff.mp h
  rcases List.cons_eq_append_iff.mp e with ⟨rfl,rfl⟩ | ⟨l,rfl,e1⟩
  · exact .inl hr
  rcases List.cons_eq_append_iff.mp e1 with ⟨rfl,rfl⟩ | ⟨l,rfl,e2⟩
  · exact .inr (.inl ⟨List.singleton_sublist.mp hl,hr⟩)
  rcases List.cons_eq_append_iff.mp e2 with ⟨rfl,rfl⟩ | ⟨l,rfl,e3⟩
  · exact .inr (.inr (.inl ⟨hl,hr⟩))
  rcases List.cons_eq_append_iff.mp e3 with ⟨rfl,rfl⟩ | ⟨l,rfl,e4⟩
  · exact .inr (.inr (.inr (.inl ⟨hl,List.singleton_sublist.mp hr⟩)))
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e4.symm
  exact .inr (.inr (.inr (.inr hl)))

theorem combine (split : SplitLaw V) (pc : (G.induce W).Preconnected)
    {F D : List V} {z : V}
    (tailC : Crossless G W (z :: D))
    (one : ∀ a ∈ F, Crossless G W (a :: z :: D))
    (frontC : Crossless G W (F ++ [z]))
    (trip : ∀ a b c, [a,b,c].Sublist (F ++ [z]) →
      ∀ r ∈ D, ¬Link G W a c b r) :
    Crossless G W (F ++ z :: D) := by
  have left := restrictList frontC (List.sublist_append_left F [z])
  have nd : (F ++ z :: D).Nodup := by
    refine List.nodup_append.mpr ⟨left.1,tailC.1,?_⟩
    rintro a ha b hb rfl
    exact (List.nodup_cons.mp (one a ha).1).1 hb
  have sub : Entries (F ++ z :: D) ⊆ W := by
    intro t ht
    exact (List.mem_append.mp ht).elim (fun h => left.2.1 h) (fun h => tailC.2.1 h)
  refine ⟨nd,sub,?_⟩
  intro a b c d h link
  rcases fourCases h with hr | ⟨ha,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hd⟩ | hl
  · exact tailC.2.2 _ _ _ _ hr link
  · exact (one a ha).2.2 _ _ _ _ (hr.cons_cons a) link
  · have habz : [a,b,z].Sublist (F ++ [z]) := hl.append (List.Sublist.refl [z])
    rcases List.sublist_cons_iff.mp hr with hcd | ⟨r,e,hr'⟩
    · have mem (t : V) (ht : t ∈ [a,b,c,d]) : t ∈ W := sub (h.subset ht)
      have four : FourIn W a c b d := by
        have n := nd.sublist h
        simp at n
        exact ⟨by simp [n.1.1,n.1.2.1,n.1.2.2,Ne.symm n.2.1.1,n.2.1.2,n.2.2],
          mem a (by simp),mem c (by simp),mem b (by simp),mem d (by simp)⟩
      obtain ⟨P,Q,eq,dj,hp,hq,ha,hc,hb,hd⟩ := split G W pc a c b d four link
      have p : P ⊆ W := eq ▸ Set.subset_union_left
      have q : Q ⊆ W := eq ▸ Set.subset_union_right
      have hz : z ∈ P ∪ Q := eq.symm ▸ tailC.2.1 (by simp [Entries])
      rcases hz with hz | hz
      · exact trip a b z habz d (hcd.subset (by simp)) ⟨P,Q,p,q,hp,hq,dj,ha,hz,hb,hd⟩
      · exact (one a (hl.subset (by simp))).2.2 a z c d
          ((hcd.cons_cons z).cons_cons a) ⟨P,Q,p,q,hp,hq,dj,ha,hc,hz,hd⟩
    · cases e
      exact trip a b _ habz d (List.singleton_sublist.mp hr') link
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact frontC.2.2 _ _ _ _ (hl.append (List.Sublist.refl [_])) link
    · exact trip a b c (hl.trans (List.sublist_append_left ..)) d hd link
  · exact left.2.2 _ _ _ _ hl link

theorem ins (V : Type) [Finite V] (split : SplitLaw V) (sort : SortLaw V)
    (interval : IntervalLaw V) : InsertLaw V := by
  intro G W U x z D _ rob rel base sub dj single
  have hx : x ∈ Entries (x :: z :: D) := by simp [Entries]
  have hz : z ∈ Entries (x :: z :: D) := by simp [Entries]
  have xz : x ≠ z := fun e => (List.nodup_cons.mp base.1).1 (by simp [e])
  have ban (u) (hu : u ∈ U) (r) (hr : r ∈ Entries (x :: z :: D))
      (rx : r ≠ x) (rz : r ≠ z) : ¬Link G W x z u r := by
    have rd : r ∈ D := by simpa [Entries, rx, rz] using hr
    exact (single u hu).2.2 x u z r
      ((((List.singleton_sublist.mpr rd).cons_cons z).cons_cons u).cons_cons x)
  obtain ⟨L,eq,nd,links⟩ := sort G W _ U x z rob rel base.2.1 hx hz xz sub dj ban
  subst U
  have outside (u) (hu : u ∈ L) := Set.disjoint_left.mp dj (show u ∈ Entries L from hu)
  have nd' : (x :: (L ++ [z])).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd,by simp,?_⟩⟩
    · simp [xz, show x ∉ L from fun h => outside x h hx]
    · rintro a ha b hb rfl
      exact outside a ha ((List.mem_singleton.mp hb).symm ▸ hz)
  have pc := preconnected rob
  obtain ⟨front,trip⟩ := interval G W _ x z L pc rel base.2.1 sub dj (base.2.1 hx)
    (base.2.1 hz) nd' ban links
  refine ⟨L,rfl,combine (F := x :: L) split pc
    (restrictList base (List.sublist_cons_self x _)) ?_ front ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact base
    · exact restrictList (single a ha) (List.sublist_cons_self x _)
  · intro a b c h r hr
    have ra : r ∈ Entries (x :: z :: D) := by simp [Entries,hr]
    have out : r ∉ x :: (L ++ [z]) := by
      have hnd := base.1
      simp only [List.nodup_cons,List.mem_cons,not_or] at hnd
      have rx : r ≠ x := fun e => hnd.1.2 (e ▸ hr)
      have rz : r ≠ z := fun e => hnd.2.1 (e ▸ hr)
      simp [rx,rz,show r ∉ L from fun t => outside r t ra]
    exact trip a b c h r ra (fun e => out (h.subset (by simp [e])))
      (fun e => out (h.subset (by simp [e])))

variable {T : Set V}

/-- The pair B cannot be separated from its complementary pair by connected sides. -/
def Blocked (G : SimpleGraph V) (W S B : Set V) : Prop :=
  B ⊆ S ∧ B.ncard = 2 ∧
    ∀ P Q : Set V, P ⊆ W → Q ⊆ W → (G.induce P).Connected → (G.induce Q).Connected →
      Disjoint P Q → B ⊆ P → S \ B ⊆ Q → False

theorem twoBlocks (h : Ordered G W T) (size : T.ncard = 4) :
    ∃ B C, Blocked G W T B ∧ Blocked G W T C ∧ B ≠ C := by
  classical
  obtain ⟨L,rfl,cross⟩ := h
  have len : L.length = 4 := by
    have e : Entries L = (L.toFinset : Set V) := by ext; simp [Entries]
    rwa [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup cross.1] at size
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨t,l⟩⟩⟩⟩⟩ <;> try simp at len
  have nd := cross.1
  simp at nd
  have ban := cross.2.2 a b c d (.refl _)
  refine ⟨{a,c},{b,d},⟨?_,Set.ncard_pair nd.1.2.1,?_⟩,
    ⟨?_,Set.ncard_pair nd.2.1.2,?_⟩,?_⟩
  · simp [Set.insert_subset_iff,Entries]
  · intro P Q p q cp cq dj left right
    exact ban ⟨P,Q,p,q,cp,cq,dj,left (by simp),left (by simp),
      right (by simp [Entries,Ne.symm nd.1.1,nd.2.1.1]),
      right (by simp [Entries,Ne.symm nd.1.2.2,Ne.symm nd.2.2])⟩
  · simp [Set.insert_subset_iff,Entries]
  · intro P Q p q cp cq dj left right
    exact ban ⟨Q,P,q,p,cq,cp,dj.symm,
      right (by simp [Entries,nd.1.1,nd.1.2.2]),
      right (by simp [Entries,Ne.symm nd.2.1.1,nd.2.2]),left (by simp),left (by simp)⟩
  · intro eq
    have ha : a ∈ ({b,d} : Set V) := eq ▸ (show a ∈ ({a,c} : Set V) by simp)
    simp [nd.1.1,nd.1.2.2] at ha

def Unused (G : SimpleGraph V) (W T : Set V) : Prop :=
  ∃ B ⊆ T, B.ncard = 2 ∧ ∀ t : V, ¬Blocked G W (T \ {t}) B

theorem unusedSide {P Q : Set V} (sub : T ⊆ W)
    (eq : P ∪ Q = W) (dj : Disjoint P Q) (cp : (G.induce P).Connected)
    (cq : (G.induce Q).Connected) (size : (T ∩ P).ncard = 2) : Unused G W T := by
  refine ⟨T ∩ P,Set.inter_subset_left,size,?_⟩
  intro t bad
  apply bad.2.2 P Q (eq ▸ Set.subset_union_left) (eq ▸ Set.subset_union_right)
    cp cq dj Set.inter_subset_right
  rintro y ⟨⟨hy,_⟩,hn⟩
  have h : y ∈ P ∪ Q := eq.symm ▸ sub hy
  exact h.resolve_left (fun p => hn ⟨hy,p⟩)

theorem unusedLink [Finite V] (split : SplitLaw V) (pc : (G.induce W).Preconnected)
    (sub : T ⊆ W) (size : T.ncard = 5)
    {a b c d : V} (hin : FourIn T a b c d) (link : Link G W a b c d) :
    Unused G W T := by
  obtain ⟨nd,ha,hb,hc,hd⟩ := hin
  obtain ⟨P,Q,eq,dj,cp,cq,ap,bp,cq',dq⟩ := split G W pc a b c d
    ⟨nd,sub ha,sub hb,sub hc,sub hd⟩ link
  simp at nd
  have lp : 1 < (T ∩ P).ncard :=
    (Set.one_lt_ncard (s := T ∩ P)).mpr ⟨a,⟨ha,ap⟩,b,⟨hb,bp⟩,nd.1.1⟩
  have lq : 1 < (T ∩ Q).ncard :=
    (Set.one_lt_ncard (s := T ∩ Q)).mpr ⟨c,⟨hc,cq'⟩,d,⟨hd,dq⟩,nd.2.2⟩
  have sum := Set.ncard_union_eq
    (Disjoint.mono (show T ∩ P ⊆ P from Set.inter_subset_right)
      (show T ∩ Q ⊆ Q from Set.inter_subset_right) dj)
  rw [← Set.inter_union_distrib_left,eq,Set.inter_eq_self_of_subset_left sub,size] at sum
  by_cases h : (T ∩ P).ncard = 2
  · exact unusedSide sub eq dj cp cq h
  · exact unusedSide sub ((Set.union_comm Q P).trans eq) dj.symm cq cp (by omega)

theorem repeated [Finite V] (size : T.ncard = 5) (unused : Unused G W T)
    (four : LocalOrder G W T 4) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ B, Blocked G W (T \ {u}) B ∧ Blocked G W (T \ {v}) B := by
  classical
  obtain ⟨A,sub,card,avoid⟩ := unused
  have blocks (t : T) : ∃ B C, Blocked G W (T \ {t.val}) B ∧
      Blocked G W (T \ {t.val}) C ∧ B ≠ C := by
    have sz : (T \ {t.val}).ncard = 4 := by
      rw [Set.ncard_sdiff_singleton_of_mem t.property,size]
    exact twoBlocks (four _ Set.sdiff_subset sz) sz
  let f (i : T) := (blocks i).choose
  let g (i : T) := (blocks i).choose_spec.choose
  have h (i : T) : Blocked G W (T \ {i.val}) (f i) ∧
      Blocked G W (T \ {i.val}) (g i) ∧ f i ≠ g i :=
    (blocks i).choose_spec.choose_spec
  by_contra bad
  have uniq {i j : T} {B C : Set V} (hi : Blocked G W (T \ {i.val}) B)
      (hj : Blocked G W (T \ {j.val}) C) (eq : B = C) : i = j := by
    apply Subtype.ext
    by_contra ne
    subst C
    exact bad ⟨_,i.property,_,j.property,ne,B,hi,hj⟩
  have fi : Function.Injective f := fun i j => uniq (h i).1 (h j).1
  have gi : Function.Injective g := fun i j => uniq (h i).2.1 (h j).2.1
  have dj : Disjoint (Set.range f) (Set.range g) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    have e := uniq (h j).2.1 (h i).1 eq
    subst j
    exact (h i).2.2 eq.symm
  let pairs := {B ⊆ T | B.ncard = 2}
  have hit {t B} (b : Blocked G W (T \ {t}) B) : B ∈ pairs \ {A} := by
    refine ⟨⟨b.1.trans Set.sdiff_subset,b.2.1⟩,?_⟩
    rintro (rfl : B = A)
    exact avoid t b
  have incl : Set.range f ∪ Set.range g ⊆ pairs \ {A} := by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hit (h i).1
    · exact hit (h i).2.1
  have bound := Set.ncard_le_ncard incl
  have np : pairs.ncard = 10 := by
    unfold pairs
    rw [Set.ncard_powerset_ncard (Set.toFinite T),size]
    rfl
  rw [Set.ncard_union_eq dj,Set.ncard_range_of_injective fi,Set.ncard_range_of_injective gi,
    Nat.card_coe_set_eq,size,Set.ncard_sdiff_singleton_of_mem (show A ∈ pairs from ⟨sub,card⟩),
    np] at bound
  omega

theorem insertPair [Finite V] (insertLaw : InsertLaw V) (rob : Robust G W 4)
    {A U B : Set V} (sub : A ⊆ W) (us : U ⊆ W) (dj : Disjoint U A)
    (sz : A.ncard = 3) (bs : B ⊆ A) (bc : B.ncard = 2)
    (block : ∀ t ∈ U, Blocked G W (insert t A) B) :
    Ordered G W (U ∪ A) := by
  obtain ⟨x,z,xz,rfl⟩ := Set.ncard_eq_two.mp bc
  obtain ⟨r,hr,hout⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    (show ({x,z} : Set V).ncard < A.ncard by omega)
  have xr : x ≠ r := fun e => hout (by simp [e])
  have zr : z ≠ r := fun e => hout (by simp [e])
  have eq : Entries [x,z,r] = A := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite A)
    · intro t ht
      simp [Entries] at ht
      rcases ht with rfl | rfl | rfl
      · exact bs (by simp)
      · exact bs (by simp)
      · exact hr
    · have e : Entries [x,z,r] = insert x ({z,r} : Set V) := by ext; simp [Entries]
      rw [e,Set.ncard_insert_of_notMem (by simp [xz,xr]),Set.ncard_pair zr,sz]
  have base : Crossless G W [x,z,r] := by
    refine ⟨by simp [xz,xr,zr],eq.symm ▸ sub,?_⟩
    intro a b c d h
    have := h.length_le
    simp at this
  have rel : Relative G W (Entries [x,z,r]) 3 := by
    rw [eq]
    intro S hS y
    obtain ⟨a,ha,na⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
      (show S.ncard < A.ncard by omega)
    exact ⟨⟨a,sub ha,na⟩,ha,rob S (by omega) y _⟩
  have single (t) (ht : t ∈ U) : Crossless G W [x,t,z,r] := by
    have out := Set.disjoint_left.mp dj ht
    rw [← eq] at out
    simp [Entries] at out
    refine ⟨by simp [xz,xr,zr,Ne.symm out.1,out.2.1,out.2.2],?_,?_⟩
    · intro y hy
      simp [Entries] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact sub (bs (by simp))
      · exact us ht
      · exact sub (bs (by simp))
      · exact sub hr
    · intro a b c d h
      have e := h.eq_of_length rfl
      simp only [List.cons.injEq] at e
      obtain ⟨ea,eb,ec,ed,_⟩ := e
      subst a b c d
      rintro ⟨P,Q,p,q,cp,cq,dis,xp,zp,tq,rq⟩
      apply (block t ht).2.2 P Q p q cp cq dis
      · simp [Set.insert_subset_iff,xp,zp]
      · rw [← eq]
        intro y hy
        simp [Entries] at hy
        grind
  have small : Robust G W 2 := fun S h => rob S (by omega)
  obtain ⟨L,e,c⟩ := insertLaw G W U x z [r] (by simp) small rel base us
    (by rw [eq]; exact dj) single
  refine ⟨_,?_,c⟩
  rw [← e,← eq]
  ext
  simp [Entries]
  grind

theorem five (V : Type) [Finite V] (two : TwoLaw V) (split : SplitLaw V)
    (insertLaw : InsertLaw V) : FiveLaw V := by
  intro G W N rob _ sub four T tn size
  have small : Robust G W 2 := fun S h => rob S (by omega)
  have tw := tn.trans sub
  have unused : Unused G W T := by
    obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
      (Set.three_lt_ncard_iff (s := T)).mp (by omega)
    have nd : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
    rcases two G W small a b c d ⟨nd,tw ha,tw hb,tw hc,tw hd⟩ with h | h
    · exact unusedLink split (preconnected small) tw size
        ⟨by simp [ac,ab,ad,Ne.symm bc,cd,bd],ha,hc,hb,hd⟩ h
    · exact unusedLink split (preconnected small) tw size
        ⟨by simp [ad,ab,ac,Ne.symm bd,Ne.symm cd,bc],ha,hd,hb,hc⟩ h
  obtain ⟨u,hu,v,hv,uv,B,bu,bv⟩ := repeated size unused
    (fun S st => four S (st.trans tn))
  have us : ({u,v} : Set V) ⊆ T := by simp [Set.insert_subset_iff,hu,hv]
  have sz : (T \ {u,v}).ncard = 3 := by
    rw [Set.ncard_sdiff us,size,Set.ncard_pair uv]
  have bs : B ⊆ T \ {u,v} := by
    intro y hy
    exact ⟨(bu.1 hy).1,fun h => (Set.mem_insert_iff.mp h).elim (bu.1 hy).2 (bv.1 hy).2⟩
  have blocks (t) (ht : t ∈ ({u,v} : Set V)) : Blocked G W (insert t (T \ {u,v})) B := by
    rcases Set.mem_insert_iff.mp ht with et | ht
    · subst t
      have e : insert u (T \ {u,v}) = T \ {v} := by ext; simp; grind
      rw [e]
      exact bv
    · have et := Set.mem_singleton_iff.mp ht
      subst t
      have e : insert v (T \ {u,v}) = T \ {u} := by ext; simp; grind
      rw [e]
      exact bu
  have result := insertPair insertLaw rob (Set.sdiff_subset.trans tw) (us.trans tw)
    Set.disjoint_sdiff_right sz bs bu.2.1 blocks
  rwa [Set.union_sdiff_cancel us] at result

end HadRoot.Insert
end

section
namespace HadRoot.Anchor

variable {V : Type} {G : SimpleGraph V} {W N : Set V} {x z a b c d : V}

theorem flipEnds (h : ¬ Link G W x z a b) : ¬ Link G W x z b a := by
  rintro ⟨P,Q,hp,hq,cp,cq,dis,hx,hz,hb,ha⟩
  exact h ⟨P,Q,hp,hq,cp,cq,dis,hx,hz,ha,hb⟩

theorem turn (h : ¬ Link G W b d c a) : ¬ Link G W a c b d := by
  rintro ⟨P,Q,hp,hq,cp,cq,dis,ha,hc,hb,hd⟩
  exact h ⟨Q,P,hq,hp,cq,cp,dis.symm,hb,hd,hc,ha⟩

theorem moveEnd {L : List V} (h : AgreesAt G W (L ++ [a]) x z) :
    AgreesAt G W (a :: L) x z := by
  intro u v w t hs hx hz
  rcases List.cons_sublist_cons'.mp hs with sub | ⟨rfl,sub⟩
  · exact h _ _ _ _ (List.sublist_append_of_sublist_left sub) hx hz
  · apply turn
    apply h v w t u (sub.append_right [u])
    · simp only [List.mem_cons, List.not_mem_nil] at hx ⊢
      tauto
    · simp only [List.mem_cons, List.not_mem_nil] at hz ⊢
      tauto

theorem rotateAgree (L R : List V) (h : AgreesAt G W (L ++ R) x z) :
    AgreesAt G W (R ++ L) x z := by
  induction R using List.reverseRecOn generalizing L with
  | nil => simpa using h
  | append_singleton R a ih =>
    rw [← List.append_assoc] at h
    rw [List.append_assoc]
    exact ih (a :: L) (moveEnd h)

theorem cut {C : List V} (hc : C.Nodup) (hx : x ∈ C) :
    ∃ D : List V, (x :: D).Nodup ∧ Entries (x :: D) = Entries C ∧
      ∀ (J : SimpleGraph V) (U : Set V) u v,
      AgreesAt J U (x :: D) u v ↔ AgreesAt J U C u v := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hx
  have p := List.perm_append_comm (l₁ := L) (l₂ := x :: R)
  refine ⟨R ++ L, p.nodup_iff.mp hc, Set.ext fun _ => p.mem_iff.symm, ?_⟩
  exact fun _ _ _ _ => ⟨rotateAgree (x :: R) L, rotateAgree L (x :: R)⟩

def Bet (i j k : ℕ) : Prop := i < j ∧ j < k ∨ k < j ∧ j < i

theorem ranked [DecidableEq V] {D : List V} (h : D.Nodup) :
    D.Pairwise (fun u v => D.idxOf u < D.idxOf v) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa only [h.idxOf_getElem] using hij

theorem triple [DecidableEq V] {D : List V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hab : D.idxOf a < D.idxOf b) (hbc : D.idxOf b < D.idxOf c) :
    [a,b,c].Sublist D := by
  have h := List.map_getElem_sublist (l := D)
    (is := [⟨_,List.idxOf_lt_length_of_mem ha⟩, ⟨_,List.idxOf_lt_length_of_mem hb⟩,
      ⟨_,List.idxOf_lt_length_of_mem hc⟩])
    (by
      refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr hbc)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hab
      · rw [List.mem_singleton.mp ht]
        exact hab.trans hbc)
  change [D[D.idxOf a]'(List.idxOf_lt_length_of_mem ha),
    D[D.idxOf b]'(List.idxOf_lt_length_of_mem hb),
    D[D.idxOf c]'(List.idxOf_lt_length_of_mem hc)].Sublist D at h
  simpa only [List.getElem_idxOf] using h

theorem between [DecidableEq V] {D : List V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (h : Bet (D.idxOf a) (D.idxOf b) (D.idxOf c))
    (good : ∀ u v w, [u,v,w].Sublist D → ¬ Link G W x v u w) :
    ¬ Link G W x b a c := by
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact good _ _ _ (triple ha hb hc l r)
  · exact flipEnds (good _ _ _ (triple hc hb ha l r))

-- After cutting at x, the missing pairing identifies the middle of each triple.
def Chart (G : SimpleGraph V) (W : Set V) (x : V) (T : List V) (f : V → ℕ) : Prop :=
  Set.InjOn f (Entries T) ∧ ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w →
    (¬ Link G W x v u w ↔ Bet (f u) (f v) (f w))

theorem chart (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    {T : List V} (nd : (x :: T).Nodup) (mem : Entries (x :: T) ⊆ N)
    (ord : LocalOrder G W N (x :: T).length) : ∃ f, Chart G W x T f := by
  classical
  have card : (Entries (x :: T)).ncard = (x :: T).length := by
    have e : Entries (x :: T) = ↑(x :: T).toFinset := by ext; simp [Entries]
    rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
  obtain ⟨C,eq,hn,hw,ok⟩ := ord _ mem card
  have hx : x ∈ C := show x ∈ Entries C from eq.symm ▸ (show x ∈ Entries (x :: T) by simp [Entries])
  obtain ⟨D,hd,he,ag⟩ := cut hn hx
  have mt : ∀ u ∈ T, u ∈ D := by
    intro u hu
    have h : u ∈ Entries (x :: D) := by
      rw [he,eq]
      exact List.mem_cons_of_mem _ hu
    exact (List.mem_cons.mp h).resolve_left (by
      rintro rfl
      exact (List.nodup_cons.mp nd).1 hu)
  have good : ∀ u v w, [u,v,w].Sublist D → ¬ Link G W x v u w := by
    intro u v w hs
    have h := (ag G W x x).mpr (fun _ _ _ _ s _ _ => ok _ _ _ _ s)
    exact h x u v w (hs.cons_cons _) (by simp) (by simp)
  have inj : Set.InjOn (fun u => D.idxOf u) (Entries T) :=
    fun _ hu _ _ e => (List.idxOf_inj (mt _ hu)).mp e
  refine ⟨_, inj, ?_⟩
  intro u hu v hv w hw' uv uw vw
  have du := mt u hu
  have dv := mt v hv
  have dw := mt w hw'
  refine ⟨fun miss => ?_, fun h => between du dv dw h good⟩
  have xu : x ≠ u := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hu)
  have xv : x ≠ v := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hv)
  have xw : x ≠ w := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hw')
  have mw : ∀ t ∈ T, t ∈ W := fun _ h => sub (mem (List.mem_cons_of_mem _ h))
  have mx : x ∈ W := sub (mem (List.mem_cons_self ..))
  have l₁ := (two G W rob x u v w
    ⟨by simp [xu,xv,xw,uv,uw,vw], mx,mw u hu,mw v hv,mw w hw'⟩).resolve_left miss
  have l₂ := (two G W rob x w v u
    ⟨by simp [xu,xv,xw,uv.symm,uw.symm,vw.symm], mx,mw w hw',mw v hv,mw u hu⟩).resolve_left
      (flipEnds miss)
  have h₁ : ¬ Bet (D.idxOf u) (D.idxOf w) (D.idxOf v) := fun h => between du dw dv h good l₁
  have h₂ : ¬ Bet (D.idxOf w) (D.idxOf u) (D.idxOf v) := fun h => between dw du dv h good l₂
  have iuv : D.idxOf u ≠ D.idxOf v := fun e => uv (inj hu hv e)
  have iuw : D.idxOf u ≠ D.idxOf w := fun e => uw (inj hu hw' e)
  have ivw : D.idxOf v ≠ D.idxOf w := fun e => vw (inj hv hw' e)
  unfold Bet at *
  omega

end HadRoot.Anchor

namespace HadRoot.Anchor

variable {V : Type} {G : SimpleGraph V} {W N : Set V} {x z a b c : V} {C D : List V}

theorem front (nd : (x :: D).Nodup)
    (h : ∀ u v w, [u,v,w].Sublist D → z ∈ [x,u,v,w] → ¬ Link G W x v u w) :
    AgreesAt G W (x :: D) x z := by
  intro i j k l hs hx hz
  rcases List.cons_sublist_cons'.mp hs with sub | ⟨rfl,sub⟩
  · exact ((List.nodup_cons.mp nd).1 (sub.subset hx)).elim
  · exact h _ _ _ sub hz

theorem transfer [DecidableEq V] {f : V → ℕ} {T : List V}
    (ch : Chart G W x T f) (ag : AgreesAt G W (x :: D) x z)
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (ta : a ∈ T) (tb : b ∈ T) (tc : c ∈ T) (hz : z ∈ [a,b,c])
    (ab : D.idxOf a < D.idxOf b) (bc : D.idxOf b < D.idxOf c) :
    Bet (f a) (f b) (f c) := by
  have ne : ∀ u v, D.idxOf u < D.idxOf v → u ≠ v := by
    rintro u _ h rfl
    exact (Nat.lt_irrefl _ h)
  apply (ch.2 a ta b tb c tc (ne _ _ ab) (ne _ _ (ab.trans bc)) (ne _ _ bc)).mp
  exact ag _ _ _ _ ((triple ha hb hc ab bc).cons_cons x) (by simp) (List.mem_cons_of_mem _ hz)

-- The positions of z relative to u,v and to v,w force v between u and w.
theorem removeFront (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    (five : LocalOrder G W N 5) (eq : Entries (x :: D) = N)
    (nd : (x :: D).Nodup) (hz : z ∈ D) (ag : AgreesAt G W (x :: D) x z) :
    AgreesAt G W (x :: D) x x := by
  classical
  obtain ⟨nx,dn⟩ := List.nodup_cons.mp nd
  apply front nd
  intro u v w hs hx
  by_cases zz : z ∈ [u,v,w]
  · exact ag _ _ _ _ (hs.cons_cons x) hx (List.mem_cons_of_mem _ zz)
  have hu : u ∈ D := hs.subset (by simp)
  have hv : v ∈ D := hs.subset (by simp)
  have hw : w ∈ D := hs.subset (by simp)
  have sn := dn.sublist hs
  have inc : [z,u,v,w] ⊆ D := List.cons_subset.mpr ⟨hz,hs.subset⟩
  have nod : [x,z,u,v,w].Nodup := List.nodup_cons.mpr
    ⟨fun h => nx (inc h),List.nodup_cons.mpr ⟨zz,sn⟩⟩
  have mem : Entries [x,z,u,v,w] ⊆ N := by
    rw [← eq]
    exact List.cons_subset_cons _ inc
  obtain ⟨f,ch⟩ := chart two rob sub nod mem five
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    or_false, not_or] at sn
  apply (ch.2 u (by simp) v (by simp) w (by simp) sn.1.1 sn.1.2 sn.2.1).mpr
  have s := (ranked dn).sublist hs
  have uv : D.idxOf u < D.idxOf v := (List.pairwise_cons.mp s).1 v (by simp)
  have vw : D.idxOf v < D.idxOf w :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp s).2).1 w (by simp)
  have nz : ∀ t ∈ [u,v,w], D.idxOf z ≠ D.idxOf t := fun _ ht e =>
    zz ((List.idxOf_inj hz).mp e ▸ ht)
  rcases (nz v (by simp)).lt_or_gt with zv | vz
  · have h := transfer ch ag hz hv hw (by simp) (by simp) (by simp) (by simp) zv vw
    rcases (nz u (by simp)).lt_or_gt with zu | uz
    · have g := transfer ch ag hz hu hv (by simp) (by simp) (by simp) (by simp) zu uv
      unfold Bet at h g ⊢
      omega
    · have g := transfer ch ag hu hz hv (by simp) (by simp) (by simp) (by simp) uz zv
      unfold Bet at h g ⊢
      omega
  · have h := transfer ch ag hu hv hz (by simp) (by simp) (by simp) (by simp) uv vz
    rcases (nz w (by simp)).lt_or_gt with zw | wz
    · have g := transfer ch ag hv hz hw (by simp) (by simp) (by simp) (by simp) vz zw
      unfold Bet at h g ⊢
      omega
    · have g := transfer ch ag hv hw hz (by simp) (by simp) (by simp) (by simp) vw wz
      unfold Bet at h g ⊢
      omega

theorem removeSecond (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    (five : LocalOrder G W N 5) (eq : Entries C = N) (nd : C.Nodup)
    (hx : x ∈ N) (hz : z ∈ N) (xz : x ≠ z) (ag : AgreesAt G W C x z) :
    AgreesAt G W C x x := by
  obtain ⟨D,hd,he,h⟩ := cut nd (show x ∈ Entries C by rwa [eq])
  have e := he.trans eq
  have m : z ∈ Entries (x :: D) := by rwa [e]
  exact (h G W x x).mp (removeFront two rob sub five e hd
    ((List.mem_cons.mp m).resolve_left xz.symm) ((h G W x z).mpr ag))

theorem extend (V : Type) [Finite V] (two : TwoLaw V) : ExtendLaw V := by
  intro G W N rob sub five C eq nd x hx z hz xz ag
  have allx := removeSecond two rob sub five eq nd hx hz xz ag
  refine ⟨nd,eq.symm ▸ sub,?_⟩
  intro a b c d hs
  have ma : a ∈ [a,b,c,d] := by simp
  by_cases ax : a = x
  · subst a
    exact allx _ _ _ _ hs ma ma
  have ha : a ∈ N := by rw [← eq]; exact hs.subset ma
  have ag' : AgreesAt G W C a x := fun _ _ _ _ s _ m => allx _ _ _ _ s m m
  exact removeSecond two rob sub five eq nd ha hx ax ag' _ _ _ _ hs ma ma

end HadRoot.Anchor


namespace HadRoot.Anchor

variable {V : Type} {G : SimpleGraph V} {W N : Set V} {x z a b c : V}

-- Sorting by predecessor count avoids extending the relation outside S.
theorem sortedSet [Finite V] (S : Set V) (R : V → V → Prop)
    (irr : ∀ u, ¬ R u u)
    (total : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v ∨ R v u)
    (trans : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, R u v → R v w → R u w) :
    ∃ L : List V, Entries L = S ∧ L.Nodup ∧ L.Pairwise R := by
  classical
  let P := fun u => {v | v ∈ S ∧ R v u}
  have lt : ∀ u ∈ S, ∀ v ∈ S, R u v → (P u).ncard < (P v).ncard := by
    intro u hu v hv uv
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    exact ⟨fun _ h => ⟨h.1,trans _ h.1 u hu v hv h.2 uv⟩,
      fun sub => irr u (sub (show u ∈ P v from ⟨hu,uv⟩)).2⟩
  let cmp := fun u v => decide ((P u).ncard ≤ (P v).ncard)
  let T := (Set.toFinite S).toFinset.toList
  let L := T.mergeSort cmp
  have perm : L.Perm T := List.mergeSort_perm _ _
  have nd : L.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have e : Entries L = S := by
    ext u
    change u ∈ L ↔ _
    rw [perm.mem_iff]
    simp [T]
  have pw : L.Pairwise (fun u v => cmp u v = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · intro u v
      simp [cmp,le_total]
  refine ⟨L,e,nd,List.pairwise_of_forall_sublist ?_⟩
  intro u v hs
  have hu : u ∈ S := by rw [← e]; exact hs.subset (by simp)
  have hv : v ∈ S := by rw [← e]; exact hs.subset (by simp)
  have ne : u ≠ v := by simpa using nd.sublist hs
  exact (total u hu v hv ne).resolve_right fun vu =>
    (lt v hv u hu vu).not_ge (of_decide_eq_true (pw.forall_sublist hs))

def Near (G : SimpleGraph V) (W : Set V) (x z a b : V) : Prop :=
  a ≠ b ∧ ¬ Link G W x a z b

def Apart (G : SimpleGraph V) (W : Set V) (x z a b : V) : Prop :=
  a ≠ b ∧ ¬ Link G W x z a b

def Rest (N : Set V) (x z : V) : Set V := {u | u ∈ N ∧ x ≠ u ∧ z ≠ u}

theorem splitTriple {L R : List V} (hs : [a,b,c].Sublist (L ++ z :: R))
    (hz : z ∈ [a,b,c]) (hl : z ∉ L) (hr : z ∉ R) :
    (a = z ∧ [b,c].Sublist R) ∨ (b = z ∧ a ∈ L ∧ c ∈ R) ∨
      (c = z ∧ [a,b].Sublist L) := by
  obtain ⟨A,B,e,s,t⟩ := List.sublist_append_iff.mp hs
  have hB : z ∈ B := (List.mem_append.mp (e ▸ hz)).resolve_left (fun h => hl (s.subset h))
  cases A with
  | nil =>
    simp only [List.nil_append] at e
    subst B
    rcases List.cons_sublist_cons'.mp t with h | h
    · exact (hr (h.subset hB)).elim
    · exact Or.inl h
  | cons i A =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    cases A with
    | nil =>
      simp only [List.nil_append] at e
      subst B
      rcases List.cons_sublist_cons'.mp t with h | ⟨h,t'⟩
      · exact (hr (h.subset hB)).elim
      · exact Or.inr (Or.inl ⟨h,List.singleton_sublist.mp s,List.singleton_sublist.mp t'⟩)
    | cons j A =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have hz' : z ∈ [c] := e.symm ▸ (List.mem_append_right A hB)
      exact Or.inr (Or.inr ⟨(List.mem_singleton.mp hz').symm,
        ((List.nil_sublist A).cons_cons _ |>.cons_cons _).trans s⟩)

theorem assemble {L R : List V} (hx : x ∈ N) (hz : z ∈ N) (xz : x ≠ z)
    (cov : ∀ u, u ∈ L ∨ u ∈ R ↔ u ∈ Rest N x z)
    (dis : ∀ u ∈ L, u ∉ R)
    (nl : L.Nodup) (nr : R.Nodup)
    (pl : L.Pairwise (fun u v => Near G W x z v u))
    (pr : R.Pairwise (Near G W x z))
    (sep : ∀ u ∈ L, ∀ v ∈ R, Apart G W x z u v) :
    ∃ C : List V, Entries C = N ∧ C.Nodup ∧ AgreesAt G W C x z := by
  have l : ∀ u ∈ L, u ∈ Rest N x z := fun _ h => (cov _).mp (.inl h)
  have r : ∀ u ∈ R, u ∈ Rest N x z := fun _ h => (cov _).mp (.inr h)
  have zl : z ∉ L := fun h => (l z h).2.2 rfl
  have zr : z ∉ R := fun h => (r z h).2.2 rfl
  have nd : (x :: (L ++ z :: R)).Nodup := by
    rw [List.nodup_cons,List.nodup_append,List.nodup_cons]
    refine ⟨?_,nl,⟨zr,nr⟩,?_⟩
    · simp [xz,show x ∉ L from fun h => (l x h).2.1 rfl,
        show x ∉ R from fun h => (r x h).2.1 rfl]
    · intro u hu v hv e
      subst v
      exact (List.mem_cons.mp hv).elim (fun e => (l u hu).2.2 e.symm) (dis u hu)
  refine ⟨_,?_,nd,front nd ?_⟩
  · ext u
    change u ∈ x :: (L ++ z :: R) ↔ u ∈ N
    simp only [List.mem_cons,List.mem_append]
    have h := cov u
    change u ∈ L ∨ u ∈ R ↔ u ∈ N ∧ x ≠ u ∧ z ≠ u at h
    grind
  · intro u v w hs hm
    rcases splitTriple hs ((List.mem_cons.mp hm).resolve_left xz.symm) zl zr with
      ⟨rfl,s⟩ | ⟨rfl,hu,hw⟩ | ⟨rfl,s⟩
    · exact (pr.forall_sublist s).2
    · exact (sep _ hu _ hw).2
    · exact flipEnds (pl.forall_sublist s).2

theorem place {T : List V} {f : V → ℕ} (ch : Chart G W x T f)
    (hz : z ∈ T) (ha : a ∈ T) (hb : b ∈ T) (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b) :
    (Near G W x z a b ↔ Bet (f z) (f a) (f b)) ∧
    (Apart G W x z a b ↔ Bet (f a) (f z) (f b)) := by
  unfold Near Apart
  rw [and_iff_right ab,and_iff_right ab,ch.2 z hz a ha b hb za zb ab,
    ch.2 a ha z hz b hb za.symm ab zb]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem comparePair (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    (four : LocalOrder G W N 4) (hx : x ∈ N) (hz : z ∈ N) (xz : x ≠ z)
    (ha : a ∈ Rest N x z) (hb : b ∈ Rest N x z) (ab : a ≠ b) :
    (¬ Apart G W x z a b → Near G W x z a b ∨ Near G W x z b a) ∧
    (Near G W x z a b → ¬ Near G W x z b a) := by
  obtain ⟨ma,xa,za⟩ := ha
  obtain ⟨mb,xb,zb⟩ := hb
  have nd : [x,z,a,b].Nodup := by simp [xz,xa,xb,za,zb,ab]
  have mem : Entries [x,z,a,b] ⊆ N := by
    intro u h
    simp [Entries] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨f,ch⟩ := chart two rob sub nd mem four
  obtain ⟨p,q⟩ := place ch (by simp) (by simp) (by simp) za zb ab
  have r := (place ch (by simp) (by simp) (by simp) zb za ab.symm).1
  have nz : f z ≠ f a := fun e => za (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  have nw : f z ≠ f b := fun e => zb (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  have ne : f a ≠ f b := fun e => ab (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  rw [p,q,r]
  unfold Bet
  omega

theorem compareTriple (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    (five : LocalOrder G W N 5) (hx : x ∈ N) (hz : z ∈ N) (xz : x ≠ z)
    (ha : a ∈ Rest N x z) (hb : b ∈ Rest N x z) (hc : c ∈ Rest N x z)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (Near G W x z a b → Near G W x z b c → Near G W x z a c) ∧
    (Apart G W x z b c ↔ ¬ (Apart G W x z a b ↔ Apart G W x z a c)) := by
  obtain ⟨ma,xa,za⟩ := ha
  obtain ⟨mb,xb,zb⟩ := hb
  obtain ⟨mc,xc,zc⟩ := hc
  have nd : [x,z,a,b,c].Nodup := by simp [xz,xa,xb,xc,za,zb,zc,ab,ac,bc]
  have mem : Entries [x,z,a,b,c] ⊆ N := by
    intro u h
    simp [Entries] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨f,ch⟩ := chart two rob sub nd mem five
  obtain ⟨p,q⟩ := place ch (by simp) (by simp) (by simp) za zb ab
  obtain ⟨r,s⟩ := place ch (by simp) (by simp) (by simp) za zc ac
  obtain ⟨t,u⟩ := place ch (by simp) (by simp) (by simp) zb zc bc
  have na : f z ≠ f a := fun e => za (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  have nb : f z ≠ f b := fun e => zb (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  have nc : f z ≠ f c := fun e => zc (ch.1 (by simp [Entries]) (by simp [Entries]) e)
  rw [p,q,r,s,t,u]
  unfold Bet
  constructor
  · omega
  · rcases na.lt_or_gt with h | h <;> rcases nb.lt_or_gt with i | i <;>
      rcases nc.lt_or_gt with j | j <;> simp [h,i,j,h.not_gt,i.not_gt,j.not_gt]

-- Choose a reference point p. The two classes are distinguished by separation from p.
theorem partitionAt (two : TwoLaw V) (rob : Robust G W 2) (sub : N ⊆ W)
    (five : LocalOrder G W N 5) (hx : x ∈ N) (hz : z ∈ N) (xz : x ≠ z) :
    ∃ P : V → Prop, ∀ u ∈ Rest N x z, ∀ v ∈ Rest N x z,
      Apart G W x z u v ↔ ¬ (P u ↔ P v) := by
  by_cases h : (Rest N x z).Nonempty
  · obtain ⟨p,hp⟩ := h
    refine ⟨Apart G W x z p, ?_⟩
    intro u hu v hv
    have self : ∀ t, ¬ Apart G W x z t t := fun _ h => h.1 rfl
    by_cases uv : u = v
    · subst v
      simp [self]
    by_cases pu : p = u
    · subst u
      simp [self]
    by_cases pv : p = v
    · subst v
      simp only [self,iff_false,not_not]
      exact ⟨fun h => ⟨h.1.symm,flipEnds h.2⟩,fun h => ⟨h.1.symm,flipEnds h.2⟩⟩
    exact (compareTriple two rob sub five hx hz xz hp hu hv pu pv uv).2
  exact ⟨fun _ => False,fun u hu => (h ⟨u,hu⟩).elim⟩

theorem anchor (V : Type) [Finite V] (two : TwoLaw V) : AnchorLaw V := by
  classical
  intro G W N rob sub four five x hx z hz xz
  obtain ⟨P,side⟩ := partitionAt two rob sub five hx hz xz
  have trans : ∀ u ∈ Rest N x z, ∀ v ∈ Rest N x z, ∀ w ∈ Rest N x z,
      Near G W x z u v → Near G W x z v w → Near G W x z u w := by
    intro u hu v hv w hw uv vw
    by_cases uw : u = w
    · subst w
      exact ((comparePair two rob sub four hx hz xz hu hv uv.1).2 uv vw).elim
    exact (compareTriple two rob sub five hx hz xz hu hv hw uv.1 uw vw.1).1 uv vw
  have total : ∀ u ∈ Rest N x z, ∀ v ∈ Rest N x z, (P u ↔ P v) → u ≠ v →
      Near G W x z u v ∨ Near G W x z v u := by
    intro u hu v hv same ne
    exact (comparePair two rob sub four hx hz xz hu hv ne).1
      (fun h => (side u hu v hv).mp h same)
  let A := {u | u ∈ Rest N x z ∧ P u}
  let B := {u | u ∈ Rest N x z ∧ ¬ P u}
  obtain ⟨L,el,nl,pl⟩ := sortedSet A (fun u v => Near G W x z v u)
    (fun _ h => h.1 rfl)
    (fun u hu v hv => fun e =>
      (total u hu.1 v hv.1 (iff_of_true hu.2 hv.2) e).symm)
    (fun u hu v hv w hw uv vw => trans w hw.1 v hv.1 u hu.1 vw uv)
  obtain ⟨R,er,nr,pr⟩ := sortedSet B (Near G W x z)
    (fun _ h => h.1 rfl)
    (fun u hu v hv => total u hu.1 v hv.1 (iff_of_false hu.2 hv.2))
    (fun u hu v hv w hw => trans u hu.1 v hv.1 w hw.1)
  have l : ∀ u, u ∈ L ↔ u ∈ Rest N x z ∧ P u := fun u => Set.ext_iff.mp el u
  have r : ∀ u, u ∈ R ↔ u ∈ Rest N x z ∧ ¬ P u := fun u => Set.ext_iff.mp er u
  refine assemble hx hz xz ?_ ?_ nl nr pl pr ?_
  · intro u
    rw [l,r]
    tauto
  · exact fun u hu hv => ((r u).mp hv).2 ((l u).mp hu).2
  · intro u hu v hv
    obtain ⟨mu,pu⟩ := (l u).mp hu
    obtain ⟨mv,pv⟩ := (r v).mp hv
    exact (side u mu v mv).mpr fun e => pv (e.mp pu)

end HadRoot.Anchor
end

section
namespace HadRoot.Cut
open SimpleGraph
variable {V : Type}

private theorem rim_three (a b c : V) (e : Sym2 V) :
    Rim [a,b,c] e ↔ e = s(a,b) ∨ e = s(b,c) ∨ e = s(c,a) := by
  constructor
  · rintro ⟨x,y,rfl,⟨l,r,h⟩ | ⟨l,h⟩⟩
    · rcases l with _ | ⟨u, _ | ⟨v,l⟩⟩
      · simp at h
        simp [h]
      · simp at h
        simp [h]
      · have := congrArg List.length h
        simp at this
        omega
    · rcases l with _ | ⟨u, _ | ⟨v,l⟩⟩
      · simp at h
      · simp at h
        simp [h]
      · have := congrArg List.length h
        simp at this
  · rintro (rfl | rfl | rfl)
    · exact ⟨a,b,rfl,.inl ⟨[],[c],rfl⟩⟩
    · exact ⟨b,c,rfl,.inl ⟨[a],[],rfl⟩⟩
    · exact ⟨c,a,rfl,.inr ⟨[b],rfl⟩⟩

private theorem triangle_grad (a b c : V) (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (w : Sym2 V → ZMod 2) (hw : w s(a,b) + (w s(b,c) + w s(c,a)) = 0) :
    Gradient {e | Rim [a,b,c] e} w := by
  classical
  have double (u : ZMod 2) : u + u = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have eq : w s(b,c) = w s(a,b) + w s(c,a) := by
    apply add_left_cancel (a := w s(a,b) + w s(c,a))
    rw [double, add_assoc, add_comm (w s(c,a)), hw]
  refine ⟨fun x => if x = a then 0 else if x = b then w s(a,b) else w s(c,a), ?_⟩
  intro x y he
  rcases (rim_three a b c _).mp he with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [ha.symm,hb.symm,hc.symm, h,eq,add_comm]

theorem base (V : Type) [Finite V] : BaseLaw V := by
  classical
  intro G W C fr len
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,l⟩⟩⟩⟩ <;> simp at len
  obtain ⟨⟨_,nd,sub,_⟩,_,rel⟩ := fr
  have hnd := nd
  simp at hnd
  obtain ⟨⟨ha,hb⟩,hc⟩ := hnd
  have small : (Entries [a,b,c]).ncard < 4 := by
    have he : Entries [a,b,c] = {a,b,c} := by ext; simp [Entries]
    rw [he, Set.ncard_insert_of_notMem (by simp [ha,hb]), Set.ncard_pair hc]
    decide
  have all : W ⊆ Entries [a,b,c] := by
    intro x hx
    by_contra hn
    obtain ⟨y,hy,_⟩ := rel _ small ⟨x,hx,hn⟩
    exact y.property.2 hy
  let t : Finset (Sym2 V) := {s(a,b),s(b,c),s(c,a)}
  have ht (e : Sym2 V) : e ∈ t ↔ Rim [a,b,c] e := by simp [t,rim_three]
  refine ⟨1,fun _ => t,{e | Rim [a,b,c] e},fun _ =>
    ⟨a,sub (by simp [Entries]),b,sub (by simp [Entries]),c,sub (by simp [Entries]),
      nd,fun e => (ht e).trans (rim_three a b c e)⟩,?_,?_,?_,?_,?_⟩
  · exact fun e => ⟨fun h => ⟨0,(ht e).mpr h⟩,fun ⟨_,h⟩ => (ht e).mp h⟩
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    have h1 := all hx
    have h2 := all hy
    have hn := hxy.ne
    rw [Set.mem_ofPred_eq,rim_three]
    simp only [Entries,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      simp at *
  · intro e he
    have hu : {i : Fin 1 | e ∈ t} = {0} := by
      ext i
      exact iff_of_true ((ht e).mpr he) (Subsingleton.elim i 0)
    change {i : Fin 1 | e ∈ t}.ncard = 1
    rw [hu,Set.ncard_singleton]
  · exact fun _ he hn => (hn he).elim
  · intro w hw
    apply triangle_grad a b c ha hb hc w
    have h := hw 0
    simpa [t,Finset.sum_insert,Sym2.eq_iff,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc] using h

private theorem rotated {P : List V → Prop}
    (step : ∀ x D, P (x :: D) → P (D ++ [x])) (k : ℕ) (C : List V) (h : P C) :
    P (C.rotate k) := by
  induction k generalizing C with
  | zero => simpa
  | succ k ih =>
    cases C with
    | nil => simpa
    | cons a D => rw [List.rotate_cons_succ]; exact ih _ (step _ _ h)

private theorem rim_step (z : V) (D : List V) (e : Sym2 V) :
    Rim (D ++ [z]) e → Rim (z :: D) e := by
  rintro ⟨x,y,rfl,⟨l,r,h⟩ | ⟨l,h⟩⟩
  · refine ⟨x,y,rfl,?_⟩
    induction r using List.reverseRecOn with
    | nil =>
      change D ++ [z] = l ++ x :: [y] at h
      rw [← List.singleton_append (x := x), ← List.append_assoc] at h
      obtain ⟨rfl,hy⟩ := List.append_inj' h rfl
      obtain rfl := List.singleton_inj.mp hy
      exact .inr ⟨l,rfl⟩
    | append_singleton r u _ =>
      have he : D ++ [z] = (l ++ x :: y :: r) ++ [u] := by simpa using h
      have hd := List.append_inj_left' he rfl
      exact .inl ⟨z :: l,r,by rw [hd]; rfl⟩
  · have he : D ++ [z] = (y :: l) ++ [x] := h
    obtain ⟨hd,hz⟩ := List.append_inj' he rfl
    obtain rfl := List.singleton_inj.mp hz
    exact ⟨z,y,rfl,.inl ⟨[],l,by rw [hd]; rfl⟩⟩

private def InReach (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  ∃ (hu : u ∈ S) (hv : v ∈ S), (G.induce S).Reachable ⟨u,hu⟩ ⟨v,hv⟩

variable {G : SimpleGraph V} {S W : Set V} {u v w : V}

private theorem InReach.symm (h : InReach G S u v) : InReach G S v u := by
  obtain ⟨hu,hv,r⟩ := h
  exact ⟨hv,hu,r.symm⟩

private theorem InReach.trans (h : InReach G S u v) (h' : InReach G S v w) :
    InReach G S u w := by
  obtain ⟨hu,_,r⟩ := h
  obtain ⟨_,hw,r'⟩ := h'
  exact ⟨hu,hw,r.trans r'⟩

private theorem along (D : List V) (hs : Entries D ⊆ S)
    (adj : ∀ x y p q, D = p ++ x :: y :: q → G.Adj x y) :
    ∀ x ∈ D, ∀ y ∈ D, InReach G S x y := by
  induction D with
  | nil => simp
  | cons a D ih =>
    have ha := hs (show a ∈ Entries (a :: D) by simp [Entries])
    have hD : Entries D ⊆ S := fun _ h => hs (List.mem_cons_of_mem _ h)
    have tail := ih hD (fun x y p q h => adj x y (a :: p) q (by rw [h]; rfl))
    have join : ∀ y ∈ D, InReach G S a y := by
      cases D with
      | nil => simp
      | cons b L =>
        have hb := hD (show b ∈ Entries (b :: L) by simp [Entries])
        have ab : (G.induce S).Adj ⟨a,ha⟩ ⟨b,hb⟩ := adj a b [] L rfl
        have r : InReach G S a b := ⟨ha,hb,ab.reachable⟩
        exact fun y hy => r.trans (tail b (by simp) y hy)
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hxd <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨ha,ha,.rfl⟩
    · exact join _ hy
    · exact (join _ hxd).symm
    · exact tail _ hxd _ hy

private theorem arc {C D : List V} (circ : Circuit G W C) (k : ℕ)
    (p q : List V) (eq : C.rotate k = p ++ D ++ q) (T : Set V)
    (avoid : ∀ x ∈ D, x ∉ T) :
    ∀ x ∈ D, ∀ y ∈ D, InReach G (W \ T) x y := by
  apply along
  · intro x hx
    have hm : x ∈ C.rotate k := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    exact ⟨circ.2.2.1 (List.mem_rotate.mp hm),avoid _ hx⟩
  · intro x y l r h
    have rim := rotated (P := fun F => ∀ e, Rim F e → e ∈ G.edgeSet)
      (fun z F hh e he => hh e (rim_step z F e he)) k C circ.2.2.2
    exact rim _ ⟨x,y,rfl,.inl ⟨p ++ l,r ++ q,by simp [eq,h]⟩⟩

private theorem pieces {C L R : List V} {T : Set V} {x y : V}
    (circ : Circuit G W C) (k : ℕ) (a b : V) (eq : C.rotate k = a :: (L ++ b :: R))
    (at' : a ∈ T) (bt : b ∈ T) (hl : ∀ u ∈ L, u ∉ T) (hr : ∀ u ∈ R, u ∉ T)
    (hx : x ∈ C) (hy : y ∈ C) (xt : x ∉ T) (yt : y ∉ T)
    (ne : ¬InReach G (W \ T) x y) :
    L ≠ [] ∧ R ≠ [] ∧ ∀ l ∈ L, ∀ r ∈ R, ¬InReach G (W \ T) l r := by
  have loc (z : V) (hz : z ∈ C) (zt : z ∉ T) : z ∈ L ∨ z ∈ R := by
    have h : z ∈ C.rotate k := List.mem_rotate.mpr hz
    rw [eq] at h
    simpa [show z ≠ a from fun e => zt (e ▸ at'),show z ≠ b from fun e => zt (e ▸ bt)] using h
  have left := arc (D := L) circ k [a] (b :: R) (by simpa using eq) T hl
  have right := arc (D := R) circ k (a :: (L ++ [b])) [] (by simpa using eq) T hr
  rcases loc x hx xt with xl | xr <;> rcases loc y hy yt with yl | yr
  · exact (ne (left x xl y yl)).elim
  · exact ⟨List.ne_nil_of_mem xl,List.ne_nil_of_mem yr,fun l h r g j =>
      ne (((left x xl l h).trans j).trans (right r g y yr))⟩
  · exact ⟨List.ne_nil_of_mem yl,List.ne_nil_of_mem xr,fun l h r g j =>
      ne (((right x xr r g).trans j.symm).trans (left l h y yl))⟩
  · exact (ne (right x xr y yr)).elim

theorem cut (V : Type) [Finite V] : CutLaw V := by
  intro G W C fr _ bad
  obtain ⟨circ,_,rel⟩ := fr
  unfold Robust Preconnected at bad
  push Not at bad
  obtain ⟨T,ht,u,v,huv⟩ := bad
  obtain ⟨x,hx,ux⟩ := rel T (by omega) u
  obtain ⟨y,hy,vy⟩ := rel T (by omega) v
  have ne : ¬InReach G (W \ T) x.val y.val := by
    rintro ⟨_,_,r⟩
    exact huv ((ux.trans r).trans vy.symm)
  have hit (D : List V) (k : ℕ) (p : List V) (eq : C.rotate k = p ++ D)
      (dx : x.val ∈ D) (dy : y.val ∈ D) : ∃ z ∈ D, z ∈ T := by
    by_contra! avoid
    exact ne (arc (D := D) circ k p [] (by simpa using eq) T avoid _ dx _ dy)
  obtain ⟨a,ha,at'⟩ := hit C 0 [] (by simp) hx hy
  obtain ⟨P,Q,hpq⟩ := List.append_of_mem ha
  let k := P.length
  let D := Q ++ P
  have rot : C.rotate k = a :: D := by
    rw [hpq,List.rotate_append_length_eq]
    rfl
  have tail (z : ↥(W \ T)) (hz : z.val ∈ Entries C) : z.val ∈ D := by
    have h : z.val ∈ C.rotate k := List.mem_rotate.mpr hz
    rw [rot] at h
    exact (List.mem_cons.mp h).resolve_left (fun e => z.property.2 (e ▸ at'))
  obtain ⟨b,hb,bt⟩ := hit D k [a] rot (tail x hx) (tail y hy)
  obtain ⟨L,R,hd⟩ := List.append_of_mem hb
  have nd : (a :: D).Nodup := rot ▸ List.nodup_rotate.mpr circ.2.1
  obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
  have ab : a ≠ b := fun e => na (e ▸ hb)
  have et : {a,b} = T := Set.eq_of_subset_of_ncard_le
    (by simp [Set.insert_subset_iff,at',bt]) (by rw [Set.ncard_pair ab]; omega)
  rw [hd] at rot nd' na
  obtain ⟨_,nr,dj⟩ := List.nodup_append'.mp nd'
  simp only [List.mem_append,List.mem_cons,not_or] at na
  have hl (z : V) (hz : z ∈ L) : z ∉ T := by
    rw [← et]
    rintro (rfl | h)
    · exact na.1 hz
    · exact dj hz (List.mem_cons.mpr (.inl h))
  have hr (z : V) (hz : z ∈ R) : z ∉ T := by
    rw [← et]
    rintro (rfl | h)
    · exact na.2.2 hz
    · exact (List.nodup_cons.mp nr).1 ((Set.mem_singleton_iff.mp h) ▸ hz)
  obtain ⟨ln,rn,sep⟩ := pieces circ k a b rot at' bt hl hr hx hy x.property.2 y.property.2 ne
  refine ⟨k,a,b,L,R,rot,ab,ln,rn,?_⟩
  rw [et]
  intro X sub con
  by_contra! h
  obtain ⟨l,lx,ll⟩ := Set.not_disjoint_iff.mp h.1
  obtain ⟨r,rx,rr⟩ := Set.not_disjoint_iff.mp h.2
  exact sep _ ll _ rr ⟨sub lx,sub rx,(con ⟨l,lx⟩ ⟨r,rx⟩).map (G.induceHomOfLE sub).toHom⟩

private def NoCross (G : SimpleGraph V) (W : Set V) (C : List V) : Prop :=
  ∀ a b c d : V, [a,b,c,d].Sublist C → ¬Link G W a c b d

private theorem cross_step (x : V) (D : List V) (h : NoCross G W (x :: D)) :
    NoCross G W (D ++ [x]) := by
  intro a b c d sub link
  obtain ⟨l,r,eq,hl,hr⟩ := List.sublist_append_iff.mp sub
  rcases List.sublist_singleton.mp hr with rfl | rfl
  · rw [List.append_nil] at eq
    subst l
    exact h a b c d (hl.cons _) link
  · have e : [a,b,c] ++ [d] = l ++ [x] := eq
    obtain ⟨rfl,ex⟩ := List.append_inj' e rfl
    obtain rfl := List.singleton_inj.mp ex
    obtain ⟨P,Q,p,q,u,v,dj,ap,cp,bq,dq⟩ := link
    exact h _ _ _ _ (hl.cons_cons _) ⟨Q,P,q,p,v,u,dj.symm,dq,bq,ap,cp⟩

private theorem arc_cross {C L R : List V} {a b : V} {A : Set V} {k : ℕ}
    (fr : Frame G W C) (eq : C.rotate k = a :: (L ++ b :: R)) (sub : A ⊆ W)
    (inc : Entries (a :: (L ++ [b])) ⊆ A) :
    Crossless G A (a :: (L ++ [b])) := by
  have nd := (List.nodup_rotate (n := k)).mpr fr.1.2.1
  have nc := rotated (P := NoCross G W) cross_step k C fr.2.1.2.2
  have he : C.rotate k = (a :: (L ++ [b])) ++ R := by simp [eq]
  rw [he] at nd nc
  refine ⟨(List.nodup_append'.mp nd).1,inc,?_⟩
  rintro u v w z s ⟨P,Q,hp,hq,r⟩
  exact nc u v w z (List.sublist_append_of_sublist_left s)
    ⟨P,Q,hp.trans sub,hq.trans sub,r⟩

private theorem propagate {P : V → Prop} (h : InReach G S u v) (hu : P u)
    (step : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x → P y) : P v := by
  obtain ⟨su,sv,r⟩ := h
  suffices ∀ z : S, (G.induce S).Reachable ⟨u,su⟩ z → P z.val from this _ r
  intro z rz
  rw [reachable_iff_reflTransGen] at rz
  induction rz with
  | refl => exact hu
  | tail _ e ih => exact step _ (Subtype.property _) _ (Subtype.property _) e ih

private theorem extend_one {D : Set V} (h : InReach G D u v) (hw : w ∈ D)
    (e : G.Adj v w) : InReach G D u w := by
  obtain ⟨hu,hv,r⟩ := h
  have ed : (G.induce D).Adj ⟨v,hv⟩ ⟨w,hw⟩ := e
  exact ⟨hu,hw,r.trans ed.reachable⟩

private theorem connected_witness (h : InReach G S u v) :
    ∃ X : Set V, X ⊆ S ∧ (G.induce X).Connected ∧ u ∈ X ∧ v ∈ X := by
  let X := {z | InReach G S u z}
  have su := h.choose
  have xu : u ∈ X := ⟨su,su,.rfl⟩
  have get (x : X) : (G.induce X).Reachable ⟨u,xu⟩ x := by
    have r : InReach G S u x.val := x.property
    have h' := propagate (P := fun z => InReach G X u z) r ⟨xu,xu,.rfl⟩
      (fun _ _ _ hy e ih => extend_one ih (extend_one ih.choose_spec.choose hy e) e)
    exact h'.choose_spec.choose_spec
  let : Nonempty X := ⟨⟨u,xu⟩⟩
  have cx : (G.induce X).Connected := ⟨fun x y => (get x).symm.trans (get y)⟩
  exact ⟨X,fun _ hz => Exists.choose (Exists.choose_spec hz),cx,xu,h⟩

private theorem inherited {A N M : Set V} (rel : Relative G W N 4) (sub : A ⊆ W)
    (inc : ∀ x ∈ A, x ∈ N → x ∈ M)
    (closed : ∀ x ∈ A, x ∉ M → ∀ y ∈ W, G.Adj x y → y ∈ A) : Relative G A M 4 := by
  intro T ht x
  obtain ⟨y,hy,r⟩ := rel T ht ⟨x.val,sub x.property.1,x.property.2⟩
  by_contra fail
  have start : InReach G (W \ T) x.val y.val :=
    ⟨⟨sub x.property.1,x.property.2⟩,y.property,r⟩
  have fin : InReach G (A \ T) x.val y.val := by
    apply propagate (P := fun z => InReach G (A \ T) x.val z) start
      ⟨x.property,x.property,.rfl⟩
    intro p _ q hq e ih
    obtain ⟨hx,hp,rp⟩ := ih
    have np : p ∉ M := fun pm => fail ⟨⟨p,hp⟩,pm,rp⟩
    exact extend_one ⟨hx,hp,rp⟩ ⟨closed _ hp.1 np _ hq.1 e,hq.2⟩ e
  obtain ⟨_,ay,ry⟩ := fin
  exact fail ⟨⟨_,ay⟩,inc _ ay.1 hy,ry⟩

private def Side (W T : Set V) (P : V → Prop) : Set V :=
  {x | x ∈ W ∧ (x ∈ T ∨ P x)}

private theorem half [Finite V] {C L R : List V} {a b : V} {k : ℕ} {T : Set V}
    (fr : Frame G W C) (rot : C.rotate k = a :: (L ++ b :: R)) (te : T = {a,b})
    (nl : L ≠ []) (nr : R ≠ [])
    (P : V → Prop) (left : ∀ x ∈ L, P x) (right : ∀ x ∈ R, ¬P x)
    (stable : ∀ x ∈ W \ T, ∀ y ∈ W \ T, G.Adj x y → P x → P y) :
    Entries (a :: (L ++ [b])) ⊆ Side W T P ∧
    Subproblem G W (Side W T P) (a :: (L ++ [b])) := by
  have loc (x : V) : x ∈ Entries C ↔ x ∈ T ∨ x ∈ L ∨ x ∈ R := by
    change x ∈ C ↔ _
    rw [← List.mem_rotate (n := k),rot,te]
    simp only [List.mem_cons,List.mem_append,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have arcMem (x : V) : x ∈ Entries (a :: (L ++ [b])) ↔ x ∈ T ∨ x ∈ L := by
    simp [Entries,te,or_assoc,or_comm]
  have sub : Side W T P ⊆ W := fun _ h => h.1
  have inc : Entries (a :: (L ++ [b])) ⊆ Side W T P := by
    intro x hx
    have h := (arcMem x).mp hx
    exact ⟨fr.1.2.2.1 ((loc x).mpr (h.imp_right Or.inl)),h.imp_right (left _)⟩
  refine ⟨inc,Set.ncard_lt_ncard ⟨sub,?_⟩,?_,arc_cross fr rot sub inc,?_⟩
  · intro rev
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil R nr
    have nd : (a :: (L ++ b :: R)).Nodup := rot ▸ List.nodup_rotate.mpr fr.1.2.1
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have hb := (List.nodup_cons.mp (List.nodup_append'.mp ht).2.1).1
    have hw := fr.1.2.2.1 ((loc x).mpr (.inr (.inr hx)))
    rcases (rev hw).2 with h | h
    · rw [te,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ha (by simp [hx])
      · exact hb hx
    · exact right x hx h
  · cases L with
    | nil => contradiction
    | cons => simp only [List.length_cons,List.length_append]; omega
  · apply inherited fr.2.2 sub
    · intro x h hx
      apply (arcMem x).mpr
      rcases (loc x).mp hx with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact .inl (h.2.resolve_right (right x h'))
    · intro x h hn y hy e
      have xt : x ∉ T := fun t => hn ((arcMem x).mpr (.inl t))
      refine ⟨hy,or_iff_not_imp_left.mpr fun yt => ?_⟩
      exact stable x ⟨h.1,xt⟩ y ⟨hy,yt⟩ e (h.2.resolve_left xt)

private theorem edge_cover {T : Set V} {P : V → Prop}
    (stable : ∀ x ∈ W \ T, ∀ y ∈ W \ T, G.Adj x y → P x → P y) :
    EdgesOn G W ⊆ EdgesOn G (Side W T P) ∪ EdgesOn G (Side W T (fun x => ¬ P x)) := by
  rintro _ ⟨x,hx,y,hy,e,rfl⟩
  by_cases h : x ∈ T ∨ P x
  · by_cases g : y ∈ T ∨ P y
    · exact .inl ⟨x,⟨hx,h⟩,y,⟨hy,g⟩,e,rfl⟩
    · obtain ⟨yt,yn⟩ := not_or.mp g
      refine .inr ⟨x,⟨hx,or_iff_not_imp_left.mpr fun xt px => ?_⟩,y,⟨hy,.inr yn⟩,e,rfl⟩
      exact yn (stable _ ⟨hx,xt⟩ _ ⟨hy,yt⟩ e px)
  · obtain ⟨xt,xn⟩ := not_or.mp h
    refine .inr ⟨x,⟨hx,.inr xn⟩,y,⟨hy,or_iff_not_imp_left.mpr fun yt py => ?_⟩,e,rfl⟩
    exact xn (stable _ ⟨hy,yt⟩ _ ⟨hx,xt⟩ e.symm py)

theorem separate (V : Type) [Finite V] (law : CutLaw V) : SeparateLaw V := by
  intro G W C fr len bad
  obtain ⟨k,a,b,L,R,rot,ab,nl,nr,sep⟩ := law G W C fr len bad
  let T : Set V := {a,b}
  let P := fun x => x ∈ L ∨ ∃ z ∈ L, InReach G (W \ T) z x
  have nd : (a :: (L ++ b :: R)).Nodup := rot ▸ List.nodup_rotate.mpr fr.1.2.1
  have dj := (List.nodup_append'.mp (List.nodup_cons.mp nd).2).2.2
  have left : ∀ x ∈ L, P x := fun _ h => .inl h
  have right : ∀ x ∈ R, ¬P x := by
    rintro x hx (hl | ⟨z,hz,r⟩)
    · exact dj hl (List.mem_cons_of_mem _ hx)
    · obtain ⟨X,sub,con,xz,xx⟩ := connected_witness r
      rcases sep X sub con with h | h
      · exact Set.disjoint_left.mp h xz hz
      · exact Set.disjoint_left.mp h xx hx
  have stable : ∀ x ∈ W \ T, ∀ y ∈ W \ T, G.Adj x y → P x → P y := by
    rintro x hx y hy e (hl | ⟨z,hz,r⟩)
    · exact .inr ⟨x,hl,extend_one ⟨hx,hx,.rfl⟩ hy e⟩
    · exact .inr ⟨z,hz,extend_one r hy e⟩
  have rot' : C.rotate (k + (a :: L).length) = b :: (R ++ a :: L) := by
    rw [← List.rotate_rotate,rot]
    exact List.rotate_append_length_eq (a :: L) (b :: R)
  obtain ⟨ia,sa⟩ := half fr rot (T := T) rfl nl nr P left right stable
  obtain ⟨ib,sb⟩ := half fr rot' (T := T) (Set.pair_comm a b) nr nl (fun x => ¬P x)
    right (fun x hx hn => hn (left x hx))
    (fun x hx y hy e hn py => hn (stable y hy x hx e.symm py))
  refine ⟨Side W T P,Side W T (fun x => ¬P x),a,b,L,R,
    ⟨⟨k,rot⟩,ab,nl,nr,?_,?_,edge_cover stable,ia,ib⟩,sa,sb⟩
  · ext x
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases h : P x
      · exact .inl ⟨hx,.inr h⟩
      · exact .inr ⟨hx,.inr h⟩
  · change _ = T
    have tw : T ⊆ W := by
      intro x hx
      apply fr.1.2.2.1
      apply (List.mem_rotate (n := k)).mp
      rw [rot]
      simp [T] at hx
      rcases hx with rfl | rfl <;> simp
    ext x
    constructor
    · rintro ⟨⟨_,hx⟩,⟨_,hy⟩⟩
      by_contra hn
      exact (hy.resolve_left hn) (hx.resolve_left hn)
    · exact fun hx => ⟨⟨tw hx,.inl hx⟩,⟨tw hx,.inl hx⟩⟩

end HadRoot.Cut
end

section
namespace HadRoot.Glue

variable {V : Type}

/-- Edges along the path from x through L to y. -/
def Along (x : V) (L : List V) (y : V) (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u,v) ∧
    ((∃ l r : List V, x :: L = l ++ u :: v :: r) ∨
      (∃ l : List V, x :: L = l ++ [u] ∧ v = y))

theorem rim_cons (x : V) (L : List V) (e : Sym2 V) (hn : L ≠ []) :
    Rim (x :: L) e ↔ Along x L x e := by
  constructor
  · rintro ⟨u, v, he, h | ⟨l, h⟩⟩
    · exact ⟨u, v, he, Or.inl h⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨u, _, he, Or.inr ⟨_ :: l, rfl, rfl⟩⟩
  · rintro ⟨u, v, he, h | ⟨l, h, rfl⟩⟩
    · exact ⟨u, v, he, Or.inl h⟩
    · cases l with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact (hn rfl).elim
      | cons z l =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨_, _, he, Or.inr ⟨l, rfl⟩⟩

theorem along_nil (x y : V) (e : Sym2 V) : Along x [] y e ↔ e = s(x,y) := by
  constructor
  · rintro ⟨u, v, he, ⟨l, r, h⟩ | ⟨l, h, rfl⟩⟩
    · have hl := congrArg List.length h
      simp at hl
      omega
    · cases l with
      | nil => exact (List.cons.inj h).1.symm ▸ he
      | cons z l => simp at h
  · exact fun he => ⟨x, y, he, Or.inr ⟨[], rfl, rfl⟩⟩

theorem along_cons (x z : V) (L : List V) (y : V) (e : Sym2 V) :
    Along x (z :: L) y e ↔ e = s(x,z) ∨ Along z L y e := by
  constructor
  · rintro ⟨u, v, he, ⟨l, r, h⟩ | ⟨l, h, hv⟩⟩
    · cases l with
      | nil =>
        obtain ⟨rfl, h'⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h'
        exact Or.inl he
      | cons w l => exact Or.inr ⟨u, v, he, Or.inl ⟨l, r, (List.cons.inj h).2⟩⟩
    · cases l with
      | nil => simp at h
      | cons w l => exact Or.inr ⟨u, v, he, Or.inr ⟨l, (List.cons.inj h).2, hv⟩⟩
  · rintro (he | ⟨u, v, he, ⟨l, r, h⟩ | ⟨l, h, hv⟩⟩)
    · exact ⟨x, z, he, Or.inl ⟨[], L, rfl⟩⟩
    · exact ⟨u, v, he, Or.inl ⟨x :: l, r, congrArg (List.cons x) h⟩⟩
    · exact ⟨u, v, he, Or.inr ⟨x :: l, congrArg (List.cons x) h, hv⟩⟩

theorem along_split (x y z : V) (L R : List V) (e : Sym2 V) :
    Along x (L ++ y :: R) z e ↔ Along x L y e ∨ Along y R z e := by
  induction L generalizing x with
  | nil => rw [List.nil_append, along_cons, along_nil]
  | cons t L ih => rw [List.cons_append, along_cons, along_cons, ih, or_assoc]

theorem rim_rotate (C : List V) (k : ℕ) (e : Sym2 V) :
    Rim (C.rotate k) e ↔ Rim C e := by
  induction k generalizing C with
  | zero => simp
  | succ k ih =>
    cases C with
    | nil => simp
    | cons x L =>
      rw [List.rotate_cons_succ, ih]
      cases L with
      | nil => rfl
      | cons y L =>
        rw [List.cons_append, rim_cons, rim_cons, along_split, along_nil, along_cons, or_comm] <;> simp

theorem along_avoids (a b x : V) (L : List V) (hb : b ≠ a) (hx : x ≠ a)
    (hl : a ∉ L) : ¬ Along x L b s(a,b) := by
  induction L generalizing x with
  | nil => simp [along_nil, Ne.symm hx, Ne.symm hb]
  | cons z L ih =>
    obtain ⟨hz, ht⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    rw [along_cons]
    exact not_or.mpr ⟨by simp [Ne.symm hx, hz], ih z (Ne.symm hz) ht⟩

theorem along_no_chord (a b : V) (L : List V) (hab : a ≠ b)
    (hn : L ≠ []) (ha : a ∉ L) (hb : b ∉ L) : ¬ Along a L b s(a,b) := by
  cases L with
  | nil => exact (hn rfl).elim
  | cons z L =>
    obtain ⟨haz, ht⟩ := not_or.mp (mt List.mem_cons.mpr ha)
    have hbz : b ≠ z := fun h => hb (List.mem_cons.mpr (.inl h))
    rw [along_cons]
    exact not_or.mpr ⟨by simp [hbz, haz], along_avoids a b z L hab.symm (Ne.symm haz) ht⟩

theorem rim_arc (a b : V) (L R : List V) (e : Sym2 V) :
    Rim (a :: (L ++ b :: R)) e ↔ Along a L b e ∨ Along b R a e := by
  rw [rim_cons _ _ _ (by simp), along_split]

/-- Closing each arc adds exactly the chord, which is absent from the original rim. -/
theorem rim_split {C L R : List V} {a b : V} {k : ℕ} (hc : C.Nodup)
    (hr : C.rotate k = a :: (L ++ b :: R)) (hab : a ≠ b) (hl : L ≠ []) (hu : R ≠ []) :
    ¬ Rim C s(a,b) ∧
    ∀ e, Rim C e ∨ e = s(a,b) ↔
      Rim (a :: (L ++ [b])) e ∨ Rim (b :: (R ++ [a])) e := by
  have nd : (C.rotate k).Nodup := List.nodup_rotate.mpr hc
  rw [hr, List.nodup_cons, List.nodup_append, List.nodup_cons] at nd
  have ha := not_or.mp (mt List.mem_append.mpr nd.1)
  have hb : b ∉ L := fun h => nd.2.2.2 b h b (by simp) rfl
  constructor
  · rw [← rim_rotate C k, hr, rim_arc]
    refine not_or.mpr ⟨along_no_chord a b L hab hl ha.1 hb, ?_⟩
    rw [Sym2.eq_swap]
    exact along_no_chord b a R hab.symm hu nd.2.2.1.1 (fun h => ha.2 (by simp [h]))
  · intro e
    rw [← rim_rotate C k, hr, rim_arc, rim_arc, along_nil,
      rim_arc, along_nil, Sym2.eq_swap (a := b) (b := a)]
    constructor
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
    · rintro ((h | h) | (h | h))
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
      · exact .inr h

variable {m n : ℕ} {A B W : Set V} {a b : V}
  {E F : Set (Sym2 V)} {P : Fin m → Finset (Sym2 V)} {Q : Fin n → Finset (Sym2 V)}

def joinRows (P : Fin m → Finset (Sym2 V)) (Q : Fin n → Finset (Sym2 V))
    (i : Fin (m + n)) : Finset (Sym2 V) :=
  Sum.elim P Q (finSumFinEquiv.symm i)

theorem all_join (D : Finset (Sym2 V) → Prop) :
    (∀ i, D (joinRows P Q i)) ↔ (∀ i, D (P i)) ∧ ∀ i, D (Q i) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [joinRows, Equiv.symm_apply_apply, Sum.elim_inl] using
        h (finSumFinEquiv (Sum.inl i))
    · intro i
      simpa only [joinRows, Equiv.symm_apply_apply, Sum.elim_inr] using
        h (finSumFinEquiv (Sum.inr i))
  · rintro ⟨hp, hq⟩ i
    unfold joinRows
    cases finSumFinEquiv.symm i with
    | inl j => exact hp j
    | inr j => exact hq j

/-- Count indices, so repeated triangles retain their multiplicities. -/
theorem count_join (e : Sym2 V) :
    Count (joinRows P Q) e = Count P e + Count Q e := by
  let X := {i | e ∈ P i}
  let Y := {i | e ∈ Q i}
  let U : Set (Fin m ⊕ Fin n) := Sum.inl '' X
  let T : Set (Fin m ⊕ Fin n) := Sum.inr '' Y
  have hd : Disjoint U T := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    cases h
  have he : {i | e ∈ joinRows P Q i} = finSumFinEquiv.symm ⁻¹' (U ∪ T) := by
    ext i
    simp only [Set.mem_ofPred_eq, joinRows, Set.mem_preimage]
    cases finSumFinEquiv.symm i <;> simp [U, T, X, Y]
  unfold Count
  rw [he, Set.ncard_preimage_of_injective_subset_range finSumFinEquiv.symm.injective
    (fun i _ => finSumFinEquiv.symm.surjective i), Set.ncard_union_eq hd,
    Set.ncard_image_of_injective X Sum.inl_injective,
    Set.ncard_image_of_injective Y Sum.inr_injective]

theorem count_zero (hE : ∀ e, e ∈ E ↔ ∃ i, e ∈ P i) {e : Sym2 V} (h : e ∉ E) :
    Count P e = 0 := by
  unfold Count
  rw [Set.ncard_eq_zero]
  exact Set.eq_empty_of_forall_notMem (fun i hi => h ((hE e).mpr ⟨i, hi⟩))

theorem count_mem (hE : ∀ e, e ∈ E ↔ ∃ i, e ∈ P i) {e : Sym2 V} (h : Count P e = 1) :
    e ∈ E := by
  by_contra hn
  exact Nat.zero_ne_one ((count_zero hE hn).symm.trans h)

theorem tri_mono {t : Finset (Sym2 V)} (h : A ⊆ W) (ht : Triangle A t) : Triangle W t := by
  obtain ⟨x, hx, y, hy, z, hz, hnd, he⟩ := ht
  exact ⟨x, h hx, y, h hy, z, h hz, hnd, he⟩

def InteriorEdges (A : Set V) (E : Set (Sym2 V)) : Prop :=
  ∀ x y, s(x,y) ∈ E → x ∈ A ∧ y ∈ A ∧ x ≠ y

theorem tri_ends (ht : ∀ i, Triangle A (P i)) (hE : ∀ e, e ∈ E ↔ ∃ i, e ∈ P i) :
    InteriorEdges A E := by
  intro x y h
  obtain ⟨i, hi⟩ := (hE _).mp h
  obtain ⟨u, hu, v, hv, w, hw, hd, he⟩ := ht i
  simp at hd
  rcases (he _).mp hi with h' | h' | h' <;>
    rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, hd.1.1⟩
  · exact ⟨hv, hu, Ne.symm hd.1.1⟩
  · exact ⟨hv, hw, hd.2⟩
  · exact ⟨hw, hv, Ne.symm hd.2⟩
  · exact ⟨hw, hu, Ne.symm hd.1.2⟩
  · exact ⟨hu, hw, hd.1.2⟩

theorem only_common (h : A ∩ B = {a,b}) (hp : InteriorEdges A E) (hq : InteriorEdges B F) :
    ∀ e, e ∈ E → e ∈ F → e = s(a,b) := by
  refine Sym2.ind ?_
  intro x y he hf
  obtain ⟨hx, hy, hn⟩ := hp x y he
  obtain ⟨hx', hy', _⟩ := hq x y hf
  have mx : x ∈ A ∩ B := ⟨hx, hx'⟩
  have my : y ∈ A ∩ B := ⟨hy, hy'⟩
  rw [h, Set.mem_insert_iff, Set.mem_singleton_iff] at mx my
  rcases mx with hx | hx <;> rcases my with hy | hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact Sym2.eq_iff.mpr (.inl ⟨hx, hy⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨hx, hy⟩)
  · exact (hn (Eq.trans hx (Eq.symm hy))).elim

theorem gradient_union (h : A ∩ B = {a,b}) (hp : InteriorEdges A E) (hq : InteriorEdges B F)
    (he : s(a,b) ∈ E) (hf : s(a,b) ∈ F) (w : Sym2 V → ZMod 2)
    (hw : Gradient E w) (hw' : Gradient F w) : Gradient (E ∪ F) w := by
  classical
  obtain ⟨f, h₁⟩ := hw
  obtain ⟨g, h₂⟩ := hw'
  -- Matching at a forces a match at b because both gradients give the same chord label.
  let d := f a - g a
  have hd : d + d = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have shift (x y : V) : (g x + d) + (g y + d) = g x + g y := by
    rw [add_add_add_comm, hd, add_zero]
  have ha : f a = g a + d := by rw [add_comm, show d = f a - g a from rfl, sub_add_cancel]
  have hb : f b = g b + d := by
    apply add_left_cancel (a := f a)
    calc
      f a + f b = g a + g b := (h₁ _ _ he).symm.trans (h₂ _ _ hf)
      _ = f a + (g b + d) := by rw [ha, shift]
  let p (x : V) := if x ∈ A then f x else g x + d
  have onB (x : V) (hx : x ∈ B) : p x = g x + d := by
    dsimp only [p]
    split
    · rename_i hx'
      have hm : x ∈ A ∩ B := ⟨hx', hx⟩
      rw [h, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact ha
      · exact hb
    · rfl
  refine ⟨p, ?_⟩
  rintro x y (hx | hx)
  · obtain ⟨u, v, _⟩ := hp x y hx
    simpa only [p, if_pos u, if_pos v] using h₁ _ _ hx
  · obtain ⟨u, v, _⟩ := hq x y hx
    rw [onB x u, onB y v, shift]
    exact h₂ _ _ hx

theorem join_mem (hE : ∀ e, e ∈ E ↔ ∃ i, e ∈ P i) (hF : ∀ e, e ∈ F ↔ ∃ i, e ∈ Q i)
    (e : Sym2 V) : e ∈ E ∪ F ↔ ∃ i, e ∈ joinRows P Q i := by
  rw [Set.mem_union, hE, hF, ← not_iff_not]
  simp only [not_or, not_exists]
  exact (all_join (P := P) (Q := Q) (fun t => e ∉ t)).symm

theorem glue (V : Type) [Finite V] : GlueLaw V := by
  intro G W C A B a b L R hc hdiv hA hB
  obtain ⟨⟨k, hk⟩, hab, hl, hr, huw, hint, hed, _, _⟩ := hdiv
  obtain ⟨m, P, E, tp, he, subE, onceP, twiceP, gradP⟩ := hA
  obtain ⟨n, Q, F, tq, hf, subF, onceQ, twiceQ, gradQ⟩ := hB
  obtain ⟨hno, rims⟩ := rim_split hc hk hab hl hr
  have p := tri_ends tp he
  have q := tri_ends tq hf
  have common := only_common hint p q
  have ep : Count P s(a,b) = 1 :=
    onceP _ ⟨b, a, Sym2.eq_swap, Or.inr ⟨L, rfl⟩⟩
  have eq : Count Q s(a,b) = 1 :=
    onceQ _ ⟨a, b, rfl, Or.inr ⟨R, rfl⟩⟩
  have hp := count_mem he ep
  have hq := count_mem hf eq
  refine ⟨m + n, joinRows P Q, E ∪ F, ?_, join_mem he hf, ?_, ?_, ?_, ?_⟩
  · apply (all_join (Triangle W)).mpr
    rw [← huw]
    exact ⟨fun i => tri_mono Set.subset_union_left (tp i),
      fun i => tri_mono Set.subset_union_right (tq i)⟩
  · exact hed.trans (Set.union_subset_union subE subF)
  · intro e hc'
    have hn : e ≠ s(a,b) := by
      rintro rfl
      exact hno hc'
    rw [count_join]
    rcases (rims e).mp (.inl hc') with h | h
    · have h1 := onceP e h
      have h0 : e ∉ F := fun h' => hn (common e (count_mem he h1) h')
      rw [h1, count_zero hf h0]
    · have h1 := onceQ e h
      have h0 : e ∉ E := fun h' => hn (common e h' (count_mem hf h1))
      rw [h1, count_zero he h0]
  · intro e hu hn
    rw [count_join]
    by_cases h : e = s(a,b)
    · subst e
      rw [ep, eq]
    have hnot := not_or.mp (mt (rims e).mpr (not_or.mpr ⟨hn, h⟩))
    rcases hu with hu | hu
    · have h0 : e ∉ F := fun h' => h (common e hu h')
      rw [twiceP e hu hnot.1, count_zero hf h0]
    · have h0 : e ∉ E := fun h' => h (common e h' hu)
      rw [twiceQ e hu hnot.2, count_zero he h0]
  · intro w hw
    obtain ⟨h1, h2⟩ := (all_join (P := P) (Q := Q) (fun t => ∑ e ∈ t, w e = 0)).mp hw
    exact gradient_union hint p q hp hq w (gradP w h1) (gradQ w h2)

end HadRoot.Glue
end

section
namespace HadRoot.Peel

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W : Set V} {x y z : V} {D L : List V}
  {e : Sym2 V}

def Line (C : List V) (e : Sym2 V) : Prop :=
  ∃ a b : V, e = s(a,b) ∧ ∃ l r : List V, C = l ++ a :: b :: r

lemma lineCons : Line (x :: y :: D) e ↔ e = s(x,y) ∨ Line (y :: D) e := by
  constructor
  · rintro ⟨a,b,rfl,(_|⟨t,l⟩),r,h⟩
    · simp at h
      exact .inl (by rw [h.1,h.2.1])
    · exact .inr ⟨a,b,rfl,l,r,(List.cons.inj h).2⟩
  · rintro (rfl | ⟨a,b,rfl,l,r,h⟩)
    · exact ⟨x,y,rfl,[],D,rfl⟩
    · exact ⟨a,b,rfl,x::l,r,congrArg (x :: ·) h⟩

lemma lineOne : ¬Line [x] e := by
  rintro ⟨a,b,_,l,r,h⟩
  have eq := congrArg List.length h
  simp only [List.length_cons,List.length_append,List.length_nil] at eq
  omega

lemma lineEnd {C : List V} : Line (C ++ [x]) e ↔ Line C e ∨
    ∃ a : V, e = s(a,x) ∧ ∃ l : List V, C = l ++ [a] := by
  induction C with
  | nil =>
    have no : ¬ Line ([] : List V) e := by
      rintro ⟨a,b,_,l,r,h⟩
      simp at h
    simp [lineOne,no]
  | cons t C ih =>
    cases C with
    | nil =>
      simp [lineCons,lineOne]
      constructor
      · intro h
        exact ⟨t,h,[],rfl⟩
      · rintro ⟨a,rfl,(_|⟨v,l⟩),h⟩
        · simp at h
          rw [h]
        · simp at h
    | cons u C =>
      rw [List.cons_append,List.cons_append,lineCons,lineCons,← List.cons_append,ih,or_assoc]
      refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
      constructor
      · rintro ⟨a,rfl,l,h⟩
        exact ⟨a,rfl,t::l,congrArg (t :: ·) h⟩
      · rintro ⟨a,rfl,(_|⟨v,l⟩),h⟩
        · simp at h
        · exact ⟨a,rfl,l,(List.cons.inj h).2⟩

def Step (x : V) (L : List V) (z : V) (e : Sym2 V) : Prop :=
  Line (x :: (L ++ [z])) e

lemma stepNil : Step x [] z e ↔ e = s(x,z) := by
  simp [Step,lineCons,lineOne]

lemma stepCons : Step x (y :: L) z e ↔ e = s(x,y) ∨ Step y L z e := lineCons

lemma splitRim : Rim (x :: (L ++ z :: D)) e ↔ Step x L z e ∨ Step z D x e := by
  have eq : Rim (x :: (L ++ z :: D)) e ↔ Line ((x :: (L ++ z :: D)) ++ [x]) e := by
    rw [lineEnd]
    constructor
    · rintro ⟨a,b,rfl,h|⟨l,h⟩⟩
      · exact .inl ⟨a,b,rfl,h⟩
      · obtain ⟨rfl,_⟩ := List.cons.inj h
        exact .inr ⟨a,rfl,x::l,h⟩
    · rintro (⟨a,b,rfl,h⟩ | ⟨a,rfl,(_|⟨v,l⟩),h⟩)
      · exact ⟨a,b,rfl,.inl h⟩
      · simp at h
      · exact ⟨a,x,rfl,.inr ⟨l,congrArg (x :: ·) (List.cons.inj h).2⟩⟩
  rw [eq]
  clear eq
  -- Keep the closing vertex fixed when removing the first edge.
  suffices ∀ (M : List V) (a : V),
      Line ((a :: (M ++ z :: D)) ++ [x]) e ↔ Step a M z e ∨ Step z D x e from
    this L x
  intro M
  induction M with
  | nil => intro a; simp [Step,lineCons,lineOne]
  | cons b M h =>
    intro a
    rw [stepCons,or_assoc,← h]
    exact lineCons
lemma onLine {C : List V} (h : Line C e) {a : V} (ha : a ∈ e) : a ∈ C := by
  obtain ⟨u,v,rfl,l,r,rfl⟩ := h
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> simp

lemma stepInside (h : Step x L z e) (ne : L ≠ []) : ∃ u ∈ L, u ∈ e := by
  induction L generalizing x with
  | nil => contradiction
  | cons u L ih =>
    rcases stepCons.mp h with rfl | ht
    · exact ⟨u,by simp,by simp⟩
    by_cases hl : L = []
    · subst L
      rw [stepNil.mp ht]
      exact ⟨u,by simp,by simp⟩
    obtain ⟨v,hv,hve⟩ := ih ht hl
    exact ⟨v,List.mem_cons_of_mem _ hv,hve⟩

lemma apart (nd : (x :: (L ++ z :: D)).Nodup) (ne : D ≠ [])
    (s : Step x L z e) : ¬ Step z D x e := by
  intro h
  obtain ⟨u,hu,hue⟩ := stepInside h ne
  have hm : u ∈ x :: (L ++ [z]) := onLine s hue
  simp only [List.nodup_cons,List.mem_append,List.mem_cons,List.nodup_append] at nd
  simp at hm
  rcases hm with rfl | hl | rfl
  · exact nd.1 (.inr (.inr hu))
  · exact nd.2.2.2 u hl u (.inr hu) rfl
  · exact nd.2.2.1.1 hu

end HadRoot.Peel
end

section
namespace HadRoot.Peel

variable {V : Type} {W : Set V} {x y z : V} {D L : List V}
  {e : Sym2 V} {n : ℕ}

def push (t : Finset (Sym2 V)) (R : Fin n → Finset (Sym2 V)) :
    Fin (n+1) → Finset (Sym2 V) := Fin.cons t R

lemma pushAll (t : Finset (Sym2 V)) (R : Fin n → Finset (Sym2 V))
    (P : Finset (Sym2 V) → Prop) :
    (∀ i, P (push t R i)) ↔ P t ∧ ∀ i, P (R i) := by
  constructor
  · intro h
    exact ⟨by simpa [push] using h 0, fun i => by simpa [push] using h i.succ⟩
  · rintro ⟨ht,hr⟩ i
    induction i using Fin.cases with
    | zero => simpa [push] using ht
    | succ i => simpa [push] using hr i

lemma countPush [DecidableEq V] (t : Finset (Sym2 V)) (R : Fin n → Finset (Sym2 V))
    (e : Sym2 V) :
    Count (push t R) e = Count R e + if e ∈ t then 1 else 0 := by
  let A := Fin.succ '' {i | e ∈ R i}
  have ha : A.ncard = Count R e :=
    Set.ncard_image_of_injective _ (Fin.succ_injective _)
  have hz : (0 : Fin (n+1)) ∉ A := by simp [A]
  have eq : {i | e ∈ push t R i} = if e ∈ t then insert 0 A else A := by
    ext i
    induction i using Fin.cases with
    | zero => by_cases h : e ∈ t <;> simp [push,h,hz]
    | succ i => by_cases h : e ∈ t <;> simp [push,A,h]
  unfold Count at *
  rw [eq]
  split <;> simp [Set.ncard_insert_of_notMem hz,ha]

def tri [DecidableEq V] (y x z : V) : Finset (Sym2 V) := {s(y,x),s(x,z),s(z,y)}

lemma isTri [DecidableEq V] (hy : y ∈ W) (hx : x ∈ W) (hz : z ∈ W)
    (yx : y ≠ x) (yz : y ≠ z) (xz : x ≠ z) : Triangle W (tri y x z) := by
  exact ⟨y,hy,x,hx,z,hz,by simp [yx,yz,xz], fun e => by simp [tri]⟩

lemma spoke [DecidableEq V] (a : V) (yx : y ≠ x) (yz : y ≠ z) :
    s(y,a) ∈ tri y x z ↔ a = x ∨ a = z := by
  simp [tri,yx,yz]

lemma baseEdge [DecidableEq V] (h : y ∉ e) : e ∈ tri y x z ↔ e = s(x,z) := by
  have hx : e ≠ s(y,x) := by rintro rfl; simp at h
  have hz : e ≠ s(z,y) := by rintro rfl; simp at h
  simp [tri,hx,hz]

lemma forceNext [DecidableEq V] {w : Sym2 V → ZMod 2} {f : V → ZMod 2}
    (yx : y ≠ x) (yz : y ≠ z) (xz : x ≠ z)
    (ht : ∑ e ∈ tri y x z, w e = 0)
    (hx : w s(y,x) = f y + f x) (hz : w s(x,z) = f x + f z) :
    w s(y,z) = f y + f z := by
  have h1 : s(y,x) ∉ ({s(x,z),s(z,y)} : Finset (Sym2 V)) := by
    simp [yx,yz,xz]
  have h2 : s(x,z) ∉ ({s(z,y)} : Finset (Sym2 V)) := by
    simp [xz,yx.symm]
  rw [tri, Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton,
      hx,hz,Sym2.eq_swap (a := z) (b := y)] at ht
  exact (show ∀ a b c d : ZMod 2, a + b + (b + c + d) = 0 → d = a + c by decide)
    _ _ _ _ ht

def FanRows (W : Set V) (y x : V) (L : List V) (z : V)
    (R : Fin n → Finset (Sym2 V)) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Finset (Sym2 V)),
    (∀ i, Triangle W (S i)) ∧
    (∀ a, (a = x ∨ a = z → Count S s(y,a) = 1) ∧
      (a ∈ L → Count S s(y,a) = 2) ∧
      (a ∉ x :: (L ++ [z]) → Count S s(y,a) = 0)) ∧
    (∀ e, y ∉ e → (Step x L z e → Count S e = Count R e + 1) ∧
      (¬Step x L z e → Count S e = Count R e)) ∧
    ∀ w, Pass S w → Pass R w ∧
      ∀ f : V → ZMod 2, (∀ a b, Step x L z s(a,b) → w s(a,b) = f a + f b) →
        w s(y,x) = f y + f x → ∀ a ∈ x :: (L ++ [z]), w s(y,a) = f y + f a

lemma buildFan (R : Fin n → Finset (Sym2 V)) (hr : ∀ i, Triangle W (R i))
    (zero : ∀ a, Count R s(y,a) = 0) (hy : y ∈ W)
    (sub : Entries (x :: (L ++ [z])) ⊆ W)
    (nd : (y :: x :: (L ++ [z])).Nodup) : FanRows W y x L z R := by
  classical
  induction L generalizing x with
  | nil =>
    simp only [List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or] at nd
    have yx := nd.1.1
    have yz := nd.1.2
    have xz := nd.2.1
    let t := tri y x z
    refine ⟨n+1,push t R,(pushAll t R (Triangle W)).mpr
      ⟨isTri hy (sub (by simp [Entries])) (sub (by simp [Entries])) yx yz xz,hr⟩,?_,?_,?_⟩
    · intro a
      simp only [countPush,zero,t,spoke a yx yz,List.nil_append,List.mem_cons,
        List.not_mem_nil,or_false]
      grind
    · intro e he
      simp only [countPush,t,baseEdge he,stepNil]
      grind
    · intro w hw
      obtain ⟨ht,hpass⟩ := (pushAll t R (fun r => ∑ e ∈ r, w e = 0)).mp hw
      refine ⟨hpass,?_⟩
      intro f hf h a ha
      simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact h
      · exact forceNext yx yz xz ht h (hf _ _ (stepNil.mpr rfl))
  | cons u L ih =>
    have tailSub : Entries (u :: (L ++ [z])) ⊆ W :=
      fun _ h => sub (List.mem_cons_of_mem _ h)
    have tailNd : (y :: u :: (L ++ [z])).Nodup :=
      nd.sublist (((List.Sublist.refl _).cons x).cons_cons y)
    obtain ⟨m,S,hS,sp,bs,ps⟩ := ih tailSub tailNd
    simp only [List.cons_append,List.nodup_cons,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false,not_or] at nd
    have yx := nd.1.1
    have yu := nd.1.2.1
    have xu := nd.2.1.1
    have xL := nd.2.1.2.1
    have xz := nd.2.1.2.2
    let t := tri y x u
    refine ⟨m+1,push t S,(pushAll t S (Triangle W)).mpr
      ⟨isTri hy (sub (by simp [Entries])) (sub (by simp [Entries])) yx yu xu,hS⟩,?_,?_,?_⟩
    · intro a
      obtain ⟨i,j,k⟩ := sp a
      simp only [countPush,t,spoke a yx yu,List.mem_cons,List.cons_append,List.mem_append,
        List.not_mem_nil,or_false] at k ⊢
      grind
    · intro e he
      obtain ⟨i,j⟩ := bs e he
      have no : e = s(x,u) → ¬ Step u L z e := by
        rintro rfl h
        have h' : x ∈ u :: (L ++ [z]) := onLine h (by simp)
        simp [xu,xL,xz] at h'
      simp only [countPush,t,baseEdge he,stepCons]
      grind
    · intro w hw
      obtain ⟨ht,hpass⟩ := (pushAll t S (fun r => ∑ e ∈ r, w e = 0)).mp hw
      obtain ⟨pr,hf⟩ := ps w hpass
      refine ⟨pr,?_⟩
      intro f h h0 a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h0
      · exact hf f (fun a b hab => h a b (stepCons.mpr (.inr hab)))
          (forceNext yx yu xu ht h0 (h _ _ (stepCons.mpr (.inl rfl)))) a ha

end HadRoot.Peel
end

section
namespace HadRoot.Peel

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {W : Set V} {x y z : V} {D : List V}

lemma grow {P : Set V} {u : V} (hp : (G.induce P).Connected)
    (hu : u ∈ P) (he : G.Adj y u) : (G.induce (insert y P)).Connected := by
  let i := (G.induceHomOfLE (Set.subset_insert y P)).toHom
  let v : ↥P := ⟨u, hu⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨i v, ?_⟩
  rintro ⟨a, ha⟩
  rcases Set.mem_insert_iff.mp ha with rfl | h
  · exact Adj.reachable he.symm
  · exact (hp.preconnected v ⟨a,h⟩).map i

lemma swapSides {a b c d : V} (h : Link G W a b c d) : Link G W c d a b := by
  obtain ⟨P,Q,p,q,hp,hq,dis,ha,hb,hc,hd⟩ := h
  exact ⟨Q,P,q,p,hq,hp,dis.symm,hc,hd,ha,hb⟩

lemma liftLink {a b c u : V} (hy : y ∈ W) (he : G.Adj y u)
    (h : Link G (W \ {y}) u a b c) : Link G W y a b c := by
  obtain ⟨P,Q,p,q,hp,hq,dis,hu,ha,hb,hc⟩ := h
  refine ⟨insert y P,Q,Set.insert_subset hy (p.trans Set.sdiff_subset),
    q.trans Set.sdiff_subset,grow hp hu he,hq,?_,Set.mem_insert _ _,
    Set.mem_insert_of_mem _ ha,hb,hc⟩
  apply Set.disjoint_left.mpr
  intro t ht hq'
  rcases Set.mem_insert_iff.mp ht with rfl | h
  · exact (q hq').2 rfl
  · exact Set.disjoint_left.mp dis h hq'

lemma restrictLink {a b c d : V} (h : Link G (W \ {y}) a b c d) :
    Link G W a b c d := by
  obtain ⟨P,Q,p,q,h'⟩ := h
  exact ⟨P,Q,p.trans Set.sdiff_subset,q.trans Set.sdiff_subset,h'⟩

lemma noChord [Finite V] (h : Crossless G W (x :: y :: z :: D))
    (r : Robust G W 3) : Disjoint (Exposed G W x y z) (Entries (x :: z :: D)) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨⟨he,hu⟩,hne⟩ hm
  simp only [Entries, Set.mem_ofPred_eq, List.mem_cons] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  have hd := (hm.resolve_left hne.1).resolve_left hne.2
  have hs : [x,y,z,u].Sublist (x :: y :: z :: D) :=
    (((List.singleton_sublist.mpr hd).cons_cons z).cons_cons y).cons_cons x
  apply h.2.2 x y z u hs
  have hn := h.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have hx : x ∈ W \ {y,u} :=
    ⟨h.2.1 (by simp [Entries]),by simp [hn.1.1,Ne.symm hne.1]⟩
  have hz : z ∈ W \ {y,u} :=
    ⟨h.2.1 (by simp [Entries]),by simp [Ne.symm hn.2.1.1,Ne.symm hne.2]⟩
  have hy : y ∈ W := h.2.1 (by simp [Entries])
  have adj : G.Adj y u := he
  refine ⟨W \ {y,u}, {y,u}, Set.sdiff_subset, ?_, (connected_iff _).mpr ⟨r _ ?_,⟨⟨x,hx⟩⟩⟩,
    grow ?_ (Set.mem_singleton u) adj, Set.disjoint_sdiff_left, hx,hz,
    Set.mem_insert _ _,Set.mem_insert_of_mem _ rfl⟩
  · exact Set.insert_subset hy (Set.singleton_subset_iff.mpr hu)
  · rw [Set.ncard_pair adj.ne]
    decide
  · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton,⟨⟨u,rfl⟩⟩⟩

lemma oldCross (h : Crossless G W (x :: y :: z :: D)) :
    Crossless G (W \ {y}) (x :: z :: D) := by
  have sub : (x :: z :: D).Sublist (x :: y :: z :: D) :=
    ((List.Sublist.refl _).cons y).cons_cons x
  refine ⟨h.1.sublist sub, ?_,fun a b c d hs l => h.2.2 _ _ _ _ (hs.trans sub) (restrictLink l)⟩
  intro t ht
  refine ⟨h.2.1 (sub.subset ht), ?_⟩
  have hn := h.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  simp only [Entries,Set.mem_ofPred_eq,List.mem_cons] at ht
  change t ≠ y
  grind

lemma oneCross {u : V} (h : Crossless G W (x :: y :: z :: D))
    (he : G.Adj y u) (hu : u ∈ W) (hn : u ∉ Entries (x :: z :: D)) :
    Crossless G (W \ {y}) (x :: u :: z :: D) := by
  have o := oldCross h
  have hy : y ∈ W := h.2.1 (by simp [Entries])
  refine ⟨?_,?_,?_⟩
  · have nd := o.1
    simp only [Entries,Set.mem_ofPred_eq,List.mem_cons,not_or] at hn
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
    grind
  · intro a ha
    simp only [Entries,Set.mem_ofPred_eq,List.mem_cons] at ha
    rcases ha with rfl | rfl | hd
    · exact o.2.1 (by simp [Entries])
    · exact ⟨hu,he.ne.symm⟩
    · exact o.2.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr hd)))
  · intro a b c d hs l
    rcases List.cons_sublist_cons'.mp hs with h1 | ⟨rfl,h2⟩
    · rcases List.cons_sublist_cons'.mp h1 with hs | ⟨rfl,h3⟩
      · exact o.2.2 _ _ _ _ (hs.cons x) l
      · exact h.2.2 _ _ _ _ ((h3.cons_cons y).cons x) (liftLink hy he l)
    · rcases List.cons_sublist_cons'.mp h2 with hs | ⟨rfl,h3⟩
      · exact o.2.2 _ _ _ _ (hs.cons_cons _) l
      · exact h.2.2 _ _ _ _ ((h3.cons_cons y).cons_cons _) (swapSides (liftLink hy he (swapSides l)))

lemma dropEq (W T : Set V) (y : V) : (W \ {y}) \ T = W \ insert y T := by
  ext
  simp only [Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff]
  tauto

lemma dropRel [Finite V] (rel : Relative G W (Entries (x :: y :: z :: D)) 4) :
    Relative G (W \ {y}) (Entries (x :: z :: D)) 3 := by
  intro T ht
  rw [dropEq]
  intro a
  have le := Set.ncard_insert_le y T
  obtain ⟨b,hb,hr⟩ := rel (insert y T) (by omega) a
  refine ⟨b,?_,hr⟩
  have ne : b.val ≠ y := fun e => b.property.2 (Set.mem_insert_iff.mpr (.inl e))
  simpa [Entries,ne] using hb

lemma hitBoundary {A B : Set V} (rel : Relative G W A 4)
    (incl : ∀ v ∈ A, v ≠ y → v ∈ B)
    (nbr : ∀ v ∈ W, G.Adj y v → v ∈ B) : Relative G (W \ {y}) B 4 := by
  intro T ht a
  let i := (G.induceHomOfLE (show (W \ {y}) \ T ⊆ W \ T from
    fun _ h => ⟨h.1.1,h.2⟩)).toHom
  obtain ⟨b,hb,hr⟩ := rel T ht (i a)
  by_contra fail
  have reach : ∀ v : ↥(W \ T), (G.induce (W \ T)).Reachable (i a) v →
      ∃ t : ↥((W \ {y}) \ T), t.val = v.val ∧
        (G.induce ((W \ {y}) \ T)).Reachable a t := by
    intro v hv
    rw [reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ⟨a,rfl,.rfl⟩
    | @tail p q _ edge ih =>
      obtain ⟨t,et,rt⟩ := ih
      have eq : G.Adj t.val q.val := by rw [et]; exact edge
      have ne : q.val ≠ y := by
        intro e
        rw [e] at eq
        exact fail ⟨t,nbr _ t.property.1.1 eq.symm,rt⟩
      exact ⟨⟨q.val,⟨q.property.1,ne⟩,q.property.2⟩, rfl,rt.trans (Adj.reachable eq)⟩
  obtain ⟨t,et,rt⟩ := reach b hr
  exact fail ⟨t,incl _ (et.symm ▸ hb) t.property.1.2,rt⟩

theorem peel (V : Type) [Finite V] (ins : InsertLaw V) : PeelLaw V := by
  intro G W x y z D fr hd r
  have hy : y ∈ W := fr.2.1.2.1 (by simp [Entries])
  have rob : Robust G (W \ {y}) 2 := by
    intro T ht
    rw [dropEq]
    have le := Set.ncard_insert_le y T
    exact r _ (by omega)
  have dis := noChord fr.2.1 r
  have sub : Exposed G W x y z ⊆ W \ {y} :=
    fun _ h => ⟨h.1.2,(show G.Adj y _ from h.1.1).ne.symm⟩
  obtain ⟨L,hl,hc⟩ := ins G _ _ x z D hd rob (dropRel fr.2.2) (oldCross fr.2.1)
    sub dis (fun _ hu => oneCross fr.2.1 hu.1.1 hu.1.2 (Set.disjoint_left.mp dis hu))
  refine ⟨L,hl,Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun s => (s hy).2 rfl⟩,?_,hc,
    hitBoundary fr.2.2 ?_ ?_⟩
  · have hp := List.length_pos_iff.mpr hd
    simp only [List.length_cons,List.length_append]
    omega
  · intro a ha ne
    simp only [Entries,Set.mem_ofPred_eq,List.mem_cons,List.mem_append] at ha ⊢
    tauto
  · intro a ha he
    by_cases h : a ∈ ({x,z} : Set V)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      simp only [Entries,Set.mem_ofPred_eq,List.mem_cons,List.mem_append]
      tauto
    · have hm : a ∈ Entries L := hl.symm ▸ (show a ∈ Exposed G W x y z from ⟨⟨he,ha⟩,h⟩)
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl hm)))


variable {L : List V} {n : ℕ} {R : Fin n → Finset (Sym2 V)} {e : Sym2 V}

lemma countPos : 0 < Count R e ↔ ∃ i, e ∈ R i := by
  unfold Count
  rw [Set.ncard_pos]
  rfl

lemma triAvoid {t : Finset (Sym2 V)} (ht : Triangle (W \ {y}) t)
    (he : e ∈ t) : y ∉ e := by
  obtain ⟨a,ha,b,hb,c,hc,_,h⟩ := ht
  have na : a ≠ y := ha.2
  have nb : b ≠ y := hb.2
  have nc : c ≠ y := hc.2
  rcases (h e).mp he with rfl | rfl | rfl <;> simp [na.symm,nb.symm,nc.symm]

lemma triWiden {t : Finset (Sym2 V)} (ht : Triangle (W \ {y}) t) : Triangle W t := by
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := ht
  exact ⟨a,ha.1,b,hb.1,c,hc.1,h⟩

lemma wholeRim : Rim (x :: y :: z :: D) e ↔
    (e = s(y,x) ∨ e = s(y,z)) ∨ Step z D x e := by
  rw [show x :: y :: z :: D = x :: ([y] ++ z :: D) from rfl,splitRim,
    stepCons,stepNil,Sym2.eq_swap (a := x) (b := y)]

lemma inPath (hl : Entries L = Exposed G W x y z) {a : V}
    (ha : a ∈ W) (he : G.Adj y a) : a ∈ x :: (L ++ [z]) := by
  by_cases h : a ∈ ({x,z} : Set V)
  · simp at h ⊢
    tauto
  have hm : a ∈ Entries L := by rw [hl]; exact ⟨⟨he,ha⟩,h⟩
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hm))

lemma liftGradient {S : Set (Sym2 V)} (avoid : ∀ e ∈ S, y ∉ e)
    {w : Sym2 V → ZMod 2} (grad : Gradient S w) (x : V) (ne : x ≠ y) :
    ∃ f : V → ZMod 2, (∀ a b, s(a,b) ∈ S → w s(a,b) = f a + f b) ∧
      w s(y,x) = f y + f x := by
  classical
  obtain ⟨f,hf⟩ := grad
  refine ⟨fun v => if v = y then w s(y,x) + f x else f v,?_,?_⟩
  · intro a b h
    have hn := avoid _ h
    simp only [Sym2.mem_iff,not_or] at hn
    simpa [Ne.symm hn.1,Ne.symm hn.2] using hf a b h
  · simp only [ite_true,if_neg ne,add_assoc]
    rw [show f x + f x = 0 from (show ∀ a : ZMod 2, a + a = 0 by decide) _,add_zero]

theorem restore (V : Type) [Finite V] : RestoreLaw V := by
  intro G W x y z D L fr hd hl sub cert
  obtain ⟨n,R,E,triR,unionR,edges,rimR,intR,gradR⟩ := cert
  have pos : ∀ e, e ∈ E ↔ 0 < Count R e :=
    fun e => (unionR e).trans countPos.symm
  have avoid : ∀ e ∈ E, y ∉ e := by
    intro e he
    obtain ⟨i,hi⟩ := (unionR e).mp he
    exact triAvoid (triR i) hi
  have zero : ∀ a, Count R s(y,a) = 0 := by
    intro a
    by_contra! h
    exact avoid _ ((pos _).mpr (Nat.pos_of_ne_zero h)) (by simp)
  have arc : ∀ e, Step x L z e → e ∈ E := by
    intro e he
    apply (pos e).mpr
    rw [rimR e (splitRim.mpr (.inl he))]
    decide
  have back : ∀ e, Step z D x e → e ∈ E := by
    intro e he
    apply (pos e).mpr
    rw [rimR e (splitRim.mpr (.inr he))]
    decide
  have hy : y ∈ W := fr.2.1.2.1 (by simp [Entries])
  have nd := sub.2.2.1.1
  have short : (x :: (L ++ [z])).Sublist (x :: (L ++ z :: D)) :=
    (List.Sublist.append_left (List.singleton_sublist.mpr (List.mem_cons_self ..)) L).cons_cons x
  have small : Entries (x :: (L ++ [z])) ⊆ W \ {y} :=
    fun _ h => sub.2.2.1.2.1 (short.subset h)
  have fresh : (y :: x :: (L ++ [z])).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (small h).2 rfl,nd.sublist short⟩
  obtain ⟨m,S,triS,spokeS,baseS,passS⟩ :=
    buildFan R (fun i => triWiden (triR i)) zero hy (small.trans Set.sdiff_subset) fresh
  have spPos : ∀ a, 0 < Count S s(y,a) ↔ a ∈ x :: (L ++ [z]) := by
    intro a
    obtain ⟨i,j,k⟩ := spokeS a
    constructor
    · exact fun p => Classical.byContradiction fun h => (Nat.ne_of_gt p) (k h)
    · intro h
      simp at h
      rcases h with rfl | h | rfl
      · rw [i (.inl rfl)]; decide
      · rw [j h]; decide
      · rw [i (.inr rfl)]; decide
  have old : ∀ e, y ∉ e → (0 < Count S e ↔ e ∈ E) := by
    intro e he
    obtain ⟨i,j⟩ := baseS e he
    by_cases h : Step x L z e
    · exact iff_of_true (by rw [i h]; omega) (arc e h)
    · rw [j h,pos]
  refine ⟨m,S,{e | 0 < Count S e},triS,fun e => countPos,?_,?_,?_,?_⟩
  · rintro e ⟨a,ha,b,hb,hab,rfl⟩
    by_cases h : a = y
    · subst a
      exact (spPos b).mpr (inPath hl hb hab)
    by_cases k : b = y
    · subst b
      rw [Sym2.eq_swap]
      exact (spPos a).mpr (inPath hl ha hab.symm)
    have em := edges (show s(a,b) ∈ EdgesOn G (W \ {y}) from
      ⟨a,⟨ha,h⟩,b,⟨hb,k⟩,hab,rfl⟩)
    exact (old _ (avoid _ em)).mpr em
  · intro e he
    rcases wholeRim.mp he with (rfl | rfl) | h
    · exact (spokeS x).1 (.inl rfl)
    · exact (spokeS z).1 (.inr rfl)
    · have hn := avoid _ (back _ h)
      have no : ¬ Step x L z e := fun s => apart nd hd s h
      exact ((baseS e hn).2 no).trans (rimR e (splitRim.mpr (.inr h)))
  · intro e he no
    by_cases h : y ∈ e
    · obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp h
      have hm := (spPos a).mp he
      simp at hm
      rcases hm with rfl | ha | rfl
      · exact (no (wholeRim.mpr (.inl (.inl rfl)))).elim
      · exact (spokeS a).2.1 ha
      · exact (no (wholeRim.mpr (.inl (.inr rfl)))).elim
    · by_cases s : Step x L z e
      · rw [(baseS e h).1 s,rimR e (splitRim.mpr (.inl s))]
      · rw [(baseS e h).2 s]
        apply intR e ((old e h).mp he)
        intro hr
        exact no (wholeRim.mpr (.inr ((splitRim.mp hr).resolve_left s)))
  · intro w hw
    obtain ⟨pr,prop⟩ := passS w hw
    obtain ⟨f,hf,fx⟩ := liftGradient avoid (gradR w pr) x (small (by simp [Entries])).2
    have allSp := prop f (fun a b h => hf a b (arc _ h)) fx
    refine ⟨f,?_⟩
    intro a b he
    by_cases h : y ∈ s(a,b)
    · rcases Sym2.mem_iff.mp h with rfl | rfl
      · exact allSp b ((spPos b).mp he)
      · rw [Sym2.eq_swap] at he ⊢
        rw [add_comm]
        exact allSp a ((spPos a).mp he)
    exact hf a b ((old _ h).mp he)

end HadRoot.Peel
end

section
namespace HadRoot.Cone

variable {V : Type}

def Along (C : List V) (e : Sym2 V) : Prop :=
  ∃ a b l r, e = s(a,b) ∧ C = l ++ a :: b :: r

lemma alongHead (x y : V) (D : List V) (e : Sym2 V) :
    Along (x :: y :: D) e ↔ e = s(x,y) ∨ Along (y :: D) e := by
  constructor
  · rintro ⟨a,b,_|⟨t,l⟩,r,h,hc⟩
    · simp only [List.nil_append, List.cons.injEq] at hc
      exact .inl (by rw [h, hc.1, hc.2.1])
    · exact .inr ⟨a,b,l,r,h,(List.cons.inj hc).2⟩
  rintro (h|⟨a,b,l,r,h,hc⟩)
  · exact ⟨x,y,[],D,h,rfl⟩
  · exact ⟨a,b,x::l,r,h,congrArg (List.cons x) hc⟩

lemma alongLast (L : List V) (x : V) (e : Sym2 V) :
    Along (L ++ [x]) e ↔ Along L e ∨ ∃ l a, L = l ++ [a] ∧ e = s(a,x) := by
  constructor
  · rintro ⟨a,b,l,r,h,hc⟩
    cases r using List.reverseRecOn with
    | nil =>
      have t := List.append_singleton_inj.mp
        (show L ++ [x] = (l ++ [a]) ++ [b] by simpa using hc)
      exact .inr ⟨l,a,t.1,by rw [h,t.2]⟩
    | append_singleton r c =>
      have t := List.append_singleton_inj.mp
        (show L ++ [x] = (l ++ a :: b :: r) ++ [c] by simpa using hc)
      exact .inl ⟨a,b,l,r,h,t.1⟩
  rintro (⟨a,b,l,r,h,rfl⟩|⟨l,a,rfl,h⟩)
  · exact ⟨a,b,l,r ++ [x],h,by simp⟩
  · exact ⟨a,x,l,[],h,by simp⟩

lemma rimHead (x : V) (L : List V) (e : Sym2 V) :
    Rim (x :: L) e ↔ Along (x :: L) e ∨ ∃ l a, L = l ++ [a] ∧ e = s(a,x) := by
  constructor
  · rintro ⟨a,b,h,⟨l,r,hc⟩|⟨l,hc⟩⟩
    · exact .inl ⟨a,b,l,r,h,hc⟩
    · exact .inr ⟨l,a,(List.cons.inj hc).2,by rw [h,(List.cons.inj hc).1]⟩
  rintro (⟨a,b,l,r,h,hc⟩|⟨l,a,t,h⟩)
  · exact ⟨a,b,h,.inl ⟨l,r,hc⟩⟩
  · exact ⟨a,x,h,.inr ⟨l,by rw [t]⟩⟩

lemma closing (D : List V) (x y : V) (e : Sym2 V) :
    (∃ l a, D ++ [x] = l ++ [a] ∧ e = s(a,y)) ↔ e = s(x,y) := by
  simp only [List.append_singleton_inj]
  exact ⟨fun ⟨_,_,⟨_,h⟩,h'⟩ => by rw [h, h'],fun h => ⟨D,x,⟨rfl,rfl⟩,h⟩⟩

lemma rimTurn (x : V) (L : List V) (e : Sym2 V) :
    Rim (x :: L) e ↔ Rim (L ++ [x]) e := by
  cases L with
  | nil => rfl
  | cons y D =>
    rw [rimHead, alongHead, List.cons_append, rimHead, closing, ← List.cons_append,
      alongLast, or_assoc, or_comm]

lemma rimSwap (L R : List V) (e : Sym2 V) :
    Rim (L ++ R) e ↔ Rim (R ++ L) e := by
  induction L generalizing R with
  | nil => simp
  | cons x L ih =>
    rw [List.cons_append, rimTurn, List.append_assoc, ih, List.append_assoc,
      List.singleton_append]

lemma alongMem {C : List V} {e : Sym2 V} (h : Along C e) {x : V} (hx : x ∈ e) :
    x ∈ C := by
  obtain ⟨a,b,l,r,rfl,rfl⟩ := h
  rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp

lemma headDegree (x : V) (L : List V) (hl : 2 ≤ L.length) (hn : (x :: L).Nodup) :
    ∃ e f : Sym2 V, e ≠ f ∧ ∀ t, (Rim (x :: L) t ∧ x ∈ t) ↔ t = e ∨ t = f := by
  cases L with
  | nil => simp at hl
  | cons y D =>
    cases D using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton M z =>
      have hx := (List.nodup_cons.mp hn).1
      have hy := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
      have hyz : y ≠ z := fun h => hy (by simp [h])
      have hxz : x ≠ z := fun h => hx (by simp [h])
      refine ⟨s(x,y),s(z,x),by simp [hxz,hyz],fun t => ?_⟩
      rw [rimHead, alongHead, show y :: (M ++ [z]) = (y :: M) ++ [z] from rfl, closing]
      constructor
      · rintro ⟨(h|h)|h,ht⟩
        · exact .inl h
        · exact (hx (alongMem h ht)).elim
        · exact .inr h
      rintro (rfl|rfl)
      · exact ⟨.inl (.inl rfl),Sym2.mem_mk_left _ _⟩
      · exact ⟨.inr rfl,Sym2.mem_mk_right _ _⟩

lemma rimDegree (C : List V) (hl : 3 ≤ C.length) (hn : C.Nodup) (x : V) (hx : x ∈ C) :
    ∃ e f : Sym2 V, e ≠ f ∧ ∀ t, (Rim C t ∧ x ∈ t) ↔ t = e ∨ t = f := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hx
  rw [List.nodup_append_comm, List.cons_append] at hn
  simp only [List.length_append,List.length_cons] at hl
  obtain ⟨e,f,h,g⟩ := headDegree x (R ++ L) (by rw [List.length_append]; omega) hn
  exact ⟨e,f,h,fun t => by rw [rimSwap, List.cons_append, g]⟩

lemma propagate (u : V → ZMod 2) (x : V) (L : List V)
    (h : ∀ a b, Along (x :: L) s(a,b) → u a = u b) :
    ∀ y ∈ x :: L, u y = u x := by
  induction L generalizing x with
  | nil => simp
  | cons z L ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    have hz := h x z ((alongHead _ _ _ _).mpr (.inl rfl))
    exact (ih z (fun a b hab => h a b ((alongHead _ _ _ _).mpr (.inr hab))) y hy).trans hz.symm

end HadRoot.Cone
end

section
namespace HadRoot.Cone

open scoped symmDiff
variable {V : Type} {n : ℕ}

lemma twice (x : ZMod 2) : x + x = 0 := ZModModule.add_self x

lemma sumDiff {α : Type} [DecidableEq α] (A B : Finset α) (w : α → ZMod 2) :
    ∑ x ∈ A ∆ B, w x = (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
  rw [Finset.symmDiff_def, Finset.sum_union (by
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)]
  rw [← Finset.sum_inter_add_sum_sdiff A B w, ← Finset.sum_inter_add_sum_sdiff B A w,
    Finset.inter_comm B A, add_add_add_comm, twice, zero_add]

lemma pairSupport (R : Fin n → Finset (Sym2 V)) (e : Sym2 V)
    (hc : Count R e = 0 ∨ Count R e = 2) {i j : Fin n} (hij : i ≠ j)
    (hi : e ∈ R i) (hj : e ∈ R j) :
    {k | e ∈ R k} = ({i,j} : Set (Fin n)) := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · exact Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
  · rw [Set.ncard_pair hij]
    change Count R e ≤ 2
    omega

section
variable [DecidableEq V] (R : Fin n → Finset (Sym2 V)) (i j : Fin n)

def mergeRows (k : Fin n) : Finset (Sym2 V) :=
  if k = i then R i ∆ R j else if k = j then ∅ else R k

lemma mergedCount (hij : i ≠ j) (e : Sym2 V) (hc : Count R e = 0 ∨ Count R e = 2) :
    Count (mergeRows R i j) e = 0 ∨ Count (mergeRows R i j) e = 2 := by
  by_cases hj : e ∈ R j
  · by_cases hi : e ∈ R i
    · left
      have h := pairSupport R e hc hij hi hj
      refine (Set.ncard_eq_zero (Set.toFinite _)).mpr ?_
      apply Set.eq_empty_of_forall_notMem
      intro k hk
      change e ∈ mergeRows R i j k at hk
      by_cases hki : k = i
      · simp [mergeRows, hki, Finset.mem_symmDiff, hi, hj] at hk
      by_cases hkj : k = j
      · simp [mergeRows, hkj, hij.symm] at hk
      have hm : k ∈ {k | e ∈ R k} := by simpa [mergeRows, hki, hkj] using hk
      simp [h, hki, hkj] at hm
    · have h : {k | e ∈ mergeRows R i j k} =
          (Equiv.swap i j) ⁻¹' {k | e ∈ R k} := by
        ext k
        by_cases hki : k = i
        · simp [mergeRows, hki, Finset.mem_symmDiff, hi, hj]
        by_cases hkj : k = j
        · simp [mergeRows, hkj, hij.symm, hi]
        simp [mergeRows, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      unfold Count at *
      rwa [h, Set.ncard_preimage_of_injective_subset_range (Equiv.swap i j).injective
        (by rw [(Equiv.swap i j).surjective.range_eq]; exact Set.subset_univ _)]
  · have h : {k | e ∈ mergeRows R i j k} = {k | e ∈ R k} := by
      ext k
      by_cases hki : k = i
      · simp [mergeRows, hki, Finset.mem_symmDiff, hj]
      by_cases hkj : k = j
      · simp [mergeRows, hkj, hij.symm, hj]
      simp [mergeRows, hki, hkj]
    unfold Count at *
    rwa [h]

lemma mergedPass (hij : i ≠ j) (w : Sym2 V → ZMod 2) :
    Pass (mergeRows R i j) w ↔
      ((∑ x ∈ R i, w x) + ∑ x ∈ R j, w x) = 0 ∧
      ∀ k, k ≠ i → k ≠ j → ∑ x ∈ R k, w x = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [mergeRows, sumDiff] using h i,
      fun k hki hkj => by simpa [mergeRows, hki, hkj] using h k⟩
  rintro ⟨h,g⟩ k
  by_cases hki : k = i
  · simpa [mergeRows, hki, sumDiff] using h
  by_cases hkj : k = j
  · simp [mergeRows, hkj, hij.symm]
  simpa [mergeRows, hki, hkj] using g k hki hkj

end

lemma deleteOne (E : Set (Sym2 V)) (e : Sym2 V) (hr : Rows E) : Rows (E \ {e}) := by
  classical
  obtain ⟨n,R,hs,hc,hg⟩ := hr
  have back (S : Fin n → Finset (Sym2 V)) (ss : ∀ k x, x ∈ S k → x ∈ E \ {e})
      (imp : ∀ w, Pass R w → Pass S w) (w) : Gradient (E \ {e}) w → Pass S w := by
    rintro ⟨f,hf⟩
    let u := Sym2.lift ⟨fun a b => f a + f b, fun a b => add_comm _ _⟩
    have hu := imp u ((hg u).mpr ⟨f,fun _ _ _ => rfl⟩)
    intro k
    refine (Finset.sum_congr rfl ?_).trans (hu k)
    intro x
    induction x using Sym2.inductionOn with
    | _ a b => exact fun hx => hf a b (ss k _ hx)
  rcases hc e with he | he
  · have h0 : {k | e ∈ R k} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp he
    have ss : ∀ k x, x ∈ R k → x ∈ E \ {e} := by
      intro k x hx
      refine ⟨hs k x hx, ?_⟩
      intro hxe
      change x = e at hxe
      subst x
      have hm : k ∈ {k | e ∈ R k} := hx
      simp [h0] at hm
    refine ⟨n,R,ss,hc,fun w => ⟨fun h => ?_,back R ss (fun _ h => h) w⟩⟩
    obtain ⟨f,hf⟩ := (hg w).mp h
    exact ⟨f,fun a b h => hf a b h.1⟩
  obtain ⟨i,j,hij,hpair⟩ := Set.ncard_eq_two.mp he
  have hit (k) : e ∈ R k ↔ k = i ∨ k = j := by
    change k ∈ {k | e ∈ R k} ↔ _
    rw [hpair]
    rfl
  have hi := (hit i).mpr (.inl rfl)
  have hj := (hit j).mpr (.inr rfl)
  have ss : ∀ k x, x ∈ mergeRows R i j k → x ∈ E \ {e} := by
    intro k x hx
    unfold mergeRows at hx
    split at hx
    · rcases Finset.mem_symmDiff.mp hx with h|h
      · exact ⟨hs i x h.1, fun eq => h.2 ((show x = e from eq).symm ▸ hj)⟩
      · exact ⟨hs j x h.1, fun eq => h.2 ((show x = e from eq).symm ▸ hi)⟩
    split at hx
    · simp at hx
    rename_i hki hkj
    exact ⟨hs k x hx,fun eq => ((hit k).mp ((show x = e from eq) ▸ hx)).elim hki hkj⟩
  refine ⟨n,mergeRows R i j,ss,fun x => mergedCount R i j hij x (hc x),fun w => ⟨?_,?_⟩⟩
  · intro hp
    let u := Function.update w e (∑ x ∈ (R i).erase e, w x)
    have same (x) (hx : x ≠ e) : u x = w x := Function.update_of_ne hx _ _
    have pi : ∑ x ∈ R i, u x = 0 := by
      rw [← Finset.add_sum_erase _ _ hi, show u e = _ from Function.update_self _ _ _]
      rw [Finset.sum_congr (s₁ := (R i).erase e) rfl
        (fun x hx => same x (Finset.mem_erase.mp hx).1), twice]
    have pu : Pass (mergeRows R i j) u := by
      intro k
      exact (Finset.sum_congr rfl (fun x hx => same x (ss k x hx).2)).trans (hp k)
    obtain ⟨pij,po⟩ := (mergedPass R i j hij u).mp pu
    rw [pi,zero_add] at pij
    have pass : Pass R u := by
      intro k
      by_cases hki : k = i
      · exact hki.symm ▸ pi
      by_cases hkj : k = j
      · exact hkj.symm ▸ pij
      exact po k hki hkj
    obtain ⟨f,hf⟩ := (hg u).mp pass
    exact ⟨f,fun a b h => (same _ h.2).symm.trans (hf a b h.1)⟩
  · apply back _ ss
    intro u h
    exact (mergedPass R i j hij u).mpr ⟨by rw [h i,h j,zero_add],fun k _ _ => h k⟩

theorem del (V : Type) [Finite V] : DeleteLaw V := by
  intro E F sub hr
  induction E using WellFounded.induction (measure (fun S : Set (Sym2 V) => S.ncard)).wf with
  | h E ih =>
    by_cases h : E ⊆ F
    · exact Set.Subset.antisymm h sub ▸ hr
    obtain ⟨x,hx,hf⟩ := Set.not_subset.mp h
    apply ih (E \ {x}) _ _ (deleteOne E x hr)
    · exact Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun h => (h hx).2 rfl⟩
    · exact fun y hy => ⟨sub hy,fun eq => hf ((show y = x from eq) ▸ hy)⟩

end HadRoot.Cone
end

section
namespace HadRoot.Cone

variable {V : Type} {n : ℕ}

lemma joinRows {I : Type} [Finite I] (E : Set (Sym2 V)) (R : Fin n → Finset (Sym2 V))
    (S : I → Finset (Sym2 V))
    (hr : ∀ i e, e ∈ R i → e ∈ E) (hs : ∀ i e, e ∈ S i → e ∈ E)
    (hc : ∀ e ∈ E, Count R e + {i | e ∈ S i}.ncard = 2)
    (hp : ∀ w, (Pass R w ∧ ∀ i, ∑ e ∈ S i, w e = 0) ↔ Gradient E w) : Rows E := by
  classical
  let _ := Fintype.ofFinite I
  let b := (Fintype.equivFin (Fin n ⊕ I)).symm
  let T : Fin n ⊕ I → Finset (Sym2 V) := Sum.elim R S
  have ht (i e) : e ∈ T i → e ∈ E := by
    cases i with
    | inl i => exact hr i e
    | inr i => exact hs i e
  refine ⟨_,T ∘ b,fun i e => ht (b i) e,?_,?_⟩
  · intro e
    by_cases he : e ∈ E
    · right
      change (b ⁻¹' {i | e ∈ T i}).ncard = 2
      rw [Set.ncard_preimage_of_injective_subset_range b.injective
        (by rw [b.surjective.range_eq]; exact Set.subset_univ _)]
      have h : {i | e ∈ T i} = Sum.inl '' {i | e ∈ R i} ∪ Sum.inr '' {i | e ∈ S i} := by
        ext i
        cases i <;> simp [T]
      rw [h, Set.ncard_union_eq (by
        exact Set.disjoint_left.mpr fun x ⟨_,_,hx⟩ ⟨_,_,hy⟩ => by cases hx.trans hy.symm),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hc e he
    left
    refine (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.eq_empty_of_forall_notMem ?_)
    exact fun i hi => he (ht (b i) e hi)
  intro w
  rw [← hp]
  constructor
  · intro h
    have h' (i) : ∑ e ∈ T i, w e = 0 := by
      obtain ⟨j,rfl⟩ := b.surjective i
      exact h j
    exact ⟨fun i => h' (.inl i),fun i => h' (.inr i)⟩
  rintro ⟨a,c⟩ i
  change ∑ e ∈ T (b i), w e = 0
  cases b i with
  | inl j => exact a j
  | inr j => exact c j

lemma triSum {A : Finset (Sym2 V)} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (mem : ∀ e, e ∈ A ↔ e = s(x,y) ∨ e = s(y,z) ∨ e = s(z,x))
    (w : Sym2 V → ZMod 2) :
    ∑ e ∈ A, w e = w s(x,y) + (w s(y,z) + w s(z,x)) := by
  classical
  have h : A = {s(x,y),s(y,z),s(z,x)} := by ext e; simp only [mem,
    Finset.mem_insert,Finset.mem_singleton]
  rw [h,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton] <;>
    simp [hxy,hyz,hxz,Ne.symm hxy,Ne.symm hxz]

lemma triangleZero {A : Finset (Sym2 V)} {W : Set V} (ht : Triangle W A)
    {w : Sym2 V → ZMod 2} {E : Set (Sym2 V)} (hg : Gradient E w)
    (hs : ∀ e, e ∈ A → e ∈ E) : ∑ e ∈ A, w e = 0 := by
  obtain ⟨x,_,y,_,z,_,hn,h⟩ := ht
  obtain ⟨f,hf⟩ := hg
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rw [triSum hn.1.1 hn.2.1 hn.1.2 h, hf _ _ (hs _ ((h _).mpr (.inl rfl))),
    hf _ _ (hs _ ((h _).mpr (.inr (.inl rfl)))),hf _ _ (hs _ ((h _).mpr (.inr (.inr rfl))))]
  calc
    _ = (f x + f x) + (f y + f y) + (f z + f z) := by ac_rfl
    _ = 0 := by simp only [twice,zero_add]

lemma triangleEdges {A : Finset (Sym2 V)} {W : Set V} (ht : Triangle W A)
    {v : V} (hv : v ∉ W) {e : Sym2 V} (he : e ∈ A) : v ∉ e ∧ ¬e.IsDiag := by
  obtain ⟨x,hx,y,hy,z,hz,hn,h⟩ := ht
  have vx : v ≠ x := fun eq => hv (eq.symm ▸ hx)
  have vy : v ≠ y := fun eq => hv (eq.symm ▸ hy)
  have vz : v ≠ z := fun eq => hv (eq.symm ▸ hz)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rcases (h e).mp he with rfl|rfl|rfl <;>
    simp [Sym2.mem_iff,Sym2.mk_isDiag_iff,vx,vy,vz,hn.1.1,hn.2.1,Ne.symm hn.1.2]

end HadRoot.Cone
end

section
namespace HadRoot.Cone

theorem proj (V : Type) [Finite V] : ProjectLaw V := by
  classical
  intro F pick hr inj sub liftGrad
  obtain ⟨n,R,hs,hc,hg⟩ := hr
  let S (i : Fin n) := {e ∈ (Finset.univ : Finset (Sym2 (Fin 5))) | e ∈ FiveEdges ∧ pick e ∈ R i}
  have mem (i e) : e ∈ S i ↔ e ∈ FiveEdges ∧ pick e ∈ R i := by simp [S]
  refine ⟨n,S,fun i e h => ((mem i e).mp h).1,?_,?_⟩
  · intro e
    by_cases h : e ∈ FiveEdges
    · simpa only [Count, mem, h, true_and] using hc (pick e)
    left
    simp [Count, mem, h]
  intro u
  let w (x : Sym2 V) := if x ∈ pick '' FiveEdges then
      u (Function.invFunOn pick FiveEdges x) else 0
  have ht : Trace F pick w u := by
    constructor
    · intro e he
      simp only [w, if_pos (Set.mem_image_of_mem pick he), inj.leftInvOn_invFunOn he]
    · exact fun x _ hx => if_neg hx
  have eqsum (i) : ∑ e ∈ S i, u e = ∑ x ∈ R i, w x := by
    let T := (R i).filter fun x => x ∈ pick '' FiveEdges
    refine Eq.trans ?_ (Finset.sum_subset (show T ⊆ R i from Finset.filter_subset _ _)
      (fun x hx hn => ht.2 x (hs i x hx) (fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩))))
    apply Finset.sum_nbij pick
    · intro e he
      obtain ⟨h,h'⟩ := (mem i e).mp he
      exact Finset.mem_filter.mpr ⟨h',Set.mem_image_of_mem pick h⟩
    · exact inj.mono fun e he => ((mem i e).mp he).1
    · intro x hx
      obtain ⟨hx',e,he,rfl⟩ := Finset.mem_filter.mp hx
      exact ⟨e,(mem i e).mpr ⟨he,hx'⟩,rfl⟩
    · exact fun e he => (ht.1 e ((mem i e).mp he).1).symm
  rw [← liftGrad w u ht, ← hg w]
  simp only [Pass, eqsum]

end HadRoot.Cone
end

section
namespace HadRoot.Cone

variable {V : Type} {C : List V} {v : V} {E : Set (Sym2 V)} {n : ℕ}

lemma rimMem {e : Sym2 V} (h : Rim C e) {x : V} (hx : x ∈ e) : x ∈ C := by
  obtain ⟨a,b,rfl,⟨l,r,rfl⟩|⟨l,rfl⟩⟩ := h <;>
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp

section
variable [DecidableEq V]

def cap (v : V) (e : Sym2 V) : Finset (Sym2 V) :=
  insert e (e.toFinset.image (Sym2.mk v))

lemma memCap {e t : Sym2 V} :
    t ∈ cap v e ↔ t = e ∨ ∃ x ∈ e, s(v,x) = t := by
  simp only [cap,Finset.mem_insert,Finset.mem_image,Sym2.mem_toFinset]

lemma capEdges (v a b : V) (e : Sym2 V) :
    e ∈ cap v s(a,b) ↔ e = s(v,a) ∨ e = s(a,b) ∨ e = s(b,v) := by
  rw [memCap, Sym2.eq_swap (a := b) (b := v)]
  constructor
  · rintro (h|⟨x,hx,rfl⟩)
    · exact .inr (.inl h)
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact .inr ⟨a,Sym2.mem_mk_left _ _,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨b,Sym2.mem_mk_right _ _,rfl⟩

lemma capTriangle {e : Sym2 V} (hv : v ∉ e) (hd : ¬e.IsDiag) :
    Triangle Set.univ (cap v e) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    refine ⟨v,Set.mem_univ _,a,Set.mem_univ _,b,Set.mem_univ _,?_,capEdges v a b⟩
    simp only [Sym2.mem_iff,not_or] at hv
    have hab : a ≠ b := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    simp [hv.1,hv.2,hab]

lemma baseIncidence [Finite V] (e : Sym2 V) [Decidable (Rim C e)] (hn : v ∉ e) :
    {i : {t // Rim C t} | e ∈ cap v i.val}.ncard = if Rim C e then 1 else 0 := by
  classical
  have mem (i : {t // Rim C t}) : e ∈ cap v i.val ↔ e = i.val := by
    rw [memCap]
    exact or_iff_left fun ⟨a,_,ha⟩ => hn (ha ▸ Sym2.mem_mk_left v a)
  split
  next he =>
    apply Set.ncard_eq_one.mpr
    refine ⟨⟨e,he⟩,Set.ext fun i => ?_⟩
    rw [Set.mem_ofPred_eq, mem, Set.mem_singleton_iff, Subtype.ext_iff, eq_comm]
  next he =>
    refine (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.eq_empty_of_forall_notMem ?_)
    exact fun i hi => he ((mem i).mp hi ▸ i.property)

lemma spokeIncidence (hl : 3 ≤ C.length) (hn : C.Nodup)
    (hv : ∀ t, Rim C t → v ∉ t) (x : V) (hx : x ∈ C) :
    {i : {t // Rim C t} | s(v,x) ∈ cap v i.val}.ncard = 2 := by
  obtain ⟨e,f,hef,h⟩ := rimDegree C hl hn x hx
  have he := ((h e).mpr (.inl rfl)).1
  have hf := ((h f).mpr (.inr rfl)).1
  apply Set.ncard_eq_two.mpr
  refine ⟨⟨e,he⟩,⟨f,hf⟩,fun eq => hef (congrArg Subtype.val eq),Set.ext fun i => ?_⟩
  have ne : s(v,x) ≠ i.val := fun eq => hv _ i.property (eq ▸ Sym2.mem_mk_left v x)
  simp only [Set.mem_ofPred_eq,memCap,ne,false_or,Set.mem_insert_iff,Set.mem_singleton_iff,
    Subtype.ext_iff]
  rw [← h]
  constructor
  · rintro ⟨y,hy,eq⟩
    have hyx : y = x := (Sym2.eq_iff.mp eq).elim And.right (fun h => h.2.trans h.1)
    exact ⟨i.property,hyx ▸ hy⟩
  exact fun hi => ⟨x,hi.2,rfl⟩

end

lemma bitEq {a b : ZMod 2} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (twice b).symm)

lemma coneGradient [DecidableEq V] (hl : 3 ≤ C.length) (hn : v ∉ C)
    (he : ∀ e ∈ E, v ∉ e ∧ ¬e.IsDiag) (hr : ∀ e, Rim C e → e ∈ E)
    (w : Sym2 V → ZMod 2) (hg : Gradient E w)
    (hp : ∀ t, Rim C t → ∑ e ∈ cap v t, w e = 0) :
    Gradient (E ∪ Sym2.mk v '' Entries C) w := by
  obtain ⟨f,hf⟩ := hg
  let u (x : V) := w s(v,x) + f x
  have step (a b : V) (h : Along C s(a,b)) : u a = u b := by
    have h' : Rim C s(a,b) := by
      obtain ⟨x,y,l,r,hxy,hlr⟩ := h
      exact ⟨x,y,hxy,.inl ⟨l,r,hlr⟩⟩
    have ht := hr _ h'
    obtain ⟨hnv,hd⟩ := he _ ht
    have va : v ≠ a := fun eq => hnv (Sym2.mem_iff.mpr (.inl eq))
    have vb : v ≠ b := fun eq => hnv (Sym2.mem_iff.mpr (.inr eq))
    have ab : a ≠ b := fun eq => hd (Sym2.mk_isDiag_iff.mpr eq)
    have hz := hp _ h'
    rw [triSum va ab vb (capEdges v a b), hf a b ht,
      Sym2.eq_swap (a := b) (b := v)] at hz
    apply bitEq
    calc
      _ = w s(v,a) + ((f a + f b) + w s(v,b)) := by unfold u; ac_rfl
      _ = 0 := hz
  obtain _|⟨x,L⟩ := C
  · simp at hl
  let g (y : V) := if y = v then u x else f y
  have spoke (y : V) (hy : y ∈ x :: L) : w s(v,y) = g v + g y := by
    have ne : y ≠ v := fun eq => hn (eq ▸ hy)
    have h := propagate u x L step y hy
    simp only [g,if_pos rfl,if_neg ne,← h,u,add_assoc,twice,add_zero]
  refine ⟨g,?_⟩
  intro a b hab
  rcases hab with hab|⟨y,hy,eq⟩
  · have h := (he _ hab).1
    have ha : a ≠ v := fun eq => h (Sym2.mem_iff.mpr (.inl eq.symm))
    have hb : b ≠ v := fun eq => h (Sym2.mem_iff.mpr (.inr eq.symm))
    simpa only [g,if_neg ha,if_neg hb] using hf a b hab
  · rw [← eq]
    rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂,spoke y hy]
    · rw [← h₁,← h₂,spoke y hy,add_comm]

lemma containsEdges (G : SimpleGraph V) (W : Set V)
    (hc : Entries C = G.neighborSet v ∩ W) (hs : EdgesOn G W ⊆ E) :
    EdgesOn G (insert v W) ⊆ E ∪ Sym2.mk v '' Entries C := by
  rintro _ ⟨a,ha,b,hb,hab,rfl⟩
  rw [hc]
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · exact (hab.ne rfl).elim
  · exact .inr ⟨b,⟨hab,hb⟩,rfl⟩
  · exact .inr ⟨a,⟨hab.symm,ha⟩,Sym2.eq_swap⟩
  · exact .inl (hs ⟨a,ha,b,hb,hab,rfl⟩)

theorem cone (V : Type) [Finite V] : ConeLaw V := by
  classical
  intro G W C v hl hn hv hc cert
  obtain ⟨n,R,E,ht,hE,hs,h1,h2,hg⟩ := cert
  have noV : v ∉ C := fun h => hv ((hc ▸ (show v ∈ Entries C from h) :
    v ∈ G.neighborSet v ∩ W).2)
  have he (e) (h : e ∈ E) : v ∉ e ∧ ¬e.IsDiag := by
    obtain ⟨i,hi⟩ := (hE e).mp h
    exact triangleEdges (ht i) hv hi
  have hr (e) (h : Rim C e) : e ∈ E := by
    obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (h1 e h)
    apply (hE e).mpr
    exact ⟨i,show i ∈ {j | e ∈ R j} by rw [hi]; exact Set.mem_singleton _⟩
  let U := E ∪ Sym2.mk v '' Entries C
  let S (i : {t // Rim C t}) := cap v i.val
  have old (i e) (h : e ∈ R i) : e ∈ U := .inl ((hE e).mpr ⟨i,h⟩)
  have new (i : {t // Rim C t}) (e) (h : e ∈ S i) : e ∈ U := by
    rcases memCap.mp h with rfl|⟨x,hx,eq⟩
    · exact .inl (hr _ i.property)
    · exact .inr ⟨x,rimMem i.property hx,eq⟩
  refine ⟨U,containsEdges G W hc hs,joinRows U R S old new ?_ ?_⟩
  · intro e h
    rcases h with h|⟨x,hx,rfl⟩
    · unfold S
      rw [baseIncidence (C := C) e (he e h).1]
      split
      next h' => rw [h1 e h']
      next h' => rw [h2 e h h']
    · have zero : Count R s(v,x) = 0 := by
        refine (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.eq_empty_of_forall_notMem ?_)
        intro i hi
        exact (he _ ((hE _).mpr ⟨i,hi⟩)).1 (Sym2.mem_mk_left _ _)
      rw [zero,zero_add]
      exact spokeIncidence hl hn (fun t h => (he t (hr t h)).1) x hx
  · intro w
    constructor
    · rintro ⟨h,h'⟩
      exact coneGradient hl noV he hr w (hg w h) (fun t ht' => h' ⟨t,ht'⟩)
    intro h
    refine ⟨fun i => triangleZero (ht i) h (old i),fun i => ?_⟩
    obtain ⟨hv',hd⟩ := he _ (hr _ i.property)
    exact triangleZero (capTriangle hv' hd) h (new i)

end HadRoot.Cone
end

section
namespace HadRoot.Select

open SimpleGraph

theorem edgeCard : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rfl

theorem fiveMem (x y : Fin 5) : s(x,y) ∈ FiveEdges ↔ x ≠ y :=
  by rw [FiveEdges, mem_edgeSet, top_adj]

/-- A gradient vanishing on the star at zero vanishes everywhere on the graph. -/
theorem starZero (w : Sym2 (Fin 5) → ZMod 2) (hg : Gradient FiveEdges w)
    (hs : ∀ i : Fin 4, w s(0,i.succ) = 0) :
    ∀ e ∈ FiveEdges, w e = 0 := by
  obtain ⟨f,hf⟩ := hg
  have c : ∀ i, f i = f 0 := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      apply add_left_cancel (a := f 0)
      rw [← hf 0 i.succ ((fiveMem _ _).2 (Fin.succ_ne_zero i).symm), hs,
        ZModModule.add_self]
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    rw [hf x y he, c x, c y, ZModModule.add_self]

theorem count : CountLaw := by
  classical
  rintro ⟨R, _, test⟩
  let E := (⊤ : SimpleGraph (Fin 5)).edgeFinset
  let extend (a : ↥E → ZMod 2) (e : Sym2 (Fin 5)) :=
    if h : e ∈ E then a ⟨e,h⟩ else 0
  let code (a : ↥E → ZMod 2) : (Fin 5 → ZMod 2) × (Fin 4 → ZMod 2) :=
    (fun i => ∑ e ∈ R i, extend a e, fun i => extend a s(0,i.succ))
  have inj : Function.Injective code := by
    intro a b h
    have pass : Pass R (extend a - extend b) := by
      intro i
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun (congrArg Prod.fst h) i)
    have hs : ∀ i : Fin 4, (extend a - extend b) s(0,i.succ) = 0 :=
      fun i => sub_eq_zero.mpr (congrFun (congrArg Prod.snd h) i)
    funext e
    have hz := starZero _ ((test _).mp pass) hs e.val (mem_edgeFinset.mp e.property)
    simpa only [Pi.sub_apply, extend, dif_pos e.property, sub_eq_zero] using hz
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, ZMod.card] at h
  change 2 ^ (⊤ : SimpleGraph (Fin 5)).edgeFinset.card ≤ 2 ^ 5 * 2 ^ 4 at h
  rw [edgeCard] at h
  exact (by decide : ¬(2 ^ 10 ≤ 2 ^ 5 * 2 ^ 4 : Prop)) h

end HadRoot.Select
end

section
namespace HadRoot.Select

open SimpleGraph

theorem testVertex (x : Fin 5) :
    Gradient FiveEdges (fun e => if x ∈ e then 1 else 0) := by
  refine ⟨fun y => if x = y then 1 else 0, ?_⟩
  intro y z hyz
  have h := (fiveMem y z).mp hyz
  by_cases hxy : x = y
  · subst y
    simp [Sym2.mem_iff, h]
  · simp [Sym2.mem_iff, hxy]

theorem rowBound (S : Finset (Sym2 (Fin 5))) (hn : S.Nonempty)
    (h : ∀ x : Fin 5, (∑ e ∈ S, if x ∈ e then (1 : ZMod 2) else 0) = 0) :
    3 ≤ S.card := by
  have pos := Finset.card_pos.mpr hn
  by_contra small
  have cases12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases cases12 with h1 | h2
  · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ x y =>
      have h1 := h x
      rw [Finset.sum_singleton, if_pos (Sym2.mem_mk_left x y)] at h1
      exact one_ne_zero h1
  · obtain ⟨e,d,ne,rfl⟩ := Finset.card_eq_two.mp h2
    apply ne
    apply Sym2.ext
    intro x
    specialize h x
    rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton] at h
    by_cases he : x ∈ e <;> by_cases hd : x ∈ d <;> simp [he, hd] at h ⊢

variable {n : ℕ} {R : Fin n → Finset (Sym2 (Fin 5))}

theorem filterCard (p : Fin n → Prop) [DecidablePred p] :
    {i | p i}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- Sum the same weights by rows or by edges. -/
theorem incidence {M : Type} [AddCommMonoid M]
    (sub : ∀ i e, e ∈ R i → e ∈ FiveEdges) (w : Sym2 (Fin 5) → M) :
    ∑ i, ∑ e ∈ R i, w e =
      ∑ e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset, Count R e • w e := by
  classical
  let E := (⊤ : SimpleGraph (Fin 5)).edgeFinset
  have eq (i : Fin n) : (E.filter fun e => e ∈ R i) = R i := by
    ext e
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun he => mem_edgeFinset.mpr (sub i e he))
  calc
    _ = ∑ i, ∑ e ∈ E, if e ∈ R i then w e else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, eq]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, Count, filterCard]

/-- At least three incidences per nonempty row and at most two per edge. -/
theorem six : SixLaw := by
  classical
  intro n R sub cnt pass
  let S := Finset.univ.filter fun i => (R i).Nonempty
  have lower : S.card * 3 ≤ ∑ i, (R i).card := by
    calc
      _ = ∑ _i ∈ S, 3 := by simp
      _ ≤ ∑ i ∈ S, (R i).card := by
        apply Finset.sum_le_sum
        intro i hi
        exact rowBound _ (Finset.mem_filter.mp hi).2 (fun x => pass _ (testVertex x) i)
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
          (fun hn => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  have upper : ∑ i, (R i).card ≤ 20 := by
    calc
      _ = ∑ i, ∑ _e ∈ R i, (1 : ℕ) := by simp
      _ = _ := incidence sub (fun _ => (1 : ℕ))
      _ ≤ ∑ _e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro e _
        rcases cnt e with h | h <;> simp [h]
      _ = 20 := by rw [Finset.sum_const, edgeCard]; rfl
  rw [filterCard]
  change S.card ≤ 6
  omega

end HadRoot.Select

namespace HadRoot.Select

variable {n : ℕ} {R : Fin n → Finset (Sym2 (Fin 5))}

theorem pad (sub : ∀ i e, e ∈ R i → e ∈ FiveEdges)
    (test : ∀ w, Pass R w ↔ Gradient FiveEdges w)
    (T : Finset (Fin n)) (size : T.card ≤ 5)
    (enough : ∀ w : Sym2 (Fin 5) → ZMod 2,
      (∀ i ∈ T, ∑ e ∈ R i, w e = 0) → Pass R w) : FiveChecks := by
  classical
  obtain ⟨f⟩ : Nonempty (↥T ↪ Fin 5) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact size)
  let A (i : ↥T) := R i.val
  let B := Function.extend f A (fun _ => ∅)
  have atF (i : ↥T) : B (f i) = R i.val := f.injective.extend_apply A _ i
  have outside (j : Fin 5) (hj : ¬∃ i, f i = j) : B j = ∅ :=
    Function.extend_apply' A _ j hj
  refine ⟨B, ?_, ?_⟩
  · intro j e he
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [atF] at he
      exact sub i.val e he
    · rw [outside j hj] at he
      exact False.elim (Finset.notMem_empty _ he)
  · intro w
    rw [← test w]
    constructor
    · intro hb
      apply enough w
      intro i hi
      have h := hb (f ⟨i,hi⟩)
      rw [atF] at h
      exact h
    · intro hr j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [atF]
        exact hr _
      · rw [outside j hj, Finset.sum_empty]

/-- Drop one nonempty row since the sum of all checks vanishes identically. -/
theorem short (hsix : SixLaw) : ShortLaw := by
  classical
  rintro ⟨n,R,sub,cnt,test⟩
  let S := Finset.univ.filter fun i => (R i).Nonempty
  have size : S.card ≤ 6 := by
    have h := hsix n R sub cnt (fun w => (test w).mpr)
    rw [filterCard] at h
    exact h
  have empty (i : Fin n) (hi : i ∉ S) : R i = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp
      (fun hn => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  by_cases hn : S.Nonempty
  · obtain ⟨k,hk⟩ := hn
    apply pad sub test (S.erase k) (by rw [Finset.card_erase_of_mem hk]; omega)
    intro w ht
    have other (i : Fin n) (_ : i ∈ Finset.univ) (ne : i ≠ k) :
        ∑ e ∈ R i, w e = 0 := by
      by_cases hi : i ∈ S
      · exact ht i (Finset.mem_erase.mpr ⟨ne,hi⟩)
      · rw [empty i hi, Finset.sum_empty]
    intro i
    by_cases hi : i = k
    · subst i
      have h := incidence sub w
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) other] at h
      rw [h]
      apply Finset.sum_eq_zero
      intro e _
      rcases cnt e with he | he
      · rw [he, zero_smul]
      · rw [he, two_nsmul, ZModModule.add_self]
    · exact other i (Finset.mem_univ _) hi
  · apply pad sub test ∅ (by simp)
    intro w _ i
    rw [empty i (fun hi => hn ⟨i,hi⟩), Finset.sum_empty]

end HadRoot.Select

namespace HadRoot.Select

open SimpleGraph

theorem constantOnConnected {X : Type} {J : SimpleGraph X} (hc : J.Connected)
    (g : X → ZMod 2) (he : ∀ x y, J.Adj x y → g x + g y = 0) (x y : X) :
    g x = g y := by
  obtain ⟨p⟩ := hc.preconnected x y
  induction p with
  | nil => rfl
  | cons h _ ih =>
    exact Eq.trans (add_right_cancel ((he _ _ h).trans (ZModModule.add_self _).symm)) ih

variable {V : Type} {W : Set V} {G : SimpleGraph V} {B : Fin 5 → Set ↥W}

/-- Assign each branch its index. Unused vertices may have any index. -/
theorem branchIndex (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ p : V → Fin 5, ∀ i (x : ↥(B i)), p x.val.val = i := by
  classical
  have ex (v : V) : ∃ k : Fin 5, ∀ i (x : ↥(B i)), v = x.val.val → k = i := by
    by_cases h : ∃ i, ∃ x : ↥(B i), v = x.val.val
    · obtain ⟨i,x,rfl⟩ := h
      refine ⟨i, fun j y eq => ?_⟩
      by_contra ne
      have e : x.val = y.val := Subtype.ext eq
      exact Set.disjoint_left.mp (dis i j ne) x.property (e.symm ▸ y.property)
    · exact ⟨0, fun i x e => (h ⟨i,x,e⟩).elim⟩
  exact ⟨fun v => (ex v).choose, fun i x => (ex _).choose_spec i x rfl⟩

/-- Choose once for the unordered edge, retaining both orientations of its witnesses. -/
theorem contacts (r : ∀ i, ↥(B i))
    (touch : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, (G.induce W).Adj u v) :
    ∃ pick : Sym2 (Fin 5) → Sym2 V, ∀ i j, i ≠ j →
      ∃ x : ↥(B i), ∃ y : ↥(B j), G.Adj x.val.val y.val.val ∧
        pick s(i,j) = s(x.val.val,y.val.val) := by
  classical
  have ex (e : Sym2 (Fin 5)) : ∃ t : Sym2 V, ∀ i j, i ≠ j → e = s(i,j) →
      ∃ x : ↥(B i), ∃ y : ↥(B j), G.Adj x.val.val y.val.val ∧
        t = s(x.val.val,y.val.val) := by
    induction e using Sym2.ind with
    | _ a b =>
      by_cases h : a = b
      · refine ⟨s((r a).val.val,(r a).val.val), ?_⟩
        intro i j ne eq
        exact (ne (Sym2.mk_isDiag_iff.mp (eq ▸ Sym2.mk_isDiag_iff.mpr h))).elim
      obtain ⟨u,hu,v,hv,adj⟩ := touch a b h
      refine ⟨s(u.val,v.val), ?_⟩
      intro i j _ eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨⟨u,hu⟩,⟨v,hv⟩,adj,rfl⟩
      · exact ⟨⟨v,hv⟩,⟨u,hu⟩,adj.symm,Sym2.eq_swap⟩
  exact ⟨fun e => (ex e).choose, fun i j ne => (ex _).choose_spec i j ne rfl⟩

theorem sel (V : Type) [Finite V] : SelectionLaw V := by
  classical
  rintro G W ⟨B,nonempty,dis,conn,touch⟩
  let r (i : Fin 5) : ↥(B i) := ⟨(nonempty i).choose,(nonempty i).choose_spec⟩
  obtain ⟨p,hp⟩ := branchIndex dis
  obtain ⟨pick,hpick⟩ := contacts r touch
  have spec (e : Sym2 (Fin 5)) (he : e ∈ FiveEdges) :
      pick e ∈ EdgesOn G W ∧ Sym2.map p (pick e) = e := by
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨x,y,adj,eq⟩ := hpick i j he
      rw [eq, Sym2.map_mk, hp i x, hp j y]
      exact ⟨⟨_,x.val.property,_,y.val.property,adj,rfl⟩,rfl⟩
  -- Equal-index edges include every branch's internal edges and no chosen contact.
  let I := {e ∈ EdgesOn G W | Sym2.map p e ∉ FiveEdges}
  let F := I ∪ (pick '' FiveEdges)
  refine ⟨F,pick,?_,?_,Set.subset_union_right,?_⟩
  · rintro e (hi | ⟨d,hd,rfl⟩)
    · exact hi.1
    · exact (spec d hd).1
  · intro a ha b hb h
    exact (spec a ha).2.symm.trans ((congrArg (Sym2.map p) h).trans (spec b hb).2)
  intro w u trace
  have zero (e : Sym2 V) (he : e ∈ I) : w e = 0 := by
    apply trace.2 e (Or.inl he)
    rintro ⟨d,hd,rfl⟩
    exact he.2 ((spec d hd).2.symm ▸ hd)
  constructor
  · rintro ⟨f,hf⟩
    have c (i : Fin 5) (x : ↥(B i)) : f x.val.val = f (r i).val.val := by
      apply constantOnConnected (conn i) (fun y => f y.val.val) _ x (r i)
      intro a b adj
      have hi : s(a.val.val,b.val.val) ∈ I := by
        refine ⟨⟨_,a.val.property,_,b.val.property,adj,rfl⟩,?_⟩
        rw [Sym2.map_mk, hp i a, hp i b, FiveEdges, mem_edgeSet, top_adj]
        exact not_not.mpr rfl
      exact (hf _ _ (Or.inl hi)).symm.trans (zero _ hi)
    refine ⟨fun i => f (r i).val.val, ?_⟩
    intro i j he
    obtain ⟨x,y,_,eq⟩ := hpick i j he
    have hF : s(x.val.val,y.val.val) ∈ F := Or.inr ⟨_,he,eq⟩
    rw [← trace.1 _ he, eq, hf _ _ hF, c i x, c j y]
  · rintro ⟨g,hg⟩
    refine ⟨fun v => g (p v), ?_⟩
    rintro x y (hi | ⟨d,hd,eq⟩)
    · have h := hi.2
      rw [Sym2.map_mk, FiveEdges, mem_edgeSet, top_adj, not_not] at h
      change w s(x,y) = g (p x) + g (p y)
      rw [zero _ hi, h, ZModModule.add_self]
    · have h : s(p x,p y) = d := (congrArg (Sym2.map p) eq.symm).trans (spec d hd).2
      have hm : s(p x,p y) ∈ FiveEdges := h.symm ▸ hd
      exact (congrArg w eq.symm).trans ((trace.1 d hd).trans
        ((congrArg u h.symm).trans (hg _ _ hm)))

end HadRoot.Select
end

theorem OMA.solution : OMA.R_hadwiger_s_conjecture_for_t_7_p_0114_R1.H3 := by
  exact HadRoot.h3_of_laws (fun V => HadRoot.Packing.packing V) (fun V => HadRoot.Packing.two V)
    (fun V => HadRoot.Route.route V) (fun V => HadRoot.Fan.fan V) (fun V => HadRoot.Splice.splice V)
    (fun V => HadRoot.Fan.cycle V) (fun V => HadRoot.Contract.contract V)
    (fun V => HadRoot.Contract.compress V) (fun V => HadRoot.Cover.cover V)
    (fun V => HadRoot.Cover.ends V) (fun V => HadRoot.Witness.witness V)
    (fun V => HadRoot.Witness.finish V) (fun V => HadRoot.Force.split V)
    (fun V => HadRoot.Force.force V) (fun V => HadRoot.«Sort».sort V) (fun V => HadRoot.«Sort».interval V)
    (fun V => HadRoot.Insert.ins V) (fun V => HadRoot.Insert.five V) (fun V => HadRoot.Anchor.anchor V)
    (fun V => HadRoot.Anchor.extend V) (fun V => HadRoot.Route.fill V) (fun V => HadRoot.Cut.base V)
    (fun V => HadRoot.Cut.cut V) (fun V => HadRoot.Cut.separate V) (fun V => HadRoot.Glue.glue V)
    (fun V => HadRoot.Peel.peel V) (fun V => HadRoot.Peel.restore V) (fun V => HadRoot.Cone.cone V)
    (fun V => HadRoot.Cone.del V) (fun V => HadRoot.Select.sel V) (fun V => HadRoot.Cone.proj V)
    HadRoot.Select.six HadRoot.Select.short HadRoot.Select.count
