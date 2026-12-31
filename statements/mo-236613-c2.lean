-- corrects: mo-236613
import Mathlib

/-!
MathOverflow 236613, following Tony Huynh's reduction for input height.
We give the NP-hardness reduction from Vertex Cover itself, without assuming
a complexity library's formalization of its NP-completeness. For every budget
the height-one optimum counts a vertex cover plus all isolated vertices.
The binary language reduction also works on malformed inputs.
-/
namespace OMA.S_mo_236613_c2

abbrev Edges := List (ℕ × ℕ)

/-- Undirected simple graph, with repeated edge records harmless. -/
def Adj (E : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E)

/-- Extra declarations allow isolated vertices. -/
def Vertex (D : List ℕ) (E : Edges) (x : ℕ) : Prop :=
  x ∈ D ∨ ∃ y, Adj E x y

/-- Parent pointers encode exactly the tree edges. Levels decrease by one
towards the unique root, forcing every node to reach it. -/
structure Tree where
  nodes : Set ℕ
  root : ℕ
  parent : ℕ → ℕ
  level : ℕ → ℕ

def Valid (D : List ℕ) (E : Edges) (h : ℕ) (T : Tree) : Prop :=
  T.root ∈ T.nodes ∧ T.level T.root = 0 ∧
  ∀ x ∈ T.nodes, Vertex D E x ∧ T.level x ≤ h ∧
    (x ≠ T.root → T.parent x ∈ T.nodes ∧ Adj E x (T.parent x) ∧
      T.level x = T.level (T.parent x) + 1)

def Uses (T : Tree) (x y : ℕ) : Prop :=
  (x ∈ T.nodes ∧ x ≠ T.root ∧ T.parent x = y) ∨
  (y ∈ T.nodes ∧ y ≠ T.root ∧ T.parent y = x)

def TreeCover (D : List ℕ) (E : Edges) (h k : ℕ) : Prop :=
  ∃ L : List Tree, L.length ≤ k ∧ (∀ T ∈ L, Valid D E h T) ∧
    (∀ x, Vertex D E x → ∃ T ∈ L, x ∈ T.nodes) ∧
    (∀ x y, Adj E x y → ∃ T ∈ L, Uses T x y)

def Hits (E : Edges) (C : List ℕ) : Prop :=
  ∀ x y, Adj E x y → x ∈ C ∨ y ∈ C

def VertexCover (E : Edges) (k : ℕ) : Prop :=
  ∃ C : List ℕ, C.length ≤ k ∧ (∀ x ∈ C, Vertex [] E x) ∧ Hits E C

/-- Unary fields are self-delimiting. Vertex names can be numbered densely. -/
def field (n : ℕ) : List Bool := List.replicate n true ++ [false]

def declarations : List ℕ → List Bool
  | [] => [false]
  | x :: xs => true :: (field x ++ declarations xs)

/-- Read pairs up to end of input. -/
def instanceBits (E : Edges) (k : ℕ) : List Bool :=
  field k ++ E.flatMap fun e => field e.1 ++ field e.2

/-- Standard edge-list Vertex Cover. Isolated vertices need no records
since deleting them preserves every Vertex Cover answer. -/
def VC (w : List Bool) : Prop :=
  ∃ E k, w = instanceBits E k ∧ VertexCover E k

def TC (w : List Bool) : Prop :=
  ∃ h D E k, w = field h ++ declarations D ++ instanceBits E k ∧ TreeCover D E h k

/-- Deterministic finite control with a read-only input and write-only output.
Each transition copies one bit or emits a constant bit, or halts. -/
inductive Op (Q : Type) where
  | put (b : Bool) (next : Q)
  | copy (next : Q)
  | halt

def run {Q : Type} (step : Q → Op Q) : ℕ → Q → List Bool → Option (List Bool)
  | 0, _, _ => none
  | t+1, q, w =>
    match step q with
    | .put b r => (run step t r w).map (b :: ·)
    | .copy r => match w with
      | [] => some []
      | b :: bs => (run step t r bs).map (b :: ·)
    | .halt => some []

def LinearReduction (A B : List Bool → Prop) : Prop :=
  ∃ (m : ℕ) (q : Fin m) (step : Fin m → Op (Fin m)) (c : ℕ),
    ∀ w : List Bool, ∃ z, run step (c * w.length + c) q w = some z ∧ (A w ↔ B z)

/-- Exact budget characterization and a linear-time many-one reduction
to the variable-height problem, already using only height one. -/
theorem main :
    (∀ D E k, TreeCover D E 1 k ↔
      ∃ C : List ℕ, C.length ≤ k ∧ (∀ x ∈ C, Vertex D E x) ∧ Hits E C ∧
        (∀ x, Vertex D E x → (¬ ∃ y, Adj E x y) → x ∈ C)) ∧
    (∀ E k, VertexCover E k ↔ TreeCover [] E 1 k) ∧
    LinearReduction VC TC := by sorry

end OMA.S_mo_236613_c2
