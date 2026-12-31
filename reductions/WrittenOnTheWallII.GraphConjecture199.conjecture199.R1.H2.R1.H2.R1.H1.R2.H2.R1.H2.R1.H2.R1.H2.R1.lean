import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! 1-toughness reduction for Leaf 1 of Written on the Wall II Conjecture 199. -/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- Every triangle-free non-bipartite graph of connectivity at least 2 with diameter at most 3,
maximum degree at most `κ + 1`, induced tree number at most `κ + 2`, and scattering bound
`c(G - U) ≤ |U| + 1` is in fact 1-tough (`c(G - U) ≤ |U|` for every nonempty `U`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 ≤ vertexConnectivity G →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ x y, G.dist x y ≤ 3) →
    (∀ v, (G.neighborFinset v).card ≤ vertexConnectivity G + 1) →
    ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card

/-- Leaf 1 restricted to 1-tough graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → Gᶜ.Connected → 8 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ((∀ x y, G.dist x y ≤ 3) ∧
      (∀ v, (G.neighborFinset v).card ≤ vertexConnectivity G + 1) ∧
      (∃ v, (G.neighborFinset v).card = vertexConnectivity G) ∧
      ∀ (S : Finset V), S.card = vertexConnectivity G →
        ∀ x y : ↥((S : Set V)ᶜ), ¬ (G.induce ((S : Set V)ᶜ)).Reachable x y →
          G.neighborFinset x.val = S ∨ G.neighborFinset y.val = S) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main :
    H1 → H2 →
      OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ hc hcc hk hi ht hsep hnb hf hg h5 hn hprop
  exact h2 G hc hcc hk hi ht
    (h1 G hc (by omega) ht hsep hnb hf hprop.1 hprop.2.1)
    hnb hf hg h5 hn hprop

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
