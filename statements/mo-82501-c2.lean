-- corrects: mo-82501
import Mathlib

namespace OMA.S_mo_82501_c2

open Polynomial
open scoped Classical

abbrev Chord (n : ℕ) := Fin n × Fin n

noncomputable def chords {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Chord n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ ¬G.Adj e.1 e.2

noncomputable def pathEdges {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
    (e : Chord n) : Finset (Sym2 (Fin n)) :=
  ((h.existsUnique_path e.1 e.2).exists.choose).edges.toFinset

noncomputable def common {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
    (B : Finset (Chord n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun u => ∀ e ∈ B, u ∈ pathEdges h e

/-! 从补图中均匀无放回地选取 p 条弦。对非空边集 A，任选其中一条
边作为切口。若另一个切口没有分开对岸的顶点，则本岸端点必须
与整个对岸分离。两岸分别筛选，所得顶点数的乘积给出端点对数。 -/

variable {n : ℕ}

noncomputable def side (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => (G.deleteEdges {e}).Reachable e.out.1 x

noncomputable def bank (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun x => ∀ f ∈ A,
    (∀ y ∈ Sᶜ, ∀ z ∈ Sᶜ, (G.deleteEdges {f}).Reachable y z) →
      ∀ y ∈ Sᶜ, ¬ (G.deleteEdges {f}).Reachable x y

noncomputable def cutCount (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n))) : ℕ :=
  if ha : A.Nonempty then
    let S := side G ha.choose
    (bank G A S).card * (bank G A Sᶜ).card - (if A.card = 1 then 1 else 0)
  else (chords G).card

noncomputable def singleCount (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℕ :=
  (side G e).card * (n - (side G e).card) - 1

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (h : G.IsTree) (p : ℕ),
    0 < p → p ≤ (chords G).card →
    let Ω := (chords G).powersetCard p
    let denom : ℚ := ((chords G).card.choose p : ℚ)
    (∀ k : ℕ, ((Ω.filter (fun B => (common h B).card = k)).card : ℚ) / denom =
      (∑ A ∈ G.edgeFinset.powerset,
        C ((cutCount G A).choose p : ℚ) * (X - 1) ^ A.card).coeff k / denom) ∧
    ((∑ B ∈ Ω, ((common h B).card : ℚ)) / denom =
      (∑ u ∈ G.edgeFinset, ((singleCount G u).choose p : ℚ)) / denom) := by
  sorry

end OMA.S_mo_82501_c2
