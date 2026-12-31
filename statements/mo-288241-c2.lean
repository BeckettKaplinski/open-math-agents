-- corrects: mo-288241
import Mathlib

/-!
MathOverflow 288241 asks for sufficient conditions. We give a numerical test
and also settle the proposed connectivity test negatively. On distinct
nonadjacent pairs, require the three sets of common-neighbor counts (same
row, same column, neither) to be pairwise disjoint. Under this test the only
remaining obstruction is simultaneous self-complementarity.
-/
namespace OMA.S_mo_288241_c2

variable {V W : Type}

def modularProduct (X : SimpleGraph V) (Y : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ (X.Adj p.1 q.1 ↔ Y.Adj p.2 q.2)
  symm := by
    constructor; rintro p q ⟨a,b,h⟩
    exact ⟨a.symm,b.symm, (X.adj_comm _ _).trans (h.trans (Y.adj_comm _ _))⟩
  loopless := by constructor; intro p h; exact h.1 rfl

noncomputable def countCommon (G : SimpleGraph V) (p q : V) : ℕ :=
  Nat.card {z : V // G.Adj p z ∧ G.Adj q z}

def separated (X : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  let G := modularProduct X Y
  ∀ p q r s : V × W, p ≠ q → r ≠ s → ¬ G.Adj p q → ¬ G.Adj r s →
    countCommon G p q = countCommon G r s →
    (p.1 = q.1 ↔ r.1 = s.1) ∧ (p.2 = q.2 ↔ r.2 = s.2)

def onlySimple (X : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  ∀ φ : modularProduct X Y ≃g modularProduct X Y,
    ∃ σ : X ≃g X, ∃ τ : Y ≃g Y, ∀ x y, φ (x,y) = (σ x, τ y)

def hypotheses (X : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  X.Connected ∧ Y.Connected ∧ Xᶜ.Connected ∧ Yᶜ.Connected ∧
    IsEmpty (X ≃g Y) ∧ IsEmpty (X ≃g Yᶜ)

theorem main :
    (∀ (n m : ℕ) (X : SimpleGraph (Fin n)) (Y : SimpleGraph (Fin m)),
      2 ≤ n → 2 ≤ m → hypotheses X Y → separated X Y →
      (onlySimple X Y ↔ ¬ (Nonempty (X ≃g Xᶜ) ∧ Nonempty (Y ≃g Yᶜ)))) ∧
    (∃ (X : SimpleGraph (Fin 4)) (Y : SimpleGraph (Fin 5)),
      hypotheses X Y ∧ ¬ onlySimple X Y) := by sorry

end OMA.S_mo_288241_c2
