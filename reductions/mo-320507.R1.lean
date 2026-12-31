import OMAStatements.S_mo_320507

-- Reduction mo-320507.R1 of Can algebras of elementary embeddings be sufficiently described by two element subalgebras?
-- Credit: @adavidzh

namespace OMA.R_mo_320507_R1
open OMA.S_mo_320507
open FirstOrder

/-- First half. -/
def H1 : Prop :=
  ∀ (lam : Ordinal.{0}), Nonempty (Ordinal.{0}) → Order.IsSuccLimit lam →
      ∀ (n : ℕ), 0 < n → ∀ (js : Fin n → ElemEmb lam),
        ∃ j k l : ElemEmb lam,
          ∀ i : Fin n, ∃ m : ElemEmb lam,
            IsApp lam j (js i) m ∧ InStarClosure lam k l m

/-- Second half. -/
def H2 : Prop :=
  ∀ (lam : Ordinal.{0}), ¬ Nonempty (Ordinal.{0}) → Order.IsSuccLimit lam →
      ∀ (n : ℕ), 0 < n → ∀ (js : Fin n → ElemEmb lam),
        ∃ j k l : ElemEmb lam,
          ∀ i : Fin n, ∃ m : ElemEmb lam,
            IsApp lam j (js i) m ∧ InStarClosure lam k l m

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_320507.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro lam
  by_cases hc : Nonempty (Ordinal.{0})
  · exact @h1 lam hc
  · exact @h2 lam hc

end OMA.R_mo_320507_R1
