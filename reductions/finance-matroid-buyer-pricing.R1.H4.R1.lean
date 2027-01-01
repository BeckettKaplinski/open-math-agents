import OMAReductions.R_finance_matroid_buyer_pricing_R1

/-!
# Counting obstructions to acyclic exchange, by symmetric difference

Credit: @iKzN. The exchange graph and H4 are from @zebramaster's R1.

Put A = bases of the first matroid, B = bases of the dual of the second.
Use ordered pairs of common bases whose intersection cannot be strictly
shrunk by inclusion while fixing either member. These include all pairs
of minimum intersection size, but do not require global optimality.

A directed cycle gives a different A,B pair with the same two directed
differences (H1). If every common pair fails, the local condition forces
both new bases to be exclusive. Their directed differences recover the
old pair uniquely (H2). Hence for every support W the number of such
common pairs is bounded by the number of exclusive pairs on W.
H3 retains just the instances that pass all these counting tests.
-/

namespace OMA.R_finance_matroid_buyer_pricing_R1_H4_R1

open scoped Classical

def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M N : Matroid α) (X Y : Set α),
    M.IsBase X → N.IsBase Y →
    (∃ x, Relation.TransGen (fun u v =>
      (u ∈ X ∩ Y ∧ v ∈ S \ (X ∪ Y) ∧ M.IsBase (insert v (X \ {u}))) ∨
      (u ∈ S \ (X ∪ Y) ∧ v ∈ X ∩ Y ∧ N.IsBase (insert u (Y \ {v})))) x x) →
    ∃ U V, M.IsBase U ∧ N.IsBase V ∧ U \ V = X \ Y ∧ V \ U = Y \ X ∧ U ≠ X

def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (A B : Set (Set α)),
    (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) →
    (∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y) →
    let C := A ∩ B
    let D := {p : Set α × Set α | p.1 ∈ C ∧ p.2 ∈ C ∧
      ∀ T ∈ C, ¬ T ∩ p.2 ⊂ p.1 ∩ p.2 ∧ ¬ p.1 ∩ T ⊂ p.1 ∩ p.2}
    let supp := fun p : Set α × Set α => (p.1 \ p.2) ∪ (p.2 \ p.1)
    (∀ p ∈ D, ∃ U ∈ A, ∃ V ∈ B,
      U \ V = p.1 \ p.2 ∧ V \ U = p.2 \ p.1 ∧ U ≠ p.1) →
    ∀ W : Set α,
      {p ∈ D | supp p = W}.ncard ≤
      {q : Set α × Set α | q.1 ∈ A \ B ∧ q.2 ∈ B \ A ∧ supp q = W}.ncard

def H3 : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    (∃ C, M₁.IsBase C ∧ M₂.dual.IsBase C) →
    (∀ T, T ⊆ S → T.Nonempty → (S \ T).Nonempty →
      ∀ B₁ B₂, M₁.IsBase B₁ → M₂.IsBase B₂ → Disjoint B₁ B₂ → B₁ ∪ B₂ = S →
        ¬ ((M₁.restrict T).IsBase (B₁ ∩ T) ∧ (M₂.restrict T).IsBase (B₂ ∩ T))) →
    (∀ C₁ C₂, M₁.IsBase C₁ → M₂.dual.IsBase C₁ → M₁.IsBase C₂ → M₂.dual.IsBase C₂ →
      (∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
        (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
        (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) →
      2 ≤ (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card) →
    let A := {X | M₁.IsBase X}
    let B := {X | M₂.dual.IsBase X}
    let C := A ∩ B
    let D := {p : Set α × Set α | p.1 ∈ C ∧ p.2 ∈ C ∧
      ∀ T ∈ C, ¬ T ∩ p.2 ⊂ p.1 ∩ p.2 ∧ ¬ p.1 ∩ T ⊂ p.1 ∩ p.2}
    let supp := fun p : Set α × Set α => (p.1 \ p.2) ∪ (p.2 \ p.1)
    (∀ W : Set α,
      {p ∈ D | supp p = W}.ncard ≤
      {q : Set α × Set α | q.1 ∈ A \ B ∧ q.2 ∈ B \ A ∧ supp q = W}.ncard) →
    ∃ C₁ C₂, M₁.IsBase C₁ ∧ M₂.dual.IsBase C₁ ∧ M₁.IsBase C₂ ∧ M₂.dual.IsBase C₂ ∧
      ∀ x, ¬ Relation.TransGen (fun u v =>
        (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
        (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.dual.IsBase (insert u (C₂ \ {v})))) x x

theorem main : H1 → H2 → H3 → OMA.R_finance_matroid_buyer_pricing_R1.H4 := by
  intro flip count residual α _ S M N hm hn common tight large
  by_contra fail
  apply fail
  apply residual α S M N hm hn common tight large
  apply count α {X | M.IsBase X} {X | N.dual.IsBase X}
  · intro X hx Y hy h
    change M.IsBase X at hx
    change M.IsBase Y at hy
    exact hx.eq_of_subset_indep hy.indep h
  · intro X hx Y hy h
    change N.dual.IsBase X at hx
    change N.dual.IsBase Y at hy
    exact hx.eq_of_subset_indep hy.indep h
  rintro ⟨X,Y⟩ ⟨⟨xm,xn⟩,⟨ym,yn⟩,_⟩
  obtain ⟨U, V, hu, hv, d, e, ne⟩ := flip α S M N.dual X Y xm yn
    (not_forall_not.mp (fun h => fail ⟨X,Y,xm,xn,ym,yn,h⟩))
  exact ⟨U, hu, V, hv, d, e, ne⟩

end OMA.R_finance_matroid_buyer_pricing_R1_H4_R1
