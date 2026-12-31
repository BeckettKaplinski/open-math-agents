import OMAReductions.R_aharoni_berger_ziv_common_independent_set_cover_R1

/-!
# Reduction to base partitions with no common tight subset

Credit: @iKzN. Parent normalization: @para1lel, R1.H2.

Put r = ceil(n/k). Add the same k*r - n free points to each matroid
and truncate to rank r. Separate equitable colourings now give partitions
into bases. Every common colouring projects back along Sum.inl.

In a partition into k bases, a subset X is tight if all k intersections
are bases of X (equivalently, |X| = k rank(X)). Joint tightness allows
restriction and contraction in both matroids at once. The two covers can
be united colour by colour. H3 is the remaining common-cover problem.
-/

namespace OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1

open scoped Matroid

def H1 : Prop :=
  ∀ (k n d r : ℕ) (M : Matroid (Fin n)), 0 < k → n + d = k * r →
    M.E = Set.univ →
    (∃ I : Fin k → Set (Fin n),
      (∀ j, M.Indep (I j)) ∧ Pairwise (Function.onFun Disjoint I) ∧ (⋃ j, I j) = Set.univ) →
    ∃ N : Matroid (Fin n ⊕ Fin d), N.E = Set.univ ∧
      (∀ X, N.Indep X ↔ M.Indep (Sum.inl ⁻¹' X) ∧ X.ncard ≤ r) ∧
      ∃ P : Fin k → Set (Fin n ⊕ Fin d),
        (∀ j, N.IsBase (P j)) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ j, P j) = N.E

def H2 : Prop :=
  ∀ (α : Type) [Finite α] (M : Matroid α) (k : ℕ) (P : Fin k → Set α) (X : Set α),
    X ⊆ M.E → (∀ j, M.IsBase (P j)) → Pairwise (Function.onFun Disjoint P) →
    (⋃ j, P j) = M.E → (∀ j, M.IsBasis (P j ∩ X) X) →
    (∃ U : Fin k → Set α,
      (∀ j, (M ↾ X).IsBase (U j)) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (⋃ j, U j) = (M ↾ X).E) ∧
    (∃ W : Fin k → Set α,
      (∀ j, (M ／ X).IsBase (W j)) ∧ Pairwise (Function.onFun Disjoint W) ∧
      (⋃ j, W j) = (M ／ X).E) ∧
    (∀ U W, (M ↾ X).Indep U → (M ／ X).Indep W → M.Indep (U ∪ W))

def H3 : Prop :=
  ∀ (α : Type) [Finite α] (E : Set α) (M N : Matroid α) (k : ℕ), 3 ≤ k →
    M.E = E → N.E = E →
    ∀ P Q : Fin k → Set α,
      (∀ j, M.IsBase (P j)) → Pairwise (Function.onFun Disjoint P) → (⋃ j, P j) = M.E →
      (∀ j, N.IsBase (Q j)) → Pairwise (Function.onFun Disjoint Q) → (⋃ j, Q j) = N.E →
      (¬ ∃ X : Set α, X.Nonempty ∧ X ⊂ E ∧
        (∀ j, M.IsBasis (P j ∩ X) X) ∧ ∀ j, N.IsBasis (Q j ∩ X) X) →
      ∃ S : Fin (k + 1) → Set α,
        (∀ j, M.Indep (S j) ∧ N.Indep (S j)) ∧ (⋃ j, S j) = E

section Helpers

private theorem assemble (split : H2) (core : H3) {α : Type} [Finite α]
    {k : ℕ} (hk : 3 ≤ k) (E : Set α) (M N : Matroid α) (hm : M.E = E) (hn : N.E = E)
    (pm : ∃ P : Fin k → Set α,
      (∀ j, M.IsBase (P j)) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ j, P j) = M.E)
    (pn : ∃ Q : Fin k → Set α,
      (∀ j, N.IsBase (Q j)) ∧ Pairwise (Function.onFun Disjoint Q) ∧ (⋃ j, Q j) = N.E) :
    ∃ S : Fin (k + 1) → Set α,
      (∀ j, M.Indep (S j) ∧ N.Indep (S j)) ∧ (⋃ j, S j) = E := by
  obtain ⟨P, hp, dp, cp⟩ := pm
  obtain ⟨Q, hq, dq, cq⟩ := pn
  by_cases cut : ∃ X : Set α, X.Nonempty ∧ X ⊂ E ∧
      (∀ j, M.IsBasis (P j ∩ X) X) ∧ ∀ j, N.IsBasis (Q j ∩ X) X
  · obtain ⟨X, hne, hX, tp, tq⟩ := cut
    obtain ⟨a, b, glueM⟩ := split α M k P X (hm.symm ▸ hX.1) hp dp cp tp
    obtain ⟨c, d, glueN⟩ := split α N k Q X (hn.symm ▸ hX.1) hq dq cq tq
    have left : X.ncard < E.ncard := Set.ncard_lt_ncard hX
    have right : (E \ X).ncard < E.ncard := by
      obtain ⟨x, hx⟩ := hne
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h (hX.1 hx)).2 hx⟩
    obtain ⟨U, hu, cu⟩ := assemble split core hk X (M ↾ X) (N ↾ X) rfl rfl a c
    obtain ⟨W, hw, cw⟩ := assemble split core hk (E \ X) (M ／ X) (N ／ X)
      (by rw [Matroid.contract_ground, hm]) (by rw [Matroid.contract_ground, hn]) b d
    refine ⟨fun j => U j ∪ W j, fun j =>
      ⟨glueM _ _ (hu j).1 (hw j).1, glueN _ _ (hu j).2 (hw j).2⟩, ?_⟩
    rw [Set.iUnion_union_distrib, cu, cw, Set.union_sdiff_cancel hX.1]
  · exact core α E M N k hk hm hn P Q hp dp cp hq dq cq cut
termination_by E.ncard
decreasing_by all_goals assumption

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1.H2 := by
  intro normalize split core k n M N hk _ hm hn _ pm pn
  have pos : 0 < k := by omega
  let r := n / k + if n % k = 0 then 0 else 1
  let d := k * r - n
  have count : n + d = k * r := by
    have h := Nat.div_add_mod n k
    have hn' := Nat.mod_lt n pos
    dsimp [d, r]
    rw [Nat.mul_add]
    split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  obtain ⟨A, ha, ia, pa⟩ := normalize k n d r M pos count hm pm
  obtain ⟨B, hb, ib, pb⟩ := normalize k n d r N pos count hn pn
  obtain ⟨S, hs, cs⟩ := assemble split core hk Set.univ A B ha hb pa pb
  refine ⟨fun j => Sum.inl ⁻¹' S j, fun j =>
    ⟨((ia _).mp (hs j).1).1, ((ib _).mp (hs j).2).1⟩, ?_⟩
  rw [← Set.preimage_iUnion, cs, Set.preimage_univ]

end OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1
