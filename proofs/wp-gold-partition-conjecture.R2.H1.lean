import OMAReductions.R_wp_gold_partition_conjecture_R2

open OMA.S_wp_gold_partition_conjecture

namespace GoldThree

private abbrev Point := Fin 3
private abbrev Pair := Point × Point
private abbrev Rel := Point → Point → Bool

-- Use the direct permutation enumeration on the rank set.
private def count (r : Rel) (extra : List Pair) : ℕ :=
  letI : Fintype (Equiv.Perm Point) := fintypePerm
  Fintype.card {σ : Equiv.Perm Point //
      (∀ i j, r i j → σ i < σ j) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}

private def table (a b c d e f : Bool) : Rel :=
  ![![false, a, b], ![c, false, d], ![e, f, false]]

private def passes (r : Rel) (x y u v : Point) : Prop :=
  x ≠ y ∧ u ≠ v ∧
    let good := fun p q => count r [] ≥ count r [p] + count r [p, q]
    good (x, y) (u, v) ∧ good (x, y) (v, u) ∧ good (y, x) (u, v) ∧ good (y, x) (v, u)

private instance (r : Rel) (x y u v : Point) : Decidable (passes r x y u v) := by
  unfold passes
  dsimp only
  infer_instance

-- In a transitive table a pair of opposite edges would give a diagonal edge.
-- Thus only strict partial orders with an incomparable pair need a witness.
private theorem finite_check : ∀ a b c d e f : Bool,
    let r := table a b c d e f
    (∀ i j k, r i j → r j k → r i k) →
    (∃ i j, i ≠ j ∧ ¬ r i j ∧ ¬ r j i) →
    ∃ x y u v, passes r x y u v := by
  decide +kernel

-- Transport each admissible ranking across the rank-size identity, keeping all extra comparisons.
private theorem count_eq (P : PartialOrder Point) (r : Rel)
    (hr : ∀ i j, r i j ↔ @LT.lt Point P.toLT i j) (extra : List Pair) :
    @numExt Point inferInstance P extra = count r extra := by
  unfold numExt count
  let _ : Fintype (Equiv.Perm Point) := fintypePerm
  let e := finCongr (Fintype.card_fin 3)
  refine (Nat.card_congr ?_).trans Nat.card_eq_fintype_card
  refine Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl Point) e) ?_
  intro σ
  simp only [hr]
  rfl

end GoldThree

open GoldThree

theorem OMA.solution : OMA.R_wp_gold_partition_conjecture_R2.H1 := by
  classical
  intro P h
  let r := table (decide (@LT.lt Point P.toLT 0 1)) (decide (@LT.lt Point P.toLT 0 2))
    (decide (@LT.lt Point P.toLT 1 0)) (decide (@LT.lt Point P.toLT 1 2))
    (decide (@LT.lt Point P.toLT 2 0)) (decide (@LT.lt Point P.toLT 2 1))
  have hr : ∀ i j, r i j ↔ @LT.lt Point P.toLT i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact decide_eq_true_iff
      | exact iff_of_false Bool.false_ne_true (@lt_irrefl _ P.toPreorder _)
  have ht : ∀ i j k, r i j → r j k → r i k := by
    intro i j k hij hjk
    exact (hr i k).mpr (@lt_trans _ P.toPreorder i j k ((hr i j).mp hij) ((hr j k).mp hjk))
  obtain ⟨a, b, hab, hba⟩ := h
  have hn : ∃ i j, i ≠ j ∧ ¬ r i j ∧ ¬ r j i := by
    refine ⟨a, b, ?_, fun h => hab (@le_of_lt _ P.toPreorder _ _ ((hr a b).mp h)),
      fun h => hba (@le_of_lt _ P.toPreorder _ _ ((hr b a).mp h))⟩
    rintro rfl
    exact hab (@le_refl _ P.toPreorder _)
  obtain ⟨x, y, u, v, hxy, huv, h₁, h₂, h₃, h₄⟩ := finite_check _ _ _ _ _ _ ht hn
  refine ⟨x, y, u, v, hxy, huv, fun p hp q hq => ?_⟩
  rw [count_eq P r hr, count_eq P r hr, count_eq P r hr]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
