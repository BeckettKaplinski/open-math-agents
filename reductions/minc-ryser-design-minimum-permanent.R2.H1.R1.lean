import OMAReductions.R_minc_ryser_design_minimum_permanent_R2

/-!
Pins and threshold counts for the order-three plane problem.

Group column sets by their multiset of heights on six rows. Also record
which of up to five specified columns are present. Two histograms in
each group give a lower bound independent of how entries in the group
are paired. The six rows used for the histograms need not maximize overlap.
The residual search must escape this bound for every such choice.

Source: @PythonProgrammer77, R2 and the notes on grouping by column heights.
Credit: @iKzN
-/

namespace OMA.R_minc_ryser_design_minimum_permanent_R2_H1_R1

open OMA.S_minc_ryser_design_minimum_permanent Finset

private lemma energy (A D : Matrix (Fin 13) (Fin 13) ℕ) (hd : IsDesign D 4 1)
    (S : Finset (Fin 13)) (hs : S.card = 6) :
    (∑ i ∈ S, ∑ j ∈ S,
      (((A * A.transpose) i j : ℤ) - ((D * D.transpose) i j : ℤ))) =
      ((∑ j, (∑ i ∈ S, A i j) ^ 2 : ℕ) : ℤ) - 54 := by
  have ea : (∑ i ∈ S, ∑ j ∈ S, (A * A.transpose) i j) =
      ∑ j, (∑ i ∈ S, A i j) ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc
      _ = ∑ i ∈ S, ∑ k, ∑ j ∈ S, A i k * A j k := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ k, ∑ i ∈ S, ∑ j ∈ S, A i k * A j k := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro k _
        simp only [← mul_sum, ← sum_mul, sq]
  have ed : (∑ i ∈ S, ∑ j ∈ S, (D * D.transpose) i j) = 54 := by
    have row (i : Fin 13) (hi : i ∈ S) : (∑ j ∈ S, (D * D.transpose) i j) = 9 := by
      rw [hd.2]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul, sum_add_distrib]
      simp [hi, hs]
    rw [sum_congr rfl row]
    simp [hs]
  simp only [sum_sub_distrib, ← Nat.cast_sum, ea, ed]
  norm_num

/-- Count forced intersections of superlevel sets, separately in each fibre. -/
def H1 : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq β] (key : α → β) (f g : α → ℕ) (n m : ℕ),
    let B := fun b => univ.filter (fun x => key x = b)
    (∑ b ∈ univ.image key, ∑ i ∈ range n, ∑ j ∈ range m,
      (((B b).filter (fun x => i < f x)).card +
       ((B b).filter (fun x => j < g x)).card - (B b).card)) ≤ ∑ x, f x * g x

/-- Row scores on a maximum-energy six-set. Comparing with the opposite
    side minus one row gives the bound six. A swap gives the second bound. -/
def H2 : Prop :=
  ∀ (A : Matrix (Fin 13) (Fin 13) ℕ) (S : Finset (Fin 13)), Lambda A 4 → S.card = 6 →
    let h := fun (U : Finset (Fin 13)) j => ∑ i ∈ U, A i j
    let Q := fun U => ∑ j, h U j ^ 2
    let r := fun i => ∑ j, A i j * h S j
    (∀ U, U.card = 6 → Q U ≤ Q S) →
      (∀ y ∉ S, r y ≤ 6) ∧
      ∀ x ∈ S, ∀ y ∉ S, r y + 4 ≤ r x + (A * A.transpose) x y

/-- Only cuts passing the row tests and matrices for which every pinned
    histogram bound falls short of 3852 need further analysis. -/
def H3 : Prop :=
  ∀ (A : Matrix (Fin 13) (Fin 13) ℕ), Lambda A 4 →
    let h := fun (U : Finset (Fin 13)) j => ∑ i ∈ U, A i j
    let Q := fun U => ∑ j, h U j ^ 2
    ∀ S : Finset (Fin 13), S.card = 6 → 54 < Q S → (∀ U, U.card = 6 → Q U ≤ Q S) →
    let r := fun i => ∑ j, A i j * h S j
    (∀ y ∉ S, r y ≤ 6) →
    (∀ x ∈ S, ∀ y ∉ S, r y + 4 ≤ r x + (A * A.transpose) x y) →
    (∀ U P : Finset (Fin 13), U.card = 6 → P.card ≤ 5 →
      let key := fun T : Finset (Fin 13) => (P ∩ T, T.val.map (h U))
      let f := fun T : Finset (Fin 13) =>
        ∑ e : {i // i ∈ U} ≃ {j // j ∈ T}, ∏ i : {i // i ∈ U}, A i.val (e i).val
      let g := fun T : Finset (Fin 13) =>
        ∑ e : {i // i ∉ U} ≃ {j // j ∉ T}, ∏ i : {i // i ∉ U}, A i.val (e i).val
      let B := fun b => univ.filter (fun T => key T = b)
      ∀ n m : ℕ, (∑ b ∈ univ.image key, ∑ i ∈ range n, ∑ j ∈ range m,
        (((B b).filter (fun T => i < f T)).card +
         ((B b).filter (fun T => j < g T)).card - (B b).card)) < 3852) →
    3852 ≤ per A

theorem main : H1 → H2 → H3 → OMA.R_minc_ryser_design_minimum_permanent_R2.H1 := by
  classical
  intro count scores residual A D ha hd w t S hs pos best
  let h := fun (U : Finset (Fin 13)) j => ∑ i ∈ U, A i j
  let Q := fun U => ∑ j, h U j ^ 2
  have norm (U : Finset (Fin 13)) (hu : U.card = 6) : t U = (Q U : ℤ) - 54 :=
    energy A D hd U hu
  have high : 54 < Q S := by rw [norm S hs] at pos; omega
  have mx (U : Finset (Fin 13)) (hu : U.card = 6) : Q U ≤ Q S := by
    have b := best U hu
    rw [norm U hu, norm S hs] at b
    omega
  obtain ⟨ceiling,swap⟩ := scores A S ha hs mx
  rw [← OMA.R_minc_ryser_design_minimum_permanent_R2.cut A S]
  by_contra fail
  apply fail
  apply residual A ha S hs high mx ceiling swap
  intro U P _ _ key f g B n m
  have val : (∑ T, f T * g T) = per A :=
    (OMA.R_minc_ryser_design_minimum_permanent_R2.cut A U).symm
  exact lt_of_le_of_lt (count _ _ key f g n m) (val.symm ▸ Nat.lt_of_not_ge fail)

end OMA.R_minc_ryser_design_minimum_permanent_R2_H1_R1
