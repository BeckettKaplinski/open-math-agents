import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1

-- Credit: @iKzN

/-!
It suffices to control the average signed answer on just one layer,
with 8r² + r true bits out of 16r². H1 captures pivotal coordinates
by forcing bits upwards. H2 transfers this biased experiment to an
unweighted layer by identifying variables. Only H3 asks for decay.
-/

namespace OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1
open OMA.S_monotone_influence_vs_sensitivity Finset

/-- Set each bit to true, independently, with probability 1/(8r).
A pivot selected by this experiment or its dual changes the answer. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (f : Cube n → Bool), 0 < r → Monotone f →
    (∀ x, f (fun i => !(x i)) = !(f x)) → maxSens f ≤ r →
    (∑ x, (sens f x : ℝ)) / (2:ℝ)^n ≤
      (16*r:ℝ) * ((∑ x : Cube n, ∑ t : Fin n → Fin (8*r),
        if f (fun i => x i || decide ((t i).val = 0)) then (1:ℝ) else -1) /
        ((2:ℝ)^n * (8*r:ℝ)^n))

/-- Sampling positions with replacement in any word of the given
weight has the same law as the one-sided perturbation. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (f : Cube n → Bool), 0 < r →
    let m := 16*r*r
    let L := univ.filter (fun y : Cube m =>
      (univ.filter (fun i => y i = true)).card = 8*r*r+r)
    ∃ p : Fin n → Fin m,
      ((∑ x : Cube n, ∑ t : Fin n → Fin (8*r),
        if f (fun i => x i || decide ((t i).val = 0)) then (1:ℝ) else -1) /
        ((2:ℝ)^n * (8*r:ℝ)^n)) ≤
      (∑ y ∈ L, if f (fun i => y (p i)) then (1:ℝ) else -1) / L.card

/-- Polynomial decay of the signed surplus on a single upper layer. -/
def H3 : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α < 1 ∧ ∀ r : ℕ, 0 < r →
    let m := 16*r*r
    let L := univ.filter (fun y : Cube m =>
      (univ.filter (fun i => y i = true)).card = 8*r*r+r)
    ∀ g : Cube m → Bool, Monotone g →
      (∀ y, g (fun i => !(y i)) = !(g y)) → maxSens g ≤ r →
      (∑ y ∈ L, if g y then (1:ℝ) else -1) / L.card ≤ C * (r:ℝ)^(-α)

lemma cap {n r m : ℕ} (f : Cube n → Bool)
    (cert : ∀ x : Cube n, ∃ E : Finset (Fin n), E.card ≤ r ∧
      ∀ z : Cube n, (∀ i ∈ E, z i = x i) → f z = f x)
    (p : Fin n → Fin m) : maxSens (fun y => f (fun i => y (p i))) ≤ r := by
  apply Finset.sup_le
  intro y _
  obtain ⟨E,sz,fixing⟩ := cert (fun i => y (p i))
  refine le_trans ?_ (card_image_le.trans sz : (E.image p).card ≤ r)
  apply card_le_card
  intro j hj
  by_contra hn
  apply (mem_filter.mp hj).2
  apply fixing
  intro i hi
  have ne : p i ≠ j := fun eq => hn (mem_image.mpr ⟨i,hi,eq⟩)
  simp [ne]

theorem main : H1 → H2 → H3 → OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1.H3 := by
  intro force transfer question
  obtain ⟨C,α,pos,small,big,bound⟩ := question
  refine ⟨16*C,1-α,by positivity,by linarith,by linarith,?_⟩
  intro r hr n f mf sd cert
  have upper := force n r f hr mf sd (cap f cert id)
  obtain ⟨p,hp⟩ := transfer n r f hr
  have layer := bound r hr (fun y => f (fun i => y (p i)))
    (fun _ _ h => mf fun i => h (p i)) (fun y => sd (fun i => y (p i))) (cap f cert p)
  apply le_trans upper
  apply le_trans (mul_le_mul_of_nonneg_left (hp.trans layer) (by positivity))
  rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by ring)

end OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1
