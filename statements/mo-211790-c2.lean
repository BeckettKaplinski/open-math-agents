-- corrects: mo-211790
import Mathlib

/-!
MathOverflow 211790. Enumerate coordinate faces of the nonnegative orthant.
Project both the cost and the all-ones vector onto the intersection of each
coordinate subspace with the column space. The second vector handles zero
optimal cost. Keep only feasible signed unit directions.
-/

namespace OMA.S_mo_211790_c2
open scoped RealInnerProductSpace
noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def face (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) : Submodule ℝ (Vec n) where
  carrier := {x | (∃ z : Fin n → ℝ, A.mulVec z = ⇑x) ∧ ∀ i ∉ s, x i = 0}
  zero_mem' := ⟨⟨0, by simp⟩, by simp⟩
  add_mem' := by
    rintro x y ⟨⟨u, hu⟩, hx⟩ ⟨⟨v, hv⟩, hy⟩
    exact ⟨⟨u + v, by rw [Matrix.mulVec_add, hu, hv]; rfl⟩,
      fun i hi => by simp [hx i hi, hy i hi]⟩
  smul_mem' := by
    rintro c x ⟨⟨u, hu⟩, hx⟩
    exact ⟨⟨c • u, by rw [Matrix.mulVec_smul, hu]; rfl⟩,
      fun i hi => by simp [hx i hi]⟩

def feasible (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : Prop :=
  ‖x‖ = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∃ z : Fin n → ℝ, A.mulVec z = ⇑x

def ones (n : ℕ) : Vec n := WithLp.toLp 2 (fun _ => 1)

def candidates (A : Matrix (Fin n) (Fin n) ℝ) (w : Vec n) : Finset (Vec n) := by
  classical
  exact (Finset.univ.biUnion fun s : Finset (Fin n) =>
    ({w, ones n} : Finset (Vec n)).biUnion fun v =>
      let p := (face A s).starProjection v
      let u := ‖p‖⁻¹ • p
      ({u, -u} : Finset (Vec n))).filter (feasible A)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (w : Vec n),
    ((candidates A w).Nonempty ↔ ∃ x, feasible A x) ∧
    (∀ x ∈ candidates A w, feasible A x ∧
      ((∀ y ∈ candidates A w, ⟪w, x⟫ ≤ ⟪w, y⟫) ↔
       ∀ y, feasible A y → ⟪w, x⟫ ≤ ⟪w, y⟫)) := by sorry

end
end OMA.S_mo_211790_c2
