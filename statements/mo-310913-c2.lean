-- corrects: mo-310913
import Mathlib

/-!
# Finite formula for the Wasserstein distance (MathOverflow 310913)

For each of the 2^(n²) possible supports S, let A record both marginals
and all entries outside S. Evaluate (A* A)⁻¹ A* b and keep its cost if
the resulting array is a coupling. The minimum of this finite list is W₁.
All matrices being inverted depend only on n and S. Lean assigns zero
to a singular inverse, which cannot yield a coupling here.
Source https://mathoverflow.net/questions/310913
-/

namespace OMA.S_mo_310913_c2
open Matrix
noncomputable section

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Eqn (n : ℕ) := Fin n ⊕ Fin n ⊕ Edge n
variable {n : ℕ}

def Coupling (ν : Fin n → ℝ) (p : Edge n → ℝ) : Prop :=
  (∀ e, 0 ≤ p e) ∧ (∀ i, ∑ j, p (i,j) = 1 / (n : ℝ)) ∧
    (∀ j, ∑ i, p (i,j) = ν j)

def constraints (S : Finset (Edge n)) : (Edge n → ℝ) →ₗ[ℝ] (Eqn n → ℝ) where
  toFun p := Sum.elim (fun i => ∑ j, p (i,j))
    (Sum.elim (fun j => ∑ i, p (i,j)) (fun e => if e ∈ S then 0 else p e))
  map_add' p q := by
    funext k
    rcases k with i | j | e <;> simp [Finset.sum_add_distrib]
    split <;> simp
  map_smul' t p := by
    funext k
    rcases k with i | j | e <;> simp [Finset.mul_sum]

def rhs (ν : Fin n → ℝ) : Eqn n → ℝ :=
  Sum.elim (fun _ => 1 / (n : ℝ)) (Sum.elim ν (fun _ => 0))

def candidate (ν : Fin n → ℝ) (S : Finset (Edge n)) : Edge n → ℝ :=
  let A := LinearMap.toMatrix' (constraints S)
  (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ rhs ν)

def costs (ν : Fin n → ℝ) (w : Edge n → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun S => Coupling ν (candidate ν S))).image
    (fun S => w ⬝ᵥ candidate ν S)

theorem main : ∀ (n d : ℕ), 1 ≤ n →
    ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective x →
    ∀ (ν : Fin n → ℝ), (∀ i, 0 ≤ ν i) → (∑ i, ν i) = 1 →
    ∀ (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i j, 0 ≤ c (x i) (x j)) →
    (∀ i j, c (x i) (x j) = 0 ↔ i = j) →
    (∀ i j, c (x i) (x j) = c (x j) (x i)) →
    (∀ i j k, c (x i) (x k) ≤ c (x i) (x j) + c (x j) (x k)) →
    let w : Edge n → ℝ := fun e => c (x e.1) (x e.2)
    ∃ h : (costs ν w).Nonempty,
      IsLeast {r : ℝ | ∃ p, Coupling ν p ∧ w ⬝ᵥ p = r} ((costs ν w).min' h) := by sorry

end
end OMA.S_mo_310913_c2
