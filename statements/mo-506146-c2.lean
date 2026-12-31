-- corrects: mo-506146
import Mathlib

/-!
MathOverflow 506146. Can the sample orbits alone determine optimal representatives?
We use the displayed ordered flag distance (invariant under simultaneous column
permutation, not under permuting just one argument). For the whole circle we
compare uniform errors via their upper bounds. The interpolation method is fixed
before the unknown target is specified. We include existence of an instance
of the method hypothesis to make the negative result nonvacuous.
-/
namespace OMA.S_mo_506146_c2

abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev Samples (m d : ℕ) := Fin (2*d+1) → M m

def unitaryOnCircle {m : ℕ} (U : ℂ → M m) : Prop :=
  ∀ w, ‖w‖ = 1 → U w ∈ Matrix.unitaryGroup (Fin m) ℂ

/-- Right monomial orbit, encoded as a set of representatives. -/
def orbit {m : ℕ} (A : M m) : Set (M m) :=
  {B | B ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
    ∃ (σ : Equiv.Perm (Fin m)) (t : Fin m → ℂ), (∀ i, ‖t i‖ = 1) ∧
      ∀ r i, B r i = A r (σ i) * t i}

noncomputable def ev {m d : ℕ} (A : Fin (d+1) → M m) (z : ℂ) : M m :=
  ∑ j : Fin (d+1), (z⁻¹ ^ (j:ℕ)) • A j

def Method {m d : ℕ} (z : Fin (2*d+1) → ℂ) (Q : Fin (2*d+1) → Set (M m))
    (F : Samples m d → ℂ → M m) : Prop :=
  ∀ V, (∀ k, V k ∈ Q k) →
    (∀ k, F V (z k) = V k) ∧ unitaryOnCircle (F V) ∧
    ∃ N D : Fin (d+1) → M m, ∀ w : ℂ, ‖w‖ = 1 →
      IsUnit (ev D w).det ∧ F V w = ev N w * (ev D w)⁻¹

noncomputable def proj {m : ℕ} (A : M m) (i r s : Fin m) : ℂ :=
  A r i * star (A s i)

noncomputable def flag {m : ℕ} (A B : M m) : ℝ :=
  Real.sqrt (∑ i, ∑ r, ∑ s, ‖proj A i r s - proj B i r s‖ ^ 2)

def Optimal {m d : ℕ} (z : Fin (2*d+1) → ℂ) (Q : Fin (2*d+1) → Set (M m))
    (F : Samples m d → ℂ → M m) (V : Samples m d) : Prop :=
  (∀ k, V k ∈ Q k) ∧
  ∀ U, unitaryOnCircle U → (∀ k, U (z k) ∈ Q k) →
    ∀ W, (∀ k, W k ∈ Q k) → ∀ b : ℝ,
      (∀ w : ℂ, ‖w‖ = 1 → flag (U w) (F W w) ≤ b) →
      ∀ w : ℂ, ‖w‖ = 1 → flag (U w) (F V w) ≤ b

def InstanceData (m d : ℕ) (z : Fin (2*d+1) → ℂ) (Q : Fin (2*d+1) → Set (M m))
    (F : Samples m d → ℂ → M m) : Prop :=
  2 ≤ m ∧ Function.Injective z ∧ (∀ k, ‖z k‖ = 1) ∧
  (∀ k, ∃ A ∈ Matrix.unitaryGroup (Fin m) ℂ, Q k = orbit A) ∧ Method z Q F

theorem main :
    (∃ m d z Q F, InstanceData m d z Q F) ∧
    ∀ m d z Q F, InstanceData m d z Q F → ¬ ∃ V, Optimal z Q F V := by sorry

end OMA.S_mo_506146_c2
