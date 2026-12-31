-- corrects: mo-217986
import Mathlib

/-! # Parameter uncertainties in LQR
https://mathoverflow.net/questions/217986
On the stable domain, solve a scalar equation in the changed entries alone.
The adjugate computes the change from the nominal Riccati solution.
The two locations may coincide, or the second amplitude may be zero. -/
namespace OMA.S_mo_217986_c2

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev I (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

/-- The closed-loop fundamental matrix starts at identity and decays to zero. -/
def Stable (F : M n) : Prop :=
  ∃ T : ℝ → M n, T 0 = 1 ∧ (∀ t, HasDerivAt T (F * T t) t) ∧ Tendsto T atTop (𝓝 0)

def lyap (F P : M n) := Fᵀ * P + P * F

def flat (P : M n) : I n → ℝ := fun i => P i.1 i.2
def unflat (v : I n → ℝ) : M n := Matrix.of fun i j => v (i,j)

def operatorMat (F : M n) : Matrix (I n) (I n) ℝ :=
  LinearMap.toMatrix' (R := ℝ) (m := I n) (n := I n)
    { toFun := fun v => flat (lyap F (unflat v))
      map_add' := by
        intro v w
        have e : unflat (v+w) = unflat v + unflat w := rfl
        rw [e, lyap, mul_add, add_mul, add_add_add_comm]
        rfl
      map_smul' := by
        intro a v
        have e : unflat (a • v) = a • unflat v := rfl
        rw [e, lyap, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
        rfl }

def cost (x : Fin n → ℝ) (P : M n) : ℝ := x ⬝ᵥ (P *ᵥ x)

theorem main : ∀ (n m : ℕ) (A Q S : M n) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : M m) (K : Matrix (Fin m) (Fin n) ℝ),
    Q.PosSemidef → R.PosDef → S.PosSemidef →
    R * K = Bᵀ * S → Aᵀ * S + S * A - S * B * K + Q = 0 →
    Stable (A - B * K) →
    (∀ U : M n, lyap (A - B * K) U + (Q + Kᵀ * R * K) = 0 ↔ U = S ∧ Uᵀ = U) ∧
    ∀ (i j : I n) (u v : ℝ) (x : Fin n → ℝ) (J₀ : ℝ),
    let D : M n := Matrix.single i.1 i.2 u + Matrix.single j.1 j.2 v
    let F := A + D - B * K
    let W := Q + Kᵀ * R * K
    let L := operatorMat F
    Stable F →
    L.det ≠ 0 ∧
    (∃! P : M n, lyap F P + W = 0) ∧
    ((∃ P : M n, Pᵀ = P ∧ lyap F P + W = 0 ∧ cost x P = J₀) ↔
      cost x (unflat (L.adjugate *ᵥ flat (-(Dᵀ * S + S * D)))) =
        L.det * (J₀ - cost x S)) := by sorry

end OMA.S_mo_217986_c2
