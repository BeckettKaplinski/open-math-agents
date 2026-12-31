-- corrects: mo-280787
import Mathlib

/-!
# The Munk moment in planar motion
https://mathoverflow.net/questions/280787

Use the reduced ideal-fluid model with constant diagonal added inertia in
body axes at the mass centre and no translation-rotation coupling. The angle
is counterclockwise. X,Y are inertial velocity components, while the two
velocities in the question are their projections onto the moving axes.
J includes rotational added inertia. The applied loads include any drag
and other fluid loads outside the added-inertia model.
-/
namespace OMA.S_mo_280787_c2

noncomputable section

def u (a X Y : ℝ) := X * Real.cos a + Y * Real.sin a

def v (a X Y : ℝ) := Y * Real.cos a - X * Real.sin a

def lagrangian (M m₁ m₂ J a X Y w : ℝ) : ℝ :=
  (M * (X^2 + Y^2) + m₁ * (u a X Y)^2 + m₂ * (v a X Y)^2 + J * w^2) / 2

def px (M m₁ m₂ a X Y : ℝ) :=
  M * X + m₁ * u a X Y * Real.cos a - m₂ * v a X Y * Real.sin a

def py (M m₁ m₂ a X Y : ℝ) :=
  M * Y + m₁ * u a X Y * Real.sin a + m₂ * v a X Y * Real.cos a

/-- Under linear momentum balance, both angular Euler–Lagrange and
angular momentum balance about a fixed origin give the same spin equation.
The excess over the applied couple is exactly the Munk moment. -/
theorem main :
    ∀ (M m₁ m₂ J : ℝ) (x y a : ℝ → ℝ) (t Fx Fy τ : ℝ),
    let X := deriv x
    let Y := deriv y
    let w := deriv a
    let P := fun s => px M m₁ m₂ (a s) (X s) (Y s)
    let Q := fun s => py M m₁ m₂ (a s) (X s) (Y s)
    let L := lagrangian M m₁ m₂ J
    let spin := fun s => deriv (L (a s) (X s) (Y s)) (w s)
    let U := u (a t) (X t) (Y t)
    let V := v (a t) (X t) (Y t)
    let moment := (m₁ - m₂) * U * V
    DifferentiableAt ℝ x t → DifferentiableAt ℝ y t →
    DifferentiableAt ℝ a t → DifferentiableAt ℝ w t →
    HasDerivAt P Fx t → HasDerivAt Q Fy t →
    HasDerivAt (fun z => L (a t) z (Y t) (w t)) (P t) (X t) ∧
    HasDerivAt (fun z => L (a t) (X t) z (w t)) (Q t) (Y t) ∧
    (deriv spin t - deriv (fun b => L b (X t) (Y t) (w t)) (a t) = τ ↔
      J * deriv w t = τ + moment) ∧
    (HasDerivAt (fun s => x s * Q s - y s * P s + spin s)
      (x t * Fy - y t * Fx + τ) t ↔ J * deriv w t = τ + moment) ∧
    (moment ≠ 0 ↔ m₁ ≠ m₂ ∧ U ≠ 0 ∧ V ≠ 0) := by
  sorry

end
end OMA.S_mo_280787_c2
