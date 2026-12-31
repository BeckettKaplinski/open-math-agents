-- corrects: mo-366789
import Mathlib

/-!
MathOverflow 366789, Olver (2.123). We test the general form on the equations
as written, then distinguish their zero set in full second jets from the
order-two prolongation. The latter is exactly the analytic solution variety.
Source https://mathoverflow.net/questions/366789
-/

namespace OMA.S_mo_366789_c2

open Filter Topology

/-- Component, time order and spatial multi-index. Only entries through
the maximum order are used, so extensions of a finite jet are immaterial. -/
abbrev Table (q d : ℕ) := Fin q → ℕ → (Fin d → ℕ) → ℝ

/-- An analytic solved system with positive component orders n.
Each RHS selects finitely many arguments. For component b their total
order is at most n b and the pure leading time derivative is excluded. -/
def GeneralKovalevskaya {q d : ℕ} (n : Fin q → ℕ)
    (P : (ℝ × (Fin d → ℝ)) → Table q d → Prop) : Prop :=
  (∀ b, 0 < n b) ∧
  ∃ (m : ℕ) (b : Fin m → Fin q) (k : Fin m → ℕ) (s : Fin m → Fin d → ℕ)
    (Γ : Fin q → (ℝ × (Fin d → ℝ)) × (Fin m → ℝ) → ℝ),
    (∀ i, k i + (∑ j, s i j) ≤ n (b i) ∧ k i < n (b i)) ∧
    (∀ a z, AnalyticAt ℝ (Γ a) z) ∧
    ∀ p J, P p J ↔ ∀ a, J a (n a) 0 = Γ a (p, fun i => J (b i) (k i) (s i))

def orders (a : Fin 2) : ℕ := if a = 0 then 1 else 2

def system (_ : ℝ × (Fin 1 → ℝ)) (J : Table 2 1) : Prop :=
  J 0 1 0 = J 1 0 0 ∧ J 1 2 0 = J 0 0 (fun _ => 1)

structure Coords where
  val : ℝ
  t : ℝ
  x : ℝ
  tt : ℝ
  tx : ℝ
  xx : ℝ

structure Jet where
  base : ℝ × ℝ
  u : Coords
  v : Coords

def entry (c : Coords) (k l : ℕ) : ℝ :=
  match k, l with
  | 0, 0 => c.val
  | 1, 0 => c.t
  | 0, 1 => c.x
  | 2, 0 => c.tt
  | 1, 1 => c.tx
  | 0, 2 => c.xx
  | _, _ => 0

def raw (J : Jet) : Prop :=
  system (J.base.1, fun _ => J.base.2)
    (fun a k s => entry (if a = 0 then J.u else J.v) k (s 0))

def prolonged (J : Jet) : Prop :=
  raw J ∧ J.u.tt = J.v.t ∧ J.u.tx = J.v.x

abbrev FieldFn := ℝ × ℝ → ℝ

noncomputable def Dt (f : FieldFn) (p : ℝ × ℝ) := deriv (fun t => f (t, p.2)) p.1
noncomputable def Dx (f : FieldFn) (p : ℝ × ℝ) := deriv (fun x => f (p.1, x)) p.2

noncomputable def jetAt (f : FieldFn) (p : ℝ × ℝ) : Coords :=
  ⟨f p, Dt f p, Dx f p, Dt (Dt f) p, Dx (Dt f) p, Dx (Dx f) p⟩

def realized (J : Jet) : Prop :=
  ∃ U V : FieldFn, AnalyticAt ℝ U J.base ∧ AnalyticAt ℝ V J.base ∧
    (∀ᶠ p in 𝓝 J.base, Dt U p = V p ∧ Dt (Dt V) p = Dx U p) ∧
    jetAt U J.base = J.u ∧ jetAt V J.base = J.v

theorem main : GeneralKovalevskaya orders system ∧
    {J | realized J} = {J | prolonged J} ∧
    {J | realized J} ⊂ {J | raw J} := by sorry

end OMA.S_mo_366789_c2
