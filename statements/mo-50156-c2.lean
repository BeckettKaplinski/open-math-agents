-- corrects: mo-50156
import Mathlib

/-!
原题 https://mathoverflow.net/questions/50156 询问共轭指数下的转置关系。
这里检验经典转置等式能否推广。分别采用原题的两种 Rayleigh–Weyl 公式，
不预设它们在一般指数下相等。主定理断言两种推广各有反例。
-/
namespace OMA.S_mo_50156_c2

open scoped ENNReal Matrix
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def lp {n : ℕ} (p : ℝ≥0∞) (x : Vec n) : ℝ :=
  if p = ∞ then ‖x‖ else (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal)

def ratio {n : ℕ} (p : ℝ≥0∞) (M : Mat n) (x : Vec n) : ℝ≥0∞ :=
  ENNReal.ofReal (lp p (M.mulVec x) / lp p x)

def minMax {n : ℕ} (p : ℝ≥0∞) (M : Mat n) (k : ℕ) : ℝ≥0∞ :=
  ⨅ F : Submodule ℝ (Vec n), ⨅ (_ : Module.finrank ℝ F = n + 1 - k),
    ⨆ x ∈ F, ⨆ (_ : x ≠ 0), ratio p M x

def maxMin {n : ℕ} (p : ℝ≥0∞) (M : Mat n) (k : ℕ) : ℝ≥0∞ :=
  ⨆ F : Submodule ℝ (Vec n), ⨆ (_ : Module.finrank ℝ F = k),
    ⨅ x ∈ F, ⨅ (_ : x ≠ 0), ratio p M x

def failsTranspose (s : {n : ℕ} → ℝ≥0∞ → Mat n → ℕ → ℝ≥0∞) : Prop :=
  ∃ (n k : ℕ) (p q : ℝ≥0∞) (M : Mat n), 1 ≤ k ∧ k ≤ n ∧
    1 ≤ p ∧ 1 ≤ q ∧ p⁻¹ + q⁻¹ = 1 ∧ s p M k ≠ s q Mᵀ k

theorem main : failsTranspose (@minMax) ∧ failsTranspose (@maxMin) := by sorry

end
end OMA.S_mo_50156_c2
