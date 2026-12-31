-- corrects: mo-485351
import Mathlib

/-!
MathOverflow 485351 的正则系综问题。两侧顶点都有标号，边权为任意自然数，零表示无边。
用非负、总和为一的质量函数表示网络分布。约束是每个顶点的期望度和期望强度。
先按概率 p 决定是否连边，再在正整数上按几何分布抽取权重。
各边独立，所得联合分布在所有满足期望约束的分布中最大化 Shannon 熵。
-/

namespace OMA.S_mo_485351_c2

noncomputable section

abbrev Edge (m n : ℕ) := Fin m × Fin n
abbrev Network (m n : ℕ) := Edge m n → ℕ
abbrev Moments (m n : ℕ) := Edge m n → ℝ × ℝ

variable {m n : ℕ}

def link (k : ℕ) : ℝ := if k = 0 then 0 else 1

def star (v : Fin m ⊕ Fin n) : Finset (Edge m n) :=
  match v with
  | .inl i => Finset.univ.filter fun e => e.1 = i
  | .inr j => Finset.univ.filter fun e => e.2 = j

/-- 每条边记录存在概率与超过第一单位的期望权重，两者之和是期望权重。 -/
def margins (w : Network m n) (x : Moments m n) : Prop :=
  ∀ v : Fin m ⊕ Fin n,
    (∑ e ∈ star v, (x e).1) = ∑ e ∈ star v, link (w e) ∧
    (∑ e ∈ star v, ((x e).1 + (x e).2)) = ∑ e ∈ star v, (w e : ℝ)

def law (P : Network m n → ℝ) : Prop :=
  (∀ g, 0 ≤ P g) ∧ HasSum P 1

def realizes (P : Network m n → ℝ) (x : Moments m n) : Prop :=
  ∀ e, HasSum (fun g => P g * link (g e)) (x e).1 ∧
    HasSum (fun g => P g * (g e : ℝ)) ((x e).1 + (x e).2)

def edgeMass (p r : ℝ) : ℕ → ℝ
  | 0 => 1 - p
  | k + 1 => p * (1 - r) * r ^ k

def sample (p r : Edge m n → ℝ) (g : Network m n) : ℝ :=
  ∏ e, edgeMass (p e) (r e) (g e)

theorem main : ∀ (m n : ℕ) (w : Network m n),
    ∃ (p r : Edge m n → ℝ) (H : ℝ),
      (∀ e, p e ∈ Set.Icc (0 : ℝ) 1 ∧ r e ∈ Set.Ico (0 : ℝ) 1) ∧
      law (sample p r) ∧
      (∃ x, margins w x ∧ realizes (sample p r) x) ∧
      HasSum (fun g => Real.negMulLog (sample p r g)) H ∧
      ∀ (Q : Network m n → ℝ), law Q → (∃ y, margins w y ∧ realizes Q y) →
        ∃ K : ℝ, HasSum (fun g => Real.negMulLog (Q g)) K ∧ K ≤ H := by
  sorry

end

end OMA.S_mo_485351_c2
