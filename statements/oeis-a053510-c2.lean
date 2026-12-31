-- corrects: oeis-a053510
import Mathlib

/-!
OEIS A053510，取 Cheng 等人《Some consequences of Schanuel's Conjecture》
中关于 π 及其迭代对数的结论的前两项。这里取实对数，并将两个数嵌入复数域。
-/

namespace OMA.S_oeis_a053510_c2

noncomputable section

/-- Schanuel 猜想。代数独立拟阵的秩是所给集合在 ℚ 上的超越次数。 -/
def Schanuel : Prop :=
  ∀ s : Set ℂ, s.Finite → LinearIndepOn ℚ id s →
    s.encard ≤ (AlgebraicIndependent.matroid ℚ ℂ).eRk (s ∪ Complex.exp '' s)

/-- ℂ 中在 ℚ 和集合 s 上生成的域的相对代数闭包。 -/
def acl (s : Set ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ s) ℂ).restrictScalars ℚ

/-- 从所有代数数开始，每一步添加上一层所有元素的指数并取代数闭包。 -/
def stage : ℕ → IntermediateField ℚ ℂ
  | 0 => acl ∅
  | n + 1 => acl ((stage n : Set ℂ) ∪ Complex.exp '' (stage n : Set ℂ))

/-- 有限次上述操作所得各层的并。 -/
def E : IntermediateField ℚ ℂ := ⨆ n, stage n

theorem main : Schanuel →
    AlgebraicIndependent (↥E) ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
  sorry

end

end OMA.S_oeis_a053510_c2
