-- corrects: mo-229548
import Mathlib

/-!
原题 https://mathoverflow.net/questions/229548

对每个非空的 m 元集合，严格不等式要求至少选取 ⌊cm⌋ + 1 个元素。
ratio 是该层的双重计数下界。所有层中最大的下界与可实现的上界
至多相差 2n(n+1) 倍（n ≥ 1），从而确定了最小规模的指数阶。
另给出便于比较的显式上界。对 0 < c < 1/2，二元熵的凹性给出
H(c) ≥ 2c，而 log₂(1+c) ≤ c / ln 2 < 2c，因此比原构造指数级更小。
-/

namespace OMA.S_mo_229548_c2

def Covers (n : ℕ) (c : ℝ) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → ∃ B ∈ S, B ⊆ A ∧ c * A.card < (B.card : ℝ)

noncomputable def threshold (c : ℝ) (m : ℕ) := ⌊c * m⌋₊ + 1

noncomputable def ratio (n : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  (n.choose (threshold c m) : ℝ) / m.choose (threshold c m)

theorem main :
    ∀ (n : ℕ) (c : ℝ), 0 < c → c < 1 →
      (∀ S, Covers n c S → ∀ m ∈ Finset.Icc 1 n, ratio n c m ≤ S.card) ∧
      (∃ S, Covers n c S ∧
        (S.card : ℝ) ≤ 2 * (n + 1 : ℝ) * ∑ m ∈ Finset.Icc 1 n, ratio n c m ∧
        (S.card : ℝ) ≤ 2 * (n + 1 : ℝ) ^ 3 * (1 + c) ^ n) := by
  sorry

end OMA.S_mo_229548_c2
