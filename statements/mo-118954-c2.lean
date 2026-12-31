-- corrects: mo-118954
import Mathlib

namespace OMA.S_mo_118954_c2

open Matrix
open scoped ComplexOrder

abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-- 全一矩阵。 -/
def J (ι : Type) : Mat ι := Matrix.of fun _ _ => 1

/-- 二次矩阵铅笔的不同有限特征值，每个值只计一次。 -/
def qep {ι : Type} [Fintype ι] [DecidableEq ι] (A₂ : Mat ι) : Set ℂ :=
  {z | ∃ x : ι → ℂ, x ≠ 0 ∧ (1 + z • (1 - J ι) + z ^ 2 • A₂) *ᵥ x = 0}

/-!
MathOverflow 118954 询问哪些结构条件能保证只有三四个不同特征值。
对题设的负半定 A₂，秩至多一就保证至多四个。若其像还包含全一向量，
则至多三个。一般的秩上界在每个秩都能达到，故仅有负半定性时不存在
与维数无关的常数上界。下界构造的坐标分为 r + 1 对。
-/
theorem main :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A₂ : Mat ι), (-A₂).PosSemidef →
      (qep A₂).encard ≤ ↑(2 * A₂.rank + 2 : ℕ) ∧
      (A₂.rank ≤ 1 → (qep A₂).encard ≤ 4 ∧
        ((∃ y : ι → ℂ, A₂ *ᵥ y = fun _ => 1) → (qep A₂).encard ≤ 3))) ∧
    (∀ r : ℕ, ∃ A₂ : Mat (Option (Fin r) × Bool),
      (-A₂).PosSemidef ∧ A₂.rank = r ∧ (qep A₂).encard = ↑(2 * r + 2 : ℕ)) := by
  sorry

end OMA.S_mo_118954_c2
