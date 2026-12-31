-- corrects: mo-341331
import Mathlib

/-!
# 实代数超曲面与闭单位立方体网格的交数

原题 https://mathoverflow.net/questions/341331

用 `Fin n` 的值加一编码原题中从 1 到 n 的整数坐标。每个闭立方体单独计数，
因此公共面上的一个零点可以命中多个立方体。

对任意正维数 d 和总次数上限 Δ，给出非零多项式命中数的统一上界和可达下界。
固定 d 时，两界同阶，均为 min(n, Δ) n^(d-1) 的常数倍。零多项式另列。
-/

namespace OMA.S_mo_341331_c2

open MvPolynomial

def corner {d n : ℕ} (f : Fin d → Fin n) : Fin d → ℝ :=
  fun i => (f i).val + (1 : ℝ)

def cube {d n : ℕ} (f : Fin d → Fin n) : Set (Fin d → ℝ) :=
  Set.Icc (corner f) (fun i => corner f i + 1)

noncomputable def hits {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    Finset (Fin d → Fin n) := by
  classical
  exact Finset.univ.filter fun f => ∃ x ∈ cube f, eval x p = 0

theorem main :
    ∀ d n Δ : ℕ, 0 < d →
      (hits (0 : MvPolynomial (Fin d) ℝ) n).card = n ^ d ∧
      (∀ p : MvPolynomial (Fin d) ℝ, p ≠ 0 → p.totalDegree ≤ Δ →
        (hits p n).card ≤ min (n ^ d)
          (2 ^ d * (((n + 1 + 2 * Δ) ^ d - (n + 1) ^ d) + Δ * (n + 1) ^ (d - 1)))) ∧
      (∃ p : MvPolynomial (Fin d) ℝ, p ≠ 0 ∧ p.totalDegree ≤ Δ ∧
        min n (2 * Δ) * n ^ (d - 1) ≤ (hits p n).card) := by sorry

end OMA.S_mo_341331_c2
