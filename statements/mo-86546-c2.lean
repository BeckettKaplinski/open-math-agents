-- corrects: mo-86546
import Mathlib

/-!
# 二剩余生成函数的 Euler 型乘积

在 ℤ[y][[x]] 中逐系数取极限。将 k 和 -k 配对后，带权 theta 级数
在正平方次数 k² 的系数为 (2k+1)y^(k²+k) + (1-2k)y^(k²-k)。
依次消去各次系数的差，得到只含一个正 x 次数的多项式因子。
第 n+1 个因子由前 n 个因子和平方数判定有限算出。
-/

namespace OMA.S_mo_86546_c2

noncomputable section
open PowerSeries
open scoped PowerSeries.WithPiTopology

abbrev R := Polynomial ℤ
abbrev S := PowerSeries R
local instance : TopologicalSpace R := ⊥

def weight (d : ℕ) : R :=
  let k := Nat.sqrt d
  if d = 0 then 1 else if k ^ 2 = d then
    (2 * (k : R) + 1) * Polynomial.X ^ (d + k) +
    (1 - 2 * (k : R)) * Polynomial.X ^ (d - k)
  else 0

def stage : ℕ → S
  | 0 => 1
  | n + 1 => stage n *
      (1 + C (weight (n+1) - coeff (n+1) (stage n)) * X ^ (n+1))

def factor (n : ℕ) : S :=
  1 + C (weight (n+1) - coeff (n+1) (stage n)) * X ^ (n+1)

/-- 1 / (1 - (xy)^(n+1)) -/
def geom (n : ℕ) : S :=
  invOfUnit (1 - (X * C Polynomial.X : S) ^ (n+1)) 1

def partitionXY : S := ∏' n : ℕ, geom n

/-- 原级数等于 1/(1-x) 乘以一个收敛的无穷积。 -/
theorem main :
    HasProd (fun n : ℕ => geom n ^ 2 * factor n)
      (partitionXY ^ 2 * PowerSeries.mk weight) ∧
    partitionXY ^ 2 * invOfUnit (1 - X : S) 1 * PowerSeries.mk weight =
      invOfUnit (1 - X : S) 1 * ∏' n : ℕ, (geom n ^ 2 * factor n) := by sorry

end
end OMA.S_mo_86546_c2
