-- corrects: mo-413105
import Mathlib

/-!
# 素数集有向多重图中的重边

James Propp 在 https://mathoverflow.net/questions/413105 的补记中问，
是否有无穷多条重数大于一的边。这里按有序端点对计数。
顶点是非空有限素数集，每个大于一的整数 n 标记一条从 n 的素因子集
指向 n + 1 的素因子集的弧。两个不同标号即见证重数至少为二。
-/

namespace OMA.S_mo_413105_c2

def Vertex (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, Nat.Prime p

def Arc (S T : Finset ℕ) (n : ℕ) : Prop :=
  1 < n ∧ n.primeFactors = S ∧ (n + 1).primeFactors = T

theorem main :
    {e : Finset ℕ × Finset ℕ | Vertex e.1 ∧ Vertex e.2 ∧
      ∃ n m : ℕ, n ≠ m ∧ Arc e.1 e.2 n ∧ Arc e.1 e.2 m}.Infinite := by
  sorry

end OMA.S_mo_413105_c2
