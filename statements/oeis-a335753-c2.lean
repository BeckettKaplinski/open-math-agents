-- corrects: oeis-a335753
import Mathlib

/-!
OEIS A335753，Daniel Mathias 猜想。原题 https://oeis.org/A335753
沿用 Sudharsan Rajendiran 的方格及墙壁模型。第一坐标为行，第二坐标为列。
出发点固定为左上角 (0,0)。允许重复经过空格，每次沿水平或竖直方向走一步。
存在这样的行走等价于其余三角均可从左上角到达。对每个可行迷宫给出步数上界，
即对所有迷宫中最短行走长度的最大值给出同一上界。
-/

namespace OMA.S_oeis_a335753_c2

def corners (n : ℕ) : List (ℕ × ℕ) := [(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1)]

def Adj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def IsMaze (n : ℕ) (E : Set (ℕ × ℕ)) : Prop :=
  (∀ p ∈ E, p.1 < n ∧ p.2 < n) ∧ ∀ c ∈ corners n, c ∈ E

def IsTour (n : ℕ) (E : Set (ℕ × ℕ)) (l : List (ℕ × ℕ)) : Prop :=
  l.head? = some (0, 0) ∧ List.IsChain Adj l ∧ (∀ p ∈ l, p ∈ E) ∧
    ∀ c ∈ corners n, c ∈ l

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ E : Set (ℕ × ℕ), IsMaze n E → (∃ l, IsTour n E l) →
      ∃ l, IsTour n E l ∧ 9 * (l.length - 1) ≤ 10 * n ^ 2 := by
  sorry

end OMA.S_oeis_a335753_c2

