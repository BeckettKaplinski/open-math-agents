-- corrects: oeis-a066661
import Mathlib

/-!
Benoit Cloitre 的 OEIS A066661（https://oeis.org/A066661）。
按递增顺序从第 1 项起列出满足条件的正整数，每个 m 只列一次。
原猜想只给出了 C 的十进制前缀 1.5...，故取 1.5 ≤ C < 1.6。
-/
namespace OMA.S_oeis_a066661_c2

open Filter
open scoped Topology

def good (m : ℕ) : Prop :=
  0 < m ∧ ∃ k : ℕ, 1 < k ∧ ⌊(1 + 1 / (m : ℝ)) ^ k⌋ = (k : ℤ)

noncomputable def a (n : ℕ) : ℕ := Nat.nth good (n - 1)

theorem main :
    Set.Infinite {m | good m} ∧
      ∃ C : ℝ, 1.5 ≤ C ∧ C < 1.6 ∧
        Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 C) := by sorry

end OMA.S_oeis_a066661_c2
