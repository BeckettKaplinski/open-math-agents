-- corrects: mo-486512
import Mathlib

/-!
# 哪些二次型 x² + d y² 能表示其本原无平方因子值的所有素因子？

原题 https://mathoverflow.net/questions/486512 （Alexander）。
对每个正的无平方因子整数 d，给出对所有 m 成立的充要条件。
坐标取自然数与取整数等价，因为取绝对值保持平方和互素性。
-/

namespace OMA.S_mo_486512_c2

def Rep (d n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + d * b ^ 2

def FactorProperty (d : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → Squarefree m →
    ∀ x y : ℕ, Nat.Coprime x y → m = x ^ 2 + d * y ^ 2 →
      ∀ p : ℕ, p.Prime → p ∣ m → Rep d p

theorem main :
    ∀ d : ℕ, 0 < d → Squarefree d →
      (FactorProperty d ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7) := by sorry

end OMA.S_mo_486512_c2
