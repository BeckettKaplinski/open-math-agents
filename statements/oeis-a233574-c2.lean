-- corrects: oeis-a233574
import Mathlib

/-!
Lei Zhou 的 A233574 存在性猜想。沿用 Robert Leshner 的低位在前的平衡三进制表示，
允许高位补零。按原程序，候选项与差的绝对值须分别来自 A233010 和 A233572，
次序不限。条件 n ≤ 2a 等价于 |n − a| ≤ a，允许首项 a(0) = 0。
https://oeis.org/A233574
https://oeis.org/A233010
https://oeis.org/A233572
-/

namespace OMA.S_oeis_a233574_c2

def value : List ℤ → ℤ
  | [] => 0
  | d :: w => d + 3 * value w

def digits (w : List ℤ) : Prop := ∀ d ∈ w, -1 ≤ d ∧ d ≤ 1

def negate (w : List ℤ) := w.map (fun d => -d)

def palindrome (x : ℕ) : Prop :=
  ∃ w, digits w ∧ w.reverse = w ∧ value w = (x : ℤ)

def antipalindrome (x : ℕ) : Prop :=
  ∃ w, digits w ∧ w.reverse = negate w ∧ value w = (x : ℤ)

def program (n a : ℕ) : Prop :=
  n ≤ 2 * a ∧ ((palindrome a ∧ antipalindrome (Nat.dist n a)) ∨
    (antipalindrome a ∧ palindrome (Nat.dist n a)))

theorem main : ∀ n : ℕ, ∃ a : ℕ, IsLeast {a : ℕ | program n a} a := by sorry

end OMA.S_oeis_a233574_c2
