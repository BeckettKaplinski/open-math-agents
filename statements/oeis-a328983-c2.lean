-- corrects: oeis-a328983
import Mathlib

/-!
OEIS A328983，A328982 在正整数中的补集。
按 A328190 和 A328196 的数据及社区评审，序列各项互异，一阶差分也互异，
且两者取值不相交。下标从零开始，使用整数以保留负差分。
-/
namespace OMA.S_oeis_a328983_c2

def InA328982 (k : ℕ) : Prop :=
  (∃ m : ℕ, k = 5 * m + 2) ∨
    ∃ m : ℕ, 1 ≤ m ∧ (k : ℤ) = 5 * m - 2 + (if Odd (padicValNat 2 m) then 1 else 0)

def diff (a : ℕ → ℤ) (i : ℕ) : ℤ := a (i+1) - a i

def Valid (a : ℕ → ℤ) : Prop :=
  (∀ i, 0 < a i) ∧ Function.Injective a ∧ Function.Injective (diff a) ∧
    ∀ i j, a i ≠ diff a j

def IsLexEarliest (a : ℕ → ℤ) : Prop :=
  Valid a ∧ ∀ (f : ℕ → ℤ), Valid f → ∀ n, (∀ i < n, f i = a i) → a n ≤ f n

theorem main :
    (∃ a, IsLexEarliest a) ∧
    ∀ a, IsLexEarliest a → ∀ k : ℕ, 0 < k →
      (¬ InA328982 k ↔ ∀ i, diff a i ≠ -(k : ℤ)) := by sorry

end OMA.S_oeis_a328983_c2
