-- corrects: mo-374341
import Mathlib

/-!
MathOverflow 374341. 坐标按从 1 开始的位置编号，零向量的最大位置为 0。
第五条同时给出同一起点的比较和原帖示例中的比较。后者在固定的其余
坐标上，分别把同一数值从 a 增至 b，另一个待比较的位置保持为零。
-/

namespace OMA.S_mo_374341_c2

def Succ {K : ℕ} (x y : Fin K → ℕ) : Prop :=
  ∃ i, y i < x i ∧ ∀ j, i < j → x j = y j

def mx : {K : ℕ} → (Fin K → ℕ) → ℕ
  | 0, _ => 0
  | k+1, x => if x (Fin.last k) = 0 then mx (fun i : Fin k => x i.castSucc) else k+1

def addAt {K : ℕ} (x : Fin K → ℕ) (i : Fin K) (a : ℕ) : Fin K → ℕ :=
  fun j => if j = i then x j + a else x j

theorem main : ∀ K : ℕ, ∃ f : (Fin K → ℕ) → ℝ,
    (∀ x, 0 ≤ f x ∧ f x < (K : ℝ) + 1) ∧
    f 0 = 0 ∧
    (∀ x, (mx x : ℝ) ≤ f x ∧ f x < (mx x : ℝ) + 1) ∧
    (∀ i : Fin K, f (addAt 0 i 1) = (i.val : ℝ) + 1) ∧
    (∀ x y, Succ x y → f y < f x) ∧
    (∀ x i j, i < j → ∀ d : ℕ, 0 < d →
      f (addAt x i d) - f x < f (addAt x j d) - f x) ∧
    (∀ x i j, i < j → x i = 0 → x j = 0 → ∀ a b : ℕ, a < b →
      f (addAt x i b) - f (addAt x i a) ≤
      f (addAt x j b) - f (addAt x j a)) := by sorry

end OMA.S_mo_374341_c2
