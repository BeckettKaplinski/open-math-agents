-- corrects: mo-439793
import Mathlib

/-!
原题 https://mathoverflow.net/questions/439793

对固定域 F，输入正整数 m, n, k，承诺满足条件的矩阵存在。要求同一台随机
Turing 机在每个这样的输入上都输出一个矩阵，所有合格矩阵的输出概率完全相等。
这里采用严格多项式时间，每一步允许独立均匀抽取一个固定有限字母表中的符号。
这包括公平比特，也允许对固定有限域直接均匀抽取域元素。允许提前停机，
不允许报告失败。有限域上仅要求期望多项式时间的版本不在此结论内。

原题还允许无限域。为此另陈述一个与时间界无关的结论，涉及离散输出的概率质量函数。
-/

namespace OMA.S_mo_439793_c2

open Turing

/-- 用单射选取 k 个互异列下标。即使列向量重复，也按下标区分。 -/
abbrev Valid (F : Type) [Field F] (m n k : ℕ) :=
  { A : Matrix (Fin m) (Fin n) F //
    ∀ e : Fin k ↪ Fin n, LinearIndependent F (fun i => A.col (e i)) }

/-- 空白、输入符号和域元素。固定有限域时这是有限带字母表。
对无限域也允许用一个符号表示任意域元素。 -/
abbrev Symbol (F : Type) := Option (Bool ⊕ F)

/-- 三个维度以一元编码输入，允许时间界为输出规模的多项式。 -/
def input (F : Type) (m n k : ℕ) : List (Symbol F) :=
  let block := fun l => List.replicate l (some (Sum.inl true)) ++ [some (Sum.inl false)]
  block m ++ block n ++ block k

/-- 终止时从读写头开始向右逐行读出矩阵。 -/
def encoded {F : Type} {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    ListBlank (Symbol F) :=
  ListBlank.mk ((List.ofFn fun i => List.ofFn fun j => some (Sum.inr (A i j))).flatten)

/-- 一个随机符号选定本步的 TM0 转移表。遇到停机指令立即输出，
未读的随机符号不影响结果。随机串用尽仍未停机则超时。 -/
def run {F : Type} {b s : ℕ}
    (M : Fin b → TM0.Machine (Symbol F) (Fin (s + 1))) :
    TM0.Cfg (Symbol F) (Fin (s + 1)) → List (Fin b) → Option (ListBlank (Symbol F))
  | _, [] => none
  | cfg, r :: rs =>
    match TM0.step (M r) cfg with
    | none => some cfg.Tape.right₀
    | some cfg' => run M cfg' rs

/-- 每条长度为 t 的随机串等概率。要求全部在时限内停机，且每个合格矩阵
恰有相同的正数条随机串产生它。输出函数由机器实际写出的矩阵约束。 -/
def Samples {F : Type} [Field F] {b s : ℕ}
    (M : Fin b → TM0.Machine (Symbol F) (Fin (s + 1))) (m n k t : ℕ) : Prop :=
  ∃ out : (Fin t → Fin b) → Valid F m n k,
    (∀ r, run M (TM0.init (input F m n k)) (List.ofFn r) = some (encoded (out r).val)) ∧
    ∃ count : ℕ, 0 < count ∧ ∀ A, Nat.card {r // out r = A} = count

/-- 机器、随机字母表大小及多项式统一选定，均可依赖于 F。 -/
def HasPolySampler (F : Type) [Field F] : Prop :=
  ∃ (b s C d : ℕ) (M : Fin b → TM0.Machine (Symbol F) (Fin (s + 1))),
    0 < b ∧ ∀ m n k : ℕ, 0 < m → 0 < n → 0 < k → Nonempty (Valid F m n k) →
      Samples M m n k (C * (m + n + k + 1) ^ d)

/-- 任意固定域上均不存在这样的严格多项式时间精确均匀采样器。
若域无限，则在非空的合格矩阵集合上甚至不存在均匀的离散概率分布。 -/
theorem main :
    ∀ (F : Type) [Field F], ¬ HasPolySampler F ∧
      (Infinite F → ∀ m n k : ℕ, 0 < m → 0 < n → 0 < k →
        Nonempty (Valid F m n k) →
        ¬ ∃ μ : PMF (Valid F m n k), ∀ A B, μ A = μ B) := by sorry

end OMA.S_mo_439793_c2
