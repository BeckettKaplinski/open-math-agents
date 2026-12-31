-- corrects: mo-132743
import Mathlib

/-!
# 有限域上随机定重向量的线性无关概率

原题 https://mathoverflow.net/questions/132743

每次独立均匀抽取一个恰有 m 个非零坐标的向量，条件为前 i 个向量线性无关。
所有满足条件的有序样本等可能。递推逐列读入 k 行矩阵，状态只记录各行
当前的重量和仍能消去已读各列的非零系数向量。相同状态可共用计算结果。
-/

namespace OMA.S_mo_132743_c2

/-- 向量的 Hamming 重量。 -/
def weight {F : Type} [Zero F] [DecidableEq F] {N : ℕ} (v : Fin N → F) : ℕ :=
  ∑ j, if v j = 0 then 0 else 1

/-- 从状态 (w, R) 再读 n 列，每一步只枚举一个长度为 k 的列向量。 -/
def columnCount {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ} (m : ℕ) :
    ℕ → (Fin k → ℕ) → Finset (Fin k → F) → ℕ
  | 0, w, R => if (∀ r, w r = m) ∧ R = ∅ then 1 else 0
  | n + 1, w, R =>
    ∑ x : Fin k → F, columnCount m n
      (fun r => w r + if x r = 0 then 0 else 1)
      (R.filter fun a => (∑ r, a r * x r) = 0)

/-- 初始各行重量为零，所有非零系数组合都待排除。 -/
def countByColumns (F : Type) [Field F] [Fintype F] [DecidableEq F] (N k m : ℕ) : ℕ :=
  columnCount m N (fun _ : Fin k => 0) ((Finset.univ : Finset (Fin k → F)).erase 0)

def sparseVectors (F : Type) [Field F] [Fintype F] [DecidableEq F] (N m : ℕ) :
    Finset (Fin N → F) :=
  Finset.univ.filter fun v => weight v = m

open Classical in
/-- 条件事件中的前 k 次有序抽样。 -/
noncomputable def prefixes (F : Type) [Field F] [Fintype F] [DecidableEq F] (N k m : ℕ) :
    Finset (Fin k → Fin N → F) :=
  Finset.univ.filter fun v => (∀ r, weight (v r) = m) ∧ LinearIndependent F v

open Classical in
/-- 对所有可行的前 i 次抽样和独立的新向量一起计数。存在性只保证条件事件有
正概率，不指定任何一次抽样的值。右端由域运算、整数递推和二项式系数确定。 -/
theorem main :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (N i m : ℕ),
      1 ≤ m → m ≤ N → i < N →
      (∃ v : Fin i → Fin N → F, (∀ r, weight (v r) = m) ∧ LinearIndependent F v) →
      let Ω := (prefixes F N i m) ×ˢ (sparseVectors F N m)
      let E := Ω.filter fun p => LinearIndependent F (Fin.snoc p.1 p.2)
      let d := countByColumns F N i m * (N.choose m * (Fintype.card F - 1) ^ m)
      let b := countByColumns F N (i + 1) m
      0 < d ∧ Ω.card = d ∧ E.card = b ∧
        (E.card : ℚ) / (Ω.card : ℚ) = (b : ℚ) / (d : ℚ) := by
  sorry

end OMA.S_mo_132743_c2
