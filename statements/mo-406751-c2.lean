-- corrects: mo-406751
import Mathlib

/-!
# Find a subdistribution
原题 https://mathoverflow.net/questions/406751 ，归约来自 domotorp 的回答。

列按顺序代表正长度的块，行允许重复，重复行不改变问题。每个字母的重数
按块长累加。用显式表格编码，证书是 m 位选择向量。检查器先检查基数，
再逐条比较两个线性和。每条等式有 2m 个系数，均为零或输入块长。
枚举器返回所有非空真解中按包含关系极小的解。最后一项给出输出下界，
即使只有 2n 个单点块和 n 行，也可有至少 2^n 个极小解。

下界采用三正则三均匀精确覆盖（包括三正则 3DM）的关联矩阵编码。
归约只复制输入位并附加常数 1，因而是线性大小的投影。这里证明具体归约
和验证器规模，不将已知起点的 NP 完全性或 P ≠ NP 当作 Lean 假设。
即使只要求枚举器能高效判空，也能用它判定该精确覆盖问题。
-/

namespace OMA.S_mo_406751_c2

open Finset

variable {m r : ℕ} {A : Type} [DecidableEq A]

structure Table (m r : ℕ) (A : Type) where
  len : Fin m → ℕ
  word : Fin r → Fin m → A

def coeff (D : Table m r A) (i : Fin r) (a : A) (j : Fin m) : ℕ :=
  if D.word i j = a then D.len j else 0

def balanced (D : Table m r A) (S : Finset (Fin m)) : Prop :=
  ∀ i k a, ∑ j ∈ S, coeff D i a j = ∑ j ∈ S, coeff D k a j

def valid (D : Table m r A) : Prop :=
  (∀ j, 0 < D.len j) ∧ balanced D univ

def solution (D : Table m r A) (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ S ≠ univ ∧ balanced D S

def minimal (D : Table m r A) (S : Finset (Fin m)) : Prop :=
  solution D S ∧ ∀ T, T ⊂ S → ¬ solution D T

variable [Fintype A]

def tests (D : Table m r A) :=
  (univ : Finset (Fin r × Fin r × A)).image fun p =>
    (coeff D p.1 p.2.2, coeff D p.2.1 p.2.2)

def check (D : Table m r A) (S : Finset (Fin m)) : Bool :=
  decide (0 < S.card ∧ S.card < m ∧
    ∀ t ∈ tests D, ∑ j ∈ S, t.1 j = ∑ j ∈ S, t.2 j)

def candidates (D : Table m r A) :=
  (univ : Finset (Fin m)).powerset.filter (fun S => check D S)

def enumerate (D : Table m r A) :=
  (candidates D).filter fun S => ∀ T ∈ candidates D, ¬ T ⊂ S

def cubic (H : Fin r → Finset (Fin m)) : Prop :=
  0 < r ∧ (∀ i, (H i).card = 3) ∧
    ∀ j, (univ.filter fun i => j ∈ H i).card = 3

def matching (H : Fin r → Finset (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ i, (S ∩ H i).card = 1

def reduce (H : Fin r → Finset (Fin m)) : Table m r Bool :=
  ⟨fun _ => 1, fun i j => decide (j ∈ H i)⟩

theorem main :
    (∀ (m r : ℕ) (A : Type) [Fintype A] [DecidableEq A] (D : Table m r A),
      valid D →
      (tests D).card ≤ r * (r * Fintype.card A) ∧
      (∀ S, check D S = true ↔ solution D S) ∧
      (∀ S, S ∈ enumerate D ↔ minimal D S) ∧
      ((enumerate D).Nonempty ↔ ∃ S, solution D S)) ∧
    (∀ (m r : ℕ) (H : Fin r → Finset (Fin m)), cubic H →
      valid (reduce H) ∧
      (∀ S, solution (reduce H) S → matching H S ∨ matching H Sᶜ) ∧
      ((∃ S, matching H S) ↔ ∃ S, solution (reduce H) S) ∧
      ((∃ S, matching H S) ↔ (enumerate (reduce H)).Nonempty)) ∧
    (∀ n : ℕ, 0 < n → ∃ D : Table (n * 2) n Bool,
      valid D ∧ (∀ j, D.len j = 1) ∧ 2 ^ n ≤ (enumerate D).card) := by sorry

end OMA.S_mo_406751_c2
