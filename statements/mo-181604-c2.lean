-- corrects: mo-181604
import Mathlib

/-!
MathOverflow 181604, https://mathoverflow.net/questions/181604

同步 LOCAL 模型。节点编号为 Fin n，已知 n 和正整数 C，初始只知道
自身编号和邻居编号。每轮向所有邻居广播当前的有向边记录集合，
并合并收到的记录。允许有限但不限大小的消息和本地计算。
颜色 i 表示 i+1。最优性用所有可行下界表述，因而也适用于无边图。
-/

namespace OMA.S_mo_181604_c2

abbrev Records (n : ℕ) := Finset (Fin n × Fin n)

def broadcast {n : ℕ} (N : Fin n → Finset (Fin n)) : ℕ → Fin n → Records n
  | 0, u => (N u).image (fun v => (u, v))
  | t+1, u => broadcast N t u ∪ (N u).biUnion (broadcast N t)

def Separated {n C : ℕ} (N : Fin n → Finset (Fin n)) (c : Fin n → Fin C)
    (k : ℕ) : Prop :=
  ∀ u v, v ∈ N u → k ≤ Nat.dist (c u).val (c v).val

theorem main : ∀ (n C : ℕ), 0 < C →
    ∃ output : Fin n → Records n → Fin C,
      ∀ N : Fin n → Finset (Fin n),
        (∀ u v, v ∈ N u ↔ u ∈ N v) → (∀ u, u ∉ N u) →
        ∀ (c : Fin n → Fin C) (k : ℕ), Separated N c k →
          Separated N (fun u => output u (broadcast N n u)) k := by sorry

end OMA.S_mo_181604_c2
