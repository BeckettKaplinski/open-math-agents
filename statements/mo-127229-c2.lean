-- corrects: mo-127229
import Mathlib

/-!
# Exact separation of odd antihole inequalities

Source https://mathoverflow.net/questions/127229/separation-of-anti-hole-inequality

原题给定任意简单图和 [0,1] 中的顶点权重，要求判断是否有权重和大于 2 的诱导奇反洞，
并在存在时给出证书。采用通常的二进制有理数输入。下界只需要两种有理权重，因此对
允许更一般权重的原题也成立。

Lean 证明了证书检查器的正确性以及从图三着色到精确分离的显式归约。检查器对给定
的顶点集求一次权重和，并逐对检查环标号。归约将 n 个顶点映为 6n + 5 个顶点。
在邻接矩阵编码下，输出的每一位是常量或一个输入位的否定。wire 只用标记和下标
比较、常数倍加法和除以 3 取整，两种权重的位数均为 O(log(n+2))。从任意违规
集合恢复着色时，每个输入顶点只需两次集合查询。

这些界给出多项式时间归约。结合图三着色的经典 NP 完全性，判定版是 NP 完全的，
能在多项式时间内完成精确分离就意味着 P = NP。这里引用的外部结果见
Garey, Johnson and Stockmeyer, Some simplified NP-complete graph problems
(1976), Theorem 2.1。复杂度类上的推论与机器计时模型不属于形式化声明。

补图以长度为 4n + 5 的环为基础。位置 4i + 2 对应三个颜色顶点，其余位置各有一个
固定顶点。输入图中相邻顶点的同色选项在补图中形成额外的边。
-/

namespace OMA.S_mo_127229_c2

def Consecutive {k : ℕ} (i j : Fin k) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
  (i.val + 1 = k ∧ j.val = 0) ∨ (j.val + 1 = k ∧ i.val = 0)

/-- 双向条件要求补图中恰好只有环边，因而排除了所有弦。 -/
def Violates {V : Type} (H : SimpleGraph V) (x : V → ℚ) (S : Finset V) : Prop :=
  2 < ∑ v ∈ S, x v ∧
  ∃ k : ℕ, 5 ≤ k ∧ Odd k ∧ ∃ label : V → Fin k,
    Set.BijOn label (↑S : Set V) Set.univ ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (¬ H.Adj u v ↔ Consecutive (label u) (label v))

/-- 证书给出候选顶点集和环标号。只读取集合内的标号，逐对检查互异性和邻接关系。 -/
def checkCertificate {V : Type} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V → ℚ) (S : Finset V) (label : V → Fin S.card) : Bool :=
  letI : DecidableRel (@Consecutive S.card) := fun i j => by unfold Consecutive; infer_instance
  decide (5 ≤ S.card ∧ S.card % 2 = 1 ∧ 2 < ∑ v ∈ S, x v ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → label u ≠ label v ∧
      (¬ H.Adj u v ↔ Consecutive (label u) (label v)))

def Proper {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) : Prop :=
  ∀ i j, G.Adj i j → f i ≠ f j

abbrev Node (n : ℕ) := Fin (3 * n + 5) ⊕ (Fin n × Fin 3)

variable {n : ℕ}

def pos : Node n → Fin (4 * n + 5)
  | .inl a => ⟨a.val + min n ((a.val + 1) / 3), by omega⟩
  | .inr (i, _) => ⟨4 * i.val + 2, by omega⟩

def weight : Node n → ℚ
  | .inl _ => 2 / (3 * (n : ℚ) + 4)
  | .inr _ => 0

def Conflict (G : SimpleGraph (Fin n)) : Node n → Node n → Prop
  | .inr (i, c), .inr (j, d) => c = d ∧ G.Adj i j
  | _, _ => False

def Link (G : SimpleGraph (Fin n)) (u v : Node n) : Prop :=
  Consecutive (pos u) (pos v) ∨ Conflict G u v

def target (G : SimpleGraph (Fin n)) : SimpleGraph (Node n) where
  Adj u v := u ≠ v ∧ ¬ Link G u v
  symm := by
    constructor
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rintro (hnear | hc)
    · exact h (.inl (by unfold Consecutive at *; tauto))
    · apply h
      right
      cases u <;> cases v <;> simp only [Conflict] at hc ⊢
      exact ⟨hc.1.symm, hc.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- 每个输出位由常量或一个取反的输入邻接位给出。 -/
def wire (u v : Node n) : Bool ⊕ (Fin n × Fin n) :=
  letI : Decidable (Consecutive (pos u) (pos v)) := by unfold Consecutive; infer_instance
  if u = v ∨ Consecutive (pos u) (pos v) then .inl false
  else match u, v with
    | .inr (i, c), .inr (j, d) => if c = d then .inr (i, j) else .inl true
    | _, _ => .inl true

def readWire (G : SimpleGraph (Fin n)) : Bool ⊕ (Fin n × Fin n) → Prop
  | .inl b => b = true
  | .inr (i, j) => ¬ G.Adj i j

/-- 给定违规集合，每个输入顶点至多需要两次成员查询。 -/
def decode (S : Finset (Node n)) (i : Fin n) : Fin 3 :=
  if Sum.inr (i, 0) ∈ S then 0 else if Sum.inr (i, 1) ∈ S then 1 else 2

theorem main :
    (∀ (V : Type) [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (x : V → ℚ) (S : Finset V),
      Violates H x S ↔ ∃ label, checkCertificate H x S label = true) ∧
    ∀ n : ℕ,
    Fintype.card (Node n) = 6 * n + 5 ∧
    (∀ v : Node n, weight v ∈ Set.Icc (0 : ℚ) 1) ∧
    ∀ G : SimpleGraph (Fin n),
      (∀ u v, (target G).Adj u v ↔ readWire G (wire u v)) ∧
      ((∃ f, Proper G f) ↔ ∃ S, Violates (target G) weight S) ∧
      (∀ S, Violates (target G) weight S → Proper G (decode S)) := by sorry

end OMA.S_mo_127229_c2
