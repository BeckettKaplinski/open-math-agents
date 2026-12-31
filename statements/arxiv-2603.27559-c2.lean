-- corrects: arxiv-2603.27559
import Mathlib

/-!
# TF-cousin 图对与不稳定非对称图中的奇环和倍长环

Russell Mizzi, Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins,
第 7 节的猜想，https://arxiv.org/pdf/2603.27559v5#page=18

依照第 1 节的连通性约定，用第 7 节的双覆盖表述 TF-cousin 条件。
结论也涵盖二部图和有相同开邻域顶点的图，无须额外排除这些情形。
环是原图中的简单环，允许有弦。每个图对或图可各自选取奇数 k。

环的编码改编自 Jaime Nistal 与 OpenAI Codex 的 Lean 形式化（Apache-2.0，见仓库 LICENSE）
https://github.com/n1stal/conjecture-lab/tree/370e32fb5b877fb440871c29d6cd188608770932/PalomarPackages/MizziCousins
本版以 Mathlib 的图同构表示双覆盖同构、自同构及非对称性，并合并两条结论。
-/

namespace OMA.S_arxiv_2603_27559_c2

/-- 典范双覆盖的每条边都连接不同层，投影到原图的一条边。 -/
def CDC {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- 存在双覆盖自同构，无法由原图的同一个自同构配合全局换层得到。 -/
def Unstable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ e : CDC G ≃g CDC G, ¬ ∃ (a : G ≃g G) (flip : Bool),
    ∀ (v : V) (b : Bool), e (v, b) = (a v, Bool.xor b flip)

def Asymmetric {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a : G ≃g G, ∀ v, a v = v

def cycleNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- 按循环顺序列出互异顶点，包括从末项回到首项的边。 -/
def CycleAt {V : Type} (A : V → V → Prop) {k : ℕ} (hk : 0 < k) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ i, A (f i) (f (cycleNext hk i))

def HasCycle {V : Type} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0 < k, ∃ f : Fin k → V, CycleAt A hk f

/-- 两个环的顶点集不交。 -/
def HasTwo {V : Type} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0 < k, ∃ f g : Fin k → V, CycleAt A hk f ∧ CycleAt A hk g ∧
    ∀ i j, f i ≠ g j

theorem main :
    (∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected → ¬ Nonempty (G ≃g H) → Nonempty (CDC G ≃g CDC H) →
      ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧
        ((HasTwo G.Adj k ∧ HasCycle H.Adj (2 * k)) ∨
         (HasTwo H.Adj k ∧ HasCycle G.Adj (2 * k)))) ∧
    (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Unstable G → Asymmetric G →
      ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2 * k)) := by
  sorry

end OMA.S_arxiv_2603_27559_c2
