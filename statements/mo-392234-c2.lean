-- corrects: mo-392234
import Mathlib

/-!
# 两条尖点三次曲线的乘积

https://mathoverflow.net/questions/392234
依照 Jason Starr 在原帖答复中记录的澄清，取不可约射影曲线的算术亏格零。
在 ℂ 上这恰好是同构于 ℙ¹ 的整射影曲线（正规化的亏格与各奇点的
δ 不变量之和为零）。若按几何亏格计，尖点三次曲线本身也属有理曲线，
本例的每一点都在这样的曲线上。

用 ℙ² × ℙ² 的双齐次坐标，两个三元组分别允许非零倍数变换。
曲面由每个因子的 X³ = Y²Z 定义。用仿射双锥消失理想的素性检验不可约性。
在两个 Y 都非零的开集，坐标 X/Y 给出到 ℂ² 的同构，逆映射是 chart。

遍取 ℙ¹ 的闭嵌入。每个因子在 ℙ¹ 的两个标准仿射图上都可用无公共零点的
多项式三元组表示（仿射直线上的线丛平凡），次数任意。两个图在 zw = 1
处粘合。闭嵌入用分离点和切向量的判据表达，见 Stacks Project 0E8R。
moves 检验齐次向量和导数的某个二阶子式非零。
-/

namespace OMA.S_mo_392234_c2

open Polynomial

abbrev Triple := Fin 3 → ℂ
abbrev Rep := Triple × Triple
abbrev Forms := Fin 3 → ℂ[X]
abbrev Patch := Forms × Forms

def cubic (p : Triple) : Prop := p 0 ^ 3 = p 1 ^ 2 * p 2

def cone : Set Rep := {p | cubic p.1 ∧ cubic p.2}

def surface : Set Rep :=
  {p | p ∈ cone ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

def vanishes (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) : Prop :=
  ∀ p ∈ cone, MvPolynomial.eval (Sum.elim p.1 p.2) f = 0

def irreducibleCone : Prop :=
  ∀ f g, vanishes (f * g) → vanishes f ∨ vanishes g

def proportional (p q : Triple) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ ∀ i, p i = k * q i

def same (p q : Rep) : Prop :=
  proportional p.1 q.1 ∧ proportional p.2 q.2

noncomputable def affine (t : ℂ) : Triple := ![t, 1, t ^ 3]

noncomputable def chart (a b : ℂ) : Rep := (affine a, affine b)

noncomputable def value (f : Forms) (z : ℂ) : Triple := fun i => (f i).eval z

noncomputable def point (f : Patch) (z : ℂ) : Rep := (value f.1 z, value f.2 z)

def moves (f : Forms) (z : ℂ) : Prop :=
  ∃ i j, (derivative (f i)).eval z * (f j).eval z ≠
    (derivative (f j)).eval z * (f i).eval z

def embeddedPatch (f : Patch) : Prop :=
  (∀ z, point f z ∈ surface) ∧
  (∀ z, moves f.1 z ∨ moves f.2 z) ∧
  ∀ z w, same (point f z) (point f w) → z = w

def embedsLine (f g : Patch) : Prop :=
  embeddedPatch f ∧ embeddedPatch g ∧
  ∀ z w, same (point f z) (point g w) ↔ z * w = 1

def locus : Set Rep :=
  {p | p ∈ surface ∧ ∃ f g, embedsLine f g ∧
    ∃ z, same p (point f z) ∨ same p (point g z)}

theorem main : irreducibleCone ∧
    (∀ p ∈ surface, ∀ a b : ℂ, same p (chart a b) ↔
      p.1 1 ≠ 0 ∧ p.2 1 ≠ 0 ∧ p.1 0 / p.1 1 = a ∧ p.2 0 / p.2 1 = b) ∧
    (∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 < 1 → chart a b ∈ locus) ∧
    locus ⊂ surface := by sorry

end OMA.S_mo_392234_c2
