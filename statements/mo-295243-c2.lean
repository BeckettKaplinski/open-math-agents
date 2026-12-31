-- corrects: mo-295243
import Mathlib

/-!
# 40 个顶点的三正则二分图中，二分邻接矩阵行列式为 ±3 的同构类有多少个？

Gordon Royle, MathOverflow 295243
https://mathoverflow.net/questions/295243
原帖要求改进近似计数。这里给出带有限样本误差保证的随机估计。
Brendan McKay 在原帖的回答中指出了标号抽样中的自同构偏差。

每条边对两侧的度数和各贡献一，因此两侧各有 20 个顶点。二进制矩阵
给出所有这样的简单图。目标按全部 40 个顶点上的图同构取商，不固定颜色。
抽样时先在保留颜色的同构类上独立均匀抽取，再按忘掉颜色的纤维大小校正。

数值实验得到约 6554.6 亿个同构类。下文证明估计无偏，且误差达到
100 亿的样本至多占 5%。最后一项把实验记录换算为数值区间。
覆盖率针对整个抽样过程。实验输入的来源及复现方法见证明文件。
-/

namespace OMA.S_mo_295243_c2

open Finset

abbrev Side := Fin 20
abbrev Vertex := Side ⊕ Side

def biadj (A : Matrix Side Side Bool) : Matrix Side Side ℤ :=
  Matrix.of fun i j => if A i j then 1 else 0

abbrev Cubic := { A : Matrix Side Side Bool //
    (∀ i, ∑ j, biadj A i j = 3) ∧ (∀ j, ∑ i, biadj A i j = 3) }

def adj (A : Cubic) : Vertex → Vertex → Prop
  | .inl i, .inr j => A.val i j = true
  | .inr j, .inl i => A.val i j = true
  | _, _ => False

def graphIso : Setoid Cubic where
  r A B := ∃ p : Equiv.Perm Vertex, ∀ u v, adj A u v ↔ adj B (p u) (p v)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
    symm := by
      rintro _ _ ⟨p, h⟩
      exact ⟨p.symm, fun u v => by simpa using (h (p.symm u) (p.symm v)).symm⟩
    trans := by
      rintro _ _ _ ⟨p, h⟩ ⟨q, k⟩
      exact ⟨p.trans q, fun u v => (h u v).trans (k _ _)⟩ }

abbrev Labels := Equiv.Perm Side × Equiv.Perm Side

def carries (g : Labels) (A B : Cubic) : Prop :=
  ∀ i j, A.val i j = B.val (g.1 i) (g.2 j)

def colourIso : Setoid Cubic where
  r A B := ∃ p q : Equiv.Perm Side, ∀ i j, A.val i j = B.val (p i) (q j)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl⟩
    symm := by
      rintro _ _ ⟨p, q, h⟩
      exact ⟨p.symm, q.symm, fun i j => by simpa using (h (p.symm i) (q.symm j)).symm⟩
    trans := by
      rintro _ _ _ ⟨p, q, h⟩ ⟨p', q', k⟩
      exact ⟨p.trans p', q.trans q', fun i j => (h i j).trans (k _ _)⟩ }

abbrev Coloured := Quotient colourIso
abbrev Ordinary := Quotient graphIso

open Classical in
noncomputable def countFixed {α γ : Type} [Fintype α] (P : γ → α → Prop) (g : γ) : ℕ :=
  (univ.filter (P g)).card

open Classical in
noncomputable def countMarks {α β γ : Type} [Fintype α] [Fintype γ] [DecidableEq β]
    (f : α → β) (P : γ → α → Prop) (b : β) : ℕ :=
  ∑ g : γ, (univ.filter fun a : α => f a = b ∧ P g a).card

def fixes (g : Labels) (A : Cubic) : Prop := carries g A A

/- 在指定保色同构类中，矩阵与其一个保色自同构组成的有序对数。 -/
open Classical in
noncomputable abbrev marks := countMarks (Quotient.mk colourIso) fixes

/-- Burnside 双计数给出的抽样总体大小。 -/
def fixedPointFormula (β : Type) {α γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : γ → α → Prop) (k : ℕ) : Prop :=
  (∑ g, countFixed P g) = Fintype.card β * k

def forgetColour : Coloured → Ordinary :=
  Quotient.map id (by
    rintro A B ⟨p, q, h⟩
    refine ⟨Equiv.sumCongr p q, ?_⟩
    intro u v
    cases u <;> cases v <;> simp [adj, h])

open Classical in
noncomputable def selected : Finset Cubic :=
  univ.filter fun A => |(biadj A.val).det| = 3

open Classical in
noncomputable def graphCount : ℕ :=
  (selected.image (Quotient.mk graphIso)).card

open Classical in
noncomputable def hits : Finset Coloured :=
  selected.image (Quotient.mk colourIso)

open Classical in
noncomputable def weight (c : Coloured) : ℚ :=
  if c ∈ hits then 1 / ((hits.filter fun d => forgetColour d = forgetColour c).card : ℚ)
  else 0

def dual (A : Cubic) : Cubic :=
  ⟨A.val.transpose, A.property.2, A.property.1⟩

/- 实际抽样只需测试行列式和矩阵是否与其转置保色同构。 -/
open Classical in
noncomputable def score (A : Cubic) : ℚ :=
  if |(biadj A.val).det| = 3 then
    if Quotient.mk colourIso A = Quotient.mk colourIso (dual A) then 1 else 1/2
  else 0

def draws (m : ℕ) : ℕ := m ^ 2 / 20000000000000000000 + 1

def estimate (m : ℕ) (totalWeight : ℚ) : ℚ :=
  m * totalWeight / draws m

def countInterval (m : ℕ) (totalWeight : ℚ) : Set ℕ :=
  {k | |estimate m totalWeight - (k : ℚ)| < 10000000000}

open Classical in
abbrev Sample := Fin (draws (Fintype.card Coloured)) → Coloured

/- 在独立均匀的有放回抽样中，误差至少为 100 亿的概率不超过 1/20。 -/
open Classical in
def coverage {α : Type} [Fintype α] (w : α → ℚ) (target : ℕ) : Prop :=
  let m := Fintype.card α
  let bad := (univ : Finset (Fin (draws m) → α)).filter fun x =>
    target ∉ countInterval m (∑ i, w (x i))
  20 * bad.card ≤ Fintype.card (Fin (draws m) → α)

open Classical in
theorem main :
    0 < Fintype.card Sample ∧
    (∀ c : Coloured, marks c = (Nat.factorial 20)^2) ∧
    fixedPointFormula Coloured fixes ((Nat.factorial 20)^2) ∧
    (∀ A : Cubic, Quotient.mk colourIso A ∈ hits ↔ |(biadj A.val).det| = 3) ∧
    (∀ A : Cubic, weight (Quotient.mk colourIso A) = score A) ∧
    (∑ c : Coloured, weight c) = (graphCount : ℚ) ∧
    coverage weight graphCount ∧
    draws 14886252250208 = 11080026 ∧
    |estimate 14886252250208 ((975718 + 20) / 2) - 655462450995| < 1 ∧
    countInterval 14886252250208 ((975718 + 20) / 2) =
      Set.Icc 645462450996 665462450995 := by sorry

end OMA.S_mo_295243_c2
