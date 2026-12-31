-- corrects: mo-238554
import Mathlib

/-!
# 一般有理被积函数的系数级数
原题 https://mathoverflow.net/questions/238554

用有限项表表示任意二元实多项式，每项为 c x^i y^j，允许重复指数。
在分母几乎处处非零且商可积的整个参数域上，积分是显式的绝对收敛级数。
对固定的指数表，每一项都是系数及其绝对值的有理式，且分母处处为正。
因此在各个系数正交象限上，所得函数是连续有理函数列的逐点极限。

令 B = 1 + ∑ |Qᵢⱼ| i!，D = y Q / B。递推生成
R₀ = P D / B，Rₙ₊₁ = Rₙ (1 - D²)。对 Rₙ 的每个单项式
c x^i y^j 代入 c i! / (j+1)^(i+1) 并求和，即得第 n 项。
这给出只涉及系数的级数表示，不主张有限步闭式求值。
-/

namespace OMA.S_mo_238554_c2
open MeasureTheory Set Filter
noncomputable section

structure Term where
  c : ℝ
  i : ℕ
  j : ℕ

abbrev Poly := List Term

def ev (p : Poly) (x : ℝ) : ℝ :=
  (p.map fun t => t.c * x ^ t.i * Real.exp (-x) ^ t.j).sum

def mul (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b => ⟨a.c * b.c, a.i + b.i, a.j + b.j⟩

def bound (q : Poly) : ℝ :=
  1 + (q.map fun t => |t.c| * (t.i.factorial : ℝ)).sum

def damp (q : Poly) : Poly := mul [⟨(bound q)⁻¹, 0, 1⟩] q

def step (q : Poly) : Poly :=
  ⟨1,0,0⟩ :: mul [⟨-1,0,0⟩] (mul (damp q) (damp q))

def terms (p q : Poly) : ℕ → Poly
  | 0 => mul [⟨(bound q)⁻¹,0,0⟩] (mul p (damp q))
  | n+1 => mul (terms p q n) (step q)

def moment (r : Poly) : ℝ :=
  (r.map fun t => t.c * (t.i.factorial : ℝ) / ((t.j : ℝ) + 1) ^ (t.i + 1)).sum

theorem main : ∀ p q : Poly,
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ev q x ≠ 0) →
    IntegrableOn (fun x => ev p x / ev q x) (Ioi 0) →
    HasSum (fun n => moment (terms p q n))
      (∫ x in Ioi 0, ev p x / ev q x) := by sorry
end
end OMA.S_mo_238554_c2
