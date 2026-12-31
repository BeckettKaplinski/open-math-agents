-- corrects: mo-83982
import Mathlib

/-!
MathOverflow 83982, https://mathoverflow.net/questions/83982

采用原题补充中允许的两个维数，取虚二次域 ℚ(√-3) 的整数环
ℤ[ρ]，其中 ρ = (1 + √-3)/2。用整数对表示 a + bρ。
加法双射与乘 ρ 交换恰好表示此环上的线性自同构。保持 Hermitian
二次型就保持相应的 Hermitian 配对（极化时还可将一个变量乘 ρ）。
因此下面的双射正是原题整酉矩阵的作用。负坐标放在首位。
两个维数下每个解都在标准解的轨道中，即各有一个轨道。
-/

namespace OMA.S_mo_83982_c2

abbrev E := ℤ × ℤ

def rho (z : E) : E := (-z.2, z.1 + z.2)

def N (z : E) : ℤ := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

def OneOrbit {V : Type} [Add V] (r : V → V) (q : V → ℤ) (e : V) : Prop :=
  q e = -1 ∧ ∀ v, q v = -1 → ∃ g : V ≃ V,
    (∀ a b, g (a + b) = g a + g b) ∧ (∀ a, g (r a) = r (g a)) ∧
    (∀ a, q (g a) = q a) ∧ g v = e

abbrev V2 := E × E × E
abbrev V3 := E × E × E × E

def r2 : V2 → V2 := fun (t,x,z) => (rho t, rho x, rho z)
def r3 : V3 → V3 := fun (t,x,z,w) => (rho t, rho x, rho z, rho w)
def q2 : V2 → ℤ := fun (t,x,z) => N x + N z - N t
def q3 : V3 → ℤ := fun (t,x,z,w) => N x + N z + N w - N t

theorem main :
    OneOrbit r2 q2 ((1,0),0,0) ∧ OneOrbit r3 q3 ((1,0),0,0,0) := by sorry

end OMA.S_mo_83982_c2
