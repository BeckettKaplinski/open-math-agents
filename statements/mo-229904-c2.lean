-- corrects: mo-229904
import Mathlib

/-!
# 奇数长度的 Chevalley 关系（秩二）

原题 https://mathoverflow.net/questions/229904/odd-length-chevalley-relations-in-rank-two

A₂、B₂ 和 G₂ 的三、四、六项关系是引例。这里回答原帖最后的五项问题，
给出复五维幂零群、忠实幺幂矩阵表示、两个单参数子群和呈示的泛性质。
按原帖 G₂ 的换序方向，给出从 12121 到 21212 的无减法有理式。

五个坐标是平移量和零至三次矩。12121 的两个带权点位于 a 和 a+c，
21212 的三个带权点位于 0、B 和 B+D。两边都是一般位置的局部坐标。
精确描述纤维可区分局部与全局唯一性。左边交换两个点会产生第二支，
故这里没有主张换序有单值有理逆。
-/

namespace OMA.S_mo_229904_c2

noncomputable section

structure N where
  t : ℂ
  m₀ : ℂ
  m₁ : ℂ
  m₂ : ℂ
  m₃ : ℂ

def ρ (g : N) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 3*g.t, 3*g.t^2, g.t^3, g.m₃;
     0, 1,     2*g.t,   g.t^2, g.m₂;
     0, 0,     1,       g.t,   g.m₁;
     0, 0,     0,       1,     g.m₀;
     0, 0,     0,       0,     1]

def x₁ (a : ℂ) : N := ⟨a, 0, 0, 0, 0⟩
def x₂ (b : ℂ) : N := ⟨0, b, 0, 0, 0⟩

def total (a c e : ℂ) := a + c + e
def p (a b c d e : ℂ) := b*a*(c+e) + d*(a+c)*e
def q (a b c d e : ℂ) := b*a^2*(c+e) + d*(a+c)^2*e
def r (a b c d e : ℂ) := b*a*(c+e)^2 + d*(a+c)*e^2

def word {H : Type} [Group H] (x y : ℂ → H) (a b c d e : ℂ) : H :=
  x a * y b * x c * y d * x e

/-- 分母非零的整个定义域上使用同一个换序公式。 -/
def Five {H : Type} [Group H] (x y : ℂ → H) : Prop :=
  ∀ a b c d e : ℂ,
    let s := total a c e
    let u := p a b c d e
    let v := q a b c d e
    let w := r a b c d e
    s ≠ 0 → u ≠ 0 → v ≠ 0 → w ≠ 0 →
    word x y a b c d e =
      word y x (b*d*(c+e)*e*c^2 / (s*v)) (v/u) (u^3 / (v*w))
        (w/u) (b*d*a*(a+c)*c^2 / (s*w))

def AdditiveLaw {H : Type} [Group H] (x : ℂ → H) : Prop :=
  ∀ a b, x (a+b) = x a * x b

/-- 只要求单参数群律和五项关系，目标群无需满足幂零条件。 -/
def Presents [Group N] : Prop :=
  ∀ (H : Type) [Group H] (x y : ℂ → H),
    AdditiveLaw x → AdditiveLaw y → Five x y →
    ∃! f : N →* H, (∀ a, f (x₁ a) = x a) ∧ (∀ b, f (x₂ b) = y b)

/-- 一般纤维。左边仅有交换两个带权点的歧义，右边唯一。 -/
def Fibres [Group N] : Prop :=
  (∀ a b c d e a' b' c' d' e' : ℂ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (word x₁ x₂ a b c d e = word x₁ x₂ a' b' c' d' e' ↔
      (a' = a ∧ b' = b ∧ c' = c ∧ d' = d ∧ e' = e) ∨
      (a' = a+c ∧ b' = d ∧ c' = -c ∧ d' = b ∧ e' = c+e))) ∧
  (∀ A B C D E A' B' C' D' E' : ℂ, B ≠ 0 → C ≠ 0 → D ≠ 0 → B+D ≠ 0 →
    word x₂ x₁ A B C D E = word x₂ x₁ A' B' C' D' E' →
    A' = A ∧ B' = B ∧ C' = C ∧ D' = D ∧ E' = E)

/-- 两点矩问题的行列式、判别式、两个端点评价值和换序分母均非零。 -/
def RegularMoments (g : N) : Prop :=
  let δ := g.m₀*g.m₂ - g.m₁^2
  let z := g.m₀*g.m₃ - g.m₁*g.m₂
  let u := g.m₁*g.m₃ - g.m₂^2
  let v := g.t*g.m₁ - g.m₂
  let w := g.t*g.m₂ - g.m₃
  δ ≠ 0 ∧ z^2 - 4*δ*u ≠ 0 ∧ u ≠ 0 ∧ δ*g.t^2 - z*g.t + u ≠ 0 ∧
    g.t ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ g.t*v - w ≠ 0

/-- 一个显式非空 Zariski 开集上的元素同时有两种五项分解，
且没有任一方向的四项分解（允许参数为零）。 -/
def FullLength [Group N] : Prop :=
  RegularMoments ⟨3,2,3,5,9⟩ ∧
    ∀ g : N, RegularMoments g →
    (∃ a b c d e, g = word x₁ x₂ a b c d e) ∧
    (∃ A B C D E, g = word x₂ x₁ A B C D E) ∧
    (∀ a b c d, g ≠ x₁ a * x₂ b * x₁ c * x₂ d ∧ g ≠ x₂ a * x₁ b * x₂ c * x₁ d)

theorem main :
    ∃ (_g : Group N), Group.IsNilpotent N ∧
      Function.Injective ρ ∧ ρ 1 = 1 ∧ (∀ g h : N, ρ (g*h) = ρ g * ρ h) ∧
      Function.Injective x₁ ∧ Function.Injective x₂ ∧
      AdditiveLaw x₁ ∧ AdditiveLaw x₂ ∧ Five x₁ x₂ ∧ FullLength ∧ Fibres ∧ Presents := by
  sorry

end
end OMA.S_mo_229904_c2
