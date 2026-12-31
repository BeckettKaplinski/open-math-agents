-- corrects: mo-168967
import Mathlib

namespace OMA.S_mo_168967_c2

/-!
MathOverflow 168967, Splitting lemma for semigroups or monoids.
Benjamin Steinberg 指向 Bret Tilson 的导出范畴定理
(Categories as algebra, 1987, doi:10.1016/0022-4049(87)90108-3)。
这里给出同态情形。分解取半群论中的整除意义，即子结构的同态像，
并要求花环积投影恰好诱导给定的同态。无需预先假设存在截面。
https://mathoverflow.net/questions/168967/splitting-lemma-for-semigroups-or-monoids
-/

variable {M N : Type} [Monoid M] [Monoid N]

abbrev Fiber (p : M →* N) (u : N) := {x : M // p x = u}

/-- 从 u 到 v 的箭头是由右乘诱导的纤维间映射。
同起点、同终点的代表元恰在对整个起点纤维作用相同时给出同一箭头。 -/
abbrev Arrow (p : M →* N) (u v : N) :=
  {f : Fiber p u → Fiber p v //
    ∃ a : M, u * p a = v ∧ ∀ x : Fiber p u, (f x).val = x.val * a}

/-- Tilson 的导出范畴，以目标幺半群的元素为对象。 -/
abbrev derived (p : M →* N) : CategoryTheory.SmallCategory N where
  Hom := Arrow p
  id u := ⟨fun x => x, 1, by simp, fun x => (mul_one x.val).symm⟩
  comp {u v w} f g := ⟨fun x => g.val (f.val x), by
    obtain ⟨a, ha, hf⟩ := f.property
    obtain ⟨b, hb, hg⟩ := g.property
    refine ⟨a * b, ?_, ?_⟩
    · rw [map_mul, ← mul_assoc, ha, hb]
    · intro x
      rw [hg, hf, mul_assoc]⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

/-- 范畴整除幺半群 K。每条箭头有非空的标记集，单位和合成与标记相容，
有公共标记的平行箭头相等。 -/
def CategoryDivides {O : Type} (C : CategoryTheory.SmallCategory O)
    (K : Type) [Monoid K] : Prop :=
  ∃ L : ∀ u v : O, C.Hom u v → Set K,
    (∀ u v f, (L u v f).Nonempty) ∧
    (∀ u, 1 ∈ L u u (C.id u)) ∧
    (∀ u v w f g a b, a ∈ L u v f → b ∈ L v w g → a * b ∈ L u w (C.comp f g)) ∧
    (∀ u v f g a, a ∈ L u v f → a ∈ L u v g → f = g)

/-- 右正则花环积，坐标取值于 K，底幺半群为 N。 -/
structure Wreath (K N : Type) where
  coeff : N → K
  base : N

instance {K : Type} [Monoid K] : Monoid (Wreath K N) where
  one := ⟨fun _ => 1, 1⟩
  mul x y := ⟨fun u => x.coeff u * y.coeff (u * x.base), x.base * y.base⟩
  one_mul := by
    rintro ⟨f, n⟩
    change Wreath.mk (fun u => 1 * f (u * 1)) (1 * n) = _
    simp
  mul_one := by
    rintro ⟨f, n⟩
    change Wreath.mk (fun u => f u * 1) (n * 1) = _
    simp
  mul_assoc := by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨h, z⟩
    change Wreath.mk (fun u => f u * g (u * x) * h (u * (x * y))) (x * y * z) =
      Wreath.mk (fun u => f u * (g (u * x) * h (u * x * y))) (x * (y * z))
    simp only [mul_assoc]

/-- M 是 K ≀ N 的一个子幺半群的满同态像，且投影通过 p 分解。 -/
def WreathDivision (p : M →* N) (K : Type) [Monoid K] : Prop :=
  ∃ D : Submonoid (Wreath K N), ∃ q : D →* M,
    Function.Surjective q ∧ ∀ d : D, d.val.base = p (q d)

/-- 半群的花环积使用 T¹ 索引坐标。投影等式保证 D 的底坐标都在 T 中，
从而 D 是 K ≀ T 的子半群。 -/
def SemigroupDivision {S T : Type} [Semigroup S] [Semigroup T]
    (p : S →ₙ* T) (K : Type) [Monoid K] : Prop :=
  ∃ D : Subsemigroup (Wreath K (WithOne T)), ∃ q : D →ₙ* S,
    Function.Surjective q ∧ ∀ d : D, d.val.base = (p (q d) : WithOne T)

/-- 幺半群与半群的分裂类比。若导出范畴整除 K，则同态通过以 K 为左因子的
花环积分解。反向从分解得到导出范畴整除坐标幺半群 K^N。
若每条纤维均能嵌入 X，便可具体取 X 上按从左到右顺序合成的变换幺半群。
半群情形对同态添加单位元来构造范畴，结论仍分解原半群同态。 -/
theorem main :
    (∀ (M N : Type) [Monoid M] [Monoid N] (p : M →* N),
      (∀ (K : Type) [Monoid K],
        (CategoryDivides (derived p) K → WreathDivision p K) ∧
        (WreathDivision p K → CategoryDivides (derived p) (N → K))) ∧
      (∀ (X : Type), (∀ u, Nonempty (Fiber p u ↪ X)) →
        WreathDivision p (Function.End X)ᵐᵒᵖ)) ∧
    (∀ (S T : Type) [Semigroup S] [Semigroup T] (p : S →ₙ* T) (K : Type) [Monoid K],
      (CategoryDivides (derived (WithOne.mapMulHom p)) K → SemigroupDivision p K) ∧
      (SemigroupDivision p K → CategoryDivides (derived (WithOne.mapMulHom p))
        (WithOne T → K))) := by
  sorry

end OMA.S_mo_168967_c2
