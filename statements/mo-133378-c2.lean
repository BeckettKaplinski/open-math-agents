-- corrects: mo-133378
import Mathlib

/-!
[MathOverflow 133378](https://mathoverflow.net/questions/133378) 征求一类有限维代数，
使任意两个有限生成模的分次 Ext 在 Yoneda 作用下有限生成。

这里给出全部由单个元素生成的有限维交换 k-代数，并证明生成元的次数可以统一限制在
0 和 1。这包括任意 r ≥ 2 的 k[X]/(X^r)，其剩余域的自扩张可以在每个次数都非零。
本定理回答原题征求例子的问题，不涉及其中另提的一般 Hopf 代数猜想。
-/

namespace OMA.S_mo_133378_c2

open CategoryTheory CategoryTheory.Abelian

/-- 在零次和一次各取有限个齐次生成元。任何包含它们且在 M 的所有齐次自扩张
的 Yoneda 前复合作用下封闭的分次加法子群，都等于整个分次 Ext。 -/
def GeneratedInDegreesZeroAndOne {A : Type} [Ring A] (M N : ModuleCat.{0} A) : Prop :=
  ∃ (s₀ : Finset (Ext M N 0)) (s₁ : Finset (Ext M N 1)),
    ∀ U : (n : ℕ) → AddSubgroup (Ext M N n),
      (∀ x ∈ s₀, x ∈ U 0) →
      (∀ x ∈ s₁, x ∈ U 1) →
      (∀ (i j n : ℕ) (h : i + j = n) (a : Ext M M i) (x : Ext M N j),
        x ∈ U j → a.comp x h ∈ U n) →
      ∀ n, U n = ⊤

theorem main : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Nontrivial A]
    [Algebra k A] [FiniteDimensional k A] (a : A), Algebra.adjoin k {a} = ⊤ →
    ∀ (M N : ModuleCat.{0} A), Module.Finite A M → Module.Finite A N →
      GeneratedInDegreesZeroAndOne M N := by sorry

end OMA.S_mo_133378_c2
