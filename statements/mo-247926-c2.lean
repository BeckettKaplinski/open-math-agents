-- corrects: mo-247926
import Mathlib

/-!
MathOverflow 247926 中从点到邻域的提升问题。用在某个开邻域上连续的映射表示芽，
邻域外的取值无关紧要，可用指定的基点延拓。局部嵌入保证提升芽唯一，
存在性还要求底图在某个邻域中落入局部像。最后用回答 247984 中的两条坐标轴检验这一区别。
-/
namespace OMA.S_mo_247926_c2

open Topology Filter Set

variable {U X N : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace N]

def Immersion (f : U → X) : Prop :=
  ∀ u, ∃ V : Set U, IsOpen V ∧ u ∈ V ∧ IsEmbedding (V.domRestrict f)

def Lift (f : U → X) (u : U) (g : N → X) (p : N) (l : N → U) : Prop :=
  l p = u ∧ ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ ContinuousOn l W ∧ EqOn (f ∘ l) g W

def HasLift (f : U → X) (u : U) (g : N → X) (p : N) : Prop :=
  ∃ l, Lift f u g p l

def horizontal (t : ℝ) : ℝ × ℝ := (t, 0)
def vertical (t : ℝ) : ℝ × ℝ := (0, t)

theorem main :
    (∀ {U X N : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace N]
      (f : U → X) (_ : Immersion f) (u : U) (g : N → X) (p : N),
      Continuous g → g p = f u →
      (∀ l m, Lift f u g p l → Lift f u g p m → l =ᶠ[𝓝 p] m) ∧
      (∀ V : Set U, IsOpen V → u ∈ V → IsEmbedding (V.domRestrict f) →
        (HasLift f u g p ↔ ∀ᶠ t in 𝓝 p, g t ∈ f '' V)) ∧
      (IsOpenMap f → HasLift f u g p)) ∧
    (∀ {U X : Type} [TopologicalSpace U] [TopologicalSpace X]
      (f : U → X), Immersion f →
      (IsOpenMap f ↔ ∀ u, HasLift f u id (f u))) ∧
    Immersion horizontal ∧ Immersion vertical ∧
    Continuous horizontal ∧ horizontal 0 = vertical 0 ∧
    HasLift horizontal 0 horizontal 0 ∧ ¬ HasLift vertical 0 horizontal 0 := by sorry

end OMA.S_mo_247926_c2
