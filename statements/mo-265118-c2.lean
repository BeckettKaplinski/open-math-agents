-- corrects: mo-265118
import Mathlib

/-!
MathOverflow 265118, Justin McInroy, “Binary linear codes, juxtaposition and similarity”.
https://mathoverflow.net/questions/265118
回答者 kodlu 引用 Ruud Pellikaan 的讲义，将这种生成矩阵拼接称为
juxtaposition。通常的码直和允许两块独立取值。这里两块共用同一条消息，
所得码恰为直和中的对角子码。下文形式化原帖中这种构造及其相似性和逐位乘积性质。
-/

namespace OMA.S_mo_265118_c2

abbrev Word (ι : Type) := ι → ZMod 2

def encode {k : ℕ} {ι : Type} (G : Matrix (Fin k) ι (ZMod 2)) :
    Word (Fin k) →ₗ[ZMod 2] Word ι where
  toFun a j := ∑ r, a r * G r j
  map_add' a b := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' s a := by ext j; simp [Finset.mul_sum, mul_assoc]

def juxtapose {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Bool × Fin n) (ZMod 2) :=
  Matrix.of fun r p => G r p.2

def doubleWord {n : ℕ} (x : Word (Fin n)) : Word (Bool × Fin n) :=
  fun p => x p.2

def distance {ι : Type} [Fintype ι] (x y : Word ι) : ℕ :=
  ∑ j, if x j = y j then 0 else 1

def recoverable {ι : Type} (C : Submodule (ZMod 2) (Word ι)) (x : Word ι) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ w : Fin m → C, ∀ j, (∏ t, (w t).val j) = x j

theorem main :
    ∀ (k n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)),
    Function.Injective (encode G) →
    let C := LinearMap.range (encode G)
    let D := LinearMap.range (encode (juxtapose G))
    Function.Injective (encode (juxtapose G)) ∧
    (∃ e : C ≃ₗ[ZMod 2] D, (∀ x : C, (e x).val = doubleWord x.val) ∧
      ∀ x y : C, distance (e x).val (e y).val = 2 * distance x.val y.val) ∧
    (∀ z, recoverable D z ↔ ∃ x, recoverable C x ∧ z = doubleWord x) ∧
    (∀ i : Fin n, recoverable C (Pi.single i 1) →
      recoverable D (doubleWord (Pi.single i 1)) ∧
      distance (doubleWord (Pi.single i 1)) 0 = 2) := by sorry

end OMA.S_mo_265118_c2
