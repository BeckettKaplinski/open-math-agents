-- corrects: mo-244620
import Mathlib

/-!
# Partially permutative solutions of the Yang–Baxter equation (corrected edition)

Source: https://mathoverflow.net/questions/244620

T is the flip x ⊗ y ↦ y ⊗ x of V ⊗ V. A linear map L of V ⊗ V satisfies the Yang–Baxter equation if
(L ⊗ I)(I ⊗ L)(L ⊗ I) = (I ⊗ L)(L ⊗ I)(I ⊗ L), and it is partially permutative if there is an n with L^(n+m) = T^m L^n for all m.
The post asks for examples having both properties, coming from linear algebra.

What was wrong with the former edition: its only examples satisfy L² = 0, so that both properties reduce to 0 = 0 (site review, issue
362966).

What changed in this edition: `main` decides both properties for all maps of the form L(x ⊗ y) = A y ⊗ B x, where A and B are any linear
maps of any vector space V.
* L satisfies the Yang–Baxter equation if and only if AB = BA or A² = 0 or B² = 0.
* If AB = BA, then L is partially permutative if and only if there are j and a scalar c ≠ 0 with (AB)^j A = c (AB)^j and
  c (AB)^j B = (AB)^j. In words: on the image of a power of AB, A is the scalar c and B is the scalar 1/c.
So examples are obtained from any splitting V = U ⊕ W by taking A = c, B = 1/c on U and any commuting nilpotent maps on W.
* An explicit example over every field and for every c ≠ 0, with V = K³, A(x, y, z) = (c x, 0, y) and B(x, y, z) = (x/c, 0, y): L has
  both properties, no power of L is 0, L is not injective, and L² ≠ T L (so that n = 1 is not enough).

Not stated here: a classification of all partially permutative solutions, not of the form above.
-/

open TensorProduct

namespace OMA.S_mo_244620_c2

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The flip. -/
noncomputable def T : Module.End K (V ⊗[K] V) := (TensorProduct.comm K V V).toLinearMap

/-- The Yang–Baxter equation. The associator identifies `(V ⊗ V) ⊗ V` with `V ⊗ (V ⊗ V)`. -/
def YangBaxter (L : Module.End K (V ⊗[K] V)) : Prop :=
  let a := TensorProduct.assoc K V V V
  let l : Module.End K ((V ⊗[K] V) ⊗[K] V) := L.rTensor V
  let r : Module.End K ((V ⊗[K] V) ⊗[K] V) := a.symm.toLinearMap ∘ₗ (L.lTensor V) ∘ₗ a.toLinearMap
  l * r * l = r * l * r

def PartiallyPermutative (L : Module.End K (V ⊗[K] V)) : Prop := ∃ n : ℕ, ∀ m : ℕ, L ^ (n + m) = T ^ m * L ^ n

/-- The map `x ⊗ y ↦ A y ⊗ B x`. -/
noncomputable def twist (A B : Module.End K V) : Module.End K (V ⊗[K] V) := TensorProduct.map A B * T

end

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A B : Module.End K V),
      (YangBaxter (twist A B) ↔ A * B = B * A ∨ A ^ 2 = 0 ∨ B ^ 2 = 0) ∧
      (A * B = B * A → (PartiallyPermutative (twist A B) ↔
        ∃ (j : ℕ) (c : K), c ≠ 0 ∧ (A * B) ^ j * A = c • (A * B) ^ j ∧ c • ((A * B) ^ j * B) = (A * B) ^ j))) ∧
    (∀ (K : Type) [Field K] (c : K), c ≠ 0 → ∃ A B : Module.End K (K × K × K),
      (∀ x y z, A (x, y, z) = (c * x, 0, y)) ∧ (∀ x y z, B (x, y, z) = (c⁻¹ * x, 0, y)) ∧
      YangBaxter (twist A B) ∧ PartiallyPermutative (twist A B) ∧ (∀ n : ℕ, twist A B ^ n ≠ 0) ∧
      ¬ Function.Injective (twist A B) ∧ twist A B ^ 2 ≠ T * twist A B) := by
  sorry

end OMA.S_mo_244620_c2
