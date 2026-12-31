-- corrects: oeis-a382121
import Mathlib

/-!
A382121. We use the standard quadratic tower presentation of finite nimbers
inside an algebraic closure of F₂. At stage i the new basis element tᵢ
represents *(2^(2^i)). Its square is tᵢ plus the highest binary basis
element of the preceding field, the product of all earlier tⱼ.
The two roots correspond to conjugate embeddings. In the binary basis,
multiplying by 1 + tᵢ duplicates the old bit block into both halves.
Thus the all-ones word at stage n represents *(2^(2^n) - 1).
-/

namespace OMA.S_oeis_a382121_c2

noncomputable section
open Polynomial

abbrev K := AlgebraicClosure (ZMod 2)

def step (b : K) : K :=
  Classical.choose (show ∃ t : K, t ^ 2 + t = b from by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ 2 + X - C b : K[X])
      (by have h : (X ^ 2 + X - C b : K[X]).degree = 2 := by compute_degree!
          rw [h]
          decide)
    exact ⟨t, by simpa [IsRoot, sub_eq_zero] using ht⟩)

def top : ℕ → K
  | 0 => 1
  | n + 1 => top n * step (top n)

def word : ℕ → K
  | 0 => 1
  | n + 1 => word n * (1 + step (top n))

def P (n : ℕ) : (ZMod 2)[X] := minpoly (ZMod 2) (word n)

def a (n : ℕ) : ℕ :=
  ∑ i ∈ (P n).support, ((P n).coeff i).val * 2 ^ i

def q (n : ℕ) : ℕ := 2 ^ (2 ^ n)

/-- The residue class of X modulo P n has exact order q n - 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    P n ∣ X ^ (q n - 1) - 1 ∧
    ∀ d : ℕ, 0 < d → d < q n - 1 → ¬ P n ∣ X ^ d - 1 := by sorry

end
end OMA.S_oeis_a382121_c2
