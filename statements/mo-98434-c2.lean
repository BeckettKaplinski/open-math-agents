-- corrects: mo-98434
import Mathlib

namespace OMA.S_mo_98434_c2

open scoped ZMod

/-- Fourier-ordered frequencies and indexed diagonal entries determine the entire
characteristic polynomial by a weighted sum over matchings. The weights depend
only on n and the permutation. The positive roots are counted with multiplicity. -/
theorem main :
    ∀ (n : ℕ) [NeZero n] (a d : ZMod n → ℝ),
      let C : Matrix (ZMod n) (ZMod n) ℝ := fun i j => a (j - i)
      let lam : ZMod n → ℂ := 𝓕 (fun j => (a j : ℂ))
      let w := fun σ : Equiv.Perm (ZMod n) =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, ZMod.stdAddChar (-(σ k * k))
      C.PosDef → (∀ j, 0 < d j) →
      (∑ σ, w σ) ≠ 0 ∧
      ∃ μ : ZMod n → ℝ, (∀ i, 0 < μ i) ∧
        (C + Matrix.diagonal d).charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) ∧
        ∀ z : ℂ, (∏ i, (z - (μ i : ℂ))) =
          (∑ σ, w σ * ∏ k, (z - lam k - (d (σ k) : ℂ))) / (∑ σ, w σ) := by
  sorry

end OMA.S_mo_98434_c2
