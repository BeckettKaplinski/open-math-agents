-- corrects: mo-441596
import Mathlib

/-!
A sufficient condition in arbitrary dimension, following the elliptic regularity
argument in the discussion of MathOverflow 441596. Assume smooth compatibility
under iteration of A = I - Δ with homogeneous Neumann data, and the domain
estimate controlling the sup norm by the L² norm of A^m (2m > N/2).
The estimate is an explicit hypothesis, independent of the expansion.
D consists of smooth representatives, J and L are restriction to the closure
and passage to L²(Q). Testing against unrestricted smooth functions encodes
both the differential equation and the zero normal derivative.
-/
namespace OMA.S_mo_441596_c2
open MeasureTheory Filter
open scoped Topology ContDiff

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def SmoothBoundary {N : ℕ} (Q : Set (Space N)) : Prop :=
  ∀ x ∈ frontier Q, ∃ ρ : Space N → ℝ, ContDiff ℝ ∞ ρ ∧
    ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ Q ↔ ρ y < 0

theorem main :
    ∀ (N : ℕ) (_ : 0 < N) (Q : Set (Space N)), IsOpen Q → IsConnected Q →
    Bornology.IsBounded Q → SmoothBoundary Q →
    ∀ [CompactSpace (↥(closure Q))]
      (D : Submodule ℝ (Space N → ℝ))
      (J : D →ₗ[ℝ] C(↥(closure Q), ℝ))
      (L : D →ₗ[ℝ] Lp ℝ 2 (volume.restrict Q))
      (A : Module.End ℝ D),
    (∀ u : D, ContDiff ℝ ∞ (u : Space N → ℝ)) →
    (∀ (u : D) (x : ↥(closure Q)), J u x = u.val x) →
    (∀ u : D, (L u : Space N → ℝ) =ᵐ[volume.restrict Q] u.val) →
    (∀ (u : D) (v : Space N → ℝ), ContDiff ℝ ∞ v →
      (∫ x in Q, (A u).val x * v x) =
        ∫ x in Q, u.val x * v x + inner ℝ (gradient u.val x) (gradient v x)) →
    ∀ (m : ℕ), N < 4 * m → ∀ C₀ : ℝ, 0 < C₀ →
    (∀ u : D, ‖J u‖ ≤ C₀ * ‖L ((A ^ m) u)‖) →
    ∀ (ψ : ℕ → D) (lam : ℕ → ℝ)
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Q))),
    Monotone lam → lam 0 = 0 →
    (∀ x ∈ closure Q, (ψ 0).val x = 1 / Real.sqrt (volume.real Q)) →
    (∀ k, A (ψ k) = (1 + lam k) • ψ k) → (∀ k, L (ψ k) = b k) →
    ∀ (a : ℝ) (_ : 0 < a) (_ : a < 1) (f : D),
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure Q, ∀ y ∈ closure Q,
      |f.val x - f.val y| ≤ K * dist x y ^ a) →
    Tendsto (fun n : ℕ => ‖J f - ∑ k ∈ Finset.range (n + 1),
      (∫ x in Q, f.val x * (ψ k).val x) • J (ψ k)‖) atTop (𝓝 0) := by sorry

end OMA.S_mo_441596_c2
