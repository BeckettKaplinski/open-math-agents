-- corrects: mo-227711
import Mathlib

/-!
MathOverflow 227711, https://mathoverflow.net/questions/227711
The proposed Gaussian cell correction has a strictly positive error in every
positive dimension. For exact recovery we use the independent Gaussian
smoothing of answer 227721, retaining the entropy of the standard Gaussian
as well as the scale term. All reported entropies are in bits.
-/
namespace OMA.S_mo_227711_c2
open MeasureTheory ProbabilityTheory Filter Topology Real
noncomputable section
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def output (M : Mat n) (v : Cube n) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (M.mulVec fun i => if v i then 1 else -1)

/-- Expected surprisal of the output, counting all inputs in each fiber. -/
def entropy (M : Mat n) : ℝ := by
  classical
  exact (∑ v : Cube n, -log (((Finset.univ.filter fun w => output M w = output M v).card : ℝ)
    / 2^n)) / (2^n * log 2)

/-- Closed form for h(N(0, M Mᵀ)) using det(M Mᵀ) = det(M)². -/
def gaussianH (M : Mat n) : ℝ :=
  (n / 2 * log (2 * π * exp 1) + log |M.det|) / log 2

def cellVolume (M : Mat n) : ℝ := |M.det| * 2^n

def kernel (z : Space n) : ℝ := exp (-(‖z‖ ^ 2 / 2))

/-- Sum of Gaussian kernels at the sample Mv + t z, in units of t. -/
def mixture (M : Mat n) (t : ℝ) (v : Cube n) (z : Space n) : ℝ :=
  ∑ w : Cube n, kernel (z + t⁻¹ • (output M v - output M w))

/-- h(Mv + tG) for independent standard G and uniform v, t > 0.
We evaluate -E log p at the samples. The density there is
mixture / (2^n * (√(2π) * t)^n), with constant log terms taken outside. -/
def smoothH (M : Mat n) (t : ℝ) : ℝ :=
  (log ((Real.sqrt (2 * π) * t)^n) + log (2^n) -
    (∑ v : Cube n, ∫ z, log (mixture M t v z) ∂stdGaussian (Space n)) / 2^n) / log 2

/-- h(tG), including the full Gaussian normalization and energy. -/
def noiseH (n : ℕ) (t : ℝ) : ℝ :=
  (log ((Real.sqrt (2 * π) * t)^n) -
    (∫ z, log (kernel z) ∂stdGaussian (Space n))) / log 2

theorem main : ∀ (n : ℕ) (M : Mat n), (∀ i j, M i j = 1 ∨ M i j = -1) →
    M.det ≠ 0 → entropy M = n ∧
    (0 < n → entropy M < gaussianH M - log (cellVolume M) / log 2) ∧
    Tendsto (fun t => smoothH M t - noiseH n t) (𝓝[>] 0) (𝓝 (entropy M)) := by
  sorry

end
end OMA.S_mo_227711_c2
