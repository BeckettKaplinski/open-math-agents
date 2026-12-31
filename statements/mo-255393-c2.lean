-- corrects: mo-255393
import Mathlib

/-!
MathOverflow 255393, Fourier transform in terms of special function?
For each pair of real parameters we rule out *every* proposed complex value,
including any hypergeometric evaluation, for the ordinary improper integral.
Even symmetric deletion of the singularity fails at every fixed outer radius.
We also exclude the joint limit with independent inner and outer cutoffs. No claim is made
about Abel summation or other regularizations.
-/
namespace OMA.S_mo_255393_c2
open Filter Topology
noncomputable def integrand (Y L t : ℝ) : ℂ :=
  (1 / (t : ℂ)^2) * Complex.exp (Complex.I * ((t^3/3 + Y*t + L^2/(4*t) : ℝ) : ℂ))

noncomputable def cutoff (Y L R ε : ℝ) : ℂ :=
  (∫ t in -R..-ε, integrand Y L t) + (∫ t in ε..R, integrand Y L t)

theorem main : ∀ (Y L : ℝ) (z : ℂ),
    (∀ R : ℝ, 0 < R → ¬ Tendsto (cutoff Y L R) (𝓝[>] 0) (𝓝 z)) ∧
    ¬ Tendsto (fun p : ℝ × ℝ => cutoff Y L p.1 p.2)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 z) := by sorry
end OMA.S_mo_255393_c2
