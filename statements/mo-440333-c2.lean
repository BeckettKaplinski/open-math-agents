-- corrects: mo-440333
import Mathlib

/-!
# Fractional integrals and the weighted Euler–Maclaurin correction

MathOverflow 440333, Caleb Briggs
https://mathoverflow.net/questions/440333/fractional-integrals-and-sum-fn-nx

We use the right-sided Weyl convention. Write a = 1+x and choose the least
m ≥ 0 such that a+m > 0. The correction is Γ(a) times the Weyl integral of
order a for a > 0, or Γ(a) times the Weyl derivative of order -a for a < 0.
The latter is (-1)^m times the integral of order a+m of the m-th derivative,
before multiplication by Γ(a). This normalization gives Γ(a) for exp(-t).
We exclude x = -1,-2,... since a Taylor pole then collides with the zeta
pole and the proposed series would use ζ(1).

The post gives no analytic estimates. We state sufficient hypotheses for the
Mellin contour argument. Neither the Taylor residues nor a summation identity
are assumed. The finite formula displays the remaining contour integral.
Its L¹ bound tending to zero suffices for the infinite formula, where the
series of zeta terms is taken in ordinary Taylor order.

The pole calculation itself only needs rapid decay. We evaluate the Weyl
factor on the exponential test function from the post under this hypothesis.

The last part answers the question about failure. Even smoothness, exact
Maclaurin expansion at every sample point and absolute convergence of both
series do not suffice. The example is not globally analytic. It separates the
sampling and jet data from every nonzero normalization of the Weyl integral.
-/

namespace OMA.S_mo_440333_c2

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

def weyl (a : ℝ) (f : ℝ → ℂ) : ℂ :=
  (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((a : ℂ) - 1) * f t) / Gamma (a : ℂ)

def weylOrder (a : ℝ) (m : ℕ) (f : ℝ → ℂ) : ℂ :=
  (-1 : ℂ)^m * weyl (a + m) (iteratedDeriv m f)

def weighted (x : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (x : ℂ) * f (n + 1)

def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

def zetaTerm (x : ℝ) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  coeff f k * riemannZeta (-(x : ℂ) - k)

def integrand (x : ℝ) (M : ℂ → ℂ) (s : ℂ) : ℂ :=
  M s * riemannZeta (s - x)

/-- Rapid decrease on the positive half-line, including all derivatives. -/
structure RapidDecay (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  decay : ∀ (k : ℕ) (r : ℝ),
    Tendsto (fun t : ℝ => t ^ r * ‖iteratedDeriv k f t‖) atTop (𝓝 0)

/-- Integrating by parts k times gives the normalized transform on Re s > -k. -/
def shifted (f : ℝ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ)^k * (mellin (iteratedDeriv k f) (s + k) / Gamma (s + k))

def normalized (f : ℝ → ℂ) (s : ℂ) := shifted f (⌊-s.re⌋₊ + 1) s

def continuation (f : ℝ → ℂ) (s : ℂ) := Gamma s * normalized f s

/-- The lines D k and D (k+1) straddle -k. An extra line d separates the
zeta pole x+1 from -m. -/
structure Contours (x : ℝ) (m : ℕ) (M : ℂ → ℂ) (D : ℕ → ℝ) (d : ℝ) : Prop where
  right : x + 1 < D 0
  above : ∀ k : ℕ, -(k : ℝ) < D k
  below : ∀ k : ℕ, D (k+1) < -(k : ℝ)
  sep : -(m : ℝ) < d ∧ d < x + 1 ∧ x + 1 < D m
  inversion : VerticalIntegrable M (D 0)
  lines : ∀ k, VerticalIntegrable (integrand x M) (D k)
  extra : VerticalIntegrable (integrand x M) d
  decay : ∀ a b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
    ‖integrand x M z‖ ≤ C / |z.im|

def remainder (x : ℝ) (f : ℝ → ℂ) (c : ℝ) : ℂ :=
  (∫ y : ℝ, integrand x (continuation f) (c + y * I)) / (2 * Real.pi)

theorem main :
    (∀ (x : ℝ) (m : ℕ), -(m : ℝ) < x + 1 → (∀ k : ℕ, k < m → x + 1 < -(k : ℝ)) →
      ∀ f : ℝ → ℂ, RapidDecay f →
      Tendsto (fun s : ℂ => (s - ↑(x + 1 : ℝ)) * integrand x (continuation f) s)
        (𝓝[≠] (↑(x + 1 : ℝ) : ℂ)) (𝓝 (Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f)) ∧
      ∀ (D : ℕ → ℝ) (d : ℝ), Contours x m (continuation f) D d →
      Summable (weighted x f) ∧
      (∀ N : ℕ, m < N →
        (∑' n, weighted x f n) - ∑ k ∈ Finset.range N, zetaTerm x f k =
          Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f + remainder x f (D N)) ∧
      (Tendsto (fun n : ℕ =>
        ∫ y : ℝ, ‖integrand x (continuation f) ((D n : ℂ) + y * I)‖) atTop (𝓝 0) →
        Tendsto (fun N : ℕ => (∑' n, weighted x f n) - ∑ k ∈ Finset.range N, zetaTerm x f k)
          atTop (𝓝 (Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f)))) ∧
    (RapidDecay (fun t => ↑(Real.exp (-t))) ∧
      ∀ (a : ℝ) (m : ℕ), 0 < a + m → weylOrder a m (fun t => ↑(Real.exp (-t))) = 1) ∧
    (∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ n : ℕ, HasSum (fun k : ℕ => coeff f k * (n : ℂ) ^ k) (f n)) ∧
      ∀ x : ℝ, -1 < x → MellinConvergent f ((x + 1 : ℝ) : ℂ) ∧
        Summable (weighted x f) ∧ Summable (zetaTerm x f) ∧
        ∀ c : ℂ, c ≠ 0 →
          (∑' n, weighted x f n) - (∑' k, zetaTerm x f k) ≠ c * weyl (x + 1) f) := by
  sorry

end
end OMA.S_mo_440333_c2
