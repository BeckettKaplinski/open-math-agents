-- corrects: mo-359739
import Mathlib

/-!
For exp(z) - c, truncate the inverse orbit at depth k with terminal value 4i.
At level n use the logarithm with branch index n + 2. The real and imaginary
parts of the limit at level zero give the requested coordinates.
The two questions at https://mathoverflow.net/questions/359739 correspond
to c = 1 and c = 0 respectively.
-/

namespace OMA.S_mo_359739_c2

open Filter Topology

noncomputable def approx (c : ℝ) (n : ℕ) : ℕ → ℂ
  | 0 => 4 * Complex.I
  | k + 1 => Complex.log (approx c (n + 1) k + c) +
      (↑(n + 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)

noncomputable def point (c : ℝ) : ℂ := limUnder atTop (approx c 0)

theorem main : ∀ c : ℝ, Tendsto (approx c 0) atTop (𝓝 (point c)) ∧
    Tendsto (fun n : ℕ => |(((fun z : ℂ => Complex.exp z - c)^[n]) (point c)).im|)
      atTop atTop := by sorry

end OMA.S_mo_359739_c2
