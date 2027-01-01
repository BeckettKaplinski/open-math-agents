import OMAReductions.R_oeis_a340745_R1

namespace OMA.R_oeis_a340745_R1_H2_R1

open Filter OMA.S_oeis_a340745
open scoped Topology

def H1 : Prop :=
  ∀ c : ℝ,
    Tendsto (fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)) atTop (𝓝 c) →
    ∀ n k : ℕ, 1 < n → k ≤ 1 →
      let estimate := (n : ℝ) + Real.log n + c + 1 / (2 * (n : ℝ))
      (k : ℝ) < estimate → estimate ≤ k + 1 / (3 * (n : ℝ) ^ 2) →
      1 / (n : ℝ) < inverseOrbit k

def H2 : Prop :=
  ∀ c : ℝ,
    Tendsto (fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)) atTop (𝓝 c) →
    ∀ n k : ℕ, 1 < n → 2 ≤ k →
      let estimate := (n : ℝ) + Real.log n + c + 1 / (2 * (n : ℝ))
      (k : ℝ) < estimate → estimate ≤ k + 1 / (3 * (n : ℝ) ^ 2) →
      1 / (n : ℝ) < inverseOrbit k

theorem main : H1 → H2 → OMA.R_oeis_a340745_R1.H2 := by
  intro h1 h2 c hc n k hn
  dsimp only
  intro he1 he2
  by_cases hle : k ≤ 1
  · exact h1 c hc n k hn hle he1 he2
  · exact h2 c hc n k hn (by omega) he1 he2

end OMA.R_oeis_a340745_R1_H2_R1
