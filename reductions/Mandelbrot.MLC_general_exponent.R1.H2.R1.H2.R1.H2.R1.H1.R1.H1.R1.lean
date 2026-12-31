import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band [3, 153] at n = 78.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Mandelbrot Metric Set Complex Real

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 78 → ∀ c : ℂ, c ∈ frontier (Mandelbrot.multibrotSet n) →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / ((n : ℝ) - 1) →
    c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I) →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ n : ℕ, 78 < n → n ≤ 153 → ∀ c : ℂ, c ∈ frontier (Mandelbrot.multibrotSet n) →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / ((n : ℝ) - 1) →
    c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I) →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 78
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
