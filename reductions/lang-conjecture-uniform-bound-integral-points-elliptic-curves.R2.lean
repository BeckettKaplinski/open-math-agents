import OMAStatements.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves
import Mathlib

/-!
# Separate local primitivity from global quasi-minimality

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Source: D. Goel, https://hexagonmath.org/pdf/2612.01636v1, Theorem 1.1
and Remark 5.7 (conditional on truncated Vojta). H1 is the fixed-field
local estimate. The model is primitive outside S, which implies minimality
there away from the primes over 6. These fixed primes can be absorbed
into the constant. H2 and H3 are unconditional ideal arguments. A prime
where both powers divide must itself minimize the norm in its ideal class.
-/

namespace OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2

open NumberField IsDedekindDomain OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves

/-- Local estimate, with no condition on the equation at the places of S. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, 1 < C ∧
    ∀ a b : 𝓞 K, disc (a : K) (b : K) ≠ 0 →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v : HeightOneSpectrum (𝓞 K), a ∈ v.asIdeal ^ 4 → b ∈ v.asIdeal ^ 6 → v ∈ S) →
        ((integralPoints (a : K) (b : K) S).encard : ENNReal) ≤
          ENNReal.ofReal (C ^ (1 + S.card))

/-- Only finitely many prime ideals have least norm in their class. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ T : Finset (HeightOneSpectrum (𝓞 K)),
    ∀ v : HeightOneSpectrum (𝓞 K),
      (∀ u : K, u ≠ 0 → (∀ z ∈ v.asIdeal, IsIntegral ℤ (u * (z : K))) →
        1 ≤ |Algebra.norm ℚ u|) → v ∈ T

/-- Common weighted content of a quasi-minimal equation cannot be scaled down. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ a b : 𝓞 K,
    disc (a : K) (b : K) ≠ 0 → QuasiMinimal (a : K) (b : K) →
      ∀ I : Ideal (𝓞 K), a ∈ I ^ 4 → b ∈ I ^ 6 →
        ∀ u : K, u ≠ 0 → (∀ z ∈ I, IsIntegral ℤ (u * (z : K))) →
          1 ≤ |Algebra.norm ℚ u|

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.main := by
  classical
  intro bound finitePrimes minimal K field nf dec
  obtain ⟨C, hC, hbound⟩ := bound K
  obtain ⟨T, hT⟩ := finitePrimes K
  refine ⟨C ^ (1 + T.card), one_lt_pow₀ hC (by omega), ?_⟩
  intro A B hA hB hd hmin S
  let a : 𝓞 K := ⟨A, hA⟩
  let b : 𝓞 K := ⟨B, hB⟩
  have good : ∀ v : HeightOneSpectrum (𝓞 K), a ∈ v.asIdeal ^ 4 →
      b ∈ v.asIdeal ^ 6 → v ∈ S ∪ T := by
    intro v hva hvb
    exact Finset.mem_union_right S (hT v (minimal K a b hd hmin v.asIdeal hva hvb))
  have inc : integralPoints A B S ⊆ integralPoints A B (S ∪ T) := by
    rintro x ⟨he, hx, hy⟩
    exact ⟨he, fun v hv => hx v (fun h => hv (Finset.mem_union_left T h)),
      fun v hv => hy v (fun h => hv (Finset.mem_union_left T h))⟩
  refine (ENat.toENNReal_mono (Set.encard_mono inc)).trans
    ((hbound a b hd (S ∪ T) good).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← pow_mul]
  apply pow_le_pow_right₀ hC.le
  have hs := Finset.card_union_le S T
  rw [add_mul, one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]
  omega

end OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2

