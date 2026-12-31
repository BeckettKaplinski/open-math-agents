import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2

-- Reduction wp-grand-riemann-hypothesis.R1.H1.R2.H2.R1 of step wp-grand-riemann-hypothesis.R1.H1.R2.H2
-- Credit: @JonRad2001
/-!
SPDX-License-Identifier: Apache-2.0
Boundary regularity and the open strip. Jonathan Radeck, 2026.
AI-assisted formalization. Character conditions and Euler factors adapted
from @kimihiro64's R2, after the rank split by @deepqntm.
Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.

The local predicate C requires a meromorphic continuation on Re z > 0,
agreement at samples accumulating inside Re z > 1, and no poles in the
open strip. It leaves the entire line Re z = 1 untreated. Point values
of representatives may differ at isolated singularities.

The first input normalizes given witnesses. The second supplies witnesses,
including just one positive comparison product per field. The third tests
zeros of any character witness by the order of its germ in the open strip.
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H2_R1

open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

/-- Boundary regularization. The two continuations are supplied as premises. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let C (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ)
        (F : ℂ → ℂ) : Prop :=
      MeromorphicOn F {z | 0 < z.re} ∧
      (∃ p : ℂ, 1 < p.re ∧ ∃ᶠ z in 𝓝[≠] p,
        HasProd (fun v : {v // v ∉ S} =>
          (1 - b v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-z))⁻¹) (F z)) ∧
      ∀ z : ℂ, 0 < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt F z
    (∃ Z, C ∅ (fun _ => 1) Z) →
    ∀ χ : GLA K 1 → ℂ, Continuous χ →
      (∀ x y, χ (x * y) = χ x * χ y) → (∀ x, ‖χ x‖ = 1) →
      (∀ g : Matrix.GeneralLinearGroup (Fin 1) K,
        χ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ),
      (∀ v ∉ S, ∀ R : Finset (GLA K 1), IsHeckeCosetReps v 1 R → R.sum χ = b v) →
      (¬∃ t : ℝ, ∀ v ∉ S, b v = (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I)) →
      ∀ F, C S b F →
        let G := toMeromorphicNFOn F {z : ℂ | 0 < z.re}
        DifferentiableOn ℂ G {z | 0 < z.re} ∧
        (∀ z : ℂ, 1 ≤ z.re → G z ≠ 0) ∧
        ∀ z : ℂ, 1 < z.re → HasProd (fun v : {v // v ∉ S} =>
          (1 - b v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-z))⁻¹) (G z)

/-- Existence only. The positive comparison has no omitted places. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let C (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ)
        (F : ℂ → ℂ) : Prop :=
      MeromorphicOn F {z | 0 < z.re} ∧
      (∃ p : ℂ, 1 < p.re ∧ ∃ᶠ z in 𝓝[≠] p,
        HasProd (fun v : {v // v ∉ S} =>
          (1 - b v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-z))⁻¹) (F z)) ∧
      ∀ z : ℂ, 0 < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt F z
    (∃ Z, C ∅ (fun _ => 1) Z) ∧
    ∀ χ : GLA K 1 → ℂ, Continuous χ → IsSmooth χ →
      (∀ x y, χ (x * y) = χ x * χ y) → (∀ x, ‖χ x‖ = 1) →
      (∀ g : Matrix.GeneralLinearGroup (Fin 1) K,
        χ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ),
      (∀ v ∉ S, (∀ u, IsInMaximalCompactAt v u → χ u = 1) ∧
        (∀ R : Finset (GLA K 1), IsHeckeCosetReps v 1 R → R.sum χ = b v)) →
      (∀ v ∉ S, ‖b v‖ = 1) →
      (¬∃ t : ℝ, ∀ v ∉ S, b v = (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I)) →
      ∃ F, C S b F

/-- A conditional assertion on the open strip, independent of existence. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let C (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ)
        (F : ℂ → ℂ) : Prop :=
      MeromorphicOn F {z | 0 < z.re} ∧
      (∃ p : ℂ, 1 < p.re ∧ ∃ᶠ z in 𝓝[≠] p,
        HasProd (fun v : {v // v ∉ S} =>
          (1 - b v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-z))⁻¹) (F z)) ∧
      ∀ z : ℂ, 0 < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt F z
    ∀ χ : GLA K 1 → ℂ, Continuous χ → IsSmooth χ →
      (∀ x y, χ (x * y) = χ x * χ y) → (∀ x, ‖χ x‖ = 1) →
      (∀ g : Matrix.GeneralLinearGroup (Fin 1) K,
        χ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (b : HeightOneSpectrum (𝓞 K) → ℂ),
      (∀ v ∉ S, (∀ u, IsInMaximalCompactAt v u → χ u = 1) ∧
        (∀ R : Finset (GLA K 1), IsHeckeCosetReps v 1 R → R.sum χ = b v)) →
      (∀ v ∉ S, ‖b v‖ = 1) →
      (¬∃ t : ℝ, ∀ v ∉ S, b v = (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I)) →
      ∀ F, C S b F → ∀ z : ℂ, 0 < z.re → z.re < 1 →
        0 < meromorphicOrderAt F z → z.re = 1 / 2

/-- At an analytic point a zero of the normalized representative
gives positive order of the original germ. -/
lemma order_pos {D : Set ℂ} {F : ℂ → ℂ} (hm : MeromorphicOn F D)
    {z : ℂ} (hz : z ∈ D) (ha : AnalyticAt ℂ (toMeromorphicNFOn F D) z)
    (he : toMeromorphicNFOn F D z = 0) : 0 < meromorphicOrderAt F z :=
  (lt_of_le_of_ne ha.meromorphicOrderAt_nonneg
    (fun h => (meromorphicNFOn_toMeromorphicNFOn F D hz).meromorphicOrderAt_eq_zero_iff.mp
      h.symm he)).trans_eq (meromorphicOrderAt_toMeromorphicNFOn hm hz)

theorem main : H1 → H2 → H3 → OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2 :=
  fun regularize existence zeros K _ _ χ hc hsm hm hn hd S b hs hb hr =>
    let data := existence K
    (data.2 χ hc hsm hm hn hd S b hs hb hr).elim fun F hF =>
      let h := regularize K data.1 χ hc hm hn hd S b (fun v hv => (hs v hv).2) hr F hF
      let strip := zeros K χ hc hsm hm hn hd S b hs hb hr F hF
      ⟨toMeromorphicNFOn F {z : ℂ | 0 < z.re}, h.1,
        fun z hz he => strip z hz (lt_of_not_ge fun hge => h.2.1 z hge he)
          (order_pos hF.1 (z := z) hz
            (h.1.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) z hz) he),
        h.2.2⟩

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H2_R1
