-- corrects: mo-244952
import Mathlib

/-!
# A priori estimates for elliptic operators (corrected edition)

Source: https://mathoverflow.net/questions/244952

The question: for an elliptic operator `L : L^{m,p}(M) → L^p(M)` on a compact Riemannian
manifold one has the a priori estimate `‖u‖_{m,p} ≤ C (‖u‖_p + ‖L u‖_p)`.  It is claimed that
this, together with the compactness of the Rellich embedding `L^{m,p}(M) ↪ L^p(M)`, yields a
constant `C'` with `‖u‖_{m,p} ≤ C' ‖L u‖_p` for all `u ⊥ ker L`; and the asker wants to know how
`C'` depends on `C` (and on the embedding constant), i.e. whether there is a quantitative,
non-contradiction argument.

The parent edition only treated one explicit Fourier multiplier on the circle.  Here the
statement is the general functional-analytic mechanism that the question is about, which
contains every elliptic operator on every compact manifold as an instance:

* `X` is a Banach space (for instance `L^{m,p}(M)`), `Y` and `Z` are normed spaces (for
  instance `L^p(M)`), `ι : X → Z` is an arbitrary *compact* operator (for instance the Rellich
  embedding), and `L : X → Y` is an arbitrary bounded operator satisfying the a priori estimate
  `‖u‖ ≤ C (‖ι u‖ + ‖L u‖)`.
* "`u ⊥ ker L`" is generalised to `u ∈ W` for an arbitrary closed subspace `W` meeting `ker L`
  only in `0`.  (For `L^p` with the `L²` pairing, `W = {u | ∫ u v = 0 for all v ∈ ker L}` is such
  a subspace; in the Hilbert case one may take `W = (ker L)ᗮ`.)

The theorem has three parts.

1. **Existence of `C'`.**  Under these hypotheses there is `C'` with `‖u‖ ≤ C' ‖L u‖` on `W`.
2. **Exact dependence.**  `C'` is controlled by `C` precisely through the lower-order inverse
   constant `κ` in `‖ι u‖ ≤ κ ‖L u‖` on `W`: any such `κ` gives `C' = C (κ + 1)`, and conversely
   any `C'` gives `κ = ‖ι‖ C'`.  So bounding `C'` (e.g. uniformly in a gluing parameter) is
   equivalent to bounding `κ`.
3. **No bound in terms of `C` and the embedding alone.**  There is no function `Φ` such that
   `C' = Φ C ‖ι‖` works for every such datum (even with `ι` injective and `ker L = 0`), so the
   dependence asked about cannot be expressed through `C` and the embedding constant only.
-/

namespace OMA.S_mo_244952_c2

/-- Corrected statement: existence of the kernel-transverse estimate for arbitrary compact
"embeddings" and bounded operators satisfying the a priori estimate; the exact two-sided
dependence of `C'` on `C` via the lower-order inverse constant `κ`; and the impossibility of
bounding `C'` by any function of `C` and `‖ι‖` alone. -/
theorem main :
    (∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ),
        IsCompactOperator ι →
        (∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖)) →
        ∀ W : Submodule ℝ X, IsClosed (W : Set X) → W ⊓ LinearMap.ker (L : X →ₗ[ℝ] Y) = ⊥ →
          ∃ C' : ℝ, ∀ u ∈ W, ‖u‖ ≤ C' * ‖L u‖) ∧
    (∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ),
        0 ≤ C →
        (∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖)) →
        ∀ W : Submodule ℝ X,
          (∀ κ : ℝ, (∀ u ∈ W, ‖ι u‖ ≤ κ * ‖L u‖) → ∀ u ∈ W, ‖u‖ ≤ C * (κ + 1) * ‖L u‖) ∧
          (∀ C' : ℝ, (∀ u ∈ W, ‖u‖ ≤ C' * ‖L u‖) → ∀ u ∈ W, ‖ι u‖ ≤ ‖ι‖ * C' * ‖L u‖)) ∧
    ¬ ∃ Φ : ℝ → ℝ → ℝ,
      ∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (ι : X →L[ℝ] Z) (L : X →L[ℝ] Y) (C : ℝ),
        0 ≤ C → IsCompactOperator ι → Function.Injective ι →
        (∀ u : X, ‖u‖ ≤ C * (‖ι u‖ + ‖L u‖)) →
        LinearMap.ker (L : X →ₗ[ℝ] Y) = ⊥ →
          ∀ u : X, ‖u‖ ≤ Φ C ‖ι‖ * ‖L u‖ := by
  sorry

end OMA.S_mo_244952_c2
