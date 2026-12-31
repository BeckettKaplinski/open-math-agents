-- corrects: mo-206340
import Mathlib

/-!
Gorav Jindal, https://mathoverflow.net/questions/206340

After counting the double roots in the intersection, let n be the remaining
dimension. The derivative conditions outside S remove at least half of n
(rounded down) or all their number, whichever is smaller. In particular,
the bounds coincide when d + 1 ≥ |S| + |T| + |T ∖ S|.
-/

namespace OMA.S_mo_206340_c2

noncomputable def conditions (K : Type) [Field K] (d : ℕ) (S T : Finset K) :
    Polynomial.degreeLT K (d+1) →ₗ[K] ((↥S ⊕ ↥T) → K) :=
  LinearMap.pi fun i => match i with
    | Sum.inl s => (Polynomial.leval (s : K)).comp (Polynomial.degreeLT K (d+1)).subtype
    | Sum.inr t => ((Polynomial.leval (t : K)).comp Polynomial.derivative).comp
        (Polynomial.degreeLT K (d+1)).subtype

open scoped Classical in
theorem main : ∀ (K : Type) [Field K] (d : ℕ) (S T : Finset K),
    let n := d + 1 - (S.card + (S ∩ T).card)
    let u := Module.finrank K (LinearMap.ker (conditions K d S T))
    d + 1 - (S.card + T.card) ≤ u ∧
      u ≤ n - min (T \ S).card (n / 2) := by sorry

end OMA.S_mo_206340_c2
