-- corrects: mo-379558
import Mathlib

/-!
For the growth question at https://mathoverflow.net/questions/379558 we give
a sublinear upper bound. The count through x of composites passing every
base in S is o(x), for every fixed set of positive bases containing a base
greater than one. This includes every nonempty set of prime bases.
Without a nontrivial base every composite passes.
-/

namespace OMA.S_mo_379558_c2

def Passes (a N : ℕ) : Prop :=
  ∃ k r : ℕ, N = 1 + 2 ^ k * r ∧ Odd r ∧
    ((a : ZMod N) ^ r = 1 ∨ ∃ m < k, (a : ZMod N) ^ (2 ^ m * r) = -1)

def Pseudoprime (S : Set ℕ) (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ ∀ a ∈ S, Passes a N

noncomputable def count (S : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range x).filter fun n => Pseudoprime S (n + 1)).card

theorem main : ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) → (∃ a ∈ S, 1 < a) →
    Filter.Tendsto (fun x : ℕ => (count S x : ℝ) / x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_379558_c2
