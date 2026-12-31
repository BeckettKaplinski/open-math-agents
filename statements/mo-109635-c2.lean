-- corrects: mo-109635
import Mathlib

/-! We count distinct permutations of the code induced by hypercube
automorphisms (coordinate permutations and independent bit flips).
The ambient extension is only required to exist. -/

namespace OMA.S_mo_109635_c2

abbrev Cube (n : ℕ) := Fin n → Bool

def CodeAut {n : ℕ} (S : Set (Cube n)) :=
  {e : Equiv.Perm S // ∃ (p : Equiv.Perm (Fin n)) (b : Cube n),
    ∀ (x : S) i, (e x).val i = xor (x.val (p i)) (b i)}

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Set (Cube n), S.Pairwise (fun x y => 5 ≤ hammingDist x y) →
      (Nat.card (CodeAut S) : ℝ) ≤ (n.factorial : ℝ) / (n : ℝ) ^ (c * n) := by sorry

end OMA.S_mo_109635_c2
