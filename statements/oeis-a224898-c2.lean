-- corrects: oeis-a224898
import Mathlib

/-!
Beck 的猜想，按三个序列共同的零起点修正下标。
https://oeis.org/A224898 、https://oeis.org/A286744 、https://oeis.org/A286745
ray k 是 1/(1-X^(k+1))。每个分拆按升序唯一列出，首项至少为 2，
相邻差至少为 2。总和为 n 时，每项及项数均不超过 n。
-/
namespace OMA.S_oeis_a224898_c2
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def ray (k : ℕ) : ℤ⟦X⟧ := expand (k+1) (by omega) (invOneSubPow ℤ 1).val

def signedGF : ℤ⟦X⟧ := mk fun n =>
  coeff n (∑ m ∈ range (n+1), C ((-1 : ℤ)^m) *
    (X^(m*(m+1)) * ∏ k ∈ range m, ray k))

def gaps : ℕ → List ℕ → Prop
  | _, [] => True
  | s, a :: L => s+2 ≤ a ∧ gaps a L

def tuples (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => (range (n+1)).biUnion fun a => (tuples n m).image (List.cons a)

open Classical in
def parts (s n m : ℕ) : Finset (List ℕ) :=
  (tuples n m).filter fun L => gaps s L ∧ L.sum = n

def countParity (n p : ℕ) : ℤ :=
  ∑ m ∈ range (n+1), if m % 2 = p then ((parts 0 n m).card : ℤ) else 0

theorem main : ∀ n : ℕ, coeff n signedGF = countParity n 0 - countParity n 1 := by
  sorry

end
end OMA.S_oeis_a224898_c2
