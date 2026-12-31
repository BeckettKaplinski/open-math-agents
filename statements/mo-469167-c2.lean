-- corrects: mo-469167
import Mathlib

/-!
# 最大基数 cap 的数量
https://mathoverflow.net/questions/469167/how-many-cap-sets-are-there

对任意维数 n，记 N = 3^n，r 为最大 cap 的基数。按点集计数，不按仿射等价类计数。
下界来自平移。上界按顺序选点，已选 k ≥ 1 个点时至多有 N + 1 - 2k
种选择，最后除以 r!。从 k = 2 起，这比只要求各点互异的上界更强。
-/

namespace OMA.S_mo_469167_c2

abbrev Point (n : ℕ) := Fin n → ZMod 3

def IsCap {n : ℕ} (S : Finset (Point n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y

open Classical in
noncomputable def caps (n k : ℕ) : Finset (Finset (Point n)) :=
  (Finset.univ.powersetCard k).filter IsCap

noncomputable def maxSize (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Point n) => IsCap S)).sup Finset.card

theorem main : ∀ n : ℕ,
    let r := maxSize n
    let M := (caps n r).card
    3 ^ n ≤ M ∧
      M * r.factorial ≤ 3 ^ n * ∏ i ∈ Finset.range (r - 1), (3 ^ n - 1 - 2 * i) := by
  sorry

end OMA.S_mo_469167_c2
