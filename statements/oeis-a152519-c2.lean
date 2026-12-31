-- corrects: oeis-a152519
import Mathlib

namespace OMA.S_oeis_a152519_c2

/-!
OEIS A152519 与 A064413。采用 Haver 和 Graham 的从零计数的递归定义。
候选必须为正、尚未出现且与前项有公共素因子。前项的大倍数保证候选存在。
ekg 将下标转换为从 1 开始。这里只陈述三条直线的有限性，不断言已知表完整。
来源 https://doi.org/10.5281/zenodo.23493113 与 https://doi.org/10.5281/zenodo.23129632
-/

def SharedPrime (x y : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q ∣ y

def NextCandidate {n : ℕ} (f : Fin n → ℕ) (b m : ℕ) : Prop :=
  0 < m ∧ (∀ i, f i ≠ m) ∧ SharedPrime b m

noncomputable def chooseNext {n : ℕ} (f : Fin n → ℕ) (b : ℕ) : ℕ :=
  sInf {m : ℕ | NextCandidate f b m}

noncomputable def actualA (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else
  chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1))
termination_by n
decreasing_by all_goals omega

noncomputable def ekg (k : ℕ) : ℕ := actualA (k - 1)

theorem main : {k : ℕ | 1 ≤ k ∧ (ekg k = k ∨ 2 * ekg k = 3 * k ∨ 2 * ekg k = k)}.Finite := by
  sorry

end OMA.S_oeis_a152519_c2
