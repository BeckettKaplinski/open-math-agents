import OMAReductions.R_oeis_a361460_R2_H2_R1
import Mathlib

/-!
Threshold split of `oeis-a361460.R2.H2.R1.H2` at `p = 600`.

`H1` is the finite range `p ≤ 600`, proved below as `H1_holds` with the least prime
`q ≡ -1 (mod p)` above `p ^ 3` for every prime `3 ≤ p ≤ 600`. `H2` is the open range `p > 600`.
-/

namespace OMA.R_oeis_a361460_R2_H2_R1_H2_R1

private theorem blk_3 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 52) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨349, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨24533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨30689, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨51059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨69371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨79549, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨103963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_53 (p : ℕ) (hlo : 53 ≤ p) (hhi : p ≤ 102) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact ⟨149459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨206027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨227407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨301901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨358691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨389089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨493433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨572699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨705769, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨913739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1031411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem blk_103 (p : ℕ) (hlo : 103 ≤ p) (hhi : p ≤ 152) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact ⟨1092829, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1225577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1295137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1443461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2048509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2251103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2572859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2685757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3314951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3443101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem blk_153 (p : ℕ) (hlo : 153 ≤ p) (hhi : p ≤ 202) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3871619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4332539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4657963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5179619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5738023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5933903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6968443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7190021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7647539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7880797, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_203 (p : ℕ) (hlo : 203 ≤ p) (hhi : p ≤ 252) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨9396251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11089789, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11698217, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨12011507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨12650501, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13666019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨13997761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨15814003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem blk_253 (p : ℕ) (hlo : 253 ≤ p) (hhi : p ≤ 302) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨16975363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨18199073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19474523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨19905491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨21255317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨22190569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨22665469, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨25156393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_303 (p : ℕ) (hlo : 303 ≤ p) (hhi : p ≤ 352) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨28937819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨30089249, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨30664609, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨31859767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨36268993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨38274437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨41785739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨42512387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_353 (p : ℕ) (hlo : 353 ≤ p) (hhi : p ≤ 402) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact ⟨43990153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨46271509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨49431229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨51896981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨54440317, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨56183801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨58869703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨62580697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨64482403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem blk_403 (p : ℕ) (hlo : 403 ≤ p) (hhi : p ≤ 452) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨68422427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨73568857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨74618881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨80072903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨81187499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨84607591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨86943179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨90523787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_453 (p : ℕ) (hlo : 453 ≤ p) (hhi : p ≤ 502) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨95454503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨97998457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨99274607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨101849897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨109916129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨115513477, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨118375189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨124256987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_503 (p : ℕ) (hlo : 503 ≤ p) (hhi : p ≤ 552) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact ⟨127274089, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨131874773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨141426491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨143061419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨158340961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨163679903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_553 (p : ℕ) (hlo : 553 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨172848239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨178458613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨184222853, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨186182543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨192106379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨202270807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨208536751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨214927189, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem grp_3 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  rcases Nat.lt_or_ge p 53 with g52 | g52
  · exact blk_3 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 103 with g102 | g102
  · exact blk_53 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 153 with g152 | g152
  · exact blk_103 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 203 with g202 | g202
  · exact blk_153 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 253 with g252 | g252
  · exact blk_203 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 303 with g302 | g302
  · exact blk_253 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 353 with g352 | g352
  · exact blk_303 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 403 with g402 | g402
  · exact blk_353 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 453 with g452 | g452
  · exact blk_403 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 503 with g502 | g502
  · exact blk_453 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 553 with g552 | g552
  · exact blk_503 p (by omega) (by omega) hp
  exact blk_553 p (by omega) (by omega) hp

private theorem small (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1 := by
  exact grp_3 p (by omega) (by omega) hp

/-- The finite range `p ≤ 600` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 600 → p.Prime → 3 ≤ p → ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1

/-- The open range `p > 600`. -/
def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 3 ≤ p → ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1

theorem H1_holds : H1 := fun p hle hp h3 => small p h3 hle hp

theorem main : H1 → H2 → OMA.R_oeis_a361460_R2_H2_R1.H2 := by
  intro h1 h2 p hp h3
  by_cases hle : p ≤ 600
  · exact h1 p hle hp h3
  · exact h2 p (by omega) hp h3

end OMA.R_oeis_a361460_R2_H2_R1_H2_R1
