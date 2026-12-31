import OMAReductions.R_oeis_a237595_R1_H3_R1_H2_R1

namespace OMA_P2_a237595

private def piPacked : ℕ :=
  0x9d9d9d9d9d9d9d9c9c9c9c9c9c9c9c9b9b9b9b9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9999999998989797979796969696969696969696969696969595959594949393939392929292929292929292929292929191919191919191919190908f8f8f8f8e8e8d8d8d8d8d8d8d8d8d8d8c8c8b8b8b8b8b8b8b8b8b8b8b8b8a8a8a8a8a8a8a8a8a8a89898989898989898989898989898888888887878787878787878686868685858585858584848484848484848383838382828282828281818181818180808080808080807f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7c7c7c7c7c7c7c7c7b7b7b7b7b7b7a7a7a7a7979797979797979797979797878777777777777767676767676757575757474737373737373737373737272727272727272727272727171707070706f6f6f6f6f6f6e6e6e6e6e6e6d6d6c6c6c6c6c6c6b6b6b6b6b6b6a6a6a6a6a6a6a6a6a6a69696969696968686767676767676666666666666565656565656565656564646464646463636363636363636363636363636363636362626161616161616161616161616060606060605f5f5f5f5e5e5e5e5e5e5e5e5d5d5d5d5c5c5c5c5c5c5c5c5b5b5b5b5b5b5b5b5b5b5b5b5a5a5a5a5959585858585757575757575757565656565656555555555454545454545353525252525252525252525151505050505050505050504f4f4f4f4f4f4f4f4e4e4e4e4d4d4d4d4d4d4d4d4c4c4c4c4c4c4b4b4b4b4a4a4a4a4a4a49494949494948484848484848484747474747474646464645454444444444444444444443434343434342424242424242424242424242424141414140403f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3c3c3b3b3b3b3a3a3a3a3a3a3939383838383838373737373737363636363636353535353535353535353434333333333333323232323131303030302f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2d2d2c2c2c2c2b2b2a2a2a2a2a2a2a2a2a2a29292828282828282727272727272626262625252525252524242424242423232222222222222222222221212020202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a0909090909090808080807070606060605050404040403030202010000

private def ksPacked : ℕ :=
  0x51719010102020f03030f01010101010102020303030404040405050505050606060601010101010102020303030401010101010101010101020203030304040404050505050506060606060607070707070701010101010101010101010102020303030404040405050505050606060606060707070707070708080808080808080909090909090909090a0a010102020a03030a0b04040b0b0b05050b0b0b0c06060c0c0c0c0c07070c010102020d03030d0d04040d0d0d05050e0e0e0e06060e0e0101010101010101020203030304040404050505050506060606060607070707070707080101010101010202030303040404010101010101020203030304040404050505050506060101010101010202030303040404040505050505060606060606090707070707070a

private def piAt (m : ℕ) : ℕ := (piPacked >>> (8 * m)) &&& 255

private def kAt (i : ℕ) : ℕ := (ksPacked >>> (8 * i)) &&& 255

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

private def piStepCheck (m : ℕ) : Bool :=
  if m < 925 then
    decide (piAt (m + 1) = piAt m + if (m + 1).Prime then 1 else 0)
  else true

private theorem piStepCheck_ok : allRange piStepCheck 10 0 = true := by
  decide +kernel

private theorem primeCounting_eq_piAt :
    ∀ m : ℕ, m ≤ 925 → Nat.primeCounting m = piAt m := by
  intro m
  induction m with
  | zero =>
    intro _
    decide
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := allRange_spec piStepCheck 10 0 m (by omega) (by omega) piStepCheck_ok
    simp only [piStepCheck, show m < 925 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) = _
    rw [hprev, hstep]

private def kCheck (i : ℕ) : Bool :=
  if i < 301 then
    let n := 302 + i
    let k := kAt i
    let arg := n + k * (k + 1) / 2
    decide (0 < k ∧ 2 * k ≤ n + 1 ∧ arg ≤ 925 ∧ (piAt arg).Prime)
  else true

private theorem kCheck_ok : allRange kCheck 9 0 = true := by
  decide +kernel

end OMA_P2_a237595

open OMA_P2_a237595 in
theorem OMA.solution : OMA.R_oeis_a237595_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hok := allRange_spec kCheck 9 0 (n - 302) (by omega) (by omega) kCheck_ok
  simp only [kCheck, show n - 302 < 301 by omega, ↓reduceIte, decide_eq_true_eq] at hok
  have hneq : 302 + (n - 302) = n := by omega
  rw [hneq] at hok
  obtain ⟨hkpos, hkle, hargle, hp⟩ := hok
  refine ⟨kAt (n - 302), hkpos, hkle, ?_⟩
  rw [primeCounting_eq_piAt _ hargle]
  exact hp
