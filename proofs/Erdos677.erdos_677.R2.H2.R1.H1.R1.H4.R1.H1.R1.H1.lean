import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

private def checkPair (k d : ℕ) : Bool :=
  let m := 12 * (k + 7) + 3
  let n := m - (d + 5)
  decide (3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
    4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)))

private lemma checkPair_true :
    ∀ k : Fin 18, ∀ d : Fin 20, checkPair k.val d.val = true := by
  decide

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro m n hm300 hn82 hnm hn4 hn3 hm4 hm3 heq
  have hm12 : m % 12 = 3 := by omega
  have hm_ge : 87 ≤ m := by omega
  have hk_lt : (m - 3) / 12 - 7 < 18 := by omega
  have hm_eq : m = 12 * (((m - 3) / 12 - 7) + 7) + 3 := by omega
  by_cases hgap : m - n < 25
  · have hd_lt : m - n - 5 < 20 := by omega
    have h := checkPair_true ⟨(m - 3) / 12 - 7, hk_lt⟩ ⟨m - n - 5, hd_lt⟩
    simp only [checkPair, decide_eq_true_eq] at h
    have hn_eq : m - ((m - n - 5) + 5) = n := by omega
    rw [← hm_eq, hn_eq] at h
    exact h heq
  · -- When n ≤ m - 25 and m ≤ 300, 4 * (n+5)^5 < 3 * (m+1)^5
    have hle : n + 5 ≤ m - 20 := by omega
    have h1 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) ≤ (m - 20) ^ 5 := by
      have : (n + 1) ≤ m - 20 := by omega
      have : (n + 2) ≤ m - 20 := by omega
      have : (n + 3) ≤ m - 20 := by omega
      have : (n + 4) ≤ m - 20 := by omega
      calc (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)
          ≤ (m - 20) * (m - 20) * (m - 20) * (m - 20) * (m - 20) := by gcongr
        _ = (m - 20) ^ 5 := by ring
    have h2 : (m + 1) ^ 5 ≤ (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := by
      calc (m + 1) ^ 5
          = (m + 1) * (m + 1) * (m + 1) * (m + 1) * (m + 1) := by ring
        _ ≤ (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := by gcongr <;> omega
    -- 4 * (m - 20)^5 < 3 * (m + 1)^5 for 87 ≤ m ≤ 300:
    -- since 100 * (m - 20) ≤ 94 * (m + 1) (as 6*m ≤ 2094) and 4 * 94^5 < 3 * 100^5!
    have hlin : 100 * (m - 20) ≤ 94 * (m + 1) := by omega
    have hpow : (100 * (m - 20)) ^ 5 ≤ (94 * (m + 1)) ^ 5 := Nat.pow_le_pow_left hlin 5
    have hnum : 4 * 94 ^ 5 < 3 * 100 ^ 5 := by decide
    have hstrict : 4 * (m - 20) ^ 5 < 3 * (m + 1) ^ 5 := by
      have hm1_pos : 0 < (m + 1) ^ 5 := by positivity
      have hmul : 4 * 100 ^ 5 * (m - 20) ^ 5 ≤ 4 * 94 ^ 5 * (m + 1) ^ 5 := by
        calc 4 * 100 ^ 5 * (m - 20) ^ 5
            = 4 * (100 * (m - 20)) ^ 5 := by ring
          _ ≤ 4 * (94 * (m + 1)) ^ 5 := Nat.mul_le_mul_left 4 hpow
          _ = 4 * 94 ^ 5 * (m + 1) ^ 5 := by ring
      have hlt : 4 * 94 ^ 5 * (m + 1) ^ 5 < 3 * 100 ^ 5 * (m + 1) ^ 5 :=
        Nat.mul_lt_mul_of_pos_right hnum hm1_pos
      have hcomb : 100 ^ 5 * (4 * (m - 20) ^ 5) < 100 ^ 5 * (3 * (m + 1) ^ 5) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left hcomb
    omega
