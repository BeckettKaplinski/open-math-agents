import OMAReductions.R_oeis_a306261_R1
import Mathlib

-- Target step: oeis-a306261.R1.H1 (OMA.R_oeis_a306261_R1.H1)

namespace OMA.P_oeis_a306261_R1_H1

/-- If `p + q = 2 * n` with `p`, `q` prime and `q = 2 * k - 1`, then `p` divides
`4 * n ^ 2 - (2 * k - 1) ^ 2 = (2 * n - q) * (2 * n + q)`. -/
theorem key (n k p q : ℕ) (hk : 0 < k) (hp : p.Prime) (hq : q.Prime)
    (hpq : p + q = 2 * n) (hqk : q + 1 = 2 * k) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ, p.Prime ∧
      p ∣ (4 * (n : ℤ) ^ 2 - (2 * (k : ℤ) - 1) ^ 2).natAbs ∧
      ∃ q : ℕ, q.Prime ∧ p + q = 2 * n := by
  refine ⟨k, hk, p, hp, ?_, q, hq, hpq⟩
  have hpq' : (p : ℤ) + (q : ℤ) = 2 * (n : ℤ) := by exact_mod_cast hpq
  have hqk' : (q : ℤ) + 1 = 2 * (k : ℤ) := by exact_mod_cast hqk
  have hdvd : (p : ℤ) ∣ 4 * (n : ℤ) ^ 2 - (2 * (k : ℤ) - 1) ^ 2 := by
    refine ⟨2 * (n : ℤ) + (q : ℤ), ?_⟩
    have e1 : 2 * (k : ℤ) - 1 = (q : ℤ) := by linarith
    have e2 : (p : ℤ) = 2 * (n : ℤ) - (q : ℤ) := by linarith
    rw [e1, e2]
    ring
  exact Int.natCast_dvd.mp hdvd

-- Finite Goldbach check: 297 cases, each closed by trying small odd primes.
set_option maxHeartbeats 4000000 in
theorem goldbach_small (n : ℕ) (h1 : n ≤ 300) (h2 : 4 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ q % 2 = 1 ∧ q ≤ 2 * n ∧ (2 * n - q).Prime := by
  interval_cases n <;>
    first
      | (refine ⟨3, ?_⟩; norm_num; done)
      | (refine ⟨5, ?_⟩; norm_num; done)
      | (refine ⟨7, ?_⟩; norm_num; done)
      | (refine ⟨11, ?_⟩; norm_num; done)
      | (refine ⟨13, ?_⟩; norm_num; done)
      | (refine ⟨17, ?_⟩; norm_num; done)
      | (refine ⟨19, ?_⟩; norm_num; done)
      | (refine ⟨23, ?_⟩; norm_num; done)
      | (refine ⟨29, ?_⟩; norm_num; done)
      | (refine ⟨31, ?_⟩; norm_num; done)
      | (refine ⟨37, ?_⟩; norm_num; done)
      | (refine ⟨41, ?_⟩; norm_num; done)
      | (refine ⟨43, ?_⟩; norm_num; done)
      | (refine ⟨47, ?_⟩; norm_num; done)

end OMA.P_oeis_a306261_R1_H1

open OMA.P_oeis_a306261_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a306261_R1.H1 := by
  unfold OMA.R_oeis_a306261_R1.H1
  intro n h1 h2
  obtain ⟨q, hq, hodd, hle, hp⟩ := goldbach_small n h1 h2
  exact key n ((q + 1) / 2) (2 * n - q) q (by omega) hp hq (by omega) (by omega)
