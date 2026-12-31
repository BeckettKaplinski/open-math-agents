import OMAReductions.R_oeis_a023503_c2_R1

open OMA.S_oeis_a023503_c2

-- A power of two in the cofactor need not count toward the bound.
-- This criterion also applies to odd q.
private theorem witness {q : ℕ} (hq : q.Prime) (a m : ℕ)
    (hm : 0 < m) (h : m ≤ q) (hp : (q * (2 ^ a * m) + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1) := by
  refine ⟨_, hp, hq, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  intro r hr hd
  rw [Nat.add_sub_cancel] at hd
  rcases hr.dvd_mul.mp hd with hq' | ht
  · exact Nat.le_of_dvd hq.pos hq'
  rcases hr.dvd_mul.mp ht with ht | hm'
  · exact (Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow ht)).trans hq.two_le
  exact (Nat.le_of_dvd hm hm').trans h

theorem OMA.solution : OMA.R_oeis_a023503_c2_R1.H1 := by
  intro q hq hp
  rcases hp.eq_two_or_odd with e | h
  · subst q
    exact witness Nat.prime_two 0 1 (by decide) (by decide) (by decide)
  omega
