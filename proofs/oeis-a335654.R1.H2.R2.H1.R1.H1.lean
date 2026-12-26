import OMAReductions.R_oeis_a335654_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio

/-
A335654: two distinct prime witnesses above 3 force the
ambient divisor set to be that of 210. There the second
quadruple cannot exist, even without restrictions on z.
-/
namespace DivisorFrame

private theorem narrow {m p q : ℕ} (hi : m ≤ 300) (pos : 0 < m)
    (two : 2 ∣ m) (three : 3 ∣ m) (hp : p.Prime) (hq : q.Prime)
    (a : 3 < p) (b : 3 < q) (ne : q ≠ p) (u : p ∣ m) (v : q ∣ m) : m = 210 := by
  have ph : 5 ≤ p := by
    have : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have qh : 5 ≤ q := by
    have : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
    omega
  have six : 6 ∣ m := by omega
  have cop {x : ℕ} (h : x.Prime) (l : 5 ≤ x) : Nat.Coprime 6 x :=
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two h).mpr (by omega))
      ((Nat.coprime_primes Nat.prime_three h).mpr (by omega))
  have dv := ((cop hq qh).mul_left ((Nat.coprime_primes hp hq).mpr ne.symm)).mul_dvd_of_dvd_of_dvd
    ((cop hp ph).mul_dvd_of_dvd_of_dvd six u) v
  have lim := (Nat.le_of_dvd pos dv).trans hi
  have small : p ≤ 10 ∧ q ≤ 10 := by
    constructor
    · have : 6*p*5 ≤ 6*p*q := by gcongr
      omega
    · have : 6*5*q ≤ 6*p*q := by gcongr
      omega
  have cases {x : ℕ} (h : x.Prime) (l : 5 ≤ x) (t : x ≤ 10) : x = 5 ∨ x = 7 := by
    interval_cases x <;> first | omega | exfalso; revert h; decide
  rcases cases hp ph small.1 with rfl|rfl <;>
    rcases cases hq qh small.2 with rfl|rfl <;> norm_num at dv <;> omega

private theorem missing : ∀ x ∈ Nat.divisors 210, ∀ y ∈ Nat.divisors 210,
    ∀ z ∈ Nat.divisors 210, x < y → 2 ∣ x → 2 ∣ y → z^2 ≠ 1^2+x^2+y^2 := by
  decide +kernel

end DivisorFrame

theorem OMA.solution : OMA.R_oeis_a335654_R1_H2_R2_H1_R1.H1 := by
  rintro m w z p q hi pos three _ hw _ _ hp a dp _ _ hz _ hq b dq ne
    ⟨x,y,_,xy,tx,ty,dx,dy,e⟩
  have := DivisorFrame.narrow hi pos (tx.trans dx) three hp hq a b ne (dp.trans hw) (dq.trans hz)
  subst m
  exact (DivisorFrame.missing x (Nat.mem_divisors.mpr ⟨dx, by decide⟩) y
    (Nat.mem_divisors.mpr ⟨dy, by decide⟩) z (Nat.mem_divisors.mpr ⟨hz, by decide⟩)
    xy tx ty e).elim
