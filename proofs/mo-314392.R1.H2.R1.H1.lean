import OMAReductions.R_mo_314392_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_mo_314392_R1_H2_R1.H1 := by
  intro k hk0 c m hm hloc
  subst hk0
  have hcop : Nat.Coprime (c 0) (m 0) := by
    by_contra hnc
    let q : ℕ := (Nat.gcd (c 0) (m 0)).minFac
    have hqp : q.Prime := Nat.minFac_prime hnc
    have hqc : q ∣ c 0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hqm : q ∣ m 0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨u, v, huv⟩ := hloc q hqp
    exact huv 0 (dvd_add hqc (dvd_mul_of_dvd_left hqm _))
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (c 0 + m 0) hm0 hcop
  have hdvd : m 0 ∣ p - c 0 := by
    rw [← Nat.modEq_iff_dvd' (by omega)]
    exact hmod.symm
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, 0, fun j => ?_⟩
  rw [Fin.eq_zero j]
  simp only [Fin.val_zero, zero_mul, add_zero]
  have heq : c 0 + m 0 * u = p := by omega
  rwa [heq]
