import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1
import Mathlib
-- Step Erdos853.erdos_853.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos853.erdos_853.parts.i.R1.H2.R1
-- Credit: @ehsanmok

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



def W : List ℕ := [404597, 212701, 188029, 542603, 265621, 461717, 155921, 544279, 404851, 927869, 1100977,
  360653, 604073, 396733, 1444309, 1388483, 1098847]

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1 := fun k h1 h2 => by
  obtain ⟨a, b, e, c⟩ := ((by decide +kernel : ∀ k ≤ 53, k < 37 ∨ (pr (W.getD (k - 37) 0) = true ∧
    pr (W.getD (k - 37) 0 + 2 * k) = true ∧ 1200 < W.getD (k - 37) 0 ∧ ∀ j < 2 * k, 0 < j →
      (W.getD (k - 37) 0 + j).gcd (Nat.factorial 1200) ≠ 1)) k h2).resolve_left (by omega)
  refine ⟨_, pr_prime _ a, pr_prime _ b, fun m h3 h4 hm => ?_⟩
  have g := c (m - W.getD (k - 37) 0) (by omega) (by omega)
  rw [Nat.add_sub_cancel' h3.le] at g
  exact g (hm.coprime_iff_not_dvd.2 fun h => by have := hm.dvd_factorial.1 h; omega)
