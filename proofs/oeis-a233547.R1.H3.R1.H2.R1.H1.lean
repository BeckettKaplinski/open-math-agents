import OMAReductions.R_oeis_a233547_R1_H3_R1_H2_R1

-- Credit: @vavo

-- Trial division adapted from @jmillertasirio (#380839).
namespace Witness

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else (n % d != 0) && td n f (d + 1)

def pc (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m hdm hm hmm hdvd
    simp only [td] at h
    split_ifs at h with hlt
    · exact lt_irrefl _ (lt_of_lt_of_le hlt ((Nat.mul_le_mul hdm hdm).trans hmm))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmm hdvd

theorem td_complete (n : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d h
    simp only [td]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h0 => h d le_rfl (not_lt.1 hlt) (Nat.dvd_of_mod_eq_zero h0),
        ih (d + 1) (fun m hm => h m (by omega))⟩

theorem pc_iff (n : ℕ) : pc n = true ↔ Nat.Prime n := by
  unfold pc
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hle := Nat.minFac_le (by omega : 0 < n)
    rw [pow_two] at hsq
    exact td_sound n n 2 ht n.minFac hmf.two_le (by omega) hsq (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, td_complete n n 2 (fun m hm hmm hdvd => ?_)⟩
    rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl
    · omega
    · have := hp.two_le
      nlinarith


def tot (n : ℕ) := ((List.range n).filter fun i => n.gcd i == 1).length

theorem tot_eq (n : ℕ) : tot n = n.totient := by
  have h : ((List.range n).filter fun i => n.gcd i == 1).Perm
      ((Finset.range n).filter fun i => n.Coprime i).toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (Finset.nodup_toList _)]
    intro d
    simp [Nat.Coprime]
  simpa only [tot, Finset.length_toList, Nat.totient_eq_card_coprime] using h.length_eq

def W : Array ℕ := #[1, 2, 7, 3, 4, 3, 4, 3, 4, 3, 4, 7, 6, 9, 11, 13, 14, 1, 2, 11, 1, 2, 18, 5, 3, 4, 7, 6, 3, 4, 3, 4, 19, 3, 4, 12, 6, 18, 1, 2, 27, 5, 11, 11, 8, 43, 10, 3, 3, 4, 6, 6, 1, 2, 14, 20, 60, 1, 2, 3, 4, 5, 6, 3, 1, 2, 6, 7, 12, 3, 3, 4, 6, 6, 11, 9, 1, 2, 5, 9, 1, 1, 1, 1, 2, 11, 7, 3, 4, 14, 6, 25, 26, 3, 4, 14, 3, 1, 1, 2, 3, 4, 1, 2, 3, 4, 5, 6, 16, 1, 2, 1, 2, 1, 2, 3, 1, 2, 4, 3, 4, 10, 1, 2, 1, 2, 5, 6, 1, 1, 2, 3, 4, 3, 4, 13, 1, 1, 2, 8, 12, 10, 7, 1, 2, 22, 6, 3, 4, 11, 6, 7, 7, 9, 3, 4, 21, 5, 14, 3, 1, 2, 6, 7, 12, 9, 7, 20, 1, 2, 1, 1, 2, 4, 5, 6, 1, 1, 2, 10, 13, 12, 15, 1, 2, 9, 9, 11, 21, 7, 1, 1, 1, 2, 6, 18, 7, 7, 9, 9, 11, 11, 25, 1, 2, 9, 1, 2, 9, 7, 14, 9, 21, 14, 18, 1, 2, 18, 6, 28, 1, 2, 9, 21, 31, 7, 7, 9, 9, 3, 4, 18, 6, 14, 1, 2, 7, 7, 1, 2, 1, 2, 5, 6, 1, 2, 3, 4, 5, 6, 66, 8, 7, 1, 2, 1, 2, 5, 6, 14, 7, 1, 2, 18, 11, 7, 39, 1, 2, 1, 2, 1, 2, 7, 31, 7, 1, 1, 2, 11, 14, 19, 13, 21, 18, 25, 11, 46, 13, 1, 2, 3, 4, 5, 6, 26, 5, 1, 2, 7, 5, 9, 5, 7, 16]

def check : Bool := (List.range 305).all fun j =>
  let n := j+306
  let k := W.getD j 0
  let v := tot k * tot (n-k) - 1
  decide (0 < k) && decide (k < n) && pc v && pc (2*v+1)

set_option maxRecDepth 8192 in
theorem verified : check = true := by decide +kernel

end Witness

open Witness in
theorem OMA.solution : OMA.R_oeis_a233547_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi _
  have h := verified
  unfold check at h
  have t := List.all_eq_true.mp h (n-306) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (show 306 ≤ n by omega), Bool.and_eq_true, decide_eq_true_eq, tot_eq] at t
  obtain ⟨⟨⟨hk, lt⟩, h1⟩, h2⟩ := t
  refine ⟨_, hk, lt, ?_, ?_⟩
  · exact (pc_iff _).mp h1
  · exact (pc_iff _).mp h2
