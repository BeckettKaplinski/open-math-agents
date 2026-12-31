import OMAReductions.R_oeis_a233918_R1_H4_R1_H2_R1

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

def sig (n : ℕ) := ((List.range (n+1)).filter fun i => i ∣ n).sum

theorem sig_eq (n : ℕ) (hn : 0 < n) : sig n = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, ← Finset.sum_toList]
  have h : ((List.range (n+1)).filter fun i => i ∣ n).Perm n.divisors.toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) n.divisors.nodup_toList]
    intro d
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_toList,
      Nat.mem_divisors]
    exact ⟨fun ⟨_, hd⟩ => ⟨hd, hn.ne'⟩, fun ⟨hd, _⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd⟩⟩
  exact h.sum_eq

def W : Array ℕ := #[7, 13, 29, 13, 10, 3, 17, 13, 13, 13, 12, 17, 13, 13, 13, 29, 5, 5, 10, 10, 3, 10, 13, 34, 5, 3, 5, 13, 13, 10, 77, 6, 20, 37, 12, 26, 5, 3, 21, 13, 29, 7, 5, 20, 5, 13, 10, 22, 5, 5, 5, 37, 27, 3, 13, 3, 10, 10, 33, 5, 17, 12, 12, 14, 14, 15, 13, 20, 13, 10, 5, 5, 22, 3, 13, 10, 3, 3, 37, 6, 5, 45, 13, 17, 11, 5, 28, 5, 13, 13, 5, 26, 3, 26, 10, 10, 5, 13, 48, 13, 5, 10, 17, 30, 5, 10, 5, 5, 13, 10, 26, 5, 13, 3, 29, 40, 3, 13, 13, 46, 5, 5, 5, 17, 5, 10, 34, 10, 26, 13, 45, 29, 13, 13, 12, 29, 5, 3, 13, 20, 3, 5, 12, 5, 22, 5, 13, 52, 10, 15, 10, 20, 13, 37, 13, 17, 20, 3, 21, 13, 13, 10, 10, 13, 6, 28, 13, 22, 17, 11, 48, 10, 13, 3, 34, 13, 5, 20, 17, 52, 3, 10, 24, 14, 13, 13, 13, 13, 5, 5, 12, 22, 13, 3, 10, 20, 3, 15, 21, 6, 6, 10, 5, 20, 11, 5, 5, 14, 5, 15, 5, 10, 30, 5, 13, 10, 22, 3, 10, 13, 10, 27, 10, 6, 5, 10, 5, 7, 11, 10, 20, 10, 17, 5, 5, 10, 3, 44, 17, 19, 5, 21, 17, 37, 5, 7, 5, 30, 20, 13, 13, 10, 17, 5, 13, 20, 41, 3, 17, 13, 17, 5, 13, 10, 13, 10, 10, 37, 14, 5, 10, 5, 17, 17, 5, 20, 10, 13, 13, 5, 13, 17, 5, 13, 10, 29, 13, 5, 13, 13, 12, 17, 5, 13, 20, 26, 5, 10, 13, 13, 22, 5, 5, 26, 14, 7, 10, 10]

def check : Bool := (List.range 308).all fun j =>
  let n := j+309
  let k := W.getD j 0
  let v := sig k + tot (n-k)
  decide (0 < k) && decide (k < n) && decide (v % 2 = 0) && pc (v / 2)

set_option maxRecDepth 8192 in
theorem verified : check = true := by decide +kernel

end Witness

open Witness in
theorem OMA.solution : OMA.R_oeis_a233918_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  have h := verified
  unfold check at h
  have t := List.all_eq_true.mp h (n-309) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (show 309 ≤ n by omega), Bool.and_eq_true, decide_eq_true_eq, tot_eq] at t
  obtain ⟨⟨⟨hk, lt⟩, h1⟩, h2⟩ := t
  refine ⟨_, hk, lt, ?_, ?_⟩
  · rw [sig_eq _ hk] at h1
    exact Nat.even_iff.mpr h1
  · rw [sig_eq _ hk] at h2
    exact (pc_iff _).mp h2
