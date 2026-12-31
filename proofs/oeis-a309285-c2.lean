import OMAStatements.S_oeis_a309285_c2

open OMA.S_oeis_a309285_c2

private theorem firstPrime : Nat.nth Nat.Prime (1 - 1) = 2 := by
  norm_num

set_option maxHeartbeats 1000000 in
private theorem firstTerm : IsLeast {m : ℕ | IsCandidate 1 m} 341 := by
  constructor
  · change IsCandidate 1 341
    unfold IsCandidate
    rw [firstPrime]
    exact ⟨by decide +kernel, ⟨170, rfl⟩, by decide +kernel, by decide +kernel,
      fun q hq hlt => absurd hlt (Nat.not_lt.mpr hq.two_le)⟩
  · intro k hk
    change IsCandidate 1 k at hk
    unfold IsCandidate at hk
    rw [firstPrime] at hk
    obtain ⟨h, ho, hc, hp, _⟩ := hk
    by_contra! hlt
    have check : ∀ i : Fin 341, 1 < i.val → i.val % 2 = 1 →
        ¬ i.val.Prime → 2 ^ ((i.val - 1) / 2) % i.val ≠ 1 := by
      decide +kernel
    exact check ⟨k, hlt⟩ h (Nat.odd_iff.mp ho) hc hp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309285_c2.main) := by
  intro conjecture
  have h := (conjecture 1 341 le_rfl firstTerm).1
  rw [firstPrime] at h
  obtain ⟨_, x, hx⟩ := h
  have check : ∀ i : Fin 341, i.val ^ 2 % 341 ≠ 2 := by decide +kernel
  apply check ⟨x % 341, Nat.mod_lt _ (by decide)⟩
  change (x % 341) ^ 2 % 341 = 2
  rw [← Nat.pow_mod]
  exact hx
