import OMAStatements.S_oeis_a073610_c2

open OMA.S_oeis_a073610_c2

private theorem positive_count (m : ℕ) :
    a m > 0 ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  unfold a
  rw [gt_iff_lt, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨p, m - p, hp.2.1, hp.2.2, by omega⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    have := hq.pos
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, by simpa⟩⟩

private theorem odd_count (k : ℕ) :
    a (2 * k + 1) = if Nat.Prime (2 * k - 1) then 2 else 0 := by
  have classify (p : ℕ) :
      p ∈ ((Finset.range (2 * k + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (2 * k + 1 - p))) ↔
      Nat.Prime (2 * k - 1) ∧ (p = 2 ∨ p = 2 * k - 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp, hq⟩
      have hd : p = 2 ∨ 2 * k + 1 - p = 2 := by
        have := hp.eq_two_or_odd
        have h := hq.eq_two_or_odd
        omega
      rcases hd with h | h
      · exact ⟨by rwa [show 2 * k - 1 = 2 * k + 1 - p by omega], Or.inl h⟩
      · exact ⟨by rwa [show 2 * k - 1 = p by omega], Or.inr (by omega)⟩
    · rintro ⟨h, hp⟩
      have := h.two_le
      rcases hp with rfl | rfl
      · exact ⟨by omega, Nat.prime_two, by rwa [show 2 * k + 1 - 2 = 2 * k - 1 by omega]⟩
      · exact ⟨by omega, h, by rw [show 2 * k + 1 - (2 * k - 1) = 2 by omega]; exact Nat.prime_two⟩
  unfold a
  split_ifs with h
  · have := h.two_le
    have hn : 2 ≠ 2 * k - 1 := by omega
    have he : ((Finset.range (2 * k + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (2 * k + 1 - p))) = {2, 2 * k - 1} := by
      ext p
      rw [classify]
      simp [h]
    rw [he, Finset.card_pair hn]
  · apply Finset.card_eq_zero.mpr
    ext p
    rw [classify]
    simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a073610_c2.main := by
  refine ⟨odd_count, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h n hn
    exact (positive_count _).mpr (h _ (by omega) ⟨n, by omega⟩)
  · rintro h m hm ⟨n, rfl⟩
    rw [← two_mul]
    exact (positive_count _).mp (h n (by omega))
  · intro h n
    obtain ⟨p, hp, h₁, h₂⟩ := h n
    exact ⟨p + 2, by omega, h₂, (positive_count _).mpr ⟨p, 2, h₁, Nat.prime_two, rfl⟩⟩
  · intro h n
    obtain ⟨p, hp, h₁, ha⟩ := h (n + 2)
    have ho := h₁.eq_two_or_odd
    have he : p = 2 * (p / 2) + 1 := by omega
    rw [he, odd_count] at ha
    split_ifs at ha with hq
    · exact ⟨2 * (p / 2) - 1, by omega, hq, by
        rw [show 2 * (p / 2) - 1 + 2 = p by omega]
        exact h₁⟩
    · omega
