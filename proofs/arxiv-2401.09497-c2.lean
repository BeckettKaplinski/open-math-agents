import OMAStatements.S_arxiv_2401_09497_c2

open OMA.S_arxiv_2401_09497_c2

private def candidate (i : Fin 22) : ℕ :=
  ![1, 2, 21, 20, 19, 18, 17, 8, 15, 14, 11, 12, 13, 10, 9, 16, 7, 6, 5, 4, 3, 22] i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem candidate_wcs : IsWCS 22 candidate := by
  have hpos : ∀ i : Fin 22, 1 ≤ candidate i ∧ candidate i ≤ 22 := by
    decide
  have hinj : ∀ i j : Fin 22, candidate i = candidate j → i = j := by
    decide
  have hbounded : ∀ (i j : Fin 22) (m : Fin 23),
      m.val ∣ candidate i →
      (m.val : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ) →
      m.val ∣ candidate j := by
    decide
  refine ⟨⟨fun _ _ h => hinj _ _ h, hpos⟩, ?_⟩
  intro i j m hm hd
  have hle := Nat.le_of_dvd (hpos i).1 hm
  exact hbounded i j ⟨m, by have := (hpos i).2; omega⟩ hm hd

private def pairAllowed (s : Fin 22 → ℕ) : Prop :=
  ¬ (s 1 = 2 ∧ s 20 = 3) ∧ ¬ (s 20 = 2 ∧ s 1 = 3)

private theorem prime_power_values {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    (hpc : p ^ c ≤ 22) (hk : 22 < p ^ c + p ^ (c - 1)) :
    (p ^ c ≠ 2 ∧ p ^ c ≠ 3) ∧ (p ^ (c - 1) ≠ 2 ∧ p ^ (c - 1) ≠ 3) := by
  have hp2 := hp.two_le
  have hp22 : p ≤ 22 := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ c := pow_le_pow_right₀ (by omega) hc
      _ ≤ 22 := hpc
  have hc5 : c < 5 := by
    by_contra! hge
    have hlow : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp2 5
    have hhigh : p ^ 5 ≤ p ^ c := pow_le_pow_right₀ (by omega) hge
    norm_num at hlow
    omega
  have hfinite : ∀ (p : Fin 23) (c : Fin 5), p.val.Prime → 1 ≤ c.val →
      p.val ^ c.val ≤ 22 → 22 < p.val ^ c.val + p.val ^ (c.val - 1) →
      (p.val ^ c.val ≠ 2 ∧ p.val ^ c.val ≠ 3) ∧
        (p.val ^ (c.val - 1) ≠ 2 ∧ p.val ^ (c.val - 1) ≠ 3) := by
    decide
  exact hfinite ⟨p, by omega⟩ ⟨c, hc5⟩ hp hc hpc hk

private theorem derivable_pair {s : Fin 22 → ℕ} (h : Derivable 22 s) : pairAllowed s := by
  induction h with
  | start s hs =>
    unfold pairAllowed
    rcases hs with h | h | h | h
    · have h1 := h (1 : Fin 22)
      have h20 := h (20 : Fin 22)
      change s 1 = 2 at h1
      change s 20 = 21 at h20
      simp [h1, h20]
    · have h1 := h.2 (1 : Fin 22)
      have h20 := h.2 (20 : Fin 22)
      change s 1 = 3 at h1
      change s 20 = 22 at h20
      simp [h1, h20]
    · obtain ⟨p, _, _, hp, hs⟩ := h
      have hp' : p = 11 := by omega
      subst p
      have h1 := hs (1 : Fin 22)
      have h20 := hs (20 : Fin 22)
      change s 1 = 22 at h1
      change s 20 = 21 at h20
      simp [h1, h20]
    · obtain ⟨p, _, _, _, hp, _⟩ := h
      omega
  | step s t _ hr ih =>
    rcases hr with h | h | h
    · obtain ⟨q, hp, _, hlo, hhi, _, _, ht⟩ := h
      have h21 : 21 ≠ q := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 21) hp
      have h1 : t 1 = s 1 := by
        have he := ht (1 : Fin 22)
        change t 1 = (if 4 = q then q + 2 else if 2 = q then q else s 1) at he
        simpa [show 4 ≠ q by omega, show 2 ≠ q by omega] using he
      have h20 : t 20 = s 20 := by
        have he := ht (20 : Fin 22)
        change t 20 = (if 23 = q then q + 2 else if 21 = q then q else s 20) at he
        simpa [show 23 ≠ q by omega, h21] using he
      simpa [pairAllowed, h1, h20] using ih
    · obtain ⟨p, c, hp, hc, hpc, hk, ht⟩ := h
      obtain ⟨⟨hi2, hi3⟩, ⟨lo2, lo3⟩⟩ := prime_power_values hp hc hpc hk
      have h2 (i : Fin 22) : t i = 2 ↔ s i = 2 := by
        rw [ht i]
        split
        · rename_i he
          simp [he, hi2, lo2]
        · split
          · rename_i he
            simp [he, hi2, lo2]
          · rfl
      have h3 (i : Fin 22) : t i = 3 ↔ s i = 3 := by
        rw [ht i]
        split
        · rename_i he
          simp [he, hi3, lo3]
        · split
          · rename_i he
            simp [he, hi3, lo3]
          · rfl
      simpa [pairAllowed, h2, h3] using ih
    · have h1 : t 1 = s 20 := h 1
      have h20 : t 20 = s 1 := h 20
      simpa [pairAllowed, h1, h20, and_comm] using ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_09497_c2.main) := by
  intro h
  have hp := derivable_pair (h 22 candidate candidate_wcs)
  exact hp.1 ⟨by decide, by decide⟩
