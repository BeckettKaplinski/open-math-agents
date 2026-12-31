import OMAReductions.R_oeis_a232269_R1_H2_R1

-- Step oeis-a232269.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a232269.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ n : ℕ, 1000 < n → n ≤ 2000 → ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2)

/-! For each `n = 1001..2000` a kernel check finds `x < 150` with `x < y = 2n + 1 - x` and
`x ^ 3 + y ^ 2` prime. Primality is certified by trial division by 2, 3 and every `d ≡ ±1 (mod 6)`
up to the square root (`noDiv6`), proved sound below through `Nat.minFac`. Every witness value is
below `16 * 10 ^ 6`, and the largest `x` needed is `142`. Example: `n = 1001`, `x = 2`,
`y = 2001`, `2 ^ 3 + 2001 ^ 2 = 4004009`, which is prime. -/

namespace A232269Step

def noDiv6 (v : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt v (d * d) ||
      (!(Nat.beq (v % d) 0) && !(Nat.beq (v % (d + 2)) 0) && noDiv6 v f (d + 6))

lemma noDiv6_spec (v : ℕ) : ∀ (f d : ℕ), noDiv6 v f d = true → d % 6 = 5 →
    ∀ m, d ≤ m → m * m ≤ v → (m % 6 = 1 ∨ m % 6 = 5) → ¬ m ∣ v
  | 0, d, h => by simp [noDiv6] at h
  | f + 1, d, h => by
    intro hd m hdm hmm hm6 hdvd
    have hv0 := Nat.mod_eq_zero_of_dvd hdvd
    simp only [noDiv6, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with hlt | ⟨⟨h1, h2⟩, h3⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · have h1' : v % d ≠ 0 := fun he => by simp [he] at h1
      have h2' : v % (d + 2) ≠ 0 := fun he => by simp [he] at h2
      by_cases hm : m < d + 6
      · have : m = d ∨ m = d + 2 := by omega
        rcases this with rfl | rfl
        · exact h1' hv0
        · exact h2' hv0
      · exact noDiv6_spec v f (d + 6) h3 (by omega) m (by omega) hmm hm6 hdvd

def isPr (v : ℕ) : Bool :=
  Nat.blt 4 v && !(Nat.beq (v % 2) 0) && !(Nat.beq (v % 3) 0) && noDiv6 v 700 5

lemma isPr_prime {v : ℕ} (h : isPr v = true) : v.Prime := by
  simp only [isPr, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨⟨⟨h4, h2⟩, h3⟩, hnd⟩ := h
  have h2' : v % 2 ≠ 0 := fun he => by simp [he] at h2
  have h3' : v % 3 ≠ 0 := fun he => by simp [he] at h3
  by_contra hnp
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd v
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hne2 : v.minFac ≠ 2 := fun he => h2' (Nat.mod_eq_zero_of_dvd (he ▸ hdvd))
  have hne3 : v.minFac ≠ 3 := fun he => h3' (Nat.mod_eq_zero_of_dvd (he ▸ hdvd))
  have hodd : v.minFac % 2 = 1 := (hp.eq_two_or_odd).resolve_left hne2
  have hm3 : v.minFac % 3 ≠ 0 := by
    intro h0
    have h3d : 3 ∣ v.minFac := Nat.dvd_of_mod_eq_zero h0
    exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3d).symm
  have hge : 5 ≤ v.minFac := by
    have := hp.two_le
    omega
  exact noDiv6_spec v 700 5 hnd rfl v.minFac hge (by nlinarith) (by omega) hdvd

def chk : Bool :=
  (List.range' 1001 1000).all fun n =>
    (List.range 150).any fun x =>
      Nat.blt 0 x && Nat.blt x (2 * n + 1 - x) && isPr (x ^ 3 + (2 * n + 1 - x) ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_true : chk = true := by decide +kernel

lemma main_n (n : ℕ) (hlo : 1000 < n) (hhi : n ≤ 2000) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2) := by
  have hc := List.all_eq_true.mp chk_true n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  obtain ⟨x, -, hx⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Nat.blt_eq] at hx
  obtain ⟨⟨hx0, hxy⟩, hp⟩ := hx
  exact ⟨x, 2 * n + 1 - x, hx0, hxy, by omega, isPr_prime hp⟩

end A232269Step

theorem OMA.solution : OMA.R_oeis_a232269_R1_H2_R1.H1 :=
  fun n hlo hhi => A232269Step.main_n n hlo hhi
