import OMAReductions.R_oeis_a235703_R1

-- Source: https://oeis.org/A235703, conjecture and examples by Zhi-Wei Sun.
-- Statement: @JeremyDevs. Parity split: @adavidzh, #421700.
-- Credit: @ckpxgfnksd-max

namespace OMA.R_oeis_a235703_R1_H1_R1

open OMA.S_oeis_a235703

private lemma bounded (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨p, q⟩ h
  change P n p q at h
  have eq : p + q = n := h.1
  exact ⟨show p ≤ n by omega, show q ≤ n by omega⟩

private lemma two {n p q r s : ℕ} (a₁ : P n p q) (a₂ : P n r s) (h : p < r) :
    1 < a n := by
  apply (Set.one_lt_ncard (bounded n)).mpr
  refine ⟨(p, q), a₁, (r, s), a₂, ?_⟩
  exact fun e => h.ne (congrArg (fun z : ℕ × ℕ => z.1) e)

private lemma withTwo {n : ℕ} (hn : 2 ≤ n) (ht : T (n - 2)) : P n 2 (n - 2) := by
  refine ⟨by omega, Nat.prime_two, ?_, ht⟩
  have e : pr 2 = 3 := Nat.nth_prime_one_eq_three
  rw [e]
  decide

/-- A prime together with its rank certifies the noncomputable index lookup. -/
private lemma rank (k u : ℕ) (hu : u.Prime) (he : Nat.count Nat.Prime u = k - 1) :
    pr k = u := by
  unfold pr
  rw [← he]
  exact Nat.nth_count (p := Nat.Prime) hu

private lemma witness (n p q u v : ℕ)
    (h : p + q = n ∧ p.Prime ∧ u.Prime ∧ Nat.count Nat.Prime u = p - 1 ∧
      (u - p + 1).Prime ∧ 0 < q ∧ v.Prime ∧ Nat.count Nat.Prime v = q - 1 ∧
      (q * (q + 1) - v).Prime) : P n p q := by
  obtain ⟨eq, hp, hu, eu, first, hq, hv, ev, second⟩ := h
  refine ⟨eq, hp, ?_, hq, ?_⟩
  · rw [rank p u hu eu]
    exact first
  · rw [rank q v hv ev]
    exact second

set_option maxHeartbeats 1600000 in
private lemma small (n : ℕ) (he : n % 2 = 0) (lo : 4 < n) (hi : n < 30) :
    1 < a n := by
  have cases' : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (witness 6 2 4 3 7 (by decide +kernel))
      (witness 6 3 3 5 5 (by decide +kernel)) (by decide)
  · exact two (witness 8 2 6 3 13 (by decide +kernel))
      (witness 8 3 5 5 11 (by decide +kernel)) (by decide)
  · exact two (witness 10 2 8 3 19 (by decide +kernel))
      (witness 10 5 5 11 11 (by decide +kernel)) (by decide)
  · exact two (witness 12 3 9 5 23 (by decide +kernel))
      (witness 12 7 5 17 11 (by decide +kernel)) (by decide)
  · exact two (witness 14 3 11 5 31 (by decide +kernel))
      (witness 14 5 9 11 23 (by decide +kernel)) (by decide)
  · exact two (witness 16 2 14 3 43 (by decide +kernel))
      (witness 16 5 11 11 31 (by decide +kernel)) (by decide)
  · exact two (witness 18 3 15 5 47 (by decide +kernel))
      (witness 18 7 11 17 31 (by decide +kernel)) (by decide)
  · exact two (witness 20 2 18 3 61 (by decide +kernel))
      (witness 20 5 15 11 47 (by decide +kernel)) (by decide)
  · exact two (witness 22 2 20 3 71 (by decide +kernel))
      (witness 22 3 19 5 67 (by decide +kernel)) (by decide)
  · exact two (witness 24 3 21 5 73 (by decide +kernel))
      (witness 24 5 19 11 67 (by decide +kernel)) (by decide)
  · exact two (witness 26 5 21 11 73 (by decide +kernel))
      (witness 26 7 19 17 67 (by decide +kernel)) (by decide)
  · exact two (witness 28 2 26 3 101 (by decide +kernel))
      (witness 28 7 21 17 73 (by decide +kernel)) (by decide)

/-- If 2 is available, one further first summand suffices. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 30 < n → T (n - 2) →
    ∃ p : ℕ, 2 < p ∧ P n p (n - p)

/-- Otherwise seek two ordered, distinct first summands greater than 2. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 30 < n → ¬ T (n - 2) →
    ∃ p r : ℕ, 2 < p ∧ p < r ∧ P n p (n - p) ∧ P n r (n - r)

theorem main : H1 → H2 → OMA.R_oeis_a235703_R1.H1 := by
  intro single double n he hn
  by_cases h₂ : n = 2
  · subst n
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨⟨p, q⟩, hpq⟩ := (Set.ncard_pos (bounded 2)).mp (show 0 < a 2 by omega)
    change P 2 p q at hpq
    have := hpq.2.1.two_le
    have hq := hpq.2.2.2.1
    have eq := hpq.1
    omega
  by_cases h₄ : n = 4
  · subst n
    exact ⟨fun _ => (Set.ncard_pos (bounded 4)).mpr
      ⟨(2, 2), witness 4 2 2 3 3 (by decide +kernel)⟩, by simp⟩
  by_cases h₃₀ : n = 30
  · subst n
    exact ⟨fun _ => (Set.ncard_pos (bounded 30)).mpr
      ⟨(3, 27), witness 30 3 27 5 103 (by decide +kernel)⟩, by simp⟩
  have many : 1 < a n := by
    by_cases h : n < 30
    · exact small n he (by omega) h
    by_cases ht : T (n - 2)
    · obtain ⟨p, hp, ha⟩ := single n he (by omega) ht
      exact two (withTwo (by omega) ht) ha hp
    · obtain ⟨p, r, _, hpr, ha, hb⟩ := double n he (by omega) ht
      exact two ha hb hpr
  exact ⟨fun _ => by omega, fun h => by omega⟩

end OMA.R_oeis_a235703_R1_H1_R1
