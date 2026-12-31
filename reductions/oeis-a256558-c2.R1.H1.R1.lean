import OMAReductions.R_oeis_a256558_c2_R1

/-!
# Reduction oeis-a256558-c2.R1.H1.R1

Threshold split of the even half `oeis-a256558-c2.R1.H1`.

Split at `n = 7000`. `H1` is the finite range `1 < n ≤ 7000`, proved below as `H1_holds`:
for each `n` the kernel searches `k < 70` (the largest least witness up to 7000 is 69)
and certifies `n - floor(k(k+1)/4)` prime by trial division by `d < 85`, which decides
primality below `7225 = 85 ^ 2`. `H2` is the open tail `7000 < n`.
-/

namespace OMA.R_oeis_a256558_c2_R1_H1_R1

/-- Trial division by `d < 85` decides primality below `7225`. -/
private theorem tp_iff {p : ℕ} (hp : p < 7225) : (decide (2 ≤ p) && (List.range 85).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) = true ↔ p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hn
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hn
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hm2 := hmp.two_le
    have hlt : Nat.minFac p < 85 := by nlinarith
    rcases h _ hlt with (h' | h') | h'
    · omega
    · nlinarith
    · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro hpr
    refine ⟨hpr.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl (Or.inl hd)
    by_cases hdd : p < d * d
    · exact Or.inl (Or.inr hdd)
    refine Or.inr fun hmod => ?_
    rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      nlinarith

private theorem chunk0 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (2 + i)) &&
      (decide (2 ≤ ((2 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((2 + i) - k * (k + 1) / 4) < d * d) || decide (((2 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk1 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (1002 + i)) &&
      (decide (2 ≤ ((1002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((1002 + i) - k * (k + 1) / 4) < d * d) || decide (((1002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk2 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (2002 + i)) &&
      (decide (2 ≤ ((2002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((2002 + i) - k * (k + 1) / 4) < d * d) || decide (((2002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk3 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (3002 + i)) &&
      (decide (2 ≤ ((3002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((3002 + i) - k * (k + 1) / 4) < d * d) || decide (((3002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk4 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (4002 + i)) &&
      (decide (2 ≤ ((4002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((4002 + i) - k * (k + 1) / 4) < d * d) || decide (((4002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk5 : ∀ i < 1000, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (5002 + i)) &&
      (decide (2 ≤ ((5002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((5002 + i) - k * (k + 1) / 4) < d * d) || decide (((5002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem chunk6 : ∀ i < 999, ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ (6002 + i)) &&
      (decide (2 ≤ ((6002 + i) - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide (((6002 + i) - k * (k + 1) / 4) < d * d) || decide (((6002 + i) - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem good_all (n : ℕ) (h1 : 1 < n) (h2 : n ≤ 7000) :
    ((List.range 70).any (fun k => decide (1 ≤ k) && decide (k * (k + 1) / 4 ≤ n) &&
      (decide (2 ≤ (n - k * (k + 1) / 4)) && (List.range 85).all (fun d => decide (d < 2) || decide ((n - k * (k + 1) / 4) < d * d) || decide ((n - k * (k + 1) / 4) % d ≠ 0))))) = true := by
  by_cases h0 : n < 1002
  · have h := chunk0 (n - 2) (by omega); rw [show 2 + (n - 2) = n by omega] at h; exact h
  by_cases h1 : n < 2002
  · have h := chunk1 (n - 1002) (by omega); rw [show 1002 + (n - 1002) = n by omega] at h; exact h
  by_cases h2 : n < 3002
  · have h := chunk2 (n - 2002) (by omega); rw [show 2002 + (n - 2002) = n by omega] at h; exact h
  by_cases h3 : n < 4002
  · have h := chunk3 (n - 3002) (by omega); rw [show 3002 + (n - 3002) = n by omega] at h; exact h
  by_cases h4 : n < 5002
  · have h := chunk4 (n - 4002) (by omega); rw [show 4002 + (n - 4002) = n by omega] at h; exact h
  by_cases h5 : n < 6002
  · have h := chunk5 (n - 5002) (by omega); rw [show 5002 + (n - 5002) = n by omega] at h; exact h
  have h := chunk6 (n - 6002) (by omega); rw [show 6002 + (n - 6002) = n by omega] at h; exact h

/-- The finite range `1 < n ≤ 7000`. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 0 → 1 < n → n ≤ 7000 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

/-- The open tail `7000 < n`. -/
def H2 : Prop := ∀ n : ℕ, n % 2 = 0 → 7000 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

theorem H1_holds : H1 := by
  intro n _ h1 h2
  have hg := good_all n h1 h2
  rw [List.any_eq_true] at hg
  obtain ⟨k, -, hk⟩ := hg
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨hk1, hle⟩, hp⟩ := hk
  exact ⟨n - k * (k + 1) / 4, k, (tp_iff (by omega)).mp hp, hk1, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a256558_c2_R1.H1 := by
  intro h1 h2 n hc hn
  by_cases h : n ≤ 7000
  · exact h1 n hc hn h
  · exact h2 n hc (by omega)

end OMA.R_oeis_a256558_c2_R1_H1_R1
