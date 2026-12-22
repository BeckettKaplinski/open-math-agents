import OMAReductions.R_oeis_a137876_R1

open OMA.S_oeis_a137876

private lemma nextP_eq {m q : ℕ} (hq : q.Prime) (hmq : m < q)
    (hnone : ∀ k : ℕ, m < k → k < q → ¬ k.Prime) : nextP m = q := by
  unfold nextP
  refine le_antisymm (Nat.sInf_le ⟨hq, hmq⟩) (le_csInf ⟨q, hq, hmq⟩ (fun k ⟨hkp, hmk⟩ => ?_))
  by_contra hlt
  exact hnone k hmk (by omega) hkp

private lemma prevP_eq {m p : ℕ} (hp : p.Prime) (hpm : p < m)
    (hnone : ∀ k : ℕ, p < k → k < m → ¬ k.Prime) : prevP m = p := by
  unfold prevP
  have hbdd : BddAbove {k : ℕ | k.Prime ∧ k < m} := ⟨m, fun k hk => le_of_lt hk.2⟩
  refine le_antisymm (csSup_le ⟨p, hp, hpm⟩ (fun k ⟨hkp, hkm⟩ => ?_)) (le_csSup hbdd ⟨hp, hpm⟩)
  by_contra hgt
  exact hnone k (by omega) hkm hkp

private lemma nextP_spec (m : ℕ) : (nextP m).Prime ∧ m < nextP m := by
  unfold nextP
  obtain ⟨q, hmq, hqp⟩ := Nat.exists_infinite_primes (m + 1)
  have hne : {p : ℕ | p.Prime ∧ m < p}.Nonempty := ⟨q, hqp, by omega⟩
  exact Nat.sInf_mem hne

private lemma prevP_spec {m : ℕ} (hm : 18 ≤ m) : (prevP m).Prime ∧ 17 ≤ prevP m ∧ prevP m < m := by
  unfold prevP
  have hbdd : BddAbove {k : ℕ | k.Prime ∧ k < m} := ⟨m, fun k hk => le_of_lt hk.2⟩
  have h17 : (17 : ℕ) ∈ {k : ℕ | k.Prime ∧ k < m} := ⟨by norm_num, by omega⟩
  have hne : {k : ℕ | k.Prime ∧ k < m}.Nonempty := ⟨17, h17⟩
  have hmem : sSup {k : ℕ | k.Prime ∧ k < m} ∈ {k : ℕ | k.Prime ∧ k < m} :=
    Nat.sSup_mem hne hbdd
  exact ⟨hmem.1, le_csSup hbdd h17, hmem.2⟩

private lemma a_ne_two (n : ℕ) (hn1 : 1 ≤ n) : a n ≠ 2 := by
  unfold a
  intro heq
  obtain ⟨hq_pr, hq_gt⟩ := nextP_spec (18 * n)
  obtain ⟨hp_pr, hp_ge17, hp_lt⟩ := prevP_spec (m := 18 * n) (by omega)
  have hq_odd : nextP (18 * n) % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left (by omega)
  have hp_odd : prevP (18 * n) % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
  have hdiff4 : nextP (18 * n) - prevP (18 * n) = 4 := by omega
  have hcases : prevP (18 * n) = 18 * n - 3 ∧ nextP (18 * n) = 18 * n + 1 ∨
      prevP (18 * n) = 18 * n - 1 ∧ nextP (18 * n) = 18 * n + 3 := by omega
  rcases hcases with ⟨hp3, _⟩ | ⟨_, hq3⟩
  · have hd3 : 3 ∣ prevP (18 * n) := ⟨6 * n - 1, by omega⟩
    rcases hp_pr.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
  · have hd3 : 3 ∣ nextP (18 * n) := ⟨6 * n + 1, by omega⟩
    rcases hq_pr.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a137876_R1.H1 := by
  refine ⟨a_ne_two, fun m hm1 hm7 hne2 => ?_⟩
  have hc : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 19) (by norm_num) (by omega) (fun k h1 h2 => by omega),
        prevP_eq (p := 17) (by norm_num) (by omega) (fun k h1 h2 => by omega)]
  · refine ⟨2, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 37) (by norm_num) (by omega) (fun k h1 h2 => by omega),
        prevP_eq (p := 31) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 := by omega
          rcases hk with rfl | rfl | rfl | rfl <;> norm_num)]
  · refine ⟨5, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 97) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 91 ∨ k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95 ∨ k = 96 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num),
        prevP_eq (p := 89) (by norm_num) (by omega) (fun k h1 h2 => by omega)]
  · refine ⟨8, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 149) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 145 ∨ k = 146 ∨ k = 147 ∨ k = 148 := by omega
          rcases hk with rfl | rfl | rfl | rfl <;> norm_num),
        prevP_eq (p := 139) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 140 ∨ k = 141 ∨ k = 142 ∨ k = 143 := by omega
          rcases hk with rfl | rfl | rfl | rfl <;> norm_num)]
  · refine ⟨12, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 223) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 217 ∨ k = 218 ∨ k = 219 ∨ k = 220 ∨ k = 221 ∨ k = 222 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num),
        prevP_eq (p := 211) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 212 ∨ k = 213 ∨ k = 214 ∨ k = 215 := by omega
          rcases hk with rfl | rfl | rfl | rfl <;> norm_num)]
  · refine ⟨7, by omega, ?_⟩
    unfold a
    rw [nextP_eq (q := 127) (by norm_num) (by omega) (fun k h1 h2 => by omega),
        prevP_eq (p := 113) (by norm_num) (by omega) (fun k h1 h2 => by
          have hk : k = 114 ∨ k = 115 ∨ k = 116 ∨ k = 117 ∨ k = 118 ∨ k = 119 ∨
              k = 120 ∨ k = 121 ∨ k = 122 ∨ k = 123 ∨ k = 124 ∨ k = 125 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]
