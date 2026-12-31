import OMAStatements.S_oeis_a187873_c2

open OMA.S_oeis_a187873_c2

private theorem primesAboveSquare (n : ℕ) :
    (Set.ofPred (fun p : ℕ => p.Prime ∧ n ^ 2 < p)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro m
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (max (n ^ 2) m + 1)
  exact ⟨p, ⟨hp, by omega⟩, by omega⟩

/-- 任给平方之后的两个不同素数，第二小的素数至多为其中较大的那个。 -/
private theorem second_le {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hnp : n ^ 2 < p) (hpq : p < q) : a n ≤ q := by
  have hi := primesAboveSquare n
  apply (Nat.isLeast_nth_of_infinite hi 1).2
  refine ⟨⟨hq, hnp.trans hpq⟩, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  exact lt_of_le_of_lt ((Nat.isLeast_nth_of_infinite hi 0).2
    ⟨⟨hp, hnp⟩, by simp⟩) hpq

private theorem upper (hop : Oppermann) (n : ℕ) (hn : 0 < n) :
    a n < (n + 1) ^ 2 := by
  by_cases h : n = 1
  · subst n
    exact lt_of_le_of_lt (second_le (n := 1) Nat.prime_two Nat.prime_three
      (by decide) (by decide)) (by decide)
  obtain ⟨p, hp, hnp, hpm⟩ := (hop n (by omega)).2
  obtain ⟨q, hq, hmq, hqn⟩ := (hop (n + 1) (by omega)).1
  rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at hmq
  exact lt_of_le_of_lt (second_le hp hq hnp (hpm.trans hmq)) hqn

private theorem lower_and_eq (n : ℕ) (hn : 1 < n) :
    n ^ 2 + 3 ≤ a n ∧ (a n = n ^ 2 + 3 ↔ n ∈ A080149) := by
  have hi := primesAboveSquare n
  obtain ⟨p, hp, hnp, hpa⟩ : ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < a n := by
    have h0 := Nat.nth_mem_of_infinite hi 0
    exact ⟨_, h0.1, h0.2, Nat.nth_strictMono hi Nat.zero_lt_one⟩
  have ha : (a n).Prime := (Nat.nth_mem_of_infinite hi 1).1
  have hs : 4 ≤ n ^ 2 := by nlinarith
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have haodd := ha.eq_two_or_odd.resolve_left (by omega)
  have gap : p + 2 ≤ a n := by omega
  have lb : n ^ 2 + 3 ≤ a n := by omega
  refine ⟨lb, ?_, ?_⟩
  · intro heq
    have hfirst : p = n ^ 2 + 1 := by omega
    exact ⟨hfirst ▸ hp, heq ▸ ha⟩
  · rintro ⟨h1, h3⟩
    exact le_antisymm (second_le (n := n) h1 h3 (by omega) (by omega)) lb

theorem OMA.solution : type_of% @OMA.S_oeis_a187873_c2.main :=
  ⟨upper, lower_and_eq⟩
