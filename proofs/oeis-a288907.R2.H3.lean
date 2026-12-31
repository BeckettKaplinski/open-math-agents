import OMAReductions.R_oeis_a288907_R2

-- Credit: @mikkolaaks0
-- Source: OEIS A288907. The ceiling jump argument is due to @ledester
-- (#415370), following the gap-count approach of @Zihanbubu (#348408).
-- Retain both endpoint terms and allow any radius monotone on positive inputs.
open scoped Classical

private theorem countGapEndpoints (F : ℕ → ℝ)
    (mono : ∀ p q : ℕ, 0 < p → p ≤ q → F p ≤ F q)
    (N : ℕ) (hN : 2 ≤ N) :
    let L := fun p : ℕ => ∃ q : ℕ, q.Prime ∧ q < p ∧ (p : ℝ) - q < F p
    let R := fun p : ℕ => ∃ r : ℕ, r.Prime ∧ p < r ∧ (r : ℝ) - p < F p
    let A := fun n => Nat.count (fun p : ℕ => p.Prime ∧ ¬ L p) (n+1)
    let B := fun n => Nat.count (fun p : ℕ => p.Prime ∧ ¬ R p) (n+1)
    ∃ q e : ℕ, q.Prime ∧ q ≤ N ∧ (∀ r : ℕ, r.Prime → r ≤ N → r ≤ q) ∧
      A N + e = B N + (if R q then 1 else 0) ∧ e + ⌈F 2⌉₊ ≤ ⌈F q⌉₊ := by
  intro L R A B
  induction N, hN using Nat.le_induction with
  | base =>
    have emptyBelow (S : ℕ → Prop) [DecidablePred S] (hs : ∀ i, S i → i.Prime) :
        Nat.count S 2 = 0 := by
      have h0 : ¬ S 0 := fun h => (by decide : ¬ Nat.Prime 0) (hs 0 h)
      have h1 : ¬ S 1 := fun h => (by decide : ¬ Nat.Prime 1) (hs 1 h)
      change Nat.count S (1+1) = 0
      rw [Nat.count_succ S 1, Nat.count_one]
      simp [h0, h1]
    have hL : ¬ L 2 := by
      rintro ⟨q,hq,hlt,_⟩
      exact (not_lt_of_ge hq.two_le) hlt
    refine ⟨2, 0, Nat.prime_two, le_rfl, fun _ _ h => h, ?_, by simp⟩
    unfold A B
    rw [Nat.count_succ _ 2, Nat.count_succ _ 2,
      emptyBelow (fun p : ℕ => p.Prime ∧ ¬ L p) (fun _ h => h.1),
      emptyBelow (fun p : ℕ => p.Prime ∧ ¬ R p) (fun _ h => h.1)]
    by_cases h : R 2 <;> simp [hL, h, Nat.prime_two]
  | succ n hn ih =>
    obtain ⟨q,e,hq,hqn,last,eq,cap⟩ := ih
    by_cases hp : (n+1).Prime
    · have hlt : q < n+1 := Nat.lt_succ_of_le hqn
      have inc := mono q (n+1) hq.pos hlt.le
      have le : ⌈F q⌉₊ ≤ ⌈F (n+1)⌉₊ := Nat.ceil_mono inc
      have right : R q → L (n+1) := by
        rintro ⟨r,hr,hqr,short⟩
        have h : n+1 ≤ r := by
          by_contra! h
          exact (not_lt_of_ge (last r hr (Nat.le_of_lt_succ h))) hqr
        exact ⟨q,hq,hlt,lt_of_le_of_lt
          (sub_le_sub (by exact_mod_cast h) le_rfl) (short.trans_le inc)⟩
      have jump (hl : L (n+1)) (hr : ¬ R q) : ⌈F q⌉₊ < ⌈F (n+1)⌉₊ := by
        obtain ⟨r,pr,rlt,short⟩ := hl
        have rq := last r pr (Nat.le_of_lt_succ rlt)
        have no : F q ≤ ((n+1 : ℕ) : ℝ) - q :=
          le_of_not_gt fun h => hr ⟨n+1,hp,hlt,h⟩
        refine lt_of_le_of_lt (b := n+1-q) (Nat.ceil_le.mpr ?_) (Nat.lt_ceil.mpr ?_)
        · rw [Nat.cast_sub hlt.le]
          exact no
        · rw [Nat.cast_sub hlt.le]
          exact lt_of_le_of_lt (sub_le_sub le_rfl (by exact_mod_cast rq)) short
      -- Only the case where the gap becomes short at the new prime spends a jump.
      refine ⟨n+1, e + (if L (n+1) ∧ ¬ R q then 1 else 0), hp, le_rfl,
        fun _ _ h => h, ?_, ?_⟩
      · unfold A B at eq ⊢
        rw [Nat.count_succ _ (n+1), Nat.count_succ _ (n+1)]
        by_cases h : R q
        · have hl := right h
          by_cases hr : R (n+1) <;> simp only [hp, h, hl, hr, not_true_eq_false,
            not_false_eq_true, true_and, if_true, if_false] at eq ⊢ <;> omega
        · by_cases hl : L (n+1) <;> by_cases hr : R (n+1) <;>
            simp only [hp, h, hl, hr, not_true_eq_false, not_false_eq_true,
              true_and, false_and, if_true, if_false] at eq ⊢ <;> omega
      · split
        · rename_i h
          have := jump h.1 h.2
          omega
        · omega
    · refine ⟨q,e,hq,by omega,?_,?_,cap⟩
      · intro r hr hrn
        have hne : r ≠ n+1 := by rintro rfl; exact hp hr
        exact last r hr (by omega)
      · unfold A B at eq ⊢
        rw [Nat.count_succ _ (n+1), Nat.count_succ _ (n+1)]
        simpa only [hp, false_and, if_false, add_zero] using eq

theorem OMA.solution : OMA.R_oeis_a288907_R2.H3 := by
  intro N hN L R A B
  have mono (p q : ℕ) (hp : 0 < p) (h : p ≤ q) :
      Real.log p ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)
  obtain ⟨q,e,hq,hqn,_,eq,cap⟩ := countGapEndpoints (fun p => Real.log p) mono N hN
  have le : ⌈Real.log q⌉₊ ≤ ⌈Real.log N⌉₊ := Nat.ceil_mono (mono q N hq.pos hqn)
  change A + e = B + (if R q then 1 else 0) at eq
  have sharper : A ≤ B + 1 ∧ B + ⌈Real.log ((2 : ℕ) : ℝ)⌉₊ ≤ A + ⌈Real.log N⌉₊ := by
    split at eq <;> omega
  omega

