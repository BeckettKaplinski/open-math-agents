import OMAReductions.R_oeis_a340224_R2

-- Reduction oeis-a340224.R2.H2.R1 of step oeis-a340224.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a340224_R2_H2_R1

open OMA.S_oeis_a340224

/- A two-column criterion for the triangular-delay recurrence.
A late reset leaves values ≥ 4 in just two adjacent columns modulo 7.
Conversely, ruling out resets gives a uniform lower bound of 3. Between
successive triangular numbers we then get arbitrarily long blocks of
values ≥ 4. In particular each of the two conditions below is necessary.
The two witnesses need not be simultaneous. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b6a6a78d919dd6e0a7ec7beca73ed4b19d1e27a/proofs/oeis-a340224.R2.H1.lean (via LTS Wiki)
-- Credit: @charlesbreeze
-- Credit: @Interne52105110 for the list formalization.
-- Source: https://oeis.org/A340224
-- Credit: @thatoneguy006 for the reduction and the first-arrival formulation.
-- Source: https://lefttosolve.com/r/187607
private lemma size (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

private lemma keep {n i : ℕ} (hi : i ≤ n) :
    (table (n+1)).getD i 0 = (table n).getD i 0 := by
  rw [table, extend, List.getD_append _ _ _ _ (by rw [size]; omega)]

private lemma entry {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n+1) :
    (table n).getD (j-1) 0 = a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h : k ≤ n := by omega
  simp only [a, Nat.add_sub_cancel, Nat.succ_eq_add_one]
  induction n, h using Nat.le_induction with
  | base => exact (keep le_rfl).symm
  | succ m hm ih => rw [keep hm, ih (by omega)]

private lemma last (k : ℕ) : (table k).getLastD 0 = a (k+1) := by
  rw [← entry (n := k) (by omega) le_rfl, Nat.add_sub_cancel]
  cases k with
  | zero => rfl
  | succ k =>
    rw [table, extend, List.getLastD_concat, List.getD_append_right _ _ _ _ (size k).le,
      size, Nat.sub_self]
    rfl

lemma rule (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = a (max 1 (n - a n * (a n - 1) / 2)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← last k, ← entry (n := k+1) (by omega) le_rfl, Nat.add_sub_cancel,
    table, extend, List.getD_append_right _ _ _ _ (size k).le, size, Nat.sub_self]
  let j := k+1 - (table k).getLastD 0 * ((table k).getLastD 0 - 1) / 2
  change (table k).getD (j-1) 0 + 1 = a (max 1 j) + 1
  rw [← entry (n := k) (by omega) (by dsimp [j]; omega),
    show max 1 j - 1 = j - 1 by omega]

private theorem tri_mono {u v : ℕ} (hu : u ≤ v) :
    u*(u-1)/2 ≤ v*(v-1)/2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hu (Nat.sub_le_sub_right hu 1))

private theorem grow_tri (h : ℕ) :
    (h+1)*(h+1-1)/2 = h*(h-1)/2+h := by
  have eq : (h+1)*(h+1-1) = h*(h-1)+2*h := by
    cases h with
    | zero => decide
    | succ h => simp only [Nat.add_sub_cancel]; ring
  omega

private theorem two (n : ℕ) (hn : 23 ≤ n)
    (safe : ∀ m : ℕ, 23 ≤ m → a m * (a m - 1) / 2 + 1 < m) :
    2 ≤ a (n+1) := by
  have hb := safe n hn
  rw [rule n (by omega)]
  generalize hj : max 1 (n - a n * (a n - 1) / 2) = j
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [rule m (by omega)]
  omega

/-- If the term just after index m is 2, the term at m+2 is a m + 1.
At large indices the additional delay of a m would force a reset. -/
theorem eventual_three
    (safe : ∀ m : ℕ, 23 ≤ m → a m * (a m - 1) / 2 + 1 < m)
    (n : ℕ) (hn : 400 ≤ n) : 3 ≤ a n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one]
  have low := two m (by omega) safe
  by_contra! bad
  have hit : a (m+1) = 2 := by omega
  have near : m ≤ a m * (a m-1)/2 + 23 := by
    by_contra! far
    have eq := rule m (by omega)
    generalize hj : max 1 (m - a m * (a m - 1) / 2) = j at eq
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one] at eq
    have := two i (by omega) safe
    omega
  have big : 25 ≤ a m := by
    by_contra! small
    have := tri_mono (show a m ≤ 24 by omega)
    omega
  have rise : a (m+1+1) = a m + 1 := by
    rw [rule (m+1) (by omega), hit, show max 1 (m+1-2*(2-1)/2) = m by omega]
  have later := safe (m+1+1) (by omega)
  rw [rise, grow_tri] at later
  omega

/-- In the absence of a reset after position 22 we can prescribe the
length of a block, a lower bound on its start, and align it modulo 7. -/
theorem long_blocks
    (safe : ∀ m : ℕ, 23 ≤ m → a m * (a m - 1) / 2 + 1 < m)
    (N L : ℕ) : ∃ n ≥ N, ∀ k < L, 4 ≤ a (7*n+k) := by
  let u := N+L+80
  let y := 14*u
  let n := u*(y-1)+70
  have hy : L+500 ≤ y := by dsimp [y,u]; omega
  have hstart : N ≤ n := by
    have := Nat.le_mul_of_pos_right u (show 0 < y-1 by omega)
    unfold n
    have : N ≤ u := by dsimp [u]; omega
    omega
  have e : y*(y-1)/2+490 = 7*n := by
    have : y*(y-1) = 14*(u*(y-1)) := by unfold y; ring
    unfold n
    omega
  refine ⟨n, hstart, ?_⟩
  intro k hk
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 7*n+k ≠ 0)
  rw [hm, rule m (by omega)]
  have ub : a m ≤ y := by
    by_contra! large
    have hi := tri_mono (show y+1 ≤ a m by omega)
    rw [grow_tri] at hi
    have := safe m (by omega)
    omega
  have step := tri_mono ub
  have := eventual_three safe (max 1 (m-a m*(a m-1)/2)) (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b6a6a78d919dd6e0a7ec7beca73ed4b19d1e27a/reductions/oeis-a340224.R2.lean (via LTS Wiki)
-- Adapted from @thatoneguy006. Keep all five small values of each replay.
private theorem phases (x : ℕ → ℕ) (first : x 1 = 0)
    (recx : ∀ n : ℕ, 1 ≤ n → x (n+1) = x (max 1 (n - x n * (x n - 1) / 2)) + 1) :
    ∀ n : ℕ, 1 ≤ n → 7 ≤ x n → n ≤ x n * (x n - 1) / 2 + 1 →
    ∀ r : ℕ, (∀ N : ℕ, ∃ u ≥ N, 4 ≤ x (7*u+r)) →
      n%7 = r%7 ∨ n%7 = (r+1)%7 := by
  have shift (m j : ℕ) (hm : 1 ≤ m)
      (hj : max 1 (m - x m * (x m - 1) / 2) = j) : x (m+1) = x j + 1 := by
    rw [recx m hm, hj]
  have replay (m : ℕ) (hm : 1 ≤ m) (hr : m ≤ x m * (x m - 1) / 2 + 1) :
      x (m+1) = 1 ∧ x (m+2) = 2 ∧ x (m+3) = 2 ∧ x (m+4) = 3 ∧
      x (m+5) = 2 ∧ x (m+7) = x m + 1 := by
    have h1 : x (m+1) = 1 := by rw [shift m 1 hm (by omega), first]
    have h2 : x (m+2) = 2 := calc
      _ = x (m+1) + 1 := shift (m+1) (m+1) (by omega) (by rw [h1] <;> omega)
      _ = 2 := by rw [h1]
    have h3 : x (m+3) = 2 := calc
      _ = x (m+1) + 1 := shift (m+2) (m+1) (by omega) (by rw [h2] <;> omega)
      _ = 2 := by rw [h1]
    have h4 : x (m+4) = 3 := calc
      _ = x (m+2) + 1 := shift (m+3) (m+2) (by omega) (by rw [h3] <;> omega)
      _ = 3 := by rw [h2]
    have h5 : x (m+5) = 2 := calc
      _ = x (m+1) + 1 := shift (m+4) (m+1) (by omega) (by rw [h4] <;> omega)
      _ = 2 := by rw [h1]
    have h6 : x (m+6) = 4 := calc
      _ = x (m+4) + 1 := shift (m+5) (m+4) (by omega) (by rw [h5] <;> omega)
      _ = 4 := by rw [h4]
    exact ⟨h1, h2, h3, h4, h5, shift (m+6) m (by omega) (by rw [h6] <;> omega)⟩
  have grow (h : ℕ) (hh : 7 ≤ h) :
      (h+1) * (h+1-1) = h * (h-1) + 2*h := by
    cases h with
    | zero => omega
    | succ k => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  intro n hn hh bad
  -- The triangular delay grows by at least seven, so every block forces another.
  have blocks (t : ℕ) : 7 ≤ x (n+7*t) ∧
      n+7*t ≤ x (n+7*t) * (x (n+7*t) - 1) / 2 + 1 := by
    induction t with
    | zero => exact ⟨hh, bad⟩
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,
        (replay (n+7*t) (by omega) ih.2).2.2.2.2.2, grow _ ih.1]
      constructor <;> omega
  intro r often
  obtain ⟨u,hu,hi⟩ := often n
  let t := (7*u+r-n)/7
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := replay (n+7*t) (by omega) (blocks t).2
  have out : 7*u+r = n+7*t ∨ 7*u+r = n+7*t+6 := by
    by_contra! h
    have cases' : 7*u+r = n+7*t+1 ∨ 7*u+r = n+7*t+2 ∨ 7*u+r = n+7*t+3 ∨
        7*u+r = n+7*t+4 ∨ 7*u+r = n+7*t+5 := by unfold t at *; omega
    rcases cases' with e | e | e | e | e <;> rw [e] at hi <;> omega
  omega

/-- Enough to sample two nonadjacent residue classes separately. -/
theorem safe_of_columns (c₀ : ∀ N : ℕ, ∃ u ≥ N, 4 ≤ a (7*u))
    (c₂ : ∀ N : ℕ, ∃ u ≥ N, 4 ≤ a (7*u+2)) :
    ∀ n : ℕ, 23 ≤ n → a n*(a n-1)/2 + 1 < n := by
  intro n hn
  by_contra! h
  have big : 7 ≤ a n := by
    by_contra! small
    have := tri_mono (show a n ≤ 6 by omega)
    omega
  have p := phases a (by decide) rule n (by omega) big h
  have one := p 0 c₀
  have two' := p 2 c₂
  omega

/-- Conversely the seven-term condition implies the same threshold
on every column, with arbitrarily many consecutive columns at once. -/
theorem all_columns
    (runs : ∀ N : ℕ, ∃ n ≥ N, ∀ k < 7, 2 ≤ a (n+k)) (N L : ℕ) :
    ∃ u ≥ N, ∀ k < L, 4 ≤ a (7*u+k) := by
  apply long_blocks _ N L
  intro n hn
  by_cases big : 7 ≤ a n
  · exact OMA.R_oeis_a340224_R2.no_reset a (by decide) rule runs n (by omega) big
  · have := tri_mono (show a n ≤ 6 by omega)
    omega

/-- Values ≥ 4 occur arbitrarily far out on the multiples of seven. -/
def H1 : Prop := ∀ N : ℕ, ∃ u ≥ N, 4 ≤ a (7*u)

/-- The same threshold on the column two places to the right. -/
def H2 : Prop := ∀ N : ℕ, ∃ u ≥ N, 4 ≤ a (7*u+2)

theorem main : H1 → H2 → OMA.R_oeis_a340224_R2.H2 := by
  intro c₀ c₂ N
  obtain ⟨u,hu,high⟩ := long_blocks (safe_of_columns c₀ c₂) N 7
  refine ⟨7*u, by omega, fun k hk => ?_⟩
  exact le_trans (by decide : 2 ≤ 4) (high k hk)

end OMA.R_oeis_a340224_R2_H2_R1
