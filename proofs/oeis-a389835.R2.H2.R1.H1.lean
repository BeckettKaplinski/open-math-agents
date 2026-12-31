import OMAReductions.R_oeis_a389835_R2_H2_R1

open OMA.S_oeis_a389835

def omaDg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, x => if x = 0 then [] else (x % 2) :: omaDg f (x / 2)

theorem omaDg_eq : ∀ f x, x < 2 ^ f → omaDg f x = Nat.digits 2 x := by
  intro f
  induction f with
  | zero => intro x hx; simp at hx; subst hx; simp [omaDg]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [omaDg]
    · rw [omaDg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih]
      rw [pow_succ] at hx; omega

theorem OMA.solution : OMA.R_oeis_a389835_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a389835_R2_H2_R1.H1
  intro k _ hk
  subst hk
  have hlt : Nat.fib 4367 < 2 ^ 4367 := by decide +kernel
  unfold wt
  rw [← omaDg_eq _ _ hlt]
  decide +kernel
