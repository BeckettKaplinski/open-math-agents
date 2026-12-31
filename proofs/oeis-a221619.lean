import OMAStatements.S_oeis_a221619

open OMA.S_oeis_a221619 PowerSeries Finset
abbrev R := Equiv.Perm (Fin 4)

-- The last row matters only through its number of descents.
def F : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1,d => ∑ p : R, if d ≤ des p then F n (des p) else 0

def W {n} (d : ℕ) (x : Fin n → R) :=
  (∀ i, i.val=0 → d ≤ des (x i)) ∧
  ∀ i j, j.val=i.val+1 → des (x i) ≤ des (x j)

instance {n} (d : ℕ) (x : Fin n → R) : Decidable (W d x) := by unfold W; infer_instance

lemma count (n d : ℕ) : (∑ x : Fin n → R, if W d x then 1 else 0) = F n d := by
  induction n generalizing d with
  | zero => simp [F,W]
  | succ n ih =>
    rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,F]
    refine sum_congr rfl fun p _ => ?_
    have h (x : Fin n → R) : W d (Fin.cons p x) ↔ d ≤ des p ∧ W (des p) x := by
      simp [W,Fin.forall_fin_succ]
    by_cases e : d ≤ des p <;> simp [Fin.consEquiv,h,e,← ih]

lemma recA (n : ℕ) : ∀ d < 4, F (n+4) d + 166*F (n+2) d + 121*F n d =
    24*F (n+3) d + 264*F (n+1) d := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro d hd
    simp only [add_right_comm n 1,F.eq_2 d,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact ih _ ((show ∀ p : R, des p < 4 by decide +kernel) p)
    · simp

set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221619.main := by
  have e (n : ℕ) : a n = F n 0 := by simp [a,← count,W]
  have init : a 1=24 ∧ a 2=410 ∧ a 3=6120 ∧ a 4=85035 := by simp only [e]; decide +kernel
  have h (n) := recA n 0 (by decide)
  simp only [← e] at h
  obtain ⟨v1,v2,v3,v4⟩ := init
  clear e
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|_|_|n) <;>
      simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4] <;> try norm_num
    have := h (n+1)
    zify at this
    linear_combination this
  · intro n hn
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|_|n
    all_goals try solve | omega | norm_num [v1,v2,v3,v4]
    have r := h (n+1)
    qify at r
    simp (disch := omega) only [ih] at r
    push_cast at *
    linear_combination r
