import OMAStatements.S_oeis_a269641

-- Inclusion-exclusion on the three adjacent equalities. A constant word
-- contributes to all three intersections, so add it back twice.
open OMA.S_oeis_a269641 PowerSeries Finset

lemma pairs (n t : ℕ) : (∑ a : Fin (n+1), ∑ c : Fin (n+1),
    if c.val = a.val+t then (1:ℤ) else 0) = ((n+1-t:ℕ):ℤ) := by
  have e : ((range (n+1)).filter fun a => a+t ≤ n) = range (n+1-t) := by
    ext; simp; omega
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ c : Fin (n+1), if c.val = a+t then (1:ℤ) else 0)]
  have r (a : ℕ) : (∑ c : Fin (n+1), if c.val = a+t then (1:ℤ) else 0) =
      if a+t < n+1 then (1:ℤ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun c => if c = a+t then (1:ℤ) else 0)]
    simp
  simp_rw [r]
  simp [← sum_filter,e]

set_option maxHeartbeats 950000 in
lemma poly (n : ℕ) (hn : 1 ≤ n) :
    terms n = (n:ℤ)^4 + 4*n^3 + 3*n^2 + 2*n - 1 := by
  classical
  have f (a b c d : Fin (n+1)) :
      (if ¬two (n:=n) (a,b,c,d) ∨ allowedPair (n:=n) (a,b,c,d) then (1:ℤ) else 0) =
      1 - (if a=b then if b=c then 1 else 0 else 0)
        - (if b=c then if c=d then 1 else 0 else 0)
        - (if a=b then if c=d then 1 else 0 else 0)
        + (if a=b then if b=c then if c=d then 2 else 0 else 0 else 0)
        + (if a=b then if c=d then (if c.val = a.val+2 then 1 else 0) +
            (if a.val = c.val+1 then 1 else 0) else 0 else 0) := by
    simp only [two,allowedPair]
    split_ifs <;> grind
  have h : terms n = count n := by cases n <;> first | omega | rfl
  rw [h,count,card_filter]
  push_cast
  simp only [Fintype.sum_prod_type,f,sum_add_distrib,sum_sub_distrib,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  rw [pairs, sum_comm (f := fun a c : Fin (n+1) => if a.val = c.val+1 then (1:ℤ) else 0),pairs]
  simp [Word,Alphabet,← mul_sum,sum_ite_irrel]
  simp [apply_ite card,apply_ite (Nat.cast : ℕ → ℤ),← mul_sum]
  push_cast [Nat.cast_sub hn]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269641.main := by
  refine ⟨fun n => ?_,fun n => ?_,?_⟩
  · rw [poly _ (by omega)]; push_cast; ring
  · simp (disch := omega) [poly]; ring
  · ring_nf
    ext (_|_|_|_|_|_|n) <;>
      simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_X_pow_mul',coeff_succ_X_mul,coeff_X_pow,coeff_X,coeff_mk] <;>
      simp (disch := omega) [poly,show terms 0 = 0 from rfl] <;> ring
