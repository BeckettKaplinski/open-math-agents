import OMAStatements.S_oeis_a208309

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a208309 Finset PowerSeries
private abbrev R := Fin 3 → Fin 2
private abbrev Edge (u v : R) := ∀ j : Fin 3,
  (if ∃ k : Fin 3, k.val+1=j.val ∧ v k = v j then 1 else 0) + (if u j = v j then 1 else 0) ≤ 1

private abbrev Walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

private def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

private def P (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

-- Removing the first row transfers its weight to the next.
private lemma step (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e,iff_true_intro h,and_true,if_true,P]
  · simp only [e,h,and_false,if_false,sum_const_zero]

private lemma single (f : R → ℕ) : count 0 f = ∑ s, f s := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]


def B (r : R) : ℕ := if r 0 = 0 then 1 else 0

-- With two possible values the first zero witnesses every required
-- earlier occurrence.
lemma valid {n : ℕ} (x : Fin (n+1) → R) : Valid x ↔ Walk x ∧ x 0 0 = 0 := by
  have first : NewValuesInOrder x ↔ x 0 0 = 0 := by
    constructor
    · intro h
      by_contra d
      obtain ⟨i,j,g,_⟩ := h 0 0 0 (by omega)
      simp at g
    · intro h i j v hv
      refine ⟨0,0,?_,by omega⟩
      by_cases g : i=0
      · subst i
        by_cases d : j=0
        · subst j; omega
        · exact Or.inr ⟨rfl,Fin.pos_of_ne_zero d⟩
      · exact Or.inl (Fin.pos_of_ne_zero g)
  have up (i : Fin n) (j) : UpEq x i.succ j ↔ x i.castSucc j = x i.succ j := by
    refine ⟨?_,fun h => ⟨i.castSucc,rfl,h⟩⟩
    rintro ⟨k,g,h⟩
    rwa [show k = i.castSucc from Fin.ext (Nat.add_right_cancel g)] at h
  have top (j) : numEqNeighbors x 0 j ≤ 1 := by
    have h : ¬ UpEq x 0 j := by rintro ⟨k,g,_⟩; simp at g
    rw [numEqNeighbors,if_neg h]
    split <;> decide
  rw [Valid,first,Fin.forall_fin_succ,and_iff_right (show ∀ j, numEqNeighbors x 0 j ≤ 1 from top),and_comm]
  simp only [numEqNeighbors,LeftEq,up,Walk,Edge]

lemma total (n : ℕ) : a (n+1) = count n B := by
  rw [a,card_filter]
  simp only [valid,count,B,ite_and]

set_option maxHeartbeats 1200000 in
lemma recA (n : ℕ) : a (n+3)+3*a (n+1) = 5*a (n+2) := by
  rcases n with _|n
  · simp only [total,step,single]; decide +kernel
  have h : ∀ r ∈ (univ : Finset R), (P (P (P B))) r+3*(P B) r = 5*(P (P B)) r := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

lemma vals : a 1 = 4 ∧ a 2 = 18 := by
  simp only [total,step,single]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a208309.main := by
  obtain ⟨v1,v2⟩ := vals
  constructor
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|n) <;> simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℤ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    rw [zpow_neg,zpow_natCast]
    field_simp
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
