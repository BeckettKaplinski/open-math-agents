import OMAStatements.S_oeis_a208705

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a208705 Finset PowerSeries
private abbrev R := Fin 4 → Fin 2
private instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance
private abbrev Edge := BlockOK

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

lemma walks {n : ℕ} (x : Fin (n+1) → R) :
    (∀ i j : Fin (n+1), j.val = i.val + 1 → Edge (x i) (x j)) ↔ Walk x := by
  refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
  let k : Fin n := ⟨i,by omega⟩
  rw [show j = k.succ from Fin.ext d]
  exact h k

lemma total (n : ℕ) : a (n+1) = count n B := by
  have e : {x : Fin (n+1) → R // Good x} ≃ {x : Fin (n+1) → R // Walk x ∧ x 0 0 = 0} :=
    Equiv.subtypeEquivRight fun x =>
      and_congr (walks x) ⟨fun h => h 0 rfl,fun h i g => (show i=0 from Fin.ext g).symm ▸ h⟩
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  simp only [count,B,ite_and]

set_option maxHeartbeats 1200000 in
lemma recA (n : ℕ) : a (n+3)+4*a (n+1) = 13*a (n+2) := by
  rcases n with _|n
  · simp only [total,step,single]; decide +kernel
  have h : ∀ r ∈ (univ : Finset R), (P (P (P B))) r+4*(P B) r = 13*(P (P B)) r := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

lemma vals : a 1 = 8 ∧ a 2 = 100 := by
  simp only [total,step,single]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a208705.main := by
  obtain ⟨v1,v2⟩ := vals
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|k) h <;> first | omega | (have := recA k; simp [Nat.add_assoc]; omega)
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|n) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_neg,zpow_one,zpow_natCast]
    field_simp
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
