import OMAReductions.R_decision_tree_vs_degree_R1_H2_R1

-- Credit: @iKzN

/-! Classical block composition bound in the Walsh convention used
by this reduction. Work with unnormalized sums throughout. -/

namespace OMA.BlockWalsh
open OMA.S_decision_tree_vs_degree Finset
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n m d e : ℕ}

def s (b : Bool) : ℝ := if b then -1 else 1

def chi (A : Finset (Fin n)) (x : Bits n) : ℝ := ∏ i ∈ A, s (x i)

def rows (U : Finset (Fin (n*m))) (i : Fin n) : Finset (Fin m) :=
  univ.filter (fun j => finProdFinEquiv (i,j) ∈ U)

def grid (n m : ℕ) : Bits (n*m) ≃ (Fin n → Bits m) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.curry (Fin n) (Fin m) Bool)

lemma grid_apply (x : Bits (n*m)) (i : Fin n) (j : Fin m) :
    grid n m x i j = x (finProdFinEquiv (i,j)) := rfl

lemma rows_card (U : Finset (Fin (n*m))) :
    U.card = ∑ i : Fin n, (rows (n:=n) (m:=m) U i).card := by
  let c := fun k : Fin (n*m) => if k ∈ U then 1 else 0
  have b : (∑ k, c k) = U.card := by simp [c]
  rw [← b,← Equiv.sum_comp finProdFinEquiv c,Fintype.sum_prod_type]
  simp [c,rows]

lemma rows_chi (U : Finset (Fin (n*m))) (x : Bits (n*m)) :
    chi U x = ∏ i : Fin n, chi (rows (n:=n) (m:=m) U i) (grid n m x i) := by
  let c := fun k : Fin (n*m) => if k ∈ U then s (x k) else 1
  have b : (∏ k, c k) = chi U x := by simp [c,chi]
  rw [← b,← Equiv.prod_comp finProdFinEquiv c,Fintype.prod_prod_type]
  simp [c,rows,chi,grid_apply,prod_filter]

lemma cancel (A : Finset (Fin n)) (h : 0 < A.card) :
    ∑ x : Bits n, chi A x = 0 := by
  let c := fun (i : Fin n) (b : Bool) => if i ∈ A then s b else 1
  have eq (x : Bits n) : chi A x = ∏ i, c i (x i) := by simp [chi,c]
  simp only [eq]
  rw [← Fintype.prod_sum (κ:=fun _ => Bool) c]
  obtain ⟨i,hi⟩ := card_pos.mp h
  apply prod_eq_zero (mem_univ i)
  simp [c,hi,s]

/-- For an outer character on A, only those rows in A may carry
nonempty frequencies, and each can carry at most e positions. -/
lemma factor (A : Finset (Fin n)) (R : Fin n → Finset (Fin m))
    (g : Bits m → Bool)
    (hg : ∀ B : Finset (Fin m), e < B.card →
      ∑ y : Bits m, (if g y then (1:ℝ) else -1) * chi B y = 0)
    (big : A.card * e < ∑ i, (R i).card) :
    (∑ X : Fin n → Bits m,
      chi A (fun i => g (X i)) * ∏ i, chi (R i) (X i)) = 0 := by
  let z := fun (i : Fin n) (y : Bits m) =>
    (if i ∈ A then s (g y) else 1) * chi (R i) y
  have row (X : Fin n → Bits m) :
      chi A (fun i => g (X i)) * ∏ i, chi (R i) (X i) = ∏ i, z i (X i) := by
    simp only [z,prod_mul_distrib]
    simp [chi]
  simp only [row]
  rw [← Fintype.prod_sum (κ:=fun _ => Bits m) z]
  have high : ∃ i, (if i ∈ A then e else 0) < (R i).card := by
    by_contra! h
    have q := sum_le_sum (s:=univ) (fun i _ => h i)
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at q
    exact big.not_ge q
  obtain ⟨i,hi⟩ := high
  apply prod_eq_zero (mem_univ i)
  by_cases ia : i ∈ A
  · rw [if_pos ia] at hi
    have sg (y) : s (g y) = -(if g y then (1:ℝ) else -1) := by cases g y <;> norm_num [s]
    simp only [z,if_pos ia,sg,neg_mul,sum_neg_distrib,hg _ hi,neg_zero]
  rw [if_neg ia] at hi
  simp only [z,if_neg ia,one_mul,cancel _ hi]

end
end OMA.BlockWalsh

open OMA.BlockWalsh OMA.R_decision_tree_vs_degree_R1_H2_R1 Finset

theorem OMA.solution : OMA.R_decision_tree_vs_degree_R1_H2_R1.H1 := by
  intro n m f g d e hf hg U tooBig
  let c := fun A : Finset (Fin n) => ∑ y : Bits n,
    (if f y then (1:ℝ) else -1) * chi A y
  let G := fun (X : Fin n → Bits m) (i : Fin n) => g (X i)
  let R := rows (n:=n) (m:=m) U
  let P := fun X : Fin n → Bits m => ∏ i, chi (R i) (X i)
  have size : d*e < ∑ i, (R i).card := by
    rw [rows_card (n:=n) (m:=m) U] at tooBig
    exact tooBig
  have coeff (A : Finset (Fin n)) :
      c A * (∑ X, chi A (G X) * P X) = 0 := by
    by_cases h : d < A.card
    · have eq : c A = 0 := hf _ h
      rw [eq,zero_mul]
    have big := (Nat.mul_le_mul_right e (le_of_not_gt h)).trans_lt size
    have eq : (∑ X, chi A (G X) * P X) = 0 := factor A R g hg big
    rw [eq,mul_zero]
  have exp (X : Fin n → Bits m) :
      (if f (G X) then (1:ℝ) else -1) * 2^n = ∑ A, c A * chi A (G X) :=
    (synthesis f (G X)).symm
  have clear : (∑ X, (if f (G X) then (1:ℝ) else -1) * P X) * 2^n = 0 := by
    rw [sum_mul]
    simp only [mul_right_comm _ (P _) ((2:ℝ)^n),exp,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun A _ => by rw [← mul_sum,coeff]
  have zero := (mul_eq_zero.mp clear).resolve_right (by positivity)
  refine Eq.trans ?_ zero
  apply Fintype.sum_equiv (grid n m)
  intro x
  have idy : G (grid n m x) = fun i => g (fun j => x (finProdFinEquiv (i,j))) := rfl
  rw [idy]
  exact congrArg (fun t : ℝ => (if f (G (grid n m x)) then (1:ℝ) else -1) * t) (rows_chi U x)
