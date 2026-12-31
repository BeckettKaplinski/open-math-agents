import OMAReductions.R_mo_514613_R3

-- Reduction mo-514613.R3.H2.R2 of step mo-514613.R3.H2
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/514613 and OEIS A228638.
-- A division-free Schur recursion for the Toeplitz residuals. Neither
-- remaining hypothesis refers to determinants, inverses or eigenvalues.
namespace OMA.R_mo_514613_R3_H2_R2
open OMA.S_mo_514613 Matrix Finset

lemma four : (A 4).det ≠ 0 := by
  intro bad
  obtain ⟨v,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have hh (i : Fin 4) := congrFun h i
  have a := hh 0
  have b := hh 1
  have c := hh 2
  have d := hh 3
  norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ] at a b c d
  apply ne
  funext i
  rw [c, zero_add] at d
  rw [b, add_zero] at a
  fin_cases i
  · exact c
  · exact d
  · exact a
  · exact b

/-- The old minor is invertible. A combination of the new rows that
vanishes off the leading column and is nonzero there suffices. -/
lemma border {n : ℕ} (old : (A n).det ≠ 0) (q : Fin (n+1) → ℚ)
    (head : (∑ i, q i * A (n+1) i 0) ≠ 0)
    (rest : ∀ j : Fin n, (∑ i, q i * A (n+1) i j.succ) = 0) :
    (A (n+1)).det ≠ 0 := by
  intro bad
  obtain ⟨v,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have hz : (∑ j, (∑ i, q i * A (n+1) i j) * v j) = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ i, q i * ((A (n+1)) *ᵥ v) i) = 0
    simp [h]
  rw [Fin.sum_univ_succ] at hz
  simp only [rest, zero_mul, sum_const_zero, add_zero] at hz
  have zero := (mul_eq_zero.mp hz).resolve_left head
  have sub : A n *ᵥ (fun i => v i.succ) = 0 := by
    funext i
    have eq := congrFun h i.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, zero, mul_zero, zero_add] at eq
    simpa [Matrix.mulVec, dotProduct, A, Fin.val_succ] using eq
  have tail := Matrix.eq_zero_of_mulVec_eq_zero old sub
  apply ne
  funext i
  refine Fin.cases zero (fun j => ?_) i
  exact congrFun tail j

/-- A zero leading column combination with nonzero leading coefficient
gives a kernel vector by symmetry. -/
lemma singular {n : ℕ} (q : Fin (n+1) → ℚ) (hq : q 0 ≠ 0)
    (all : ∀ j : Fin (n+1), (∑ i, q i * A (n+1) i j) = 0) :
    (A (n+1)).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨q, fun h => hq (congrFun h 0), ?_⟩
  funext j
  change (∑ i, A (n+1) j i * q i) = 0
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (all j)
  rw [mul_comm]
  have e : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
  simp [A,e]

/-- Adjoining zero and reflecting around the new endpoint turns a
residual at x into the old residual at n+1-x. -/
lemma reflect {n : ℕ} (t : ℤ → ℚ) (symm : ∀ x, t (-x) = t x)
    (q : Fin (n+1) → ℚ) (a b : ℚ) :
    let r := fun x : ℤ => ∑ j, q j * t (x-j.val)
    ∃ Q : Fin (n+2) → ℚ, Q 0 = a * q 0 ∧
      ∀ x : ℤ, (∑ j, Q j * t (x-j.val)) =
        a * r x - b * r (n+1-x) := by
  intro r
  let u : Fin (n+2) → ℚ := Fin.snoc (α := fun _ => ℚ) q 0
  have lift (x : ℤ) : (∑ i, u i * t (x-i.val)) = r x := by
    rw [Fin.sum_univ_castSucc]
    simp [u,r]
  have rev (x : ℤ) : (∑ i : Fin (n+2), u i.rev * t (x-i.val)) = r (n+1-x) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (n+2) => u i.rev * t (x-i.val)),
      ← lift]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [show x - (i.rev.val : ℤ) = -(↑n+1-x-i.val) by rw [Fin.val_rev]; omega, symm]
  refine ⟨fun i => a * u i - b * u i.rev, ?_, ?_⟩
  · have h0 : u 0 = q 0 := Fin.snoc_castSucc (α := fun _ => ℚ) 0 q 0
    have hl : u (Fin.last (n+1)) = 0 := Fin.snoc_last (α := fun _ => ℚ) _ _
    simp [h0,hl]
  · intro x
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, lift, rev]


/-- To pass to the next size, multiply by the constant left residual
and subtract the reflected vector times the constant right residual.
The first and last residuals of the new combination are then determined. -/
lemma advance {n : ℕ} {t : ℤ → ℚ} (even : ∀ x, t (-x) = t x)
    (f g : ℕ → ℚ) (q : Fin (n+1) → ℚ)
    (lead : q 0 ≠ 0) (good : f 0 ≠ 0)
    (left : ∀ i : ℕ, (∑ j, q j * t (- (i:ℤ)-j.val)) = f i)
    (right : ∀ i : ℕ, (∑ j, q j * t ((n:ℤ)+1+i-j.val)) = g i)
    (middle : ∀ i : ℤ, 1 ≤ i → i ≤ n → (∑ j, q j * t (i-j.val)) = 0) :
    ∃ Q : Fin (n+2) → ℚ, Q 0 ≠ 0 ∧
      (∀ i : ℕ, (∑ j, Q j * t (- (i:ℤ)-j.val)) = f 0*f i - g 0*g i) ∧
      (∀ i : ℕ, (∑ j, Q j * t ((↑(n+1:ℕ):ℤ)+1+i-j.val)) =
        f 0*g (i+1) - g 0*f (i+1)) ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ (↑(n+1:ℕ):ℤ) → (∑ j, Q j * t (i-j.val)) = 0) := by
  obtain ⟨Q,hQ,e⟩ := reflect t even q (f 0) (g 0)
  dsimp only at e
  refine ⟨Q, by rw [hQ]; exact mul_ne_zero good lead, ?_, ?_, ?_⟩
  · intro i
    rw [e, left, sub_neg_eq_add, right]
  · intro i
    rw [e, show (↑(n+1:ℕ):ℤ)+1+i = (n:ℤ)+1+↑(i+1:ℕ) by omega,
      sub_add_cancel_left, left, right]
  · intro i l u
    rw [e]
    by_cases last : i = (n:ℤ)+1
    · have a := right 0
      have b := left 0
      simp only [Nat.cast_zero, add_zero, neg_zero] at a b
      rw [last, sub_self, a, b, mul_comm]
      ring
    rw [middle i l (by omega), middle _ (by omega) (by omega)]
    ring

lemma heads {n : ℕ} (t : ℤ → ℚ)
    (rule : ∀ i : ℤ, t i = if i.natAbs.Prime then (1:ℚ) else 0)
    (q : Fin (n+1) → ℚ) (lead : q 0 ≠ 0) (old : (A n).det ≠ 0)
    (middle : ∀ i : ℤ, 1 ≤ i → i ≤ n → (∑ j, q j * t (i-j.val)) = 0) :
    (A (n+1)).det ≠ 0 ↔ (∑ j, q j * t (-(↑(0:ℕ):ℤ)-j.val)) ≠ 0 := by
  have val (x : Fin (n+1)) :
      (∑ j, q j * A (n+1) j x) = ∑ j, q j * t ((x.val:ℤ)-j.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have e : ((x : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (x : ℤ)).natAbs := by omega
    simp [A, rule,e]
  have rest (x : Fin n) : (∑ j, q j * A (n+1) j x.succ) = 0 := by
    rw [val]
    exact middle _ (by simp) (by rw [Fin.val_succ]; omega)
  have first := val 0
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero] at first ⊢
  rw [← first]
  constructor
  · intro hd hz
    apply hd
    exact singular q lead (Fin.cases hz rest)
  · exact fun hz => border old q hz rest

lemma initial (t : ℤ → ℚ)
    (rule : ∀ x, t x = if x.natAbs.Prime then (1:ℚ) else 0) :
    let r (x : ℤ) := t x - t (x-1) + t (x-2) + t (x-3) - t (x-4)
    r 0 = 2 ∧ ∃ q : Fin (4+1) → ℚ, q 0 ≠ 0 ∧
      (∀ x : ℤ, (∑ j, q j * t (x-j.val)) = r x) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ (4:ℕ) → (∑ j, q j * t (x-j.val)) = 0) := by
  intro r
  let q : Fin (4+1) → ℚ := ![1,-1,1,1,-1]
  have e (x : ℤ) : (∑ j, q j * t (x-j.val)) = r x := by
    norm_num [q,r,Fin.sum_univ_succ]
    ring
  refine ⟨by norm_num [r,rule], q, by simp [q], e, ?_⟩
  intro x l u
  rw [e]
  norm_num at u
  interval_cases x <;> norm_num [r,rule]

/-- The head is a certificate for the next principal minor. Iterate
using only two sequences of rational numbers and their left shifts. -/
lemma finite_criterion (t : ℤ → ℚ)
    (rule : ∀ x, t x = if x.natAbs.Prime then (1:ℚ) else 0)
    (s : ℕ → (ℕ → ℚ) × (ℕ → ℚ))
    (init :
      let r (x : ℤ) := t x - t (x-1) + t (x-2) + t (x-3) - t (x-4)
      s 0 = (fun i : ℕ => r (-(i:ℤ)), fun i : ℕ => r (5+i)))
    (step : ∀ i, let a := (s i).1; let b := (s i).2
      s (i+1) = (fun j => a 0*a j-b 0*b j, fun j => a 0*b (j+1)-b 0*a (j+1)))
    : ∀ L : ℕ, (∀ j < L, (s j).1 0 ≠ 0) ↔
      (∀ j ≤ L, (A (4+j)).det ≠ 0) := by
  have even (x : ℤ) : t (-x) = t x := by simp [rule]
  have witness (i : ℕ) (nz : ∀ j < i, (s j).1 0 ≠ 0) :
      (A (4+i)).det ≠ 0 ∧
      ∃ q : Fin (4+i+1) → ℚ, q 0 ≠ 0 ∧
        (∀ j : ℕ, (∑ l, q l * t (-(j:ℤ)-l.val)) = (s i).1 j) ∧
        (∀ j : ℕ, (∑ l, q l * t ((↑(4+i:ℕ):ℤ)+1+j-l.val)) = (s i).2 j) ∧
        (∀ j : ℤ, 1 ≤ j → j ≤ (↑(4+i:ℕ):ℤ) → (∑ l, q l * t (j-l.val)) = 0) := by
    induction i with
    | zero =>
      obtain ⟨_,q,hq,e,h⟩ := initial t rule
      refine ⟨four,q,hq,?_,?_,h⟩
      · intro j
        rw [init]
        exact e _
      · intro j
        rw [init]
        simpa using e (5+j)
    | succ i ih =>
      obtain ⟨hd,q,lead,l,r,z⟩ := ih (fun j h => nz j (by omega))
      have next := (heads t rule q lead hd z).mpr (by rw [l]; exact nz i (by omega))
      obtain ⟨Q,lead',l',r',z'⟩ := advance even (s i).1 (s i).2 q lead (nz i (by omega)) l r z
      refine ⟨next,Q,lead',?_,?_,z'⟩
      · rw [step]
        exact l'
      · rw [step]
        exact r'
  intro L
  constructor
  · intro nz j hj
    exact (witness j (fun i h => nz i (by omega))).1
  · intro dets j hj
    induction j using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨hd,q,lead,l,_,z⟩ := witness i (fun j h => ih j h (by omega))
      have next := (heads t rule q lead hd z).mp (dets (i+1) (by omega))
      rwa [l] at next

/-- The two leading residuals are never equal. -/
def H1 : Prop :=
  let t (x : ℤ) : ℚ := if x.natAbs.Prime then 1 else 0
  let r (x : ℤ) := t x - t (x-1) + t (x-2) + t (x-3) - t (x-4)
  let start := (fun i : ℕ => r (-(i:ℤ)), fun i : ℕ => r (5+i))
  let step (v : (ℕ → ℚ) × (ℕ → ℚ)) :=
    (fun j : ℕ => v.1 0*v.1 j-v.2 0*v.2 j,
     fun j : ℕ => v.1 0*v.2 (j+1)-v.2 0*v.1 (j+1))
  ∀ i : ℕ, (step^[i] start).1 0 ≠ (step^[i] start).2 0

/-- The two leading residuals are never additive inverses. -/
def H2 : Prop :=
  let t (x : ℤ) : ℚ := if x.natAbs.Prime then 1 else 0
  let r (x : ℤ) := t x - t (x-1) + t (x-2) + t (x-3) - t (x-4)
  let start := (fun i : ℕ => r (-(i:ℤ)), fun i : ℕ => r (5+i))
  let step (v : (ℕ → ℚ) × (ℕ → ℚ)) :=
    (fun j : ℕ => v.1 0*v.1 j-v.2 0*v.2 j,
     fun j : ℕ => v.1 0*v.2 (j+1)-v.2 0*v.1 (j+1))
  ∀ i : ℕ, (step^[i] start).1 0 ≠ -(step^[i] start).2 0

/-- The new leading value factors as the product of the sum and the
difference of the old leading values. The computation starts at size 4
because the three smaller matrices are singular. -/
theorem main : H1 → H2 → OMA.R_mo_514613_R3.H2 := by
  intro first second n hn
  let t (x : ℤ) : ℚ := if x.natAbs.Prime then 1 else 0
  let r (x : ℤ) := t x - t (x-1) + t (x-2) + t (x-3) - t (x-4)
  let start := (fun i : ℕ => r (-(i:ℤ)), fun i : ℕ => r (5+i))
  let step (v : (ℕ → ℚ) × (ℕ → ℚ)) :=
    (fun j : ℕ => v.1 0*v.1 j-v.2 0*v.2 j,
     fun j : ℕ => v.1 0*v.2 (j+1)-v.2 0*v.1 (j+1))
  let s (i : ℕ) := step^[i] start
  have update (i : ℕ) : s (i+1) = step (s i) := Function.iterate_succ_apply' _ _ _
  have nz (i : ℕ) : (s i).1 0 ≠ 0 := by
    cases i with
    | zero =>
      change r (- (↑(0:ℕ):ℤ)) ≠ 0
      have e : r 0 = 2 := (initial t (fun _ => rfl)).1
      rw [Nat.cast_zero, neg_zero, e]
      norm_num
    | succ i =>
      rw [update]
      change (s i).1 0 * (s i).1 0 - (s i).2 0 * (s i).2 0 ≠ 0
      rw [show ∀ a b : ℚ, a*a-b*b = (a-b)*(a+b) from fun a b => by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (first i))
        (fun h => second i (eq_neg_of_add_eq_zero_left h))
  have all := (finite_criterion t (fun _ => rfl) s rfl update (n-4)).mp
    (fun i _ => nz i) (n-4) le_rfl
  rwa [show 4+(n-4)=n by omega] at all

end OMA.R_mo_514613_R3_H2_R2
