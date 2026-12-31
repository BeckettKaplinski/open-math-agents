import OMAReductions.R_mansour_conjecture_R2_H2_R1

-- Credit: @iKzN

/-!
It suffices to capture a fixed positive mass on exactly balanced DNFs.
First discard rare terms to get polynomially many active coordinates.
On their cube one can cut the larger truth class down to the required
size with a decision list. Either add points or remove points, so that
the change of bias controls the entire squared distance. Use Bessel
twice on the very same set of frequencies, without a dimension factor.
-/

namespace OMA.R_mansour_conjecture_R2_H2_R1_H2_R1
open OMA.S_mansour_conjecture Finset

/-- Drop terms so that only polynomially many coordinates matter,
with an arbitrarily small one-sided change of bias. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∀ (n : ℕ) (u : List (List (Fin n × Bool))),
    2 ≤ u.length →
    ∃ (v : List (List (Fin n × Bool))) (A : Finset (Fin n)),
      v.length ≤ u.length ∧ A.card ≤ u.length^d ∧
      (∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → evalDNF v x = evalDNF v y) ∧
      (∀ x, evalDNF v x = true → evalDNF u x = true) ∧
      fourierCoeff (evalDNF v) ∅ ≤ fourierCoeff (evalDNF u) ∅ + η

/-- Exact correction on an active cube by a one-sided change. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : List (List (Fin n × Bool))) (A : Finset (Fin n)),
    A.Nonempty → (∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → evalDNF v x = evalDNF v y) →
    ∃ w : List (List (Fin n × Bool)),
      2 ≤ w.length ∧ w.length ≤ 2*(v.length+1)*(A.card+1) ∧
      fourierCoeff (evalDNF w) ∅ = 0 ∧
      ((∀ x, evalDNF v x = true → evalDNF w x = true) ∨
       (∀ x, evalDNF w x = true → evalDNF v x = true))

/-- The constant mode is zero. Only one fixed positive spectral
mass is required, with no free error parameter. -/
def H3 : Prop :=
  ∃ (γ : ℝ) (c : ℕ), 0 < γ ∧
    ∀ (n : ℕ) (w : List (List (Fin n × Bool))), 2 ≤ w.length →
      fourierCoeff (evalDNF w) ∅ = 0 →
      ∃ D : Finset (Finset (Fin n)), D.card ≤ w.length ^ c ∧
        γ ≤ ∑ i ∈ D, fourierCoeff (evalDNF w) i ^ 2

lemma vanish {n : ℕ} (S T : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (ht : i ∉ T) :
    ∑ x : Fin n → Bool, walshChar S x * walshChar T x = 0 := by
  let flip := fun x : Fin n → Bool => Function.update x i (!x i)
  have inv : Function.Involutive flip := fun x => by simp [flip]
  have same (U : Finset (Fin n)) (h : i ∉ U) (x) : walshChar U (flip x) = walshChar U x := by
    apply prod_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => h (e ▸ hj)
    rw [show flip x j = x j from Function.update_of_ne ne _ _]
  have neg (x) : walshChar S (flip x) = -walshChar S x := by
    have eq := same (S.erase i) (notMem_erase i S) x
    unfold walshChar at eq ⊢
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (fun j => pmOne (x j)) hi,eq]
    have at_i : pmOne (flip x i) = -pmOne (x i) := by
      simp only [flip,Function.update_self]
      cases x i <;> norm_num [pmOne]
    rw [at_i,mul_neg]
  let F := fun x => walshChar S x * walshChar T x
  have eq : ∑ x, F (flip x) = ∑ x, F x :=
    (Equiv.ofBijective flip inv.bijective).sum_comp F
  simp only [F,neg,same T ht,neg_mul,sum_neg_distrib] at eq
  linarith

private lemma orth {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
      if S = T then (2:ℝ)^n else 0 := by
  split_ifs with h
  · subst T
    have unit (x : Fin n → Bool) : walshChar S x * walshChar S x = 1 := by
      unfold walshChar
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases x i <;> norm_num [pmOne]
    simp [unit]
  by_cases sub : S ⊆ T
  · obtain ⟨i,hi,hs⟩ := not_subset.mp (show ¬ T ⊆ S from fun rev => h (Subset.antisymm sub rev))
    simpa only [mul_comm] using vanish T S i hi hs
  obtain ⟨i,hi,ht⟩ := not_subset.mp sub
  exact vanish S T i hi ht

private lemma bessel {n : ℕ} (D : Finset (Finset (Fin n))) (h : (Fin n → Bool) → ℝ)
    (a : Finset (Fin n) → ℝ)
    (ha : ∀ i, ∑ x, h x * walshChar i x = (2:ℝ)^n * a i) :
    (2:ℝ)^n * ∑ i ∈ D, a i^2 ≤ ∑ x, h x ^ 2 := by
  let z := fun x => ∑ i ∈ D, a i * walshChar i x
  have isot (i) (hi : i ∈ D) : ∑ x, z x * walshChar i x = (2:ℝ)^n * a i := by
    unfold z
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,orth,mul_ite,mul_zero]
    rw [sum_ite_eq',if_pos hi,mul_comm]
  have diff : ∑ x, (h x-z x)*z x = 0 := by
    conv_lhs =>
      arg 2
      ext x
      rhs
      unfold z
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    simp only [mul_left_comm (h _ - z _) (a i),← mul_sum,sub_mul,sum_sub_distrib,
      ha,isot i hi,sub_self,mul_zero]
  have hz : ∑ x, h x * z x = (2:ℝ)^n * ∑ i ∈ D, a i^2 := by
    unfold z
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [mul_left_comm (h _) (a i),← mul_sum,ha]
    ring
  have pos := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (h x-z x))
  simp only [sub_mul,sum_sub_distrib,← sq] at diff
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at pos
  linarith only [pos,hz,diff]

private lemma comparable {n : ℕ} (f g : (Fin n → Bool) → Bool)
    (ord : ∀ x, f x = true → g x = true)
    (D : Finset (Finset (Fin n))) :
    fourierCoeff g ∅ ≤ fourierCoeff f ∅ ∧
    ∑ i ∈ D, (fourierCoeff f i - fourierCoeff g i)^2 ≤
      2 * (fourierCoeff f ∅ - fourierCoeff g ∅) := by
  let h := fun x => pmOne (f x) - pmOne (g x)
  let a := fun i => fourierCoeff f i - fourierCoeff g i
  have ha (i) : ∑ x, h x * walshChar i x = (2:ℝ)^n * a i := by
    unfold h a OMA.S_mansour_conjecture.fourierCoeff
    simp only [sub_mul,sum_sub_distrib]
    rw [← sub_div,mul_div_cancel₀ _ (by positivity)]
  have sqh (x) : h x^2 = 2*h x := by
    have := ord x
    unfold h
    revert this
    cases f x <;> cases g x <;> norm_num [pmOne]
  have z : ∑ x, h x^2 = 2*((2:ℝ)^n * a ∅) := by
    rw [← ha]
    simp only [sqh,show ∀ x : Fin n → Bool, walshChar ∅ x = 1 by simp [walshChar],
      mul_one,mul_sum]
  have bd := (bessel D h a ha).trans_eq z
  rw [mul_left_comm] at bd
  have le : ∑ i ∈ D, a i^2 ≤ 2*a ∅ := le_of_mul_le_mul_left bd (by positivity)
  have nonneg := (sum_nonneg (s:=D) (fun i _ => sq_nonneg (a i))).trans le
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg (by norm_num)),le⟩

private lemma transfer {n : ℕ} (f g : (Fin n → Bool) → Bool) (D : Finset (Finset (Fin n))) :
    ∑ i ∈ D, fourierCoeff g i ^ 2 ≤ 2 * ∑ i ∈ D, fourierCoeff f i ^ 2 +
      2 * ∑ i ∈ D, (fourierCoeff f i - fourierCoeff g i)^2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (2*fourierCoeff f i - fourierCoeff g i)]

private lemma active {n : ℕ} (A : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (dep : ∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → f x = f y)
    (sm : |fourierCoeff f ∅| < 1) : A.Nonempty := by
  by_contra! h
  let b := f (fun _ => false)
  have all (x) : f x = b := dep x _ (by simp [h])
  have eq : fourierCoeff f ∅ = pmOne b := by
    unfold OMA.S_mansour_conjecture.fourierCoeff
    rw [div_eq_iff (by positivity)]
    simp [walshChar,all,mul_comm]
  rw [eq] at sm
  have one : |pmOne b| = 1 := by cases b <;> norm_num [pmOne]
  linarith only [sm,one]

private lemma size_bound {t s k d : ℕ} (ht : 2 ≤ t) (hs : s ≤ t) (hk : k ≤ t^d) :
    2*(s+1)*(k+1) ≤ t^(d+4) := by
  have pos : 1 ≤ t^d := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2*(2*t)*(2*t^d) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = t^d * (8*t) := by ring
    _ ≤ t^d * t^4 := by
      have h := Nat.pow_le_pow_left ht 3
      rw [show t^4 = t^3*t by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = _ := (pow_add _ _ _).symm

theorem main : H1 → H2 → H3 → OMA.R_mansour_conjecture_R2_H2_R1.H2 := by
  intro trim balance pos
  obtain ⟨γ,c,hγ,win⟩ := pos
  let δ : ℝ := min (1/4) (γ/32)
  have hd : 0 < δ := by unfold δ; positivity
  have sm : δ ≤ 1/4 := min_le_left _ _
  have gap : δ ≤ γ/32 := min_le_right _ _
  obtain ⟨d,shrink⟩ := trim δ hd
  refine ⟨δ,(d+4)*c,hd,?_⟩
  intro n u hu ha
  obtain ⟨v,A,sv,sa,dep,sub,b⟩ := shrink n u hu
  have a := (comparable _ _ sub ∅).1
  have lo : -δ ≤ fourierCoeff (evalDNF v) ∅ := (abs_le.mp ha).1.trans a
  have hi : fourierCoeff (evalDNF v) ∅ ≤ 2*δ := by linarith only [b,(abs_le.mp ha).2]
  have ne := active A (evalDNF v) dep (by rw [abs_lt]; constructor <;> linarith only [lo,hi,sm])
  obtain ⟨w,hw,sw,zero,rel⟩ := balance n v A ne dep
  obtain ⟨D,s,mass⟩ := win n w hw zero
  refine ⟨D,?_,?_⟩
  · rw [pow_mul]
    exact s.trans (Nat.pow_le_pow_left (sw.trans (size_bound hu sv sa)) _)
  have diff : ∑ i ∈ D, (fourierCoeff (evalDNF v) i - fourierCoeff (evalDNF w) i)^2 ≤
      4*δ := by
    rcases rel with h|h
    · exact (comparable _ _ h D).2.trans (by linarith only [zero,hi])
    have rev := (comparable _ _ h D).2.trans (show
        2*(fourierCoeff (evalDNF w) ∅-fourierCoeff (evalDNF v) ∅) ≤ 4*δ by
          linarith only [zero,lo,hd])
    have eq (i : Finset (Fin n)) :
        (fourierCoeff (evalDNF w) i - fourierCoeff (evalDNF v) i)^2 =
        (fourierCoeff (evalDNF v) i - fourierCoeff (evalDNF w) i)^2 := by ring
    simpa only [eq] using rev
  have du := (comparable _ _ sub D).2
  have use_u := transfer (evalDNF u) (evalDNF v) D
  have swap (i : Finset (Fin n)) :
      (fourierCoeff (evalDNF u) i - fourierCoeff (evalDNF v) i)^2 =
      (fourierCoeff (evalDNF v) i - fourierCoeff (evalDNF u) i)^2 := by ring
  simp only [swap] at use_u
  linarith only [mass,transfer (evalDNF v) (evalDNF w) D,diff,du,b,use_u,gap,hd]

end OMA.R_mansour_conjecture_R2_H2_R1_H2_R1
