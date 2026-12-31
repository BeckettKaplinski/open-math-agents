import OMAStatements.S_mo_469165_c2
open Finset Matrix
open OMA.S_mo_469165_c2
noncomputable section
namespace GridProof
variable {n : ℕ}

def valR (f : Cell n → ℝ) (r : Row n) : ℝ :=
  if r.1 then rect f r.2.1 r.2.2 else -rect f r.2.1 r.2.2

lemma feasible (f : Cell n → ℝ) : admissible f ↔ ∀ r, valR f r ≤ rhs r := by
  constructor
  · rintro ⟨h,h'⟩ ⟨b,S,U⟩
    have a := abs_le.mp (h' S U)
    cases b <;> simp only [valR, rhs, Bool.false_eq_true, ↓reduceIte] <;>
      split <;> first | (rename_i e; simp [e.1,e.2,h]) | linarith
  · intro h
    constructor
    · have a := h (true,univ,univ)
      have b := h (false,univ,univ)
      simp [valR,rhs] at a b
      linarith
    · intro S U
      have a := h (true,S,U)
      have b := h (false,S,U)
      simp [valR,rhs] at a b
      rw [abs_le]
      split_ifs at * <;> constructor <;> linarith

lemma rowEval (I : Finset (Row n)) (f : Cell n → ℝ) (r : Row n) :
    (rows I).mulVec f r = if r ∈ I then valR f r else 0 := by
  rcases r with ⟨b,S,U⟩
  by_cases h : (b,S,U) ∈ I
  · cases b <;> simp_all [mulVec, dotProduct, rows, valR, rect, ite_mul,
      ← sum_filter, ← sum_neg_distrib] <;> congr 1 <;> ext <;> simp
  · simp [mulVec, dotProduct, rows, h]

lemma shift (f d : Cell n → ℝ) (t : ℝ) (r : Row n) :
    valR (f + t • d) r = valR f r + t * valR d r := by
  simp only [valR, rect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  split <;> ring


def tight (f : Cell n → ℝ) := univ.filter fun r => valR f r = rhs r

@[simp] lemma memT (f : Cell n → ℝ) (r : Row n) :
    r ∈ tight f ↔ valR f r = rhs r := by simp [tight]

lemma improve (T : Finset (Cell n)) (f d : Cell n → ℝ) (hf : admissible f)
    (hd : ∀ r ∈ tight f, valR d r = 0) (hs : 0 ≤ ∑ p ∈ T, d p) (hne : d ≠ 0) :
    ∃ g, admissible g ∧ (∑ p ∈ T, f p) ≤ ∑ p ∈ T, g p ∧ tight f ⊂ tight g := by
  let P := univ.filter fun r => 0 < valR d r
  have hp : P.Nonempty := by
    by_contra h
    apply hne
    ext ⟨i,j⟩
    have a (r : Row n) : valR d r ≤ 0 := le_of_not_gt fun e =>
      h ⟨r, mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have b := a (true,{i},{j})
    have c := a (false,{i},{j})
    simp [valR,rect] at b c
    simp only [Pi.zero_apply]
    linarith
  let ratio := fun r => (rhs r - valR f r) / valR d r
  obtain ⟨r,hr,hm⟩ := exists_min_image P ratio hp
  have hr' := (mem_filter.mp hr).2
  have hb := (feasible f).mp hf
  have ht : 0 ≤ ratio r := div_nonneg (sub_nonneg.mpr (hb r)) hr'.le
  refine ⟨f + ratio r • d, (feasible _).mpr ?_, ?_, ?_⟩
  · intro q
    rw [shift]
    by_cases h : 0 < valR d q
    · have e := (le_div_iff₀ h).mp (hm q (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h))).trans (hb q)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht hs)
  · constructor
    · intro q hq
      rw [memT, shift, hd q hq, mul_zero, add_zero]
      exact (memT _ _).mp hq
    · intro h
      have e : r ∈ tight (f + ratio r • d) := by
        rw [memT, shift, show ratio r = (rhs r - valR f r) / valR d r from rfl, div_mul_cancel₀ _ hr'.ne']
        ring
      exact hr'.ne' (hd r (h e))

lemma vertex (T : Finset (Cell n)) (x : Cell n → ℝ) (hx : admissible x) :
    ∃ I, admissible (candidate I) ∧ (∑ p ∈ T, x p) ≤ ∑ p ∈ T, candidate I p := by
  classical
  let good := fun f : Cell n → ℝ => admissible f ∧ (∑ p ∈ T, x p) ≤ ∑ p ∈ T, f p
  let C := univ.filter fun I => ∃ f, good f ∧ tight f = I
  have hc : C.Nonempty := ⟨tight x, mem_filter.mpr ⟨mem_univ _,x,⟨hx,le_rfl⟩,rfl⟩⟩
  obtain ⟨I,hi,hm⟩ := exists_max_image C Finset.card hc
  obtain ⟨f,hf,rfl⟩ := (mem_filter.mp hi).2
  let A := rows (tight f)
  have ker (d : Cell n → ℝ) (hd : A.mulVec d = 0) (hs : 0 ≤ ∑ p ∈ T, d p) : d = 0 := by
    by_contra hne
    have hz (r) (hr : r ∈ tight f) : valR d r = 0 := by
      simpa [A,rowEval,hr] using congrFun hd r
    obtain ⟨g,hg,he,ht⟩ := improve T f d hf.1 hz hs hne
    exact (card_lt_card ht).not_ge (hm _ (mem_filter.mpr
      ⟨mem_univ _,g,⟨hg,hf.2.trans he⟩,rfl⟩))
  have inj : Function.Injective (Aᴴ * A).mulVec := by
    intro u v huv
    have hd := (conjTranspose_mul_self_mulVec_eq_zero A (u-v)).mp
      (by rw [mulVec_sub, huv, sub_self])
    rcases le_total 0 (∑ p ∈ T, (u-v) p) with h|h
    · exact sub_eq_zero.mp (ker _ hd h)
    · have e := ker (-(u-v)) (by rw [mulVec_neg,hd,neg_zero])
        (by simpa only [Pi.neg_apply,sum_neg_distrib,neg_nonneg] using h)
      exact sub_eq_zero.mp (neg_eq_zero.mp e)
  have unit := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)
  have he : Aᴴ.mulVec rhs = Aᴴ.mulVec (A.mulVec f) := by
    ext p
    apply sum_congr rfl
    intro r _
    by_cases h : r ∈ tight f
    · rw [show A.mulVec f r = rhs r by rw [show A = rows (tight f) from rfl,
        rowEval, if_pos h, (memT _ _).mp h]]
    · simp [A,conjTranspose_apply,rows,h,-memT]
  refine ⟨tight f, ?_⟩
  have eq : candidate (tight f) = f := by
    change (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ rhs) = f
    rw [he, mulVec_mulVec f Aᴴ A, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec]
  rw [eq]
  exact hf

lemma posBound (f : Cell n → ℝ) (T : Finset (Cell n)) :
    (∑ p ∈ T, f p) ≤ positiveSum f := by
  unfold positiveSum
  rw [sum_filter]
  calc
    _ ≤ ∑ p ∈ T, if 0 < f p then f p else 0 := by
      apply sum_le_sum
      intro p _
      split <;> simp_all
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro i _ _
      split <;> first | exact le_rfl | positivity)

lemma greatest (n : ℕ) :
    IsGreatest {x : ℝ | ∃ (f : Cell n → ℝ) (T : Finset (Cell n)),
      admissible f ∧ (∑ p ∈ T, f p) = x} (maximumValue n) := by
  classical
  let score := fun I : Finset (Row n) =>
    if admissible (candidate I) then positiveSum (candidate I) else 0
  have ne : (univ : Finset (Finset (Row n))).Nonempty := ⟨∅,mem_univ _⟩
  constructor
  · obtain ⟨I,_,he⟩ := exists_mem_eq_sup' ne score
    change maximumValue n = score I at he
    rw [he]
    unfold score
    split
    · rename_i h
      exact ⟨candidate I,univ.filter fun p => 0 < candidate I p,h,rfl⟩
    · exact ⟨0,∅,by simp [admissible,rect],by simp⟩
  · rintro _ ⟨f,T,hf,rfl⟩
    obtain ⟨I,hi,he⟩ := vertex T f hf
    refine he.trans ((posBound _ _).trans ?_)
    have h : score I ≤ maximumValue n := le_sup' score (mem_univ I)
    simpa [score,hi] using h

/- 随机符号和的二阶矩为 v，四阶矩至多为 3v²。
   在每一步对两种符号取平均，直接归纳下界。 -/
def pot (s x v : ℝ) : ℝ :=
  (4*s^2*(x^2+v) - (x^4+6*x^2*v+3*v^2)) / (4*s^3)

lemma step (s x v a : ℝ) (hs : 0 ≤ s) :
    2 * pot s x (a^2+v) ≤ pot s (x+a) v + pot s (x-a) v := by
  unfold pot
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [show 0 ≤ a^4 by positivity]

lemma terminal (s x : ℝ) (hs : 0 ≤ s) : pot s x 0 ≤ |x| := by
  rcases hs.eq_or_lt with h|h
  · simp [pot,← h]
  have e : pot s x 0 = pot s |x| 0 := by
    simp [pot,sq_abs,show |x|^4 = x^4 by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]]
  rw [e,pot,div_le_iff₀ (by positivity : 0 < 4*s^3)]
  have h1 : 0 ≤ |x| * ((|x|-6/5*s)^2 * (|x|+12/5*s) +
      8/25*s^2*|x| + 68/125*s^3) := by positivity
  linarith only [h1]

lemma initial (s : ℝ) (hs : 0 ≤ s) : pot s 0 (s^2) = s/4 := by
  rcases hs.eq_or_lt with h|h
  · simp [pot,← h]
  unfold pot
  field_simp
  ring

def part (f : Cell n → ℝ) (S U : Finset (Fin n)) (i : Fin n) : ℝ :=
  (∑ j ∈ S, f (i,j)) - ∑ j ∈ U, f (i,j)

lemma absPart (f : Cell n → ℝ) (hf : admissible f) (S U : Finset (Fin n)) :
    ∑ i, |part f S U i| ≤ 4 := by
  have hb (V : Finset (Fin n)) : |∑ i ∈ V, part f S U i| ≤ 2 := by
    simp only [part,sum_sub_distrib]
    have a := abs_le.mp (hf.2 V S)
    have b := abs_le.mp (hf.2 V U)
    simp only [rect,sum_product] at a b
    rw [abs_le]
    constructor <;> linarith
  let P := fun i => 0 ≤ part f S U i
  rw [← sum_filter_add_sum_filter_not univ P]
  have a := (abs_le.mp (hb (univ.filter P))).2
  have b := (abs_le.mp (hb (univ.filter fun i => ¬ P i))).1
  have e : (∑ i ∈ univ.filter P, |part f S U i|) =
      ∑ i ∈ univ.filter P, part f S U i :=
    sum_congr rfl fun i h => abs_of_nonneg (mem_filter.mp h).2
  have e' : (∑ i ∈ univ.filter (fun i => ¬ P i), |part f S U i|) =
      ∑ i ∈ univ.filter (fun i => ¬ P i), -part f S U i :=
    sum_congr rfl fun i h => abs_of_neg (not_le.mp (mem_filter.mp h).2)
  rw [e,e',sum_neg_distrib]
  linarith

def lengthR (f : Cell n → ℝ) (i : Fin n) := Real.sqrt (∑ j, f (i,j)^2)

lemma signs (f : Cell n → ℝ) (hf : admissible f) (V S U : Finset (Fin n))
    (hS : Disjoint V S) (hU : Disjoint V U) :
    ∑ i, pot (lengthR f i) (part f S U i) (∑ j ∈ V, f (i,j)^2) ≤ 4 := by
  induction V using Finset.induction_on generalizing S U with
  | empty =>
    simp only [sum_empty]
    exact (sum_le_sum fun i _ => terminal _ _ (Real.sqrt_nonneg _)).trans (absPart f hf S U)
  | @insert j V hj ih =>
    rw [disjoint_insert_left] at hS hU
    have a := ih (insert j S) U (disjoint_insert_right.mpr ⟨hj,hS.2⟩) hU.2
    have b := ih S (insert j U) hS.2 (disjoint_insert_right.mpr ⟨hj,hU.2⟩)
    have e (i : Fin n) : part f (insert j S) U i = part f S U i + f (i,j) := by
      rw [part,part,sum_insert hS.1]; ring
    have e' (i : Fin n) : part f S (insert j U) i = part f S U i - f (i,j) := by
      rw [part,part,sum_insert hU.1]; ring
    simp only [e] at a
    simp only [e'] at b
    simp only [sum_insert hj]
    have c := sum_le_sum (s := univ) fun i _ =>
      step (lengthR f i) (part f S U i) (∑ k ∈ V, f (i,k)^2) (f (i,j)) (Real.sqrt_nonneg _)
    rw [← mul_sum,sum_add_distrib] at c
    linarith

lemma lengths (f : Cell n → ℝ) (hf : admissible f) : ∑ i, lengthR f i ≤ 16 := by
  have a := signs f hf univ ∅ ∅ (by simp) (by simp)
  have e (i : Fin n) : pot (lengthR f i) (part f ∅ ∅ i) (∑ j, f (i,j)^2) =
      lengthR f i / 4 := by
    have h : (lengthR f i)^2 = ∑ j, f (i,j)^2 := Real.sq_sqrt (by positivity)
    simpa only [h,part,sum_empty,sub_zero] using initial (lengthR f i) (Real.sqrt_nonneg _)
  simp only [e,← sum_div] at a
  linarith

lemma rowL1 (f : Cell n → ℝ) (i : Fin n) :
    ∑ j, |f (i,j)| ≤ Real.sqrt n * lengthR f i := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun j => |f (i,j)|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sq_abs] at h
  have e : 0 ≤ ∑ j, f (i,j)^2 := by positivity
  have b := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity)] at b
  exact b

lemma bound (f : Cell n → ℝ) (hf : admissible f) (T : Finset (Cell n)) :
    ∑ p ∈ T, f p ≤ 8 * Real.sqrt n := by
  have a : ∑ p, |f p| ≤ Real.sqrt n * 16 := by
    rw [Fintype.sum_prod_type]
    have h := sum_le_sum (s := univ) fun i _ => rowL1 f i
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (lengths f hf) (Real.sqrt_nonneg _))
  have z : ∑ p, f p = 0 := by simpa [rect] using hf.1
  have e : 2 * positiveSum f = ∑ p, (|f p| + f p) := by
    rw [positiveSum,sum_filter,mul_sum]
    apply sum_congr rfl
    intro p _
    split
    · rename_i h
      rw [abs_of_pos h]; ring
    · rename_i h
      rw [abs_of_nonpos (le_of_not_gt h)]; ring
  rw [sum_add_distrib,z] at e
  linarith [posBound f T]

end GridProof

theorem OMA.solution : type_of% @OMA.S_mo_469165_c2.main := by
  intro n
  have h := GridProof.greatest n
  refine ⟨h, ?_⟩
  obtain ⟨f,T,hf,he⟩ := h.1
  rw [← he]
  exact GridProof.bound f hf T
