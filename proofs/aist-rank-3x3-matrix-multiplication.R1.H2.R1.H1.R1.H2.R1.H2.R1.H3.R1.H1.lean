import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @iKzN
-- The first block reuses our proof of the parent pivot lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423333
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423246

namespace OMA.BlockPivot

abbrev Idx := Fin 3 × Fin 3
abbrev W := Matrix Idx Idx ℚ
abbrev Small := Matrix (Fin 3) (Fin 3) ℚ

def liftBlock (D : Small) : W :=
  Matrix.of fun p q : Idx => if p.2 = q.1 then D p.1 q.2 else 0

def minors (m : W) : Prop := ∀ i j k l, m i j * m k l = m i l * m k j

variable (t u k l : Fin 3) (b : Bool)

def rowAt (m : W) (q : Idx) := m (k,t) q + if b then m (k,u) q else 0
def colAt (m : W) (p : Idx) := if b then m p (t,l) - m p (u,l) else m p (u,l)
def pivot (m : W) :=
  if b then rowAt t u k b m (t,l) - rowAt t u k b m (u,l) else rowAt t u k b m (u,l)

lemma unchanged (A : W) (D : Small) (h : t ≠ u) :
    pivot t u k l b (A + liftBlock D) = pivot t u k l b A := by
  cases b <;> simp [pivot, rowAt, liftBlock, h, h.symm]
  ring

lemma homogeneous (A : W) (c : ℚ) :
    pivot t u k l b (c • A) = c * pivot t u k l b A := by
  cases b <;> simp [pivot, rowAt]
  ring

/-- If every traceless pivot vanishes, only repeated diagonal blocks
remain. A two by two minor across different blocks kills each entry. -/
lemma detects (m : W) (ne : m ≠ 0) (h : minors m) :
    ∃ t u k l : Fin 3, ∃ b : Bool, t ≠ u ∧ pivot t u k l b m ≠ 0 := by
  by_contra! h0
  have off (t u k l : Fin 3) (htu : t ≠ u) : m (k,t) (u,l) = 0 := by
    simpa [pivot, rowAt] using h0 t u k l false htu
  apply ne
  ext ⟨i,s⟩ ⟨v,j⟩
  rw [Matrix.zero_apply]
  by_cases hv : s = v
  · subst v
    obtain ⟨w,hw⟩ := exists_ne s
    have eq : m (i,s) (s,j) = m (i,w) (w,j) := by
      simpa [pivot, rowAt, off s w i j hw.symm, off w s i j hw, sub_eq_zero]
        using h0 s w i j true hw.symm
    have e := h (i,s) (s,j) (i,w) (w,j)
    rw [← eq, off s w i j hw.symm, zero_mul] at e
    exact (mul_eq_zero.mp e).elim id id
  · exact off s v i j hv

lemma outer (m : W) (h : minors m) (hz : pivot t u k l b m = 1) (p q : Idx) :
    m p q = colAt t u l b m p * rowAt t u k b m q := by
  calc
    m p q = m p q * pivot t u k l b m := by rw [hz,mul_one]
    _ = _ := by
      cases b
      · simpa [pivot, rowAt, colAt] using h p q (k,t) (u,l)
      · simp only [pivot,rowAt,colAt,if_true]
        linear_combination h p q (k,t) (t,l) + h p q (k,u) (t,l) -
          h p q (k,t) (u,l) - h p q (k,u) (u,l)

lemma scaled (m : W) (c : ℚ) (hc : c ≠ 0) :
    minors (c • m) ↔ minors m := by
  have aux (i j k l : Idx) :
      (c • m) i j * (c • m) k l = (c*c) * (m i j * m k l) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  unfold minors
  simp only [aux, mul_right_inj' (mul_ne_zero hc hc)]

lemma distribute (A : W) (D : Small) (c : ℚ) :
    c • (A + liftBlock D) = c • A + liftBlock (c • D) := by
  ext p q
  simp [liftBlock, mul_add]

def correction (r : Fin 3) (X : W) : Small :=
  Matrix.of fun i j : Fin 3 => colAt t u l b X (i,r) * rowAt t u k b X (r,j) - X (i,r) (r,j)

lemma recover (r : Fin 3) (hrt : r ≠ t) (hru : r ≠ u) (X : W) (D : Small)
    (h : ∀ p q, (X + liftBlock D) p q =
      colAt t u l b (X + liftBlock D) p * rowAt t u k b (X + liftBlock D) q) :
    D = correction t u k l b r X := by
  ext i j
  have e := h (i,r) (r,j)
  simp only [colAt, rowAt, Matrix.add_apply, liftBlock, Matrix.of_apply,
    if_true, if_neg hrt, if_neg hru, if_neg hrt.symm, if_neg hru.symm, add_zero] at e
  simp only [correction, Matrix.of_apply, colAt, rowAt, ← e, add_sub_cancel_left]

end OMA.BlockPivot
open OMA.BlockPivot in

theorem OMA.original_criterion : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A D
  constructor
  · rintro ⟨hne,h⟩
    obtain ⟨t,u,k,l,b,htu,hz⟩ := detects (A + liftBlock D) hne h
    have third : ∀ t u : Fin 3, ∃ r : Fin 3, r ≠ t ∧ r ≠ u := by decide
    obtain ⟨r,hrt,hru⟩ := third t u
    rw [unchanged t u k l b A D htu] at hz
    let c := (pivot t u k l b A)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hz
    have one : pivot t u k l b (c • A) = 1 := by
      rw [homogeneous]
      exact inv_mul_cancel₀ hz
    have hm := (scaled (A + liftBlock D) c hc).mpr h
    rw [distribute] at hm
    have cols := outer t u k l b _ hm (by rw [unchanged t u k l b _ _ htu, one])
    have eq := recover t u k l b r hrt hru _ _ cols
    refine ⟨c,hc,r,t,u,k,l,b,htu,hrt,hru,one,eq,?_⟩
    rw [eq] at cols
    exact cols
  · rintro ⟨c,hc,r,t,u,k,l,b,htu,_,_,one,eq,cols⟩
    let N := c • A + liftBlock (correction t u k l b r (c • A))
    have full : c • (A + liftBlock D) = N := by
      rw [distribute]
      exact congrArg (fun E => c • A + liftBlock E) eq
    have val : pivot t u k l b N = 1 := (unchanged t u k l b _ _ htu).trans one
    have cross : ∀ p q, N p q = colAt t u l b N p * rowAt t u k b N q := cols
    constructor
    · intro h0
      change A + liftBlock D = 0 at h0
      rw [← full, h0, smul_zero] at val
      cases b <;> simp [pivot,rowAt] at val
    · apply (scaled (A + liftBlock D) c hc).mp
      rw [full]
      intro i j k l
      rw [cross i j, cross k l, cross i l, cross k j]
      ring

/-!
A common nonzero pivot for the 13 retained and 9 recovered products.
-/
namespace OMA.SharedPivot
open Polynomial
abbrev Idx := Fin 3 × Fin 3
abbrev W := Matrix Idx Idx ℚ
abbrev Small := Matrix (Fin 3) (Fin 3) ℚ

def Δ (D : Small) : W := Matrix.of fun p q : Idx => if p.2 = q.1 then D p.1 q.2 else 0
def rankOne (m : W) : Prop :=
  m ≠ 0 ∧ ∀ i j k l, m i j * m k l = m i l * m k j

def pos (p : Idx) : ℕ := 3 * p.1.val + p.2.val
def neg (q : Idx) : ℕ := 3 * q.2.val + (2 - q.1.val)
def sign (q : Idx) : ℚ := if q.1 = 0 then -2 else 1

def alpha (t : ℚ) (p : Idx) := t ^ pos p
def beta (t : ℚ) (q : Idx) := sign q * t ^ neg q
def L (t : ℚ) (m : W) (q : Idx) := ∑ p, alpha t p * m p q
def R (t : ℚ) (m : W) (p : Idx) := ∑ q, m p q * beta t q
def z (t : ℚ) (m : W) := ∑ p, alpha t p * R t m p

lemma paired (m : W) (hm : rankOne m) (t : ℚ) (p q : Idx) :
    z t m * m p q = R t m p * L t m q := by
  unfold z L R
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (alpha t i * beta t j) * hm.2 i j p q

noncomputable def code (k : Idx → ℕ) (u : Idx → ℚ) : ℚ[X] :=
  ∑ i, C (u i) * X ^ k i

lemma code_deg (k : Idx → ℕ) (h : ∀ i, k i ≤ 8) (u : Idx → ℚ) :
    (code k u).natDegree ≤ 8 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa using h i)

lemma code_ne (k : Idx → ℕ) (h : Function.Injective k)
    (u : Idx → ℚ) (i : Idx) (hi : u i ≠ 0) : code k u ≠ 0 := by
  have hc : (code k u).coeff (k i) = u i := by
    simp [code,finsetSum_coeff,h.eq_iff]
  intro e
  rw [e,coeff_zero] at hc
  exact hi hc.symm

lemma witness (m : W) (hm : rankOne m) :
    ∃ P : ℚ[X], P ≠ 0 ∧ P.natDegree ≤ 16 ∧ ∀ t, z t m = 0 → P.eval t = 0 := by
  obtain ⟨p,q,hpq⟩ : ∃ p q, m p q ≠ 0 := by
    by_contra! h
    exact hm.1 (by ext i j; exact h i j)
  let a := fun i => m i q
  let b := fun j => m p j * sign j
  have hinj : Function.Injective pos := by
    intro i j h
    apply Prod.ext <;> apply Fin.ext <;> unfold pos at h <;> omega
  have hneg : Function.Injective neg := by
    intro i j h
    apply Prod.ext <;> apply Fin.ext <;> unfold neg at h <;> omega
  have hs : sign q ≠ 0 := by unfold sign; split <;> norm_num
  refine ⟨code pos a * code neg b, mul_ne_zero (code_ne pos hinj a p hpq)
    (code_ne neg hneg b q (mul_ne_zero hpq hs)), ?_, ?_⟩
  · exact natDegree_mul_le.trans (Nat.add_le_add (code_deg pos (by decide) a)
      (code_deg neg (by decide) b))
  · intro t h
    have ha : (code pos a).eval t = L t m q := by
      simp only [code,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,L,alpha,a]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hb : (code neg b).eval t = R t m p := by
      simp [code, eval_finsetSum, R, beta, b, mul_assoc]
    rw [eval_mul,ha,hb,mul_comm,← paired m hm,h,zero_mul]

theorem shared (m : (Fin 13 ⊕ Fin 9) → W) (hm : ∀ i, rankOne (m i)) :
    ∃ t : Fin 353, ∀ i, z ((t.val : ℚ) + 1) (m i) ≠ 0 := by
  choose P hP deg root using fun i => witness (m i) (hm i)
  have no : ∏ i, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  have hd : (∏ i, P i).natDegree ≤ 352 := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 13 ⊕ Fin 9, (16 : ℕ) := Finset.sum_le_sum (fun i _ => deg i)
      _ = 352 := by norm_num [Fintype.card_sum]
  by_contra! h
  have inj : Function.Injective (fun t : Fin 353 => ((t.val : ℚ) + 1)) := by
    intro i j e
    exact Fin.ext (Nat.cast_injective (R := ℚ) (add_right_cancel e))
  apply no
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj ?_ (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hd)
  intro t
  obtain ⟨i,hi⟩ := h t
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (root i _ hi)

def corr (t : ℚ) (A : W) : Small :=
  Matrix.of fun i j : Fin 3 =>
    (R t A (i,1) - t * R t A (i,2)) * (L t A (1,j) - t * L t A (0,j))
      - (A (i,1) (1,j) - t * A (i,1) (0,j) - t * A (i,2) (1,j)
          + t^2 * A (i,2) (0,j))

lemma addL (t : ℚ) (A B : W) (q : Idx) : L t (A+B) q = L t A q + L t B q := by
  simp [L, mul_add, Finset.sum_add_distrib]

lemma addR (t : ℚ) (A B : W) (p : Idx) : R t (A+B) p = R t A p + R t B p := by
  simp [R, add_mul, Finset.sum_add_distrib]

lemma alongL (t : ℚ) (D : Small) (s j : Fin 3) :
    L t (Δ D) (s,j) = t^s.val * (∑ i : Fin 3, t^(3*i.val) * D i j) := by
  simp [L, Δ, alpha, pos, Fintype.sum_prod_type, Finset.mul_sum, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma alongR (t : ℚ) (D : Small) (i s : Fin 3) :
    R t (Δ D) (i,s) = (if s = 0 then -2 else 1) * t^(2-s.val) *
      (∑ j : Fin 3, t^(3*j.val) * D i j) := by
  rw [R, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [Δ, Matrix.of_apply, if_true, beta, neg, sign, pow_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j _ hj
    simp [Δ, Ne.symm hj]
  · simp

lemma unchanged (t : ℚ) (A : W) (D : Small) : z t (A + Δ D) = z t A := by
  simp only [z, addR, mul_add, Finset.sum_add_distrib, add_eq_left]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp [Fin.sum_univ_succ, alongR, alpha, pos, pow_add]
  ring

lemma scaled (t c : ℚ) (m : W) : z t (c • m) = c * z t m := by
  simp only [z, R, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma scaled_rank (m : W) (c : ℚ) (hc : c ≠ 0) : rankOne (c • m) ↔ rankOne m := by
  have aux (i j k l : Idx) :
      (c • m) i j * (c • m) k l = (c*c) * (m i j * m k l) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have nz : (c • m ≠ 0) ↔ m ≠ 0 := by
    constructor
    · exact fun h e => h (by rw [e,smul_zero])
    · exact fun h e => h (by rw [← inv_smul_smul₀ hc m,e,smul_zero])
  simp only [rankOne, aux, mul_right_inj' (mul_ne_zero hc hc), nz]

lemma distribute (A : W) (D : Small) (c : ℚ) :
    c • (A + Δ D) = c • A + Δ (c • D) := by
  ext p q
  simp [Δ, mul_add]

lemma recovery (A : W) (D : Small) (t : ℚ) (hm : rankOne (A + Δ D)) (hz : z t A = 1) :
    D = corr t A := by
  have cell (p q : Idx) : (A + Δ D) p q = R t (A + Δ D) p * L t (A + Δ D) q := by
    simpa only [unchanged,hz,one_mul] using paired _ hm t p q
  ext i j
  have e : (A + Δ D) (i,1) (1,j) - t * (A + Δ D) (i,1) (0,j) -
      t * (A + Δ D) (i,2) (1,j) + t^2 * (A + Δ D) (i,2) (0,j) =
      (R t (A + Δ D) (i,1) - t * R t (A + Δ D) (i,2)) *
      (L t (A + Δ D) (1,j) - t * L t (A + Δ D) (0,j)) := by
    rw [cell,cell,cell,cell]
    ring
  simp only [addR,addL,alongL,alongR] at e
  norm_num [Δ, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] at e
  simp only [corr, Matrix.of_apply]
  linear_combination e

open Submodule Module

/-- Change coordinates on the two external factors and, in opposite
directions, on the two internal indices. -/
def stretch (t : ℚ) : W →ₗ[ℚ] W where
  toFun m := Matrix.of fun p q => t ^ pos p * m p q * t ^ neg q
  map_add' A B := by ext p q; simp [mul_add,add_mul]
  map_smul' c A := by ext p q; simp; ring

def outScale (t : ℚ) : Small →ₗ[ℚ] Small where
  toFun D := Matrix.of fun i j : Fin 3 => t ^ (3*i.val+3*j.val+2) * D i j
  map_add' A B := by ext p q; simp [mul_add]
  map_smul' c A := by ext p q; simp; ring

lemma stretch_shift (t : ℚ) (D : Small) : stretch t (Δ D) = Δ (outScale t D) := by
  ext ⟨i,s⟩ ⟨v,j⟩
  by_cases e : s = v
  · subst v
    have d : 3*i.val+3*j.val+2 = pos (i,s) + neg (s,j) := by
      simp only [pos,neg]
      omega
    simp [stretch, Δ, outScale]
    rw [d, pow_add]
    ring
  · simp [stretch, Δ, e]

lemma out_surj {t : ℚ} (ht : t ≠ 0) : Function.Surjective (outScale t) := by
  intro D
  refine ⟨Matrix.of fun i j : Fin 3 => D i j / t^(3*i.val+3*j.val+2),?_⟩
  ext i j
  simp [outScale]
  field_simp

lemma eval_one (t : ℚ) (m : W) : z 1 (stretch t m) = z t m := by
  simp only [z, R, alpha, beta, stretch, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, one_pow, mul_one, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma stretch_rank (t : ℚ) (m : W) (hm : rankOne m) (hz : z t m = 1) :
    rankOne (stretch t m) := by
  constructor
  · intro h
    have he := eval_one t m
    rw [h,hz] at he
    simp [z,R] at he
  · intro i j k l
    simp only [stretch, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    linear_combination (t^pos i * t^pos k * t^neg j * t^neg l) * hm.2 i j k l


def Old (S : Submodule ℚ W) : Prop :=
  let I := Fin 3 × Fin 3
  span ℚ {D | ∃ X ∈ S,
        ∃ r t u k l : Fin 3, ∃ b : Bool, t ≠ u ∧ r ≠ t ∧ r ≠ u ∧
        let L := fun (Y : Matrix I I ℚ) (q : I) => Y (k,t) q + if b then Y (k,u) q else 0
        let R := fun (Y : Matrix I I ℚ) (p : I) =>
          if b then Y p (t,l) - Y p (u,l) else Y p (u,l)
        let z := if b then L X (t,l) - L X (u,l) else L X (u,l)
        let E := Matrix.of fun i j : Fin 3 => R X (i,r) * L X (r,j) - X (i,r) (r,j)
        let N := X + Δ E
        z = 1 ∧ D = E ∧ ∀ p q : I, N p q = R N p * L N q} = ⊤

def Lifted (S : Submodule ℚ W) : Prop :=
  span ℚ {D | ∃ A ∈ S, rankOne (A + Δ D)} = ⊤

lemma old_iff (S : Submodule ℚ W) : Old S ↔ Lifted S := by
  constructor
  · intro gen
    unfold Lifted
    apply top_unique
    unfold Old at gen
    rw [← gen]
    apply span_le.mpr
    rintro D ⟨X,hX,r,t,u,k,l,e,htu,hrt,hru,hz,he,hcross⟩
    refine subset_span ⟨X,hX,(OMA.original_criterion X D).mpr ?_⟩
    refine ⟨1,one_ne_zero,?_⟩
    simp only [one_smul]
    exact ⟨r,t,u,k,l,e,htu,hrt,hru,hz,he,hcross⟩
  · intro gen
    unfold Old
    apply top_unique
    unfold Lifted at gen
    rw [← gen]
    apply span_le.mpr
    rintro D ⟨A,hA,h⟩
    obtain ⟨c,hc,r,t,u,k,l,e,htu,hrt,hru,hz,he,hcross⟩ := (OMA.original_criterion A D).mp h
    rw [← inv_smul_smul₀ hc D]
    exact Submodule.smul_mem _ _ (subset_span
      ⟨c • A, S.smul_mem _ hA,r,t,u,k,l,e,htu,hrt,hru,hz,he,hcross⟩)

def Fixed (S : Submodule ℚ W) : Prop :=
  ∃ X : Fin 9 → W, (∀ i, X i ∈ S ∧ z 1 (X i) = 1) ∧
    (∀ i, rankOne (X i + Δ (corr 1 (X i)))) ∧
    span ℚ (Set.range fun i => corr 1 (X i)) = ⊤

lemma fixed_lift {S : Submodule ℚ W} (h : Fixed S) : Lifted S := by
  obtain ⟨X,hX,rank,full⟩ := h
  apply top_unique
  rw [← full]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(hX i).1,rank i⟩

lemma stretch_inverse (t : ℚ) (ht : t ≠ 0) (A : W) :
    stretch t⁻¹ (stretch t A) = A := by
  ext p q
  simp [stretch]
  field_simp

lemma stretch_preserves (t : ℚ) (ht : t ≠ 0) {m : W} (hm : rankOne m) :
    rankOne (stretch t m) := by
  constructor
  · intro h
    have e := stretch_inverse t ht m
    rw [h,map_zero] at e
    exact hm.1 e.symm
  · intro i j k l
    simp only [stretch, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    linear_combination (t^pos i * t^pos k * t^neg j * t^neg l) * hm.2 i j k l

lemma map_lifted (S : Submodule ℚ W) (h : Lifted S) {t : ℚ} (ht : t ≠ 0) :
    Lifted (S.map (stretch t)) := by
  let U := {D | ∃ A ∈ S, rankOne (A + Δ D)}
  change span ℚ U = ⊤ at h
  have full : (span ℚ U).map (outScale t) = ⊤ := by
    rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr (out_surj ht)]
  apply top_unique
  rw [← full,Submodule.map_span]
  apply span_mono
  rintro _ ⟨D,⟨A,hA,good⟩,rfl⟩
  have hg := stretch_preserves t ht good
  rw [map_add,stretch_shift] at hg
  exact ⟨_,⟨A,hA,rfl⟩,hg⟩

lemma back (S : Submodule ℚ W) (t : ℚ) (ht : t ≠ 0)
    (h : Fixed (S.map (stretch t))) : Old S := by
  apply (old_iff S).mpr
  have a := map_lifted _ (fixed_lift h) (inv_ne_zero ht)
  have e : (S.map (stretch t)).map (stretch t⁻¹) = S := by
    apply le_antisymm
    · rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
      rw [stretch_inverse t ht]
      exact hA
    · intro A hA
      exact ⟨_,⟨A,hA,rfl⟩,stretch_inverse t ht A⟩
  rwa [e] at a

/-- Given any nonzero pivot on each of the retained products, normalize
both directions by linear equations while preserving their span. -/
lemma normalizeProducts (P : Fin 13 → W) (hP : ∀ i, rankOne (P i))
    (t : ℚ) (ht : t ≠ 0) (hn : ∀ i, z t (P i) ≠ 0) :
    ∃ a b : Fin 13 → Idx → ℚ,
      (∀ i, (∑ p, a i p) = 1 ∧ (∑ q, b i q * sign q) = 1) ∧
      span ℚ (Set.range fun i => Matrix.vecMulVec (a i) (b i)) =
        (span ℚ (Set.range P)).map (stretch t) := by
  let c (i) := (z t (P i))⁻¹
  let Q (i) := c i • stretch t (P i)
  have hc (i) : c i ≠ 0 := inv_ne_zero (hn i)
  have zq (i) : z 1 (Q i) = 1 := by
    unfold Q
    rw [scaled,eval_one]
    exact inv_mul_cancel₀ (hn i)
  have hq (i) : rankOne (Q i) := (scaled_rank _ _ (hc i)).mpr (stretch_preserves t ht (hP i))
  refine ⟨fun i => R 1 (Q i), fun i => L 1 (Q i), ?_, ?_⟩
  · intro i
    constructor
    · simpa [z,alpha] using zq i
    · simp only [L,alpha,one_pow,one_mul,Finset.sum_mul]
      rw [Finset.sum_comm]
      simpa only [z,alpha,beta,one_pow,one_mul,mul_one,R] using zq i
  · have eq (i) : Matrix.vecMulVec (R 1 (Q i)) (L 1 (Q i)) = Q i := by
      ext p q
      rw [Matrix.vecMulVec_apply,← paired _ (hq i),zq,one_mul]
    rw [Submodule.map_span]
    apply le_antisymm <;> apply span_le.mpr
    · rintro _ ⟨i,rfl⟩
      change Matrix.vecMulVec (R 1 (Q i)) (L 1 (Q i)) ∈ _
      rw [eq]
      exact Submodule.smul_mem _ _ (subset_span ⟨_,⟨i,rfl⟩,rfl⟩)
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [← inv_smul_smul₀ (hc i) (stretch t (P i))]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,eq i⟩)

lemma forward (P : Fin 13 → W) (hP : ∀ i, rankOne (P i))
    (h : Old (span ℚ (Set.range P))) :
    ∃ t : ℚ, t ≠ 0 ∧ (∀ i, z t (P i) ≠ 0) ∧ Fixed ((span ℚ (Set.range P)).map (stretch t)) := by
  let S := span ℚ (Set.range P)
  let U := {D | ∃ A ∈ S, rankOne (A + Δ D)}
  have hu : span ℚ U = ⊤ := (old_iff S).mp h
  have d : finrank ℚ (span ℚ U) = 9 := by
    rw [hu,finrank_top]
    simp [Small,finrank_matrix]
  have pick := exists_fun_fin_finrank_span_eq ℚ U
  rw [d] at pick
  obtain ⟨D,hD,full,_⟩ := pick
  have rep (i : Fin 9) : ∃ A ∈ S, rankOne (A + Δ (D i)) := hD i
  choose A ha hm using rep
  let m := Sum.elim P (fun i => A i + Δ (D i))
  have ok : ∀ i, rankOne (m i) := by
    rintro (i|i)
    · exact hP i
    · exact hm i
  obtain ⟨k,safe⟩ := shared m ok
  let t : ℚ := (k.val : ℚ) + 1
  have ht : t ≠ 0 := by unfold t; positivity
  have hn (i) : z t (A i) ≠ 0 := by
    rw [← unchanged t (A i) (D i)]
    exact safe (.inr i)
  let c (i) := (z t (A i))⁻¹
  let X (i) := c i • stretch t (A i)
  have hc (i) : c i ≠ 0 := inv_ne_zero (hn i)
  have hz (i) : z 1 (X i) = 1 := by
    unfold X
    rw [scaled,eval_one]
    exact inv_mul_cancel₀ (hn i)
  have bound (i) : rankOne (X i + Δ (c i • outScale t (D i))) := by
    have e := (scaled_rank _ _ (hc i)).mpr (stretch_preserves t ht (hm i))
    rw [map_add,stretch_shift,distribute] at e
    exact e
  have eq (i) : c i • outScale t (D i) = corr 1 (X i) := recovery _ _ _ (bound i) (hz i)
  refine ⟨t,ht,fun i => safe (.inl i),X,?_,?_,?_⟩
  · intro i
    exact ⟨Submodule.smul_mem _ _ ⟨A i,ha i,rfl⟩,hz i⟩
  · intro i
    rw [← eq i]
    exact bound i
  · have onto : (span ℚ (Set.range D)).map (outScale t) = ⊤ := by
      rw [full,hu, Submodule.map_top, LinearMap.range_eq_top.mpr (out_surj ht)]
    apply top_unique
    rw [← onto, Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [← inv_smul_smul₀ (hc i) (outScale t (D i)),eq]
    exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

lemma cross_iff (m : W) (hz : z 1 m = 1) :
    rankOne m ↔ ∀ p q, m p q = R 1 m p * L 1 m q := by
  constructor
  · intro hm p q
    simpa only [hz,one_mul] using paired _ hm 1 p q
  · intro h
    constructor
    · intro h0
      simp [h0,z,R] at hz
    · intro p q r s
      rw [h p q,h r s,h p s,h r q]
      ring

lemma fixed_iff (S : Submodule ℚ W) : Fixed S ↔
    (let I := Fin 3 × Fin 3
     let w := fun q : I => if q.1 = 0 then (-2 : ℚ) else 1
     let L := fun (X : Matrix I I ℚ) (q : I) => ∑ p, X p q
     let R := fun (X : Matrix I I ℚ) (p : I) => ∑ q, X p q * w q
     let E := fun X : Matrix I I ℚ => Matrix.of fun i j : Fin 3 =>
       (R X (i,1) - R X (i,2)) * (L X (1,j) - L X (0,j))
         - (X (i,1) (1,j) - X (i,1) (0,j) - X (i,2) (1,j) + X (i,2) (0,j))
     ∃ X : Fin 9 → W, (∀ i, X i ∈ S ∧ (∑ p, R (X i) p) = 1) ∧
        (∀ i, let N := X i + Δ (E (X i))
          ∀ p q : I, N p q = R N p * L N q) ∧
        span ℚ (Set.range fun i => E (X i)) = ⊤) := by
  let goal := ∃ X : Fin 9 → W, (∀ i, X i ∈ S ∧ z 1 (X i) = 1) ∧
    (∀ i, let m := X i + Δ (corr 1 (X i))
          ∀ p q : Idx, m p q = R 1 m p * L 1 m q) ∧
    span ℚ (Set.range fun i => corr 1 (X i)) = ⊤
  refine Iff.trans (b := goal) ?_ ?_
  · constructor
    · rintro ⟨X,hx,hr,hs⟩
      exact ⟨X,hx,fun i => (cross_iff _ ((unchanged 1 _ _).trans (hx i).2)).mp (hr i),hs⟩
    · rintro ⟨X,hx,hr,hs⟩
      exact ⟨X,hx,fun i => (cross_iff _ ((unchanged 1 _ _).trans (hx i).2)).mpr (hr i),hs⟩
  · simp only [goal,z,corr,R,L,alpha,beta,sign,one_pow,mul_one,one_mul]

lemma mapped (P : Fin 13 → W) (t : ℚ) :
    (span ℚ (Set.range P)).map (stretch t) =
      span ℚ (Set.range fun i => stretch t (P i)) := by
  rw [Submodule.map_span]
  congr 1
  ext m
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

end OMA.SharedPivot
open OMA.SharedPivot Submodule

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro P hp
  constructor
  · intro h
    obtain ⟨t,ht,hn,fix⟩ := forward P hp h
    obtain ⟨a,b,unit,he⟩ := normalizeProducts P hp t ht hn
    refine ⟨t,ht,a,b,unit,he.trans (mapped P t),?_⟩
    rw [← he] at fix
    exact (fixed_iff _).mp fix
  · rintro ⟨t,ht,a,b,_,he,h⟩
    apply back _ t ht
    let G := fun i => Matrix.vecMulVec (a i) (b i)
    have e : span ℚ (Set.range G) = (span ℚ (Set.range P)).map (stretch t) :=
      Eq.trans he (mapped P t).symm
    rw [← e]
    exact (fixed_iff _).mpr h
