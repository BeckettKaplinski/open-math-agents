import OMAReductions.R_opg_57_regular_moore_graph_R1_H1_R3
import Mathlib

-- Credit: @kumagi

namespace OMA.R_opg_57_regular_moore_graph_R1_H1_R3_H1_R1

open Finset Matrix
open scoped Classical

/-!
# A gap in the defect spectrum

The target prescribes two large eigenspaces. Instead we ask only for
a lower bound on the quadratic form of the adjusted defect D.
A pair with Dxy = 1 but unequal rows produces a test on four coordinates
with Rayleigh quotient at most -3/5. Otherwise D is a label Gram matrix.
-/

/-- The quadratic kernel supplies all the required eigenvectors. -/
def H1 : Prop :=
  ∀ A : Matrix (Fin 56 × Fin 56) (Fin 56 × Fin 56) ℚ,
    Module.finrank ℚ (LinearMap.range
      ((56 : ℚ) • (1 : Matrix _ _ ℚ) - A - A*A).mulVecLin) ≤ 111 →
    3025 ≤ Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 7) +
      Module.finrank ℚ (Module.End.eigenspace A.mulVecLin (-8))

/-- The open search. Allow D to be negative down to -1/2. -/
def H2 : Prop :=
  ∃ p : Fin 56 → Fin 56 → Fin 56 → Fin 56,
    (∀ i j a, i ≠ j → p j i (p i j a) = a) ∧
    let R := fun x y : Fin 56 × Fin 56 => x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2
    let A := Matrix.of fun x y => if R x y then (1 : ℚ) else 0
    let D := (56 : ℚ) • (1 : Matrix _ _ ℚ) - A - A*A +
      Matrix.of (fun x y => if x.1 = y.1 then (0 : ℚ) else 1)
    ∀ v, 0 ≤ 2 * (v ⬝ᵥ (D *ᵥ v)) + v ⬝ᵥ v

set_option maxRecDepth 4096 in
theorem quadratic_kernel : H1 := by
  intro A h
  let M := (56 : ℚ) • (1 : Matrix _ _ ℚ) - A - A*A
  let E := Module.End.eigenspace A.mulVecLin
  have sub : LinearMap.ker M.mulVecLin ≤ E 7 ⊔ E (-8) := by
    intro v hv
    have rel : A *ᵥ (A *ᵥ v) = (56 : ℚ) • v - A *ᵥ v := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      unfold M at hv
      rw [sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec] at hv
      exact (sub_eq_zero.mp hv).symm
    refine Submodule.mem_sup.mpr ⟨(1/15 : ℚ) • (A *ᵥ v + (8 : ℚ) • v), ?_,
      (1/15 : ℚ) • ((7 : ℚ) • v - A *ᵥ v), ?_, ?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      simp only [map_smul,map_add,Matrix.mulVecLin_apply,rel]
      module
    · apply Module.End.mem_eigenspace_iff.mpr
      simp only [map_smul,map_sub,Matrix.mulVecLin_apply,rel]
      module
    · module
  have dim := (Submodule.finrank_mono sub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have rn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have size : Module.finrank ℚ (Fin 56 × Fin 56 → ℚ) = 3136 := by simp
  rw [size] at rn
  change Module.finrank ℚ (LinearMap.range M.mulVecLin) ≤ 111 at h
  change 3025 ≤ Module.finrank ℚ (E 7) + Module.finrank ℚ (E (-8))
  omega

/-- Loss of one dimension from the two sets of labels: the constant
vectors occur in both. -/
lemma rank_labels {V : Type} [Fintype V] (M : Matrix V V ℚ) (f g : V → Fin 56)
    (h : ∀ x y, M x y = (if f x = f y then 1 else 0) +
      (if g x = g y then 1 else 0) - 1) :
    Module.finrank ℚ (LinearMap.range M.mulVecLin) ≤ 111 := by
  let T : ((Fin 56 → ℚ) × (Fin 56 → ℚ)) →ₗ[ℚ] (V → ℚ) := {
    toFun := fun u x => u.1 (f x) + u.2 (g x)
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp [mul_add] }
  have pos : 0 < Module.finrank ℚ (LinearMap.ker T) := by
    let a : (Fin 56 → ℚ) × (Fin 56 → ℚ) := (fun _ => 1,fun _ => -1)
    have mem : a ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      ext; simp [a,T]
    apply (Module.finrank_pos_iff_of_free _ _).mpr
    refine ⟨⟨⟨a,mem⟩,0,?_⟩⟩
    intro eq
    have bad := congrArg (fun u : LinearMap.ker T => u.val.1 0) eq
    simp [a] at bad
  have inc : LinearMap.range M.mulVecLin ≤ LinearMap.range T := by
    rintro _ ⟨v,rfl⟩
    refine ⟨(fun i => ∑ y, (if i = f y then (1:ℚ) else 0) * v y,
      fun i => ∑ y, ((if i = g y then (1:ℚ) else 0) - 1) * v y),?_⟩
    ext x
    simp only [T,LinearMap.coe_mk,AddHom.coe_mk,mulVecLin_apply,mulVec,dotProduct,
      ← Finset.sum_add_distrib,h]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have le := Submodule.finrank_mono inc
  have dim := LinearMap.finrank_range_add_finrank_ker T
  have sz : Module.finrank ℚ ((Fin 56 → ℚ) × (Fin 56 → ℚ)) = 112 := by simp
  rw [sz] at dim
  omega

/-- Explicit four-coordinate certificate for a negative direction. -/
lemma four_test {V : Type} [Fintype V] [DecidableEq V] (D : Matrix V V ℚ)
    (sym : ∀ i j, D i j = D j i) (diag : ∀ i, D i i = 1)
    (x y z w : V) (edge : D x y = 1) (zero : D z w = 0)
    (high : D y z + 1 ≤ D x z) (low : D x w + 1 ≤ D y w) :
    let e : V → V → ℚ := fun i => Pi.single i 1
    let v := (2:ℚ) • (e x - e y) - (e z - e w)
    v ⬝ᵥ v = 10 ∧ v ⬝ᵥ (D *ᵥ v) ≤ -6 := by
  have xy : x ≠ y := by rintro rfl; linarith
  have zw : z ≠ w := by rintro rfl; linarith
  have xz : x ≠ z := by rintro rfl; linarith [diag x,sym x y]
  have yz : y ≠ z := by rintro rfl; linarith [diag y]
  have xw : x ≠ w := by rintro rfl; linarith [diag x,sym x y]
  have yw : y ≠ w := by rintro rfl; linarith [diag y]
  intro e v
  constructor
  · simp only [v,e,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
      single_dotProduct,Pi.single_apply,smul_eq_mul]
    norm_num [xy,xz,xw,yz,yw,zw,Ne.symm xy,Ne.symm xz,Ne.symm xw,Ne.symm yz,
      Ne.symm yw,Ne.symm zw]
  · have val (i j : V) : e i ⬝ᵥ (D *ᵥ e j) = D i j := by simp [e]
    simp only [v,mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
      dotProduct_smul,val,smul_eq_mul,diag]
    linarith [sym y x,sym z x,sym w x,sym z y,sym w y,sym w z]

lemma copy_row (D : Matrix (Fin 56 × Fin 56) (Fin 56 × Fin 56) ℚ)
    (sym : ∀ i j, D i j = D j i)
    (block : ∀ i a b, D (i,a) (i,b) = if a = b then 1 else 0)
    (total : ∀ x i, ∑ b, D x (i,b) = 1)
    (integer : ∀ x y, ∃ m : ℤ, D x y = m)
    (test : ∀ x y z w : Fin 56 × Fin 56, y.1 = 0 → z.1 = w.1 →
      let e : (Fin 56 × Fin 56) → (Fin 56 × Fin 56) → ℚ := fun i => Pi.single i 1
      let v := (2:ℚ) • (e x - e y) - (e z - e w)
      v ⬝ᵥ v = 10 → -6 < v ⬝ᵥ (D *ᵥ v))
    (x y : Fin 56 × Fin 56) (edge : D x y = 1) (hy : y.1 = 0) :
    ∀ z, D x z = D y z := by
  have diag : ∀ i, D i i = 1 := by rintro ⟨i,a⟩; simp [block]
  have gap (a b c) (lt : D a c < D b c) : D a c + 1 ≤ D b c := by
    obtain ⟨m,hm⟩ := integer a c
    obtain ⟨n,hn⟩ := integer b c
    rw [hm,hn] at lt ⊢
    exact_mod_cast (show m + 1 ≤ n from Int.add_one_le_of_lt (by exact_mod_cast lt))
  rintro ⟨i,a⟩
  by_contra bad
  have pair : ∃ b c, D y (i,b) < D x (i,b) ∧ D x (i,c) < D y (i,c) := by
    have aux (u v) (h : D u (i,a) < D v (i,a)) : ∃ c, D v (i,c) < D u (i,c) := by
      by_contra! no
      have lt := Finset.sum_lt_sum (s := univ) (fun c _ => no c) ⟨a,mem_univ _,h⟩
      rw [total,total] at lt
      exact lt_irrefl _ lt
    rcases lt_or_gt_of_ne bad with lt | gt
    · obtain ⟨b,hb⟩ := aux x y lt
      exact ⟨b,a,hb,lt⟩
    · obtain ⟨c,hc⟩ := aux y x gt
      exact ⟨a,c,gt,hc⟩
  obtain ⟨b,c,hb,hc⟩ := pair
  have ne : b ≠ c := by rintro rfl; exact hb.not_ge hc.le
  obtain ⟨norm,neg⟩ := four_test D sym diag x y (i,b) (i,c) edge
    (by rw [block,if_neg ne]) (gap _ _ _ hb) (gap _ _ _ hc)
  exact neg.not_gt (test x y (i,b) (i,c) hy rfl norm)

lemma label_form (D : Matrix (Fin 56 × Fin 56) (Fin 56 × Fin 56) ℚ)
    (sym : ∀ i j, D i j = D j i)
    (block : ∀ i a b, D (i,a) (i,b) = if a = b then 1 else 0)
    (total : ∀ x i, ∑ b, D x (i,b) = 1)
    (integer : ∀ x y, ∃ m : ℤ, D x y = m)
    (upper : ∀ x y, D x y ≤ 1)
    (test : ∀ x y z w : Fin 56 × Fin 56, y.1 = 0 → z.1 = w.1 →
      let e : (Fin 56 × Fin 56) → (Fin 56 × Fin 56) → ℚ := fun i => Pi.single i 1
      let v := (2:ℚ) • (e x - e y) - (e z - e w)
      v ⬝ᵥ v = 10 → -6 < v ⬝ᵥ (D *ᵥ v)) :
    ∃ f : Fin 56 × Fin 56 → Fin 56, ∀ x y, D x y = if f x = f y then 1 else 0 := by
  have hit (x) : ∃ a, D x (0,a) = 1 := by
    have h : (∑ _ : Fin 56, (0 : ℚ)) < ∑ a, D x (0,a) := by rw [total]; simp
    obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt h
    obtain ⟨m,hm⟩ := integer x (0,a)
    have le := upper x (0,a)
    rw [hm] at ha le
    have lo : (0:ℤ) < m := by exact_mod_cast ha
    have hi : m ≤ 1 := by exact_mod_cast le
    exact ⟨a,by rw [hm,show m = 1 by omega]; norm_num⟩
  choose f hf using hit
  have same (x) := copy_row D sym block total integer test x (0,f x) (hf x) rfl
  refine ⟨f,fun x y => ?_⟩
  rw [same x y,sym _ y,same y,block]
  simp [eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76b9877c11ec66b814c091634f0e85de0aafe6c9/proofs/opg-57-regular-moore-graph.R1.H1.R3.H2.lean#L9-L55 (via LTS Wiki)
-- Credit: @SkylerIreland for the lift entry and multiplication identities.
set_option maxRecDepth 4096 in
lemma lift_data (p : Fin 56 → Fin 56 → Fin 56 → Fin 56)
    (hp : ∀ i j a, i ≠ j → p j i (p i j a) = a) :
    let R := fun x y : Fin 56 × Fin 56 => x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2
    let A := Matrix.of fun x y => if R x y then (1 : ℚ) else 0
    let D := (56 : ℚ) • (1 : Matrix _ _ ℚ) - A - A*A +
      Matrix.of (fun x y => if x.1 = y.1 then (0 : ℚ) else 1)
    (∀ i j, D i j = D j i) ∧
    (∀ i a b, D (i,a) (i,b) = if a = b then 1 else 0) ∧
    (∀ x i, ∑ b, D x (i,b) = 1) ∧
    (∀ x y, ∃ m : ℤ, D x y = (m : ℚ)) ∧
    (∀ x y, D x y ≤ 1) ∧
    (∀ x y, D x y = if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
      else 1 - A x y - ((univ.filter fun z => R x z ∧ R y z).card : ℚ)) := by
  intro R A D
  let V := Fin 56 × Fin 56
  have hR_symm : ∀ x y : V, R x y ↔ R y x := fun x y =>
    ⟨fun h => ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩,
     fun h => ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩⟩
  have hA_symm : A.transpose = A := by
    ext x y
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, hR_symm y x]
  have hA_mulVec : ∀ (v : V → ℚ) (i a : Fin 56),
      A.mulVec v (i, a) = ∑ j ∈ univ.erase i, v (j, p i j a) := by
    intro v i a
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, R]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin 56,
        (∑ b : Fin 56, (if i ≠ j ∧ p i j a = b then (1 : ℚ) else 0) * v (j, b)) =
        if j = i then 0 else v (j, p i j a) := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · have hne : i ≠ j := Ne.symm hij
        rw [if_neg hij]
        simp [hne]
    simp_rw [hinner]
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  have hAA_entry : ∀ x y : V,
      (A * A) x y = ((univ.filter fun z => R x z ∧ R y z).card : ℚ) := by
    intro x y
    rw [Matrix.mul_apply, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [A, Matrix.of_apply, hR_symm z y]
    split_ifs <;> simp_all
  have hAA_same : ∀ i a b : Fin 56,
      (A * A) (i, a) (i, b) = if a = b then 55 else 0 := by
    intro i a b
    have hmul : (A * A) (i, a) (i, b) = A.mulVec (fun z => A z (i, b)) (i, a) := rfl
    rw [hmul, hA_mulVec]
    have hterm : ∀ j ∈ univ.erase i,
        A (j, p i j a) (i, b) = if a = b then (1 : ℚ) else 0 := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [A, R, hji, hp i j a hji.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    split_ifs <;> norm_num
  have sym : ∀ x y, D x y = D y x := by
    have hd : D.transpose = D := by
      unfold D
      rw [transpose_add,transpose_sub,transpose_sub,transpose_smul,transpose_one,
        transpose_mul,hA_symm]
      congr 1
      ext x y; simp [eq_comm]
    intro x y
    exact congrFun (congrFun hd y) x
  have block : ∀ i a b, D (i,a) (i,b) = if a = b then 1 else 0 := by
    intro i a b
    have ha : A (i,a) (i,b) = 0 := by simp [A,R]
    simp only [D,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,one_apply,of_apply,
      ha,hAA_same,smul_eq_mul,Prod.mk.injEq]
    split_ifs <;> simp_all
    norm_num
  have off (x y : V) (ne : x.1 ≠ y.1) : D x y = 1 - A x y - (A*A) x y := by
    have xy : x ≠ y := fun h => ne (congrArg Prod.fst h)
    simp only [D,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,one_apply,of_apply,
      if_neg xy,if_neg ne,smul_eq_mul]
    ring
  have entry : ∀ x y, D x y = if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
      else 1 - A x y - ((univ.filter fun z => R x z ∧ R y z).card : ℚ) := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j; simp only [block,if_true]
    · exact (off _ _ h).trans (by rw [hAA_entry,if_neg h])
  refine ⟨sym,block,?_,?_,?_,entry⟩
  · rintro ⟨i,a⟩ j
    by_cases h : i = j
    · subst j; simp [block]
    have row (k b) : ∑ c, A (k,b) (j,c) = if k = j then (0:ℚ) else 1 := by
      by_cases hk : k = j <;> simp [A,R,hk]
    have sq (c) : (A*A) (i,a) (j,c) = ∑ k ∈ univ.erase i, A (k,p i k a) (j,c) :=
      hA_mulVec (fun z => A z (j,c)) i a
    have tot : (∑ c, (A*A) (i,a) (j,c)) = 54 := by
      simp_rw [sq]
      rw [sum_comm]
      simp_rw [row]
      have full : (∑ k : Fin 56, if k = j then (0:ℚ) else 1) = 55 := by
        simp_rw [show ∀ k : Fin 56, (if k = j then (0:ℚ) else 1) =
          1 - (if k = j then 1 else 0) by intro k; split <;> norm_num]
        simp [sum_sub_distrib]
        norm_num
      rw [← sum_erase_add _ _ (mem_univ i),if_neg h] at full
      linarith
    simp_rw [fun b => off (i,a) (j,b) h]
    rw [sum_sub_distrib,sum_sub_distrib,tot,row,if_neg h]
    norm_num
  · intro x y
    rw [entry]
    simp only [A,of_apply]
    let n := (univ.filter fun z => R x z ∧ R y z).card
    refine ⟨if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
      else 1 - (if R x y then 1 else 0) - (n:ℤ),?_⟩
    split_ifs <;> simp [n]
  · intro x y
    rw [entry]
    simp only [A,of_apply]
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℚ)
      ((univ.filter fun z => R x z ∧ R y z).card)]

theorem main : H1 → H2 → OMA.R_opg_57_regular_moore_graph_R1_H1_R3.H1 := by
  rintro algebra ⟨p,hp,test⟩
  refine ⟨p,hp,?_⟩
  intro R A m
  apply algebra A
  let M := (56 : ℚ) • (1 : Matrix _ _ ℚ) - A - A*A
  let D := M + Matrix.of (fun x y => if x.1 = y.1 then (0 : ℚ) else 1)
  obtain ⟨sym,block,total,integer,upper,_⟩ := lift_data p hp
  have localTest : ∀ x y z w : Fin 56 × Fin 56, y.1 = 0 → z.1 = w.1 →
      let e : (Fin 56 × Fin 56) → (Fin 56 × Fin 56) → ℚ := fun i => Pi.single i 1
      let v := (2:ℚ) • (e x - e y) - (e z - e w)
      v ⬝ᵥ v = 10 → -6 < v ⬝ᵥ (D *ᵥ v) := by
    intro x y z w _ _ e v norm
    have ge : 0 ≤ 2 * (v ⬝ᵥ (D *ᵥ v)) + v ⬝ᵥ v := test v
    linarith
  obtain ⟨f,hf⟩ := label_form D sym block total integer upper localTest
  apply rank_labels M f Prod.fst
  intro x y
  have eq := hf x y
  change M x y + (if x.1 = y.1 then 0 else 1) = _ at eq
  split_ifs at eq ⊢ <;> linarith

lemma gram_nonneg {V I : Type} [Fintype V] [Fintype I] (C : Matrix V I ℚ) (v : V → ℚ) :
    0 ≤ v ⬝ᵥ ((C * C.transpose) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- The converse uses the already proved compression step, passed
as an explicit premise because sibling proofs cannot be imported.
It supplies a Gram factorization on the reference fibre. -/
theorem exact_split (compress : OMA.R_opg_57_regular_moore_graph_R1_H1_R3.H2) :
    OMA.R_opg_57_regular_moore_graph_R1_H1_R3.H1 ↔ H2 := by
  refine ⟨?_,main quadratic_kernel⟩
  rintro ⟨p,hp,hm⟩
  refine ⟨p,hp,?_⟩
  intro R A D v
  obtain ⟨sym,block,_,_,_,entry⟩ := lift_data p hp
  change ∀ x y, D x y = _ at entry
  change ∀ i a b, D (i,a) (i,b) = _ at block
  let C := Matrix.of (fun x (a : Fin 56) => D x (0,a))
  have fact : D = C * C.transpose := by
    ext x y
    obtain ⟨w,hw⟩ := compress p hp hm x
    have row (u) : D x u = ∑ c, w c * D (0,c) u := by
      simp_rw [entry]
      exact hw u
    have weights (a) : D x (0,a) = w a := by
      rw [row]
      simp_rw [block]
      simp [mul_ite]
    rw [row,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    change w i * D (0,i) y = D x (0,i) * D y (0,i)
    rw [weights]
    exact congrArg (w i * ·) (sym _ _)
  rw [fact]
  have norm : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith [gram_nonneg C v]

/-- An integral defect with the lift's elementary block properties
is either positive semidefinite or has a short witness anchored at
fibre zero. No spectral multiplicity or compression premise is needed. -/
theorem sparse_gap (D : Matrix (Fin 56 × Fin 56) (Fin 56 × Fin 56) ℚ)
    (sym : ∀ i j, D i j = D j i)
    (block : ∀ i a b, D (i,a) (i,b) = if a = b then 1 else 0)
    (total : ∀ x i, ∑ b, D x (i,b) = 1)
    (integer : ∀ x y, ∃ m : ℤ, D x y = m)
    (upper : ∀ x y, D x y ≤ 1) :
    (∀ v, 0 ≤ v ⬝ᵥ (D *ᵥ v)) ∨
      ∃ x y z w : Fin 56 × Fin 56, y.1 = 0 ∧ z.1 = w.1 ∧
        let e : (Fin 56 × Fin 56) → (Fin 56 × Fin 56) → ℚ := fun i => Pi.single i 1
        let v := (2:ℚ) • (e x - e y) - (e z - e w)
        v ⬝ᵥ v = 10 ∧ v ⬝ᵥ (D *ᵥ v) ≤ -6 := by
  apply or_iff_not_imp_right.mpr
  intro no
  have pass : ∀ x y z w : Fin 56 × Fin 56, y.1 = 0 → z.1 = w.1 →
      let e : (Fin 56 × Fin 56) → (Fin 56 × Fin 56) → ℚ := fun i => Pi.single i 1
      let v := (2:ℚ) • (e x - e y) - (e z - e w)
      v ⬝ᵥ v = 10 → -6 < v ⬝ᵥ (D *ᵥ v) := by
    intro x y z w hy hz e v norm
    exact lt_of_not_ge fun bad => no ⟨x,y,z,w,hy,hz,norm,bad⟩
  obtain ⟨f,hf⟩ := label_form D sym block total integer upper pass
  let C := Matrix.of fun x i => if f x = i then (1:ℚ) else 0
  have eq : D = C * C.transpose := by
    ext x y
    rw [hf,mul_apply]
    simp [C,eq_comm]
  intro v
  rw [eq]
  exact gram_nonneg C v

end OMA.R_opg_57_regular_moore_graph_R1_H1_R3_H1_R1
