import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @iKzN
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423246

/-!
# One affine system for the rational 3 by 3 search

Use the all-ones left functional and the right functional with block
weights (-2,1,1). The pairing vanishes on all slice shifts. Require
pivot one simultaneously on all thirteen generators and all nine lifts.
Then extract each correction by testing the internal row (0,1,-1)
and column (-1,1,0). Their pairing is one.

Why a fixed pivot can work: after stretching the external and internal
coordinates by powers of t, every nonzero rank-one matrix has a pivot
given by a product of two nonzero polynomials of degree at most eight.
For 22 matrices, at least one of the integers 1 through 353 works.
The stretch preserves the slice subspace.

H2 has no pivot indices, sign choices, divisions or bounded directions.
Its three families have 13*8 + 13*8 + 9*12 free rational entries after
the affine equations. The remaining rank and span constraints are open.
-/
namespace OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
open Submodule

/-- Simultaneous affine normalization preserves and reflects the spanning
condition for any list of thirteen nonzero rank-one generators. -/
def H1 : Prop :=
  let I := Fin 3 × Fin 3
  let Δ := fun (D : Matrix (Fin 3) (Fin 3) ℚ) =>
    Matrix.of fun p q : I => if p.2 = q.1 then D p.1 q.2 else 0
  let w := fun q : I => if q.1 = 0 then (-2 : ℚ) else 1
  let L := fun (X : Matrix I I ℚ) (q : I) => ∑ p, X p q
  let R := fun (X : Matrix I I ℚ) (p : I) => ∑ q, X p q * w q
  let E := fun X : Matrix I I ℚ => Matrix.of fun i j : Fin 3 =>
    (R X (i,1) - R X (i,2)) * (L X (1,j) - L X (0,j))
      - (X (i,1) (1,j) - X (i,1) (0,j) - X (i,2) (1,j) + X (i,2) (0,j))
  ∀ P : Fin 13 → Matrix I I ℚ,
    (∀ i, P i ≠ 0 ∧ ∀ j k l m, P i j k * P i l m = P i j m * P i l k) →
    ((span ℚ {D | ∃ X ∈ span ℚ (Set.range P),
        ∃ r t u k l : Fin 3, ∃ b : Bool, t ≠ u ∧ r ≠ t ∧ r ≠ u ∧
        let L := fun (Y : Matrix I I ℚ) (q : I) => Y (k,t) q + if b then Y (k,u) q else 0
        let R := fun (Y : Matrix I I ℚ) (p : I) =>
          if b then Y p (t,l) - Y p (u,l) else Y p (u,l)
        let z := if b then L X (t,l) - L X (u,l) else L X (u,l)
        let E := Matrix.of fun i j : Fin 3 => R X (i,r) * L X (r,j) - X (i,r) (r,j)
        let N := X + Δ E
        z = 1 ∧ D = E ∧ ∀ p q : I, N p q = R N p * L N q} = ⊤) ↔
    ∃ t : ℚ, t ≠ 0 ∧ ∃ a b : Fin 13 → I → ℚ,
      (∀ i, (∑ p, a i p) = 1 ∧ (∑ q, b i q * w q) = 1) ∧
      let g := fun i => Matrix.vecMulVec (a i) (b i)
      span ℚ (Set.range g) = span ℚ (Set.range fun i => Matrix.of fun p q : I =>
        t ^ (3 * p.1.val + p.2.val) * P i p q * t ^ (3 * q.2.val + (2 - q.1.val))) ∧
      ∃ X : Fin 9 → Matrix I I ℚ,
        (∀ i, X i ∈ span ℚ (Set.range g) ∧ (∑ p, R (X i) p) = 1) ∧
        (∀ i, let N := X i + Δ (E (X i))
          ∀ p q : I, N p q = R N p * L N q) ∧
        span ℚ (Set.range fun i => E (X i)) = ⊤)

/-- Find thirteen pairs and nine affine combinations passing the fixed
outer-product tests and giving nine spanning corrections. -/
def H2 : Prop :=
  let I := Fin 3 × Fin 3
  let Δ := fun (D : Matrix (Fin 3) (Fin 3) ℚ) =>
    Matrix.of fun p q : I => if p.2 = q.1 then D p.1 q.2 else 0
  let w := fun q : I => if q.1 = 0 then (-2 : ℚ) else 1
  let L := fun (X : Matrix I I ℚ) (q : I) => ∑ p, X p q
  let R := fun (X : Matrix I I ℚ) (p : I) => ∑ q, X p q * w q
  let E := fun X : Matrix I I ℚ => Matrix.of fun i j : Fin 3 =>
    (R X (i,1) - R X (i,2)) * (L X (1,j) - L X (0,j))
      - (X (i,1) (1,j) - X (i,1) (0,j) - X (i,2) (1,j) + X (i,2) (0,j))
  ∃ a b : Fin 13 → I → ℚ,
      (∀ i, (∑ p, a i p) = 1 ∧ (∑ q, b i q * w q) = 1) ∧
      let g := fun i => Matrix.vecMulVec (a i) (b i)
      ∃ u : Fin 9 → Fin 13 → ℚ, (∀ i, ∑ j, u i j = 1) ∧
        let X := fun i => ∑ j, u i j • g j
        (∀ i, let N := X i + Δ (E (X i))
          ∀ p q : I, N p q = R N p * L N q) ∧
        span ℚ (Set.range fun i => E (X i)) = ⊤

lemma direction {I : Type} [Fintype I] [Nonempty I] (x : I → ℚ) (h : x ≠ 0) :
    ∃ (v : {y : I → ℚ // (∃ i, y i = 1) ∧ ∀ i, |y i| ≤ 1}) (c : ℚ),
      c ≠ 0 ∧ x = c • v.val := by
  classical
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => |x p|) Finset.univ_nonempty
  have ne : x p ≠ 0 := by
    intro hz
    apply h
    funext j
    have e := hp j (Finset.mem_univ _)
    rw [hz,abs_zero] at e
    exact abs_eq_zero.mp (le_antisymm e (abs_nonneg _))
  refine ⟨⟨fun i => x i / x p, ⟨p,div_self ne⟩,?_⟩,x p,ne,?_⟩
  · intro j
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ne), one_mul]
    exact hp _ (Finset.mem_univ _)
  · funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp

lemma weights {I : Type} [Fintype I] (a b : Fin 13 → I → ℚ) (w : I → ℚ)
    (h : ∀ i, (∑ p, a i p) = 1 ∧ (∑ q, b i q * w q) = 1)
    (u : Fin 13 → ℚ) :
    let m := ∑ i, u i • Matrix.vecMulVec (a i) (b i)
    (∑ p, ∑ q, m p q * w q) = ∑ i, u i := by
  let f : Matrix I I ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun m => ∑ p, ∑ q, m p q * w q
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_assoc] }
  have one (i) : f (Matrix.vecMulVec (a i) (b i)) = 1 := by
    change (∑ p, ∑ q, a i p * b i q * w q) = 1
    simp only [mul_assoc, ← Finset.mul_sum, (h i).2, mul_one, (h i).1]
  change f (∑ i, u i • Matrix.vecMulVec (a i) (b i)) = _
  simp [map_sum, map_smul, one]

lemma ranked {I : Type} (x y : I → ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let m := Matrix.vecMulVec x y
    m ≠ 0 ∧ ∀ p q r s, m p q * m r s = m p s * m r q := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hy
  constructor
  · intro eq
    exact mul_ne_zero hp hq (congrArg (fun m : Matrix I I ℚ => m p q) eq)
  · intros
    simp only [Matrix.vecMulVec_apply]
    ring

theorem main : H1 → H2 → OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro normalize found
  obtain ⟨a,b,unit,u,aff,cross,full⟩ := found
  let I := Fin 3 × Fin 3
  let w := fun q : I => if q.1 = 0 then (-2 : ℚ) else 1
  let g := fun i => Matrix.vecMulVec (a i) (b i)
  have ha (i) : a i ≠ 0 := fun h => by simpa [h] using (unit i).1
  have hb (i) : b i ≠ 0 := fun h => by simpa [h] using (unit i).2
  choose v c hc hv using fun i => direction _ (ha i)
  choose y d hd hy using fun i => direction _ (hb i)
  let P := fun i => Matrix.vecMulVec (v i).val (y i).val
  have eq (i) : g i = (c i*d i) • P i := by
    ext p q
    simp only [g,P,hv i,hy i,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have same : span ℚ (Set.range g) = span ℚ (Set.range P) := by
    apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨i,rfl⟩
    · rw [eq]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)
    · rw [← inv_smul_smul₀ (mul_ne_zero (hc i) (hd i)) (P i), ← eq]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)
  have hp (i) := ranked (v i).val (y i).val
    (fun h => ha i (by rw [hv,h,smul_zero])) (fun h => hb i (by rw [hy,h,smul_zero]))
  refine ⟨v,y,(normalize P hp).mpr ⟨1,one_ne_zero,a,b,unit,?_,(fun i => ∑ j, u i j • g j),?_,cross,full⟩⟩
  · simp only [one_pow,one_mul,mul_one]
    exact same
  · intro i
    refine ⟨Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j,rfl⟩)),?_⟩
    exact (weights a b w unit (u i)).trans (aff i)

theorem converse (normalize : H1) (found : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3) : H2 := by
  obtain ⟨v,y,success⟩ := found
  let P := fun i => Matrix.vecMulVec (v i).val (y i).val
  have ne (x : {x : (Fin 3 × Fin 3) → ℚ // (∃ i, x i = 1) ∧ ∀ i, |x i| ≤ 1}) :
      x.val ≠ 0 := by
    obtain ⟨i,hi⟩ := x.property.1
    intro e
    simp [e] at hi
  have hp (i) := ranked _ _ (ne (v i)) (ne (y i))
  obtain ⟨_,_,a,b,unit,_,X,hx,cross,full⟩ := (normalize P hp).mp success
  let w := fun q : Fin 3 × Fin 3 => if q.1 = 0 then (-2 : ℚ) else 1
  let g := fun i => Matrix.vecMulVec (a i) (b i)
  choose u hu using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hx i).1
  have eq : (fun i => ∑ j, u i j • g j) = X := funext hu
  refine ⟨a,b,unit,u,?_,?_⟩
  · intro i
    have e := weights a b w unit (u i)
    dsimp only at e
    rw [hu i] at e
    exact e.symm.trans (hx i).2
  · unfold g at eq
    rw [eq]
    exact ⟨cross,full⟩

end OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
